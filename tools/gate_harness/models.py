# Copyright (c) 2026 Adam Feuer. All rights reserved.
# SPDX-License-Identifier: MIT
"""Pre-compiled countermodel gallery and exact-arithmetic Gate 0 / Gate 1 evaluators.

Every model is explicitly tagged by:
1. `gate0_class` (`target_reference`, `target_domain_counterexample`,
   `frame_specific_countermodel`, `cross_domain_analogue`),
2. four-valued property statuses (`established_true`, `established_false`,
   `open_conjectured`, `inapplicable`) so unproved conjectures on pi are never
   encoded as established facts, and
3. explicit `conclusion_status` and `applicability_notes` so Gate 0 rejects an
   implication `Premise => Conclusion` only when an in-scope countermodel has
   `Premise == established_true` AND `Conclusion == established_false`.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Any, Callable, Sequence

import sympy as sp
from sympy.ntheory.primetest import isprime

from tools.gate_harness.oracles import (
    OracleReceipt,
    _require_int,
    _validate_affine_target,
    certified_affine_pi_interval,
    dyadic_odd_split,
    exact_wronskian_and_rank,
    format_exact_int,
    format_exact_rational,
    multiplicative_order,
    padic_valuation,
    rational_period_integral_pi,
    sanitize_large_ints,
)

GATE0_TARGET_REFERENCE = "target_reference"
GATE0_TARGET_COUNTEREXAMPLE = "target_domain_counterexample"
GATE0_FRAME_COUNTERMODEL = "frame_specific_countermodel"
GATE0_CROSS_DOMAIN_ANALOGUE = "cross_domain_analogue"

VALID_GATE0_CLASSES = frozenset(
    {
        GATE0_TARGET_REFERENCE,
        GATE0_TARGET_COUNTEREXAMPLE,
        GATE0_FRAME_COUNTERMODEL,
        GATE0_CROSS_DOMAIN_ANALOGUE,
    }
)

PROP_ESTABLISHED_TRUE = "established_true"
PROP_ESTABLISHED_FALSE = "established_false"
PROP_OPEN_CONJECTURED = "open_conjectured"
PROP_INAPPLICABLE = "inapplicable"

VALID_PROP_STATUSES = frozenset(
    {
        PROP_ESTABLISHED_TRUE,
        PROP_ESTABLISHED_FALSE,
        PROP_OPEN_CONJECTURED,
        PROP_INAPPLICABLE,
    }
)

CONCLUSION_UNIVERSAL_VISITATION = "universal_hex_visitation"
CONCLUSION_DELTA_1_16 = "delta_1_16_interior_visitation"
CONCLUSION_DELTA_1_18 = "delta_1_18_interior_visitation"
CONCLUSION_MULTISHIFT_M4095_DELTA_1_18 = "multishift_m4095_delta_1_18_visitation"
CONCLUSION_NON_2_AUTOMATIC = "non_2_automaticity"
CONCLUSION_UNIFORM_SINGLE_ANCHOR = "uniform_single_anchor_dispersion"

VALID_CONCLUSIONS = frozenset(
    {
        CONCLUSION_UNIVERSAL_VISITATION,
        CONCLUSION_DELTA_1_16,
        CONCLUSION_DELTA_1_18,
        CONCLUSION_MULTISHIFT_M4095_DELTA_1_18,
        CONCLUSION_NON_2_AUTOMATIC,
        CONCLUSION_UNIFORM_SINGLE_ANCHOR,
    }
)

VALID_MODEL_BASIS_SCOPES = frozenset({"root", "bbp", "pade", "multiradix", "mahler", "carlitz"})
VALID_CANDIDATE_BASIS_SCOPES = frozenset({"all"} | set(VALID_MODEL_BASIS_SCOPES))
REPRESENTATION_FREE_REAL_SCOPES = frozenset({"root", "mahler", "multiradix"})

MATH_DOMAIN_REAL = "archimedean_real"
MATH_DOMAIN_POSITIVE_CHAR_LAURENT = "positive_characteristic_laurent"
VALID_MATH_DOMAINS = frozenset({MATH_DOMAIN_REAL, MATH_DOMAIN_POSITIVE_CHAR_LAURENT})

VALID_SINGLE_ANCHOR_QUANTIFIERS = frozenset({"all_anchors_from_r_min", "cofinal_anchors"})
VALID_COLLAPSE_CERTIFICATE_QUANTIFIERS = frozenset(
    {
        "eventual_all_anchors_from_r0",
        "cofinal_subsequence",
        "finite_anchor_range",
    }
)

DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS: dict[str, Any] = {
    "quantifier": "all_anchors_from_r_min",
    "anchor_r_min": 1,
    "unrestricted_coeff_height": True,
    "max_coeff_height": None,
    "max_near_collision_ratio": 0.5,
}

SINGLE_ANCHOR_COLLISION_GEOMETRY: dict[str, Any] = {
    "anchor_N_r_formula": "(5**(2*r) - 1) // 8",
    "accel_order_k_r_formula": "N_r // 2",
    "window_len_L_r_formula": "max(2, N_r // 5)",
    "resolution_H": 16,
    "near_collision_predicate": "min(|x_j - x_i| mod 1, 1 - (|x_j - x_i| mod 1)) <= 1 / H (inclusive)",
    "asymptotic_same_cell_pigeonhole_floor": "1/16",
    "asymptotic_circular_near_collision_turan_floor": "1/15",
}

BBP_FRAME_ONLY_CONCLUSIONS = frozenset(
    {
        CONCLUSION_MULTISHIFT_M4095_DELTA_1_18,
        CONCLUSION_UNIFORM_SINGLE_ANCHOR,
    }
)

STANDARD_GALLERY_PROPERTIES = frozenset(
    {
        "represents_affine_pi",
        "irrational_limit",
        "transcendental_limit",
        "optimal_mu_le_7_11",
        "mu_equals_2",
        "mahler_s_number",
        "normal_non_pow2_bases",
        "square_normal_base16",
        "rational_seed_y0_zero",
        "wall_c_rational_forcing",
        "non_2_automatic",
        "omits_hex_word",
        "single_anchor_collapse",
        "nonvanishing_consecutive_wronskian",
        "carry_free_function_field",
        "function_field_mu_le_3_at_q2",
        "function_field_mu_equals_2_at_q2",
    }
)


def normalize_prop_status(val: bool | str) -> str:
    """Convert bool or status string into a canonical four-valued property status."""
    if isinstance(val, bool):
        return PROP_ESTABLISHED_TRUE if val else PROP_ESTABLISHED_FALSE
    if val in VALID_PROP_STATUSES:
        return val
    raise ValueError(f"Invalid property status {val!r}; expected bool or one of {sorted(VALID_PROP_STATUSES)}")


def prop_not(status: bool | str) -> str:
    """Four-valued negation preserving `open_conjectured` and `inapplicable` (`I6`, `D14`)."""
    st = normalize_prop_status(status)
    if st == PROP_ESTABLISHED_TRUE:
        return PROP_ESTABLISHED_FALSE
    if st == PROP_ESTABLISHED_FALSE:
        return PROP_ESTABLISHED_TRUE
    return st


def prop_and(*statuses: bool | str) -> str:
    """De Morgan-consistent four-valued conjunction (`I6`, `D14`).

    Precedence:
    1. Any `established_false` -> `established_false`
    2. Else any `inapplicable` -> `inapplicable`
    3. Else any `open_conjectured` -> `open_conjectured`
    4. Else (`established_true` or empty) -> `established_true`
    """
    norm = [normalize_prop_status(s) for s in statuses]
    if PROP_ESTABLISHED_FALSE in norm:
        return PROP_ESTABLISHED_FALSE
    if PROP_INAPPLICABLE in norm:
        return PROP_INAPPLICABLE
    if PROP_OPEN_CONJECTURED in norm:
        return PROP_OPEN_CONJECTURED
    return PROP_ESTABLISHED_TRUE


def prop_or(*statuses: bool | str) -> str:
    """De Morgan dual of `prop_and` under `prop_not` (`I6`, `D14`).

    Satisfies `prop_not(prop_or(a, b)) == prop_and(prop_not(a), prop_not(b))` and
    `prop_not(prop_and(a, b)) == prop_or(prop_not(a), prop_not(b))` for ALL 16 status
    pairs `(a, b)`: a false disjunct never erases an `inapplicable` alternative.

    Precedence:
    1. Empty -> `established_false`
    2. Any `established_true` -> `established_true`
    3. Else any `inapplicable` -> `inapplicable`
    4. Else any `open_conjectured` -> `open_conjectured`
    5. Else (all `established_false`) -> `established_false`
    """
    if not statuses:
        return PROP_ESTABLISHED_FALSE
    norm = [normalize_prop_status(s) for s in statuses]
    if PROP_ESTABLISHED_TRUE in norm:
        return PROP_ESTABLISHED_TRUE
    if PROP_INAPPLICABLE in norm:
        return PROP_INAPPLICABLE
    if PROP_OPEN_CONJECTURED in norm:
        return PROP_OPEN_CONJECTURED
    return PROP_ESTABLISHED_FALSE


def bbp_A(m: int) -> Fraction:
    """Actual BBP rational forcing A(m) = 4/(8m+1) - 2/(8m+4) - 1/(8m+5) - 1/(8m+6)."""
    return (
        Fraction(4, 8 * m + 1)
        - Fraction(2, 8 * m + 4)
        - Fraction(1, 8 * m + 5)
        - Fraction(1, 8 * m + 6)
    )


def null_4C(m: int) -> Fraction:
    """Gate-1 null-BBP avoiding rational forcing 4C(m) with infinite sum 0."""
    return (
        Fraction(4, 8 * m + 1)
        - Fraction(4, 8 * m + 2)
        - Fraction(2, 8 * m + 3)
        - Fraction(4, 8 * m + 4)
        - Fraction(1, 8 * m + 5)
        - Fraction(1, 8 * m + 6)
        + Fraction(1, 2 * (8 * m + 7))
    )


def wall_F(m: int) -> Fraction:
    """Gate-2 Wall-C completely monotone avoiding forcing F(m) with rational sum 32/21."""
    tc = Fraction(16, (8 * m + 1) * (8 * m + 5))
    tn = Fraction(1, (8 * m + 9) * (8 * m + 13))
    return Fraction(1, 2) * (tc - tn - null_4C(m) / 4 + null_4C(m + 1) / 4)


def tele_star(m: int) -> Fraction:
    """Telescoping negative control A_*(m) = 16/(8m+1) - 1/(8m+9) with sum 16."""
    return Fraction(16, 8 * m + 1) - Fraction(1, 8 * m + 9)


def make_twist_RB(scale_b: int = 100) -> Callable[[int], Fraction]:
    """Finite-scale irrational-sum twist R_B(m) = 4C(m) + 16^(-B) * (A(m) - 4C(m))."""
    if scale_b < 1:
        raise ValueError("scale_b must be >= 1")
    lam = Fraction(1, 16 ** scale_b)

    def _fn(m: int) -> Fraction:
        c = null_4C(m)
        return c + lam * (bbp_A(m) - c)

    return _fn


def make_twist_pow3(exp_e: int = 320) -> Callable[[int], Fraction]:
    """Power-of-3 twist R~_E(m) = 4C(m) + 3^(-E) * (A(m) - 4C(m)).

    At exp_e = 320 = lcm(ord_256(3)=64, ord_25(3)=20), 3^320 == 1 (mod 256 * 5^2),
    so R~_320 matches actual BBP's r = 1 5-adic cutoff primary direction a_1 = 9
    and 256-dyadic congruence (Cycle 6 uses exp_e = 200000 for r = 3, mod 256 * 5^6).
    """
    if exp_e < 1:
        raise ValueError("exp_e must be >= 1")
    lam = Fraction(1, 3 ** exp_e)

    def _fn(m: int) -> Fraction:
        c = null_4C(m)
        return c + lam * (bbp_A(m) - c)

    return _fn


def decaying_dipole_D(m: int) -> Fraction:
    """Gate-4 decaying positive dipole D(m) avoiding [1/3, 1) with irrational sum."""
    if m == 0:
        return Fraction(1, 5)
    k = math.isqrt(m // 10)
    for cand in (k, k + 1):
        if cand >= 1 and (m == 10 * cand * cand or m == 10 * cand * cand + cand + 1):
            return Fraction(1, (16 ** (cand + 1)) + 1)
    return Fraction(0, 1)


def thue_morse_bit(m: int) -> int:
    """Binary popcount parity tm(m) = s_2(m) mod 2."""
    return m.bit_count() & 1


def thue_morse_tau_prefix(terms: int) -> Fraction:
    """Exact prefix sum_{m=0}^{terms-1} 15 * tm(m) / 16^(m+1) of tau_TM in (1/17, 1/16)."""
    if terms < 0:
        raise ValueError("terms must be >= 0")
    acc = Fraction(0, 1)
    for m in range(terms):
        if thue_morse_bit(m):
            acc += Fraction(15, 16 ** (m + 1))
    return acc


def thue_morse_avoiding_xi_prefix(terms: int, a_digit: int = 2, b_digit: int = 3) -> Fraction:
    """Exact prefix 3 + sum_{k=1}^{terms} (a + (b - a) * tm(k - 1)) / 16^k of xi_TM(a, b)."""
    if not (0 <= a_digit < 16 and 0 <= b_digit < 16 and a_digit != b_digit):
        raise ValueError("Digits a_digit and b_digit must be distinct hex digits in 0..15")
    acc = Fraction(3, 1)
    for k in range(1, terms + 1):
        digit = a_digit + (b_digit - a_digit) * thue_morse_bit(k - 1)
        acc += Fraction(digit, 16 ** k)
    return acc


def cantor_periodic_missing_digit_prefix(
    terms: int, omitted_digit: int = 15
) -> Fraction:
    """Explicit periodic rational fixture in 3 + K_w cycling through all allowed digits {1..14} \\ {omitted_digit}.

    Because this deterministic fixture is periodic of period |D_w|, its infinite limit is
    RATIONAL (never used to represent transcendental/normal mu_w-typical Cantor points).
    """
    if not (0 <= omitted_digit <= 15):
        raise ValueError("omitted_digit must be in 0..15")
    allowed = [d for d in range(1, 15) if d != omitted_digit]
    acc = Fraction(3, 1)
    for k in range(1, terms + 1):
        digit = allowed[(k - 1) % len(allowed)]
        acc += Fraction(digit, 16 ** k)
    return acc


def altered_seed_orbit_prefix(steps: int, tail_terms: int = 32) -> list[Fraction]:
    """Exact rational approximations for positive iterates y_{n+1}^(alpha_TM) (n = 0..steps-1).

    By Theorem 4.2 of `docs/m4-non-shadow-obstructions.md`, for xi = xi_TM(2, 3),
    every POSITIVE iterate y_{n+1}^(alpha) = {16^n xi - R(n)} = {16^n xi} - R(n)
    (n >= 0, i.e. iterate index m = n + 1 >= 1) lies strictly inside (1/18, 14/15)
    despite obeying the exact BBP forcing A(n).
    """
    if steps < 1:
        raise ValueError("steps must be >= 1")
    out: list[Fraction] = []
    for n in range(steps):
        fract_xi = Fraction(0, 1)
        for j in range(1, tail_terms + 1):
            digit = 2 + thue_morse_bit(n + j - 1)
            fract_xi += Fraction(digit, 16 ** j)
        r_tail = Fraction(0, 1)
        for j in range(1, tail_terms + 1):
            r_tail += bbp_A(n + j) / (16 ** j)
        out.append(fract_xi - r_tail)
    return out


def carlitz_f2_laurent_bits(max_degree_weight: int = 32) -> list[int]:
    """Compute initial Laurent digits a_1..a_M of Carlitz theta_{deg, F_2} in F_2[[T^(-1)]]."""
    if max_degree_weight < 1:
        raise ValueError("max_degree_weight must be >= 1")
    coeffs = [0] * (max_degree_weight + 1)
    d = 1
    while True:
        lead_exp = (1 << (d + 1)) - 2 + d
        if lead_exp > max_degree_weight:
            break
        term = [0] * (max_degree_weight + 1)
        term[lead_exp] = 1
        for j in range(1, d + 1):
            step = (1 << j) - 1
            for k in range(lead_exp + step, max_degree_weight + 1):
                term[k] ^= term[k - step]
        for k in range(lead_exp, max_degree_weight + 1):
            coeffs[k] ^= term[k]
        d += 1
    return coeffs[1:]


def _binary_combine(terms: Sequence[tuple[int, int]]) -> Fraction:
    if not terms:
        return Fraction(0, 1)

    def _rec(lo: int, hi: int) -> tuple[int, int]:
        if hi - lo == 1:
            return terms[lo]
        mid = (lo + hi) // 2
        n1, d1 = _rec(lo, mid)
        n2, d2 = _rec(mid, hi)
        g = math.gcd(d1, d2)
        num = n1 * (d2 // g) + n2 * (d1 // g)
        den = (d1 // g) * d2
        g2 = math.gcd(abs(num), den)
        return (num // g2, den // g2)

    num, den = _rec(0, len(terms))
    return Fraction(num, den)


def bbp_partial_sum_rat(fn: Callable[[int], Fraction], n: int) -> Fraction:
    """Compute weighted prefix S_n = sum_{m=0}^n 16^(n - m) * fn(m) in Q."""
    if n < 0:
        raise ValueError("n must be >= 0")
    terms = []
    for m in range(n + 1):
        q = fn(m)
        terms.append(((16 ** (n - m)) * q.numerator, q.denominator))
    return _binary_combine(terms)


def bbp_unscaled_partial_sum_rat(fn: Callable[[int], Fraction], n: int) -> Fraction:
    """Compute unscaled partial sum sum_{m=0}^n 16^(-m) * fn(m) = S_n / 16^n in Q."""
    return bbp_partial_sum_rat(fn, n) / (16 ** n)


def _backward_linear_coeffs(n: int, k: int) -> list[int]:
    comb_k = [((-1) ** j) * math.comb(k, j) for j in range(k + 1)]
    out = [0] * (n + 1)
    acc = 0
    for t in range(n + 1):
        acc = 16 * acc + (comb_k[t] if t <= k else 0)
        out[t] = acc
    return out


def bbp_accel_shadow_rat(fn: Callable[[int], Fraction], n: int, k: int) -> Fraction:
    """Compute accelerated rational shadow R_{n,k} = (16/15)^k * nabla^k S_n in Q."""
    if n < 0 or k < 0 or k > n:
        raise ValueError(f"Require 0 <= k <= n, got n={n}, k={k}")
    f_coeffs = _backward_linear_coeffs(n, k)
    terms = []
    for m in range(n + 1):
        q = fn(m)
        terms.append((f_coeffs[n - m] * q.numerator, q.denominator))
    return _binary_combine(terms) * (Fraction(16, 15) ** k)


def fract_rat(q: Fraction) -> Fraction:
    """Exact fractional part q - floor(q) in [0, 1) for q in Q."""
    return q - math.floor(q)


def rat_circle_norm(q: Fraction) -> Fraction:
    """Exact circular distance min(fract(q), 1 - fract(q)) in [0, 1/2] on Q/Z."""
    f = fract_rat(q)
    return f if f <= Fraction(1, 2) else (Fraction(1, 1) - f)


def rat_hex_near_collision_count(
    r_start: Fraction, window_len: int, resolution_h: int
) -> dict[str, int]:
    """Compute exact occupied H-cells, strict same-cell collisions, and ratHexNearCollisionCount."""
    _require_int(window_len, "window_len", min_value=0)
    _require_int(resolution_h, "resolution_h", min_value=1)
    r_start = Fraction(r_start)
    p, q = r_start.numerator, r_start.denominator
    residues: list[int] = []
    cur = p % q
    for _ in range(window_len):
        residues.append(cur)
        cur = (cur * 16) % q

    cell_counts: dict[int, int] = {}
    for res in residues:
        cell = (res * resolution_h) // q
        cell_counts[cell] = cell_counts.get(cell, 0) + 1

    same_cell = sum(cnt * (cnt - 1) // 2 for cnt in cell_counts.values())
    near = 0
    for i in range(window_len):
        ri = residues[i]
        for j in range(i + 1, window_len):
            diff = abs(residues[j] - ri)
            if min(diff, q - diff) * resolution_h <= q:
                near += 1
    assert same_cell <= near <= window_len * (window_len - 1) // 2
    return {
        "occupied_cells": len(cell_counts),
        "same_cell_collisions": same_cell,
        "near_collisions": near,
        "total_pairs": window_len * (window_len - 1) // 2,
    }


def dalzell_lucas_pair(scale_n: int) -> tuple[Fraction, Fraction, OracleReceipt]:
    """Exact Dalzell-Lucas period integral int_0^1 x^(4n)(1-x)^(4n)/(1+x^2) dx = A_n * pi - B_n."""
    _require_int(scale_n, "scale_n", min_value=1)
    x = sp.Symbol("x")
    poly = sp.Poly((x ** (4 * scale_n)) * ((1 - x) ** (4 * scale_n)), x)
    coeffs = [int(c) for c in reversed(poly.all_coeffs())]
    a_pi, b_rat, c_log2, receipt = rational_period_integral_pi(coeffs, denom_power=1)
    if c_log2 != 0 or a_pi == 0:
        raise AssertionError("Dalzell-Lucas integral must have C_log2 == 0 and A_n != 0")
    return a_pi, b_rat, receipt


@dataclass(frozen=True)
class CountermodelSpec:
    """Metadata, four-valued property statuses, and scope boundaries for a gallery model."""

    model_id: str
    gate0_class: str
    basis_scope: str
    construction_kind: str
    summary: str
    applicability_notes: str
    forcing_fn: Callable[[int], Fraction] | None
    properties: dict[str, str]
    conclusion_status: dict[str, str]
    approximant_pair_fn: Callable[[int], tuple[Any, ...]] | None = None
    partial_fraction_coeff_height: int | None = None
    single_anchor_collapse_profile: dict[str, Any] | None = None
    finite_anchor_near_collision_ratios: dict[int, Fraction] | None = None
    math_domain: str = MATH_DOMAIN_REAL

    def __post_init__(self) -> None:
        if self.gate0_class not in VALID_GATE0_CLASSES:
            raise ValueError(f"Unknown gate0_class: {self.gate0_class}")
        if self.basis_scope not in VALID_MODEL_BASIS_SCOPES:
            raise ValueError(
                f"{self.model_id}.basis_scope {self.basis_scope!r} must be in {sorted(VALID_MODEL_BASIS_SCOPES)}"
            )
        if self.math_domain not in VALID_MATH_DOMAINS:
            raise ValueError(
                f"{self.model_id}.math_domain {self.math_domain!r} must be in {sorted(VALID_MATH_DOMAINS)}"
            )
        for k, v in self.properties.items():
            if v not in VALID_PROP_STATUSES:
                raise ValueError(f"{self.model_id}.properties[{k!r}] has invalid status {v!r}")
        for k, v in self.conclusion_status.items():
            if k not in VALID_CONCLUSIONS:
                raise ValueError(f"{self.model_id}.conclusion_status has unknown key {k!r}")
            if v not in VALID_PROP_STATUSES:
                raise ValueError(f"{self.model_id}.conclusion_status[{k!r}] has invalid status {v!r}")
        is_wall_c = self.properties.get("wall_c_rational_forcing") == PROP_ESTABLISHED_TRUE
        if is_wall_c:
            if (
                not isinstance(self.partial_fraction_coeff_height, int)
                or isinstance(self.partial_fraction_coeff_height, bool)
                or self.partial_fraction_coeff_height < 1
            ):
                raise ValueError(
                    f"{self.model_id}: wall_c_rational_forcing == established_true requires positive int partial_fraction_coeff_height"
                )
        elif self.partial_fraction_coeff_height is not None:
            raise ValueError(
                f"{self.model_id}: partial_fraction_coeff_height must be None unless wall_c_rational_forcing == established_true"
            )
        if self.single_anchor_collapse_profile is not None:
            prof_h = self.single_anchor_collapse_profile.get("partial_fraction_coeff_height")
            if prof_h != self.partial_fraction_coeff_height:
                raise ValueError(
                    f"{self.model_id}: single_anchor_collapse_profile['partial_fraction_coeff_height']={prof_h!r} "
                    f"must match partial_fraction_coeff_height={self.partial_fraction_coeff_height!r}"
                )

    def prop(self, key: str, default: str | None = None) -> str:
        """Return property status for `key`; raise `KeyError` on unclassified keys unless `default` is set (`D16`)."""
        if key in self.properties:
            return self.properties[key]
        if default is not None:
            return normalize_prop_status(default)
        raise KeyError(
            f"{self.model_id}: unclassified property {key!r}; pass explicit default=... "
            f"or choose from {sorted(self.properties)}"
        )

    def prop_true(self, key: str) -> bool:
        return self.prop(key) == PROP_ESTABLISHED_TRUE


def _validate_single_anchor_params(params: dict[str, Any]) -> dict[str, Any]:
    """Validate executable contract parameters for `uniform_single_anchor_dispersion` (`D3`)."""
    allowed_keys = {
        "quantifier",
        "anchor_r_min",
        "unrestricted_coeff_height",
        "max_coeff_height",
        "max_near_collision_ratio",
    }
    unknown = set(params.keys()) - allowed_keys
    if unknown:
        raise ValueError(f"Unknown conclusion_params keys: {sorted(unknown)}")
    missing = {"quantifier", "anchor_r_min", "unrestricted_coeff_height", "max_near_collision_ratio"} - set(
        params.keys()
    )
    if missing:
        raise ValueError(
            f"uniform_single_anchor_dispersion requires conclusion_params keys {sorted(missing)}"
        )
    quantifier = params["quantifier"]
    if quantifier not in VALID_SINGLE_ANCHOR_QUANTIFIERS:
        raise ValueError(
            f"quantifier must be in {sorted(VALID_SINGLE_ANCHOR_QUANTIFIERS)}, got {quantifier!r}"
        )
    anchor_r_min = params["anchor_r_min"]
    if not isinstance(anchor_r_min, int) or isinstance(anchor_r_min, bool) or anchor_r_min < 1:
        raise ValueError(f"anchor_r_min must be an int >= 1, got {anchor_r_min!r}")
    unrestricted = params["unrestricted_coeff_height"]
    if not isinstance(unrestricted, bool):
        raise ValueError("unrestricted_coeff_height must be a bool")
    max_height = params.get("max_coeff_height")
    if not unrestricted:
        if not isinstance(max_height, int) or isinstance(max_height, bool) or max_height < 1:
            raise ValueError(
                "max_coeff_height must be a positive int when unrestricted_coeff_height is False"
            )
    elif max_height is not None:
        raise ValueError("max_coeff_height must be None when unrestricted_coeff_height is True")
    ratio_raw = params["max_near_collision_ratio"]
    if isinstance(ratio_raw, bool) or not isinstance(ratio_raw, (int, float, Fraction, str)):
        raise ValueError("max_near_collision_ratio must be a numeric or Fraction value in (0.0, 1.0)")
    if isinstance(ratio_raw, float) and not math.isfinite(ratio_raw):
        raise ValueError("max_near_collision_ratio must be finite")
    try:
        ratio_exact = Fraction(ratio_raw)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(f"Invalid max_near_collision_ratio {ratio_raw!r}") from exc
    if not (Fraction(0, 1) < ratio_exact < Fraction(1, 1)):
        raise ValueError("max_near_collision_ratio must lie strictly in (0, 1)")
    ratio_serialized: float | str = (
        float(ratio_raw)
        if isinstance(ratio_raw, (int, float))
        else format_exact_rational(ratio_exact)
    )
    return {
        "quantifier": quantifier,
        "anchor_r_min": anchor_r_min,
        "unrestricted_coeff_height": unrestricted,
        "max_coeff_height": max_height,
        "max_near_collision_ratio": ratio_serialized,
        "max_near_collision_ratio_exact": ratio_exact,
    }


def _serialize_single_anchor_params(validated_params: dict[str, Any] | None) -> dict[str, Any] | None:
    """Format validated single-anchor parameters safely for JSON/Markdown receipts (`D10`)."""
    if validated_params is None:
        return None
    max_h = validated_params["max_coeff_height"]
    return {
        "quantifier": validated_params["quantifier"],
        "anchor_r_min": format_exact_int(validated_params["anchor_r_min"]),
        "unrestricted_coeff_height": validated_params["unrestricted_coeff_height"],
        "max_coeff_height": format_exact_int(max_h) if max_h is not None else None,
        "max_near_collision_ratio": validated_params["max_near_collision_ratio"],
    }


def min_same_cell_collision_pairs(window_len: int, resolution_h: int = 16) -> int:
    """Exact minimum same-cell strict pairs among `window_len` points in `resolution_h` cells (`D19`)."""
    _require_int(window_len, "window_len", min_value=0)
    _require_int(resolution_h, "resolution_h", min_value=1)
    q, rem = divmod(window_len, resolution_h)
    return rem * (q + 1) * q // 2 + (resolution_h - rem) * q * (q - 1) // 2


def min_circular_near_collision_pairs(window_len: int, resolution_h: int = 16) -> int:
    """Exact Turan minimum circular near-collision pairs on `R/Z` at inclusive radius `1/resolution_h` (`D19`).

    For `resolution_h >= 2`, any `resolution_h` points on `R/Z` have minimum cyclic gap `<= 1/resolution_h`,
    bounding the independence number of the inclusive `<= 1/resolution_h` near-collision graph by
    `resolution_h - 1`. By Turan's theorem (attained on `{j / (resolution_h - 1)}`), at least
    `min_same_cell_collision_pairs(window_len, resolution_h - 1)` pairs collide, with asymptotic
    pair-density floor `1 / (resolution_h - 1)` (`1/15` at `H = 16`, dominating `1/16`).
    """
    _require_int(window_len, "window_len", min_value=0)
    _require_int(resolution_h, "resolution_h", min_value=2)
    return min_same_cell_collision_pairs(window_len, resolution_h - 1)


def partial_fraction_naive_height(
    pole_coeffs: dict[int, Fraction],
    verify_fn: Callable[[int], Fraction] | None = None,
) -> int:
    """Compute exact naive rational height `H_pf(f)` of a Wall-C linear-pole decomposition (`D3`).

    Given the unique reduced partial-fraction representation
      `f(m) = sum_{j in J} c_j / (8*m + j)` (`j >= 1`, `c_j = p_j / q_j` in lowest terms,
      `gcd(|p_j|, q_j) = 1`, `q_j >= 1`),
    defines
      `H_pf(f) := max_{j : c_j != 0} max(|p_j|, q_j)`.
    """
    norm = {int(j): Fraction(c) for j, c in pole_coeffs.items() if Fraction(c) != 0}
    if not norm or any(j < 1 for j in norm):
        raise ValueError("pole_coeffs must contain at least one nonzero coefficient at j >= 1")
    if verify_fn is not None:
        for m in range(6):
            pf_val = sum(c / (8 * m + j) for j, c in norm.items())
            if pf_val != verify_fn(m):
                raise AssertionError(
                    f"Partial-fraction decomposition disagreed with forcing_fn at m={m}"
                )
    return max(max(abs(c.numerator), c.denominator) for c in norm.values())


def _resolve_conclusion_status(
    spec: CountermodelSpec,
    target_conclusion: str,
    validated_params: dict[str, Any] | None,
) -> str:
    """Resolve `conclusion_status` on `spec`, checking height domain and pigeonhole/Turan bounds (`D3`, `D16`, `D19`)."""
    base_status = spec.conclusion_status.get(target_conclusion, PROP_INAPPLICABLE)
    if target_conclusion != CONCLUSION_UNIFORM_SINGLE_ANCHOR:
        return base_status
    if base_status == PROP_INAPPLICABLE:
        return PROP_INAPPLICABLE
    if validated_params is None:
        return PROP_OPEN_CONJECTURED if base_status == PROP_ESTABLISHED_FALSE else base_status

    # D16: Evaluate restricted coefficient-height domain BEFORE checking open/collapse status
    # so targets (such as `actual_pi_bbp` with `H_pf(A) = 4`) and countermodels outside
    # `H_pf <= max_coeff_height` resolve to `inapplicable`.
    if not validated_params["unrestricted_coeff_height"]:
        max_h = validated_params["max_coeff_height"]
        assert max_h is not None
        if spec.partial_fraction_coeff_height is None or spec.partial_fraction_coeff_height > max_h:
            return PROP_INAPPLICABLE

    # D19: Under fixed `SINGLE_ANCHOR_COLLISION_GEOMETRY` (`H = 16`, `L_1 = 2`, `L_2 = 15`,
    # `L_3 = 390`, `L_r -> infinity`, inclusive circular distance `<= 1/16`),
    # `min_circular_near_collision_pairs(L_r, 16) / binom(L_r, 2)` equals `0` at `r = 1, 2`
    # (`L_r <= 15`) and satisfies `(L_r - 15)/(15*(L_r - 1)) <= T_min(L_r, 15)/binom(L_r, 2) < 1/15`
    # for `r >= 3`, converging to `1/15` from below (`>= same-cell floor -> 1/16`). Any threshold
    # `< 1/15` is therefore violated for all sufficiently large anchors `r`, making both
    # `all_anchors_from_r_min` and `cofinal_anchors` combinatorially `established_false`.
    resolution_h = int(SINGLE_ANCHOR_COLLISION_GEOMETRY["resolution_H"])
    ratio_exact: Fraction = validated_params["max_near_collision_ratio_exact"]
    if ratio_exact < Fraction(1, resolution_h - 1):
        return PROP_ESTABLISHED_FALSE

    req_quant = validated_params["quantifier"]
    r_min = validated_params["anchor_r_min"]

    # D19 & Q10: For universal `all_anchors_from_r_min` contracts (`forall r >= r_min, ratio(r) <= tau`),
    # check recorded exact finite-anchor witness ratios (`r in {1, 2, 3}`, e.g. `actual_pi_bbp` at
    # `r = 2` has `10 / 105 = 2 / 21 > 1 / 15` and at `r = 3` has `9787 / 75855`) independently of
    # infinite-family collapse certificates. Finite witnesses never refute `cofinal_anchors`.
    if req_quant == "all_anchors_from_r_min" and spec.finite_anchor_near_collision_ratios:
        for anchor_r, obs_ratio in spec.finite_anchor_near_collision_ratios.items():
            if anchor_r >= r_min and Fraction(obs_ratio) > ratio_exact:
                return PROP_ESTABLISHED_FALSE

    if base_status != PROP_ESTABLISHED_FALSE:
        return base_status

    prof = spec.single_anchor_collapse_profile
    if prof is None:
        return PROP_OPEN_CONJECTURED

    cert_quant = prof["collapse_quantifier"]
    if cert_quant not in VALID_COLLAPSE_CERTIFICATE_QUANTIFIERS:
        raise ValueError(f"Invalid collapse_quantifier: {cert_quant!r}")

    # D29: Asymptotic lower-limit certificate (`liminf_{r -> inf} ratio(r) >= L` for
    # `eventual_all_anchors_from_r0`, or `limsup_{r -> inf} ratio(r) >= L` for
    # `cofinal_subsequence`), separate from the finite-start uniform floor `cert_floor`.
    # Strict `<` preserves equality when the sequence approaches `L` from below (as on
    # `wall_F`, where `L_r = 3 * m_r` for all `r >= 2` gives `(L_r - 3)/(3*(L_r - 1)) -> 1/3`
    # strictly from below).
    asymp_lim_raw = prof.get("certified_asymptotic_lower_limit")
    if asymp_lim_raw is not None:
        asymp_lim = Fraction(asymp_lim_raw)
        if cert_quant == "eventual_all_anchors_from_r0" and ratio_exact < asymp_lim:
            return PROP_ESTABLISHED_FALSE
        if (
            cert_quant == "cofinal_subsequence"
            and req_quant == "all_anchors_from_r_min"
            and ratio_exact < asymp_lim
        ):
            return PROP_ESTABLISHED_FALSE

    if req_quant == "cofinal_anchors":
        if cert_quant != "eventual_all_anchors_from_r0":
            return PROP_OPEN_CONJECTURED
    else:
        if cert_quant == "finite_anchor_range":
            r_end = prof["collapse_r_end"]
            if r_end is None or r_min > r_end:
                return PROP_OPEN_CONJECTURED

    cert_floor = Fraction(prof["certified_near_collision_floor"])
    if cert_floor <= ratio_exact:
        return PROP_OPEN_CONJECTURED

    return PROP_ESTABLISHED_FALSE


def build_model_gallery() -> dict[str, CountermodelSpec]:
    """Return the complete 15-entry pre-compiled target and countermodel gallery (`Q5`).

    Property domain conventions (`Q6`, `Q8`, `D16`, `D18`):
    - Every built-in gallery model defines all 17 `STANDARD_GALLERY_PROPERTIES` and all 6
      `VALID_CONCLUSIONS` explicitly so missing metadata never masquerades as `inapplicable`.
    - Dirichlet irrationality-exponent predicates (`optimal_mu_le_7_11`: `x in R \\ Q` with
      `2 <= mu(x) <= 7.11`, satisfied by `Real.pi` via Zeilberger-Zudilin 2020
      `mu(pi) <= 7.103205334138 < 7.103206 < 7.11`; `mu_equals_2`: `x in R \\ Q` with
      `mu(x) = 2`) are scoped strictly to archimedean IRRATIONAL reals `R \\ Q` and marked
      `inapplicable` on rational entries (`Q`) and positive-characteristic Laurent series (`D18`).
    - `mahler_s_number` refers to Mahler's partition of `R` into `A, S, T, U`-numbers, under
      which rational numbers are algebraic `A`-numbers (`established_false`) and
      positive-characteristic Laurent series are `inapplicable`.
    """
    m_rb = 16 ** 100
    rb_fn = make_twist_RB(100)
    # 3^320 == 1 (mod 256 * 25), matching BBP's r = 1 5-adic cutoff direction a_1 = 9 and 256-dyadic precision.
    assert pow(3, 320, 256 * 25) == 1
    m_pow3 = 3 ** 320
    r3_fn = make_twist_pow3(320)

    null_4c_pf = {
        1: Fraction(4, 1),
        2: Fraction(-4, 1),
        3: Fraction(-2, 1),
        4: Fraction(-4, 1),
        5: Fraction(-1, 1),
        6: Fraction(-1, 1),
        7: Fraction(1, 2),
    }
    wall_f_pf = {
        1: Fraction(3, 2),
        2: Fraction(1, 2),
        3: Fraction(1, 4),
        4: Fraction(1, 2),
        5: Fraction(-15, 8),
        6: Fraction(1, 8),
        7: Fraction(-1, 16),
        9: Fraction(3, 8),
        10: Fraction(-1, 2),
        11: Fraction(-1, 4),
        12: Fraction(-1, 2),
        14: Fraction(-1, 8),
        15: Fraction(1, 16),
    }
    tele_pf = {1: Fraction(16, 1), 9: Fraction(-1, 1)}
    bbp_a_pf = {
        1: Fraction(4, 1),
        4: Fraction(-2, 1),
        5: Fraction(-1, 1),
        6: Fraction(-1, 1),
    }
    lam_rb = Fraction(1, m_rb)
    rb_pf = {
        j: null_4c_pf.get(j, Fraction(0, 1))
        + lam_rb * (bbp_a_pf.get(j, Fraction(0, 1)) - null_4c_pf.get(j, Fraction(0, 1)))
        for j in range(1, 8)
    }
    lam_pow3 = Fraction(1, m_pow3)
    pow3_pf = {
        j: null_4c_pf.get(j, Fraction(0, 1))
        + lam_pow3 * (bbp_a_pf.get(j, Fraction(0, 1)) - null_4c_pf.get(j, Fraction(0, 1)))
        for j in range(1, 8)
    }

    h_bbp_a = partial_fraction_naive_height(bbp_a_pf, verify_fn=bbp_A)
    h_null_4c = partial_fraction_naive_height(null_4c_pf, verify_fn=null_4C)
    h_wall_f = partial_fraction_naive_height(wall_f_pf, verify_fn=wall_F)
    h_tele = partial_fraction_naive_height(tele_pf, verify_fn=tele_star)
    h_rb = partial_fraction_naive_height(rb_pf, verify_fn=rb_fn)
    h_pow3 = partial_fraction_naive_height(pow3_pf, verify_fn=r3_fn)

    pi_open_conclusions = {
        CONCLUSION_UNIVERSAL_VISITATION: PROP_OPEN_CONJECTURED,
        CONCLUSION_DELTA_1_16: PROP_OPEN_CONJECTURED,
        CONCLUSION_DELTA_1_18: PROP_ESTABLISHED_TRUE,  # Checked via MultiShiftNonCollapse.lean (delta < 1/17)
        CONCLUSION_MULTISHIFT_M4095_DELTA_1_18: PROP_ESTABLISHED_TRUE,  # Checked via bbpMultiShiftPrefix_cofinal_mem_Ioo
        CONCLUSION_NON_2_AUTOMATIC: PROP_OPEN_CONJECTURED,
        CONCLUSION_UNIFORM_SINGLE_ANCHOR: PROP_OPEN_CONJECTURED,
    }
    archimedean_defaults = {
        "nonvanishing_consecutive_wronskian": PROP_INAPPLICABLE,
        "single_anchor_collapse": PROP_INAPPLICABLE,
        "carry_free_function_field": PROP_ESTABLISHED_FALSE,
        "function_field_mu_le_3_at_q2": PROP_INAPPLICABLE,
        "function_field_mu_equals_2_at_q2": PROP_INAPPLICABLE,
    }
    pi_established_and_open_props = {
        **archimedean_defaults,
        "represents_affine_pi": PROP_ESTABLISHED_TRUE,
        "irrational_limit": PROP_ESTABLISHED_TRUE,
        "transcendental_limit": PROP_ESTABLISHED_TRUE,
        "optimal_mu_le_7_11": PROP_ESTABLISHED_TRUE,
        "mu_equals_2": PROP_OPEN_CONJECTURED,
        "mahler_s_number": PROP_OPEN_CONJECTURED,
        "normal_non_pow2_bases": PROP_OPEN_CONJECTURED,
        "square_normal_base16": PROP_OPEN_CONJECTURED,
        "non_2_automatic": PROP_OPEN_CONJECTURED,
        "omits_hex_word": PROP_OPEN_CONJECTURED,
    }

    specs = [
        CountermodelSpec(
            model_id="actual_pi_bbp",
            gate0_class=GATE0_TARGET_REFERENCE,
            basis_scope="bbp",
            construction_kind="exact_series_target",
            summary="Actual base-16 BBP forcing A(n) summing to Real.pi with seed y_0 = 0.",
            applicability_notes="Primary BBP-frame representation of Real.pi; open normality/automaticity properties marked open_conjectured.",
            forcing_fn=bbp_A,
            properties={
                **pi_established_and_open_props,
                "rational_seed_y0_zero": PROP_ESTABLISHED_TRUE,
                "wall_c_rational_forcing": PROP_ESTABLISHED_TRUE,
                "single_anchor_collapse": PROP_OPEN_CONJECTURED,
            },
            conclusion_status=dict(pi_open_conclusions),
            approximant_pair_fn=lambda n: (
                Fraction(1, 1),
                bbp_unscaled_partial_sum_rat(bbp_A, 4 * n),
            ),
            partial_fraction_coeff_height=h_bbp_a,
            finite_anchor_near_collision_ratios={
                1: Fraction(0, 1),
                2: Fraction(10, 105),
                3: Fraction(9787, 75855),
            },
        ),
        CountermodelSpec(
            model_id="dalzell_lucas_pi",
            gate0_class=GATE0_TARGET_REFERENCE,
            basis_scope="pade",
            construction_kind="exact_period_integral_target",
            summary="Non-BBP Dalzell-Lucas period integrals int_0^1 x^(4n)(1-x)^(4n)/(1+x^2) dx = A_n pi - B_n.",
            applicability_notes="Scout S1 rational period-integral family pinned to Real.pi (retains period-integral OracleReceipt in Gate 1).",
            forcing_fn=None,
            properties={
                **pi_established_and_open_props,
                "rational_seed_y0_zero": PROP_INAPPLICABLE,
                "wall_c_rational_forcing": PROP_INAPPLICABLE,
                "nonvanishing_consecutive_wronskian": PROP_ESTABLISHED_TRUE,
            },
            conclusion_status={
                **pi_open_conclusions,
                CONCLUSION_MULTISHIFT_M4095_DELTA_1_18: PROP_INAPPLICABLE,
                CONCLUSION_UNIFORM_SINGLE_ANCHOR: PROP_INAPPLICABLE,
            },
            approximant_pair_fn=dalzell_lucas_pair,
        ),
        CountermodelSpec(
            model_id="cantor_typical_existence",
            gate0_class=GATE0_TARGET_COUNTEREXAMPLE,
            basis_scope="root",
            construction_kind="measure_theoretic_existence",
            summary=(
                "Theorem-backed mu_w-typical Cantor point xi in (3 + K_w) \\ (Q*pi + Q): transcendental S-number "
                "with mu(xi)=2, w_d(xi)=d, normal in all non-2^k bases, and xi^2 normal in base 16, "
                "while {16^n xi} in [1/15, 14/15] omits hex digit F (no finite digit generator attached)."
            ),
            applicability_notes=(
                "Applies to universal mathematical implications on real numbers; atomless positive-dimension mu_w "
                "assigns measure 0 to countable Q*pi + Q so xi != r*pi + s holds with full measure. Carries no "
                "approximant_pair_fn because mu_w-typical points are existential rather than periodic."
            ),
            forcing_fn=None,
            properties={
                **archimedean_defaults,
                "represents_affine_pi": PROP_ESTABLISHED_FALSE,
                "irrational_limit": PROP_ESTABLISHED_TRUE,
                "transcendental_limit": PROP_ESTABLISHED_TRUE,
                "optimal_mu_le_7_11": PROP_ESTABLISHED_TRUE,
                "mu_equals_2": PROP_ESTABLISHED_TRUE,
                "mahler_s_number": PROP_ESTABLISHED_TRUE,
                "normal_non_pow2_bases": PROP_ESTABLISHED_TRUE,
                "square_normal_base16": PROP_ESTABLISHED_TRUE,
                "rational_seed_y0_zero": PROP_INAPPLICABLE,
                "wall_c_rational_forcing": PROP_INAPPLICABLE,
                "non_2_automatic": PROP_ESTABLISHED_TRUE,
                "omits_hex_word": PROP_ESTABLISHED_TRUE,
            },
            conclusion_status={
                CONCLUSION_UNIVERSAL_VISITATION: PROP_ESTABLISHED_FALSE,
                CONCLUSION_DELTA_1_16: PROP_ESTABLISHED_TRUE,  # [1/15, 14/15] subset (1/16, 15/16)
                CONCLUSION_DELTA_1_18: PROP_ESTABLISHED_TRUE,
                CONCLUSION_MULTISHIFT_M4095_DELTA_1_18: PROP_INAPPLICABLE,
                CONCLUSION_NON_2_AUTOMATIC: PROP_ESTABLISHED_TRUE,
                CONCLUSION_UNIFORM_SINGLE_ANCHOR: PROP_INAPPLICABLE,
            },
            approximant_pair_fn=None,
        ),
        CountermodelSpec(
            model_id="cantor_periodic_fixture",
            gate0_class=GATE0_TARGET_COUNTEREXAMPLE,
            basis_scope="root",
            construction_kind="explicit_periodic_rational_fixture",
            summary=(
                "Explicit periodic rational point in 3 + K_w cycling through {1..14}: "
                "exercises all 14 interior hex digits while omitting {0, F} with rational limit."
            ),
            applicability_notes=(
                "Finite/rational digit-avoidance fixture only; rational and 2-automatic (not in Q^x*pi + Q since pi is irrational), "
                "so it never refutes premises requiring irrationality or transcendence."
            ),
            forcing_fn=None,
            properties={
                **archimedean_defaults,
                "represents_affine_pi": PROP_ESTABLISHED_FALSE,
                "irrational_limit": PROP_ESTABLISHED_FALSE,
                "transcendental_limit": PROP_ESTABLISHED_FALSE,
                "optimal_mu_le_7_11": PROP_INAPPLICABLE,
                "mu_equals_2": PROP_INAPPLICABLE,
                "mahler_s_number": PROP_ESTABLISHED_FALSE,
                "normal_non_pow2_bases": PROP_ESTABLISHED_FALSE,
                "square_normal_base16": PROP_ESTABLISHED_FALSE,
                "rational_seed_y0_zero": PROP_INAPPLICABLE,
                "wall_c_rational_forcing": PROP_INAPPLICABLE,
                "non_2_automatic": PROP_ESTABLISHED_FALSE,
                "omits_hex_word": PROP_ESTABLISHED_TRUE,
            },
            conclusion_status={
                CONCLUSION_UNIVERSAL_VISITATION: PROP_ESTABLISHED_FALSE,
                CONCLUSION_DELTA_1_16: PROP_ESTABLISHED_TRUE,
                CONCLUSION_DELTA_1_18: PROP_ESTABLISHED_TRUE,
                CONCLUSION_MULTISHIFT_M4095_DELTA_1_18: PROP_INAPPLICABLE,
                CONCLUSION_NON_2_AUTOMATIC: PROP_ESTABLISHED_FALSE,
                CONCLUSION_UNIFORM_SINGLE_ANCHOR: PROP_INAPPLICABLE,
            },
            approximant_pair_fn=lambda n: (
                Fraction(1, 1),
                cantor_periodic_missing_digit_prefix(4 * n),
            ),
        ),
        CountermodelSpec(
            model_id="thue_morse_avoiding",
            gate0_class=GATE0_TARGET_COUNTEREXAMPLE,
            basis_scope="root",
            construction_kind="explicit_2_automatic_real",
            summary=(
                "2-automatic Thue-Morse avoiding real xi_TM(2, 3) (Mahler-Dekking transcendental, Bugeaud 2011 mu = 2, "
                "uses only hex digits {2, 3}; companion tau_TM in (16/257, 271/4352) avoids (1/16, 15/16))."
            ),
            applicability_notes=(
                "Refutes transcendence + mu = 2 implications toward universal visitation or non-2-automaticity. "
                "Higher-degree Mahler S-number status and Q-linear independence from {1, pi} are marked open_conjectured (`Q4`)."
            ),
            forcing_fn=None,
            properties={
                **archimedean_defaults,
                "represents_affine_pi": PROP_OPEN_CONJECTURED,
                "irrational_limit": PROP_ESTABLISHED_TRUE,
                "transcendental_limit": PROP_ESTABLISHED_TRUE,
                "optimal_mu_le_7_11": PROP_ESTABLISHED_TRUE,
                "mu_equals_2": PROP_ESTABLISHED_TRUE,
                "mahler_s_number": PROP_OPEN_CONJECTURED,
                "normal_non_pow2_bases": PROP_OPEN_CONJECTURED,
                "square_normal_base16": PROP_OPEN_CONJECTURED,
                "rational_seed_y0_zero": PROP_INAPPLICABLE,
                "wall_c_rational_forcing": PROP_INAPPLICABLE,
                "non_2_automatic": PROP_ESTABLISHED_FALSE,
                "omits_hex_word": PROP_ESTABLISHED_TRUE,
            },
            conclusion_status={
                CONCLUSION_UNIVERSAL_VISITATION: PROP_ESTABLISHED_FALSE,
                CONCLUSION_DELTA_1_16: PROP_ESTABLISHED_TRUE,  # xi_TM(2,3) fract lies in [2/15, 1/5] subset (1/16, 15/16)
                CONCLUSION_DELTA_1_18: PROP_ESTABLISHED_TRUE,
                CONCLUSION_MULTISHIFT_M4095_DELTA_1_18: PROP_INAPPLICABLE,
                CONCLUSION_NON_2_AUTOMATIC: PROP_ESTABLISHED_FALSE,
                CONCLUSION_UNIFORM_SINGLE_ANCHOR: PROP_INAPPLICABLE,
            },
            approximant_pair_fn=lambda n: (
                Fraction(1, 1),
                thue_morse_avoiding_xi_prefix(4 * n),
            ),
        ),
        CountermodelSpec(
            model_id="rational_sparse_block",
            gate0_class=GATE0_TARGET_COUNTEREXAMPLE,
            basis_scope="root",
            construction_kind="explicit_rational_member_and_scale_sequence",
            summary=(
                "Fixed sparse periodic rational member x_4 = 3 + 1/(16^4 - 1) for Gate 0 (and parametric "
                "scale sequence B_n / A_n = 3 + 1/(16^n - 1) -> 3 for Gate 1): ord_{16^n - 1}(16) = n "
                "while shifts visit {16^j / (16^n - 1)} subset (0, 1/15], hitting (1/16, 15/16) at j = n - 1 "
                "and avoiding [1/2, 1)."
            ),
            applicability_notes=(
                "Gate 0 properties apply to fixed family members x_m = 3 + 1/(16^m - 1) (m >= 2), which visit "
                "(1/16, 15/16) via 16^(m-1)/(16^m - 1) > 1/16 (`D3`) while failing universal visitation. "
                "Its Gate 1 `approximant_pair_fn` evaluates the distinct scale sequence x_n -> 3 to show "
                "large ord_{q_odd}(16) = n with <= n occupied cells."
            ),
            forcing_fn=None,
            properties={
                **archimedean_defaults,
                "represents_affine_pi": PROP_ESTABLISHED_FALSE,
                "irrational_limit": PROP_ESTABLISHED_FALSE,
                "transcendental_limit": PROP_ESTABLISHED_FALSE,
                "optimal_mu_le_7_11": PROP_INAPPLICABLE,
                "mu_equals_2": PROP_INAPPLICABLE,
                "mahler_s_number": PROP_ESTABLISHED_FALSE,
                "normal_non_pow2_bases": PROP_ESTABLISHED_FALSE,
                "square_normal_base16": PROP_ESTABLISHED_FALSE,
                "rational_seed_y0_zero": PROP_INAPPLICABLE,
                "wall_c_rational_forcing": PROP_INAPPLICABLE,
                "non_2_automatic": PROP_ESTABLISHED_FALSE,
                "omits_hex_word": PROP_ESTABLISHED_TRUE,
            },
            conclusion_status={
                CONCLUSION_UNIVERSAL_VISITATION: PROP_ESTABLISHED_FALSE,
                CONCLUSION_DELTA_1_16: PROP_ESTABLISHED_TRUE,
                CONCLUSION_DELTA_1_18: PROP_ESTABLISHED_TRUE,
                CONCLUSION_MULTISHIFT_M4095_DELTA_1_18: PROP_INAPPLICABLE,
                CONCLUSION_NON_2_AUTOMATIC: PROP_ESTABLISHED_FALSE,
                CONCLUSION_UNIFORM_SINGLE_ANCHOR: PROP_INAPPLICABLE,
            },
            approximant_pair_fn=lambda n: (
                Fraction((16 ** max(1, n)) - 1, 1),
                Fraction(3 * ((16 ** max(1, n)) - 1) + 1, 1),
            ),
        ),
        CountermodelSpec(
            model_id="null_4C",
            gate0_class=GATE0_FRAME_COUNTERMODEL,
            basis_scope="bbp",
            construction_kind="exact_rational_forcing",
            summary=(
                "Gate-1 null-BBP rational forcing 4C(n) with sum 0: shares all {1, 5} mod 8 "
                "top-octave prime poles with A(n) while S_n^(4C) stays in (0, 4/105] subset (0, 1/18) "
                "and accelerated windows collapse to 100% collisions."
            ),
            applicability_notes="Refutes BBP-frame invariants ignoring sum irrationality or relying only on 1 mod 4 top-octave poles.",
            forcing_fn=null_4C,
            properties={
                **archimedean_defaults,
                "represents_affine_pi": PROP_ESTABLISHED_FALSE,
                "irrational_limit": PROP_ESTABLISHED_FALSE,
                "transcendental_limit": PROP_ESTABLISHED_FALSE,
                "optimal_mu_le_7_11": PROP_INAPPLICABLE,
                "mu_equals_2": PROP_INAPPLICABLE,
                "mahler_s_number": PROP_ESTABLISHED_FALSE,
                "normal_non_pow2_bases": PROP_ESTABLISHED_FALSE,
                "square_normal_base16": PROP_ESTABLISHED_FALSE,
                "rational_seed_y0_zero": PROP_ESTABLISHED_TRUE,
                "wall_c_rational_forcing": PROP_ESTABLISHED_TRUE,
                "non_2_automatic": PROP_ESTABLISHED_FALSE,
                "omits_hex_word": PROP_ESTABLISHED_TRUE,
                "single_anchor_collapse": PROP_ESTABLISHED_TRUE,
            },
            conclusion_status={
                CONCLUSION_UNIVERSAL_VISITATION: PROP_ESTABLISHED_FALSE,
                CONCLUSION_DELTA_1_16: PROP_ESTABLISHED_FALSE,
                CONCLUSION_DELTA_1_18: PROP_ESTABLISHED_FALSE,
                CONCLUSION_MULTISHIFT_M4095_DELTA_1_18: PROP_ESTABLISHED_FALSE,
                CONCLUSION_NON_2_AUTOMATIC: PROP_ESTABLISHED_FALSE,
                CONCLUSION_UNIFORM_SINGLE_ANCHOR: PROP_ESTABLISHED_FALSE,
            },
            approximant_pair_fn=lambda n: (
                Fraction(1, 1),
                bbp_unscaled_partial_sum_rat(null_4C, 4 * n),
            ),
            partial_fraction_coeff_height=h_null_4c,
            single_anchor_collapse_profile={
                "collapse_quantifier": "eventual_all_anchors_from_r0",
                "collapse_r_start": 1,
                "collapse_r_end": None,
                "partial_fraction_coeff_height": h_null_4c,
                "certified_near_collision_floor": Fraction(1, 1),
                "certified_asymptotic_lower_limit": Fraction(1, 1),
            },
            finite_anchor_near_collision_ratios={
                1: Fraction(1, 1),
                2: Fraction(105, 105),
                3: Fraction(75855, 75855),
            },
        ),
        CountermodelSpec(
            model_id="wall_F",
            gate0_class=GATE0_FRAME_COUNTERMODEL,
            basis_scope="bbp",
            construction_kind="exact_rational_forcing",
            summary=(
                "Gate-2 completely monotone 13-pole forcing F(n) with rational sum 32/21: "
                "base-16 orbit {11/21, 8/21, 2/21} subset (1/16, 15/16) visits (1/16, 15/16) while "
                "avoiding (3/4, 7/8) and annihilating M_u = 4095 shift-3 visits to (1/18, 17/18)."
            ),
            applicability_notes=(
                "Satisfies raw delta_1_16 and delta_1_18 interior visitation (`D3`: {11/21, 8/21, 2/21} subset (1/16, 15/16)), "
                "while refuting universal_hex_visitation and multishift_m4095_delta_1_18_visitation (`wallCF_shift3_not_mem_Ioo`)."
            ),
            forcing_fn=wall_F,
            properties={
                **archimedean_defaults,
                "represents_affine_pi": PROP_ESTABLISHED_FALSE,
                "irrational_limit": PROP_ESTABLISHED_FALSE,
                "transcendental_limit": PROP_ESTABLISHED_FALSE,
                "optimal_mu_le_7_11": PROP_INAPPLICABLE,
                "mu_equals_2": PROP_INAPPLICABLE,
                "mahler_s_number": PROP_ESTABLISHED_FALSE,
                "normal_non_pow2_bases": PROP_ESTABLISHED_FALSE,
                "square_normal_base16": PROP_ESTABLISHED_FALSE,
                "rational_seed_y0_zero": PROP_ESTABLISHED_TRUE,
                "wall_c_rational_forcing": PROP_ESTABLISHED_TRUE,
                "non_2_automatic": PROP_ESTABLISHED_FALSE,
                "omits_hex_word": PROP_ESTABLISHED_TRUE,
                "single_anchor_collapse": PROP_ESTABLISHED_TRUE,
            },
            conclusion_status={
                CONCLUSION_UNIVERSAL_VISITATION: PROP_ESTABLISHED_FALSE,
                CONCLUSION_DELTA_1_16: PROP_ESTABLISHED_TRUE,
                CONCLUSION_DELTA_1_18: PROP_ESTABLISHED_TRUE,
                CONCLUSION_MULTISHIFT_M4095_DELTA_1_18: PROP_ESTABLISHED_FALSE,
                CONCLUSION_NON_2_AUTOMATIC: PROP_ESTABLISHED_FALSE,
                CONCLUSION_UNIFORM_SINGLE_ANCHOR: PROP_ESTABLISHED_FALSE,
            },
            approximant_pair_fn=lambda n: (
                Fraction(1, 1),
                bbp_unscaled_partial_sum_rat(wall_F, 4 * n),
            ),
            partial_fraction_coeff_height=h_wall_f,
            single_anchor_collapse_profile={
                "collapse_quantifier": "eventual_all_anchors_from_r0",
                "collapse_r_start": 2,
                "collapse_r_end": None,
                "partial_fraction_coeff_height": h_wall_f,
                "certified_near_collision_floor": Fraction(30, 105),  # >= 2/7 at H=16 for all r >= 2
                # D29: c = 32/21 has base-16 orbit 3-cycle {11/21, 8/21, 2/21} with minimum distinct
                # circular gap 3/21 = 1/7 > 1/16, and backward-difference tail decay
                # max_{0 <= t < L_r} 16^t |R_{N_r, k_r} - 16^(N_r) c| = O(16^(L_r) (16/15)^(k_r) / (N_r binom(N_r, k_r))) = o(1)
                # since 16^(1/5) sqrt(16/15) < 2; thus late-anchor near-collisions occur iff i == j (mod 3),
                # giving exact ratio (L_r - 3) / (3 * (L_r - 1)) -> 1/3 strictly from below.
                "certified_asymptotic_lower_limit": Fraction(1, 3),
            },
            finite_anchor_near_collision_ratios={
                1: Fraction(0, 1),
                2: Fraction(30, 105),
                3: Fraction(25155, 75855),
            },
        ),
        CountermodelSpec(
            model_id="tele_star",
            gate0_class=GATE0_FRAME_COUNTERMODEL,
            basis_scope="bbp",
            construction_kind="exact_rational_forcing",
            summary=(
                "Telescoping rational forcing A_*(n) = 16/(8n+1) - 1/(8n+9) (integer sum 16, S_n^* = 16^(n+1) - 1/(8n+9)): "
                "shares 5-adic shadow valuation -(2r+k) and 1/5^k grid while collapsing to 100% window collisions for anchors r >= 2 (0/1 at r = 1)."
            ),
            applicability_notes=(
                "Refutes 5-adic complete-period grid arguments lacking non-5-adic residual separation "
                "(100% window collisions for all anchors r >= 2; at r = 1, N_1 = 3, k_1 = 1, L_1 = 2 has circular "
                "shift separation 128/825 > 1/16, giving 0/1 collisions); "
                "for all n >= 2, fract(S_n^*) = 1 - 1/(8n+9) >= 24/25 > 17/18 and fract(16^n * 16) = 0."
            ),
            forcing_fn=tele_star,
            properties={
                **archimedean_defaults,
                "represents_affine_pi": PROP_ESTABLISHED_FALSE,
                "irrational_limit": PROP_ESTABLISHED_FALSE,
                "transcendental_limit": PROP_ESTABLISHED_FALSE,
                "optimal_mu_le_7_11": PROP_INAPPLICABLE,
                "mu_equals_2": PROP_INAPPLICABLE,
                "mahler_s_number": PROP_ESTABLISHED_FALSE,
                "normal_non_pow2_bases": PROP_ESTABLISHED_FALSE,
                "square_normal_base16": PROP_ESTABLISHED_FALSE,
                "rational_seed_y0_zero": PROP_ESTABLISHED_TRUE,
                "wall_c_rational_forcing": PROP_ESTABLISHED_TRUE,
                "non_2_automatic": PROP_ESTABLISHED_FALSE,
                "omits_hex_word": PROP_ESTABLISHED_TRUE,
                "single_anchor_collapse": PROP_ESTABLISHED_TRUE,
            },
            conclusion_status={
                CONCLUSION_UNIVERSAL_VISITATION: PROP_ESTABLISHED_FALSE,
                CONCLUSION_DELTA_1_16: PROP_ESTABLISHED_FALSE,
                CONCLUSION_DELTA_1_18: PROP_ESTABLISHED_FALSE,
                CONCLUSION_MULTISHIFT_M4095_DELTA_1_18: PROP_ESTABLISHED_FALSE,
                CONCLUSION_NON_2_AUTOMATIC: PROP_ESTABLISHED_FALSE,
                CONCLUSION_UNIFORM_SINGLE_ANCHOR: PROP_ESTABLISHED_FALSE,
            },
            approximant_pair_fn=lambda n: (
                Fraction(1, 1),
                bbp_unscaled_partial_sum_rat(tele_star, 4 * n),
            ),
            partial_fraction_coeff_height=h_tele,
            single_anchor_collapse_profile={
                "collapse_quantifier": "eventual_all_anchors_from_r0",
                "collapse_r_start": 2,
                "collapse_r_end": None,
                "partial_fraction_coeff_height": h_tele,
                "certified_near_collision_floor": Fraction(1, 1),
                "certified_asymptotic_lower_limit": Fraction(1, 1),
            },
            finite_anchor_near_collision_ratios={
                1: Fraction(0, 1),
                2: Fraction(105, 105),
                3: Fraction(75855, 75855),
            },
        ),
        CountermodelSpec(
            model_id="twist_RB",
            gate0_class=GATE0_FRAME_COUNTERMODEL,
            basis_scope="bbp",
            construction_kind="finite_scale_irrational_twist",
            summary=(
                "Finite-scale irrational-sum twist R_B(m) = 4C(m) + 16^(-100)(A(m) - 4C(m)): "
                "sum 16^(-100) pi, shares all {1, 5} mod 8 top-octave poles, "
                "and collapses on bounded single-anchor windows N_r + L_r < 100 (anchors r <= 2)."
            ),
            applicability_notes=(
                "Its 100% single-anchor collapse certificate applies ONLY to bounded anchors `anchor_r_min <= 2` "
                "(`N_r + L_r < 100`) over partial-fraction coefficient height `H_pf >= 2 * 16^100` "
                "(`c_7 = (16^100 - 1)/(2 * 16^100)`); at `r = 3` it also supplies the threshold-dependent "
                "finite witness `9513/75855` (`D36`), while its eventual cofinal visitation (`N >= 100`) "
                "is equivalent to pi."
            ),
            forcing_fn=rb_fn,
            properties={
                **pi_established_and_open_props,
                "rational_seed_y0_zero": PROP_ESTABLISHED_TRUE,
                "wall_c_rational_forcing": PROP_ESTABLISHED_TRUE,
                "single_anchor_collapse": PROP_ESTABLISHED_TRUE,
            },
            conclusion_status={
                **pi_open_conclusions,
                CONCLUSION_UNIFORM_SINGLE_ANCHOR: PROP_ESTABLISHED_FALSE,
            },
            approximant_pair_fn=lambda n: (
                Fraction(1, 1),
                bbp_unscaled_partial_sum_rat(rb_fn, 4 * n),
            ),
            partial_fraction_coeff_height=h_rb,
            single_anchor_collapse_profile={
                "collapse_quantifier": "finite_anchor_range",
                "collapse_r_start": 1,
                "collapse_r_end": 2,
                "partial_fraction_coeff_height": h_rb,
                "certified_near_collision_floor": Fraction(1, 1),
            },
            finite_anchor_near_collision_ratios={
                1: Fraction(1, 1),
                2: Fraction(105, 105),
                3: Fraction(9513, 75855),
            },
        ),
        CountermodelSpec(
            model_id="twist_pow3",
            gate0_class=GATE0_FRAME_COUNTERMODEL,
            basis_scope="bbp",
            construction_kind="congruence_matched_irrational_twist",
            summary=(
                "Power-of-3 twist R~_320(m) = 4C(m) + 3^(-320)(A(m) - 4C(m)): sum 3^(-320) pi "
                "with 3^320 == 1 (mod 256 * 5^2), matching r = 1 {2, 5}-adic cutoff direction a_1 = 9."
            ),
            applicability_notes=(
                "Its 100% single-anchor collapse certificate applies ONLY to bounded anchors `anchor_r_min <= 2` "
                "(`N_2 + L_2 = 93 < 320*log_16(3) ~= 126.8`, with exact 5-adic direction match `a_1 = 9` at `r = 1`; "
                "Cycle 6 uses `E = 200000` for `r = 3`) over partial-fraction coefficient height "
                "`H_pf >= 4 * 3^320 - 2` (`c_4 = -(4 * 3^320 - 2) / 3^320`); at `r = 3` it also supplies the "
                "threshold-dependent finite witness `9361/75855` (`D36`), while because `3^(-320) in Q^x` its "
                "eventual cofinal visitation is equivalent to pi."
            ),
            forcing_fn=r3_fn,
            properties={
                **pi_established_and_open_props,
                "rational_seed_y0_zero": PROP_ESTABLISHED_TRUE,
                "wall_c_rational_forcing": PROP_ESTABLISHED_TRUE,
                "single_anchor_collapse": PROP_ESTABLISHED_TRUE,
            },
            conclusion_status={
                **pi_open_conclusions,
                CONCLUSION_UNIFORM_SINGLE_ANCHOR: PROP_ESTABLISHED_FALSE,
            },
            approximant_pair_fn=lambda n: (
                Fraction(1, 1),
                bbp_unscaled_partial_sum_rat(r3_fn, 4 * n),
            ),
            partial_fraction_coeff_height=h_pow3,
            single_anchor_collapse_profile={
                "collapse_quantifier": "finite_anchor_range",
                "collapse_r_start": 1,
                "collapse_r_end": 2,
                "partial_fraction_coeff_height": h_pow3,
                "certified_near_collision_floor": Fraction(1, 1),
            },
            finite_anchor_near_collision_ratios={
                1: Fraction(1, 1),
                2: Fraction(105, 105),
                3: Fraction(9361, 75855),
            },
        ),
        CountermodelSpec(
            model_id="altered_seed_bbp",
            gate0_class=GATE0_FRAME_COUNTERMODEL,
            basis_scope="bbp",
            construction_kind="altered_real_seed_recurrence",
            summary=(
                "Exact BBP forcing A(n) with shifted real initial seed alpha = {(xi_TM(2,3) - pi)/16}: "
                "all positive iterates y_{n+1}^(alpha) = {16^n xi_TM(2,3)} - R(n) (n >= 0) stay in (1/18, 14/15)."
            ),
            applicability_notes=(
                "Refutes seed-blind dynamical arguments on y_{n+1} = fract(16 y_n + A(n)) that omit y_0 = 0. "
                "Higher-degree Mahler S-number status and Q-linear independence of xi_TM from {1, pi} are open_conjectured (`Q4`)."
            ),
            forcing_fn=bbp_A,
            properties={
                **archimedean_defaults,
                "represents_affine_pi": PROP_OPEN_CONJECTURED,
                "irrational_limit": PROP_ESTABLISHED_TRUE,
                "transcendental_limit": PROP_ESTABLISHED_TRUE,
                "optimal_mu_le_7_11": PROP_ESTABLISHED_TRUE,
                "mu_equals_2": PROP_ESTABLISHED_TRUE,
                "mahler_s_number": PROP_OPEN_CONJECTURED,
                "normal_non_pow2_bases": PROP_OPEN_CONJECTURED,
                "square_normal_base16": PROP_OPEN_CONJECTURED,
                "rational_seed_y0_zero": PROP_ESTABLISHED_FALSE,
                "wall_c_rational_forcing": PROP_ESTABLISHED_TRUE,
                "non_2_automatic": PROP_ESTABLISHED_FALSE,
                "omits_hex_word": PROP_ESTABLISHED_TRUE,
            },
            conclusion_status={
                CONCLUSION_UNIVERSAL_VISITATION: PROP_ESTABLISHED_FALSE,
                CONCLUSION_DELTA_1_16: PROP_ESTABLISHED_TRUE,
                CONCLUSION_DELTA_1_18: PROP_ESTABLISHED_TRUE,
                CONCLUSION_MULTISHIFT_M4095_DELTA_1_18: PROP_INAPPLICABLE,
                CONCLUSION_NON_2_AUTOMATIC: PROP_ESTABLISHED_FALSE,
                CONCLUSION_UNIFORM_SINGLE_ANCHOR: PROP_INAPPLICABLE,
            },
            approximant_pair_fn=None,
            partial_fraction_coeff_height=h_bbp_a,
        ),
        CountermodelSpec(
            model_id="decaying_dipole_D",
            gate0_class=GATE0_FRAME_COUNTERMODEL,
            basis_scope="bbp",
            construction_kind="lacunary_dipole_forcing",
            summary=(
                "Gate-4 decaying positive dipole D(m) with irrational sum 1/5 + sum_{k>=1} 16^(-(10k^2+k+1)): "
                "visits (1/18, 17/18) cofinally under M_u != 0 operators while avoiding [1/3, 1) for all n >= 0."
            ),
            applicability_notes=(
                "Violates universal_hex_visitation while satisfying delta_1_16, delta_1_18, and M_u = 4095 visitation. "
                "Irrationality is proved by non-periodicity of quadratic-gap digits; transcendence and Q-linear "
                "independence from {1, pi} are marked open_conjectured (`Q4`)."
            ),
            forcing_fn=decaying_dipole_D,
            properties={
                **archimedean_defaults,
                "represents_affine_pi": PROP_OPEN_CONJECTURED,
                "irrational_limit": PROP_ESTABLISHED_TRUE,
                "transcendental_limit": PROP_OPEN_CONJECTURED,
                "optimal_mu_le_7_11": PROP_OPEN_CONJECTURED,
                "mu_equals_2": PROP_OPEN_CONJECTURED,
                "mahler_s_number": PROP_OPEN_CONJECTURED,
                "normal_non_pow2_bases": PROP_OPEN_CONJECTURED,
                "square_normal_base16": PROP_OPEN_CONJECTURED,
                "rational_seed_y0_zero": PROP_ESTABLISHED_TRUE,
                "wall_c_rational_forcing": PROP_ESTABLISHED_FALSE,
                "non_2_automatic": PROP_OPEN_CONJECTURED,
                "omits_hex_word": PROP_ESTABLISHED_TRUE,
                "single_anchor_collapse": PROP_OPEN_CONJECTURED,
            },
            conclusion_status={
                CONCLUSION_UNIVERSAL_VISITATION: PROP_ESTABLISHED_FALSE,
                CONCLUSION_DELTA_1_16: PROP_ESTABLISHED_TRUE,
                CONCLUSION_DELTA_1_18: PROP_ESTABLISHED_TRUE,
                CONCLUSION_MULTISHIFT_M4095_DELTA_1_18: PROP_ESTABLISHED_TRUE,
                CONCLUSION_NON_2_AUTOMATIC: PROP_OPEN_CONJECTURED,
                CONCLUSION_UNIFORM_SINGLE_ANCHOR: PROP_INAPPLICABLE,
            },
            approximant_pair_fn=lambda n: (
                Fraction(1, 1),
                bbp_unscaled_partial_sum_rat(decaying_dipole_D, 4 * n),
            ),
        ),
        CountermodelSpec(
            model_id="collapsing_wronskian_impostor",
            gate0_class=GATE0_FRAME_COUNTERMODEL,
            basis_scope="pade",
            construction_kind="projective_non_collapse_sequence",
            summary=(
                "Scout S1 projective non-collapse impostor (A_n, B_n) = (n, 3n + 1) with integer limit 3: "
                "W_n = A_n B_{n+1} - A_{n+1} B_n = -1 != 0 yet B_n / A_n = 3 + 1/n -> 3."
            ),
            applicability_notes=(
                "Gate 0 conclusion statuses refer to the limiting integer target 3 ({16^k * 3} = 0); "
                "refutes inferring modulo-1 target dispersion from W_n != 0 alone."
            ),
            forcing_fn=None,
            properties={
                **archimedean_defaults,
                "represents_affine_pi": PROP_ESTABLISHED_FALSE,
                "irrational_limit": PROP_ESTABLISHED_FALSE,
                "transcendental_limit": PROP_ESTABLISHED_FALSE,
                "optimal_mu_le_7_11": PROP_INAPPLICABLE,
                "mu_equals_2": PROP_INAPPLICABLE,
                "mahler_s_number": PROP_ESTABLISHED_FALSE,
                "normal_non_pow2_bases": PROP_ESTABLISHED_FALSE,
                "square_normal_base16": PROP_ESTABLISHED_FALSE,
                "rational_seed_y0_zero": PROP_INAPPLICABLE,
                "wall_c_rational_forcing": PROP_INAPPLICABLE,
                "nonvanishing_consecutive_wronskian": PROP_ESTABLISHED_TRUE,
                "non_2_automatic": PROP_ESTABLISHED_FALSE,
                "omits_hex_word": PROP_ESTABLISHED_TRUE,
            },
            conclusion_status={
                CONCLUSION_UNIVERSAL_VISITATION: PROP_ESTABLISHED_FALSE,
                CONCLUSION_DELTA_1_16: PROP_ESTABLISHED_FALSE,
                CONCLUSION_DELTA_1_18: PROP_ESTABLISHED_FALSE,
                CONCLUSION_MULTISHIFT_M4095_DELTA_1_18: PROP_INAPPLICABLE,
                CONCLUSION_NON_2_AUTOMATIC: PROP_ESTABLISHED_FALSE,
                CONCLUSION_UNIFORM_SINGLE_ANCHOR: PROP_INAPPLICABLE,
            },
            approximant_pair_fn=lambda n: (Fraction(max(1, n), 1), Fraction(3 * max(1, n) + 1, 1)),
        ),
        CountermodelSpec(
            model_id="carlitz_fq_laurent",
            gate0_class=GATE0_CROSS_DOMAIN_ANALOGUE,
            basis_scope="carlitz",
            construction_kind="positive_characteristic_analogue",
            summary=(
                "Binary F_2((T^(-1))) Carlitz degree-indexed BBP analogue theta_{deg, F_2}: "
                "transcendental and non-2-automatic over F_2(T) with 2 <= mu <= 3 (for q >= 3, mu = q "
                "and odd q is parity-degenerate), sealed against 11-infinitude from transcendence + mu <= 3 alone."
            ),
            applicability_notes=(
                "Cross-domain F_2((T^(-1))) analogue only (both archimedean real-only exponent keys "
                "`optimal_mu_le_7_11` and `mu_equals_2` marked inapplicable, `function_field_mu_le_3_at_q2 = established_true`, "
                "`function_field_mu_equals_2_at_q2 = open_conjectured`, `Q4`, `D18`): triggers scrutiny warning without "
                "automatically rejecting real theorems."
            ),
            forcing_fn=None,
            properties={
                "represents_affine_pi": PROP_INAPPLICABLE,
                "irrational_limit": PROP_ESTABLISHED_TRUE,
                "transcendental_limit": PROP_ESTABLISHED_TRUE,
                "optimal_mu_le_7_11": PROP_INAPPLICABLE,
                "mu_equals_2": PROP_INAPPLICABLE,
                "mahler_s_number": PROP_INAPPLICABLE,
                "normal_non_pow2_bases": PROP_INAPPLICABLE,
                "square_normal_base16": PROP_INAPPLICABLE,
                "rational_seed_y0_zero": PROP_INAPPLICABLE,
                "wall_c_rational_forcing": PROP_INAPPLICABLE,
                "non_2_automatic": PROP_ESTABLISHED_TRUE,
                "omits_hex_word": PROP_INAPPLICABLE,
                "single_anchor_collapse": PROP_INAPPLICABLE,
                "nonvanishing_consecutive_wronskian": PROP_INAPPLICABLE,
                "carry_free_function_field": PROP_ESTABLISHED_TRUE,
                "function_field_mu_le_3_at_q2": PROP_ESTABLISHED_TRUE,
                "function_field_mu_equals_2_at_q2": PROP_OPEN_CONJECTURED,
            },
            conclusion_status={
                CONCLUSION_UNIVERSAL_VISITATION: PROP_INAPPLICABLE,
                CONCLUSION_DELTA_1_16: PROP_INAPPLICABLE,
                CONCLUSION_DELTA_1_18: PROP_INAPPLICABLE,
                CONCLUSION_MULTISHIFT_M4095_DELTA_1_18: PROP_INAPPLICABLE,
                CONCLUSION_NON_2_AUTOMATIC: PROP_ESTABLISHED_TRUE,
                CONCLUSION_UNIFORM_SINGLE_ANCHOR: PROP_INAPPLICABLE,
            },
            approximant_pair_fn=None,
            math_domain=MATH_DOMAIN_POSITIVE_CHAR_LAURENT,
        ),
    ]
    for spec in specs:
        if set(spec.properties.keys()) != STANDARD_GALLERY_PROPERTIES:
            missing = STANDARD_GALLERY_PROPERTIES - set(spec.properties.keys())
            extra = set(spec.properties.keys()) - STANDARD_GALLERY_PROPERTIES
            raise AssertionError(
                f"{spec.model_id}: property keys mismatch (missing={sorted(missing)}, extra={sorted(extra)})"
            )
        if set(spec.conclusion_status.keys()) != VALID_CONCLUSIONS:
            raise AssertionError(f"{spec.model_id}: incomplete conclusion_status keys")
    return {spec.model_id: spec for spec in specs}


def evaluate_gate0_predicate(
    predicate_name: str,
    predicate: Callable[[CountermodelSpec], bool | str],
    *,
    predicate_params: dict[str, Any] | None = None,
    target_conclusion: str = CONCLUSION_UNIVERSAL_VISITATION,
    conclusion_params: dict[str, Any] | None = None,
    target_model_id: str = "actual_pi_bbp",
    candidate_basis_scope: str = "all",
    gallery: dict[str, CountermodelSpec] | None = None,
) -> dict[str, Any]:
    """Evaluate a candidate implication `Premise(x) => target_conclusion(x)` across the gallery.

    - Validates `candidate_basis_scope` against `VALID_CANDIDATE_BASIS_SCOPES` (`D3`).
    - For `uniform_single_anchor_dispersion`, requires an explicit `conclusion_params`
      contract (`quantifier`, `anchor_r_min`, `unrestricted_coeff_height`,
      `max_coeff_height`, `max_near_collision_ratio`) before automatically rejecting
      any frame countermodel (`D3`).
    - Preserves four-valued statuses (`established_true`, `established_false`,
      `open_conjectured`, `inapplicable`) so unproved premises on pi are reported as
      `open_conjectured` rather than falsely asserted true.
    - Automatic rejection (`REJECTED_TARGET_COUNTEREXAMPLE` or `REJECTED_FRAME_COUNTERMODEL`)
      occurs ONLY when an in-scope countermodel has `Premise == established_true` AND
      resolved `conclusion_status == established_false`.
    """
    if target_conclusion not in VALID_CONCLUSIONS:
        raise ValueError(
            f"Unknown target_conclusion {target_conclusion!r}; choose from {sorted(VALID_CONCLUSIONS)}"
        )
    if candidate_basis_scope not in VALID_CANDIDATE_BASIS_SCOPES:
        raise ValueError(
            f"Unknown candidate_basis_scope {candidate_basis_scope!r}; "
            f"choose from {sorted(VALID_CANDIDATE_BASIS_SCOPES)}"
        )
    validated_params: dict[str, Any] | None = None
    if target_conclusion == CONCLUSION_UNIFORM_SINGLE_ANCHOR:
        if conclusion_params is not None:
            validated_params = _validate_single_anchor_params(conclusion_params)
    elif conclusion_params is not None:
        raise ValueError(
            f"conclusion_params is only supported for {CONCLUSION_UNIFORM_SINGLE_ANCHOR!r}"
        )

    models = gallery if gallery is not None else build_model_gallery()
    if target_model_id not in models:
        raise ValueError(f"Unknown target_model_id: {target_model_id}")

    target_spec = models[target_model_id]
    target_status = normalize_prop_status(predicate(target_spec))
    target_conclusion_status = _resolve_conclusion_status(
        target_spec, target_conclusion, validated_params
    )
    # I19, D23 & D26:
    # - `carlitz` requires a `positive_characteristic_laurent` target in `carlitz` scope (`D26`).
    # - Representation-free real scopes (`root`, `mahler`, `multiradix`) allow any `archimedean_real`
    #   target (including both `actual_pi_bbp` and `dalzell_lucas_pi` adapters, `I19`).
    # - Adapter-specific real scopes (`bbp`, `pade`) require an `archimedean_real` target in `("root", scope)`.
    if candidate_basis_scope == "all":
        target_scope_incompatible = False
    elif candidate_basis_scope == "carlitz":
        target_scope_incompatible = (
            target_spec.math_domain != MATH_DOMAIN_POSITIVE_CHAR_LAURENT
            or target_spec.basis_scope != "carlitz"
        )
    elif candidate_basis_scope in REPRESENTATION_FREE_REAL_SCOPES:
        target_scope_incompatible = target_spec.math_domain != MATH_DOMAIN_REAL
    else:
        target_scope_incompatible = (
            target_spec.math_domain != MATH_DOMAIN_REAL
            or target_spec.basis_scope not in ("root", candidate_basis_scope)
        )

    conclusion_scope_incompatible = (
        target_conclusion in BBP_FRAME_ONLY_CONCLUSIONS
        and candidate_basis_scope not in ("all", "bbp")
    )

    triggered_target_cex: list[str] = []
    triggered_frame_cex: list[str] = []
    triggered_analogues: list[str] = []
    supporting_models: list[str] = []
    unresolved_conclusion_models: list[str] = []
    inapplicable_conclusion_models: list[str] = []
    per_model: list[dict[str, Any]] = []

    for model_id, spec in models.items():
        if candidate_basis_scope != "all" and model_id != target_model_id:
            if candidate_basis_scope == "carlitz":
                # D34: Filter Carlitz-scoped non-target models strictly by the requested
                # positive-characteristic Laurent domain independently of `target_spec.math_domain`.
                if (
                    spec.math_domain != MATH_DOMAIN_POSITIVE_CHAR_LAURENT
                    or spec.basis_scope != "carlitz"
                ):
                    continue
            elif candidate_basis_scope in REPRESENTATION_FREE_REAL_SCOPES:
                # Q12: Representation-free real scopes (`root`, `mahler`, `multiradix`) screen
                # against every `archimedean_real` gallery member (including integer/rational-limit
                # controls such as `null_4C`, `tele_star`, and `collapsing_wronskian_impostor` whose
                # underlying real values refute universal interior visitation) while excluding
                # positive-characteristic Laurent analogues (`carlitz_fq_laurent`).
                if spec.math_domain != MATH_DOMAIN_REAL:
                    continue
            else:
                # Adapter-specific real scopes (`bbp`, `pade`): admit only `archimedean_real`
                # models in `("root", candidate_basis_scope)`.
                if (
                    spec.math_domain != MATH_DOMAIN_REAL
                    or spec.basis_scope not in ("root", candidate_basis_scope)
                ):
                    continue
        if model_id == target_model_id:
            # I29: Reuse the initial target evaluation so `predicate(target_spec)` runs once.
            p_status = target_status
            c_status = target_conclusion_status
        else:
            p_status = normalize_prop_status(predicate(spec))
            c_status = _resolve_conclusion_status(spec, target_conclusion, validated_params)
        per_model.append(
            {
                "model_id": model_id,
                "gate0_class": spec.gate0_class,
                "math_domain": spec.math_domain,
                "basis_scope": spec.basis_scope,
                "construction_kind": spec.construction_kind,
                "premise_status": p_status,
                "conclusion_status": c_status,
            }
        )
        if p_status != PROP_ESTABLISHED_TRUE or model_id == target_model_id:
            continue
        # D23: Symmetric domain separation: models from a different mathematical domain than
        # `target_spec` (in EITHER direction: Laurent series on a real target, or real numbers
        # such as `thue_morse_avoiding` on a `carlitz_fq_laurent` target) act exclusively as
        # cross-domain scrutiny warnings and NEVER auto-reject the target domain's theorem.
        if spec.math_domain != target_spec.math_domain or spec.gate0_class == GATE0_CROSS_DOMAIN_ANALOGUE:
            triggered_analogues.append(model_id)
        elif c_status == PROP_ESTABLISHED_FALSE:
            # D25: ANY in-scope same-domain model (`model_id != target_model_id`) with
            # `Premise == established_true` and `Conclusion == established_false`—including a
            # `target_reference` such as `actual_pi_bbp` when another model like `twist_RB` is
            # selected as target—is a demonstrated mathematical refutation and MUST reject!
            if spec.gate0_class == GATE0_TARGET_COUNTEREXAMPLE or (
                spec.gate0_class == GATE0_TARGET_REFERENCE
                and target_conclusion not in BBP_FRAME_ONLY_CONCLUSIONS
            ):
                triggered_target_cex.append(model_id)
            else:
                triggered_frame_cex.append(model_id)
        elif spec.gate0_class == GATE0_TARGET_REFERENCE and target_spec.gate0_class == GATE0_TARGET_REFERENCE:
            # Sibling target-reference adapter for the same constant `pi` (`actual_pi_bbp` vs.
            # `dalzell_lucas_pi`) without a demonstrated contradiction: record support if true,
            # without emitting a spurious unresolved/inapplicable countermodel warning against `pi`.
            if c_status == PROP_ESTABLISHED_TRUE:
                supporting_models.append(model_id)
        elif c_status == PROP_ESTABLISHED_TRUE:
            supporting_models.append(model_id)
        elif c_status == PROP_OPEN_CONJECTURED:
            unresolved_conclusion_models.append(model_id)
        else:
            inapplicable_conclusion_models.append(model_id)

    scope_scrutiny_models = unresolved_conclusion_models + inapplicable_conclusion_models

    # D16 & D34: Invalid target/conclusion invocations (`INAPPLICABLE_TARGET_CONCLUSION`,
    # `INCOMPATIBLE_CONCLUSION_BASIS_SCOPE`, `INCOMPATIBLE_TARGET_BASIS_SCOPE`) take precedence
    # over mathematical refutation verdicts so an incompatible scope/target request is never
    # misclassified as a valid mathematical counterexample. For valid target/scope contracts,
    # implication refutations (`Premise == true` and `Conclusion == false`) hold regardless
    # of whether `Premise(target)` is already proved or still open_conjectured.
    if target_conclusion_status == PROP_INAPPLICABLE:
        verdict = "INAPPLICABLE_TARGET_CONCLUSION"
        survives = False
    elif conclusion_scope_incompatible:
        verdict = "INCOMPATIBLE_CONCLUSION_BASIS_SCOPE"
        survives = False
    elif target_scope_incompatible:
        verdict = "INCOMPATIBLE_TARGET_BASIS_SCOPE"
        survives = False
    elif triggered_target_cex:
        verdict = "REJECTED_TARGET_COUNTEREXAMPLE"
        survives = False
    elif triggered_frame_cex:
        verdict = "REJECTED_FRAME_COUNTERMODEL"
        survives = False
    elif target_conclusion_status == PROP_ESTABLISHED_FALSE:
        verdict = "TARGET_CONCLUSION_ALREADY_FALSE"
        survives = False
    elif target_status == PROP_ESTABLISHED_FALSE:
        verdict = "SELF_REFUTED_ON_TARGET"
        survives = False
    elif target_status == PROP_INAPPLICABLE:
        verdict = "INAPPLICABLE_TARGET_PREMISE"
        survives = False
    elif target_status == PROP_OPEN_CONJECTURED:
        verdict = "UNRESOLVED_TARGET_PREMISE"
        survives = True
    elif triggered_analogues and scope_scrutiny_models:
        verdict = "PASS_WITH_ANALOGUE_AND_SCOPE_SCRUTINY"
        survives = True
    elif triggered_analogues:
        verdict = "PASS_WITH_ANALOGUE_WARNING"
        survives = True
    elif scope_scrutiny_models:
        verdict = "PASS_WITH_SCOPE_SCRUTINY"
        survives = True
    else:
        verdict = "PASS"
        survives = True

    single_anchor_geom = (
        dict(SINGLE_ANCHOR_COLLISION_GEOMETRY)
        if target_conclusion == CONCLUSION_UNIFORM_SINGLE_ANCHOR
        else None
    )

    return sanitize_large_ints(
        {
            "gate": "Gate 0",
            "predicate_name": predicate_name,
            "predicate_params": dict(predicate_params) if predicate_params is not None else None,
            "target_conclusion": target_conclusion,
            "conclusion_params": _serialize_single_anchor_params(validated_params),
            "single_anchor_geometry": single_anchor_geom,
            "target_model_id": target_model_id,
            "candidate_basis_scope": candidate_basis_scope,
            "target_status": target_status,
            "target_conclusion_status": target_conclusion_status,
            "target_holds": target_status == PROP_ESTABLISHED_TRUE,
            "survives_gate0": survives,
            "verdict": verdict,
            "triggered_target_counterexamples": triggered_target_cex,
            "triggered_frame_countermodels": triggered_frame_cex,
            "triggered_cross_domain_analogues": triggered_analogues,
            "supporting_conclusion_models": supporting_models,
            "unresolved_conclusion_models": unresolved_conclusion_models,
            "inapplicable_conclusion_models": inapplicable_conclusion_models,
            "out_of_conclusion_scope_models": scope_scrutiny_models,
            "evaluations": per_model,
        }
    )


def top_octave_1_5_mod8_pole_survival(fn: Callable[[int], Fraction], n: int = 78) -> bool:
    """Check whether >= 90% of {1, 5} mod 8 primes in (4n+3, 8n+5] divide den(R_{n, n//2})."""
    k = n // 2
    r_nk = bbp_accel_shadow_rat(fn, n, k)
    elig = [p for p in range(4 * n + 4, 8 * n + 6) if (p % 8 in (1, 5)) and isprime(p)]
    if not elig:
        return False
    surv = sum(1 for p in elig if r_nk.denominator % p == 0)
    return surv * 10 >= len(elig) * 9


def evaluate_approximant_window(
    a_n: Fraction,
    b_n: Fraction,
    *,
    target_r: Fraction = Fraction(1, 1),
    target_s: Fraction = Fraction(0, 1),
    eta: Fraction = Fraction(1, 64),
    word_depth: int = 1,
    max_shift_scan: int = 128,
    prefer_gp: bool = True,
) -> dict[str, Any]:
    """Run the parameterized Scout S1 Gate 1 exact-arithmetic scale/window probe at one scale."""
    target_r, target_s = _validate_affine_target(target_r, target_s)
    a_n = Fraction(a_n)
    b_n = Fraction(b_n)
    eta = Fraction(eta)
    if a_n == 0:
        raise ValueError("Linear-form coefficient A_n must be nonzero")
    if not (Fraction(0, 1) < eta < Fraction(1, 2)):
        raise ValueError("Interior error margin eta must lie in (0, 1/2)")
    _require_int(word_depth, "word_depth", min_value=1)
    _require_int(max_shift_scan, "max_shift_scan", min_value=0)

    approx = b_n / a_n
    p_n, q_n = approx.numerator, approx.denominator
    a_2, q_odd, preperiod = dyadic_odd_split(q_n)
    ord_16, ord_receipt = multiplicative_order(16, q_odd, prefer_gp=prefer_gp)

    hex_digits = max(32, max_shift_scan + 16)
    theta_lo, theta_hi, pi_receipt = certified_affine_pi_interval(
        r=target_r, s=target_s, hex_digits=hex_digits
    )

    err_hi = max(abs(approx - theta_lo), abs(approx - theta_hi))
    err_lo = (
        Fraction(0, 1)
        if (theta_lo <= approx <= theta_hi)
        else min(abs(approx - theta_lo), abs(approx - theta_hi))
    )

    horizon = -1
    boundary_undecided = False
    stopped_by_error = False
    for t in range(max_shift_scan + 1):
        scale = 16 ** t
        if scale * err_hi < eta:
            horizon = t
        elif scale * err_lo >= eta:
            stopped_by_error = True
            break
        else:
            boundary_undecided = True
            break
    horizon_scan_truncated = (
        horizon == max_shift_scan and not stopped_by_error and not boundary_undecided
    )

    usable_len = max(0, horizon - preperiod + 1) if horizon >= preperiod else 0
    resolution_h = 16 ** word_depth

    if usable_len > 0:
        r_start = (Fraction(16, 1) ** preperiod) * approx
        dispersion = rat_hex_near_collision_count(r_start, usable_len, resolution_h)
        total_pairs = dispersion["total_pairs"]
        unif_same_cell = float(Fraction(total_pairs, resolution_h))
        unif_near = float(Fraction(2 * total_pairs, resolution_h))
    else:
        dispersion = {
            "occupied_cells": 0,
            "same_cell_collisions": 0,
            "near_collisions": 0,
            "total_pairs": 0,
        }
        unif_same_cell = 0.0
        unif_near = 0.0

    log_q_odd = math.log(q_odd) if q_odd > 1 else 0.0
    gain_log = math.log(16.0) * usable_len
    coverage_fraction = float(Fraction(dispersion["occupied_cells"], resolution_h))

    return sanitize_large_ints(
        {
            "p_n": format_exact_rational(p_n),
            "q_n": format_exact_rational(q_n),
            "certified_abs_error_lo": format_exact_rational(err_lo),
            "certified_abs_error_hi": format_exact_rational(err_hi),
            "dyadic_valuation_a_n": a_2,
            "q_n_odd": format_exact_rational(q_odd),
            "log_q_n_odd": round(log_q_odd, 6),
            "preperiod_t0": preperiod,
            "ord_q_odd_16": ord_16,
            "certified_horizon_T": horizon,
            "max_shift_scan": max_shift_scan,
            "horizon_scan_truncated": horizon_scan_truncated,
            "boundary_undecided": boundary_undecided,
            "usable_window_length_L": usable_len,
            "resolution_H": format_exact_int(resolution_h),
            "occupied_cells": dispersion["occupied_cells"],
            "cell_coverage_ratio": round(coverage_fraction, 6),
            "same_cell_collisions": dispersion["same_cell_collisions"],
            "uniform_same_cell_benchmark": round(unif_same_cell, 4),
            "rat_hex_near_collisions": dispersion["near_collisions"],
            "uniform_near_collision_benchmark": round(unif_near, 4),
            "window_minus_preperiod_slack": horizon - preperiod if horizon >= 0 else -preperiod - 1,
            "gain_log16_L": round(gain_log, 6),
            "oracle_receipts": [ord_receipt.to_dict(), pi_receipt.to_dict()],
        }
    )


def extract_pair_and_receipts(
    pair_out: tuple[Any, ...],
) -> tuple[Fraction, Fraction, list[dict[str, Any]]]:
    """Unpack `(a_n, b_n)` or `(a_n, b_n, receipt_or_receipts)` preserving generator receipts (`D8`, `D17`)."""
    if len(pair_out) == 2:
        a_n, b_n = pair_out
        return Fraction(a_n), Fraction(b_n), []
    if len(pair_out) == 3:
        a_n, b_n, extra = pair_out
        if extra is None:
            return Fraction(a_n), Fraction(b_n), []
        if isinstance(extra, OracleReceipt):
            return Fraction(a_n), Fraction(b_n), [extra.to_dict()]
        if isinstance(extra, dict):
            return Fraction(a_n), Fraction(b_n), [dict(extra)]
        out_recs = [
            r.to_dict() if isinstance(r, OracleReceipt) else dict(r)
            for r in extra
        ]
        return Fraction(a_n), Fraction(b_n), out_recs
    raise ValueError(f"pair_fn must return a 2-tuple or 3-tuple, got length {len(pair_out)}")


def evaluate_approximant_family_gate1(
    family_name: str,
    pair_fn: Callable[[int], tuple[Any, ...]],
    scales: Sequence[int],
    *,
    target_r: Fraction = Fraction(1, 1),
    target_s: Fraction = Fraction(0, 1),
    eta: Fraction = Fraction(1, 64),
    word_depth: int = 1,
    max_shift_scan: int = 128,
    prefer_gp: bool = True,
) -> dict[str, Any]:
    """Evaluate a parametric approximant family (A_n, B_n) across one or more strictly increasing positive scales (`I25`)."""
    target_r, target_s = _validate_affine_target(target_r, target_s)
    _require_int(word_depth, "word_depth", min_value=1)
    _require_int(max_shift_scan, "max_shift_scan", min_value=0)
    if not scales:
        raise ValueError("scales must be non-empty")
    ordered_scales: list[int] = []
    for s in scales:
        if isinstance(s, bool) or not isinstance(s, int) or s < 1:
            raise ValueError(f"Each scale must be an int >= 1, got {s!r}")
        ordered_scales.append(s)
    if any(ordered_scales[i] >= ordered_scales[i + 1] for i in range(len(ordered_scales) - 1)):
        raise ValueError("scales must be strictly increasing")
    pairs: list[tuple[Fraction, Fraction]] = []
    scale_rows: list[dict[str, Any]] = []
    for n in ordered_scales:
        a_f, b_f, pair_receipts = extract_pair_and_receipts(pair_fn(n))
        pairs.append((a_f, b_f))
        row = evaluate_approximant_window(
            a_f,
            b_f,
            target_r=target_r,
            target_s=target_s,
            eta=eta,
            word_depth=word_depth,
            max_shift_scan=max_shift_scan,
            prefer_gp=prefer_gp,
        )
        if pair_receipts:
            row["oracle_receipts"] = pair_receipts + list(row["oracle_receipts"])
        row["scale_n"] = n
        scale_rows.append(row)

    adjacent_wronskians: list[dict[str, Any]] = []
    for idx in range(len(pairs) - 1):
        w_info, w_rec = exact_wronskian_and_rank([pairs[idx], pairs[idx + 1]])
        adjacent_wronskians.append(
            {
                "scales": [scales[idx], scales[idx + 1]],
                "is_consecutive_step": (scales[idx + 1] - scales[idx] == 1),
                "rank": w_info["rank"],
                "wronskian_det": w_info["determinant"],
                "cleared_row_gcds": [format_exact_int(g) for g in w_info["cleared_row_gcds"]],
                "nonvanishing": w_info["nonvanishing_determinant"],
                "oracle_receipt": w_rec.to_dict(),
            }
        )

    if len(scale_rows) >= 2:
        dn = ordered_scales[-1] - ordered_scales[0]
        dl = scale_rows[-1]["usable_window_length_L"] - scale_rows[0]["usable_window_length_L"]
        empirical_slack_delta: float | None = round(math.log(16.0) * (dl / dn), 6)
        all_wronskians_nonzero: bool | None = all(
            bool(w["nonvanishing"]) for w in adjacent_wronskians
        )
    else:
        # I25: Report multi-scale comparison fields as unavailable (`None`) on single-scale diagnostics.
        empirical_slack_delta = None
        all_wronskians_nonzero = None

    any_truncated = any(bool(r["horizon_scan_truncated"]) for r in scale_rows)
    max_occupied = max(r["occupied_cells"] for r in scale_rows)

    return sanitize_large_ints(
        {
            "gate": "Gate 1",
            "family_name": family_name,
            "scales": ordered_scales,
            "target_affine_pi": {
                "r": format_exact_rational(target_r),
                "s": format_exact_rational(target_s),
            },
            "eta": format_exact_rational(Fraction(eta)),
            "word_depth": word_depth,
            "any_horizon_scan_truncated": any_truncated,
            "all_adjacent_wronskians_nonzero": all_wronskians_nonzero,
            "max_occupied_cells": max_occupied,
            "empirical_window_growth_slack_delta": empirical_slack_delta,
            "adjacent_scale_wronskians": adjacent_wronskians,
            "scale_diagnostics": scale_rows,
        }
    )


def evaluate_padic_shadow_profile(
    anchor_orders: Sequence[int] = (1, 2),
) -> dict[str, Any]:
    """Run exact 5-adic valuation and accelerated-shadow collision diagnostics across all 6 Wall-C BBP models (`I21`)."""
    if not anchor_orders:
        raise ValueError("anchor_orders must be non-empty")
    for r in anchor_orders:
        _require_int(r, "anchor_order")
        if r not in (1, 2, 3):
            raise ValueError(
                f"Unsupported 5-adic anchor order r={r}; supported offline diagnostic anchors are 1, 2, 3"
            )
    gallery = build_model_gallery()
    bbp_ids = ["actual_pi_bbp", "null_4C", "wall_F", "tele_star", "twist_RB", "twist_pow3"]
    rows: list[dict[str, Any]] = []
    for r in anchor_orders:
        n_r = ((5 ** (2 * r)) - 1) // 8
        k_r = n_r // 2
        l_r = max(2, n_r // 5)
        h_r = 16
        for mid in bbp_ids:
            spec = gallery[mid]
            assert spec.forcing_fn is not None
            shadow = bbp_accel_shadow_rat(spec.forcing_fn, n_r, k_r)
            v5_val, v5_rec = padic_valuation(shadow, 5) if shadow != 0 else (0, None)
            disp = rat_hex_near_collision_count(shadow, l_r, h_r)
            rows.append(
                {
                    "anchor_r": r,
                    "N_r": n_r,
                    "k_r": k_r,
                    "L_r": l_r,
                    "H_r": h_r,
                    "model_id": mid,
                    "gate0_class": spec.gate0_class,
                    "v5_shadow": v5_val,
                    "occupied_16_cells": disp["occupied_cells"],
                    "near_collisions": disp["near_collisions"],
                    "total_pairs": disp["total_pairs"],
                    "oracle_receipt": v5_rec.to_dict() if v5_rec is not None else None,
                }
            )
    return {
        "gate": "Gate 1",
        "probe": "gate1-padic-profile",
        "anchor_orders": list(anchor_orders),
        "rows": rows,
    }
