# Copyright (c) 2026 Adam Feuer. All rights reserved.
# SPDX-License-Identifier: MIT
"""Non-scalarized finite-scale eligibility + Gate 1 fitness evaluator for evolutionary search.

Wires candidate rational / period-integral constructions to `tools/gate_harness`
exact-arithmetic and SymPy/mpmath oracles:
- Separates finite-scale numerical ineligibility (`gate0_rejected`, without conflating
  numerical screening with `Gate 0` countermodel-gallery survival) from `timeout`,
  `resource_limit`, and `execution_error` infrastructure outcomes (`D4`, `D5`).
- Enforces finite-scale certified error contraction across the sampled scales plus one
  sentinel scale (excluding non-converging sequences like `(n, 3n+1)` at default scales
  `(1, 2, 3)` + sentinel `5` and `eta = 1/64`, while noting per `I18` that a single
  finite sentinel is NOT an asymptotic convergence proof—for instance `(n, 3n+1)` passes
  at scales `(3, 5)` + sentinel `7` under `eta = 1/16` because `|3 + 1/n - pi|` happens
  to contract from `3 -> 5 -> 7` before plateauing at `|3 - pi| ~= 0.14159`, which is
  why all-scale `A_n != 0`, `log 2`-cancellation, target convergence, and asymptotic
  dispersion remain explicit unproved `open_obligations`, `D4`, `I18`).
- Enforces streaming output caps, process-group cleanup, denominator-power caps, and
  single end-to-end deadlines (`D5`), while preserving complete replayable receipts on
  both passing and rejected candidates (`D8`).
"""

from __future__ import annotations

from dataclasses import dataclass
import errno
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import signal
import subprocess
import sys
import time
from typing import Any, Callable, Sequence

import sympy as sp

from tools.gate_harness.models import (
    evaluate_approximant_family_gate1,
    extract_pair_and_receipts,
)
from tools.gate_harness.oracles import (
    FINITE_EVIDENCE_CAVEAT,
    MAX_DENOM_POWER,
    OracleResourceLimitError,
    _validate_affine_target,
    certified_affine_pi_interval,
    dyadic_odd_split,
    format_exact_int,
    format_exact_rational,
    parse_exact_int,
    parse_exact_rational,
    rational_period_integral_pi,
    run_bounded_subprocess,
    sanitize_large_ints,
)

VALID_KERNEL_FAMILIES = ("dalzell_power4", "even_jacobi")

STATUS_ELIGIBLE = "eligible"
STATUS_GATE0_REJECTED = "gate0_rejected"
STATUS_INCONCLUSIVE = "inconclusive_numerical"
STATUS_TIMEOUT = "timeout"
STATUS_RESOURCE_LIMIT = "resource_limit"
STATUS_EXECUTION_ERROR = "execution_error"

MAX_ADAPTIVE_SHIFT_SCAN = 2048
MAX_CONTRACTION_HEX_DIGITS = 1024
MAX_REPLAY_POLY_DEGREE = 512

INFRASTRUCTURE_FAILURE_STATUSES = frozenset(
    {STATUS_TIMEOUT, STATUS_RESOURCE_LIMIT, STATUS_EXECUTION_ERROR}
)


def canonicalize_weight_coeffs(coeffs: Sequence[int]) -> tuple[int, ...]:
    """Strip trailing zeros, divide by GCD, and normalize leading nonzero sign > 0."""
    trimmed = list(coeffs)
    while len(trimmed) > 1 and trimmed[-1] == 0:
        trimmed.pop()
    if all(c == 0 for c in trimmed):
        return (1,)
    g = 0
    for c in trimmed:
        g = math.gcd(g, abs(c))
    if g > 1:
        trimmed = [c // g for c in trimmed]
    first_nz = next(c for c in trimmed if c != 0)
    if first_nz < 0:
        trimmed = [-c for c in trimmed]
    return tuple(trimmed)


@dataclass(frozen=True)
class PeriodIntegralCandidate:
    """Parametric Scout S1 rational period-integral family on [0, 1].

    - `dalzell_power4` (requires `b_slope == 0 and b_offset == 0`):
      I_n = int_0^1 x^(4 * a_n) * (1 - x)^(4 * a_n) * P(x^2) / (1 + x^2)^(m_n) dx
      where a_n = a_slope * n + a_offset, m_n = denom_slope * n + denom_offset.
    - `even_jacobi` (requires `b_slope >= 1 or b_offset >= 1`):
      I_n = int_0^1 x^(2 * a_n) * (1 - x^2)^(b_n) * P(x^2) / (1 + x^2)^(m_n) dx
      where a_n = a_slope * n + a_offset, b_n = b_slope * n + b_offset,
      m_n = denom_slope * n + denom_offset (identically log(2)-free for all m_n >= 1).
    """

    candidate_id: str
    kernel_family: str
    a_slope: int
    a_offset: int
    b_slope: int
    b_offset: int
    denom_slope: int
    denom_offset: int
    weight_even_coeffs: tuple[int, ...]

    def __post_init__(self) -> None:
        if self.kernel_family not in VALID_KERNEL_FAMILIES:
            raise ValueError(f"Unknown kernel_family: {self.kernel_family!r}")
        if self.a_slope < 1 or self.a_offset < 0:
            raise ValueError("Require a_slope >= 1 and a_offset >= 0")
        if self.b_slope < 0 or self.b_offset < 0:
            raise ValueError("Require b_slope >= 0 and b_offset >= 0")
        if self.kernel_family == "dalzell_power4" and (self.b_slope != 0 or self.b_offset != 0):
            raise ValueError("dalzell_power4 does not use b_slope/b_offset; both must be 0")
        if self.kernel_family == "even_jacobi" and (self.b_slope == 0 and self.b_offset == 0):
            raise ValueError("even_jacobi requires b_slope >= 1 or b_offset >= 1")
        if self.denom_slope < 0 or self.denom_offset < 1:
            raise ValueError("Require denom_slope >= 0 and denom_offset >= 1")
        if not self.weight_even_coeffs or all(c == 0 for c in self.weight_even_coeffs):
            raise ValueError("weight_even_coeffs must contain at least one nonzero integer")

    def to_dict(self) -> dict[str, Any]:
        return {
            "candidate_id": self.candidate_id,
            "kernel_family": self.kernel_family,
            "a_slope": format_exact_int(self.a_slope),
            "a_offset": format_exact_int(self.a_offset),
            "b_slope": format_exact_int(self.b_slope),
            "b_offset": format_exact_int(self.b_offset),
            "denom_slope": format_exact_int(self.denom_slope),
            "denom_offset": format_exact_int(self.denom_offset),
            "weight_even_coeffs": [format_exact_int(c) for c in self.weight_even_coeffs],
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> PeriodIntegralCandidate:
        return cls(
            candidate_id=str(data["candidate_id"]),
            kernel_family=str(data["kernel_family"]),
            a_slope=parse_exact_int(data["a_slope"]),
            a_offset=parse_exact_int(data["a_offset"]),
            b_slope=parse_exact_int(data["b_slope"]),
            b_offset=parse_exact_int(data["b_offset"]),
            denom_slope=parse_exact_int(data["denom_slope"]),
            denom_offset=parse_exact_int(data["denom_offset"]),
            weight_even_coeffs=tuple(parse_exact_int(c) for c in data["weight_even_coeffs"]),
        )


@dataclass(frozen=True)
class FitnessVector:
    """Non-scalarized multi-coordinate evaluation vector for an evaluated candidate.

    Note on 2x2 Wronskians (`D4`, `D33`): for distinct reduced approximants B_n / A_n
    with A_n != 0, adjacent 2x2 rational determinants W_n = A_n B_{n+1} - A_{n+1} B_n
    are automatically nonzero; genuine algebraic discrimination uses `max_cleared_row_gcd`
    (for each rational row (A_n, B_n), the integer GCD g_n of the denominator-cleared row
    L_n * (A_n, B_n) with L_n = lcm(den(A_n), den(B_n)), so g_n divides the cleared integer
    determinant |L_n * L_{n+1} * W_n| rather than the unscaled rational determinant W_n
    retained in the receipt—coinciding with |W_n| when A_n, B_n in Z so L_n = 1),
    certified monotone target contraction including a sentinel holdout scale,
    `terminal_cell_coverage_ratio`, `order_to_window_ratio`, and the window/odd-denominator
    slack coordinates.
    """

    finite_scale_eligible: bool
    rejection_or_error_reason: str | None
    target_pinning_mode: str
    sentinel_contraction_verified: bool
    all_adjacent_wronskians_nonzero: bool
    min_wronskian_rank: int
    max_cleared_row_gcd: int
    last_ord_q_odd_16: int
    last_usable_window_L: int
    order_to_window_ratio: float
    max_occupied_cells: int
    terminal_cell_coverage_ratio: float
    last_near_collisions: int
    empirical_window_slack_delta: float
    net_odd_denom_slack_delta: float
    terminal_dyadic_valuation: int

    def lexicographic_key_within_bucket(self) -> tuple[Any, ...]:
        """Documented lexicographic priority order used ONLY within a single MAP-Elites cell:

        1. `finite_scale_eligible` (hard filter: sampled target pinning + sentinel error contraction + occupied cells)
        2. `net_odd_denom_slack_delta` (Gain - odd-denominator Loss per unit scale)
        3. `empirical_window_slack_delta` (post-preperiod usable shift-window growth)
        4. `terminal_cell_coverage_ratio` (occupied 16^w-cells / 16^w on J_n(eta))
        5. `-last_near_collisions` (fewer circular near-collisions on J_n(eta))
        6. `min(order_to_window_ratio, 64.0)` (capped multiplicative-order ratio so sparse high-order traps cannot dominate)
        7. `-max_cleared_row_gcd` (smaller unreduced linear-form integer cancellation)
        """
        return (
            1 if self.finite_scale_eligible else 0,
            round(self.net_odd_denom_slack_delta, 6),
            round(self.empirical_window_slack_delta, 6),
            round(self.terminal_cell_coverage_ratio, 6),
            -self.last_near_collisions,
            round(min(self.order_to_window_ratio, 64.0), 6),
            -self.max_cleared_row_gcd,
        )

    def to_dict(self) -> dict[str, Any]:
        return sanitize_large_ints(
            {
                "finite_scale_eligible": self.finite_scale_eligible,
                "gallery_screen_status": "not_evaluated_by_numeric_evaluator",
                "rejection_or_error_reason": self.rejection_or_error_reason,
                "target_pinning_mode": self.target_pinning_mode,
                "sentinel_contraction_verified": self.sentinel_contraction_verified,
                "all_adjacent_wronskians_nonzero": self.all_adjacent_wronskians_nonzero,
                "min_wronskian_rank": self.min_wronskian_rank,
                "max_cleared_row_gcd": format_exact_int(self.max_cleared_row_gcd),
                "last_ord_q_odd_16": self.last_ord_q_odd_16,
                "last_usable_window_L": self.last_usable_window_L,
                "order_to_window_ratio": self.order_to_window_ratio,
                "max_occupied_cells": self.max_occupied_cells,
                "terminal_cell_coverage_ratio": self.terminal_cell_coverage_ratio,
                "last_near_collisions": self.last_near_collisions,
                "empirical_window_slack_delta": self.empirical_window_slack_delta,
                "net_odd_denom_slack_delta": self.net_odd_denom_slack_delta,
                "terminal_dyadic_valuation": self.terminal_dyadic_valuation,
            }
        )

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> FitnessVector:
        return cls(
            finite_scale_eligible=bool(data["finite_scale_eligible"]),
            rejection_or_error_reason=data.get("rejection_or_error_reason"),
            target_pinning_mode=str(data["target_pinning_mode"]),
            sentinel_contraction_verified=bool(data["sentinel_contraction_verified"]),
            all_adjacent_wronskians_nonzero=bool(data["all_adjacent_wronskians_nonzero"]),
            min_wronskian_rank=parse_exact_int(data["min_wronskian_rank"]),
            max_cleared_row_gcd=parse_exact_int(data["max_cleared_row_gcd"]),
            last_ord_q_odd_16=parse_exact_int(data["last_ord_q_odd_16"]),
            last_usable_window_L=parse_exact_int(data["last_usable_window_L"]),
            order_to_window_ratio=float(data["order_to_window_ratio"]),
            max_occupied_cells=parse_exact_int(data["max_occupied_cells"]),
            terminal_cell_coverage_ratio=float(data["terminal_cell_coverage_ratio"]),
            last_near_collisions=parse_exact_int(data["last_near_collisions"]),
            empirical_window_slack_delta=float(data["empirical_window_slack_delta"]),
            net_odd_denom_slack_delta=float(data["net_odd_denom_slack_delta"]),
            terminal_dyadic_valuation=parse_exact_int(data["terminal_dyadic_valuation"]),
        )


@dataclass(frozen=True)
class CandidateEvaluation:
    """Complete, replayable evaluation record for an archive entry or rejection."""

    candidate_id: str
    evaluation_status: str
    basis_family: str
    denominator_bucket: str
    candidate_spec: dict[str, Any]
    fitness: FitnessVector
    elapsed_sec: float
    gate1_summary: dict[str, Any] | None
    evaluation_context: dict[str, Any] | None = None
    sampled_pairs: list[dict[str, Any]] | None = None
    period_integral_receipts: list[dict[str, Any]] | None = None
    sentinel_contraction: dict[str, Any] | None = None
    open_obligations: list[str] | None = None
    effective_rlimits: dict[str, bool] | None = None
    caveat: str = FINITE_EVIDENCE_CAVEAT

    @property
    def archive_cell(self) -> tuple[str, str]:
        return (self.basis_family, self.denominator_bucket)

    def to_dict(self) -> dict[str, Any]:
        return sanitize_large_ints(
            {
                "candidate_id": self.candidate_id,
                "evaluation_status": self.evaluation_status,
                "basis_family": self.basis_family,
                "denominator_bucket": self.denominator_bucket,
                "archive_cell": list(self.archive_cell),
                "candidate_spec": self.candidate_spec,
                "evaluation_context": self.evaluation_context,
                "sampled_pairs": self.sampled_pairs,
                "fitness": self.fitness.to_dict(),
                "elapsed_sec": round(self.elapsed_sec, 6),
                "gate1_summary": self.gate1_summary,
                "period_integral_receipts": self.period_integral_receipts,
                "sentinel_contraction": self.sentinel_contraction,
                "open_obligations": self.open_obligations or [],
                "effective_rlimits": self.effective_rlimits,
                "caveat": self.caveat,
            }
        )

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> CandidateEvaluation:
        return cls(
            candidate_id=str(data["candidate_id"]),
            evaluation_status=str(data["evaluation_status"]),
            basis_family=str(data["basis_family"]),
            denominator_bucket=str(data["denominator_bucket"]),
            candidate_spec=dict(data["candidate_spec"]),
            evaluation_context=data.get("evaluation_context"),
            sampled_pairs=data.get("sampled_pairs"),
            fitness=FitnessVector.from_dict(data["fitness"]),
            elapsed_sec=float(data["elapsed_sec"]),
            gate1_summary=data.get("gate1_summary"),
            period_integral_receipts=data.get("period_integral_receipts"),
            sentinel_contraction=data.get("sentinel_contraction"),
            open_obligations=list(data.get("open_obligations") or []),
            effective_rlimits=data.get("effective_rlimits"),
            caveat=str(data.get("caveat", FINITE_EVIDENCE_CAVEAT)),
        )


def classify_denominator_bucket(dyadic_a_n: int) -> str:
    if dyadic_a_n == 0:
        return "odd_denom"
    if dyadic_a_n <= 8:
        return "low_dyadic"
    return "high_dyadic"


def _build_numerator_coeffs(
    candidate: PeriodIntegralCandidate,
    scale_n: int,
    max_poly_degree: int,
    max_denom_power: int = MAX_DENOM_POWER,
) -> tuple[list[int], int]:
    a_n = candidate.a_slope * scale_n + candidate.a_offset
    m_n = candidate.denom_slope * scale_n + candidate.denom_offset
    if m_n > max_denom_power:
        raise OracleResourceLimitError(
            f"Denominator power m_n={format_exact_int(m_n)} at scale n={format_exact_int(scale_n)} exceeds cap {format_exact_int(max_denom_power)}"
        )
    weight_deg_x = 2 * (len(candidate.weight_even_coeffs) - 1)

    if candidate.kernel_family == "dalzell_power4":
        total_deg = 8 * a_n + weight_deg_x
    else:
        b_n = candidate.b_slope * scale_n + candidate.b_offset
        if b_n < 1:
            raise ValueError(
                f"even_jacobi b_n={format_exact_int(b_n)} must be >= 1 at scale n={format_exact_int(scale_n)}"
            )
        total_deg = 2 * a_n + 2 * b_n + weight_deg_x

    if total_deg > max_poly_degree:
        raise OracleResourceLimitError(
            f"Polynomial degree {format_exact_int(total_deg)} at scale n={format_exact_int(scale_n)} exceeds cap {format_exact_int(max_poly_degree)}"
        )

    x = sp.Symbol("x")
    weight_poly = sum(
        sp.Integer(c) * (x ** (2 * j))
        for j, c in enumerate(candidate.weight_even_coeffs)
        if c != 0
    )
    if candidate.kernel_family == "dalzell_power4":
        expr = (x ** (4 * a_n)) * ((1 - x) ** (4 * a_n)) * weight_poly
    else:
        b_n = candidate.b_slope * scale_n + candidate.b_offset
        expr = (x ** (2 * a_n)) * ((1 - x ** 2) ** b_n) * weight_poly

    poly = sp.Poly(expr, x)
    coeffs = [int(c) for c in reversed(poly.all_coeffs())]
    return coeffs, m_n


def _open_obligations_for_pinning_mode(target_pinning_mode: str) -> list[str]:
    """Return explicit unproved obligations, retaining analytic target pinning whenever unverified (`D4`, `D43`, `I36`)."""
    obligations = [
        "eventual_all_scale_A_n_nonvanishing_and_log2_cancellation",
        "eventual_all_scale_target_convergence",
        "asymptotic_all_n_window_slack_and_dispersion_proof",
    ]
    if target_pinning_mode != "sampled_scales_symbolic_pi_integral":
        obligations.insert(0, "unproved_analytic_identity_pinning_limit_to_target_theta")
    return obligations


def _failed_evaluation(
    candidate_id: str,
    status: str,
    basis_family: str,
    candidate_spec: dict[str, Any],
    reason: str,
    elapsed_sec: float,
    *,
    target_pinning_mode: str = "unverified",
    sentinel_contraction_verified: bool = False,
    all_adjacent_wronskians_nonzero: bool = False,
    min_wronskian_rank: int = 0,
    max_cleared_row_gcd: int = 0,
    evaluation_context: dict[str, Any] | None = None,
    sampled_pairs: list[dict[str, Any]] | None = None,
    gate1_summary: dict[str, Any] | None = None,
    period_integral_receipts: list[dict[str, Any]] | None = None,
    sentinel_contraction: dict[str, Any] | None = None,
    open_obligations: list[str] | None = None,
    effective_rlimits: dict[str, bool] | None = None,
) -> CandidateEvaluation:
    fitness = FitnessVector(
        finite_scale_eligible=False,
        rejection_or_error_reason=reason,
        target_pinning_mode=target_pinning_mode,
        sentinel_contraction_verified=sentinel_contraction_verified,
        all_adjacent_wronskians_nonzero=all_adjacent_wronskians_nonzero,
        min_wronskian_rank=min_wronskian_rank,
        max_cleared_row_gcd=max_cleared_row_gcd,
        last_ord_q_odd_16=0,
        last_usable_window_L=0,
        order_to_window_ratio=0.0,
        max_occupied_cells=0,
        terminal_cell_coverage_ratio=0.0,
        last_near_collisions=0,
        empirical_window_slack_delta=-1e9,
        net_odd_denom_slack_delta=-1e9,
        terminal_dyadic_valuation=0,
    )
    resolved_obligations = (
        list(open_obligations)
        if open_obligations is not None
        else _open_obligations_for_pinning_mode(target_pinning_mode)
    )
    return CandidateEvaluation(
        candidate_id=candidate_id,
        evaluation_status=status,
        basis_family=basis_family,
        denominator_bucket=status,
        candidate_spec=candidate_spec,
        evaluation_context=evaluation_context,
        sampled_pairs=sampled_pairs,
        fitness=fitness,
        elapsed_sec=max(0.0, float(elapsed_sec)),
        gate1_summary=gate1_summary,
        period_integral_receipts=period_integral_receipts,
        sentinel_contraction=sentinel_contraction,
        open_obligations=resolved_obligations,
        effective_rlimits=effective_rlimits,
    )


def _default_sentinel_scale(scales: Sequence[int]) -> int:
    step = max(2, scales[-1] - scales[-2])
    return scales[-1] + step


def _safe_float_div_int(numerator: float, denominator: int) -> float:
    """Divide finite `float` by positive `int` without `OverflowError` when `denominator >= 2**1024` (`D10`)."""
    if denominator == 0:
        raise ZeroDivisionError("Scale span denominator must be nonzero")
    if numerator == 0.0 or not math.isfinite(numerator):
        return numerator
    if abs(denominator).bit_length() <= 1020:
        return numerator / float(denominator)
    return float(Fraction(numerator) / denominator)


def _classify_symbolic_pi_integral_receipts(
    period_integral_receipts: list[dict[str, Any]] | None,
    all_eval_scales: Sequence[int],
    evaluated_pairs: dict[int, tuple[Fraction, Fraction]],
    target_r: Fraction,
    target_s: Fraction,
    *,
    internal_verified: bool = False,
    deadline_monotonic: float | None = None,
) -> str:
    """Classify symbolic period-integral provenance across `all_eval_scales` (`I35`, `D42`, `D43`, `I36`).

    Returns:
    - `"sampled_scales_symbolic_pi_integral"` ONLY when `target_r == 1 and target_s == 0`,
      every evaluated scale has a value-matched `rational_period_integral_pi` receipt with
      `C_log2 == 0` and `A_pi != 0`, AND either `internal_verified=True` (computed directly by
      `evaluate_period_candidate`) or independent bounded polynomial replay of
      `rational_period_integral_pi(numerator_poly_coeffs, denom_power)` reproduces `(A_pi, B_rat, 0)`
      at every scale within `deadline_monotonic`.
    - `"caller_supplied_value_matched_unreplayed"` when externally supplied receipt `result` fields
      match `(A_pi, B_rat)` with `C_log2 == 0` at every evaluated scale, while canonical polynomial
      `parameters` are absent, exceed bounded replay caps, or fail independent integral replay.
    - `"caller_asserted_unverified_symbolic_claim"` when receipts are missing, malformed, fail
      result-value consistency, target a non-`pi` affine constant, or run out of deadline before
      verification completes.
    """
    if target_r != 1 or target_s != 0 or not period_integral_receipts:
        return "caller_asserted_unverified_symbolic_claim"
    by_scale: dict[int, dict[str, Any]] = {}
    for rec in period_integral_receipts:
        if not isinstance(rec, dict) or rec.get("operation") != "rational_period_integral_pi":
            return "caller_asserted_unverified_symbolic_claim"
        if "scale_n" not in rec or not isinstance(rec.get("result"), dict):
            return "caller_asserted_unverified_symbolic_claim"
        try:
            scale_key = parse_exact_int(rec["scale_n"])
        except (TypeError, ValueError):
            return "caller_asserted_unverified_symbolic_claim"
        if scale_key in by_scale:
            return "caller_asserted_unverified_symbolic_claim"
        by_scale[scale_key] = rec
    for n in all_eval_scales:
        rec = by_scale.get(n)
        if rec is None or n not in evaluated_pairs:
            return "caller_asserted_unverified_symbolic_claim"
        res = rec["result"]
        try:
            a_rec = parse_exact_rational(res["A_pi"])
            b_rec = parse_exact_rational(res["B_rat"])
            c_rec = parse_exact_rational(res["C_log2"])
        except (KeyError, TypeError, ValueError, ZeroDivisionError):
            return "caller_asserted_unverified_symbolic_claim"
        if c_rec != 0 or a_rec == 0 or (a_rec, b_rec) != evaluated_pairs[n]:
            return "caller_asserted_unverified_symbolic_claim"

    if internal_verified:
        return "sampled_scales_symbolic_pi_integral"

    for n in all_eval_scales:
        if deadline_monotonic is not None and time.monotonic() >= deadline_monotonic:
            return "caller_asserted_unverified_symbolic_claim"
        params = by_scale[n].get("parameters")
        if not isinstance(params, dict):
            return "caller_supplied_value_matched_unreplayed"
        raw_coeffs = params.get("numerator_poly_coeffs")
        if (
            not isinstance(raw_coeffs, list)
            or not raw_coeffs
            or len(raw_coeffs) > MAX_REPLAY_POLY_DEGREE + 1
        ):
            return "caller_supplied_value_matched_unreplayed"
        try:
            denom_power = parse_exact_int(params["denom_power"])
            if denom_power < 1 or denom_power > MAX_DENOM_POWER:
                return "caller_supplied_value_matched_unreplayed"
            if "degree" in params and parse_exact_int(params["degree"]) != len(raw_coeffs) - 1:
                return "caller_supplied_value_matched_unreplayed"
            parsed_coeffs = [parse_exact_rational(c) for c in raw_coeffs]
            a_rep, b_rep, c_rep, _ = rational_period_integral_pi(
                parsed_coeffs,
                denom_power=denom_power,
                max_denom_power=MAX_DENOM_POWER,
            )
        except (KeyError, TypeError, ValueError, ZeroDivisionError, OracleResourceLimitError):
            return "caller_supplied_value_matched_unreplayed"
        if deadline_monotonic is not None and time.monotonic() >= deadline_monotonic:
            return "caller_asserted_unverified_symbolic_claim"
        if c_rep != 0 or (a_rep, b_rep) != evaluated_pairs[n]:
            return "caller_supplied_value_matched_unreplayed"
    return "sampled_scales_symbolic_pi_integral"


def _validate_eval_params(
    scales: Sequence[int],
    sentinel_scale: int | None,
    eta: Fraction,
    word_depth: int,
    timeout_sec: float,
) -> tuple[list[int], int, Fraction]:
    """Validate common scale, margin, depth, and timeout settings upfront (`I16`)."""
    if len(scales) < 2:
        raise ValueError("Require at least 2 scales to measure Wronskians and empirical slack")
    ordered_scales: list[int] = []
    for s in scales:
        if isinstance(s, bool) or not isinstance(s, int) or s < 1:
            raise ValueError(f"Each scale must be an int >= 1, got {s!r}")
        ordered_scales.append(s)
    if any(ordered_scales[i] >= ordered_scales[i + 1] for i in range(len(ordered_scales) - 1)):
        raise ValueError("scales must be strictly increasing")
    if sentinel_scale is not None:
        if isinstance(sentinel_scale, bool) or not isinstance(sentinel_scale, int):
            raise ValueError(f"sentinel_scale must be an int, got {sentinel_scale!r}")
        eff_sentinel = sentinel_scale
    else:
        eff_sentinel = _default_sentinel_scale(ordered_scales)
    if eff_sentinel <= ordered_scales[-1]:
        raise ValueError("sentinel_scale must be strictly greater than max(scales)")
    eta_frac = Fraction(eta)
    if not (Fraction(0, 1) < eta_frac < Fraction(1, 2)):
        raise ValueError("eta must lie strictly in (0, 1/2)")
    if isinstance(word_depth, bool) or not isinstance(word_depth, int) or word_depth < 1:
        raise ValueError("word_depth must be an int >= 1")
    if isinstance(timeout_sec, bool) or not isinstance(timeout_sec, (int, float)) or not math.isfinite(timeout_sec):
        raise ValueError("timeout_sec must be a finite number")
    return ordered_scales, eff_sentinel, eta_frac


def _verify_monotone_certified_contraction(
    approximants_by_scale: dict[int, Fraction],
    ordered_scales: Sequence[int],
    target_r: Fraction,
    target_s: Fraction,
    *,
    max_hex_digits: int = MAX_CONTRACTION_HEX_DIGITS,
    deadline_monotonic: float | None = None,
) -> tuple[str, str | None, dict[str, Any]]:
    """Classify >2x error contraction as `certified_true`, `certified_false`, or `inconclusive` (`D8`, `D20`).

    For consecutive scales `n0 < n1` with certified enclosures `|x_n0 - theta| in [L0, U0]` and
    `|x_n1 - theta| in [L1, U1]`:
    - `2 * U1 < L0` certifies `2 |x_n1 - theta| < |x_n0 - theta|` (`certified_true`);
    - `2 * L1 >= U0` certifies `2 |x_n1 - theta| >= |x_n0 - theta|` (`certified_false`);
    - otherwise the comparison is ambiguous at the current enclosure width, triggering iterative
      precision doubling up to `max_hex_digits` (within `deadline_monotonic`) before returning
      `inconclusive` (never misclassifying unresolved enclosures as `certified_false`).
    """
    max_den_bits = max(q.denominator.bit_length() for q in approximants_by_scale.values())
    hex_digits = min(max_hex_digits, max(64, (max_den_bits // 2) + 32))

    while True:
        theta_lo, theta_hi, pi_rec = certified_affine_pi_interval(
            r=target_r, s=target_s, hex_digits=hex_digits
        )
        bounds: list[tuple[int, Fraction, Fraction]] = []
        for n in ordered_scales:
            approx = approximants_by_scale[n]
            err_hi = max(abs(approx - theta_lo), abs(approx - theta_hi))
            err_lo = (
                Fraction(0, 1)
                if (theta_lo <= approx <= theta_hi)
                else min(abs(approx - theta_lo), abs(approx - theta_hi))
            )
            bounds.append((n, err_lo, err_hi))

        ambiguous_pair: tuple[int, int] | None = None
        certified_failure: tuple[int, int] | None = None
        for idx in range(len(bounds) - 1):
            n0, err_lo_0, err_hi_0 = bounds[idx]
            n1, err_lo_1, err_hi_1 = bounds[idx + 1]
            if 2 * err_hi_1 < err_lo_0:
                continue
            if 2 * err_lo_1 >= err_hi_0:
                certified_failure = (n0, n1)
                break
            if ambiguous_pair is None:
                ambiguous_pair = (n0, n1)

        evidence = {
            "target_r": format_exact_rational(target_r),
            "target_s": format_exact_rational(target_s),
            "hex_digits_used": hex_digits,
            "interval_receipt": pi_rec.to_dict(),
            "scale_bounds": [
                {
                    "scale_n": n,
                    "approximant": format_exact_rational(approximants_by_scale[n]),
                    "err_lo": format_exact_rational(err_lo),
                    "err_hi": format_exact_rational(err_hi),
                }
                for n, err_lo, err_hi in bounds
            ],
        }

        if certified_failure is not None:
            n0, n1 = certified_failure
            n0_fmt, n1_fmt = format_exact_int(n0), format_exact_int(n1)
            evidence["contraction_verdict"] = "certified_false"
            return (
                "certified_false",
                f"Finite convergence screen failed (certified_false): 2*|B_{n1_fmt}/A_{n1_fmt} - theta| >= |B_{n0_fmt}/A_{n0_fmt} - theta| over n={n0_fmt}->{n1_fmt}",
                evidence,
            )
        if ambiguous_pair is None:
            evidence["contraction_verdict"] = "certified_true"
            return ("certified_true", None, evidence)
        if hex_digits >= max_hex_digits:
            n0, n1 = ambiguous_pair
            n0_fmt, n1_fmt = format_exact_int(n0), format_exact_int(n1)
            evidence["contraction_verdict"] = "inconclusive"
            return (
                "inconclusive",
                f"Inconclusive finite convergence check at hex_digits={format_exact_int(hex_digits)}: enclosure width could not separate 2*|err_{n1_fmt}| from |err_{n0_fmt}| over n={n0_fmt}->{n1_fmt}",
                evidence,
            )
        if deadline_monotonic is not None and time.monotonic() >= deadline_monotonic:
            n0, n1 = ambiguous_pair
            n0_fmt, n1_fmt = format_exact_int(n0), format_exact_int(n1)
            evidence["contraction_verdict"] = "inconclusive"
            return (
                "inconclusive",
                f"Inconclusive finite convergence check before deadline over n={n0_fmt}->{n1_fmt}",
                evidence,
            )
        hex_digits = min(max_hex_digits, hex_digits * 2)


def evaluate_callable_candidate(
    candidate_id: str,
    basis_family: str,
    pair_fn: Callable[[int], tuple[Any, ...]],
    *,
    candidate_spec: dict[str, Any] | None = None,
    scales: Sequence[int] = (1, 2, 3),
    sentinel_scale: int | None = None,
    target_r: Fraction = Fraction(1, 1),
    target_s: Fraction = Fraction(0, 1),
    eta: Fraction = Fraction(1, 64),
    word_depth: int = 1,
    timeout_sec: float = 5.0,
    prefer_gp: bool = False,
    max_adaptive_shift_scan: int = MAX_ADAPTIVE_SHIFT_SCAN,
    max_contraction_hex_digits: int = MAX_CONTRACTION_HEX_DIGITS,
    target_pinning_mode: str = "unproved_blackbox_callable",
    period_integral_receipts: list[dict[str, Any]] | None = None,
    effective_rlimits: dict[str, bool] | None = None,
    start_monotonic: float | None = None,
    deadline_monotonic: float | None = None,
) -> CandidateEvaluation:
    """Evaluate `pair_fn(scale_n) -> (A_n, B_n[, receipt])` with replayable receipts (`D8`, `D17`, `D20`).

    Note (`D5`): In-process Python callables check a single cooperative deadline across
    stage boundaries (bounded in input size by `max_poly_degree`, `max_denom_power`, and
    `max_modulus_bits`, without establishing an OS preemptive bound over SymPy factorization);
    for preemptive OS-level wall-clock interruption and process-group isolation of arbitrary
    code, use `evaluate_script_candidate_isolated`.
    """
    return _evaluate_callable_candidate_impl(
        candidate_id,
        basis_family,
        pair_fn,
        candidate_spec=candidate_spec,
        scales=scales,
        sentinel_scale=sentinel_scale,
        target_r=target_r,
        target_s=target_s,
        eta=eta,
        word_depth=word_depth,
        timeout_sec=timeout_sec,
        prefer_gp=prefer_gp,
        max_adaptive_shift_scan=max_adaptive_shift_scan,
        max_contraction_hex_digits=max_contraction_hex_digits,
        target_pinning_mode=target_pinning_mode,
        period_integral_receipts=period_integral_receipts,
        effective_rlimits=effective_rlimits,
        start_monotonic=start_monotonic,
        deadline_monotonic=deadline_monotonic,
        _internal_verified_symbolic_pinning=False,
    )


def _evaluate_callable_candidate_impl(
    candidate_id: str,
    basis_family: str,
    pair_fn: Callable[[int], tuple[Any, ...]],
    *,
    candidate_spec: dict[str, Any] | None = None,
    scales: Sequence[int] = (1, 2, 3),
    sentinel_scale: int | None = None,
    target_r: Fraction = Fraction(1, 1),
    target_s: Fraction = Fraction(0, 1),
    eta: Fraction = Fraction(1, 64),
    word_depth: int = 1,
    timeout_sec: float = 5.0,
    prefer_gp: bool = False,
    max_adaptive_shift_scan: int = MAX_ADAPTIVE_SHIFT_SCAN,
    max_contraction_hex_digits: int = MAX_CONTRACTION_HEX_DIGITS,
    target_pinning_mode: str = "unproved_blackbox_callable",
    period_integral_receipts: list[dict[str, Any]] | None = None,
    effective_rlimits: dict[str, bool] | None = None,
    start_monotonic: float | None = None,
    deadline_monotonic: float | None = None,
    _internal_verified_symbolic_pinning: bool = False,
) -> CandidateEvaluation:
    # D42: Record call-entry clock BEFORE parameter normalization and evaluation-context setup.
    entry_clock = time.monotonic()

    ordered_scales, eff_sentinel, eta = _validate_eval_params(
        scales, sentinel_scale, eta, word_depth, timeout_sec
    )
    # D37: Validate affine target `(target_r, target_s)` upfront BEFORE invoking `pair_fn`
    # or running `A_n == 0` / duplicate-approximant checks so an invalid multiplier (`TARGET_R = 0`)
    # never produces a `STATUS_GATE0_REJECTED` mathematical rejection receipt.
    target_r, target_s = _validate_affine_target(target_r, target_s)
    if (
        isinstance(max_adaptive_shift_scan, bool)
        or not isinstance(max_adaptive_shift_scan, int)
        or max_adaptive_shift_scan < 1
        or isinstance(max_contraction_hex_digits, bool)
        or not isinstance(max_contraction_hex_digits, int)
        or max_contraction_hex_digits < 16
    ):
        raise ValueError("Require integer max_adaptive_shift_scan >= 1 and max_contraction_hex_digits >= 16")

    if start_monotonic is not None:
        if (
            isinstance(start_monotonic, bool)
            or not isinstance(start_monotonic, (int, float))
            or not math.isfinite(start_monotonic)
        ):
            raise ValueError(
                f"start_monotonic must be a finite number when set, got {start_monotonic!r}"
            )
        # D44: Reject future `start_monotonic > entry_clock` so timing receipts can never report
        # negative `elapsed_sec` while preserving earlier start times from `evaluate_period_candidate`.
        if float(start_monotonic) > float(entry_clock):
            raise ValueError(
                f"start_monotonic ({start_monotonic!r}) must not exceed current monotonic entry clock ({entry_clock!r})"
            )
    if deadline_monotonic is not None:
        if (
            isinstance(deadline_monotonic, bool)
            or not isinstance(deadline_monotonic, (int, float))
            or not math.isfinite(deadline_monotonic)
        ):
            raise ValueError(
                f"deadline_monotonic must be a finite number when set, got {deadline_monotonic!r}"
            )

    all_eval_scales = ordered_scales + [eff_sentinel]
    spec_dict = candidate_spec if candidate_spec is not None else {"callable": candidate_id}
    eval_ctx: dict[str, Any] = {
        "scales": ordered_scales,
        "sentinel_scale": eff_sentinel,
        "target_r": format_exact_rational(target_r),
        "target_s": format_exact_rational(target_s),
        "eta": format_exact_rational(eta),
        "word_depth": word_depth,
    }
    requested_pinning_mode = target_pinning_mode
    # D43 & I36: Default externally requested symbolic credit to unverified across ALL early
    # rejection/failure paths (even when `period_integral_receipts` is nonempty, e.g. `[{}]`),
    # promoting ONLY after end-to-end receipt verification succeeds within `deadline`.
    if (
        requested_pinning_mode == "sampled_scales_symbolic_pi_integral"
        and not _internal_verified_symbolic_pinning
    ):
        target_pinning_mode = "caller_asserted_unverified_symbolic_claim"

    t0 = float(start_monotonic) if start_monotonic is not None else float(entry_clock)
    rel_deadline = t0 + float(timeout_sec)
    entry_deadline = float(entry_clock) + float(timeout_sec)
    # D40 & D42: Enforce the earlier of the call-entry `timeout_sec` bound, the relative `t0 + timeout_sec`
    # bound, and any explicit finite `deadline_monotonic` so timing overrides cannot bypass `timeout_sec`.
    if deadline_monotonic is not None:
        deadline = min(entry_deadline, rel_deadline, float(deadline_monotonic))
    else:
        deadline = min(entry_deadline, rel_deadline)
    budget_label = round(max(0.0, min(float(timeout_sec), deadline - t0)), 6)

    if timeout_sec <= 0 or time.monotonic() >= deadline:
        return _failed_evaluation(
            candidate_id,
            STATUS_TIMEOUT,
            basis_family,
            spec_dict,
            f"Cooperative timeout ({budget_label}s) exhausted before callable evaluation",
            time.monotonic() - t0,
            target_pinning_mode=target_pinning_mode,
            evaluation_context=eval_ctx,
            period_integral_receipts=period_integral_receipts,
            effective_rlimits=effective_rlimits,
        )

    evaluated_pairs: dict[int, tuple[Fraction, Fraction]] = {}
    evaluated_pair_receipts: dict[int, list[dict[str, Any]]] = {}
    sampled_pairs: list[dict[str, Any]] = []
    approximants_by_scale: dict[int, Fraction] = {}
    for n in all_eval_scales:
        n_fmt = format_exact_int(n)
        if time.monotonic() >= deadline:
            return _failed_evaluation(
                candidate_id,
                STATUS_TIMEOUT,
                basis_family,
                spec_dict,
                f"Cooperative timeout ({budget_label}s) exceeded before scale n={n_fmt}",
                time.monotonic() - t0,
                target_pinning_mode=target_pinning_mode,
                evaluation_context=eval_ctx,
                sampled_pairs=sampled_pairs or None,
                period_integral_receipts=period_integral_receipts,
                effective_rlimits=effective_rlimits,
            )
        try:
            a_f, b_f, scale_pair_recs = extract_pair_and_receipts(pair_fn(n))
        except (OracleResourceLimitError, MemoryError) as exc:
            return _failed_evaluation(
                candidate_id,
                STATUS_RESOURCE_LIMIT,
                basis_family,
                spec_dict,
                f"Resource limit exceeded at scale n={n_fmt}: {exc}",
                time.monotonic() - t0,
                target_pinning_mode=target_pinning_mode,
                evaluation_context=eval_ctx,
                sampled_pairs=sampled_pairs or None,
                period_integral_receipts=period_integral_receipts,
                effective_rlimits=effective_rlimits,
            )
        except Exception as exc:
            return _failed_evaluation(
                candidate_id,
                STATUS_EXECUTION_ERROR,
                basis_family,
                spec_dict,
                f"Candidate raised {type(exc).__name__} at scale n={n_fmt}: {exc}",
                time.monotonic() - t0,
                target_pinning_mode=target_pinning_mode,
                evaluation_context=eval_ctx,
                sampled_pairs=sampled_pairs or None,
                period_integral_receipts=period_integral_receipts,
                effective_rlimits=effective_rlimits,
            )
        # Record observed pair (even when A_n == 0) before deadline/eligibility branches (`D8`).
        sampled_pairs.append(
            {
                "scale_n": n_fmt,
                "A_n": format_exact_rational(a_f),
                "B_n": format_exact_rational(b_f),
                "approximant": format_exact_rational(b_f / a_f) if a_f != 0 else None,
                "pair_receipts": scale_pair_recs,
            }
        )
        # Check deadline BEFORE assigning a mathematical rejection (`D5`).
        if time.monotonic() >= deadline:
            return _failed_evaluation(
                candidate_id,
                STATUS_TIMEOUT,
                basis_family,
                spec_dict,
                f"Cooperative timeout ({budget_label}s) exceeded during scale n={n_fmt}",
                time.monotonic() - t0,
                target_pinning_mode=target_pinning_mode,
                evaluation_context=eval_ctx,
                sampled_pairs=sampled_pairs,
                period_integral_receipts=period_integral_receipts,
                effective_rlimits=effective_rlimits,
            )
        if a_f == 0:
            return _failed_evaluation(
                candidate_id,
                STATUS_GATE0_REJECTED,
                basis_family,
                spec_dict,
                f"Eligibility failure: A_n == 0 at scale n={n_fmt} (loses target theta dependence)",
                time.monotonic() - t0,
                target_pinning_mode=target_pinning_mode,
                evaluation_context=eval_ctx,
                sampled_pairs=sampled_pairs,
                period_integral_receipts=period_integral_receipts,
                effective_rlimits=effective_rlimits,
            )
        evaluated_pairs[n] = (a_f, b_f)
        evaluated_pair_receipts[n] = scale_pair_recs
        approximants_by_scale[n] = b_f / a_f

    distinct_approx_count = len(set(approximants_by_scale.values()))
    # Check deadline BEFORE assigning a duplicate-approximant mathematical rejection (`D5`).
    if time.monotonic() >= deadline:
        return _failed_evaluation(
            candidate_id,
            STATUS_TIMEOUT,
            basis_family,
            spec_dict,
            f"Cooperative timeout ({budget_label}s) exceeded before sentinel contraction",
            time.monotonic() - t0,
            target_pinning_mode=target_pinning_mode,
            evaluation_context=eval_ctx,
            sampled_pairs=sampled_pairs,
            period_integral_receipts=period_integral_receipts,
            effective_rlimits=effective_rlimits,
        )
    if distinct_approx_count < len(all_eval_scales):
        return _failed_evaluation(
            candidate_id,
            STATUS_GATE0_REJECTED,
            basis_family,
            spec_dict,
            "Eligibility failure: duplicate rational approximants B_n / A_n across distinct scales",
            time.monotonic() - t0,
            target_pinning_mode=target_pinning_mode,
            evaluation_context=eval_ctx,
            sampled_pairs=sampled_pairs,
            period_integral_receipts=period_integral_receipts,
            effective_rlimits=effective_rlimits,
        )

    contraction_verdict, contraction_err, contraction_evidence = _verify_monotone_certified_contraction(
        approximants_by_scale,
        all_eval_scales,
        target_r=target_r,
        target_s=target_s,
        max_hex_digits=max_contraction_hex_digits,
        deadline_monotonic=deadline,
    )
    contraction_ok = contraction_verdict == "certified_true"
    if time.monotonic() >= deadline:
        return _failed_evaluation(
            candidate_id,
            STATUS_TIMEOUT,
            basis_family,
            spec_dict,
            f"Cooperative timeout ({budget_label}s) exceeded during sentinel contraction",
            time.monotonic() - t0,
            target_pinning_mode=target_pinning_mode,
            sentinel_contraction_verified=contraction_ok,
            evaluation_context=eval_ctx,
            sampled_pairs=sampled_pairs,
            period_integral_receipts=period_integral_receipts,
            sentinel_contraction=contraction_evidence,
            effective_rlimits=effective_rlimits,
        )
    if contraction_verdict != "certified_true":
        fail_status = (
            STATUS_GATE0_REJECTED
            if contraction_verdict == "certified_false"
            else STATUS_INCONCLUSIVE
        )
        return _failed_evaluation(
            candidate_id,
            fail_status,
            basis_family,
            spec_dict,
            contraction_err or "Finite convergence screen did not certify contraction",
            time.monotonic() - t0,
            target_pinning_mode=target_pinning_mode,
            sentinel_contraction_verified=False,
            evaluation_context=eval_ctx,
            sampled_pairs=sampled_pairs,
            period_integral_receipts=period_integral_receipts,
            sentinel_contraction=contraction_evidence,
            effective_rlimits=effective_rlimits,
        )

    max_preperiod = max(
        dyadic_odd_split(approximants_by_scale[n].denominator)[2] for n in ordered_scales
    )
    eff_max_shift_scan = min(max_adaptive_shift_scan, max(128, max_preperiod + 128))

    try:
        gate1 = evaluate_approximant_family_gate1(
            candidate_id,
            lambda n: (evaluated_pairs[n][0], evaluated_pairs[n][1], evaluated_pair_receipts[n]),
            ordered_scales,
            target_r=target_r,
            target_s=target_s,
            eta=eta,
            word_depth=word_depth,
            max_shift_scan=eff_max_shift_scan,
            prefer_gp=prefer_gp,
        )
    except (OracleResourceLimitError, MemoryError) as exc:
        return _failed_evaluation(
            candidate_id,
            STATUS_RESOURCE_LIMIT,
            basis_family,
            spec_dict,
            f"Gate 1 oracle resource limit exceeded: {exc}",
            time.monotonic() - t0,
            target_pinning_mode=target_pinning_mode,
            sentinel_contraction_verified=True,
            evaluation_context=eval_ctx,
            sampled_pairs=sampled_pairs,
            period_integral_receipts=period_integral_receipts,
            sentinel_contraction=contraction_evidence,
            effective_rlimits=effective_rlimits,
        )
    except Exception as exc:
        return _failed_evaluation(
            candidate_id,
            STATUS_EXECUTION_ERROR,
            basis_family,
            spec_dict,
            f"Gate 1 evaluation error ({type(exc).__name__}: {exc})",
            time.monotonic() - t0,
            target_pinning_mode=target_pinning_mode,
            sentinel_contraction_verified=True,
            evaluation_context=eval_ctx,
            sampled_pairs=sampled_pairs,
            period_integral_receipts=period_integral_receipts,
            sentinel_contraction=contraction_evidence,
            effective_rlimits=effective_rlimits,
        )

    rows = gate1["scale_diagnostics"]
    wronskians = gate1["adjacent_scale_wronskians"]
    min_rank = min((int(w["rank"]) for w in wronskians), default=0)
    all_w_nz = bool(gate1["all_adjacent_wronskians_nonzero"])
    max_row_gcd = max(
        (max(parse_exact_int(g) for g in w["cleared_row_gcds"]) for w in wronskians),
        default=1,
    )
    sentinel_pair = evaluated_pairs[eff_sentinel]
    completed_gate1_summary = {
        "scales": ordered_scales,
        "sentinel_scale": eff_sentinel,
        "sentinel_pair": [
            format_exact_rational(sentinel_pair[0]),
            format_exact_rational(sentinel_pair[1]),
        ],
        "target_affine_pi": {
            "r": format_exact_rational(target_r),
            "s": format_exact_rational(target_s),
        },
        "eta": format_exact_rational(eta),
        "word_depth": word_depth,
        "any_horizon_scan_truncated": gate1["any_horizon_scan_truncated"],
        "adjacent_scale_wronskians": wronskians,
        "scale_diagnostics": rows,
    }

    now_after_gate1 = time.monotonic()
    elapsed = now_after_gate1 - t0
    if now_after_gate1 >= deadline:
        return _failed_evaluation(
            candidate_id,
            STATUS_TIMEOUT,
            basis_family,
            spec_dict,
            f"Cooperative timeout ({budget_label}s) exceeded after Gate 1 check",
            elapsed,
            target_pinning_mode=target_pinning_mode,
            sentinel_contraction_verified=True,
            all_adjacent_wronskians_nonzero=all_w_nz,
            min_wronskian_rank=min_rank,
            max_cleared_row_gcd=max_row_gcd,
            evaluation_context=eval_ctx,
            sampled_pairs=sampled_pairs,
            gate1_summary=completed_gate1_summary,
            period_integral_receipts=period_integral_receipts,
            sentinel_contraction=contraction_evidence,
            effective_rlimits=effective_rlimits,
        )

    first_row, last_row = rows[0], rows[-1]
    if int(last_row["usable_window_length_L"]) <= 0 or int(last_row["occupied_cells"]) < 1:
        if bool(last_row.get("horizon_scan_truncated")) or bool(last_row.get("boundary_undecided")):
            inconc_reason = (
                f"Inconclusive terminal shift window: usable_window_length_L=0 with "
                f"horizon_scan_truncated={last_row.get('horizon_scan_truncated')} "
                f"(max_shift_scan={last_row.get('max_shift_scan')}, preperiod_t0={last_row.get('preperiod_t0')}), "
                f"boundary_undecided={last_row.get('boundary_undecided')}"
            )
            return _failed_evaluation(
                candidate_id,
                STATUS_INCONCLUSIVE,
                basis_family,
                spec_dict,
                inconc_reason,
                elapsed,
                target_pinning_mode=target_pinning_mode,
                sentinel_contraction_verified=True,
                all_adjacent_wronskians_nonzero=all_w_nz,
                min_wronskian_rank=min_rank,
                max_cleared_row_gcd=max_row_gcd,
                evaluation_context=eval_ctx,
                sampled_pairs=sampled_pairs,
                gate1_summary=completed_gate1_summary,
                period_integral_receipts=period_integral_receipts,
                sentinel_contraction=contraction_evidence,
                effective_rlimits=effective_rlimits,
            )
        return _failed_evaluation(
            candidate_id,
            STATUS_GATE0_REJECTED,
            basis_family,
            spec_dict,
            "Eligibility failure: certified empty usable post-preperiod shift window at terminal scale",
            elapsed,
            target_pinning_mode=target_pinning_mode,
            sentinel_contraction_verified=True,
            all_adjacent_wronskians_nonzero=all_w_nz,
            min_wronskian_rank=min_rank,
            max_cleared_row_gcd=max_row_gcd,
            evaluation_context=eval_ctx,
            sampled_pairs=sampled_pairs,
            gate1_summary=completed_gate1_summary,
            period_integral_receipts=period_integral_receipts,
            sentinel_contraction=contraction_evidence,
            effective_rlimits=effective_rlimits,
        )

    dn = ordered_scales[-1] - ordered_scales[0]
    d_gain = last_row["gain_log16_L"] - first_row["gain_log16_L"]
    d_loss_odd = last_row["log_q_n_odd"] - first_row["log_q_n_odd"]
    net_odd_slack = _safe_float_div_int(d_gain - d_loss_odd, dn)

    last_L = int(last_row["usable_window_length_L"])
    last_ord = int(last_row["ord_q_odd_16"])
    ord_ratio = round(last_ord / max(1, last_L), 6) if last_L > 0 else 0.0
    term_dyadic = int(last_row["dyadic_valuation_a_n"])
    denom_bucket = classify_denominator_bucket(term_dyadic)

    # D43: Keep any symbolic-receipt promotion tentative until AFTER the final post-verification
    # deadline check succeeds; on timeout (including expiration during the final replay), retain
    # the conservative unpromoted `target_pinning_mode` and its open analytic obligation.
    tentative_pinning_mode = target_pinning_mode
    if requested_pinning_mode == "sampled_scales_symbolic_pi_integral":
        tentative_pinning_mode = _classify_symbolic_pi_integral_receipts(
            period_integral_receipts,
            all_eval_scales,
            evaluated_pairs,
            target_r,
            target_s,
            internal_verified=_internal_verified_symbolic_pinning,
            deadline_monotonic=deadline,
        )

    # D42 & D43: Perform final post-verification deadline check BEFORE promoting symbolic credit or
    # granting `STATUS_ELIGIBLE`, computing final `elapsed` at this boundary and preserving completed
    # Gate 1 evidence with conservative unpromoted provenance on timeout.
    final_now = time.monotonic()
    elapsed = max(0.0, final_now - t0)
    if final_now >= deadline:
        return _failed_evaluation(
            candidate_id,
            STATUS_TIMEOUT,
            basis_family,
            spec_dict,
            f"Cooperative timeout ({budget_label}s) exceeded during symbolic receipt verification",
            elapsed,
            target_pinning_mode=target_pinning_mode,
            sentinel_contraction_verified=True,
            all_adjacent_wronskians_nonzero=all_w_nz,
            min_wronskian_rank=min_rank,
            max_cleared_row_gcd=max_row_gcd,
            evaluation_context=eval_ctx,
            sampled_pairs=sampled_pairs,
            gate1_summary=completed_gate1_summary,
            period_integral_receipts=period_integral_receipts,
            sentinel_contraction=contraction_evidence,
            effective_rlimits=effective_rlimits,
        )

    target_pinning_mode = tentative_pinning_mode

    # Retain ALL unproved all-scale obligations explicitly (`D4`, `I35`, `D43`, `I36`): sampled
    # symbolic integration verifies A_n != 0 and C_log2 == 0 ONLY at the sampled scales, and only
    # when computed internally by `evaluate_period_candidate` or independently replayed from bounded
    # canonical `rational_period_integral_pi` polynomial receipts across all evaluated scales.
    obligations = _open_obligations_for_pinning_mode(target_pinning_mode)

    fitness = FitnessVector(
        finite_scale_eligible=True,
        rejection_or_error_reason=None,
        target_pinning_mode=target_pinning_mode,
        sentinel_contraction_verified=True,
        all_adjacent_wronskians_nonzero=all_w_nz,
        min_wronskian_rank=min_rank,
        max_cleared_row_gcd=max_row_gcd,
        last_ord_q_odd_16=last_ord,
        last_usable_window_L=last_L,
        order_to_window_ratio=ord_ratio,
        max_occupied_cells=int(gate1["max_occupied_cells"]),
        terminal_cell_coverage_ratio=float(last_row["cell_coverage_ratio"]),
        last_near_collisions=int(last_row["rat_hex_near_collisions"]),
        empirical_window_slack_delta=float(gate1["empirical_window_growth_slack_delta"]),
        net_odd_denom_slack_delta=round(net_odd_slack, 6),
        terminal_dyadic_valuation=term_dyadic,
    )
    return CandidateEvaluation(
        candidate_id=candidate_id,
        evaluation_status=STATUS_ELIGIBLE,
        basis_family=basis_family,
        denominator_bucket=denom_bucket,
        candidate_spec=spec_dict,
        evaluation_context=eval_ctx,
        sampled_pairs=sampled_pairs,
        fitness=fitness,
        elapsed_sec=elapsed,
        gate1_summary=completed_gate1_summary,
        period_integral_receipts=period_integral_receipts,
        sentinel_contraction=contraction_evidence,
        open_obligations=obligations,
        effective_rlimits=effective_rlimits,
    )


def evaluate_period_candidate(
    candidate: PeriodIntegralCandidate,
    *,
    scales: Sequence[int] = (1, 2, 3),
    sentinel_scale: int | None = None,
    eta: Fraction = Fraction(1, 64),
    word_depth: int = 1,
    max_poly_degree: int = 128,
    max_denom_power: int = MAX_DENOM_POWER,
    timeout_sec: float = 5.0,
    prefer_gp: bool = False,
) -> CandidateEvaluation:
    """Evaluate a Scout S1 PeriodIntegralCandidate under one end-to-end deadline (`D4`, `D5`, `D8`, `I16`)."""
    ordered_scales, eff_sentinel, eta = _validate_eval_params(
        scales, sentinel_scale, eta, word_depth, timeout_sec
    )
    if isinstance(max_poly_degree, bool) or not isinstance(max_poly_degree, int) or max_poly_degree < 1:
        raise ValueError("max_poly_degree must be an int >= 1")
    if isinstance(max_denom_power, bool) or not isinstance(max_denom_power, int) or max_denom_power < 1:
        raise ValueError("max_denom_power must be an int >= 1")
    all_eval_scales = ordered_scales + [eff_sentinel]
    eval_ctx: dict[str, Any] = {
        "scales": ordered_scales,
        "sentinel_scale": eff_sentinel,
        "target_r": "1",
        "target_s": "0",
        "eta": format_exact_rational(eta),
        "word_depth": word_depth,
    }

    t0 = time.monotonic()
    deadline = t0 + timeout_sec
    if timeout_sec <= 0:
        return _failed_evaluation(
            candidate.candidate_id,
            STATUS_TIMEOUT,
            candidate.kernel_family,
            candidate.to_dict(),
            f"Cooperative timeout ({timeout_sec}s) non-positive before expansion",
            time.monotonic() - t0,
            target_pinning_mode="unverified",
            evaluation_context=eval_ctx,
        )

    pairs_by_scale: dict[int, tuple[Fraction, Fraction]] = {}
    sampled_pairs: list[dict[str, Any]] = []
    integral_receipts: list[dict[str, Any]] = []

    for n in all_eval_scales:
        n_fmt = format_exact_int(n)
        if time.monotonic() >= deadline:
            return _failed_evaluation(
                candidate.candidate_id,
                STATUS_TIMEOUT,
                candidate.kernel_family,
                candidate.to_dict(),
                f"Cooperative timeout ({timeout_sec}s) exceeded during polynomial expansion at n={n_fmt}",
                time.monotonic() - t0,
                target_pinning_mode="partial_sampled_symbolic_pi_integral",
                evaluation_context=eval_ctx,
                sampled_pairs=sampled_pairs or None,
                period_integral_receipts=integral_receipts or None,
            )
        try:
            coeffs, m_n = _build_numerator_coeffs(
                candidate,
                n,
                max_poly_degree=max_poly_degree,
                max_denom_power=max_denom_power,
            )
            a_pi, b_rat, c_log2, int_rec = rational_period_integral_pi(
                coeffs,
                denom_power=m_n,
                max_denom_power=max_denom_power,
            )
        except (OracleResourceLimitError, MemoryError) as exc:
            return _failed_evaluation(
                candidate.candidate_id,
                STATUS_RESOURCE_LIMIT,
                candidate.kernel_family,
                candidate.to_dict(),
                str(exc),
                time.monotonic() - t0,
                target_pinning_mode="partial_sampled_symbolic_pi_integral",
                evaluation_context=eval_ctx,
                sampled_pairs=sampled_pairs or None,
                period_integral_receipts=integral_receipts or None,
            )
        except Exception as exc:
            return _failed_evaluation(
                candidate.candidate_id,
                STATUS_EXECUTION_ERROR,
                candidate.kernel_family,
                candidate.to_dict(),
                f"Invalid period integral ({type(exc).__name__}: {exc})",
                time.monotonic() - t0,
                target_pinning_mode="partial_sampled_symbolic_pi_integral",
                evaluation_context=eval_ctx,
                sampled_pairs=sampled_pairs or None,
                period_integral_receipts=integral_receipts or None,
            )
        rec_dict = int_rec.to_dict()
        rec_dict["scale_n"] = n_fmt
        integral_receipts.append(rec_dict)
        sampled_pairs.append(
            {
                "scale_n": n_fmt,
                "A_n": format_exact_rational(a_pi),
                "B_n": format_exact_rational(b_rat),
                "C_log2": format_exact_rational(c_log2),
                "approximant": (
                    format_exact_rational(b_rat / a_pi) if (a_pi != 0 and c_log2 == 0) else None
                ),
            }
        )
        # Check deadline BEFORE assigning a mathematical rejection (`D5`).
        if time.monotonic() >= deadline:
            return _failed_evaluation(
                candidate.candidate_id,
                STATUS_TIMEOUT,
                candidate.kernel_family,
                candidate.to_dict(),
                f"Cooperative timeout ({timeout_sec}s) exceeded during period integration at n={n_fmt}",
                time.monotonic() - t0,
                target_pinning_mode="partial_sampled_symbolic_pi_integral",
                evaluation_context=eval_ctx,
                sampled_pairs=sampled_pairs,
                period_integral_receipts=integral_receipts,
            )
        if c_log2 != 0:
            return _failed_evaluation(
                candidate.candidate_id,
                STATUS_GATE0_REJECTED,
                candidate.kernel_family,
                candidate.to_dict(),
                f"Eligibility failure: nonzero log(2) period contamination C_log2={format_exact_rational(c_log2)} at scale n={n_fmt}",
                time.monotonic() - t0,
                target_pinning_mode="symbolic_pi_integral_failed",
                evaluation_context=eval_ctx,
                sampled_pairs=sampled_pairs,
                period_integral_receipts=integral_receipts,
            )
        if a_pi == 0:
            return _failed_evaluation(
                candidate.candidate_id,
                STATUS_GATE0_REJECTED,
                candidate.kernel_family,
                candidate.to_dict(),
                f"Eligibility failure: vanishing pi coefficient A_n == 0 at scale n={n_fmt}",
                time.monotonic() - t0,
                target_pinning_mode="symbolic_pi_integral_failed",
                evaluation_context=eval_ctx,
                sampled_pairs=sampled_pairs,
                period_integral_receipts=integral_receipts,
            )
        pairs_by_scale[n] = (a_pi, b_rat)

    if time.monotonic() >= deadline:
        return _failed_evaluation(
            candidate.candidate_id,
            STATUS_TIMEOUT,
            candidate.kernel_family,
            candidate.to_dict(),
            f"Cooperative timeout ({timeout_sec}s) exhausted after period integration",
            time.monotonic() - t0,
            target_pinning_mode="sampled_scales_symbolic_pi_integral",
            evaluation_context=eval_ctx,
            sampled_pairs=sampled_pairs,
            period_integral_receipts=integral_receipts,
        )

    return _evaluate_callable_candidate_impl(
        candidate.candidate_id,
        candidate.kernel_family,
        lambda n: pairs_by_scale[n],
        candidate_spec=candidate.to_dict(),
        scales=ordered_scales,
        sentinel_scale=eff_sentinel,
        eta=eta,
        word_depth=word_depth,
        timeout_sec=timeout_sec,
        prefer_gp=prefer_gp,
        target_pinning_mode="sampled_scales_symbolic_pi_integral",
        period_integral_receipts=integral_receipts,
        start_monotonic=t0,
        deadline_monotonic=deadline,
        _internal_verified_symbolic_pinning=True,
    )


def evaluate_script_candidate_isolated(
    script_path: Path,
    *,
    candidate_id: str | None = None,
    basis_family: str = "custom_script",
    scales: Sequence[int] = (1, 2, 3),
    sentinel_scale: int | None = None,
    target_r: Fraction | None = None,
    target_s: Fraction | None = None,
    eta: Fraction = Fraction(1, 64),
    word_depth: int = 1,
    timeout_sec: float = 4.0,
    max_memory_mb: int = 512,
    max_output_bytes: int = 524_288,
) -> CandidateEvaluation:
    """Execute the ENTIRE candidate + Gate 1 evaluation in an isolated process group (`D5`, `D8`, `D15`, `D17`, `Q7`).

    - Starts parent deadline accounting before reading/hashing source bytes (`D5`; note
      that local parent-side file reading and final JSON deserialization are cooperative
      around the OS-preempted child process group).
    - Compiles and executes the candidate module directly from the exact hashed byte
      buffer (sent over nonblocking `stdin`) without consulting `__pycache__/*.pyc` (`Q7`).
    - Supports both 2-tuple `(A_n, B_n)` and 3-tuple `(A_n, B_n, receipt)` return values
      and rejects ambiguous scripts defining distinct `gate1_pair` and `candidate_pair`
      callables (`D17`).
    - Reads `TARGET_R` and `TARGET_S` from the script module (`D15`), preserves
      parent-observed `elapsed_sec`, streams stdout/stderr under `max_output_bytes`, and
      kills the entire process group on timeout or output overflow.
    """
    # D31: Validate common scale, margin, depth, memory, and output parameters upfront in
    # the parent so invalid inputs (`(True, 2)`, `(1.5, 2.5)`, `word_depth=True`, etc.)
    # raise `ValueError` identically to `evaluate_callable_candidate` without silent coercion.
    ordered_scales, eff_sentinel, eta = _validate_eval_params(
        scales, sentinel_scale, eta, word_depth, timeout_sec
    )
    if isinstance(max_memory_mb, bool) or not isinstance(max_memory_mb, int) or max_memory_mb < 1:
        raise ValueError("max_memory_mb must be an int >= 1")
    if isinstance(max_output_bytes, bool) or not isinstance(max_output_bytes, int) or max_output_bytes < 1024:
        raise ValueError("max_output_bytes must be an int >= 1024")
    if target_r is not None:
        target_r, _ = _validate_affine_target(target_r, 0)
    if target_s is not None:
        _, target_s = _validate_affine_target(1, target_s)

    t0 = time.monotonic()
    deadline = t0 + timeout_sec
    tr_str = "auto" if target_r is None else format_exact_rational(target_r)
    ts_str = "auto" if target_s is None else format_exact_rational(target_s)
    eta_str = format_exact_rational(eta)
    scales_fmt = [format_exact_int(s) for s in ordered_scales]
    sent_fmt = format_exact_int(eff_sentinel)
    wd_fmt = format_exact_int(word_depth)
    mem_fmt = format_exact_int(max_memory_mb)

    eval_ctx: dict[str, Any] = {
        "scales": scales_fmt,
        "sentinel_scale": sent_fmt,
        "target_r": tr_str,
        "target_s": ts_str,
        "eta": eta_str,
        "word_depth": wd_fmt,
    }
    cid = candidate_id or script_path.stem
    if timeout_sec <= 0:
        return _failed_evaluation(
            cid,
            STATUS_TIMEOUT,
            basis_family,
            {"script_path": str(script_path), "max_memory_mb": mem_fmt},
            f"Hard single-deadline subprocess timeout ({timeout_sec}s) non-positive",
            time.monotonic() - t0,
            evaluation_context=eval_ctx,
        )
    if not script_path.is_file():
        return _failed_evaluation(
            cid,
            STATUS_EXECUTION_ERROR,
            basis_family,
            {"script_path": str(script_path), "max_memory_mb": mem_fmt},
            f"Candidate script not found: {script_path}",
            time.monotonic() - t0,
            evaluation_context=eval_ctx,
        )

    try:
        resolved_script = str(script_path.resolve())
        raw_bytes = script_path.read_bytes()
    except OSError as exc:
        return _failed_evaluation(
            cid,
            STATUS_EXECUTION_ERROR,
            basis_family,
            {"script_path": str(script_path), "max_memory_mb": mem_fmt},
            f"Failed to read candidate script ({type(exc).__name__}: {exc})",
            time.monotonic() - t0,
            evaluation_context=eval_ctx,
        )
    script_sha = hashlib.sha256(raw_bytes).hexdigest()
    spec_dict: dict[str, Any] = {
        "script_path": resolved_script,
        "script_sha256": script_sha,
        "max_memory_mb": mem_fmt,
    }
    if target_r is not None:
        spec_dict["target_r"] = tr_str
    if target_s is not None:
        spec_dict["target_s"] = ts_str

    remaining_before_framing = deadline - time.monotonic()
    if remaining_before_framing <= 0:
        return _failed_evaluation(
            cid,
            STATUS_TIMEOUT,
            basis_family,
            spec_dict,
            f"Hard single-deadline subprocess timeout ({timeout_sec}s) exhausted during source ingestion",
            time.monotonic() - t0,
            evaluation_context=eval_ctx,
        )

    repo_root = str(Path(__file__).resolve().parents[2])
    cpu_seconds = max(1, math.ceil(max(0.001, remaining_before_framing)))
    # D27 & D30: Frame all evaluation parameters (including arbitrarily large hex rationals) as a
    # single-line JSON header on nonblocking `stdin` preceding `raw_bytes`, keeping `argv`
    # fixed-size and immune to OS `ARG_MAX` (`E2BIG`) limits, then recompute remaining time
    # immediately AFTER framing and propagate the absolute `deadline` into `run_bounded_subprocess`!
    stdin_header_json = json.dumps(
        {
            "repo_root": repo_root,
            "script": resolved_script,
            "sha": script_sha,
            "cid": cid,
            "fam": basis_family,
            "scales": scales_fmt,
            "sent": None if sentinel_scale is None else sent_fmt,
            "tr": tr_str,
            "ts": ts_str,
            "eta": eta_str,
            "word_depth": wd_fmt,
            "timeout_sec": float(remaining_before_framing),
            "cpu_seconds": int(cpu_seconds),
            "max_memory_mb": mem_fmt,
        },
        separators=(",", ":"),
    ).encode("utf-8")
    framed_stdin = stdin_header_json + b"\n" + raw_bytes

    remaining_after_framing = deadline - time.monotonic()
    if remaining_after_framing <= 0:
        return _failed_evaluation(
            cid,
            STATUS_TIMEOUT,
            basis_family,
            spec_dict,
            f"Hard single-deadline subprocess timeout ({timeout_sec}s) exhausted during stdin framing",
            time.monotonic() - t0,
            evaluation_context=eval_ctx,
        )

    worker_code = (
        "import hashlib, json, math, os, resource, sys, types\n"
        "from fractions import Fraction\n"
        # D41: Duplicate fd 1 to a dedicated non-inheritable result channel `res_fd` and redirect
        # fd 1 + `sys.stdout` to `stderr` (fd 2) so candidate `print(..., end='')` or OS fd-1 writes
        # remain bounded under `max_output_bytes` without corrupting the framed JSON result payload.
        "res_fd = os.dup(1)\n"
        "os.set_inheritable(res_fd, False)\n"
        "os.dup2(2, 1)\n"
        "sys.stdout = sys.stderr\n"
        "hdr_line = sys.stdin.buffer.readline()\n"
        "cfg = json.loads(hdr_line.decode('utf-8'))\n"
        "src_bytes = sys.stdin.buffer.read()\n"
        "if hashlib.sha256(src_bytes).hexdigest() != cfg['sha']:\n"
        "    raise RuntimeError('Source byte SHA-256 mismatch across stdin transport')\n"
        "if cfg['repo_root'] not in sys.path:\n"
        "    sys.path.insert(0, cfg['repo_root'])\n"
        "from tools.evo_search.evaluator import evaluate_callable_candidate\n"
        "from tools.gate_harness.oracles import _validate_affine_target, format_exact_rational, parse_exact_int, parse_exact_rational\n"
        "rlimits = {}\n"
        "cpu_lim = int(cfg['cpu_seconds'])\n"
        "mem_mb_val = parse_exact_int(cfg['max_memory_mb'])\n"
        "mem_bytes = mem_mb_val * 1024 * 1024\n"
        "for rname in ('RLIMIT_CPU', 'RLIMIT_DATA', 'RLIMIT_AS'):\n"
        "    rconst = getattr(resource, rname, None)\n"
        "    if rconst is None:\n"
        "        rlimits[rname] = False\n"
        "        continue\n"
        "    try:\n"
        "        lim = (cpu_lim, cpu_lim) if rname == 'RLIMIT_CPU' else (mem_bytes, mem_bytes)\n"
        "        resource.setrlimit(rconst, lim)\n"
        "        rlimits[rname] = True\n"
        "    except Exception:\n"
        "        rlimits[rname] = False\n"
        "code_obj = compile(src_bytes, cfg['script'], 'exec', dont_inherit=True)\n"
        "mod = types.ModuleType('cand_mod')\n"
        "mod.__file__ = cfg['script']\n"
        "exec(code_obj, mod.__dict__)\n"
        "has_g1 = hasattr(mod, 'gate1_pair')\n"
        "has_cp = hasattr(mod, 'candidate_pair')\n"
        "if has_g1 and has_cp and (mod.gate1_pair is not mod.candidate_pair):\n"
        "    raise ValueError('Ambiguous script interface: define gate1_pair(n) or candidate_pair(n), not two distinct callables')\n"
        "fn = mod.gate1_pair if has_g1 else getattr(mod, 'candidate_pair', None)\n"
        "if fn is None:\n"
        "    raise ValueError('Script must define gate1_pair(n) or candidate_pair(n)')\n"
        "raw_r = getattr(mod, 'TARGET_R', 1) if cfg['tr'] == 'auto' else parse_exact_rational(cfg['tr'])\n"
        "raw_s = getattr(mod, 'TARGET_S', 0) if cfg['ts'] == 'auto' else parse_exact_rational(cfg['ts'])\n"
        "eff_r, eff_s = _validate_affine_target(raw_r, raw_s)\n"
        "scales = [parse_exact_int(v) for v in cfg['scales']]\n"
        "sent = None if cfg['sent'] is None else parse_exact_int(cfg['sent'])\n"
        "ev = evaluate_callable_candidate(\n"
        "    cfg['cid'], cfg['fam'], fn,\n"
        "    candidate_spec={\n"
        "        'script_path': cfg['script'],\n"
        "        'script_sha256': cfg['sha'],\n"
        "        'max_memory_mb': cfg['max_memory_mb'],\n"
        "        'target_r': format_exact_rational(eff_r),\n"
        "        'target_s': format_exact_rational(eff_s),\n"
        "    },\n"
        "    scales=scales,\n"
        "    sentinel_scale=sent,\n"
        "    target_r=eff_r,\n"
        "    target_s=eff_s,\n"
        "    eta=parse_exact_rational(cfg['eta']),\n"
        "    word_depth=parse_exact_int(cfg['word_depth']),\n"
        "    timeout_sec=float(cfg['timeout_sec']),\n"
        "    prefer_gp=False,\n"
        "    effective_rlimits=rlimits,\n"
        ")\n"
        "sys.stdout.flush()\n"
        "sys.stderr.flush()\n"
        "out_b = (json.dumps(ev.to_dict()) + '\\n').encode('utf-8')\n"
        "mv = memoryview(out_b)\n"
        "off = 0\n"
        "while off < len(out_b):\n"
        "    off += os.write(res_fd, mv[off:])\n"
        "os.close(res_fd)\n"
    )
    cmd = [sys.executable, "-B", "-c", worker_code]
    try:
        rc, stdout_s, stderr_s = run_bounded_subprocess(
            cmd,
            stdin_text=framed_stdin,
            timeout_sec=remaining_after_framing,
            max_output_bytes=max_output_bytes,
            deadline_monotonic=deadline,
        )
    except subprocess.TimeoutExpired:
        return _failed_evaluation(
            cid,
            STATUS_TIMEOUT,
            basis_family,
            spec_dict,
            f"Hard single-deadline subprocess timeout ({timeout_sec}s) exceeded",
            time.monotonic() - t0,
            evaluation_context=eval_ctx,
        )
    except OracleResourceLimitError as exc:
        return _failed_evaluation(
            cid,
            STATUS_RESOURCE_LIMIT,
            basis_family,
            spec_dict,
            str(exc),
            time.monotonic() - t0,
            evaluation_context=eval_ctx,
        )
    except OSError as exc:
        # D27: Catch subprocess launch OSErrors (`E2BIG`, `ENOMEM`, `EMFILE`, `ENOENT`, etc.)
        # and convert them into structured infrastructure evaluations retaining `spec_dict` and `eval_ctx`.
        resource_errnos = {
            getattr(errno, name)
            for name in ("E2BIG", "ENOMEM", "EAGAIN", "EMFILE", "ENFILE")
            if hasattr(errno, name)
        }
        is_res = exc.errno in resource_errnos
        err_code = errno.errorcode.get(exc.errno, str(exc.errno)) if exc.errno is not None else type(exc).__name__
        return _failed_evaluation(
            cid,
            STATUS_RESOURCE_LIMIT if is_res else STATUS_EXECUTION_ERROR,
            basis_family,
            spec_dict,
            f"Subprocess launch failure ({err_code}): {exc}",
            time.monotonic() - t0,
            evaluation_context=eval_ctx,
        )

    elapsed = time.monotonic() - t0
    if time.monotonic() > deadline:
        return _failed_evaluation(
            cid,
            STATUS_TIMEOUT,
            basis_family,
            spec_dict,
            f"Hard single-deadline subprocess timeout ({timeout_sec}s) exceeded at parent collection",
            elapsed,
            evaluation_context=eval_ctx,
        )
    stdout_s = stdout_s.strip()
    stderr_s = stderr_s.strip()
    if rc != 0:
        sig_xcpu = getattr(signal, "SIGXCPU", None)
        is_cpu_timeout = sig_xcpu is not None and rc == -int(sig_xcpu)
        status = STATUS_TIMEOUT if is_cpu_timeout else STATUS_EXECUTION_ERROR
        if rc < 0:
            try:
                sig_label = signal.Signals(-rc).name
            except ValueError:
                sig_label = f"SIG{-rc}"
            err_tail = f"signal {sig_label}"
        else:
            err_tail = stderr_s.splitlines()[-1] if stderr_s else f"exit {rc}"
        return _failed_evaluation(
            cid,
            status,
            basis_family,
            spec_dict,
            f"Subprocess terminated ({err_tail})",
            elapsed,
            evaluation_context=eval_ctx,
        )
    try:
        payload = json.loads(stdout_s)
        ev = CandidateEvaluation.from_dict(payload)
    except Exception as exc:
        final_elapsed = time.monotonic() - t0
        if time.monotonic() > deadline:
            return _failed_evaluation(
                cid,
                STATUS_TIMEOUT,
                basis_family,
                spec_dict,
                f"Hard single-deadline subprocess timeout ({timeout_sec}s) exceeded during parent payload parsing",
                final_elapsed,
                evaluation_context=eval_ctx,
            )
        return _failed_evaluation(
            cid,
            STATUS_EXECUTION_ERROR,
            basis_family,
            spec_dict,
            f"Invalid subprocess JSON payload ({type(exc).__name__}: {exc})",
            final_elapsed,
            evaluation_context=eval_ctx,
        )
    final_now = time.monotonic()
    final_elapsed = final_now - t0
    if final_now > deadline:
        return _failed_evaluation(
            cid,
            STATUS_TIMEOUT,
            basis_family,
            ev.candidate_spec,
            f"Hard single-deadline subprocess timeout ({timeout_sec}s) exceeded after parent payload deserialization",
            final_elapsed,
            target_pinning_mode=ev.fitness.target_pinning_mode,
            sentinel_contraction_verified=ev.fitness.sentinel_contraction_verified,
            all_adjacent_wronskians_nonzero=ev.fitness.all_adjacent_wronskians_nonzero,
            min_wronskian_rank=ev.fitness.min_wronskian_rank,
            max_cleared_row_gcd=ev.fitness.max_cleared_row_gcd,
            evaluation_context=ev.evaluation_context or eval_ctx,
            sampled_pairs=ev.sampled_pairs,
            gate1_summary=ev.gate1_summary,
            period_integral_receipts=ev.period_integral_receipts,
            sentinel_contraction=ev.sentinel_contraction,
            effective_rlimits=ev.effective_rlimits,
        )
    return CandidateEvaluation(
        candidate_id=ev.candidate_id,
        evaluation_status=ev.evaluation_status,
        basis_family=ev.basis_family,
        denominator_bucket=ev.denominator_bucket,
        candidate_spec=ev.candidate_spec,
        evaluation_context=ev.evaluation_context,
        sampled_pairs=ev.sampled_pairs,
        fitness=ev.fitness,
        elapsed_sec=round(max(ev.elapsed_sec, final_elapsed), 6),
        gate1_summary=ev.gate1_summary,
        period_integral_receipts=ev.period_integral_receipts,
        sentinel_contraction=ev.sentinel_contraction,
        open_obligations=ev.open_obligations,
        effective_rlimits=ev.effective_rlimits,
        caveat=ev.caveat,
    )
