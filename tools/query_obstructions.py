# Copyright (c) 2026 Adam Feuer. All rights reserved.
# SPDX-License-Identifier: MIT
"""Query and validate the compact Negative-Knowledge Obstruction Index (`docs/obstructions-index.json`).

Supports two distinct isolation modes:
1. `--exclude-basis bbp` (pi-aware clean-room orthogonal-basis scout mode): omits BBP
   entries, redacts BBP-named source filenames, and enforces a substring-hardened
   BBP-identifier guard (catching underscore/camelCase forms such as `actual_pi_bbp`,
   `myBBPRecurrence`, and `4C(n)`).
2. `--pi-blind` (Multiplier 4 constant-blind operation-first retrieval mode): omits BBP
   entries AND projects non-BBP barriers into constant-blind (`theta`, `base b = 2^k`)
   form, enforcing zero leakage of `pi`, `π`, `hex`, `base-16`, `16^`, `3 + K_w`,
   `Schanuel`, or `BBP` tokens.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys
from typing import Any, Sequence

_REPO_ROOT = Path(__file__).resolve().parents[1]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from tools.check_docs import parse as parse_markdown

DEFAULT_INDEX_REL = Path("docs/obstructions-index.json")
REQUIRED_ENTRY_KEYS = (
    "id",
    "basis",
    "mechanism",
    "killed_by",
    "missing_invariant",
    "source",
    "reopening_trigger",
)
VALID_BASES = frozenset({"root", "bbp", "pade", "multiradix", "mahler", "carlitz"})
# Anchor `#<anchor>` is mandatory on every source citation.
SOURCE_RE = re.compile(r"^([^\s#]+\.md)#([^\s()#]+)\s+\(([^()]+)\)$")
LINE_BREAK_CHARS = frozenset({"\n", "\r", "\v", "\f", "\x1c", "\x1d", "\x1e", "\x85", "\u2028", "\u2029"})

# Shared substring-hardened BBP-frame token pattern reused by BOTH `--exclude-basis bbp`
# and `--pi-blind` (`D6`). Note: lexical regex guards supplement manual semantic review.
_SHARED_BBP_FRAME_PATTERN = (
    r"bbp|bailey|crandall|plouffe|"
    r"null_?4\s*c|(?<![a-z0-9])4\s*c(?![a-z0-9])|"
    r"wall[\s_\-]?c(?![a-z])|wall[\s_\-]?f(?![a-z])|"
    r"tele[\s_\-]?star|a_(?:\*|\{\s*\*\s*\})|"
    r"twist[\s_\-]?r_?b|(?<![a-z0-9])r_(?:b(?![a-z0-9])|\{\s*b\s*\})|twist[\s_\-]?pow3|r~_|"
    r"altered[\s_\-]?seed|decaying[\s_\-]?dipole|"
    r"accel[\s_\-]?shadow|r_\{\s*n(?:_[a-z0-9]+)?\s*,\s*k(?:_[a-z0-9]+)?\s*\}"
)

CLEAN_ROOM_FORBIDDEN_BBP_RE = re.compile(
    rf"(?:{_SHARED_BBP_FRAME_PATTERN})",
    re.IGNORECASE,
)

# Constant-blind (`--pi-blind`) forbidden token pattern for Multiplier 4 operation-first prompts.
CONSTANT_BLIND_FORBIDDEN_RE = re.compile(
    rf"(?:{_SHARED_BBP_FRAME_PATTERN}|"
    r"real\.pi|(?<![a-z])pi(?![a-z])|π|hexadecimal|(?<![a-z])hex(?![a-z])|"
    r"base[\s\-_]*16|16\s*(?:\^|\*\*)|16_|\(16\)|log[\s_]*\(?16|omega_16|sigma_16|"
    r"3\s*\+\s*[kx]_w|schanuel|grothendieck|dalzell|16/257|271/4352|1/17|1/16|15/16)",
    re.IGNORECASE,
)

# Case-sensitive detector for camelCase / PascalCase / acronym-prefixed `Pi` or `Hex` identifiers
# (e.g. `PiOrbit`, `RealPi`, `CASPiOrbit`, `Hpi`, `HexOrbit`, `CASHexOrbit`, `ratHexNearCollision`)
# that case-insensitive `(?<![a-z])pi(?![a-z])` would otherwise permit (`D6`, `I15`).
CONSTANT_BLIND_CAMEL_IDENT_RE = re.compile(
    r"(?:"
    r"(?:^|(?<![A-Za-z]))[Pp]i(?:(?=[A-Z0-9_])|(?![A-Za-z]))|"
    r"(?<=[a-z0-9_])Pi(?:(?=[A-Z0-9_])|(?![A-Za-z]))|"
    r"(?<=[A-Z])Pi(?:(?=[A-Z0-9_])|(?![A-Za-z]))|"
    r"(?<=[A-Z])pi(?![a-z])|"
    r"(?:^|(?<![A-Za-z]))[Hh]ex(?:(?=[A-Z0-9_])|(?![A-Za-z]))|"
    r"(?<=[a-z0-9_])Hex(?:(?=[A-Z0-9_])|(?![A-Za-z]))|"
    r"(?<=[A-Z])Hex(?:(?=[A-Z0-9_])|(?![A-Za-z]))"
    r")"
)


def find_clean_room_bbp_leak(text: str) -> str | None:
    """Return the first BBP-frame token found in `text`, or `None` if clean."""
    m = CLEAN_ROOM_FORBIDDEN_BBP_RE.search(text)
    return m.group(0) if m else None


def find_constant_blind_leak(text: str) -> str | None:
    """Return the first constant/hex/BBP-frame token found in `text`, or `None` if clean."""
    m = CONSTANT_BLIND_FORBIDDEN_RE.search(text)
    if m:
        return m.group(0)
    m_camel = CONSTANT_BLIND_CAMEL_IDENT_RE.search(text)
    return m_camel.group(0) if m_camel else None

# Curated constant-blind (`theta`, `base b = 2^k`) projections for non-BBP entries.
PI_BLIND_PROJECTIONS: dict[str, dict[str, str]] = {
    "OBS-ROOT-CANTOR-DIOPHANTINE": {
        "mechanism": "Contradict base-b (b = 2^k) word avoidance of theta solely from optimal irrationality exponent mu(theta) = 2 or Mahler S-number bounds w_d(theta) = d.",
        "killed_by": "[Target Counterexample] Full-measure points xi in self-similar missing-word Cantor sets K_w subset [0, 1] omitting sufficiently long base-b digit blocks satisfy mu(xi) = 2 and w_d(xi) = d for all d >= 1 while omitting base-b words (Kleinbock-Lindenstrauss-Weiss 2004; Weiss 2001).",
        "missing_invariant": "A defining functional or period equation on theta coupled directly to base-b fractional shifts and violated across K_w.",
        "reopening_trigger": "Couple Diophantine or subspace estimates with a specific functional relation on theta absent on generic Cantor points.",
    },
    "OBS-ROOT-CANTOR-EXPECTED-COUNT": {
        "mechanism": "Exclude theta from missing-word Cantor neighborhoods by Lebesgue expected-count proximity of rational approximations p_n / q_n -> theta with |theta - p_n / q_n| = q_n^(-tau_n) below the critical Hausdorff threshold 1 / (1 - dim_H(K_w)).",
        "killed_by": "[Structural Barrier] When limsup tau_n << 1 / (1 - dim_H(K_w)), measure-averaged rational counting leaves q_n^(1 - tau_n(1 - dim_H(K_w))) >> 1 expected rationals near the missing-word subshift.",
        "missing_invariant": "Deterministic arithmetic phase repulsion of the specific numerator p_n mod q_n away from missing-word cylinders.",
        "reopening_trigger": "Prove non-generic numerator residue placement for the specific approximant family rather than measure-averaged counting.",
    },
    "OBS-ROOT-NONLINEAR-SQUARE-NORMALITY": {
        "mechanism": "Deduce base-b (b = 2^k) orbit density of theta from all-base normality of theta^2 or C^2 nonlinear pushforwards f(theta) with f'' != 0.",
        "killed_by": "[Target Counterexample] Polynomial Fourier decay of f_* mu_w implies full-measure Cantor points xi in K_w have xi^2 normal in every integer base including base b while xi omits base-b words (Mosquera-Shmerkin 2018; Baker-Banaji 2025).",
        "missing_invariant": "Pointwise pullback rigidity linking f(theta) back to linear base-b shifts of theta itself.",
        "reopening_trigger": "None via smooth nonlinear pushforward normality alone; requires direct linear base-b orbit control.",
    },
    "OBS-ROOT-BLACKBOX-CONJECTURES": {
        "mechanism": "Derive base-b (b = 2^k) orbit density of theta as a black-box corollary of global transcendence, algebraic-independence, or L-function conjectures without a shift-coupling bridge.",
        "killed_by": "[Missing Transfer / Audit Barrier] Uncountably many full-measure Cantor points xi in K_w lie outside the algebraic closure of any fixed countable subfield while avoiding base-b words.",
        "missing_invariant": "An explicit intermediate equation translating global algebraic-independence hypotheses into archimedean modulo-1 base-b shift constraints.",
        "reopening_trigger": "Construct an overdetermined algebraic or analytic system triggered specifically by base-b digit avoidance of theta.",
    },
    "OBS-ROOT-SPARSE-PERIODIC-ORDER": {
        "mechanism": "Infer base-b (b = 2^k) interval coverage on an approximant shift window solely from unbounded multiplicative order ord_{q_{n,odd}}(b) of reduced denominators.",
        "killed_by": "[Target Counterexample] Sparse periodic block rationals 1 / (b^m - 1) have ord_{b^m - 1}(b) = m -> infinity while base-b shifts visit only m points and omit fixed open intervals (such as (3/5, 1) for all b >= 2 and m >= 3).",
        "missing_invariant": "Quantitative cell occupancy or circular near-collision bounds across the certified post-preperiod shift window J_n(eta).",
        "reopening_trigger": "Combine multiplicative-order lower bounds with direct window collision or Fourier discrepancy estimates on J_n(eta).",
    },
    "OBS-ROOT-SPARSE-ZERO-COLLISION-STRENGTH": {
        "mechanism": "Treat universal-exponent near-linear all-pairs window near-collision bounds (for all eps > 0, <= L_r^(1+eps)) as necessary for base-b normality or late open-interval visitation.",
        "killed_by": "[Structural Barrier] Overwriting d_r = floor(L_r^(3/4)) leading base-b digits with zeros at sparse zero-density anchors (sum_{s <= r} d_s / N_r -> 0) on a base-b normal number preserves normality while forcing >= binom(max(0, d_r - ceil(log_b(H_r)) + 1), 2) = Omega(L_r^(3/2)) window near-collisions when log_b(H_r) = o(L_r^(3/4)), refuting <= L_r^(1+eps) for all 0 < eps < 1/2.",
        "missing_invariant": "Fixed-hole low-frequency Fourier witness or exceptional-direction avoidance targeting a fixed open interval I = (u, v) rather than all-pairs collision entropy.",
        "reopening_trigger": "Use near-linear collision bounds strictly as a sufficient condition, or bound fixed-interval exceptional sets directly.",
    },
    "OBS-MULTIRADIX-MARGINAL-CROSSBASE": {
        "mechanism": "Exclude base-b (b = 2^k) word avoidance using marginal normality of theta in multiplicatively independent bases p or Shmerkin-Wu dimension bounds dim_H(A) + dim_H(B) - 1 alone.",
        "killed_by": "[Target Counterexample] Host (1995) and Hochman-Shmerkin (2015) prove full-measure Cantor points xi in K_w are normal in every base p multiplicatively independent of 2 (dim_H(F_p(xi)) = 1), and Shmerkin-Wu's upper bound dim_H(K_w) + dim_H(B) - 1 is strictly positive whenever dim_H(B) > 1 - dim_H(K_w) (while even a zero dimension bound does not imply emptiness).",
        "missing_invariant": "Direct (x p)-invariance induced on the circle base-b accumulation set Omega_b(theta) subset R/Z across integer carries and denominator cofactors.",
        "reopening_trigger": "Establish a coupled (b, p) functional relation mapping accumulation points z in Omega_b(theta) to p*z in R/Z.",
    },
    "OBS-PADE-WRONSKIAN-PROJECTIVE-COLLAPSE": {
        "mechanism": "Assume nonvanishing consecutive determinants W_n = A_n B_{n+1} - A_{n+1} B_n != 0 of linear forms A_n theta - B_n automatically yield gcd(A_n, B_n) = 1 or modulo-1 orbit dispersion.",
        "killed_by": "[Frame Countermodel] Coprime sequence (A_n, B_n) = (n, c*n + 1) has W_n = -1 != 0 yet B_n / A_n -> c collapses modulo 1, while scaled pair (2n, 2c*n + 2) has W_n = -4 != 0 with gcd(A_n, B_n) = 2 dividing |W_n|.",
        "missing_invariant": "Controlled gcd(A_n, B_n) cancellation paired with positive asymptotic post-preperiod window slack Delta > 0 and cell dispersion on J_n(eta).",
        "reopening_trigger": "Measure reduced odd-denominator growth q_{n,odd} and direct window collision statistics on tunable multi-weight linear forms.",
    },
    "OBS-MAHLER-THUE-MORSE-AUTOMATIC": {
        "mechanism": "Separate theta from 2-automatic numbers or force interior digit diversity using only transcendence and optimal irrationality exponent mu(theta) = 2.",
        "killed_by": "[Target Counterexample] Explicit 2-automatic Thue-Morse series achieve transcendence and optimal irrationality exponent mu = 2 with linear subword complexity p_b(m) = O(m) (and for b >= 4 using only two base-b digits) while omitting fixed open intervals.",
        "missing_invariant": "Value-level differential-Mahler or functional rigidity incompatible with finite-rank Mahler digit equations (distinct from the larger general Mahler-value class).",
        "reopening_trigger": "Construct an auxiliary differential-Mahler functional with positive asymptotic slack that vanishes on 2-automatic series but not on theta.",
    },
    "OBS-CARLITZ-FF-CARRYFREE-SEAL": {
        "mechanism": "Force superlinear subword complexity p(m)/m -> infinity in carry-free F_q((T^(-1))) Laurent series from transcendence, bounded irrationality exponent mu <= 3, and non-squareness alone.",
        "killed_by": "[Cross-Domain Analogue] Odd-q parity degeneracy forces vanishing odd-index digits, and at q = 2 explicit transcendental non-square F_2((T^(-1))) series omit 11 forever: beta = T^(-1) + alpha^2 achieves bounded CF deg a_k <= 2 (mu = 2), while the binary Tribonacci coding (0 -> 01, 1 -> 02, 2 -> 0 with 2 mapped to 0) has mu ~= 2.217 < 3 and exact subword complexity p(m) = 2m - 1 for m >= 2 (p(1) = 2).",
        "missing_invariant": "Higher-degree symmetric-power or Frobenius-difference constraints sensitive to consecutive nonzero digits beyond degree-1 multiplier bounds.",
        "reopening_trigger": "Use carry-free function-field series strictly as negative-control sandboxes rather than direct archimedean refutations.",
    },
    "OBS-PADE-S1-COMMON-WINDOW-AND-SINGLE-RETURN": {
        "mechanism": "Force interval dispersion in the tested fixed power-of-two radix b_0 across multi-weight linear combinations on a common certified error window J_n(eta), solve two-denominator single-return relations b_0^t - p = h q_n + k q_{n+1} for the tested coprime multipliers p in {3, 5} with |h||e_n| + |k||e_{n+1}| -> 0 on the tested contour-integral family, or exclude primitive carries for the tested two-digit squared-radix Cantor set in dyadic windows [T, 2T] (0 < kappa < 1, T >= 2^17) from prescribed odd divisors M | Q (M <= c_kappa T^(1-kappa)) alone.",
        "killed_by": "[Target Counterexample / Gate 1-2 Barrier] Triangle inequality traps any two eta-certified approximants within 2*eta across a common shift window while avoiding 2-automatic convergents provide observed finite witnesses with W_k = +-1, zero 2-adic preperiod, and L_k / log_{b_0}(q_{k,odd}) > 1.95 occupying O(1) cells in the tested fixed radix b_0; a common prime divisor r | gcd(q_n, q_{n+1}) (r = 5 with b_0 == 1 mod 5 and p != 1 mod 5 for the tested multipliers p in {3, 5}) on tested finite windows blocks b_0^t - p solvability while the tested contour family guarantees the positive reduced exponent range 0 < sigma < sigma_star (with additional asymptotic odd-gcd gain delta_n open and finite samples satisfying sigma_n < 1/8); and for 0 < kappa < 1, T >= 2^17, a single-digit-flip construction in the tested two-digit squared-radix Cantor set yields odd multiples Q = M * L_tilde in [T, 2T] for any odd M <= c_kappa T^(1-kappa) with coprime P satisfying |Q W - (b_0^2)^k P| < 2 Q at squared-radix depth k = ceil((1 + kappa) log_{b_0^2}(Q)).",
        "missing_invariant": "Sequence-specific reduced-denominator structure beyond prescribed odd divisors establishing both |e_n| << Q_n^(-sigma) (sigma > kappa) and primitive squared-radix depth-k carry exclusion along the same Q_n -> infinity subsequence.",
        "reopening_trigger": "Construct an explicit higher-sigma period-integral family for theta with sequence-specific cofactor control proving |e_n| << Q_n^(-sigma) and primitive carry exclusion on one shared Q_n -> infinity subsequence.",
    },
    "OBS-MAHLER-S3-TM-SUBSHIFT-AND-EXCESS-OFFSETS": {
        "mechanism": "Exclude critical or supercritical central-interval avoidance in the tested fixed power-of-two radix b_0 on theta via standalone or joint non-2-automaticity, non-2-Mahler membership, prefix-square stammering, known finite irrationality-exponent upper bounds mu(theta) <= mu_0 (mu_0 >= 6), and either subshift desubstitution alignment S_m^min < 2^m or unbounded single-word excess sup_m (S_m^min - 2^m) = infinity.",
        "killed_by": "[Target Counterexample] In the tested fixed radix b_0, both the minimal Thue-Morse subshift Omega_TM (S_m^min < 2^m, uniform irrationality exponent <= 6 <= mu_0) and the run-bounded unbounded-excess family u_*(m) = prod_{j>=0} (mu^j(0))^(m_j) (m_0 = 1, m_2 = 3, m_i in {2, 3} for i >= 1, i != 2, sup_m (S_m^min - 2^m) = infinity, uniform irrationality exponent <= 5 <= mu_0) contain 2^(aleph_0) non-2-automatic, non-2-Mahler transcendental critical avoiders.",
        "missing_invariant": "A theta-specific recurrent-word complexity lower bound in the tested fixed radix b_0: either a single-length witness exists N >= 1, p_rec(N; theta) > 4 * 2^(ceil(log_2 N)) (< 8N, refuting actual critical avoidance) or the asymptotic divergence limsup_{N -> infinity} log p_rec(N; theta) / (log_2 N)^2 > log 3 (refuting the unrestricted base-b_0 carry system).",
        "reopening_trigger": "Prove in the tested fixed radix b_0 either exists N >= 1, p_rec(N; theta) > 4 * 2^(ceil(log_2 N)) against actual critical avoidance or limsup_{N -> infinity} log p_rec(N; theta) / (log_2 N)^2 > log 3 against the unrestricted base-b_0 carry system.",
    },
}


def load_index(index_path: Path) -> dict[str, Any]:
    return json.loads(index_path.read_text(encoding="utf-8"))


REQUIRED_PROJECTION_KEYS = (
    "mechanism",
    "killed_by",
    "missing_invariant",
    "reopening_trigger",
)


def _has_line_break(val: str) -> bool:
    return any(ch in LINE_BREAK_CHARS for ch in val) or len(val.splitlines()) != 1


def _validate_raw_pi_blind_projection(obs_id: str, raw_proj: Any) -> list[str]:
    """Validate raw `PI_BLIND_PROJECTIONS[obs_id]` exact four-key schema and single-line strings (`I38`, `I39`)."""
    if not isinstance(raw_proj, dict) or set(raw_proj.keys()) != set(REQUIRED_PROJECTION_KEYS):
        return [f"{obs_id}.pi_blind: projection keys must match {sorted(REQUIRED_PROJECTION_KEYS)}"]
    errs: list[str] = []
    for pfield in REQUIRED_PROJECTION_KEYS:
        pval = raw_proj.get(pfield)
        if not isinstance(pval, str) or not pval.strip():
            errs.append(f"{obs_id}.pi_blind[{pfield}]: expected non-empty string")
        elif _has_line_break(pval):
            errs.append(
                f"{obs_id}.pi_blind[{pfield}]: must be single-line text without line separators"
            )
    return errs


def validate_obstructions_index(
    root: Path, index_rel: Path = DEFAULT_INDEX_REL
) -> list[str]:
    """Validate JSON schema, unique IDs, clean-room & pi-blind hygiene, and Markdown `#anchor` targets."""
    root = root.resolve()
    index_path = root / index_rel
    if not index_path.is_file():
        return [f"{index_rel}: missing obstruction index file"]
    try:
        payload = load_index(index_path)
    except json.JSONDecodeError as exc:
        return [f"{index_rel}: invalid JSON: {exc}"]

    errors: list[str] = []
    if not isinstance(payload, dict):
        return [f"{index_rel}: top-level JSON value must be an object"]
    if payload.get("schema_version") != 1:
        errors.append(f"{index_rel}: expected schema_version == 1")
    entries = payload.get("entries")
    if not isinstance(entries, list) or not entries:
        errors.append(f"{index_rel}: expected non-empty 'entries' list")
        return errors

    seen_ids: set[str] = set()
    parsed_docs: dict[Path, set[str]] = {}

    for idx, entry in enumerate(entries):
        label = f"{index_rel}[{idx}]"
        if not isinstance(entry, dict):
            errors.append(f"{label}: entry must be an object")
            continue
        actual_keys = tuple(entry.keys())
        if set(actual_keys) != set(REQUIRED_ENTRY_KEYS) or len(actual_keys) != len(REQUIRED_ENTRY_KEYS):
            errors.append(
                f"{label}: entry keys {sorted(actual_keys)} must match {sorted(REQUIRED_ENTRY_KEYS)}"
            )
            continue

        field_type_error = False
        for key in REQUIRED_ENTRY_KEYS:
            val = entry.get(key)
            if not isinstance(val, str) or not val.strip():
                errors.append(f"{label}.{key}: expected non-empty string")
                field_type_error = True
            elif _has_line_break(val):
                errors.append(f"{label}.{key}: must be single-line text without line separators")
                field_type_error = True
        if field_type_error:
            continue

        obs_id = entry["id"]
        if not re.fullmatch(r"OBS-[A-Z0-9\-]+", obs_id):
            errors.append(f"{label}.id: invalid ID format {obs_id!r}")
        if obs_id in seen_ids:
            errors.append(f"{label}.id: duplicate ID {obs_id!r}")
        seen_ids.add(obs_id)

        basis = entry["basis"]
        if basis not in VALID_BASES:
            errors.append(f"{obs_id}: unknown basis {basis!r} (expected one of {sorted(VALID_BASES)})")

        if basis != "bbp":
            for field in ("id", "basis", "mechanism", "killed_by", "missing_invariant", "reopening_trigger"):
                leak_tok = find_clean_room_bbp_leak(entry[field])
                if leak_tok:
                    errors.append(
                        f"{obs_id}.{field}: non-bbp entry contains BBP-framing token {leak_tok!r}"
                    )
            redacted_src = _sanitize_clean_room_source(entry["source"])
            src_leak = find_clean_room_bbp_leak(redacted_src)
            if src_leak:
                errors.append(
                    f"{obs_id}.source: sanitized clean-room source still contains BBP token {src_leak!r}"
                )
            if obs_id not in PI_BLIND_PROJECTIONS:
                errors.append(
                    f"{obs_id}: non-bbp entry must define a constant-blind entry in PI_BLIND_PROJECTIONS"
                )
            else:
                raw_proj = PI_BLIND_PROJECTIONS[obs_id]
                proj_errs = _validate_raw_pi_blind_projection(obs_id, raw_proj)
                if proj_errs:
                    errors.extend(proj_errs)
                else:
                    projected = project_pi_blind_entry(entry)
                    for pfield in REQUIRED_ENTRY_KEYS:
                        ptext = projected[pfield]
                        if not isinstance(ptext, str) or not ptext.strip():
                            errors.append(f"{obs_id}.pi_blind[{pfield}]: expected non-empty string")
                        elif _has_line_break(ptext):
                            errors.append(
                                f"{obs_id}.pi_blind[{pfield}]: must be single-line text without line separators"
                            )
                        cb_leak = find_constant_blind_leak(ptext)
                        if cb_leak:
                            errors.append(
                                f"{obs_id}.pi_blind[{pfield}]: contains constant/frame token {cb_leak!r}"
                            )

        src = entry["source"]
        m_src = SOURCE_RE.match(src)
        if not m_src:
            errors.append(
                f"{obs_id}.source: expected '<path.md>#<anchor> (<cycle>)', got {src!r}"
            )
            continue
        doc_rel_str, anchor, _cycle = m_src.groups()
        doc_path = (root / doc_rel_str).resolve()
        if not doc_path.is_relative_to(root):
            errors.append(f"{obs_id}.source: path escapes repository root: {doc_rel_str}")
            continue
        if not doc_path.is_file():
            errors.append(f"{obs_id}.source: missing target document: {doc_rel_str}")
            continue
        if doc_path not in parsed_docs:
            parsed_docs[doc_path] = parse_markdown(doc_path.read_text(encoding="utf-8"))[0]
        if anchor not in parsed_docs[doc_path]:
            errors.append(f"{obs_id}.source: missing heading anchor #{anchor} in {doc_rel_str}")

    return errors


def _split_csv_flags(values: Sequence[str] | None) -> set[str]:
    if not values:
        return set()
    out: set[str] = set()
    for raw in values:
        for tok in raw.split(","):
            cleaned = tok.strip().lower()
            if cleaned:
                out.add(cleaned)
    return out


def project_pi_blind_entry(entry: dict[str, Any]) -> dict[str, str]:
    """Project a non-BBP obstruction entry into constant-blind (`theta`, `base b = 2^k`) form (`I38`, `I39`)."""
    obs_id = entry["id"]
    if obs_id not in PI_BLIND_PROJECTIONS:
        raise KeyError(f"Missing constant-blind projection for {obs_id}")
    proj = PI_BLIND_PROJECTIONS[obs_id]
    proj_errs = _validate_raw_pi_blind_projection(obs_id, proj)
    if proj_errs:
        raise ValueError("; ".join(proj_errs))
    return {
        "id": obs_id,
        "basis": entry["basis"],
        "mechanism": proj["mechanism"],
        "killed_by": proj["killed_by"],
        "missing_invariant": proj["missing_invariant"],
        "source": "[constant-blind-redacted-source]",
        "reopening_trigger": proj["reopening_trigger"],
    }


def filter_entries(
    entries: Sequence[dict[str, Any]],
    *,
    include_bases: set[str] | None = None,
    exclude_bases: set[str] | None = None,
    keywords: Sequence[str] | None = None,
    pi_blind: bool = False,
) -> list[dict[str, Any]]:
    inc = {b.lower() for b in include_bases} if include_bases else set()
    exc = {b.lower() for b in exclude_bases} if exclude_bases else set()
    if pi_blind:
        exc.add("bbp")
    kw_list = [k.strip().lower() for k in (keywords or ()) if k.strip()]

    matched: list[dict[str, Any]] = []
    for raw_entry in entries:
        b = raw_entry["basis"].lower()
        if inc and b not in inc:
            continue
        if b in exc:
            continue
        view = project_pi_blind_entry(raw_entry) if pi_blind else dict(raw_entry)
        if kw_list:
            haystack = " ".join(str(view[k]) for k in REQUIRED_ENTRY_KEYS).lower()
            if not all(kw in haystack for kw in kw_list):
                continue
        matched.append(view)
    return matched


def _sanitize_clean_room_source(source: str) -> str:
    """Redact file paths or anchors containing BBP tokens when clean-room `--exclude-basis bbp` is active."""
    m = SOURCE_RE.match(source)
    if not m:
        return "[clean-room source redacted]" if find_clean_room_bbp_leak(source) else source
    doc_rel, anchor, cycle = m.groups()
    if find_clean_room_bbp_leak(doc_rel) or find_clean_room_bbp_leak(anchor):
        if find_clean_room_bbp_leak(cycle):
            return "[clean-room-redacted-doc]"
        return f"[clean-room-redacted-doc] ({cycle})"
    if find_clean_room_bbp_leak(cycle):
        return "[clean-room-redacted-doc]"
    return source


def format_compact_entries(
    entries: Sequence[dict[str, Any]],
    *,
    total_available: int,
    clean_room_no_bbp: bool = False,
    pi_blind: bool = False,
    max_lines: int = 38,
) -> str:
    """Render matching obstructions in a paste-ready block strictly under `max_lines` (default <40)."""
    if max_lines < 6:
        raise ValueError("max_lines must be >= 6")
    if pi_blind:
        mode_tag = "constant-blind operation-first"
    elif clean_room_no_bbp:
        mode_tag = "clean-room (incumbent radix-series frame excluded)"
    else:
        mode_tag = "full"
    header = f"# Obstruction Index ({len(entries)}/{total_available} matched; mode: {mode_tag})"
    if not entries:
        return header + "\nNo matching obstructions."

    lines = [header]
    shown = 0
    for idx, entry in enumerate(entries):
        if pi_blind:
            src = "[constant-blind-redacted-source]"
        elif clean_room_no_bbp:
            src = _sanitize_clean_room_source(entry["source"])
        else:
            src = entry["source"]
        for fname, fval in (
            ("id", entry["id"]),
            ("basis", entry["basis"]),
            ("mechanism", entry["mechanism"]),
            ("killed_by", entry["killed_by"]),
            ("missing_invariant", entry["missing_invariant"]),
            ("reopening_trigger", entry["reopening_trigger"]),
            ("source", src),
        ):
            if not isinstance(fval, str) or not fval.strip() or _has_line_break(fval):
                raise ValueError(
                    f"Compact obstruction rendering requires single-line non-empty string for {fname!r}"
                )
        block = [
            f"- [{entry['id']}] ({entry['basis']}) {entry['mechanism']}",
            f"  Killed by: {entry['killed_by']} | Missing: {entry['missing_invariant']}",
            f"  Reopen if: {entry['reopening_trigger']} [{src}]",
        ]
        remaining_after = len(entries) - (idx + 1)
        reserve_footer = 1 if remaining_after > 0 else 0
        if len(lines) + len(block) + reserve_footer > max_lines:
            omitted = len(entries) - shown
            lines.append(
                f"... (+{omitted} more matched entries omitted to stay <= {max_lines} lines; "
                f"narrow with --basis / --query or increase --max-lines)"
            )
            break
        lines.extend(block)
        shown += 1

    output = "\n".join(lines)
    if pi_blind:
        leak = find_constant_blind_leak(output)
        if leak:
            raise AssertionError(
                f"Constant-blind (`--pi-blind`) guard caught leaked token: {leak!r}"
            )
    elif clean_room_no_bbp:
        leak = find_clean_room_bbp_leak(output)
        if leak:
            raise AssertionError(
                f"Clean-room BBP-exclusion guard caught leaked token: {leak!r}"
            )
    return output


def parse_args(argv: Sequence[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parents[1],
        help="Repository root containing docs/obstructions-index.json",
    )
    parser.add_argument(
        "--index",
        type=Path,
        default=DEFAULT_INDEX_REL,
        help="Path to obstruction index JSON (relative to --root or absolute)",
    )
    parser.add_argument(
        "--basis",
        action="append",
        help="Include only comma-separated basis tags (e.g. root,pade,multiradix)",
    )
    parser.add_argument(
        "--exclude-basis",
        action="append",
        help="Exclude comma-separated basis tags (use `--exclude-basis bbp` for pi-aware clean-room scouts)",
    )
    parser.add_argument(
        "--pi-blind",
        "--constant-blind",
        dest="pi_blind",
        action="store_true",
        help="Project non-BBP entries into constant-blind (`theta`, `base b = 2^k`) form for Multiplier 4 queries",
    )
    parser.add_argument(
        "--query",
        action="append",
        help="Case-insensitive keyword filter (repeatable; all keywords must match)",
    )
    parser.add_argument(
        "--max-lines",
        type=int,
        default=38,
        help="Maximum output lines in compact text mode (default: 38, strictly < 40)",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit matching entries as JSON (with clean-room/constant-blind redaction active)",
    )
    parser.add_argument(
        "--validate",
        action="store_true",
        help="Validate index schema, clean-room/constant-blind hygiene, and Markdown `#anchor` targets",
    )
    return parser.parse_args(argv)


def main(argv: Sequence[str] | None = None) -> int:
    args = parse_args(argv)
    root = args.root.resolve()
    index_rel = (
        args.index.resolve().relative_to(root)
        if args.index.is_absolute()
        else args.index
    )

    if args.validate:
        errors = validate_obstructions_index(root, index_rel)
        if errors:
            print("\n".join(errors), file=sys.stderr)
            return 1
        payload = load_index(root / index_rel)
        print(f"Obstructions index OK: {len(payload['entries'])} validated entries")
        return 0

    payload = load_index(root / index_rel)
    all_entries = payload["entries"]
    inc = _split_csv_flags(args.basis)
    exc = _split_csv_flags(args.exclude_basis)
    pi_blind = bool(args.pi_blind)
    clean_room = pi_blind or ("bbp" in exc)

    matched = filter_entries(
        all_entries,
        include_bases=inc,
        exclude_bases=exc,
        keywords=args.query,
        pi_blind=pi_blind,
    )

    if args.json:
        out_entries = []
        for entry in matched:
            item = dict(entry)
            if pi_blind:
                item["source"] = "[constant-blind-redacted-source]"
            elif clean_room:
                item["source"] = _sanitize_clean_room_source(item["source"])
            # I20: Check raw unescaped field strings BEFORE `json.dumps` ASCII-escapes Unicode characters like `π`!
            if pi_blind:
                for k, v in item.items():
                    if isinstance(v, str):
                        raw_leak = find_constant_blind_leak(v)
                        if raw_leak:
                            raise AssertionError(
                                f"Constant-blind field guard caught leaked token in {item.get('id')}[{k}]: {raw_leak!r}"
                            )
            elif clean_room:
                for k, v in item.items():
                    if isinstance(v, str):
                        raw_leak = find_clean_room_bbp_leak(v)
                        if raw_leak:
                            raise AssertionError(
                                f"Clean-room field guard caught leaked BBP token in {item.get('id')}[{k}]: {raw_leak!r}"
                            )
            out_entries.append(item)
        # Note: JSON keys deliberately avoid any `bbp` or `pi` token so serialized payloads pass leakage checks.
        rendered = json.dumps(
            {
                "schema_version": payload["schema_version"],
                "excluded_frame_redacted": clean_room,
                "constant_blind_mode": pi_blind,
                "matched_count": len(out_entries),
                "total_count": len(all_entries),
                "entries": out_entries,
            },
            indent=2,
        )
        if pi_blind:
            leak = find_constant_blind_leak(rendered)
            if leak:
                raise AssertionError(
                    f"Constant-blind JSON guard caught leaked token: {leak!r}"
                )
        elif clean_room:
            leak = find_clean_room_bbp_leak(rendered)
            if leak:
                raise AssertionError(
                    f"Clean-room JSON guard caught leaked BBP token: {leak!r}"
                )
        print(rendered)
        return 0

    text = format_compact_entries(
        matched,
        total_available=len(all_entries),
        clean_room_no_bbp=clean_room,
        pi_blind=pi_blind,
        max_lines=args.max_lines,
    )
    print(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
