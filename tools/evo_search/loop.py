# Copyright (c) 2026 Adam Feuer. All rights reserved.
# SPDX-License-Identifier: MIT
"""Bounded MAP-Elites evolutionary loop over Scout S1 rational period-integral constructions.

Runs strictly offline with a deterministic PRNG seed, hard generation and degree caps,
separate mathematical (`gate0_rejected`) vs. infrastructure (`timeout`, `resource_limit`,
`execution_error`) accounting, diversity bucketing by `(basis_family, denominator_bucket)`,
and a matched-budget random-sampling comparator (`I1`).
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, replace
from fractions import Fraction
import json
import math
from pathlib import Path
import random
import sys
from typing import Any, Sequence

_REPO_ROOT = Path(__file__).resolve().parents[2]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from tools.evo_search.evaluator import (
    INFRASTRUCTURE_FAILURE_STATUSES,
    STATUS_ELIGIBLE,
    STATUS_GATE0_REJECTED,
    STATUS_INCONCLUSIVE,
    VALID_KERNEL_FAMILIES,
    CandidateEvaluation,
    PeriodIntegralCandidate,
    canonicalize_weight_coeffs,
    evaluate_period_candidate,
)
from tools.gate_harness.oracles import (
    FINITE_EVIDENCE_CAVEAT,
    format_exact_int,
    format_exact_rational,
    parse_exact_int,
    parse_exact_rational,
    sanitize_large_ints,
)


@dataclass(frozen=True)
class SearchConfig:
    """Bounded configuration for a reproducible offline evolutionary search run."""

    seed: int = 20261225
    generations: int = 4
    offspring_per_generation: int = 6
    top_k_per_cell: int = 2
    scales: tuple[int, ...] = (1, 2, 3)
    sentinel_scale: int | None = None
    eta: Fraction = Fraction(1, 64)
    word_depth: int = 1
    max_poly_degree: int = 128
    max_denom_power: int = 128
    max_weight_terms: int = 4
    max_abs_coeff: int = 6
    per_candidate_timeout_sec: float = 4.0

    def __post_init__(self) -> None:
        if isinstance(self.generations, bool) or not isinstance(self.generations, int) or self.generations < 0:
            raise ValueError("generations must be an int >= 0")
        if (
            isinstance(self.offspring_per_generation, bool)
            or not isinstance(self.offspring_per_generation, int)
            or self.offspring_per_generation < 1
        ):
            raise ValueError("offspring_per_generation must be an int >= 1")
        if isinstance(self.top_k_per_cell, bool) or not isinstance(self.top_k_per_cell, int) or self.top_k_per_cell < 1:
            raise ValueError("top_k_per_cell must be an int >= 1")
        if len(self.scales) < 2:
            raise ValueError("scales must have at least 2 points")
        for s in self.scales:
            if isinstance(s, bool) or not isinstance(s, int) or s < 1:
                raise ValueError(f"Each scale must be an int >= 1, got {s!r}")
        if any(self.scales[i] >= self.scales[i + 1] for i in range(len(self.scales) - 1)):
            raise ValueError("scales must be strictly increasing")
        if self.sentinel_scale is not None:
            if (
                isinstance(self.sentinel_scale, bool)
                or not isinstance(self.sentinel_scale, int)
                or self.sentinel_scale <= self.scales[-1]
            ):
                raise ValueError("sentinel_scale must be an int strictly greater than max(scales)")
        eta_frac = Fraction(self.eta)
        if not (Fraction(0, 1) < eta_frac < Fraction(1, 2)):
            raise ValueError("eta must lie strictly in (0, 1/2)")
        if isinstance(self.word_depth, bool) or not isinstance(self.word_depth, int) or self.word_depth < 1:
            raise ValueError("word_depth must be an int >= 1")
        if (
            isinstance(self.max_poly_degree, bool)
            or not isinstance(self.max_poly_degree, int)
            or self.max_poly_degree < 1
        ):
            raise ValueError("max_poly_degree must be an int >= 1")
        if isinstance(self.max_weight_terms, bool) or not isinstance(self.max_weight_terms, int) or self.max_weight_terms < 1:
            raise ValueError("max_weight_terms must be an int >= 1")
        # I24: Bound proposal coefficient-list length compatibly with `max_poly_degree` so random
        # proposal construction cannot allocate unbounded lists before degree validation runs.
        max_reasonable_terms = max(4096, (self.max_poly_degree // 2) + 2)
        if self.max_weight_terms > max_reasonable_terms:
            raise ValueError(
                f"max_weight_terms={format_exact_int(self.max_weight_terms)} exceeds feasible proposal cap "
                f"{format_exact_int(max_reasonable_terms)} for max_poly_degree={format_exact_int(self.max_poly_degree)}"
            )
        if isinstance(self.max_abs_coeff, bool) or not isinstance(self.max_abs_coeff, int) or self.max_abs_coeff < 1:
            raise ValueError("max_abs_coeff must be an int >= 1")
        if isinstance(self.max_denom_power, bool) or not isinstance(self.max_denom_power, int) or self.max_denom_power < 1:
            raise ValueError("max_denom_power must be an int >= 1")
        if (
            isinstance(self.per_candidate_timeout_sec, bool)
            or not isinstance(self.per_candidate_timeout_sec, (int, float))
            or not math.isfinite(self.per_candidate_timeout_sec)
            or self.per_candidate_timeout_sec <= 0
        ):
            raise ValueError("per_candidate_timeout_sec must be a finite positive number")

    def to_dict(self) -> dict[str, Any]:
        return {
            "seed": format_exact_int(self.seed),
            "generations": format_exact_int(self.generations),
            "offspring_per_generation": format_exact_int(self.offspring_per_generation),
            "top_k_per_cell": format_exact_int(self.top_k_per_cell),
            "scales": [format_exact_int(s) for s in self.scales],
            "sentinel_scale": (
                format_exact_int(self.sentinel_scale) if self.sentinel_scale is not None else None
            ),
            "eta": format_exact_rational(Fraction(self.eta)),
            "word_depth": format_exact_int(self.word_depth),
            "max_poly_degree": format_exact_int(self.max_poly_degree),
            "max_denom_power": format_exact_int(self.max_denom_power),
            "max_weight_terms": format_exact_int(self.max_weight_terms),
            "max_abs_coeff": format_exact_int(self.max_abs_coeff),
            "per_candidate_timeout_sec": self.per_candidate_timeout_sec,
        }


class MapElitesArchive:
    """Top-K diversity archive bucketed by `(basis_family, denominator_bucket)`."""

    def __init__(self, top_k_per_cell: int = 2) -> None:
        if isinstance(top_k_per_cell, bool) or not isinstance(top_k_per_cell, int) or top_k_per_cell < 1:
            raise ValueError("top_k_per_cell must be an int >= 1")
        self.top_k_per_cell = top_k_per_cell
        self._cells: dict[tuple[str, str], list[CandidateEvaluation]] = {}
        self.rejected_gate0_records: list[dict[str, Any]] = []
        self.inconclusive_records: list[dict[str, Any]] = []
        self.infrastructure_failure_records: list[dict[str, Any]] = []
        self.total_evaluated = 0
        self.unique_eligible_seen = 0
        self._seen_signatures: set[tuple[tuple[str, str], ...]] = set()

    def insert(self, evaluation: CandidateEvaluation) -> bool:
        """Record an evaluation and insert into its cell if eligible; return True if retained."""
        self.total_evaluated += 1
        if evaluation.evaluation_status in INFRASTRUCTURE_FAILURE_STATUSES:
            self.infrastructure_failure_records.append(
                {
                    "candidate_id": evaluation.candidate_id,
                    "status": evaluation.evaluation_status,
                    "basis_family": evaluation.basis_family,
                    "candidate_spec": evaluation.candidate_spec,
                    "evaluation_context": evaluation.evaluation_context,
                    "sampled_pairs": evaluation.sampled_pairs,
                    "reason": evaluation.fitness.rejection_or_error_reason,
                    "target_pinning_mode": evaluation.fitness.target_pinning_mode,
                    "sentinel_contraction_verified": evaluation.fitness.sentinel_contraction_verified,
                    "gate1_summary": evaluation.gate1_summary,
                    "period_integral_receipts": evaluation.period_integral_receipts,
                    "sentinel_contraction": evaluation.sentinel_contraction,
                    "open_obligations": evaluation.open_obligations or [],
                    "effective_rlimits": evaluation.effective_rlimits,
                }
            )
            return False

        if evaluation.evaluation_status == STATUS_INCONCLUSIVE:
            self.inconclusive_records.append(
                {
                    "candidate_id": evaluation.candidate_id,
                    "status": STATUS_INCONCLUSIVE,
                    "basis_family": evaluation.basis_family,
                    "candidate_spec": evaluation.candidate_spec,
                    "evaluation_context": evaluation.evaluation_context,
                    "sampled_pairs": evaluation.sampled_pairs,
                    "reason": evaluation.fitness.rejection_or_error_reason,
                    "target_pinning_mode": evaluation.fitness.target_pinning_mode,
                    "sentinel_contraction_verified": evaluation.fitness.sentinel_contraction_verified,
                    "gate1_summary": evaluation.gate1_summary,
                    "period_integral_receipts": evaluation.period_integral_receipts,
                    "sentinel_contraction": evaluation.sentinel_contraction,
                    "open_obligations": evaluation.open_obligations or [],
                    "effective_rlimits": evaluation.effective_rlimits,
                }
            )
            return False

        if evaluation.evaluation_status != STATUS_ELIGIBLE or not evaluation.fitness.finite_scale_eligible:
            self.rejected_gate0_records.append(
                {
                    "candidate_id": evaluation.candidate_id,
                    "status": STATUS_GATE0_REJECTED,
                    "basis_family": evaluation.basis_family,
                    "candidate_spec": evaluation.candidate_spec,
                    "evaluation_context": evaluation.evaluation_context,
                    "sampled_pairs": evaluation.sampled_pairs,
                    "reason": evaluation.fitness.rejection_or_error_reason,
                    "target_pinning_mode": evaluation.fitness.target_pinning_mode,
                    "sentinel_contraction_verified": evaluation.fitness.sentinel_contraction_verified,
                    "gate1_summary": evaluation.gate1_summary,
                    "period_integral_receipts": evaluation.period_integral_receipts,
                    "sentinel_contraction": evaluation.sentinel_contraction,
                    "open_obligations": evaluation.open_obligations or [],
                    "effective_rlimits": evaluation.effective_rlimits,
                }
            )
            return False

        new_approx_sig = self._approximant_signature(evaluation)
        if new_approx_sig is not None and new_approx_sig not in self._seen_signatures:
            self._seen_signatures.add(new_approx_sig)
            self.unique_eligible_seen += 1

        cell = evaluation.archive_cell
        bucket = list(self._cells.get(cell, []))
        incoming_key = evaluation.fitness.lexicographic_key_within_bucket()
        for idx, existing in enumerate(bucket):
            same_spec = existing.candidate_spec == evaluation.candidate_spec
            same_sig = (
                new_approx_sig is not None
                and new_approx_sig == self._approximant_signature(existing)
            )
            if same_spec or same_sig:
                # D35: When two evaluations share a sampled rational signature (e.g. a scaled
                # linear form vs. a primitive linear form with smaller `max_cleared_row_gcd`),
                # retain the higher-ranked representative regardless of proposal order while
                # preserving `unique_eligible_seen`.
                if incoming_key > existing.fitness.lexicographic_key_within_bucket():
                    bucket[idx] = evaluation
                    bucket.sort(
                        key=lambda ev: ev.fitness.lexicographic_key_within_bucket(),
                        reverse=True,
                    )
                    retained = bucket[: self.top_k_per_cell]
                    self._cells[cell] = retained
                    return any(ev is evaluation for ev in retained)
                return False
        bucket.append(evaluation)
        bucket.sort(key=lambda ev: ev.fitness.lexicographic_key_within_bucket(), reverse=True)
        retained = bucket[: self.top_k_per_cell]
        self._cells[cell] = retained
        return any(ev is evaluation for ev in retained)

    @staticmethod
    def _approximant_signature(evaluation: CandidateEvaluation) -> tuple[tuple[str, str], ...] | None:
        if evaluation.gate1_summary is None:
            return None
        rows = evaluation.gate1_summary.get("scale_diagnostics") or []
        return tuple((str(r["p_n"]), str(r["q_n"])) for r in rows)

    def all_elites(self) -> list[CandidateEvaluation]:
        out: list[CandidateEvaluation] = []
        for cell in sorted(self._cells.keys()):
            out.extend(self._cells[cell])
        return out

    def cell_count(self) -> int:
        return len(self._cells)

    def to_dict(self) -> dict[str, Any]:
        cells_json: dict[str, list[dict[str, Any]]] = {}
        for (fam, den_b), evals in sorted(self._cells.items()):
            cells_json[f"{fam}::{den_b}"] = [ev.to_dict() for ev in evals]
        return sanitize_large_ints(
            {
                "top_k_per_cell": format_exact_int(self.top_k_per_cell),
                "gallery_screen_status": "not_evaluated_by_numeric_evaluator",
                "total_evaluated": self.total_evaluated,
                "unique_eligible_constructions": self.unique_eligible_seen,
                "occupied_diversity_cells": self.cell_count(),
                "finite_scale_ineligible_count": len(self.rejected_gate0_records),
                "rejected_gate0_count": len(self.rejected_gate0_records),
                "rejected_gate0_records": self.rejected_gate0_records,
                "inconclusive_numerical_count": len(self.inconclusive_records),
                "inconclusive_numerical_records": self.inconclusive_records,
                "infrastructure_failure_count": len(self.infrastructure_failure_records),
                "infrastructure_failure_records": self.infrastructure_failure_records,
                "cells": cells_json,
                "caveat": FINITE_EVIDENCE_CAVEAT,
            }
        )


def validate_in_shared_s1_box(candidate: PeriodIntegralCandidate, config: SearchConfig) -> None:
    """Verify `candidate` lies inside the shared Scout S1 parameter box for `config` (`D13`)."""
    if len(candidate.weight_even_coeffs) > config.max_weight_terms:
        raise ValueError(
            f"{candidate.candidate_id}: len(weight_even_coeffs)={len(candidate.weight_even_coeffs)} "
            f"exceeds max_weight_terms={config.max_weight_terms}"
        )
    if any(abs(c) > config.max_abs_coeff for c in candidate.weight_even_coeffs):
        raise ValueError(
            f"{candidate.candidate_id}: weight_even_coeffs={[format_exact_int(c) for c in candidate.weight_even_coeffs]} "
            f"exceeds max_abs_coeff={format_exact_int(config.max_abs_coeff)}"
        )
    if candidate.kernel_family == "dalzell_power4":
        if (
            candidate.a_slope not in (1, 2)
            or candidate.a_offset not in (0, 1)
            or candidate.b_slope != 0
            or candidate.b_offset != 0
            or candidate.denom_slope != 0
            or candidate.denom_offset not in (1, 2)
        ):
            raise ValueError(
                f"{candidate.candidate_id}: dalzell_power4 exponents lie outside shared S1 box"
            )
    else:
        if (
            candidate.a_slope not in (1, 2, 3)
            or candidate.a_offset not in (0, 1)
            or candidate.b_slope not in (1, 2, 3)
            or candidate.b_offset not in (0, 1)
            or candidate.denom_slope not in (0, 1, 2)
            or candidate.denom_offset not in (1, 2)
        ):
            raise ValueError(
                f"{candidate.candidate_id}: even_jacobi exponents lie outside shared S1 box"
            )


def _clamp_seed_coeffs(
    coeffs: Sequence[int],
    config: SearchConfig,
) -> tuple[int, ...]:
    trimmed = [
        max(-config.max_abs_coeff, min(config.max_abs_coeff, int(c)))
        for c in list(coeffs)[: config.max_weight_terms]
    ]
    return canonicalize_weight_coeffs(trimmed)


def default_s1_seed_population(config: SearchConfig | None = None) -> list[PeriodIntegralCandidate]:
    """Initial Scout S1 seed population clamped to `config` parameter bounds (`D13`)."""
    cfg = config if config is not None else SearchConfig()
    return [
        PeriodIntegralCandidate(
            candidate_id="seed_dalzell_baseline",
            kernel_family="dalzell_power4",
            a_slope=1,
            a_offset=0,
            b_slope=0,
            b_offset=0,
            denom_slope=0,
            denom_offset=1,
            weight_even_coeffs=_clamp_seed_coeffs((1,), cfg),
        ),
        PeriodIntegralCandidate(
            candidate_id="seed_dalzell_cancelling_trap",
            kernel_family="dalzell_power4",
            a_slope=1,
            a_offset=0,
            b_slope=0,
            b_offset=0,
            denom_slope=0,
            denom_offset=1,
            weight_even_coeffs=_clamp_seed_coeffs((1, 1), cfg),
        ),
        PeriodIntegralCandidate(
            candidate_id="seed_even_jacobi_m_n_plus_1",
            kernel_family="even_jacobi",
            a_slope=2,
            a_offset=0,
            b_slope=2,
            b_offset=0,
            denom_slope=1,
            denom_offset=1,
            weight_even_coeffs=_clamp_seed_coeffs((1,), cfg),
        ),
        PeriodIntegralCandidate(
            candidate_id="seed_even_jacobi_weighted",
            kernel_family="even_jacobi",
            a_slope=2,
            a_offset=1,
            b_slope=2,
            b_offset=0,
            denom_slope=1,
            denom_offset=2,
            weight_even_coeffs=_clamp_seed_coeffs((1, -2), cfg),
        ),
    ]


def _sample_nonzero_coeff(rng: random.Random, max_abs_coeff: int) -> int:
    """Sample uniformly from `[-M, -1] U [1, M]` in O(1) memory (`D24`), matching `rng.choice` order."""
    idx = rng.randrange(2 * max_abs_coeff)
    return (-max_abs_coeff + idx) if idx < max_abs_coeff else (idx - max_abs_coeff + 1)


def mutate_period_candidate(
    parent: PeriodIntegralCandidate,
    rng: random.Random,
    new_id: str,
    config: SearchConfig,
) -> PeriodIntegralCandidate:
    """Apply a bounded mutation inside the shared Scout S1 parameter domain (`D13`, `D24`).

    Shared parameter box across seeds, mutations, and random proposals:
    - `dalzell_power4`: `a_slope in {1, 2}`, `a_offset in {0, 1}`, `b_slope = b_offset = 0`,
      `denom_slope = 0`, `denom_offset in {1, 2}`.
    - `even_jacobi`: `a_slope in {1, 2, 3}`, `a_offset in {0, 1}`, `b_slope in {1, 2, 3}`,
      `b_offset in {0, 1}`, `denom_slope in {0, 1, 2}`, `denom_offset in {1, 2}`.
    - Weight polynomial: `1 <= len(coeffs) <= config.max_weight_terms` with raw integer
      coefficients in `[-config.max_abs_coeff, config.max_abs_coeff]` prior to primitive
      `canonicalize_weight_coeffs`.
    """
    # Clamp parent exponents into the shared S1 parameter box on every move (`D13`).
    kernel = parent.kernel_family
    if kernel == "dalzell_power4":
        a_slope = min(max(1, parent.a_slope), 2)
        a_offset = min(max(0, parent.a_offset), 1)
        b_slope, b_offset = 0, 0
        denom_slope = 0
        denom_offset = min(max(1, parent.denom_offset), 2)
    else:
        a_slope = min(max(1, parent.a_slope), 3)
        a_offset = min(max(0, parent.a_offset), 1)
        b_slope = min(max(1, parent.b_slope), 3)
        b_offset = min(max(0, parent.b_offset), 1)
        denom_slope = min(max(0, parent.denom_slope), 2)
        denom_offset = min(max(1, parent.denom_offset), 2)
    coeffs = [
        max(-config.max_abs_coeff, min(config.max_abs_coeff, c))
        for c in list(parent.weight_even_coeffs)[: config.max_weight_terms]
    ]

    move = rng.choice(("tweak_coeff", "extend_poly", "shift_exponents", "switch_kernel"))
    if move == "tweak_coeff":
        idx = rng.randrange(len(coeffs))
        delta = rng.choice((-2, -1, 1, 2))
        coeffs[idx] = max(-config.max_abs_coeff, min(config.max_abs_coeff, coeffs[idx] + delta))
    elif move == "extend_poly" and len(coeffs) < config.max_weight_terms:
        coeffs.append(_sample_nonzero_coeff(rng, config.max_abs_coeff))
    elif move == "shift_exponents":
        if kernel == "dalzell_power4":
            a_slope = rng.choice((1, 2))
            a_offset = rng.choice((0, 1))
            b_slope, b_offset = 0, 0
            denom_slope = 0
            denom_offset = rng.choice((1, 2))
        else:
            a_slope = rng.choice((1, 2, 3))
            a_offset = rng.choice((0, 1))
            b_slope = rng.choice((1, 2, 3))
            b_offset = rng.choice((0, 1))
            denom_slope = rng.choice((0, 1, 2))
            denom_offset = rng.choice((1, 2))
    else:
        kernel = VALID_KERNEL_FAMILIES[0] if kernel == VALID_KERNEL_FAMILIES[1] else VALID_KERNEL_FAMILIES[1]
        if kernel == "dalzell_power4":
            a_slope = min(max(1, a_slope), 2)
            a_offset = rng.choice((0, 1))
            b_slope, b_offset = 0, 0
            denom_slope = 0
            denom_offset = rng.choice((1, 2))
        else:
            a_slope = max(1, min(a_slope, 3))
            a_offset = rng.choice((0, 1))
            b_slope = rng.choice((1, 2, 3))
            b_offset = rng.choice((0, 1))
            denom_slope = rng.choice((0, 1, 2))
            denom_offset = rng.choice((1, 2))

    if all(c == 0 for c in coeffs):
        coeffs[0] = 1

    return PeriodIntegralCandidate(
        candidate_id=new_id,
        kernel_family=kernel,
        a_slope=a_slope,
        a_offset=a_offset,
        b_slope=b_slope,
        b_offset=b_offset,
        denom_slope=denom_slope,
        denom_offset=denom_offset,
        weight_even_coeffs=canonicalize_weight_coeffs(coeffs),
    )


def sample_random_period_candidate(
    rng: random.Random,
    cand_id: str,
    config: SearchConfig,
) -> PeriodIntegralCandidate:
    """Draw one random candidate from the shared bounded raw parameter box (`I1`, `D13`).

    Samples uniformly over `VALID_KERNEL_FAMILIES`, uniform exponent tuples within that
    kernel's parameter box, uniform raw length `1..config.max_weight_terms`, and i.i.d.
    uniform raw coefficients in `-config.max_abs_coeff..config.max_abs_coeff` (with `(1,)`
    fallback if all zero), followed by `canonicalize_weight_coeffs` (which induces the
    natural primitive-polynomial pushforward distribution).
    """
    kernel = rng.choice(VALID_KERNEL_FAMILIES)
    n_terms = rng.randint(1, config.max_weight_terms)
    raw_coeffs = [rng.randint(-config.max_abs_coeff, config.max_abs_coeff) for _ in range(n_terms)]
    if all(c == 0 for c in raw_coeffs):
        raw_coeffs[0] = 1
    if kernel == "dalzell_power4":
        a_slope = rng.choice((1, 2))
        a_offset = rng.choice((0, 1))
        b_slope, b_offset = 0, 0
        denom_slope = 0
        denom_offset = rng.choice((1, 2))
    else:
        a_slope = rng.choice((1, 2, 3))
        a_offset = rng.choice((0, 1))
        b_slope = rng.choice((1, 2, 3))
        b_offset = rng.choice((0, 1))
        denom_slope = rng.choice((0, 1, 2))
        denom_offset = rng.choice((1, 2))
    return PeriodIntegralCandidate(
        candidate_id=cand_id,
        kernel_family=kernel,
        a_slope=a_slope,
        a_offset=a_offset,
        b_slope=b_slope,
        b_offset=b_offset,
        denom_slope=denom_slope,
        denom_offset=denom_offset,
        weight_even_coeffs=canonicalize_weight_coeffs(raw_coeffs),
    )


def run_random_sampling_baseline(
    config: SearchConfig,
    total_evaluations: int,
) -> dict[str, Any]:
    """Run matched-count seeded random proposals over the shared parameter box (`I1`, `D13`)."""
    rng = random.Random(config.seed ^ 0x5A5A5A)
    archive = MapElitesArchive(top_k_per_cell=config.top_k_per_cell)
    for idx in range(total_evaluations):
        cand = sample_random_period_candidate(rng, f"rand_{idx}", config)
        ev = evaluate_period_candidate(
            cand,
            scales=config.scales,
            sentinel_scale=config.sentinel_scale,
            eta=config.eta,
            word_depth=config.word_depth,
            max_poly_degree=config.max_poly_degree,
            max_denom_power=config.max_denom_power,
            timeout_sec=config.per_candidate_timeout_sec,
            prefer_gp=False,
        )
        archive.insert(ev)
    elites = archive.all_elites()
    return {
        "proposal_distribution": "uniform_raw_box_then_primitive_canonicalization",
        "total_evaluated": archive.total_evaluated,
        "unique_eligible_constructions": archive.unique_eligible_seen,
        "occupied_diversity_cells": archive.cell_count(),
        "rejected_gate0_count": len(archive.rejected_gate0_records),
        "inconclusive_numerical_count": len(archive.inconclusive_records),
        "infrastructure_failure_count": len(archive.infrastructure_failure_records),
        "best_empirical_window_slack_delta": max(
            (ev.fitness.empirical_window_slack_delta for ev in elites), default=None
        ),
        "best_net_odd_denom_slack_delta": max(
            (ev.fitness.net_odd_denom_slack_delta for ev in elites), default=None
        ),
    }


def run_evolutionary_search(
    config: SearchConfig | None = None,
    seeds: Sequence[PeriodIntegralCandidate] | None = None,
    archive_path: Path | None = None,
    compare_random_baseline: bool = True,
) -> dict[str, Any]:
    """Run a bounded offline MAP-Elites search pilot and optionally save the JSON archive."""
    cfg = config if config is not None else SearchConfig()
    rng = random.Random(cfg.seed)
    archive = MapElitesArchive(top_k_per_cell=cfg.top_k_per_cell)
    if seeds is not None:
        raw_initial = list(seeds)
        if not raw_initial:
            raise ValueError("Explicit `seeds` population must be non-empty")
        initial = [
            replace(
                cand,
                weight_even_coeffs=canonicalize_weight_coeffs(cand.weight_even_coeffs),
            )
            for cand in raw_initial
        ]
        for cand in initial:
            validate_in_shared_s1_box(cand, cfg)
    else:
        initial = default_s1_seed_population(cfg)

    baseline_eval: CandidateEvaluation | None = None
    for cand in initial:
        ev = evaluate_period_candidate(
            cand,
            scales=cfg.scales,
            sentinel_scale=cfg.sentinel_scale,
            eta=cfg.eta,
            word_depth=cfg.word_depth,
            max_poly_degree=cfg.max_poly_degree,
            max_denom_power=cfg.max_denom_power,
            timeout_sec=cfg.per_candidate_timeout_sec,
            prefer_gp=False,
        )
        if cand.candidate_id == "seed_dalzell_baseline":
            baseline_eval = ev
        archive.insert(ev)

    for gen in range(1, cfg.generations + 1):
        elites = archive.all_elites()
        parent_pool = [
            PeriodIntegralCandidate.from_dict(ev.candidate_spec) for ev in elites
        ] or [initial[0]]
        for child_idx in range(cfg.offspring_per_generation):
            parent = rng.choice(parent_pool)
            child = mutate_period_candidate(
                parent,
                rng,
                new_id=f"gen{gen}_cand{child_idx}",
                config=cfg,
            )
            ev = evaluate_period_candidate(
                child,
                scales=cfg.scales,
                sentinel_scale=cfg.sentinel_scale,
                eta=cfg.eta,
                word_depth=cfg.word_depth,
                max_poly_degree=cfg.max_poly_degree,
                max_denom_power=cfg.max_denom_power,
                timeout_sec=cfg.per_candidate_timeout_sec,
                prefer_gp=False,
            )
            archive.insert(ev)

    elites = archive.all_elites()
    best_window_slack = max(
        (ev.fitness.empirical_window_slack_delta for ev in elites),
        default=None,
    )
    best_net_odd_slack = max(
        (ev.fitness.net_odd_denom_slack_delta for ev in elites),
        default=None,
    )

    random_comp = (
        run_random_sampling_baseline(cfg, archive.total_evaluated)
        if compare_random_baseline
        else None
    )

    report = {
        "pilot": "Scout S1 bounded evolutionary period-integral search",
        "config": cfg.to_dict(),
        "baseline_dalzell": baseline_eval.to_dict() if baseline_eval is not None else None,
        "best_empirical_window_slack_delta": best_window_slack,
        "best_net_odd_denom_slack_delta": best_net_odd_slack,
        "matched_budget_random_baseline": random_comp,
        "archive": archive.to_dict(),
    }

    if archive_path is not None:
        archive_path.parent.mkdir(parents=True, exist_ok=True)
        archive_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    return report


def format_pilot_markdown(report: dict[str, Any]) -> str:
    cfg = report["config"]
    arch = report["archive"]
    lines = [
        "## Bounded Evolutionary Search Receipt (Scout S1 Pilot)",
        "",
        f"- **Seed / Generations / Offspring:** `{cfg['seed']}` / `{cfg['generations']}` / `{cfg['offspring_per_generation']}`",
        f"- **Scales (+ Sentinel) / Margin / Depth:** `{cfg['scales']}` (+ sentinel) / `eta = {cfg['eta']}` / `w = {cfg['word_depth']}`",
        f"- **Evaluated / Unique Eligible / Diversity Cells:** `{arch['total_evaluated']}` / `{arch['unique_eligible_constructions']}` / `{arch['occupied_diversity_cells']}`",
        f"- **Finite-Scale Eligibility Rejections / Inconclusive / Infrastructure Failures:** "
        f"`{arch['rejected_gate0_count']}` / `{arch.get('inconclusive_numerical_count', 0)}` / `{arch['infrastructure_failure_count']}`",
        f"- **Countermodel Gallery Screen:** `{arch['gallery_screen_status']}`",
    ]
    rbase = report.get("matched_budget_random_baseline")
    if rbase is not None:
        lines.append(
            f"- **Matched-budget random baseline (`{rbase['total_evaluated']}` evals):** "
            f"`{rbase['unique_eligible_constructions']}` unique eligible, "
            f"`{rbase['occupied_diversity_cells']}` cells, "
            f"best `Delta_odd = {rbase['best_net_odd_denom_slack_delta']}`"
        )
    lines.extend(
        [
            "",
            "| Cell (`family::denom`) | Candidate | Sentinel Contraction | Net Odd-Denom `Delta_odd` | Window Slack `Delta` | Max Occupied Cells | Last `(L, ord_16, near_coll)` |",
            "| --- | --- | --- | --- | --- | --- | --- |",
        ]
    )
    for cell_key, items in arch["cells"].items():
        for item in items:
            fit = item["fitness"]
            lines.append(
                f"| `{cell_key}` | `{item['candidate_id']}` | `{fit['sentinel_contraction_verified']}` | "
                f"`{fit['net_odd_denom_slack_delta']}` | `{fit['empirical_window_slack_delta']}` | "
                f"`{fit['max_occupied_cells']}` | "
                f"`({fit['last_usable_window_L']}, {fit['last_ord_q_odd_16']}, {fit['last_near_collisions']})` |"
            )
    lines.append("")
    lines.append(f"- **Scope note:** {FINITE_EVIDENCE_CAVEAT}")
    return "\n".join(lines)


def parse_args(argv: Sequence[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=parse_exact_int, default=20261225, help="Deterministic PRNG seed")
    parser.add_argument("--generations", type=int, default=4, help="Bounded generation cap (default: 4)")
    parser.add_argument("--offspring", type=int, default=6, help="Offspring per generation (default: 6)")
    parser.add_argument("--scales", default="1,2,3", help="Comma-separated positive scales (default: 1,2,3)")
    parser.add_argument("--eta", default="1/64", help="Interior rational margin eta in (0, 1/2)")
    parser.add_argument("--word-depth", type=int, default=1, help="Hex word depth w >= 1")
    parser.add_argument("--archive-out", type=Path, help="Optional scratch path to save JSON archive")
    parser.add_argument("--format", choices=("markdown", "json"), default="markdown", help="Console output format")
    return parser.parse_args(argv)


def main(argv: Sequence[str] | None = None) -> int:
    args = parse_args(argv)
    scales = tuple(parse_exact_int(tok.strip()) for tok in args.scales.split(",") if tok.strip())
    cfg = SearchConfig(
        seed=args.seed,
        generations=args.generations,
        offspring_per_generation=args.offspring,
        scales=scales,
        eta=parse_exact_rational(args.eta),
        word_depth=args.word_depth,
    )
    report = run_evolutionary_search(config=cfg, archive_path=args.archive_out)
    if args.format == "json":
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        print(format_pilot_markdown(report))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
