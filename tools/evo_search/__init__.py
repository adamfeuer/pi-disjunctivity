# Copyright (c) 2026 Adam Feuer. All rights reserved.
# SPDX-License-Identifier: MIT
"""Bounded offline evolutionary search over Scout S1 period-integral and rational constructions."""

from tools.evo_search.evaluator import (
    INFRASTRUCTURE_FAILURE_STATUSES,
    STATUS_ELIGIBLE,
    STATUS_EXECUTION_ERROR,
    STATUS_GATE0_REJECTED,
    STATUS_INCONCLUSIVE,
    STATUS_RESOURCE_LIMIT,
    STATUS_TIMEOUT,
    CandidateEvaluation,
    FitnessVector,
    PeriodIntegralCandidate,
    canonicalize_weight_coeffs,
    evaluate_callable_candidate,
    evaluate_period_candidate,
    evaluate_script_candidate_isolated,
)
from tools.evo_search.loop import (
    MapElitesArchive,
    SearchConfig,
    run_evolutionary_search,
    run_random_sampling_baseline,
    validate_in_shared_s1_box,
)

__all__ = [
    "CandidateEvaluation",
    "FitnessVector",
    "INFRASTRUCTURE_FAILURE_STATUSES",
    "MapElitesArchive",
    "PeriodIntegralCandidate",
    "STATUS_ELIGIBLE",
    "STATUS_EXECUTION_ERROR",
    "STATUS_GATE0_REJECTED",
    "STATUS_INCONCLUSIVE",
    "STATUS_RESOURCE_LIMIT",
    "STATUS_TIMEOUT",
    "SearchConfig",
    "canonicalize_weight_coeffs",
    "evaluate_callable_candidate",
    "evaluate_period_candidate",
    "evaluate_script_candidate_isolated",
    "run_evolutionary_search",
    "run_random_sampling_baseline",
    "validate_in_shared_s1_box",
]
