# Copyright (c) 2026 Adam Feuer. All rights reserved.
# SPDX-License-Identifier: MIT
"""Deterministic offline unit tests for Multiplier 2 (`tools/evo_search/`)."""

from __future__ import annotations

from contextlib import redirect_stdout
import errno
from fractions import Fraction
import io
import json
import os
from pathlib import Path
import random
import tempfile
import time
import unittest
from unittest import mock

from tools.evo_search.evaluator import (
    STATUS_ELIGIBLE,
    STATUS_EXECUTION_ERROR,
    STATUS_GATE0_REJECTED,
    STATUS_INCONCLUSIVE,
    STATUS_RESOURCE_LIMIT,
    STATUS_TIMEOUT,
    CandidateEvaluation,
    PeriodIntegralCandidate,
    canonicalize_weight_coeffs,
    evaluate_callable_candidate,
    evaluate_period_candidate,
    evaluate_script_candidate_isolated,
)
from tools.evo_search.loop import (
    MapElitesArchive,
    SearchConfig,
    default_s1_seed_population,
    format_pilot_markdown,
    main as evo_main,
    mutate_period_candidate,
    run_evolutionary_search,
    sample_random_period_candidate,
)
from tools.gate_harness.cli import run_probe
from tools.gate_harness.oracles import (
    certified_affine_pi_interval,
    format_exact_rational,
    parse_exact_int,
    parse_exact_rational,
    rational_period_integral_pi,
)


class EvoSearchUnitTest(unittest.TestCase):
    def test_canonicalize_and_strict_candidate_parameter_validation(self) -> None:
        self.assertEqual(canonicalize_weight_coeffs([0, 0]), (1,))
        self.assertEqual(canonicalize_weight_coeffs([-4, 6, 0]), (2, -3))
        self.assertEqual(canonicalize_weight_coeffs([0, -5, 10]), (0, 1, -2))

        # D10: even_jacobi rejects (b_slope, b_offset) == (0, 0); dalzell_power4 rejects nonzero b_slope
        with self.assertRaises(ValueError):
            PeriodIntegralCandidate(
                candidate_id="bad_ej",
                kernel_family="even_jacobi",
                a_slope=1,
                a_offset=0,
                b_slope=0,
                b_offset=0,
                denom_slope=1,
                denom_offset=1,
                weight_even_coeffs=(1,),
            )
        with self.assertRaises(ValueError):
            PeriodIntegralCandidate(
                candidate_id="bad_dalzell",
                kernel_family="dalzell_power4",
                a_slope=1,
                a_offset=0,
                b_slope=1,
                b_offset=0,
                denom_slope=0,
                denom_offset=1,
                weight_even_coeffs=(1,),
            )

    def test_d4_gate0_rejects_cancelling_log2_and_shifted_567_wronskian_impostor(self) -> None:
        # 1. P(x^2) = 1 + x^2 cancels denominator -> A_n == 0 -> STATUS_GATE0_REJECTED
        cancelling = PeriodIntegralCandidate(
            candidate_id="cancelling",
            kernel_family="dalzell_power4",
            a_slope=1,
            a_offset=0,
            b_slope=0,
            b_offset=0,
            denom_slope=0,
            denom_offset=1,
            weight_even_coeffs=(1, 1),
        )
        ev_cancel = evaluate_period_candidate(cancelling, scales=(1, 2))
        self.assertEqual(ev_cancel.evaluation_status, STATUS_GATE0_REJECTED)
        self.assertFalse(ev_cancel.fitness.finite_scale_eligible)

        # 2. denom_offset = 2 on dalzell_power4 introduces nonzero log(2) residue -> STATUS_GATE0_REJECTED
        log2_contaminated = PeriodIntegralCandidate(
            candidate_id="log2_bad",
            kernel_family="dalzell_power4",
            a_slope=1,
            a_offset=0,
            b_slope=0,
            b_offset=0,
            denom_slope=0,
            denom_offset=2,
            weight_even_coeffs=(1,),
        )
        ev_log2 = evaluate_period_candidate(log2_contaminated, scales=(1, 2))
        self.assertEqual(ev_log2.evaluation_status, STATUS_GATE0_REJECTED)
        self.assertIn("log(2)", ev_log2.fitness.rejection_or_error_reason or "")

        # 3. D4 exact regression: (A_n, B_n) = (n, 3n + 1) at scales (5, 6, 7) where n=7 hits 22/7!
        for test_scales in ((1, 2, 3), (5, 6, 7)):
            ev_imp = evaluate_callable_candidate(
                "wronskian_impostor",
                "custom",
                lambda n: (Fraction(n, 1), Fraction(3 * n + 1, 1)),
                scales=test_scales,
            )
            self.assertEqual(ev_imp.evaluation_status, STATUS_GATE0_REJECTED)
            self.assertFalse(ev_imp.fitness.finite_scale_eligible)
            self.assertIn("convergence screen failed", ev_imp.fitness.rejection_or_error_reason or "")
            # D8: Rejected contraction failure still preserves sentinel_contraction receipt & bounds
            self.assertIsNotNone(ev_imp.sentinel_contraction)
            assert ev_imp.sentinel_contraction is not None
            self.assertEqual(len(ev_imp.sentinel_contraction["scale_bounds"]), 4)

        # 4. D4 Pass 2 regression: even_jacobi a_n=b_n=2n, m_n=2, P(t)=37+35t has
        #    A_1,A_2,A_3,A_5 = (30, 96, 288, 1536) > 0 yet A_6 = 0!
        vanishing_at_6 = PeriodIntegralCandidate(
            candidate_id="vanish_at_6",
            kernel_family="even_jacobi",
            a_slope=2,
            a_offset=0,
            b_slope=2,
            b_offset=0,
            denom_slope=0,
            denom_offset=2,
            weight_even_coeffs=(37, 35),
        )
        ev_sampled_5 = evaluate_period_candidate(vanishing_at_6, scales=(1, 2, 3))
        self.assertEqual(ev_sampled_5.evaluation_status, STATUS_ELIGIBLE)
        # Sampled scales MUST NOT suppress eventual nonvanishing/convergence obligations or claim gallery survival!
        self.assertNotIn("gate0_survival", ev_sampled_5.fitness.to_dict())
        self.assertFalse(hasattr(ev_sampled_5.fitness, "gate0_survival"))
        self.assertEqual(ev_sampled_5.fitness.target_pinning_mode, "sampled_scales_symbolic_pi_integral")
        self.assertIn(
            "eventual_all_scale_A_n_nonvanishing_and_log2_cancellation",
            ev_sampled_5.open_obligations or [],
        )
        self.assertIn(
            "eventual_all_scale_target_convergence",
            ev_sampled_5.open_obligations or [],
        )
        sampled_as = [r["result"]["A_pi"] for r in (ev_sampled_5.period_integral_receipts or [])]
        self.assertEqual(sampled_as, ["30", "96", "288", "1536"])

        # Extending sentinel_scale to 6 directly catches A_6 == 0 while preserving all 4 integral receipts (`D8`)!
        ev_at_6 = evaluate_period_candidate(vanishing_at_6, scales=(1, 2, 3), sentinel_scale=6)
        self.assertEqual(ev_at_6.evaluation_status, STATUS_GATE0_REJECTED)
        self.assertIn("A_n == 0 at scale n=6", ev_at_6.fitness.rejection_or_error_reason or "")
        self.assertEqual(len(ev_at_6.period_integral_receipts or []), 4)
        self.assertEqual(ev_at_6.period_integral_receipts[-1]["result"]["A_pi"], "0")

    def test_d5_separate_timeout_resource_and_error_classifications(self) -> None:
        archive = MapElitesArchive(top_k_per_cell=2)

        # Degree cap exceeded -> STATUS_RESOURCE_LIMIT (NOT counted as mathematical gate0_rejected!)
        huge_deg = PeriodIntegralCandidate(
            candidate_id="huge_deg",
            kernel_family="dalzell_power4",
            a_slope=4,
            a_offset=0,
            b_slope=0,
            b_offset=0,
            denom_slope=0,
            denom_offset=1,
            weight_even_coeffs=(1,),
        )
        ev_res = evaluate_period_candidate(huge_deg, scales=(1, 2, 3), max_poly_degree=32)
        self.assertEqual(ev_res.evaluation_status, STATUS_RESOURCE_LIMIT)
        archive.insert(ev_res)
        self.assertEqual(len(archive.infrastructure_failure_records), 1)
        self.assertEqual(len(archive.rejected_gate0_records), 0)

        # Denominator power cap exceeded -> STATUS_RESOURCE_LIMIT (`D5`)
        huge_denom = PeriodIntegralCandidate(
            candidate_id="huge_denom",
            kernel_family="even_jacobi",
            a_slope=1,
            a_offset=0,
            b_slope=1,
            b_offset=0,
            denom_slope=0,
            denom_offset=150,
            weight_even_coeffs=(1,),
        )
        ev_denom = evaluate_period_candidate(huge_denom, scales=(1, 2), max_denom_power=128)
        self.assertEqual(ev_denom.evaluation_status, STATUS_RESOURCE_LIMIT)

        # Exhausted timeout budget (`timeout_sec=0.0`) grants zero 0.05s bonus (`D5`)
        ev_zero_budget = evaluate_period_candidate(
            default_s1_seed_population()[0],
            scales=(1, 2),
            timeout_sec=0.0,
        )
        self.assertEqual(ev_zero_budget.evaluation_status, STATUS_TIMEOUT)

        # D5 Pass 3: Over-budget callable returning mathematically invalid A_n = 0 MUST be classified
        # as STATUS_TIMEOUT (never STATUS_GATE0_REJECTED)!
        def _slow_zero_a(_n: int) -> tuple[Fraction, Fraction]:
            time.sleep(0.06)
            return (Fraction(0, 1), Fraction(1, 1))

        ev_over_budget_invalid = evaluate_callable_candidate(
            "slow_zero_a",
            "custom",
            _slow_zero_a,
            scales=(1, 2),
            timeout_sec=0.01,
        )
        self.assertEqual(ev_over_budget_invalid.evaluation_status, STATUS_TIMEOUT)

        # D5 Pass 4: Clock-controlled boundary across duplicate-approximant check MUST return STATUS_TIMEOUT!
        clock_ticks = iter([0.0, 0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 1.5, 1.6])
        with mock.patch("tools.evo_search.evaluator.time.monotonic", side_effect=lambda: next(clock_ticks)):
            ev_dup_timeout = evaluate_callable_candidate(
                "dup_over_budget",
                "custom",
                lambda _n: (Fraction(1, 1), Fraction(3, 1)),
                scales=(1, 2),
                sentinel_scale=4,
                timeout_sec=1.0,
            )
        self.assertEqual(ev_dup_timeout.evaluation_status, STATUS_TIMEOUT)

        # D8 Pass 4: Early A_n == 0 rejection preserves `evaluation_context` and observed `sampled_pairs`!
        ev_zero_at_2 = evaluate_callable_candidate(
            "zero_at_2",
            "custom",
            lambda n: (Fraction(1, 1), Fraction(3, 1)) if n == 1 else (Fraction(0, 1), Fraction(7, 1)),
            scales=(1, 2),
            sentinel_scale=4,
        )
        self.assertEqual(ev_zero_at_2.evaluation_status, STATUS_GATE0_REJECTED)
        self.assertEqual(ev_zero_at_2.evaluation_context["scales"], [1, 2])
        self.assertEqual(ev_zero_at_2.evaluation_context["sentinel_scale"], 4)
        self.assertEqual(len(ev_zero_at_2.sampled_pairs or []), 2)
        self.assertEqual(ev_zero_at_2.sampled_pairs[-1]["A_n"], "0")
        self.assertEqual(ev_zero_at_2.sampled_pairs[-1]["B_n"], "7")

        # D8 Pass 3: Terminal-window rejection after valid sentinel contraction (`0, 3, 22/7` at scales (1, 2), sentinel 4)
        # MUST preserve `sentinel_contraction_verified = True` and completed `gate1_summary`!
        seq_map = {
            1: (Fraction(1, 1), Fraction(0, 1)),
            2: (Fraction(1, 1), Fraction(3, 1)),
            4: (Fraction(7, 1), Fraction(22, 1)),
        }
        ev_term_win = evaluate_callable_candidate(
            "empty_terminal_window",
            "custom",
            lambda n: seq_map[n],
            scales=(1, 2),
            sentinel_scale=4,
            effective_rlimits={"RLIMIT_CPU": True},
        )
        self.assertEqual(ev_term_win.evaluation_status, STATUS_GATE0_REJECTED)
        self.assertTrue(ev_term_win.fitness.sentinel_contraction_verified)
        self.assertIsNotNone(ev_term_win.gate1_summary)
        assert ev_term_win.gate1_summary is not None
        self.assertEqual(ev_term_win.gate1_summary["scale_diagnostics"][-1]["usable_window_length_L"], 0)
        term_arch = MapElitesArchive(top_k_per_cell=2)
        term_arch.insert(ev_term_win)
        rej_rec = term_arch.rejected_gate0_records[0]
        self.assertTrue(rej_rec["sentinel_contraction_verified"])
        self.assertIsNotNone(rej_rec["gate1_summary"])
        self.assertEqual(rej_rec["effective_rlimits"], {"RLIMIT_CPU": True})

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            # 1. Infinite loop -> STATUS_TIMEOUT under single subprocess deadline
            hang_py = tmp / "hang_cand.py"
            hang_py.write_text("def candidate_pair(n):\n    while True:\n        pass\n", encoding="utf-8")
            ev_hang = evaluate_script_candidate_isolated(hang_py, scales=(1, 2), timeout_sec=0.4)
            self.assertEqual(ev_hang.evaluation_status, STATUS_TIMEOUT)
            archive.insert(ev_hang)

            # 2. Runtime exception -> STATUS_EXECUTION_ERROR
            crash_py = tmp / "crash_cand.py"
            crash_py.write_text("def candidate_pair(n):\n    raise RuntimeError('boom')\n", encoding="utf-8")
            ev_crash = evaluate_script_candidate_isolated(crash_py, scales=(1, 2), timeout_sec=4.0)
            self.assertEqual(ev_crash.evaluation_status, STATUS_EXECUTION_ERROR)
            archive.insert(ev_crash)
            self.assertEqual(len(archive.infrastructure_failure_records), 3)
            self.assertEqual(len(archive.rejected_gate0_records), 0)

            # 3. Streaming output flood -> killed before parent memory blowup -> STATUS_RESOURCE_LIMIT (`D5`)
            flood_py = tmp / "flood_cand.py"
            flood_py.write_text(
                "import sys\n"
                "def candidate_pair(n):\n"
                "    sys.stdout.write('A' * 200_000)\n"
                "    sys.stdout.flush()\n"
                "    return (1, 3)\n",
                encoding="utf-8",
            )
            ev_flood = evaluate_script_candidate_isolated(
                flood_py,
                scales=(1, 2),
                timeout_sec=4.0,
                max_output_bytes=16_384,
            )
            self.assertEqual(ev_flood.evaluation_status, STATUS_RESOURCE_LIMIT)

            # 4. Descendant retaining inherited stdout/stderr pipe must NOT hang past timeout (`D5`)
            orphan_py = tmp / "orphan_pipe.py"
            orphan_py.write_text(
                "import subprocess, sys, time\n"
                "def candidate_pair(n):\n"
                "    subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(10)'])\n"
                "    time.sleep(5)\n"
                "    return (1, 3)\n",
                encoding="utf-8",
            )
            t_orphan = time.monotonic()
            ev_orphan = evaluate_script_candidate_isolated(orphan_py, scales=(1, 2), timeout_sec=0.4)
            self.assertEqual(ev_orphan.evaluation_status, STATUS_TIMEOUT)
            self.assertLess(time.monotonic() - t_orphan, 2.5)

            # 5. Unrelated fatal signal (`SIGABRT`) -> STATUS_EXECUTION_ERROR, NOT STATUS_TIMEOUT (`D5`)
            abrt_py = tmp / "abrt_cand.py"
            abrt_py.write_text(
                "import os, signal\n"
                "def candidate_pair(n):\n"
                "    os.kill(os.getpid(), signal.SIGABRT)\n",
                encoding="utf-8",
            )
            ev_abrt = evaluate_script_candidate_isolated(abrt_py, scales=(1, 2), timeout_sec=4.0)
            self.assertEqual(ev_abrt.evaluation_status, STATUS_EXECUTION_ERROR)
            self.assertIn("SIGABRT", ev_abrt.fitness.rejection_or_error_reason or "")

            # 6. Valid converging Dalzell script across scales (1, 2) + sentinel 4 -> STATUS_ELIGIBLE + script_sha256
            good_py = tmp / "good_cand.py"
            good_py.write_text(
                "import sympy as sp\n"
                "from tools.gate_harness.oracles import rational_period_integral_pi\n"
                "def candidate_pair(n):\n"
                "    x = sp.Symbol('x')\n"
                "    poly = sp.Poly(x**(4*n) * (1 - x)**(4*n), x)\n"
                "    coeffs = [int(c) for c in reversed(poly.all_coeffs())]\n"
                "    a, b, _, _ = rational_period_integral_pi(coeffs, 1)\n"
                "    return a, b\n",
                encoding="utf-8",
            )
            ev_good = evaluate_script_candidate_isolated(good_py, scales=(1, 2), timeout_sec=5.0)
            self.assertEqual(ev_good.evaluation_status, STATUS_ELIGIBLE)
            self.assertTrue(ev_good.fitness.finite_scale_eligible)
            self.assertEqual(len(ev_good.candidate_spec["script_sha256"]), 64)
            self.assertIsInstance(ev_good.effective_rlimits, dict)
            self.assertIn("RLIMIT_CPU", ev_good.effective_rlimits)

            # D15 Pass 3: Affine-target parity (`TARGET_R = 1, TARGET_S = 1`, i.e. `pi + 1`) between
            # direct `cli.run_probe` and `evaluate_script_candidate_isolated`!
            affine_py = tmp / "affine_pi_plus_1.py"
            affine_py.write_text(
                "import sympy as sp\n"
                "from tools.gate_harness.oracles import rational_period_integral_pi\n"
                "TARGET_R = 1\n"
                "TARGET_S = 1\n"
                "def gate1_pair(n):\n"
                "    x = sp.Symbol('x')\n"
                "    poly = sp.Poly(x**(4*n) * (1 - x)**(4*n), x)\n"
                "    coeffs = [int(c) for c in reversed(poly.all_coeffs())]\n"
                "    a, b, _, _ = rational_period_integral_pi(coeffs, 1)\n"
                "    return a, b + a\n",
                encoding="utf-8",
            )
            direct_rep = run_probe(script_path=affine_py, scales=(1, 2), prefer_gp=False)
            iso_ev = evaluate_script_candidate_isolated(affine_py, scales=(1, 2), timeout_sec=5.0)
            self.assertEqual(iso_ev.evaluation_status, STATUS_ELIGIBLE)
            self.assertEqual(iso_ev.candidate_spec["target_r"], "1")
            self.assertEqual(iso_ev.candidate_spec["target_s"], "1")
            assert iso_ev.gate1_summary is not None
            for idx in range(2):
                d_row = direct_rep["families"][0]["scale_diagnostics"][idx]
                i_row = iso_ev.gate1_summary["scale_diagnostics"][idx]
                for key in ("p_n", "q_n", "certified_horizon_T", "usable_window_length_L", "occupied_cells", "rat_hex_near_collisions"):
                    self.assertEqual(d_row[key], i_row[key], (idx, key))

            # Q7 Pass 3: Same-length, same-mtime replacement in isolated script evaluator executes new bytes!
            q7_iso_py = tmp / "q7_iso.py"
            iso_v1 = "from fractions import Fraction\ndef gate1_pair(n): return (Fraction(1, 1), Fraction(22, 7) if n == 1 else Fraction(355, 113) if n == 2 else Fraction(104348, 33215))\n"
            iso_v2 = "from fractions import Fraction\ndef gate1_pair(n): return (Fraction(0, 1), Fraction(22, 7) if n == 1 else Fraction(355, 113) if n == 2 else Fraction(104348, 33215))\n"
            self.assertEqual(len(iso_v1.encode("utf-8")), len(iso_v2.encode("utf-8")))
            q7_iso_py.write_text(iso_v1, encoding="utf-8")
            st_iso = q7_iso_py.stat()
            ev_iso_1 = evaluate_script_candidate_isolated(q7_iso_py, scales=(1, 2), timeout_sec=5.0)
            q7_iso_py.write_text(iso_v2, encoding="utf-8")
            os.utime(q7_iso_py, ns=(st_iso.st_atime_ns, st_iso.st_mtime_ns))
            ev_iso_2 = evaluate_script_candidate_isolated(q7_iso_py, scales=(1, 2), timeout_sec=5.0)
            self.assertEqual(ev_iso_1.evaluation_status, STATUS_ELIGIBLE)
            self.assertEqual(ev_iso_2.evaluation_status, STATUS_GATE0_REJECTED)
            self.assertNotEqual(ev_iso_1.candidate_spec["script_sha256"], ev_iso_2.candidate_spec["script_sha256"])

            # D17 Pass 4: Receipt-bearing 3-tuple `dalzell_lucas_pair(n)` script works identically in BOTH runners!
            rec_script = tmp / "dalzell_3tuple.py"
            rec_script.write_text(
                "from tools.gate_harness import dalzell_lucas_pair\n"
                "def gate1_pair(n):\n"
                "    return dalzell_lucas_pair(n)\n",
                encoding="utf-8",
            )
            direct_3t = run_probe(script_path=rec_script, scales=(1, 2), prefer_gp=False)
            iso_3t = evaluate_script_candidate_isolated(rec_script, scales=(1, 2), timeout_sec=5.0)
            self.assertEqual(iso_3t.evaluation_status, STATUS_ELIGIBLE)
            assert iso_3t.gate1_summary is not None
            self.assertEqual(
                direct_3t["families"][0]["scale_diagnostics"][0]["oracle_receipts"][0]["operation"],
                "rational_period_integral_pi",
            )
            self.assertEqual(
                iso_3t.gate1_summary["scale_diagnostics"][0]["oracle_receipts"][0]["operation"],
                "rational_period_integral_pi",
            )

            # D17 Pass 4: Ambiguous script defining two distinct `gate1_pair` and `candidate_pair` functions is rejected!
            ambig_py = tmp / "ambig_pair.py"
            ambig_py.write_text(
                "def gate1_pair(n): return (1, 3)\n"
                "def candidate_pair(n): return (1, 4)\n",
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                run_probe(script_path=ambig_py, scales=(1, 2), prefer_gp=False)
            ev_ambig = evaluate_script_candidate_isolated(ambig_py, scales=(1, 2), timeout_sec=4.0)
            self.assertEqual(ev_ambig.evaluation_status, STATUS_EXECUTION_ERROR)
            self.assertIn("Ambiguous script interface", ev_ambig.fitness.rejection_or_error_reason or "")

            # D8 Pass 4: Duplicate-approximant script evaluated at nondefault `(1, 2)+4` vs `(5, 6)+8`
            # retains distinguishing `evaluation_context` and `sampled_pairs` in archive rejection records!
            const_py = tmp / "const_1_3.py"
            const_py.write_text("def gate1_pair(n): return (1, 3)\n", encoding="utf-8")
            ev_dup_12 = evaluate_script_candidate_isolated(const_py, scales=(1, 2), sentinel_scale=4)
            ev_dup_56 = evaluate_script_candidate_isolated(const_py, scales=(5, 6), sentinel_scale=8)
            dup_arch = MapElitesArchive(top_k_per_cell=2)
            dup_arch.insert(ev_dup_12)
            dup_arch.insert(ev_dup_56)
            r12, r56 = dup_arch.rejected_gate0_records
            self.assertEqual(r12["evaluation_context"]["scales"], [1, 2])
            self.assertEqual(r12["evaluation_context"]["sentinel_scale"], 4)
            self.assertEqual([p["scale_n"] for p in r12["sampled_pairs"]], [1, 2, 4])
            self.assertEqual(r56["evaluation_context"]["scales"], [5, 6])
            self.assertEqual(r56["evaluation_context"]["sentinel_scale"], 8)
            self.assertEqual([p["scale_n"] for p in r56["sampled_pairs"]], [5, 6, 8])

    def test_archive_deduplicates_scalar_multiples(self) -> None:
        archive = MapElitesArchive(top_k_per_cell=2)
        c1 = PeriodIntegralCandidate(
            candidate_id="c1",
            kernel_family="even_jacobi",
            a_slope=2,
            a_offset=0,
            b_slope=2,
            b_offset=0,
            denom_slope=1,
            denom_offset=1,
            weight_even_coeffs=(1,),
        )
        c1_scaled = PeriodIntegralCandidate(
            candidate_id="c1_times_3",
            kernel_family="even_jacobi",
            a_slope=2,
            a_offset=0,
            b_slope=2,
            b_offset=0,
            denom_slope=1,
            denom_offset=1,
            weight_even_coeffs=(3,),
        )
        ev1 = evaluate_period_candidate(c1, scales=(1, 2, 3))
        ev2 = evaluate_period_candidate(c1_scaled, scales=(1, 2, 3))
        self.assertTrue(ev1.fitness.finite_scale_eligible)
        self.assertTrue(archive.insert(ev1))
        self.assertFalse(archive.insert(ev2))
        self.assertEqual(len(archive.all_elites()), 1)

        # D35 Pass 9: Exercise BOTH insertion orders on callables sharing sampled rational signature
        # `(3, 22/7, 355/113)` where `Primitive` (`max_cleared_row_gcd = 1`) outranks `Scaled` (`max_cleared_row_gcd = 2`)!
        scaled_pairs = {1: (2, 6), 2: (14, 44), 4: (226, 710)}
        prim_pairs = {1: (1, 3), 2: (7, 22), 4: (113, 355)}
        ev_scaled = evaluate_callable_candidate(
            "scaled_rep", "custom", lambda n: scaled_pairs[n], scales=(1, 2), sentinel_scale=4
        )
        ev_prim = evaluate_callable_candidate(
            "primitive_rep", "custom", lambda n: prim_pairs[n], scales=(1, 2), sentinel_scale=4
        )
        self.assertEqual(ev_scaled.fitness.max_cleared_row_gcd, 2)
        self.assertEqual(ev_prim.fitness.max_cleared_row_gcd, 1)
        self.assertGreater(
            ev_prim.fitness.lexicographic_key_within_bucket(),
            ev_scaled.fitness.lexicographic_key_within_bucket(),
        )

        # Order 1: Scaled first -> Primitive MUST replace Scaled while keeping unique_eligible_seen == 1!
        arch_sp = MapElitesArchive(top_k_per_cell=2)
        self.assertTrue(arch_sp.insert(ev_scaled))
        self.assertTrue(arch_sp.insert(ev_prim))
        self.assertEqual([e.candidate_id for e in arch_sp.all_elites()], ["primitive_rep"])
        self.assertEqual(arch_sp.unique_eligible_seen, 1)

        # Order 2: Primitive first -> Scaled rejected, Primitive retained, unique_eligible_seen == 1!
        arch_ps = MapElitesArchive(top_k_per_cell=2)
        self.assertTrue(arch_ps.insert(ev_prim))
        self.assertFalse(arch_ps.insert(ev_scaled))
        self.assertEqual([e.candidate_id for e in arch_ps.all_elites()], ["primitive_rep"])
        self.assertEqual(arch_ps.unique_eligible_seen, 1)

        # D39 Pass 10: Distinct `candidate_spec` & distinct sampled signature under the SAME `candidate_id`
        # in a 1-entry cell MUST return `False` when the incoming evaluation is discarded!
        d39_existing_pairs = {1: (1, 3), 2: (7, 22), 4: (113, 355)}
        d39_incoming_pairs = {1: (2, 4), 2: (14, 44), 4: (226, 710)}
        ev_d39_first = evaluate_callable_candidate(
            "same_id",
            "custom",
            lambda n: d39_existing_pairs[n],
            candidate_spec={"variant": "existing_primitive"},
            scales=(1, 2),
            sentinel_scale=4,
        )
        ev_d39_second = evaluate_callable_candidate(
            "same_id",
            "custom",
            lambda n: d39_incoming_pairs[n],
            candidate_spec={"variant": "incoming_scaled"},
            scales=(1, 2),
            sentinel_scale=4,
        )
        arch_d39 = MapElitesArchive(top_k_per_cell=1)
        self.assertTrue(arch_d39.insert(ev_d39_first))
        self.assertFalse(arch_d39.insert(ev_d39_second))
        self.assertIs(arch_d39.all_elites()[0], ev_d39_first)

    def test_q2_d8_exact_4x6_pilot_double_replay_and_receipt_reconstruction(self) -> None:
        # Replay the exact reported Scout S1 pilot configuration (4 generations x 6 offspring) twice (Q2).
        cfg = SearchConfig(
            seed=20261225,
            generations=4,
            offspring_per_generation=6,
            top_k_per_cell=2,
            scales=(1, 2, 3),
        )
        rep1 = run_evolutionary_search(config=cfg, compare_random_baseline=True)
        rep2 = run_evolutionary_search(config=cfg, compare_random_baseline=True)

        def _strip_elapsed(obj):
            if isinstance(obj, dict):
                return {k: _strip_elapsed(v) for k, v in obj.items() if k != "elapsed_sec"}
            if isinstance(obj, list):
                return [_strip_elapsed(x) for x in obj]
            return obj

        self.assertEqual(_strip_elapsed(rep1), _strip_elapsed(rep2))
        arch = rep1["archive"]
        self.assertEqual(arch["total_evaluated"], 28)
        self.assertEqual(arch["infrastructure_failure_count"], 0)
        self.assertEqual(arch["rejected_gate0_count"], 5)
        self.assertEqual(arch["unique_eligible_constructions"], 16)
        self.assertEqual(arch["occupied_diversity_cells"], 3)
        self.assertIsNotNone(rep1["matched_budget_random_baseline"])

        # D8: Reconstruct an archived elite's period integral directly from its saved OracleReceipt
        first_cell_elites = next(iter(arch["cells"].values()))
        elite = first_cell_elites[0]
        int_rec = elite["period_integral_receipts"][0]
        coeffs = [parse_exact_rational(s) for s in int_rec["parameters"]["numerator_poly_coeffs"]]
        a_pi, b_rat, c_log2, _ = rational_period_integral_pi(
            coeffs, denom_power=int(int_rec["parameters"]["denom_power"])
        )
        self.assertEqual(str(a_pi), int_rec["result"]["A_pi"])
        self.assertEqual(str(b_rat), int_rec["result"]["B_rat"])
        self.assertEqual(str(c_log2), "0")

        # D8: Reconstruct a REJECTED candidate directly from `rejected_gate0_records[0]`!
        rej = arch["rejected_gate0_records"][0]
        self.assertIn("candidate_spec", rej)
        self.assertTrue(rej["period_integral_receipts"])
        rej_cand = PeriodIntegralCandidate.from_dict(rej["candidate_spec"])
        rej_replay = evaluate_period_candidate(rej_cand, scales=cfg.scales)
        self.assertEqual(rej_replay.evaluation_status, STATUS_GATE0_REJECTED)
        self.assertEqual(rej_replay.fitness.rejection_or_error_reason, rej["reason"])

        with tempfile.TemporaryDirectory() as tmpdir:
            archive_file = Path(tmpdir) / "archive.json"
            with redirect_stdout(io.StringIO()):
                rc = evo_main(
                    [
                        "--seed",
                        "20261225",
                        "--generations",
                        "1",
                        "--offspring",
                        "3",
                        "--archive-out",
                        str(archive_file),
                        "--format",
                        "markdown",
                    ]
                )
            self.assertEqual(rc, 0)
            saved = json.loads(archive_file.read_text(encoding="utf-8"))
            self.assertEqual(saved["config"]["seed"], 20261225)

    def test_d13_shared_parameter_domain_and_config_bounds_across_seeds_mutations_and_random(self) -> None:
        tight_cfg = SearchConfig(max_weight_terms=1, max_abs_coeff=1)
        seeds = default_s1_seed_population(tight_cfg)
        for s in seeds:
            self.assertLessEqual(len(s.weight_even_coeffs), 1)
            self.assertTrue(all(abs(c) <= 1 for c in s.weight_even_coeffs))

        rng = random.Random(12345)
        cur = seeds[0]
        seen_ej_b_offsets: set[int] = set()
        seen_dz_denom_offsets: set[int] = set()
        wide_cfg = SearchConfig(max_weight_terms=3, max_abs_coeff=2)
        for idx in range(80):
            cur = mutate_period_candidate(cur, rng, f"m_{idx}", wide_cfg)
            self.assertLessEqual(len(cur.weight_even_coeffs), 3)
            self.assertTrue(all(abs(c) <= 2 for c in cur.weight_even_coeffs))
            if cur.kernel_family == "even_jacobi":
                seen_ej_b_offsets.add(cur.b_offset)
            else:
                seen_dz_denom_offsets.add(cur.denom_offset)

            rnd = sample_random_period_candidate(rng, f"r_{idx}", wide_cfg)
            self.assertLessEqual(len(rnd.weight_even_coeffs), 3)
            self.assertTrue(all(abs(c) <= 2 for c in rnd.weight_even_coeffs))
        self.assertEqual(seen_ej_b_offsets, {0, 1})
        self.assertEqual(seen_dz_denom_offsets, {1, 2})

        # D13 Pass 3: Explicit `seeds=[]` or out-of-box explicit seeds rejected with ValueError!
        with self.assertRaises(ValueError):
            run_evolutionary_search(config=SearchConfig(generations=1), seeds=[])
        out_of_box_seed = PeriodIntegralCandidate(
            candidate_id="oob",
            kernel_family="even_jacobi",
            a_slope=2,
            a_offset=0,
            b_slope=2,
            b_offset=0,
            denom_slope=0,
            denom_offset=2,
            weight_even_coeffs=(37, 35),
        )
        with self.assertRaises(ValueError):
            run_evolutionary_search(config=SearchConfig(generations=1, max_abs_coeff=6), seeds=[out_of_box_seed])
        # Expanding `max_abs_coeff=37` aligns both explicit seeds and random comparator!
        rep_expanded = run_evolutionary_search(
            config=SearchConfig(generations=1, offspring_per_generation=2, max_abs_coeff=37),
            seeds=[out_of_box_seed],
        )
        self.assertIn("Finite-Scale Eligibility Rejections", format_pilot_markdown(rep_expanded))

        # I13 Pass 4: Explicit seed with trailing zeros/common factor `(2, 0, 0, 0, 0)` is canonicalized
        # to `(1,)` before shared-box length validation and degree evaluation!
        trailing_zero_seed = PeriodIntegralCandidate(
            candidate_id="trailing_zeros",
            kernel_family="dalzell_power4",
            a_slope=1,
            a_offset=0,
            b_slope=0,
            b_offset=0,
            denom_slope=0,
            denom_offset=1,
            weight_even_coeffs=(2, 0, 0, 0, 0),
        )
        rep_norm = run_evolutionary_search(
            config=SearchConfig(generations=0, max_weight_terms=4),
            seeds=[trailing_zero_seed],
            compare_random_baseline=False,
        )
        norm_elites = next(iter(rep_norm["archive"]["cells"].values()))
        self.assertEqual(norm_elites[0]["candidate_spec"]["weight_even_coeffs"], [1])

    def test_d5_d17_d20_i16_pass5_post_deser_deadline_encoding_inconclusive_and_config_validation(self) -> None:
        # I16: Upfront SearchConfig and evaluate_period_candidate validation before SymPy expansion!
        for bad_kwargs in (
            {"scales": (2, 1)},
            {"scales": (0, 1)},
            {"scales": (1, 2), "sentinel_scale": 2},
            {"eta": Fraction(1, 2)},
            {"eta": Fraction(0, 1)},
            {"word_depth": 0},
            {"max_poly_degree": 0},
            {"per_candidate_timeout_sec": 0.0},
            {"per_candidate_timeout_sec": float("nan")},
        ):
            with self.assertRaises(ValueError, msg=str(bad_kwargs)):
                SearchConfig(**bad_kwargs)

        seed0 = default_s1_seed_population()[0]
        for bad_eval_kwargs in (
            {"scales": (2, 2)},
            {"scales": (0, 1)},
            {"scales": (1, 2), "sentinel_scale": 2},
            {"eta": Fraction(3, 4)},
            {"word_depth": 0},
            {"max_poly_degree": 0},
            {"max_denom_power": 0},
            {"timeout_sec": float("inf")},
        ):
            with self.assertRaises(ValueError, msg=str(bad_eval_kwargs)):
                evaluate_period_candidate(seed0, **bad_eval_kwargs)

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)

            # D17 Pass 5: Valid PEP 263 `# -*- coding: latin-1 -*-` script with non-UTF-8 Latin-1 bytes
            # succeeds identically in BOTH direct `run_probe` and `evaluate_script_candidate_isolated`!
            latin1_py = tmp / "latin1_probe.py"
            latin1_bytes = (
                b"# -*- coding: latin-1 -*-\n"
                b"# Caf\xe9 Pad\xe9 probe with valid Latin-1 comment\n"
                b"from tools.gate_harness import dalzell_lucas_pair\n"
                b"def gate1_pair(n):\n"
                b"    return dalzell_lucas_pair(n)\n"
            )
            with self.assertRaises(UnicodeDecodeError):
                latin1_bytes.decode("utf-8")
            latin1_py.write_bytes(latin1_bytes)
            cli_lat = run_probe(script_path=latin1_py, scales=(1, 2), prefer_gp=False)
            iso_lat = evaluate_script_candidate_isolated(
                latin1_py, scales=(1, 2), sentinel_scale=3, timeout_sec=5.0
            )
            self.assertEqual(iso_lat.evaluation_status, STATUS_ELIGIBLE)
            self.assertEqual(cli_lat["candidate_script"]["sha256"], iso_lat.candidate_spec["script_sha256"])

            # D5 Pass 5: Deterministic controlled-clock regression where subprocess returns 0 just before
            # deadline (`t = 100.9 <= 101.0`), and payload deserialization finishes after deadline (`t = 101.25 > 101.0`)!
            fake_payload_json = json.dumps(iso_lat.to_dict())
            parent_ticks = iter([100.0, 100.05, 100.1, 100.9, 100.95, 101.25])
            with (
                mock.patch(
                    "tools.evo_search.evaluator.run_bounded_subprocess",
                    return_value=(0, fake_payload_json + "\n", ""),
                ),
                mock.patch(
                    "tools.evo_search.evaluator.time.monotonic",
                    side_effect=lambda: next(parent_ticks),
                ),
            ):
                ev_late_deser = evaluate_script_candidate_isolated(
                    latin1_py, scales=(1, 2), sentinel_scale=3, timeout_sec=1.0
                )
            self.assertEqual(ev_late_deser.evaluation_status, STATUS_TIMEOUT)
            self.assertAlmostEqual(ev_late_deser.elapsed_sec, 1.25, places=5)
            self.assertIsNotNone(ev_late_deser.gate1_summary)
            self.assertIsNotNone(ev_late_deser.sampled_pairs)

        # D20 Pass 5 Counterexample A: Preperiod `130 > 128` (`r = 16^(-130), s = 0`)
        r_130 = Fraction(1, 16 ** 130)
        approx_130 = {
            1: (Fraction(16 ** 130, 1), Fraction(3, 1)),
            2: (Fraction(7 * (16 ** 130), 1), Fraction(22, 1)),
            4: (Fraction(113 * (16 ** 130), 1), Fraction(355, 1)),
        }
        ev_20a_ext = evaluate_callable_candidate(
            "d20_preperiod_130_extended",
            "custom",
            lambda n: approx_130[n],
            scales=(1, 2),
            sentinel_scale=4,
            target_r=r_130,
            target_s=Fraction(0, 1),
        )
        # Adaptive preperiod extension discovers the true nonempty post-preperiod window (`L = 1` at shift 130)!
        self.assertEqual(ev_20a_ext.evaluation_status, STATUS_ELIGIBLE)
        self.assertEqual(ev_20a_ext.fitness.last_usable_window_L, 1)

        # When scan cap is artificially restricted below preperiod (`max_adaptive_shift_scan=64 < 130`),
        # truncation MUST be classified as `STATUS_INCONCLUSIVE`, NEVER `STATUS_GATE0_REJECTED`!
        ev_20a_trunc = evaluate_callable_candidate(
            "d20_preperiod_130_capped",
            "custom",
            lambda n: approx_130[n],
            scales=(1, 2),
            sentinel_scale=4,
            target_r=r_130,
            target_s=Fraction(0, 1),
            max_adaptive_shift_scan=64,
        )
        self.assertEqual(ev_20a_trunc.evaluation_status, STATUS_INCONCLUSIVE)

        # D20 Pass 5 Counterexample B: `U = certified_affine_pi_interval(1, 0, 64)[1]`, `r = 1, s = 2 - U`
        _, u_64, _ = certified_affine_pi_interval(r=Fraction(1, 1), s=Fraction(0, 1), hex_digits=64)
        approx_20b = {
            1: (Fraction(101, 1), Fraction(200, 1)),  # 2 - 2/101
            2: (Fraction(101, 1), Fraction(201, 1)),  # 2 - 1/101
            4: (Fraction(303, 1), Fraction(605, 1)),  # 2 - 1/303
        }
        ev_20b_refined = evaluate_callable_candidate(
            "d20_contraction_refined",
            "custom",
            lambda n: approx_20b[n],
            scales=(1, 2),
            sentinel_scale=4,
            target_r=Fraction(1, 1),
            target_s=Fraction(2, 1) - u_64,
        )
        # Precision doubling (`64 -> 128` hex digits) resolves the boundary and certifies eligibility!
        self.assertEqual(ev_20b_refined.evaluation_status, STATUS_ELIGIBLE)
        self.assertGreaterEqual(ev_20b_refined.sentinel_contraction["hex_digits_used"], 128)

        # When precision cap prevents resolving the `u_128` boundary (`max_contraction_hex_digits=64`),
        # the uncertified comparison is classified as `STATUS_INCONCLUSIVE`, NEVER `STATUS_GATE0_REJECTED`!
        _, u_128, _ = certified_affine_pi_interval(r=Fraction(1, 1), s=Fraction(0, 1), hex_digits=128)
        ev_20b_inconc = evaluate_callable_candidate(
            "d20_contraction_inconclusive",
            "custom",
            lambda n: approx_20b[n],
            scales=(1, 2),
            sentinel_scale=4,
            target_r=Fraction(1, 1),
            target_s=Fraction(2, 1) - u_128,
            max_contraction_hex_digits=64,
        )
        self.assertEqual(ev_20b_inconc.evaluation_status, STATUS_INCONCLUSIVE)

        inc_arch = MapElitesArchive(top_k_per_cell=2)
        inc_arch.insert(ev_20a_trunc)
        inc_arch.insert(ev_20b_inconc)
        self.assertEqual(len(inc_arch.rejected_gate0_records), 0)
        self.assertEqual(len(inc_arch.inconclusive_records), 2)
        self.assertEqual(inc_arch.to_dict()["inconclusive_numerical_count"], 2)

        # D10, D17, D24, I18 Pass 6 regressions:
        # 1) D24: O(1)-memory mutation under `max_abs_coeff = 10**9` (and `1 << 15000` serialization)
        big_box_cfg = SearchConfig(
            max_abs_coeff=10 ** 9,
            max_weight_terms=4,
            eta=Fraction(1, 1 << 15_000),
        )
        cfg_json = json.loads(json.dumps(big_box_cfg.to_dict()))
        self.assertEqual(parse_exact_rational(cfg_json["eta"]), Fraction(1, 1 << 15_000))
        rng_d24 = random.Random(20261226)
        cur_d24 = seed0
        saw_extended = False
        t_mut = time.monotonic()
        for idx in range(40):
            cur_d24 = mutate_period_candidate(cur_d24, rng_d24, f"d24_{idx}", big_box_cfg)
            if len(cur_d24.weight_even_coeffs) > 1:
                saw_extended = True
        self.assertTrue(saw_extended)
        self.assertLess(time.monotonic() - t_mut, 0.5)

        big_cand = PeriodIntegralCandidate(
            candidate_id="big_coeff_cand",
            kernel_family="dalzell_power4",
            a_slope=1,
            a_offset=0,
            b_slope=0,
            b_offset=0,
            denom_slope=0,
            denom_offset=1,
            weight_even_coeffs=(1, 1 << 15_000),
        )
        big_cand_rt = PeriodIntegralCandidate.from_dict(json.loads(json.dumps(big_cand.to_dict())))
        self.assertEqual(big_cand_rt.weight_even_coeffs, (1, 1 << 15_000))

        # 2) D10 & D17: Annotation-dependent script (`__annotations__["n"]` is `int`, not `'int'`)
        # AND huge `target_r = Fraction(1, 1 << 15000)` + `eta = Fraction(1, 1 << 15000)` transport!
        with tempfile.TemporaryDirectory() as tmpdir2:
            annot_py = Path(tmpdir2) / "annot_probe.py"
            annot_py.write_text(
                "from tools.gate_harness import dalzell_lucas_pair\n"
                "def gate1_pair(n: int):\n"
                "    convert = gate1_pair.__annotations__['n']\n"
                "    if not isinstance(convert, type):\n"
                "        raise TypeError(f'Inherited postponed annotations unexpectedly: {convert!r}')\n"
                "    return dalzell_lucas_pair(convert(n))\n",
                encoding="utf-8",
            )
            cli_ann = run_probe(script_path=annot_py, scales=(1, 2), prefer_gp=False)
            iso_ann = evaluate_script_candidate_isolated(
                annot_py, scales=(1, 2), sentinel_scale=3, timeout_sec=5.0
            )
            self.assertEqual(iso_ann.evaluation_status, STATUS_ELIGIBLE)
            self.assertEqual(cli_ann["candidate_script"]["sha256"], iso_ann.candidate_spec["script_sha256"])

            big_r = Fraction(1, 1 << 15_000)
            big_s = Fraction(1, 1 << 4_500_000)  # > 1.12 MB hex string (exceeds macOS 1 MiB ARG_MAX if placed in argv!)
            big_eta = Fraction(1, 1 << 15_000)
            self.assertGreater(len(format_exact_rational(big_s)), 1_100_000)
            iso_big_r = evaluate_script_candidate_isolated(
                annot_py,
                scales=(1, 2),
                sentinel_scale=3,
                target_r=big_r,
                target_s=big_s,
                eta=big_eta,
                timeout_sec=10.0,
                max_output_bytes=25_000_000,
            )
            # I26 Pass 8: Require positive evidence of completed worker evaluation (`STATUS_GATE0_REJECTED`
            # with worker-generated `sampled_pairs` and `certified_false` contraction verdict, NOT timeout)!
            self.assertEqual(iso_big_r.evaluation_status, STATUS_GATE0_REJECTED)
            self.assertEqual(len(iso_big_r.sampled_pairs or []), 3)
            self.assertIsNotNone(iso_big_r.sentinel_contraction)
            self.assertEqual(iso_big_r.sentinel_contraction["contraction_verdict"], "certified_false")
            self.assertEqual(parse_exact_rational(iso_big_r.candidate_spec["target_r"]), big_r)
            self.assertEqual(parse_exact_rational(iso_big_r.candidate_spec["target_s"]), big_s)
            self.assertEqual(parse_exact_rational(iso_big_r.evaluation_context["eta"]), big_eta)
            # Ensure full JSON serialization of the returned CandidateEvaluation succeeds under default 4300 limit!
            json.dumps(iso_big_r.to_dict())

        # 3) I18: Single finite sentinel screen is NOT an asymptotic convergence proof:
        # `(n, 3n + 1)` passes at `scales=(3, 5), sentinel_scale=7, eta=1/16` while retaining explicit open obligations!
        ev_i18 = evaluate_callable_candidate(
            "impostor_passes_3_5_7",
            "custom",
            lambda n: (Fraction(n, 1), Fraction(3 * n + 1, 1)),
            scales=(3, 5),
            sentinel_scale=7,
            eta=Fraction(1, 16),
        )
        self.assertEqual(ev_i18.evaluation_status, STATUS_ELIGIBLE)
        self.assertIn("unproved_analytic_identity_pinning_limit_to_target_theta", ev_i18.open_obligations)
        self.assertIn("eventual_all_scale_target_convergence", ev_i18.open_obligations)

        # 4) D10 Pass 7: Full `evaluate_period_candidate` + `MapElitesArchive` + `json.dumps` evaluation
        # of a candidate producing huge nonzero `C_log2 = 2 * ((1 << 15_000) - 1)`!
        large_log2_cand = PeriodIntegralCandidate(
            candidate_id="large_log2",
            kernel_family="dalzell_power4",
            a_slope=1,
            a_offset=0,
            b_slope=0,
            b_offset=0,
            denom_slope=0,
            denom_offset=2,
            weight_even_coeffs=(1, 1 << 15_000),
        )
        ev_large_log2 = evaluate_period_candidate(large_log2_cand, scales=(1, 2), sentinel_scale=3)
        self.assertEqual(ev_large_log2.evaluation_status, STATUS_GATE0_REJECTED)
        self.assertIn("0x", ev_large_log2.fitness.rejection_or_error_reason or "")
        expected_c_log2 = Fraction(2 * ((1 << 15_000) - 1), 1)
        self.assertEqual(
            parse_exact_rational(ev_large_log2.period_integral_receipts[0]["result"]["C_log2"]),
            expected_c_log2,
        )
        log2_arch = MapElitesArchive(top_k_per_cell=2)
        log2_arch.insert(ev_large_log2)
        log2_arch_json = json.loads(json.dumps(log2_arch.to_dict()))
        self.assertEqual(log2_arch_json["rejected_gate0_count"], 1)

        # 5) D27 & I24 Pass 7: Subprocess launch `OSError` (`E2BIG` -> `STATUS_RESOURCE_LIMIT`,
        # `ENOENT` -> `STATUS_EXECUTION_ERROR`) returns structured `CandidateEvaluation`, and
        # `SearchConfig(max_weight_terms=10**9)` raises `ValueError` upfront!
        with self.assertRaises(ValueError):
            SearchConfig(max_weight_terms=10 ** 9)

        with tempfile.TemporaryDirectory() as tmpdir3:
            tiny_py = Path(tmpdir3) / "tiny.py"
            tiny_py.write_text("def gate1_pair(n): return (1, 3)\n", encoding="utf-8")
            with mock.patch(
                "tools.gate_harness.oracles.subprocess.Popen",
                side_effect=OSError(errno.E2BIG, "Argument list too long"),
            ):
                ev_e2big = evaluate_script_candidate_isolated(tiny_py, scales=(1, 2), sentinel_scale=3)
            self.assertEqual(ev_e2big.evaluation_status, STATUS_RESOURCE_LIMIT)
            self.assertIn("E2BIG", ev_e2big.fitness.rejection_or_error_reason or "")
            self.assertIsNotNone(ev_e2big.evaluation_context)

            with mock.patch(
                "tools.gate_harness.oracles.subprocess.Popen",
                side_effect=OSError(errno.ENOENT, "No such file or directory"),
            ):
                ev_enoent = evaluate_script_candidate_isolated(tiny_py, scales=(1, 2), sentinel_scale=3)
            self.assertEqual(ev_enoent.evaluation_status, STATUS_EXECUTION_ERROR)
            self.assertIn("ENOENT", ev_enoent.fitness.rejection_or_error_reason or "")

            # 6) D30 Pass 8: Controlled-clock regression where framing consumes remaining allowance
            # (`0.2s` budget, `0.15s` remaining before framing, `0.30s` spent framing -> `-0.15s` after framing):
            # worker MUST NOT be launched (`run_bounded_subprocess` never called) and status is `STATUS_TIMEOUT`!
            framing_ticks = iter([100.0, 100.05, 100.35, 100.36])
            with (
                mock.patch("tools.evo_search.evaluator.run_bounded_subprocess") as mock_subproc,
                mock.patch(
                    "tools.evo_search.evaluator.time.monotonic",
                    side_effect=lambda: next(framing_ticks),
                ),
            ):
                ev_frame_to = evaluate_script_candidate_isolated(
                    tiny_py, scales=(1, 2), sentinel_scale=3, timeout_sec=0.2
                )
            mock_subproc.assert_not_called()
            self.assertEqual(ev_frame_to.evaluation_status, STATUS_TIMEOUT)
            self.assertIn("stdin framing", ev_frame_to.fitness.rejection_or_error_reason or "")

            # 7) D31 Pass 8: Direct-versus-isolated invalid-parameter parity (`bool` and `float` scales,
            # sentinel_scale, and word_depth MUST raise `ValueError` rather than coercing `True -> 1` or `1.5 -> 1`)!
            for bad_param_kwargs in (
                {"scales": (True, 2)},
                {"scales": (1.5, 2.5)},
                {"scales": (1, 2), "sentinel_scale": True},
                {"scales": (1, 2), "sentinel_scale": 3.5},
                {"scales": (1, 2), "word_depth": True},
                {"scales": (1, 2), "word_depth": 1.5},
            ):
                with self.assertRaises(ValueError, msg=f"callable {bad_param_kwargs}"):
                    evaluate_callable_candidate("bad_p", "custom", lambda n: (1, 3), **bad_param_kwargs)  # type: ignore[arg-type]
                with self.assertRaises(ValueError, msg=f"period {bad_param_kwargs}"):
                    evaluate_period_candidate(seed0, **bad_param_kwargs)  # type: ignore[arg-type]
                with self.assertRaises(ValueError, msg=f"isolated {bad_param_kwargs}"):
                    evaluate_script_candidate_isolated(tiny_py, **bad_param_kwargs)  # type: ignore[arg-type]

        # 8) D10 Pass 8: Accepted oversized scale parameters (`scales=(1, 1 << 15_000)`) serialize cleanly
        # across `CandidateEvaluation.to_dict()`, `CandidateEvaluation.from_dict()`, `MapElitesArchive.to_dict()`,
        # and `evaluate_period_candidate` degree-cap rejections under default `int_max_str_digits = 4300`!
        ev_big_scale = evaluate_callable_candidate(
            "large_scale",
            "custom",
            lambda n: (1, 3),
            scales=(1, 1 << 15_000),
        )
        self.assertEqual(ev_big_scale.evaluation_status, STATUS_GATE0_REJECTED)
        ev_big_json = json.loads(json.dumps(ev_big_scale.to_dict()))
        self.assertIn("0x", str(ev_big_json["evaluation_context"]["scales"][1]))
        ev_big_rt = CandidateEvaluation.from_dict(ev_big_json)
        self.assertEqual(ev_big_rt.evaluation_status, STATUS_GATE0_REJECTED)
        big_scale_arch = MapElitesArchive(top_k_per_cell=1 << 15_000)
        big_scale_arch.insert(ev_big_scale)
        arch_big_json = json.loads(json.dumps(big_scale_arch.to_dict()))
        self.assertIn("0x", str(arch_big_json["top_k_per_cell"]))

        ev_big_period_scale = evaluate_period_candidate(seed0, scales=(1, 1 << 15_000))
        self.assertEqual(ev_big_period_scale.evaluation_status, STATUS_RESOURCE_LIMIT)
        json.dumps(ev_big_period_scale.to_dict())

        # 9) D10 Pass 9: Successful `STATUS_ELIGIBLE` callable evaluation at `scales=(1, 1 << 15_000)`
        # computes `net_odd_slack` without `float(dn)` `OverflowError` and serializes cleanly!
        m_big = 1 << 15_000
        succ_pairs = {1: (1, 3), m_big: (7, 22), 2 * m_big - 1: (113, 355)}
        ev_big_succ = evaluate_callable_candidate(
            "large_success",
            "custom",
            lambda n: succ_pairs[n],
            scales=(1, m_big),
        )
        self.assertEqual(ev_big_succ.evaluation_status, STATUS_ELIGIBLE)
        self.assertEqual(ev_big_succ.fitness.net_odd_denom_slack_delta, 0.0)
        ev_big_succ_json = json.loads(json.dumps(ev_big_succ.to_dict()))
        self.assertEqual(
            CandidateEvaluation.from_dict(ev_big_succ_json).evaluation_status,
            STATUS_ELIGIBLE,
        )

        # 10) D37 Pass 10: Invalid affine targets (`TARGET_R = 0` or `target_r = 0` / `True`) MUST raise `ValueError`
        # directly and produce `STATUS_EXECUTION_ERROR` (NEVER `STATUS_GATE0_REJECTED`) in isolated execution across
        # duplicate `(1, 3)`, zero-coefficient `(0, 1)`, and distinct `(1, 3*n + 1)` pair scripts!
        for pair_body in ("(1, 3)", "(0, 1)", "(n, 3 * n + 1)"):
            with self.assertRaises(ValueError, msg=pair_body):
                evaluate_callable_candidate(
                    "bad_r0",
                    "custom",
                    eval(f"lambda n: {pair_body}"),
                    target_r=Fraction(0, 1),
                    scales=(1, 2),
                    sentinel_scale=3,
                )
        with tempfile.TemporaryDirectory() as tmpdir_d37:
            for idx, pair_body in enumerate(("(1, 3)", "(0, 1)", "(n, 3 * n + 1)")):
                bad_r0_py = Path(tmpdir_d37) / f"bad_r0_{idx}.py"
                bad_r0_py.write_text(
                    f"TARGET_R = 0\ndef gate1_pair(n):\n    return {pair_body}\n",
                    encoding="utf-8",
                )
                with self.assertRaises(ValueError, msg=pair_body):
                    run_probe(script_path=bad_r0_py, scales=(1, 2), prefer_gp=False)
                iso_r0 = evaluate_script_candidate_isolated(
                    bad_r0_py, scales=(1, 2), sentinel_scale=3
                )
                self.assertEqual(iso_r0.evaluation_status, STATUS_EXECUTION_ERROR, pair_body)
                self.assertNotEqual(iso_r0.evaluation_status, STATUS_GATE0_REJECTED, pair_body)

        # 11) D40 Pass 11: Nonfinite/boolean `start_monotonic` / `deadline_monotonic` raise `ValueError`,
        # and a LATER finite `deadline_monotonic` (or future `start_monotonic`) CANNOT supersede `timeout_sec`!
        for bad_timing in (
            {"deadline_monotonic": float("inf")},
            {"deadline_monotonic": float("-inf")},
            {"deadline_monotonic": float("nan")},
            {"deadline_monotonic": True},
            {"start_monotonic": float("inf")},
            {"start_monotonic": float("nan")},
            {"start_monotonic": False},
        ):
            with self.assertRaises(ValueError, msg=str(bad_timing)):
                evaluate_callable_candidate(
                    "bad_timing", "custom", lambda n: (1, 3), scales=(1, 2), **bad_timing  # type: ignore[arg-type]
                )

        # Controlled-clock D40 regression: `timeout_sec = 0.01`, `deadline_monotonic = 9999.0` (`>> t0 + 0.01`),
        # callable takes `0.06s` and returns invalid `(0, 1)` -> MUST return `STATUS_TIMEOUT`, NEVER `STATUS_GATE0_REJECTED`!
        d40_ticks = iter([100.0, 100.0, 100.0, 100.06, 100.06])
        with mock.patch("tools.evo_search.evaluator.time.monotonic", side_effect=lambda: next(d40_ticks)):
            ev_d40_late = evaluate_callable_candidate(
                "d40_late_invalid",
                "custom",
                lambda _n: (Fraction(0, 1), Fraction(1, 1)),
                scales=(1, 2),
                timeout_sec=0.01,
                deadline_monotonic=9999.0,
            )
        self.assertEqual(ev_d40_late.evaluation_status, STATUS_TIMEOUT)

        # 12) D41 Pass 11: Unterminated progress output (`print('.', end='')` and direct OS fd-1 writes)
        # MUST NOT corrupt the isolated worker's JSON result channel on either rejected or eligible candidates!
        with tempfile.TemporaryDirectory() as tmpdir_d41:
            dup_prog_py = Path(tmpdir_d41) / "dup_prog.py"
            dup_prog_py.write_text(
                "import os\n"
                "def gate1_pair(n):\n"
                "    print('.', end='')\n"
                "    os.write(1, b'#')\n"
                "    return (1, 3)\n",
                encoding="utf-8",
            )
            ev_d41_rej = evaluate_script_candidate_isolated(
                dup_prog_py, scales=(1, 2), sentinel_scale=4, timeout_sec=5.0
            )
            self.assertEqual(ev_d41_rej.evaluation_status, STATUS_GATE0_REJECTED)
            self.assertEqual(len(ev_d41_rej.sampled_pairs or []), 3)

            elig_prog_py = Path(tmpdir_d41) / "elig_prog.py"
            elig_prog_py.write_text(
                "import os\n"
                "from tools.gate_harness import dalzell_lucas_pair\n"
                "def gate1_pair(n):\n"
                "    print('.', end='')\n"
                "    os.write(1, b'#')\n"
                "    return dalzell_lucas_pair(n)\n",
                encoding="utf-8",
            )
            ev_d41_elig = evaluate_script_candidate_isolated(
                elig_prog_py, scales=(1, 2), sentinel_scale=4, timeout_sec=5.0
            )
            self.assertEqual(ev_d41_elig.evaluation_status, STATUS_ELIGIBLE)
            self.assertEqual(len(ev_d41_elig.sampled_pairs or []), 3)

        # 13) I35 Pass 11: Caller-asserted `target_pinning_mode="sampled_scales_symbolic_pi_integral"`
        # without value-matched `period_integral_receipts` is downgraded and retains the analytic obligation!
        unver_pairs = {1: (1, 3), 2: (7, 22), 4: (113, 355)}
        ev_i35 = evaluate_callable_candidate(
            "caller_asserted_symbolic",
            "custom",
            lambda n: unver_pairs[n],
            scales=(1, 2),
            sentinel_scale=4,
            target_pinning_mode="sampled_scales_symbolic_pi_integral",
        )
        self.assertEqual(ev_i35.evaluation_status, STATUS_ELIGIBLE)
        self.assertEqual(
            ev_i35.fitness.target_pinning_mode,
            "caller_asserted_unverified_symbolic_claim",
        )
        self.assertIn(
            "unproved_analytic_identity_pinning_limit_to_target_theta",
            ev_i35.open_obligations or [],
        )

        # 14) D43 Pass 12: Zero-coefficient (`(0, 1)`) and duplicate-approximant (`(1, 3)`) early rejections
        # with malformed, nonempty `period_integral_receipts=[{}]` MUST downgrade `target_pinning_mode` to
        # `"caller_asserted_unverified_symbolic_claim"` and retain `"unproved_analytic_identity_pinning_limit_to_target_theta"`
        # in both `ev.to_dict()` and `MapElitesArchive.rejected_gate0_records`!
        d43_arch = MapElitesArchive(top_k_per_cell=2)
        for d43_id, d43_fn in (
            ("d43_zero_coeff", lambda _n: (Fraction(0, 1), Fraction(1, 1))),
            ("d43_dup_approx", lambda _n: (Fraction(1, 1), Fraction(3, 1))),
        ):
            ev_d43 = evaluate_callable_candidate(
                d43_id,
                "custom",
                d43_fn,
                scales=(1, 2),
                sentinel_scale=4,
                target_pinning_mode="sampled_scales_symbolic_pi_integral",
                period_integral_receipts=[{}],
            )
            self.assertEqual(ev_d43.evaluation_status, STATUS_GATE0_REJECTED, d43_id)
            ev_d43_dict = ev_d43.to_dict()
            self.assertEqual(
                ev_d43_dict["fitness"]["target_pinning_mode"],
                "caller_asserted_unverified_symbolic_claim",
                d43_id,
            )
            self.assertIn(
                "unproved_analytic_identity_pinning_limit_to_target_theta",
                ev_d43_dict["open_obligations"],
                d43_id,
            )
            d43_arch.insert(ev_d43)
        self.assertEqual(len(d43_arch.rejected_gate0_records), 2)
        for rej_rec in d43_arch.rejected_gate0_records:
            self.assertEqual(
                rej_rec["target_pinning_mode"],
                "caller_asserted_unverified_symbolic_claim",
            )
            self.assertIn(
                "unproved_analytic_identity_pinning_limit_to_target_theta",
                rej_rec["open_obligations"],
            )

        # 15) I36 Pass 12: Value-matched externally supplied receipt dicts lacking replayable polynomial
        # parameters receive `"caller_supplied_value_matched_unreplayed"` (retaining the analytic obligation),
        # whereas canonical `rational_period_integral_pi` receipts with valid polynomial parameters replay
        # independently to earn `"sampled_scales_symbolic_pi_integral"`!
        ev_dalzell_period = evaluate_period_candidate(
            seed0, scales=(1, 2), sentinel_scale=4
        )
        self.assertEqual(ev_dalzell_period.evaluation_status, STATUS_ELIGIBLE)
        assert ev_dalzell_period.period_integral_receipts is not None
        dalzell_pairs = {
            parse_exact_int(sp_row["scale_n"]): (
                parse_exact_rational(sp_row["A_n"]),
                parse_exact_rational(sp_row["B_n"]),
            )
            for sp_row in (ev_dalzell_period.sampled_pairs or [])
        }
        ev_replayed_ok = evaluate_callable_candidate(
            "i36_canonical_replayed",
            "dalzell_power4",
            lambda n: dalzell_pairs[n],
            scales=(1, 2),
            sentinel_scale=4,
            target_pinning_mode="sampled_scales_symbolic_pi_integral",
            period_integral_receipts=ev_dalzell_period.period_integral_receipts,
        )
        self.assertEqual(ev_replayed_ok.evaluation_status, STATUS_ELIGIBLE)
        self.assertEqual(
            ev_replayed_ok.fitness.target_pinning_mode,
            "sampled_scales_symbolic_pi_integral",
        )
        self.assertNotIn(
            "unproved_analytic_identity_pinning_limit_to_target_theta",
            ev_replayed_ok.open_obligations or [],
        )

        stripped_value_only_receipts = [
            {
                "operation": rec["operation"],
                "scale_n": rec["scale_n"],
                "result": dict(rec["result"]),
            }
            for rec in ev_dalzell_period.period_integral_receipts
        ]
        ev_val_only = evaluate_callable_candidate(
            "i36_value_matched_unreplayed",
            "dalzell_power4",
            lambda n: dalzell_pairs[n],
            scales=(1, 2),
            sentinel_scale=4,
            target_pinning_mode="sampled_scales_symbolic_pi_integral",
            period_integral_receipts=stripped_value_only_receipts,
        )
        self.assertEqual(ev_val_only.evaluation_status, STATUS_ELIGIBLE)
        self.assertEqual(
            ev_val_only.fitness.target_pinning_mode,
            "caller_supplied_value_matched_unreplayed",
        )
        self.assertIn(
            "unproved_analytic_identity_pinning_limit_to_target_theta",
            ev_val_only.open_obligations or [],
        )

        # I40 Pass 13: Well-formed polynomial parameters whose constant coefficient is perturbed by `+1`
        # (changing the denominator-power-1 integral by `+pi/4`) while retaining the original value-matched
        # `result` fields MUST also fail independent replay and withhold `"sampled_scales_symbolic_pi_integral"`!
        tampered_poly_receipts = json.loads(json.dumps(ev_dalzell_period.period_integral_receipts))
        orig_c0 = parse_exact_rational(tampered_poly_receipts[0]["parameters"]["numerator_poly_coeffs"][0])
        tampered_poly_receipts[0]["parameters"]["numerator_poly_coeffs"][0] = format_exact_rational(orig_c0 + 1)
        ev_tampered_poly = evaluate_callable_candidate(
            "i40_wrong_poly_value_matched",
            "dalzell_power4",
            lambda n: dalzell_pairs[n],
            scales=(1, 2),
            sentinel_scale=4,
            target_pinning_mode="sampled_scales_symbolic_pi_integral",
            period_integral_receipts=tampered_poly_receipts,
        )
        self.assertEqual(ev_tampered_poly.evaluation_status, STATUS_ELIGIBLE)
        self.assertEqual(
            ev_tampered_poly.fitness.target_pinning_mode,
            "caller_supplied_value_matched_unreplayed",
        )
        self.assertIn(
            "unproved_analytic_identity_pinning_limit_to_target_theta",
            ev_tampered_poly.open_obligations or [],
        )

        # 16) D42 & D43 Pass 12/13: Controlled-clock regression on an otherwise eligible Dalzell candidate
        # where the clock stays within budget through Gate 1 AND the first two replays (`< 101.0`), then
        # crosses `deadline` (`101.25 >= 101.0`) EXCLUSIVELY during the THIRD (final) symbolic replay ->
        # MUST return `STATUS_TIMEOUT` with `elapsed_sec >= 1.24`, conservative unverified pinning mode,
        # retained analytic obligation, and preserved completed diagnostics on BOTH `ev.to_dict()` and
        # `MapElitesArchive.infrastructure_failure_records`!
        from tools.gate_harness.oracles import rational_period_integral_pi as real_rpi

        d42_clock = {"t": 100.0}
        replay_calls = {"n": 0}

        def _d42_monotonic() -> float:
            d42_clock["t"] += 0.01
            return d42_clock["t"]

        def _slow_final_replay(*args: object, **kwargs: object):  # type: ignore[no-untyped-def]
            replay_calls["n"] += 1
            res = real_rpi(*args, **kwargs)  # type: ignore[arg-type]
            if replay_calls["n"] == 3:
                d42_clock["t"] = 101.25
            return res

        with (
            mock.patch("tools.evo_search.evaluator.time.monotonic", side_effect=_d42_monotonic),
            mock.patch(
                "tools.evo_search.evaluator.rational_period_integral_pi",
                side_effect=_slow_final_replay,
            ),
        ):
            ev_d42 = evaluate_callable_candidate(
                "d42_final_replay_timeout",
                "dalzell_power4",
                lambda n: dalzell_pairs[n],
                scales=(1, 2),
                sentinel_scale=4,
                timeout_sec=1.0,
                target_pinning_mode="sampled_scales_symbolic_pi_integral",
                period_integral_receipts=ev_dalzell_period.period_integral_receipts,
            )
        self.assertEqual(replay_calls["n"], 3)
        self.assertEqual(ev_d42.evaluation_status, STATUS_TIMEOUT)
        self.assertGreaterEqual(ev_d42.elapsed_sec, 1.24)
        self.assertTrue(ev_d42.fitness.sentinel_contraction_verified)
        self.assertEqual(len(ev_d42.sampled_pairs or []), 3)
        self.assertIsNotNone(ev_d42.gate1_summary)
        ev_d42_dict = ev_d42.to_dict()
        self.assertEqual(
            ev_d42_dict["fitness"]["target_pinning_mode"],
            "caller_asserted_unverified_symbolic_claim",
        )
        self.assertIn(
            "unproved_analytic_identity_pinning_limit_to_target_theta",
            ev_d42_dict["open_obligations"],
        )
        d42_arch = MapElitesArchive(top_k_per_cell=2)
        d42_arch.insert(ev_d42)
        self.assertEqual(len(d42_arch.infrastructure_failure_records), 1)
        inf_rec = d42_arch.infrastructure_failure_records[0]
        self.assertEqual(inf_rec["status"], STATUS_TIMEOUT)
        self.assertEqual(inf_rec["target_pinning_mode"], "caller_asserted_unverified_symbolic_claim")
        self.assertIn(
            "unproved_analytic_identity_pinning_limit_to_target_theta",
            inf_rec["open_obligations"],
        )
        self.assertIsNotNone(inf_rec["gate1_summary"])
        self.assertEqual(len(inf_rec["sampled_pairs"] or []), 3)

        # 17) D44 Pass 13: Future `start_monotonic > entry_clock` raises `ValueError` (never emitting
        # negative `elapsed_sec`), while earlier `start_monotonic <= entry_clock` preserves combined
        # elapsed-time accounting and combined deadline enforcement!
        with mock.patch("tools.evo_search.evaluator.time.monotonic", return_value=100.0):
            with self.assertRaises(ValueError):
                evaluate_callable_candidate(
                    "d44_future_start",
                    "dalzell_power4",
                    lambda n: dalzell_pairs[n],
                    scales=(1, 2),
                    sentinel_scale=4,
                    timeout_sec=1.0,
                    start_monotonic=200.0,
                )

        d44_early_clock = {"t": 100.29}

        def _d44_early_monotonic() -> float:
            d44_early_clock["t"] = round(d44_early_clock["t"] + 0.01, 6)
            return d44_early_clock["t"]

        with mock.patch("tools.evo_search.evaluator.time.monotonic", side_effect=_d44_early_monotonic):
            ev_d44_ok = evaluate_callable_candidate(
                "d44_earlier_start_ok",
                "dalzell_power4",
                lambda n: dalzell_pairs[n],
                scales=(1, 2),
                sentinel_scale=4,
                timeout_sec=1.0,
                start_monotonic=100.0,
            )
        self.assertEqual(ev_d44_ok.evaluation_status, STATUS_ELIGIBLE)
        self.assertGreaterEqual(ev_d44_ok.elapsed_sec, 0.30)

        with mock.patch("tools.evo_search.evaluator.time.monotonic", return_value=100.30):
            ev_d44_exp = evaluate_callable_candidate(
                "d44_earlier_start_expired",
                "dalzell_power4",
                lambda n: dalzell_pairs[n],
                scales=(1, 2),
                sentinel_scale=4,
                timeout_sec=0.25,
                start_monotonic=100.0,
            )
        self.assertEqual(ev_d44_exp.evaluation_status, STATUS_TIMEOUT)
        self.assertAlmostEqual(ev_d44_exp.elapsed_sec, 0.30, places=5)


if __name__ == "__main__":
    unittest.main()
