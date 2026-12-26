# Copyright (c) 2026 Adam Feuer. All rights reserved.
# SPDX-License-Identifier: MIT
"""Deterministic offline unit tests for Multiplier 1 and Multiplier 5A (`tools/gate_harness/`)."""

from __future__ import annotations

from contextlib import redirect_stdout
from fractions import Fraction
import io
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

import sympy as sp

from tools.gate_harness.cli import format_markdown_receipt, main as cli_main, run_probe
from tools.gate_harness.models import (
    CONCLUSION_DELTA_1_16,
    CONCLUSION_DELTA_1_18,
    CONCLUSION_MULTISHIFT_M4095_DELTA_1_18,
    CONCLUSION_NON_2_AUTOMATIC,
    CONCLUSION_UNIFORM_SINGLE_ANCHOR,
    CONCLUSION_UNIVERSAL_VISITATION,
    DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS,
    GATE0_CROSS_DOMAIN_ANALOGUE,
    GATE0_FRAME_COUNTERMODEL,
    GATE0_TARGET_COUNTEREXAMPLE,
    GATE0_TARGET_REFERENCE,
    PROP_ESTABLISHED_FALSE,
    PROP_ESTABLISHED_TRUE,
    PROP_INAPPLICABLE,
    PROP_OPEN_CONJECTURED,
    SINGLE_ANCHOR_COLLISION_GEOMETRY,
    STANDARD_GALLERY_PROPERTIES,
    VALID_CANDIDATE_BASIS_SCOPES,
    VALID_CONCLUSIONS,
    CountermodelSpec,
    altered_seed_orbit_prefix,
    bbp_A,
    bbp_accel_shadow_rat,
    bbp_partial_sum_rat,
    bbp_unscaled_partial_sum_rat,
    build_model_gallery,
    cantor_periodic_missing_digit_prefix,
    carlitz_f2_laurent_bits,
    dalzell_lucas_pair,
    evaluate_approximant_window,
    evaluate_gate0_predicate,
    evaluate_padic_shadow_profile,
    fract_rat,
    min_circular_near_collision_pairs,
    min_same_cell_collision_pairs,
    null_4C,
    prop_and,
    prop_not,
    prop_or,
    rat_circle_norm,
    rat_hex_near_collision_count,
    wall_F,
)
from tools.gate_harness.oracles import (
    OracleResourceLimitError,
    certified_affine_pi_interval,
    certified_pi_interval,
    check_shift_pattern_feasibility,
    continued_fraction_convergents,
    dyadic_odd_split,
    exact_wronskian_and_rank,
    format_exact_int,
    format_exact_rational,
    multiplicative_order,
    pade_rational_approximant,
    padic_valuation,
    parse_exact_int,
    parse_exact_rational,
    rational_period_integral_pi,
    run_bounded_subprocess,
)

EXPECTED_15_GALLERY_IDS = frozenset(
    {
        "actual_pi_bbp",
        "dalzell_lucas_pi",
        "cantor_typical_existence",
        "cantor_periodic_fixture",
        "thue_morse_avoiding",
        "rational_sparse_block",
        "null_4C",
        "wall_F",
        "tele_star",
        "twist_RB",
        "twist_pow3",
        "altered_seed_bbp",
        "decaying_dipole_D",
        "collapsing_wronskian_impostor",
        "carlitz_fq_laurent",
    }
)


class OraclesUnitTest(unittest.TestCase):
    def test_certified_pi_and_extreme_affine_multipliers_without_float_overflow(self) -> None:
        lo, hi, rec = certified_pi_interval(hex_digits=24)
        self.assertLess(lo, hi)
        self.assertLessEqual(hi - lo, Fraction(1, 16 ** 24))
        self.assertTrue(lo < Fraction(355, 113))
        self.assertGreater(lo, Fraction(3141592653589793, 10 ** 15))
        self.assertEqual(rec.exactness_mode, "certified_rational_interval")

        # Extreme small/large multipliers r = 16^(-300) and r = -16^40 (D9 regression)
        for r_ext in (Fraction(1, 16 ** 300), Fraction(-(16 ** 40), 1), Fraction(-3, 4)):
            alo, ahi, arec = certified_affine_pi_interval(
                r=r_ext, s=Fraction(5, 2), hex_digits=8
            )
            self.assertLess(alo, ahi)
            self.assertLessEqual(ahi - alo, Fraction(1, 16 ** 8))
            self.assertEqual(arec.parameters["r"], str(r_ext))
        with self.assertRaises(ValueError):
            certified_affine_pi_interval(r=Fraction(0, 1))

    def test_dyadic_odd_split_and_padic_valuation(self) -> None:
        self.assertEqual(dyadic_odd_split(1), (0, 1, 0))
        self.assertEqual(dyadic_odd_split(16), (4, 1, 1))
        self.assertEqual(dyadic_odd_split(24), (3, 3, 1))
        self.assertEqual(dyadic_odd_split(32 * 45), (5, 45, 2))

        v5, rec5 = padic_valuation(Fraction(24, 625), 5)
        self.assertEqual(v5, -4)
        self.assertEqual(rec5.backend, "python_exact")
        v2, _ = padic_valuation(Fraction(24, 625), 2)
        self.assertEqual(v2, 3)
        with self.assertRaises(ValueError):
            padic_valuation(0, 5)
        with self.assertRaises(ValueError):
            padic_valuation(10, 9)

    def test_multiplicative_order_minimality_empty_output_timeout_and_bit_cap(self) -> None:
        ord_val, rec = multiplicative_order(16, 255, prefer_gp=True, gp_binary="")
        self.assertEqual(ord_val, 2)
        self.assertEqual(rec.backend, "sympy_exact")
        self.assertTrue(rec.fallback_used)

        with self.assertRaises(OracleResourceLimitError):
            multiplicative_order(16, (1 << 300) + 1, prefer_gp=False, max_modulus_bits=256)

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            # 1. Valid minimal order 4 on modulus 65535 (16^2 = 256 != 1 mod 65535, 16^4 == 1)
            good_gp = tmp / "good_gp"
            good_gp.write_text(
                "#!/bin/sh\n"
                "inp=$(cat)\n"
                "case \"$inp\" in\n"
                "  *znorder*) echo 4 ;;\n"
                "  *contfrac*) echo '[3, 7, 16]' ;;\n"
                "esac\n",
                encoding="utf-8",
            )
            good_gp.chmod(good_gp.stat().st_mode | stat.S_IEXEC)
            ord_gp, rec_gp = multiplicative_order(
                16, 65535, prefer_gp=True, gp_binary=str(good_gp)
            )
            self.assertEqual(ord_gp, 4)
            self.assertEqual(rec_gp.backend, "pari_gp")
            self.assertFalse(rec_gp.fallback_used)

            q_gp, c_gp, r_cf_gp = continued_fraction_convergents(
                Fraction(355, 113), prefer_gp=True, gp_binary=str(good_gp)
            )
            self.assertEqual(q_gp, [3, 7, 16])
            self.assertEqual(c_gp[-1], Fraction(355, 113))
            self.assertEqual(r_cf_gp.backend, "pari_gp")

            # 2. Non-minimal GP response `4` for modulus 255 (true order 2) must be rejected -> fallback 2 (D9)
            ord_nonmin, rec_nonmin = multiplicative_order(
                16, 255, prefer_gp=True, gp_binary=str(good_gp)
            )
            self.assertEqual(ord_nonmin, 2)
            self.assertEqual(rec_nonmin.backend, "sympy_exact")
            self.assertTrue(rec_nonmin.fallback_used)

            # 3. Empty GP stdout must not raise IndexError -> clean fallback (D9)
            empty_gp = tmp / "empty_gp"
            empty_gp.write_text("#!/bin/sh\ncat >/dev/null\n", encoding="utf-8")
            empty_gp.chmod(empty_gp.stat().st_mode | stat.S_IEXEC)
            ord_emp, rec_emp = multiplicative_order(
                16, 255, prefer_gp=True, gp_binary=str(empty_gp)
            )
            self.assertEqual(ord_emp, 2)
            self.assertTrue(rec_emp.fallback_used)

            # 4. D5: Huge GP candidate order >= modulus must be rejected before sp.factorint!
            huge_gp = tmp / "huge_gp"
            huge_gp.write_text(
                f"#!/bin/sh\ncat >/dev/null\necho {(1 << 200) - 1}\n",
                encoding="utf-8",
            )
            huge_gp.chmod(huge_gp.stat().st_mode | stat.S_IEXEC)
            ord_huge, rec_huge = multiplicative_order(
                16, 255, prefer_gp=True, gp_binary=str(huge_gp)
            )
            self.assertEqual(ord_huge, 2)
            self.assertEqual(rec_huge.backend, "sympy_exact")
            self.assertTrue(rec_huge.fallback_used)

        # D5: Denominator power cap enforced in rational_period_integral_pi
        with self.assertRaises(OracleResourceLimitError):
            rational_period_integral_pi([1], denom_power=300, max_denom_power=256)

    def test_rational_period_integral_matches_sympy_and_replays_from_receipt(self) -> None:
        x = sp.Symbol("x")
        test_cases = [
            ((x ** 4) * ((1 - x) ** 4), 1),
            ((x ** 2) * ((1 - x ** 2) ** 2) * (1 - 2 * (x ** 2)), 3),
            (x + 2 * (x ** 3), 2),
        ]
        for expr, m_pow in test_cases:
            poly = sp.Poly(expr, x)
            coeffs = [int(c) for c in reversed(poly.all_coeffs())]
            a_pi, b_rat, c_log2, rec = rational_period_integral_pi(coeffs, denom_power=m_pow)
            sp_val = sp.simplify(
                sp.integrate(expr / ((1 + x ** 2) ** m_pow), (x, 0, 1))
                - (
                    sp.Rational(a_pi.numerator, a_pi.denominator) * sp.pi
                    - sp.Rational(b_rat.numerator, b_rat.denominator)
                    + sp.Rational(c_log2.numerator, c_log2.denominator) * sp.log(2)
                )
            )
            self.assertEqual(sp_val, 0)
            # D8 replay directly from recorded receipt parameters:
            replay_coeffs = [Fraction(s) for s in rec.parameters["numerator_poly_coeffs"]]
            ra, rb, rc, _ = rational_period_integral_pi(
                replay_coeffs, denom_power=int(rec.parameters["denom_power"])
            )
            self.assertEqual((ra, rb, rc), (a_pi, b_rat, c_log2))

    def test_wronskian_and_pade_underdetermined_inconsistent_and_replay(self) -> None:
        a1, b1, _ = dalzell_lucas_pair(1)
        a2, b2, _ = dalzell_lucas_pair(2)
        w_info, w_rec = exact_wronskian_and_rank([[a1, b1], [a2, b2]])
        self.assertEqual(w_info["rank"], 2)
        self.assertTrue(w_info["nonvanishing_determinant"])
        # D8 replay from receipt rows:
        replay_rows = [[Fraction(v) for v in row] for row in w_rec.parameters["rows"]]
        w_rep, _ = exact_wronskian_and_rank(replay_rows)
        self.assertEqual(w_rep["determinant"], w_info["determinant"])

        # Standard [2/1] Pade + D8 replay
        pade_res, p_rec = pade_rational_approximant(
            [0, 1, -Fraction(1, 2), Fraction(1, 3)], 2, 1, Fraction(1, 2)
        )
        self.assertEqual(pade_res["evaluated"], Fraction(13, 32))
        self.assertFalse(pade_res["underdetermined_canonical"])
        p_rep, _ = pade_rational_approximant(
            [Fraction(s) for s in p_rec.parameters["series_coeffs"]],
            int(p_rec.parameters["p_deg"]),
            int(p_rec.parameters["q_deg"]),
            Fraction(p_rec.parameters["eval_point"]),
        )
        self.assertEqual(p_rep["evaluated"], Fraction(13, 32))

        # D9: Singular consistent system [1, 0, 0] at [1/1] -> P = 1, Q = 1 exists!
        p_sing, _ = pade_rational_approximant([1, 0, 0], 1, 1, Fraction(1, 3))
        self.assertTrue(p_sing["underdetermined_canonical"])
        self.assertEqual(p_sing["evaluated"], Fraction(1, 1))

        # D9: Genuinely inconsistent Q(0)=1 system [0, 0, 1] at [1/1] (0 * q_1 = -1) -> ValueError
        with self.assertRaises(ValueError):
            pade_rational_approximant([0, 0, 1], 1, 1)

    def test_shift_pattern_feasibility_sat_unsat_and_mock_z3(self) -> None:
        res, rec = check_shift_pattern_feasibility(
            15, 16, [0, 1, 2], [(0, 6), (8, 14)], prefer_z3=True, z3_binary=""
        )
        self.assertTrue(res["feasible"])
        self.assertEqual(res["witness_residue"], 7)
        self.assertEqual(res["avoiding_count"], 1)
        self.assertTrue(rec.fallback_used)

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            sat_z3 = tmp / "sat_z3"
            sat_z3.write_text("#!/bin/sh\ncat >/dev/null\necho sat\necho '((x 7))'\n", encoding="utf-8")
            sat_z3.chmod(sat_z3.stat().st_mode | stat.S_IEXEC)
            res_z3, rec_z3 = check_shift_pattern_feasibility(
                15, 16, [0, 1], [(0, 6), (8, 14)], prefer_z3=True, z3_binary=str(sat_z3)
            )
            self.assertTrue(res_z3["feasible"])
            self.assertEqual(res_z3["witness_residue"], 7)
            self.assertEqual(rec_z3.backend, "z3_smt")

            # Buggy z3 claiming unsat on a satisfiable small domain must be caught and fall back to Python!
            false_unsat_z3 = tmp / "false_unsat_z3"
            false_unsat_z3.write_text("#!/bin/sh\ncat >/dev/null\necho unsat\n", encoding="utf-8")
            false_unsat_z3.chmod(false_unsat_z3.stat().st_mode | stat.S_IEXEC)
            res_fb, rec_fb = check_shift_pattern_feasibility(
                15, 16, [0, 1], [(0, 6), (8, 14)], prefer_z3=True, z3_binary=str(false_unsat_z3)
            )
            self.assertTrue(res_fb["feasible"])
            self.assertEqual(res_fb["witness_residue"], 7)
            self.assertTrue(rec_fb.fallback_used)

            # True unsat on completely forbidden domain [0, 14] passes z3 cross-check
            res_true_unsat, rec_tu = check_shift_pattern_feasibility(
                15, 16, [0], [(0, 14)], prefer_z3=True, z3_binary=str(false_unsat_z3)
            )
            self.assertFalse(res_true_unsat["feasible"])
            self.assertEqual(rec_tu.backend, "z3_smt")

            # D12 regression: modulus 4097 (> 4096, <= max_python_domain=250_000), shift 0, forbidden [0, 0].
            # Residue 1 is a witness; false `unsat` from mock z3 MUST be caught and fall back to Python!
            res_4097, rec_4097 = check_shift_pattern_feasibility(
                4097, 16, [0], [(0, 0)], prefer_z3=True, z3_binary=str(false_unsat_z3)
            )
            self.assertTrue(res_4097["feasible"])
            self.assertEqual(res_4097["witness_residue"], 1)
            self.assertEqual(rec_4097.backend, "python_exact")
            self.assertTrue(rec_4097.fallback_used)

            # D12: Above max_python_domain, unverified external `unsat` returns feasible=None unless trusted
            res_unres, rec_unres = check_shift_pattern_feasibility(
                5000,
                16,
                [0],
                [(0, 0)],
                prefer_z3=True,
                z3_binary=str(false_unsat_z3),
                max_python_domain=4096,
            )
            self.assertIsNone(res_unres["feasible"])
            self.assertEqual(res_unres["verification"], "unresolved_unverified_external_unsat")
            self.assertEqual(rec_unres.backend, "z3_smt")

            # Q3: Strict mock z3 that errors (exit 1) if `(get-value` is sent on an `unsat` query
            strict_z3 = tmp / "strict_z3"
            strict_z3.write_text(
                "#!/bin/sh\n"
                "inp=$(cat)\n"
                "case \"$inp\" in\n"
                "  *get-value*) echo '(error \"model is not available\")'; exit 1 ;;\n"
                "  *) echo unsat ;;\n"
                "esac\n",
                encoding="utf-8",
            )
            strict_z3.chmod(strict_z3.stat().st_mode | stat.S_IEXEC)
            res_strict, rec_strict = check_shift_pattern_feasibility(
                15, 16, [0], [(0, 14)], prefer_z3=True, z3_binary=str(strict_z3)
            )
            self.assertFalse(res_strict["feasible"])
            self.assertEqual(rec_strict.backend, "z3_smt")
            self.assertFalse(rec_strict.fallback_used)

            # Q3 Pass 3: Strict two-phase SAT mock z3 emitting witness ONLY when `(get-value` is queried
            two_phase_sat_z3 = tmp / "two_phase_sat_z3"
            two_phase_sat_z3.write_text(
                "#!/bin/sh\n"
                "inp=$(cat)\n"
                "case \"$inp\" in\n"
                "  *get-value*) echo sat; echo '((x 7))' ;;\n"
                "  *) echo sat ;;\n"
                "esac\n",
                encoding="utf-8",
            )
            two_phase_sat_z3.chmod(two_phase_sat_z3.stat().st_mode | stat.S_IEXEC)
            res_2p, rec_2p = check_shift_pattern_feasibility(
                15, 16, [0, 1], [(0, 6), (8, 14)], prefer_z3=True, z3_binary=str(two_phase_sat_z3)
            )
            self.assertTrue(res_2p["feasible"])
            self.assertEqual(res_2p["witness_residue"], 7)
            self.assertEqual(rec_2p.backend, "z3_smt")
            self.assertFalse(rec_2p.fallback_used)

        # D5 Pass 3: Oversized unread stdin (> 512 KB) MUST NOT block `run_bounded_subprocess` past timeout!
        t_in = time.monotonic()
        with self.assertRaises(subprocess.TimeoutExpired):
            run_bounded_subprocess(
                [sys.executable, "-c", "import time; time.sleep(5)"],
                stdin_text="Z" * 600_000,
                timeout_sec=0.35,
            )
        self.assertLess(time.monotonic() - t_in, 2.5)

        # D5 Pass 4 & Pass 5: Both live early-stdio-close sleeping child AND deterministic controlled-clock
        # post-`wait()` elapsed check raise TimeoutExpired!
        with self.assertRaises(subprocess.TimeoutExpired):
            run_bounded_subprocess(
                [sys.executable, "-c", "import os, time; os.close(1); os.close(2); time.sleep(0.6)"],
                stdin_text="",
                timeout_sec=0.12,
            )

        out_r, out_w = os.pipe()
        err_r, err_w = os.pipe()
        in_r, in_w = os.pipe()
        os.close(out_w)
        os.close(err_w)
        out_f = os.fdopen(out_r, "rb")
        err_f = os.fdopen(err_r, "rb")
        in_f = os.fdopen(in_w, "wb")
        try:
            clock_state = {"t": 100.0}
            fake_proc = mock.MagicMock()
            fake_proc.pid = 999_999_991
            fake_proc.stdin = in_f
            fake_proc.stdout = out_f
            fake_proc.stderr = err_f
            fake_proc.poll.return_value = 0

            def _late_wait(timeout: float | None = None) -> int:
                # Advance clock past deadline=101.0 *inside* `proc.wait()` while returning exit 0!
                self.assertIsNotNone(timeout)
                self.assertGreater(timeout, 0.0)
                clock_state["t"] = 101.25
                return 0

            fake_proc.wait.side_effect = _late_wait
            with (
                mock.patch("tools.gate_harness.oracles.subprocess.Popen", return_value=fake_proc),
                mock.patch("tools.gate_harness.oracles._terminate_process_group"),
                mock.patch("tools.gate_harness.oracles.time.monotonic", side_effect=lambda: clock_state["t"]),
            ):
                with self.assertRaises(subprocess.TimeoutExpired):
                    run_bounded_subprocess(["mock_cmd"], stdin_text=b"", timeout_sec=1.0)
        finally:
            for fobj in (in_f, out_f, err_f):
                try:
                    fobj.close()
                except OSError:
                    pass
            try:
                os.close(in_r)
            except OSError:
                pass

        # D10 Pass 3, Pass 4 & Pass 5: Huge integers (> 4,300 decimal digits) across continued_fraction_convergents,
        # exact_wronskian_and_rank, check_shift_pattern_feasibility (`base` and `shifts`), multiplicative_order (`base`),
        # evaluate_gate0_predicate (`max_coeff_height`), and evaluate_approximant_window (`word_depth=3750` -> `H = 1 << 15000`)
        # serialize cleanly via json.dumps and Markdown!
        self.assertLessEqual(sys.get_int_max_str_digits(), 4300)
        big_int = 1 << 15_000
        cf_q, cf_c, cf_rec = continued_fraction_convergents(
            Fraction(1, big_int), prefer_gp=False
        )
        self.assertEqual(cf_q, [0, big_int])
        cf_json = json.loads(json.dumps(cf_rec.to_dict()))
        self.assertEqual([parse_exact_int(v) for v in cf_json["result"]["quotients"]], [0, big_int])

        # I23: When `prefer_gp=True` and input > 8,192 bits bypasses Pari/GP, `fallback_used` is True with routing note!
        _, _, cf_bypass_rec = continued_fraction_convergents(
            Fraction(1, big_int), prefer_gp=True
        )
        self.assertEqual(cf_bypass_rec.requested_backend, "pari_gp")
        self.assertEqual(cf_bypass_rec.backend, "python_exact")
        self.assertTrue(cf_bypass_rec.fallback_used)
        self.assertEqual(
            cf_bypass_rec.parameters.get("backend_routing_note"),
            "bypassed_pari_gp_input_exceeds_8192_bits",
        )

        # D10 & D31 Pass 8: `max_terms = 1 << 15000` serializes safely via `OracleReceipt.to_dict()` / `json.dumps`,
        # and `format_exact_int` rejects `bool` / non-`int` inputs (`TypeError`) without silent coercion!
        _, _, cf_big_mt_rec = continued_fraction_convergents(
            Fraction(1, 1), max_terms=big_int, prefer_gp=False
        )
        cf_big_mt_json = json.loads(json.dumps(cf_big_mt_rec.to_dict()))
        self.assertEqual(parse_exact_int(cf_big_mt_json["parameters"]["max_terms"]), big_int)
        for bad_int_val in (True, False, 1.5, "1"):
            with self.assertRaises(TypeError):
                format_exact_int(bad_int_val)  # type: ignore[arg-type]

        # D33 Pass 8: Cleared-row GCDs divide `cleared_determinant` (`6`) rather than unscaled rational `determinant` (`1`)!
        w_rat, w_rat_rec = exact_wronskian_and_rank(
            [[Fraction(2, 3), Fraction(4, 3)], [Fraction(3, 2), Fraction(9, 2)]]
        )
        self.assertEqual(w_rat["determinant"], "1")
        self.assertEqual(w_rat["cleared_determinant"], 6)
        self.assertEqual(w_rat["cleared_row_gcds"], [2, 3])
        self.assertEqual(w_rat_rec.to_dict()["result"]["cleared_determinant"], 6)

        # I27 Pass 8: Exception during post-`Popen` selector initialization still triggers `_terminate_process_group`!
        fake_init_proc = mock.MagicMock()
        fake_init_proc.pid = 999_999_992
        fake_init_proc.stdin = None
        fake_init_proc.stdout = None
        fake_init_proc.stderr = None
        fake_init_proc.poll.return_value = None
        with (
            mock.patch("tools.gate_harness.oracles.subprocess.Popen", return_value=fake_init_proc),
            mock.patch(
                "tools.gate_harness.oracles.selectors.DefaultSelector",
                side_effect=OSError("kqueue/epoll exhaustion"),
            ),
            mock.patch("tools.gate_harness.oracles._terminate_process_group") as mock_term_pg,
        ):
            with self.assertRaises(OSError):
                run_bounded_subprocess(["mock_cmd"], stdin_text="hello", timeout_sec=1.0)
        self.assertTrue(mock_term_pg.called)

        # I30 & I32 Pass 9–10: Strict integer validation across `check_shift_pattern_feasibility`, `dyadic_odd_split`,
        # `certified_pi_interval`, `certified_affine_pi_interval`, `padic_valuation`, and `run_bounded_subprocess` (`D38`)!
        for bad_sp_args in (
            (15, 16, [-0.5], [(0, 1)]),
            (15, 16, [True], [(0, 1)]),
            (15, 16, [0], [(0.5, 1)]),
            (15, 16, [0], [(0, True)]),
            (True, 16, [0], [(0, 0)]),
            (15, 16.0, [0], [(0, 0)]),
        ):
            with self.assertRaises(ValueError, msg=str(bad_sp_args)):
                check_shift_pattern_feasibility(*bad_sp_args, prefer_z3=False)  # type: ignore[arg-type]

        for bad_int_arg in (True, False, 1.5):
            with self.assertRaises(ValueError):
                dyadic_odd_split(bad_int_arg)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                certified_pi_interval(bad_int_arg)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                certified_affine_pi_interval(hex_digits=bad_int_arg)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                padic_valuation(25, bad_int_arg)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                evaluate_padic_shadow_profile((bad_int_arg,))  # type: ignore[arg-type]

        # D38 Pass 10: Nonfinite / boolean `deadline_monotonic` (`inf`, `-inf`, `nan`, `True`) MUST raise `ValueError`
        # BEFORE launching any subprocess (`Popen` never called), and an already-expired `deadline_monotonic` raises `TimeoutExpired`!
        with mock.patch("tools.gate_harness.oracles.subprocess.Popen") as mock_d38_popen:
            for bad_dl in (float("inf"), float("-inf"), float("nan"), True):
                with self.assertRaises(ValueError, msg=str(bad_dl)):
                    run_bounded_subprocess(["mock_cmd"], "", timeout_sec=0.5, deadline_monotonic=bad_dl)  # type: ignore[arg-type]
            with self.assertRaises(subprocess.TimeoutExpired):
                run_bounded_subprocess(
                    ["mock_cmd"], "", timeout_sec=5.0, deadline_monotonic=time.monotonic() - 0.1
                )
            mock_d38_popen.assert_not_called()

        w_big, w_big_rec = exact_wronskian_and_rank([[big_int, 2 * big_int], [1, 3]])
        self.assertEqual(w_big["cleared_row_gcds"][0], big_int)
        w_json = json.loads(json.dumps(w_big_rec.to_dict()))
        self.assertEqual(parse_exact_int(w_json["result"]["cleared_row_gcds"][0]), big_int)
        self.assertEqual(parse_exact_int(w_json["result"]["row_integer_gcds"][0]), big_int)

        sp_res, sp_rec = check_shift_pattern_feasibility(
            3, big_int, [0], [(0, 0)], prefer_z3=False
        )
        self.assertTrue(sp_res["feasible"])
        sp_json = json.loads(json.dumps(sp_rec.to_dict()))
        self.assertEqual(parse_exact_int(sp_json["parameters"]["base"]), big_int)

        sp_shift_res, sp_shift_rec = check_shift_pattern_feasibility(
            3, 16, [big_int], [(0, 0)], prefer_z3=False
        )
        self.assertTrue(sp_shift_res["feasible"])
        sp_shift_json = json.loads(json.dumps(sp_shift_rec.to_dict()))
        self.assertEqual(parse_exact_int(sp_shift_json["parameters"]["shifts"][0]), big_int)

        ord_big_b, ord_big_rec = multiplicative_order((big_int * 3) + 2, 3, prefer_gp=False)
        self.assertEqual(ord_big_b, 2)
        ord_big_json = json.loads(json.dumps(ord_big_rec.to_dict()))
        self.assertEqual(parse_exact_int(ord_big_json["parameters"]["base"]), (big_int * 3) + 2)

        win_big_h = evaluate_approximant_window(
            Fraction(1, 1), Fraction(3, 1), word_depth=3750, max_shift_scan=2, prefer_gp=False
        )
        win_big_json = json.loads(json.dumps(win_big_h))
        self.assertEqual(parse_exact_int(win_big_json["resolution_H"]), big_int)
        md_big_h = format_markdown_receipt(
            {
                "gate": "Gate 1",
                "scales": [1],
                "eta": "1/64",
                "word_depth": 3750,
                "families": [
                    {
                        "family_name": "big_h_test",
                        "gate0_class": "candidate_script",
                        "all_adjacent_wronskians_nonzero": False,
                        "any_horizon_scan_truncated": False,
                        "max_occupied_cells": 0,
                        "empirical_window_growth_slack_delta": 0.0,
                        "scale_diagnostics": [win_big_h],
                    }
                ],
            }
        )
        self.assertIn("0x", md_big_h)


class CountermodelHarnessUnitTest(unittest.TestCase):
    def test_d1_d2_d3_target_open_statuses_cantor_split_and_conclusion_scoping(self) -> None:
        gallery = build_model_gallery()

        # D1: Open conjectures on pi are marked open_conjectured, never established_true
        pi_spec = gallery["actual_pi_bbp"]
        for open_key in ("normal_non_pow2_bases", "square_normal_base16", "non_2_automatic", "mu_equals_2"):
            self.assertEqual(pi_spec.prop(open_key), PROP_OPEN_CONJECTURED)

        rep_dioph = run_probe(probe="gate0-diophantine-mu2")
        self.assertEqual(rep_dioph["target_status"], PROP_OPEN_CONJECTURED)
        self.assertFalse(rep_dioph["target_holds"])
        self.assertFalse(rep_dioph["survives_gate0"])
        self.assertEqual(rep_dioph["verdict"], "REJECTED_TARGET_COUNTEREXAMPLE")
        self.assertEqual(rep_dioph["triggered_target_counterexamples"], ["cantor_typical_existence"])

        # D2: Existential Cantor model has no periodic approximant_pair_fn; periodic fixture is rational and covers all 13/14 digits
        self.assertIsNone(gallery["cantor_typical_existence"].approximant_pair_fn)
        self.assertEqual(gallery["cantor_typical_existence"].prop("transcendental_limit"), PROP_ESTABLISHED_TRUE)
        self.assertIsNotNone(gallery["cantor_periodic_fixture"].approximant_pair_fn)
        self.assertEqual(gallery["cantor_periodic_fixture"].prop("irrational_limit"), PROP_ESTABLISHED_FALSE)
        pref = cantor_periodic_missing_digit_prefix(14, omitted_digit=15) - 3
        seen_digits = []
        cur = pref
        for _ in range(14):
            cur *= 16
            d = int(cur)
            seen_digits.append(d)
            cur -= d
        self.assertEqual(sorted(seen_digits), list(range(1, 15)))

        # Q5: Exact 15-entry gallery contract assertion
        self.assertEqual(len(gallery), 15)
        self.assertEqual(set(gallery.keys()), EXPECTED_15_GALLERY_IDS)

        # D3: Unknown candidate_basis_scope must raise ValueError instead of silently excluding models
        with self.assertRaises(ValueError):
            evaluate_gate0_predicate(
                "bad_scope",
                lambda s: s.prop("irrational_limit"),
                candidate_basis_scope="unknown_frame",
                gallery=gallery,
            )

        # D3: `represents_affine_pi` is NOT rejected by twist_RB / twist_pow3 when targeting cofinal universal_hex_visitation
        rep_cofinal = evaluate_gate0_predicate(
            "represents_affine_pi_cofinal",
            lambda s: s.prop("represents_affine_pi"),
            target_conclusion=CONCLUSION_UNIVERSAL_VISITATION,
            gallery=gallery,
        )
        self.assertTrue(rep_cofinal["survives_gate0"])
        self.assertEqual(rep_cofinal["verdict"], "PASS_WITH_SCOPE_SCRUTINY")
        self.assertIn("twist_RB", rep_cofinal["out_of_conclusion_scope_models"])

        # D3: Unspecified `uniform_single_anchor_dispersion` (conclusion_params=None) does NOT auto-reject!
        rep_single_unspec = evaluate_gate0_predicate(
            "represents_affine_pi_single_anchor_unspecified",
            lambda s: s.prop("represents_affine_pi"),
            target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
            gallery=gallery,
        )
        self.assertTrue(rep_single_unspec["survives_gate0"])
        self.assertEqual(rep_single_unspec["verdict"], "PASS_WITH_SCOPE_SCRUTINY")

        # D3: Explicitly specified unrestricted-height r_min=1 single-anchor contract DOES reject via twist_RB & twist_pow3!
        rep_single = evaluate_gate0_predicate(
            "represents_affine_pi_single_anchor",
            lambda s: s.prop("represents_affine_pi"),
            target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
            conclusion_params=dict(DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS),
            gallery=gallery,
        )
        self.assertFalse(rep_single["survives_gate0"])
        self.assertEqual(rep_single["verdict"], "REJECTED_FRAME_COUNTERMODEL")
        self.assertIn("twist_RB", rep_single["triggered_frame_countermodels"])
        self.assertIn("twist_pow3", rep_single["triggered_frame_countermodels"])

        # D3: Restricted-height (`max_coeff_height=10_000`) or large-anchor (`anchor_r_min=3`) single-anchor
        # contracts place twist_RB (height 16^100, r<=2) and twist_pow3 (height 3^320, r<=2) out of scope!
        for restricted_params in (
            {
                "quantifier": "all_anchors_from_r_min",
                "anchor_r_min": 1,
                "unrestricted_coeff_height": False,
                "max_coeff_height": 10_000,
                "max_near_collision_ratio": 0.5,
            },
            {
                "quantifier": "all_anchors_from_r_min",
                "anchor_r_min": 3,
                "unrestricted_coeff_height": True,
                "max_coeff_height": None,
                "max_near_collision_ratio": 0.5,
            },
            {
                "quantifier": "cofinal_anchors",
                "anchor_r_min": 1,
                "unrestricted_coeff_height": True,
                "max_coeff_height": None,
                "max_near_collision_ratio": 0.5,
            },
        ):
            rep_rest = evaluate_gate0_predicate(
                "represents_affine_pi_restricted_contract",
                lambda s: s.prop("represents_affine_pi"),
                target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
                conclusion_params=restricted_params,
                gallery=gallery,
            )
            self.assertTrue(rep_rest["survives_gate0"], restricted_params)
            self.assertEqual(rep_rest["verdict"], "PASS_WITH_SCOPE_SCRUTINY")
            self.assertIn("twist_RB", rep_rest["out_of_conclusion_scope_models"])
            self.assertIn("twist_pow3", rep_rest["out_of_conclusion_scope_models"])

        # D10: twist_pow3 congruence check at r = 1 (N_1 = 3, q_1 = 25): 3^320 == 1 mod (256 * 25)
        s_a_3 = bbp_partial_sum_rat(bbp_A, 3)
        s_r3_3 = bbp_partial_sum_rat(gallery["twist_pow3"].forcing_fn, 3)
        # Verify identical 5-adic cutoff primary residue mod 25 after subtracting m=3 subterms 4,5,6
        sub_tail_a = -Fraction(2, 28) - Fraction(1, 29) - Fraction(1, 30)
        sub_tail_4c = (
            -Fraction(4, 26)
            - Fraction(2, 27)
            - Fraction(4, 28)
            - Fraction(1, 29)
            - Fraction(1, 30)
            + Fraction(1, 62)
        )
        lam3 = Fraction(1, 3 ** 320)
        t1_a = s_a_3 - sub_tail_a
        t1_r3 = s_r3_3 - ((1 - lam3) * sub_tail_4c + lam3 * sub_tail_a)
        val_diff, _ = padic_valuation(25 * (t1_a - t1_r3), 5)
        self.assertGreaterEqual(val_diff, 2)

    def test_null_4c_altered_seed_carlitz_and_gate0_classes(self) -> None:
        s_unscaled_12 = bbp_unscaled_partial_sum_rat(null_4C, 12)
        self.assertLess(abs(s_unscaled_12), Fraction(1, 16 ** 12))

        r_33_16_a = bbp_accel_shadow_rat(bbp_A, 33, 16)
        r_33_16_4c = bbp_accel_shadow_rat(null_4C, 33, 16)
        self.assertNotEqual(r_33_16_a.denominator % 257, 0)
        self.assertLessEqual(abs(r_33_16_4c), Fraction(1, 2) * (Fraction(4, 15) ** 16))
        disp_4c = rat_hex_near_collision_count(r_33_16_4c, window_len=6, resolution_h=16)
        self.assertEqual(disp_4c["near_collisions"], 15)

        orbit = altered_seed_orbit_prefix(steps=10, tail_terms=16)
        for y in orbit:
            self.assertGreater(y, Fraction(1, 18))
            self.assertLess(y, Fraction(14, 15))

        bits = carlitz_f2_laurent_bits(max_degree_weight=16)
        self.assertEqual(bits[:7], [0, 0, 1, 1, 1, 1, 1])
        self.assertEqual(rat_circle_norm(Fraction(15, 16)), Fraction(1, 16))

        gallery = build_model_gallery()
        self.assertEqual(
            {spec.gate0_class for spec in gallery.values()},
            {
                GATE0_TARGET_REFERENCE,
                GATE0_TARGET_COUNTEREXAMPLE,
                GATE0_FRAME_COUNTERMODEL,
                GATE0_CROSS_DOMAIN_ANALOGUE,
            },
        )
        rep_analogue = evaluate_gate0_predicate(
            "analogue_only_warning_test",
            lambda s: s.model_id in ("actual_pi_bbp", "carlitz_fq_laurent"),
            gallery=gallery,
        )
        self.assertTrue(rep_analogue["survives_gate0"])
        self.assertEqual(rep_analogue["verdict"], "PASS_WITH_ANALOGUE_WARNING")

    def test_gate1_truncation_reporting_padic_scale_rejection_and_cli(self) -> None:
        # D10: max_shift_scan = 1 on Dalzell n = 2 (47171/15015, error ~9e-7) must report horizon_scan_truncated = True
        a2, b2, _ = dalzell_lucas_pair(2)
        win_trunc = evaluate_approximant_window(
            a2, b2, eta=Fraction(1, 64), max_shift_scan=1, prefer_gp=False
        )
        self.assertTrue(win_trunc["horizon_scan_truncated"])
        win_full = evaluate_approximant_window(
            a2, b2, eta=Fraction(1, 64), max_shift_scan=16, prefer_gp=False
        )
        self.assertFalse(win_full["horizon_scan_truncated"])

        # D10: Unsupported 5-adic anchor scale raises ValueError instead of silent fallback to (1, 2)
        with self.assertRaises(ValueError):
            run_probe(probe="gate1-padic-profile", scales=(5,))

        padic_rep = evaluate_padic_shadow_profile(anchor_orders=(1, 2))
        r2_rows = {row["model_id"]: row for row in padic_rep["rows"] if row["anchor_r"] == 2}
        self.assertEqual(r2_rows["actual_pi_bbp"]["v5_shadow"], -43)
        self.assertEqual(r2_rows["null_4C"]["near_collisions"], 105)
        self.assertEqual(r2_rows["twist_RB"]["near_collisions"], 105)

        # D10 regression: advertised anchor r = 3 (N_3 = 1953, k_3 = 976) has > 4,300 decimal digits
        # on tele_star and MUST succeed under default Python sys.get_int_max_str_digits() == 4300!
        self.assertLessEqual(sys.get_int_max_str_digits(), 4300)
        padic_r3 = evaluate_padic_shadow_profile(anchor_orders=(3,))
        r3_rows = {row["model_id"]: row for row in padic_r3["rows"] if row["anchor_r"] == 3}
        self.assertEqual(
            set(r3_rows.keys()),
            {"actual_pi_bbp", "null_4C", "wall_F", "tele_star", "twist_RB", "twist_pow3"},
        )
        for mid, row in r3_rows.items():
            self.assertEqual(row["v5_shadow"], -982, mid)
            x_param = row["oracle_receipt"]["parameters"]["x"]
            self.assertTrue(x_param.startswith("0x") or x_param.startswith("-0x"), mid)
            q_roundtrip = parse_exact_rational(x_param)
            self.assertEqual(format_exact_rational(q_roundtrip), x_param)
        # Confirm tele_star numerator genuinely exceeds 10^4300 (would fail raw str()!)
        tele_q = parse_exact_rational(r3_rows["tele_star"]["oracle_receipt"]["parameters"]["x"])
        self.assertGreater(tele_q.numerator.bit_length(), 14_500)  # 14500 * log10(2) > 4364 digits

        # D8: Standard Dalzell gallery adapter retains its rational_period_integral_pi OracleReceipt
        disp_rep = run_probe(probe="gate1-approximant-dispersion", scales=(1, 2), prefer_gp=False)
        dalzell_fam = next(f for f in disp_rep["families"] if f["family_name"] == "dalzell_lucas_pi")
        dalzell_ops = [r["operation"] for r in dalzell_fam["scale_diagnostics"][0]["oracle_receipts"]]
        self.assertIn("rational_period_integral_pi", dalzell_ops)
        int_rec = dalzell_fam["scale_diagnostics"][0]["oracle_receipts"][0]
        ra, rb, rc_l2, _ = rational_period_integral_pi(
            [parse_exact_rational(c) for c in int_rec["parameters"]["numerator_poly_coeffs"]],
            denom_power=int(int_rec["parameters"]["denom_power"]),
        )
        self.assertEqual((ra, rb, rc_l2), (Fraction(-1, 1), Fraction(-22, 7), Fraction(0, 1)))

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            probe_py = tmp / "custom_probe.py"
            probe_py.write_text(
                "PROBE_NAME = 'custom_pi_only'\n"
                "def gate0_predicate(spec):\n"
                "    return spec.model_id == 'actual_pi_bbp'\n",
                encoding="utf-8",
            )
            out_json = tmp / "out.json"
            out_md = tmp / "out.md"
            with redirect_stdout(io.StringIO()):
                rc = cli_main(
                    [
                        "--script",
                        str(probe_py),
                        "--output-json",
                        str(out_json),
                        "--output-md",
                        str(out_md),
                        "--format",
                        "json",
                    ]
                )
            self.assertEqual(rc, 0)
            parsed = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertEqual(parsed["verdict"], "PASS")
            # D8: Custom CLI report records exact script path and SHA-256 provenance
            self.assertIn("candidate_script", parsed)
            self.assertEqual(parsed["candidate_script"]["resolved_path"], str(probe_py.resolve()))
            self.assertEqual(len(parsed["candidate_script"]["sha256"]), 64)
            md_content = out_md.read_text(encoding="utf-8")
            self.assertIn("Gate 0 Falsification Receipt", md_content)
            self.assertIn(parsed["candidate_script"]["sha256"], md_content)

            # D8: Custom Gate 1 script provenance & replay
            g1_py = tmp / "custom_g1.py"
            g1_py.write_text(
                "from fractions import Fraction\n"
                "PROBE_NAME = 'custom_g1_dalzell'\n"
                "def gate1_pair(n):\n"
                "    return (Fraction(1, 1), Fraction(22, 7)) if n == 1 else (Fraction(1, 1), Fraction(355, 113))\n",
                encoding="utf-8",
            )
            g1_rep = run_probe(script_path=g1_py, scales=(1, 2), prefer_gp=False)
            self.assertEqual(g1_rep["candidate_script"]["resolved_path"], str(g1_py.resolve()))
            self.assertEqual(len(g1_rep["candidate_script"]["sha256"]), 64)

            proc = subprocess.run(
                [sys.executable, "tools/gate_harness/cli.py", "--probe", "list-models", "--format", "markdown"],
                cwd=Path(__file__).resolve().parents[1],
                capture_output=True,
                text=True,
                check=True,
            )
            self.assertIn("cantor_typical_existence", proc.stdout)
            # I34 Pass 11: Built-in Gate 0 probes expose `predicate_params` in JSON and Markdown!
            rep_to = run_probe(probe="gate0-top-octave-poles")
            self.assertEqual(rep_to["predicate_params"]["anchor_n"], 78)
            self.assertIn("Predicate parameters", format_markdown_receipt(rep_to))
            rep_ms_p = run_probe(probe="gate0-multishift-delta17")
            self.assertEqual(rep_ms_p["predicate_params"]["existential_scan_n_min"], 15)
            self.assertEqual(rep_ms_p["predicate_params"]["existential_scan_n_max"], 42)
            self.assertIn("existential_scan_n_max", format_markdown_receipt(rep_ms_p))
            self.assertIn("carlitz_fq_laurent", format_markdown_receipt(run_probe(probe="list-models")))

    def test_d3_d11_i6_q4_table_driven_visitation_combinators_and_provenance(self) -> None:
        gallery = build_model_gallery()

        # D3: Verify `wall_F` rational sum 32/21 and orbit {11/21, 8/21, 2/21} subset (1/16, 15/16)
        f_partial = bbp_unscaled_partial_sum_rat(wall_F, 24)
        self.assertLess(abs(f_partial - Fraction(32, 21)), Fraction(1, 16 ** 20))
        f_orbit = [fract_rat((16 ** k) * Fraction(32, 21)) for k in range(3)]
        self.assertEqual(f_orbit, [Fraction(11, 21), Fraction(8, 21), Fraction(2, 21)])
        for pt in f_orbit:
            self.assertTrue(Fraction(1, 16) < pt < Fraction(15, 16))

        # D3: Verify `rational_sparse_block` members 3 + 1/(16^m - 1) visit (1/16, 15/16) at shift m - 1
        for m in (1, 2, 4, 8):
            xm = Fraction(3, 1) + Fraction(1, (16 ** m) - 1)
            hit = fract_rat((16 ** (m - 1)) * xm)
            self.assertEqual(hit, Fraction(16 ** (m - 1), (16 ** m) - 1))
            self.assertTrue(Fraction(1, 16) < hit < Fraction(15, 16))

        # D3: Table-driven verification of every model's delta_1_16 and delta_1_18 interior-visitation statuses
        expected_interior = {
            "actual_pi_bbp": (PROP_OPEN_CONJECTURED, PROP_ESTABLISHED_TRUE),
            "dalzell_lucas_pi": (PROP_OPEN_CONJECTURED, PROP_ESTABLISHED_TRUE),
            "cantor_typical_existence": (PROP_ESTABLISHED_TRUE, PROP_ESTABLISHED_TRUE),
            "cantor_periodic_fixture": (PROP_ESTABLISHED_TRUE, PROP_ESTABLISHED_TRUE),
            "thue_morse_avoiding": (PROP_ESTABLISHED_TRUE, PROP_ESTABLISHED_TRUE),
            "rational_sparse_block": (PROP_ESTABLISHED_TRUE, PROP_ESTABLISHED_TRUE),
            "null_4C": (PROP_ESTABLISHED_FALSE, PROP_ESTABLISHED_FALSE),
            "wall_F": (PROP_ESTABLISHED_TRUE, PROP_ESTABLISHED_TRUE),
            "tele_star": (PROP_ESTABLISHED_FALSE, PROP_ESTABLISHED_FALSE),
            "twist_RB": (PROP_OPEN_CONJECTURED, PROP_ESTABLISHED_TRUE),
            "twist_pow3": (PROP_OPEN_CONJECTURED, PROP_ESTABLISHED_TRUE),
            "altered_seed_bbp": (PROP_ESTABLISHED_TRUE, PROP_ESTABLISHED_TRUE),
            "decaying_dipole_D": (PROP_ESTABLISHED_TRUE, PROP_ESTABLISHED_TRUE),
            "collapsing_wronskian_impostor": (PROP_ESTABLISHED_FALSE, PROP_ESTABLISHED_FALSE),
            "carlitz_fq_laurent": (PROP_INAPPLICABLE, PROP_INAPPLICABLE),
        }
        self.assertEqual(set(expected_interior.keys()), set(gallery.keys()))
        for mid, (exp_16, exp_18) in expected_interior.items():
            cs = gallery[mid].conclusion_status
            self.assertEqual(cs[CONCLUSION_DELTA_1_16], exp_16, mid)
            self.assertEqual(cs[CONCLUSION_DELTA_1_18], exp_18, mid)

        # D3 positive interior-visitation regressions: predicates selecting wall_F or rational_sparse_block
        # MUST NOT be falsely rejected when the target conclusion is delta_1_16 or delta_1_18!
        for cex_id in ("wall_F", "rational_sparse_block"):
            for conc in (CONCLUSION_DELTA_1_16, CONCLUSION_DELTA_1_18):
                rep_ok = evaluate_gate0_predicate(
                    f"select_pi_and_{cex_id}_{conc}",
                    lambda s, cid=cex_id: s.model_id in ("actual_pi_bbp", cid),
                    target_conclusion=conc,
                    gallery=gallery,
                )
                self.assertTrue(rep_ok["survives_gate0"], (cex_id, conc))
                self.assertEqual(rep_ok["triggered_target_counterexamples"], [])
                self.assertEqual(rep_ok["triggered_frame_countermodels"], [])
            # Whereas targeting universal_hex_visitation DOES reject on both!
            rep_univ = evaluate_gate0_predicate(
                f"select_pi_and_{cex_id}_univ",
                lambda s, cid=cex_id: s.model_id in ("actual_pi_bbp", cid),
                target_conclusion=CONCLUSION_UNIVERSAL_VISITATION,
                gallery=gallery,
            )
            self.assertFalse(rep_univ["survives_gate0"])

        # And `gate0-multishift-delta17` tests `CONCLUSION_MULTISHIFT_M4095_DELTA_1_18`:
        # `decaying_dipole_D` satisfies BOTH premise and conclusion (`I10`: `supporting_conclusion_models`, verdict `PASS`!)
        rep_ms = run_probe(probe="gate0-multishift-delta17")
        self.assertEqual(rep_ms["target_conclusion"], CONCLUSION_MULTISHIFT_M4095_DELTA_1_18)
        self.assertTrue(rep_ms["survives_gate0"])
        self.assertEqual(rep_ms["verdict"], "PASS")
        self.assertIn("decaying_dipole_D", rep_ms["supporting_conclusion_models"])
        self.assertEqual(rep_ms["out_of_conclusion_scope_models"], [])

        # I6 & D14: Exhaustive 4x4 De Morgan verification across all four-valued status pairs!
        all_statuses = (
            PROP_ESTABLISHED_TRUE,
            PROP_ESTABLISHED_FALSE,
            PROP_OPEN_CONJECTURED,
            PROP_INAPPLICABLE,
        )
        for s_a in all_statuses:
            for s_b in all_statuses:
                self.assertEqual(
                    prop_not(prop_or(s_a, s_b)),
                    prop_and(prop_not(s_a), prop_not(s_b)),
                    (s_a, s_b),
                )
                self.assertEqual(
                    prop_not(prop_and(s_a, s_b)),
                    prop_or(prop_not(s_a), prop_not(s_b)),
                    (s_a, s_b),
                )
        # Specifically: `established_false` NEVER erases `inapplicable` in `prop_or` (`D14`)!
        self.assertEqual(prop_or(PROP_ESTABLISHED_FALSE, PROP_INAPPLICABLE), PROP_INAPPLICABLE)
        self.assertEqual(prop_not(prop_or(PROP_ESTABLISHED_FALSE, PROP_INAPPLICABLE)), PROP_INAPPLICABLE)

        # D14 end-to-end gallery regression: `prop_not(prop_or(irrational_limit, rational_seed_y0_zero))`
        # on `cantor_periodic_fixture` (`irrational_limit = F`, `rational_seed_y0_zero = I`) MUST evaluate
        # to `inapplicable` (and NEVER trigger false target-domain rejection)!
        rep_d14 = evaluate_gate0_predicate(
            "d14_de_morgan_seed_guard",
            lambda s: prop_or(
                s.model_id == "actual_pi_bbp",
                prop_not(prop_or(s.prop("irrational_limit"), s.prop("rational_seed_y0_zero"))),
            ),
            gallery=gallery,
        )
        self.assertNotIn("cantor_periodic_fixture", rep_d14["triggered_target_counterexamples"])

        # D3 Pass 3: Exact partial-fraction coefficient height thresholds on `twist_RB` (`2 * 16^100`)
        # and `twist_pow3` (`4 * 3^320 - 2`), plus `cofinal_subsequence` vs `eventual_all_anchors_from_r0`!
        h_rb_exact = 2 * (16 ** 100)
        h_pow3_exact = 4 * (3 ** 320) - 2
        self.assertEqual(
            gallery["twist_RB"].single_anchor_collapse_profile["partial_fraction_coeff_height"],
            h_rb_exact,
        )
        self.assertEqual(
            gallery["twist_pow3"].single_anchor_collapse_profile["partial_fraction_coeff_height"],
            h_pow3_exact,
        )
        # At `max_coeff_height = 16^100` (< `2 * 16^100`), `twist_RB` is EXCLUDED (`D3` boundary check!)
        rep_below_rb = evaluate_gate0_predicate(
            "height_below_2M",
            lambda s: s.model_id in ("actual_pi_bbp", "twist_RB"),
            target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
            conclusion_params={
                "quantifier": "all_anchors_from_r_min",
                "anchor_r_min": 1,
                "unrestricted_coeff_height": False,
                "max_coeff_height": h_rb_exact - 1,
                "max_near_collision_ratio": 0.5,
            },
            gallery=gallery,
        )
        self.assertTrue(rep_below_rb["survives_gate0"])
        self.assertIn("twist_RB", rep_below_rb["inapplicable_conclusion_models"])
        self.assertIn("twist_RB", rep_below_rb["out_of_conclusion_scope_models"])

        # At `max_coeff_height = 2 * 16^100`, `twist_RB` IS in scope and rejects!
        rep_at_rb = evaluate_gate0_predicate(
            "height_at_2M",
            lambda s: s.model_id in ("actual_pi_bbp", "twist_RB"),
            target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
            conclusion_params={
                "quantifier": "all_anchors_from_r_min",
                "anchor_r_min": 1,
                "unrestricted_coeff_height": False,
                "max_coeff_height": h_rb_exact,
                "max_near_collision_ratio": 0.5,
            },
            gallery=gallery,
        )
        self.assertFalse(rep_at_rb["survives_gate0"])
        self.assertIn("twist_RB", rep_at_rb["triggered_frame_countermodels"])

        # Cofinal subsequence collapse certificate refutes `all_anchors_from_r_min` but NOT `cofinal_anchors` (`D3`)!
        subseq_gallery = dict(gallery)
        subseq_gallery["syn_subseq"] = CountermodelSpec(
            model_id="syn_subseq",
            gate0_class=GATE0_FRAME_COUNTERMODEL,
            basis_scope="bbp",
            construction_kind="synthetic_cofinal_subsequence_control",
            summary="Synthetic subsequence-collapsing control.",
            applicability_notes="Collapses on even anchors only.",
            forcing_fn=null_4C,
            properties={"wall_c_rational_forcing": PROP_ESTABLISHED_TRUE},
            conclusion_status={CONCLUSION_UNIFORM_SINGLE_ANCHOR: PROP_ESTABLISHED_FALSE},
            partial_fraction_coeff_height=4,
            single_anchor_collapse_profile={
                "collapse_quantifier": "cofinal_subsequence",
                "collapse_r_start": 1,
                "collapse_r_end": None,
                "partial_fraction_coeff_height": 4,
                "certified_near_collision_floor": 1.0,
            },
        )
        rep_sub_all = evaluate_gate0_predicate(
            "subseq_vs_all",
            lambda s: s.model_id in ("actual_pi_bbp", "syn_subseq"),
            target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
            conclusion_params=dict(DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS),
            gallery=subseq_gallery,
        )
        self.assertFalse(rep_sub_all["survives_gate0"])
        rep_sub_cofinal = evaluate_gate0_predicate(
            "subseq_vs_cofinal",
            lambda s: s.model_id in ("actual_pi_bbp", "syn_subseq"),
            target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
            conclusion_params={
                **DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS,
                "quantifier": "cofinal_anchors",
            },
            gallery=subseq_gallery,
        )
        self.assertTrue(rep_sub_cofinal["survives_gate0"])
        self.assertIn("syn_subseq", rep_sub_cofinal["unresolved_conclusion_models"])

        # Q6 & D18: Rational models and positive-characteristic `carlitz_fq_laurent` mark BOTH
        # `optimal_mu_le_7_11` and `mu_equals_2` as `inapplicable`!
        for non_real_irrat_id in (
            "cantor_periodic_fixture",
            "rational_sparse_block",
            "null_4C",
            "wall_F",
            "tele_star",
            "collapsing_wronskian_impostor",
            "carlitz_fq_laurent",
        ):
            self.assertEqual(gallery[non_real_irrat_id].prop("optimal_mu_le_7_11"), PROP_INAPPLICABLE, non_real_irrat_id)
            self.assertEqual(gallery[non_real_irrat_id].prop("mu_equals_2"), PROP_INAPPLICABLE, non_real_irrat_id)
            self.assertEqual(
                prop_not(gallery[non_real_irrat_id].prop("optimal_mu_le_7_11")),
                PROP_INAPPLICABLE,
                non_real_irrat_id,
            )
        self.assertEqual(gallery["carlitz_fq_laurent"].prop("function_field_mu_equals_2_at_q2"), PROP_OPEN_CONJECTURED)

        # D16 & I12: Complete 17-property schema, KeyError on unknown property names, `omits_hex_word` open on pi,
        # `single_anchor_geometry` exposure, and table-driven 15 x 6 target-conclusion applicability checks!
        for mid, spec in gallery.items():
            self.assertEqual(set(spec.properties.keys()), STANDARD_GALLERY_PROPERTIES, mid)
        self.assertEqual(gallery["actual_pi_bbp"].prop("omits_hex_word"), PROP_OPEN_CONJECTURED)
        self.assertEqual(gallery["dalzell_lucas_pi"].prop("omits_hex_word"), PROP_OPEN_CONJECTURED)
        with self.assertRaises(KeyError):
            gallery["actual_pi_bbp"].prop("unclassified_typo_property")

        # Inapplicable target premise vs false target premise distinction (`D16`)
        rep_inapp_prem = evaluate_gate0_predicate(
            "ff_premise_on_real_pi",
            lambda s: s.prop("function_field_mu_le_3_at_q2"),
            gallery=gallery,
        )
        self.assertFalse(rep_inapp_prem["survives_gate0"])
        self.assertEqual(rep_inapp_prem["verdict"], "INAPPLICABLE_TARGET_PREMISE")

        # Dalzell target with BBP-only conclusions (`D16` exact counterexamples)
        for bbp_conc, c_params in (
            (CONCLUSION_UNIFORM_SINGLE_ANCHOR, dict(DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS)),
            (CONCLUSION_MULTISHIFT_M4095_DELTA_1_18, None),
        ):
            rep_dal_inapp = evaluate_gate0_predicate(
                f"dalzell_{bbp_conc}",
                lambda s: s.model_id == "dalzell_lucas_pi",
                target_model_id="dalzell_lucas_pi",
                candidate_basis_scope="pade",
                target_conclusion=bbp_conc,
                conclusion_params=c_params,
                gallery=gallery,
            )
            self.assertFalse(rep_dal_inapp["survives_gate0"], bbp_conc)
            self.assertEqual(rep_dal_inapp["verdict"], "INAPPLICABLE_TARGET_CONCLUSION")

        # BBP conclusion with non-BBP candidate_basis_scope, and target_model_id outside candidate_basis_scope (`D16`)
        rep_bad_basis = evaluate_gate0_predicate(
            "bbp_conc_under_pade_scope",
            lambda s: s.model_id == "actual_pi_bbp",
            target_model_id="actual_pi_bbp",
            candidate_basis_scope="pade",
            target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
            conclusion_params=dict(DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS),
            gallery=gallery,
        )
        self.assertFalse(rep_bad_basis["survives_gate0"])
        self.assertEqual(rep_bad_basis["verdict"], "INCOMPATIBLE_CONCLUSION_BASIS_SCOPE")
        self.assertEqual(rep_bad_basis["single_anchor_geometry"]["resolution_H"], 16)

        rep_bad_target_frame = evaluate_gate0_predicate(
            "bbp_target_under_pade_scope_universal_conc",
            lambda s: s.model_id == "actual_pi_bbp",
            target_model_id="actual_pi_bbp",
            candidate_basis_scope="pade",
            target_conclusion=CONCLUSION_UNIVERSAL_VISITATION,
            gallery=gallery,
        )
        self.assertFalse(rep_bad_target_frame["survives_gate0"])
        self.assertEqual(rep_bad_target_frame["verdict"], "INCOMPATIBLE_TARGET_BASIS_SCOPE")

        # D16 Pass 5: Restricted coefficient height excluding target (`actual_pi_bbp` has H_pf(A) = 4 > 3)
        # MUST resolve to `INAPPLICABLE_TARGET_CONCLUSION` rather than `PASS`!
        self.assertEqual(gallery["actual_pi_bbp"].partial_fraction_coeff_height, 4)
        rep_h3 = evaluate_gate0_predicate(
            "height_excludes_target",
            lambda s: s.model_id == "actual_pi_bbp",
            target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
            conclusion_params={
                **DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS,
                "unrestricted_coeff_height": False,
                "max_coeff_height": 3,
            },
            gallery=gallery,
        )
        self.assertFalse(rep_h3["survives_gate0"])
        self.assertEqual(rep_h3["target_conclusion_status"], PROP_INAPPLICABLE)
        self.assertEqual(rep_h3["verdict"], "INAPPLICABLE_TARGET_CONCLUSION")

        rep_h4 = evaluate_gate0_predicate(
            "height_includes_target",
            lambda s: s.model_id == "actual_pi_bbp",
            target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
            conclusion_params={
                **DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS,
                "unrestricted_coeff_height": False,
                "max_coeff_height": 4,
            },
            gallery=gallery,
        )
        self.assertEqual(rep_h4["target_conclusion_status"], PROP_OPEN_CONJECTURED)
        self.assertTrue(rep_h4["survives_gate0"])

        # D10 Pass 5: Huge `max_coeff_height = 1 << 15000` serializes cleanly in JSON and Markdown!
        rep_big_mh = evaluate_gate0_predicate(
            "huge_max_coeff_height_json_md",
            lambda s: s.model_id == "actual_pi_bbp",
            target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
            conclusion_params={
                **DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS,
                "unrestricted_coeff_height": False,
                "max_coeff_height": 1 << 15_000,
            },
            gallery=gallery,
        )
        rep_big_mh_json = json.loads(json.dumps(rep_big_mh))
        self.assertEqual(parse_exact_int(rep_big_mh_json["conclusion_params"]["max_coeff_height"]), 1 << 15_000)
        self.assertIn("0x", format_markdown_receipt(rep_big_mh))

        # D16 Pass 5: Independent expected-inapplicable target fixtures (not derived from `spec.conclusion_status`)!
        expected_inapplicable_target_pairs = (
            ("carlitz_fq_laurent", CONCLUSION_UNIVERSAL_VISITATION),
            ("carlitz_fq_laurent", CONCLUSION_DELTA_1_16),
            ("carlitz_fq_laurent", CONCLUSION_DELTA_1_18),
            ("carlitz_fq_laurent", CONCLUSION_MULTISHIFT_M4095_DELTA_1_18),
            ("carlitz_fq_laurent", CONCLUSION_UNIFORM_SINGLE_ANCHOR),
            ("dalzell_lucas_pi", CONCLUSION_MULTISHIFT_M4095_DELTA_1_18),
            ("dalzell_lucas_pi", CONCLUSION_UNIFORM_SINGLE_ANCHOR),
            ("cantor_typical_existence", CONCLUSION_MULTISHIFT_M4095_DELTA_1_18),
            ("cantor_typical_existence", CONCLUSION_UNIFORM_SINGLE_ANCHOR),
            ("altered_seed_bbp", CONCLUSION_MULTISHIFT_M4095_DELTA_1_18),
            ("altered_seed_bbp", CONCLUSION_UNIFORM_SINGLE_ANCHOR),
            ("decaying_dipole_D", CONCLUSION_UNIFORM_SINGLE_ANCHOR),
            ("collapsing_wronskian_impostor", CONCLUSION_UNIFORM_SINGLE_ANCHOR),
        )
        for mid, conc in expected_inapplicable_target_pairs:
            c_params = (
                dict(DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS)
                if conc == CONCLUSION_UNIFORM_SINGLE_ANCHOR
                else None
            )
            rep_fix = evaluate_gate0_predicate(
                f"indep_inapp_{mid}_{conc}",
                lambda s, target=mid: s.model_id == target,
                target_model_id=mid,
                target_conclusion=conc,
                conclusion_params=c_params,
                gallery=gallery,
            )
            self.assertFalse(rep_fix["survives_gate0"], (mid, conc))
            self.assertEqual(rep_fix["target_conclusion_status"], PROP_INAPPLICABLE, (mid, conc))
            self.assertEqual(rep_fix["verdict"], "INAPPLICABLE_TARGET_CONCLUSION", (mid, conc))

        # D19 & Q10 Pass 5 & Pass 6: Combinatorially impossible fixed-resolution (`H = 16`) dispersion thresholds
        # (`0.01` and `0.064`) are rejected under BOTH quantifiers, while at the Turan asymptotic boundary `1/15`:
        # - `cofinal_anchors` remains `open_conjectured` (`survives_gate0 = True`), whereas
        # - `all_anchors_from_r_min` (`r_min = 1`) is refuted by `actual_pi_bbp`'s exact anchor-2 witness
        #   `10 / 105 = 2 / 21 > 1 / 15` (and anchor-3 `9787 / 75855 > 1 / 15`), becoming `open_conjectured`
        #   at `Fraction(9787, 75855)`!
        self.assertEqual(min_same_cell_collision_pairs(390, 16), 4560)
        self.assertEqual(min_circular_near_collision_pairs(390, 16), 4875)
        for quant in ("all_anchors_from_r_min", "cofinal_anchors"):
            for imp_ratio in (0.01, 0.064):
                rep_imp = evaluate_gate0_predicate(
                    f"impossible_ratio_{quant}_{imp_ratio}",
                    lambda s: s.model_id == "actual_pi_bbp",
                    target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
                    conclusion_params={
                        **DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS,
                        "quantifier": quant,
                        "max_near_collision_ratio": imp_ratio,
                    },
                    gallery=gallery,
                )
                self.assertFalse(rep_imp["survives_gate0"], (quant, imp_ratio))
                self.assertEqual(rep_imp["target_conclusion_status"], PROP_ESTABLISHED_FALSE, (quant, imp_ratio))
                self.assertEqual(rep_imp["verdict"], "TARGET_CONCLUSION_ALREADY_FALSE", (quant, imp_ratio))

        rep_boundary_cofinal = evaluate_gate0_predicate(
            "boundary_1_15_cofinal",
            lambda s: s.model_id == "actual_pi_bbp",
            target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
            conclusion_params={
                **DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS,
                "quantifier": "cofinal_anchors",
                "max_near_collision_ratio": Fraction(1, 15),
            },
            gallery=gallery,
        )
        self.assertEqual(rep_boundary_cofinal["target_conclusion_status"], PROP_OPEN_CONJECTURED)
        self.assertTrue(rep_boundary_cofinal["survives_gate0"])

        rep_boundary_all_refuted = evaluate_gate0_predicate(
            "boundary_1_15_all_anchors_refuted_by_r2",
            lambda s: s.model_id == "actual_pi_bbp",
            target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
            conclusion_params={
                **DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS,
                "quantifier": "all_anchors_from_r_min",
                "max_near_collision_ratio": Fraction(1, 15),
            },
            gallery=gallery,
        )
        self.assertEqual(rep_boundary_all_refuted["target_conclusion_status"], PROP_ESTABLISHED_FALSE)
        self.assertFalse(rep_boundary_all_refuted["survives_gate0"])
        self.assertEqual(rep_boundary_all_refuted["verdict"], "TARGET_CONCLUSION_ALREADY_FALSE")

        rep_boundary_all_open = evaluate_gate0_predicate(
            "boundary_9787_75855_all_anchors_open",
            lambda s: s.model_id == "actual_pi_bbp",
            target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
            conclusion_params={
                **DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS,
                "quantifier": "all_anchors_from_r_min",
                "max_near_collision_ratio": Fraction(9787, 75855),
            },
            gallery=gallery,
        )
        self.assertEqual(rep_boundary_all_open["target_conclusion_status"], PROP_OPEN_CONJECTURED)
        self.assertTrue(rep_boundary_all_open["survives_gate0"])

        # D22 & Q10 Pass 5 & Pass 6: Verify `SINGLE_ANCHOR_COLLISION_GEOMETRY` formulas AND exact `actual_pi_bbp`
        # `(near_collisions, total_pairs)` counts `{1: (0, 1), 2: (10, 105), 3: (9787, 75855)}`!
        padic_prof = evaluate_padic_shadow_profile((1, 2, 3))
        by_anchor = {
            row["anchor_r"]: (row["N_r"], row["k_r"], row["L_r"], row["H_r"])
            for row in padic_prof["rows"]
            if row["model_id"] == "actual_pi_bbp"
        }
        pi_pairs_by_anchor = {
            row["anchor_r"]: (row["near_collisions"], row["total_pairs"])
            for row in padic_prof["rows"]
            if row["model_id"] == "actual_pi_bbp"
        }
        self.assertEqual(by_anchor, {1: (3, 1, 2, 16), 2: (78, 39, 15, 16), 3: (1953, 976, 390, 16)})
        self.assertEqual(pi_pairs_by_anchor, {1: (0, 1), 2: (10, 105), 3: (9787, 75855)})
        for r, (n_r, k_r, l_r, h_r) in by_anchor.items():
            self.assertEqual(n_r, ((5 ** (2 * r)) - 1) // 8)
            self.assertEqual(k_r, n_r // 2)
            self.assertEqual(l_r, max(2, n_r // 5))
            self.assertEqual(h_r, SINGLE_ANCHOR_COLLISION_GEOMETRY["resolution_H"])
        adj_no_coll = rat_hex_near_collision_count(Fraction(3, 512), window_len=2, resolution_h=16)
        self.assertEqual(adj_no_coll["occupied_cells"], 2)
        self.assertEqual(adj_no_coll["near_collisions"], 0)

        # D23 & I19 Pass 6: Valid Carlitz function-field implication (Christol's contrapositive:
        # transcendental over F_2(T) => non-2-automatic) MUST NOT be auto-rejected by real `thue_morse_avoiding`,
        # whereas its real-domain counterpart IS rejected by `thue_morse_avoiding`, and representation-free
        # scopes (`root`, `mahler`, `multiradix`) work on both real pi target adapters!
        rep_christol_scoped = evaluate_gate0_predicate(
            "function_field_transcendence_christol",
            lambda s: s.prop("transcendental_limit"),
            target_model_id="carlitz_fq_laurent",
            candidate_basis_scope="carlitz",
            target_conclusion=CONCLUSION_NON_2_AUTOMATIC,
            gallery=gallery,
        )
        self.assertTrue(rep_christol_scoped["survives_gate0"])
        self.assertEqual(rep_christol_scoped["verdict"], "PASS")
        self.assertEqual(rep_christol_scoped["triggered_target_counterexamples"], [])

        rep_christol_all = evaluate_gate0_predicate(
            "function_field_transcendence_all_scope",
            lambda s: s.prop("transcendental_limit"),
            target_model_id="carlitz_fq_laurent",
            candidate_basis_scope="all",
            target_conclusion=CONCLUSION_NON_2_AUTOMATIC,
            gallery=gallery,
        )
        self.assertTrue(rep_christol_all["survives_gate0"])
        self.assertEqual(rep_christol_all["verdict"], "PASS_WITH_ANALOGUE_WARNING")
        self.assertEqual(rep_christol_all["triggered_target_counterexamples"], [])
        self.assertIn("thue_morse_avoiding", rep_christol_all["triggered_cross_domain_analogues"])

        rep_real_mahler = evaluate_gate0_predicate(
            "real_transcendence_does_not_imply_non_2_automatic",
            lambda s: s.prop("transcendental_limit"),
            target_model_id="actual_pi_bbp",
            candidate_basis_scope="mahler",
            target_conclusion=CONCLUSION_NON_2_AUTOMATIC,
            gallery=gallery,
        )
        self.assertFalse(rep_real_mahler["survives_gate0"])
        self.assertEqual(rep_real_mahler["verdict"], "REJECTED_TARGET_COUNTEREXAMPLE")
        self.assertIn("thue_morse_avoiding", rep_real_mahler["triggered_target_counterexamples"])

        for rep_free_scope in ("root", "mahler", "multiradix"):
            for pi_id in ("actual_pi_bbp", "dalzell_lucas_pi"):
                rep_rf = evaluate_gate0_predicate(
                    f"rep_free_{rep_free_scope}_{pi_id}",
                    lambda s: s.prop("represents_affine_pi"),
                    target_model_id=pi_id,
                    candidate_basis_scope=rep_free_scope,
                    target_conclusion=CONCLUSION_UNIVERSAL_VISITATION,
                    gallery=gallery,
                )
                self.assertTrue(rep_rf["survives_gate0"], (rep_free_scope, pi_id))
                self.assertNotEqual(rep_rf["verdict"], "INCOMPATIBLE_TARGET_BASIS_SCOPE")

        # D10 & I25 Pass 6 & Pass 7: Large-denominator `eta = 1 / (1 << 15000)` in single-scale `cli.run_probe`
        # serializes cleanly AND reports multi-scale comparison fields as `None` (`"n/a"` in Markdown),
        # while repeated/decreasing scales raise `ValueError`!
        rep_big_eta = run_probe(
            probe="gate1-approximant-dispersion",
            scales=(1,),
            eta=Fraction(1, 1 << 15_000),
            prefer_gp=False,
        )
        rep_big_eta_json = json.loads(json.dumps(rep_big_eta))
        self.assertIn("0x", rep_big_eta_json["eta"])
        self.assertIsNone(rep_big_eta_json["families"][0]["all_adjacent_wronskians_nonzero"])
        self.assertIsNone(rep_big_eta_json["families"][0]["empirical_window_growth_slack_delta"])
        md_single = format_markdown_receipt(rep_big_eta)
        self.assertIn("0x", md_single)
        self.assertIn("`n/a`", md_single)
        for bad_g1_scales in ((2, 2), (2, 1), (0, 1)):
            with self.assertRaises(ValueError):
                run_probe(probe="gate1-approximant-dispersion", scales=bad_g1_scales, prefer_gp=False)

        # I21 & Q11 Pass 7: Reconcile ALL 18 stored `finite_anchor_near_collision_ratios` entries across all
        # 6 Wall-C models and anchors r = 1, 2, 3 against executable `evaluate_padic_shadow_profile((1, 2, 3))`!
        expected_18_anchor_counts = {
            ("actual_pi_bbp", 1): (0, 1),
            ("actual_pi_bbp", 2): (10, 105),
            ("actual_pi_bbp", 3): (9787, 75855),
            ("null_4C", 1): (1, 1),
            ("null_4C", 2): (105, 105),
            ("null_4C", 3): (75855, 75855),
            ("wall_F", 1): (0, 1),
            ("wall_F", 2): (30, 105),
            ("wall_F", 3): (25155, 75855),
            ("tele_star", 1): (0, 1),
            ("tele_star", 2): (105, 105),
            ("tele_star", 3): (75855, 75855),
            ("twist_RB", 1): (1, 1),
            ("twist_RB", 2): (105, 105),
            ("twist_RB", 3): (9513, 75855),
            ("twist_pow3", 1): (1, 1),
            ("twist_pow3", 2): (105, 105),
            ("twist_pow3", 3): (9361, 75855),
        }
        self.assertEqual(len(padic_prof["rows"]), 18)
        for row in padic_prof["rows"]:
            key = (row["model_id"], row["anchor_r"])
            nc, tp = row["near_collisions"], row["total_pairs"]
            self.assertEqual((nc, tp), expected_18_anchor_counts[key], key)
            stored = gallery[row["model_id"]].finite_anchor_near_collision_ratios
            self.assertIsNotNone(stored, key)
            self.assertEqual(stored[row["anchor_r"]], Fraction(nc, tp), key)

        # D25 Pass 7: Selecting `twist_RB` as target MUST NOT suppress `actual_pi_bbp`'s demonstrated
        # anchor-3 counterexample (`9787/75855 > 9600/75855 > 9513/75855`)!
        rep_d25 = evaluate_gate0_predicate(
            "reference_counterexample",
            lambda s: s.model_id in ("actual_pi_bbp", "twist_RB"),
            target_model_id="twist_RB",
            candidate_basis_scope="bbp",
            target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
            conclusion_params={
                **DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS,
                "anchor_r_min": 3,
                "max_near_collision_ratio": Fraction(9600, 75855),
            },
            gallery=gallery,
        )
        self.assertFalse(rep_d25["survives_gate0"])
        self.assertEqual(rep_d25["verdict"], "REJECTED_FRAME_COUNTERMODEL")
        self.assertIn("actual_pi_bbp", rep_d25["triggered_frame_countermodels"])

        # D26 Pass 7: Archimedean real `root` target (`cantor_typical_existence`) is rejected as
        # `INCOMPATIBLE_TARGET_BASIS_SCOPE` under function-field-only `carlitz` scope!
        rep_d26 = evaluate_gate0_predicate(
            "real_target_under_carlitz",
            lambda s: s.prop("mahler_s_number"),
            target_model_id="cantor_typical_existence",
            candidate_basis_scope="carlitz",
            target_conclusion=CONCLUSION_NON_2_AUTOMATIC,
            gallery=gallery,
        )
        self.assertFalse(rep_d26["survives_gate0"])
        self.assertEqual(rep_d26["verdict"], "INCOMPATIBLE_TARGET_BASIS_SCOPE")

        # D29 Pass 8: `wall_F` asymptotic near-collision lower limit `1/3` refutes `< 1/3` (e.g. `3/10`)
        # under BOTH `cofinal_anchors` and `all_anchors_from_r_min` (including `anchor_r_min = 4 > 3`,
        # beyond the finite-anchor witness table), while preserving `open_conjectured` at equality `1/3`!
        rep_d29_target = evaluate_gate0_predicate(
            "wall_F_cofinal",
            lambda s: s.model_id == "wall_F",
            target_model_id="wall_F",
            candidate_basis_scope="bbp",
            target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
            conclusion_params={
                **DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS,
                "quantifier": "cofinal_anchors",
                "max_near_collision_ratio": Fraction(3, 10),
            },
            gallery=gallery,
        )
        self.assertFalse(rep_d29_target["survives_gate0"])
        self.assertEqual(rep_d29_target["target_conclusion_status"], PROP_ESTABLISHED_FALSE)
        self.assertEqual(rep_d29_target["verdict"], "TARGET_CONCLUSION_ALREADY_FALSE")

        rep_d29_frame_cofinal = evaluate_gate0_predicate(
            "pi_vs_wall_F_cofinal_3_10",
            lambda s: s.model_id in ("actual_pi_bbp", "wall_F"),
            target_model_id="actual_pi_bbp",
            candidate_basis_scope="bbp",
            target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
            conclusion_params={
                **DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS,
                "quantifier": "cofinal_anchors",
                "max_near_collision_ratio": Fraction(3, 10),
            },
            gallery=gallery,
        )
        self.assertFalse(rep_d29_frame_cofinal["survives_gate0"])
        self.assertEqual(rep_d29_frame_cofinal["verdict"], "REJECTED_FRAME_COUNTERMODEL")
        self.assertIn("wall_F", rep_d29_frame_cofinal["triggered_frame_countermodels"])

        rep_d29_all_r4 = evaluate_gate0_predicate(
            "pi_vs_wall_F_all_anchors_from_r4_3_10",
            lambda s: s.model_id in ("actual_pi_bbp", "wall_F"),
            target_model_id="actual_pi_bbp",
            candidate_basis_scope="bbp",
            target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
            conclusion_params={
                **DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS,
                "quantifier": "all_anchors_from_r_min",
                "anchor_r_min": 4,
                "max_near_collision_ratio": Fraction(3, 10),
            },
            gallery=gallery,
        )
        self.assertFalse(rep_d29_all_r4["survives_gate0"])
        self.assertEqual(rep_d29_all_r4["verdict"], "REJECTED_FRAME_COUNTERMODEL")
        self.assertIn("wall_F", rep_d29_all_r4["triggered_frame_countermodels"])

        for eq_quant in ("cofinal_anchors", "all_anchors_from_r_min"):
            rep_d29_eq = evaluate_gate0_predicate(
                f"wall_F_at_equality_1_3_{eq_quant}",
                lambda s: s.model_id == "wall_F",
                target_model_id="wall_F",
                candidate_basis_scope="bbp",
                target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
                conclusion_params={
                    **DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS,
                    "quantifier": eq_quant,
                    "max_near_collision_ratio": Fraction(1, 3),
                },
                gallery=gallery,
            )
            self.assertEqual(rep_d29_eq["target_conclusion_status"], PROP_OPEN_CONJECTURED, eq_quant)
            self.assertTrue(rep_d29_eq["survives_gate0"], eq_quant)

        # Q12 Pass 8: Representation-free real scopes (`root`, `mahler`, `multiradix`) screen ALL 14
        # `archimedean_real` gallery models (excluding only `carlitz_fq_laurent`), so `True => delta_1_18`
        # under `candidate_basis_scope="root"` is refuted by integer-limit real controls!
        rep_q12 = evaluate_gate0_predicate(
            "vacuous_true_delta_1_18_under_root_scope",
            lambda _s: PROP_ESTABLISHED_TRUE,
            target_model_id="actual_pi_bbp",
            candidate_basis_scope="root",
            target_conclusion=CONCLUSION_DELTA_1_18,
            gallery=gallery,
        )
        self.assertEqual(len(rep_q12["evaluations"]), 14)
        self.assertFalse(rep_q12["survives_gate0"])
        for int_ctrl in ("null_4C", "tele_star", "collapsing_wronskian_impostor"):
            self.assertIn(int_ctrl, rep_q12["triggered_frame_countermodels"])

        # D34, D36 & I29 Pass 9:
        # 1) D34: Default real target (`actual_pi_bbp`) under `candidate_basis_scope="carlitz"` MUST return
        # `INCOMPATIBLE_TARGET_BASIS_SCOPE` with ZERO real-domain refutation (`triggered_target_counterexamples == []`)!
        rep_d34 = evaluate_gate0_predicate(
            "christol_scope",
            lambda s: s.prop("transcendental_limit"),
            candidate_basis_scope="carlitz",
            target_conclusion=CONCLUSION_NON_2_AUTOMATIC,
            gallery=gallery,
        )
        self.assertFalse(rep_d34["survives_gate0"])
        self.assertEqual(rep_d34["verdict"], "INCOMPATIBLE_TARGET_BASIS_SCOPE")
        self.assertEqual(rep_d34["triggered_target_counterexamples"], [])
        self.assertEqual(rep_d34["triggered_frame_countermodels"], [])
        self.assertEqual(
            {r["model_id"] for r in rep_d34["evaluations"]},
            {"actual_pi_bbp", "carlitz_fq_laurent"},
        )

        # 2) I29: `predicate(target_spec)` is evaluated ONCE (not twice), keeping stateful/counting predicates consistent!
        call_counts: dict[str, int] = {}

        def _counting_pred(s: CountermodelSpec) -> bool:
            call_counts[s.model_id] = call_counts.get(s.model_id, 0) + 1
            return s.model_id == "actual_pi_bbp"

        rep_i29 = evaluate_gate0_predicate("single_target_eval", _counting_pred, gallery=gallery)
        self.assertEqual(rep_i29["verdict"], "PASS")
        self.assertEqual(call_counts["actual_pi_bbp"], 1)

        # 3) D36 & I31: `twist_RB` and `twist_pow3` applicability_notes distinguish `anchor_r_min <= 2` 100% collapse
        # (`320*log_16(3) ~= 126.8`) from `r = 3` threshold-dependent finite witnesses (`9513/75855` and `9361/75855` > `1/10`)!
        self.assertIn("9513/75855", gallery["twist_RB"].applicability_notes)
        self.assertIn("9361/75855", gallery["twist_pow3"].applicability_notes)
        self.assertIn("126.8", gallery["twist_pow3"].applicability_notes)
        rep_d36_r3 = evaluate_gate0_predicate(
            "twist_RB_r3_threshold_1_10",
            lambda s: s.model_id == "twist_RB",
            target_model_id="twist_RB",
            candidate_basis_scope="bbp",
            target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
            conclusion_params={
                **DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS,
                "anchor_r_min": 3,
                "max_near_collision_ratio": Fraction(1, 10),
            },
            gallery=gallery,
        )
        self.assertFalse(rep_d36_r3["survives_gate0"])
        self.assertEqual(rep_d36_r3["verdict"], "TARGET_CONCLUSION_ALREADY_FALSE")

        # 4) D10 Pass 9 CLI custom-script Gate 1 report at `scales=(1 << 15_000,)` renders cleanly in JSON & Markdown!
        with tempfile.TemporaryDirectory() as tmpdir_d10:
            const_g1 = Path(tmpdir_d10) / "const_g1.py"
            const_g1.write_text("def gate1_pair(n): return (1, 3)\n", encoding="utf-8")
            rep_cli_big = run_probe(script_path=const_g1, scales=(1 << 15_000,), prefer_gp=False)
            rep_cli_big_json = json.loads(json.dumps(rep_cli_big))
            self.assertIn("0x", str(rep_cli_big_json["scales"][0]))
            self.assertIn("0x", format_markdown_receipt(rep_cli_big))

        # D25 global consistency check: across all `15 x 6 x 7` target/conclusion/scope combinations under universal
        # predicate `lambda s: True`, NO positive receipt (`survives_gate0 == True`) EVER has an included same-domain
        # row with `premise_status == established_true` and `conclusion_status == established_false`!
        for mid, spec in gallery.items():
            for conc in VALID_CONCLUSIONS:
                c_params = (
                    dict(DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS)
                    if conc == CONCLUSION_UNIFORM_SINGLE_ANCHOR
                    else None
                )
                for c_scope in VALID_CANDIDATE_BASIS_SCOPES:
                    rep_univ = evaluate_gate0_predicate(
                        f"consistency_{mid}_{conc}_{c_scope}",
                        lambda _s: PROP_ESTABLISHED_TRUE,
                        target_model_id=mid,
                        candidate_basis_scope=c_scope,
                        target_conclusion=conc,
                        conclusion_params=c_params,
                        gallery=gallery,
                    )
                    if rep_univ["survives_gate0"]:
                        for erow in rep_univ["evaluations"]:
                            if erow["math_domain"] == spec.math_domain:
                                self.assertFalse(
                                    erow["premise_status"] == PROP_ESTABLISHED_TRUE
                                    and erow["conclusion_status"] == PROP_ESTABLISHED_FALSE,
                                    (mid, conc, c_scope, erow),
                                )

        # Table-driven 15 x 6 check: no inapplicable or already-false target conclusion EVER survives Gate 0!
        for mid, spec in gallery.items():
            for conc in VALID_CONCLUSIONS:
                c_params = (
                    dict(DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS)
                    if conc == CONCLUSION_UNIFORM_SINGLE_ANCHOR
                    else None
                )
                rep_tc = evaluate_gate0_predicate(
                    f"tc_{mid}_{conc}",
                    lambda s, target=mid: s.model_id == target,
                    target_model_id=mid,
                    target_conclusion=conc,
                    conclusion_params=c_params,
                    gallery=gallery,
                )
                if spec.conclusion_status[conc] == PROP_INAPPLICABLE:
                    self.assertFalse(rep_tc["survives_gate0"], (mid, conc))
                    self.assertEqual(rep_tc["verdict"], "INAPPLICABLE_TARGET_CONCLUSION")
                elif rep_tc["target_conclusion_status"] == PROP_ESTABLISHED_FALSE:
                    self.assertFalse(rep_tc["survives_gate0"], (mid, conc))
                    self.assertEqual(rep_tc["verdict"], "TARGET_CONCLUSION_ALREADY_FALSE")

        # Q7: Rapid same-length, same-mtime script replacement executes updated source without stale `.pyc`!
        with tempfile.TemporaryDirectory() as tmpdir:
            q7_py = Path(tmpdir) / "same_len_probe.py"
            src_v1 = "def gate0_predicate(s): return s.model_id == 'actual_pi_bbp'\n"
            src_v2 = "def gate0_predicate(s): return s.model_id == 'null_4C'      \n"
            self.assertEqual(len(src_v1.encode("utf-8")), len(src_v2.encode("utf-8")))
            q7_py.write_text(src_v1, encoding="utf-8")
            st = q7_py.stat()
            rep_v1 = run_probe(script_path=q7_py)
            q7_py.write_text(src_v2, encoding="utf-8")
            os.utime(q7_py, ns=(st.st_atime_ns, st.st_mtime_ns))
            rep_v2 = run_probe(script_path=q7_py)
            self.assertNotEqual(rep_v1["candidate_script"]["sha256"], rep_v2["candidate_script"]["sha256"])
            self.assertEqual(rep_v1["verdict"], "PASS")
            self.assertEqual(rep_v2["verdict"], "REJECTED_FRAME_COUNTERMODEL")

        # D11: Compare `mu_equals_2` vs `optimal_mu_le_7_11` on `actual_pi_bbp` (where <= 7.11 is established, == 2 is open)
        rep_mu_bound = evaluate_gate0_predicate(
            "transcendence_and_mu_le_7_11",
            lambda s: prop_and(s.prop("transcendental_limit"), s.prop("optimal_mu_le_7_11")),
            gallery=gallery,
        )
        rep_mu_eq2 = evaluate_gate0_predicate(
            "transcendence_and_mu_eq_2",
            lambda s: prop_and(s.prop("transcendental_limit"), s.prop("mu_equals_2")),
            gallery=gallery,
        )
        self.assertEqual(rep_mu_bound["target_status"], PROP_ESTABLISHED_TRUE)
        self.assertEqual(rep_mu_eq2["target_status"], PROP_OPEN_CONJECTURED)

        # Q4: Verify open / inapplicable classifications where unproven in sources
        self.assertEqual(gallery["thue_morse_avoiding"].prop("mahler_s_number"), PROP_OPEN_CONJECTURED)
        self.assertEqual(gallery["thue_morse_avoiding"].prop("represents_affine_pi"), PROP_OPEN_CONJECTURED)
        self.assertEqual(gallery["altered_seed_bbp"].prop("mahler_s_number"), PROP_OPEN_CONJECTURED)
        self.assertEqual(gallery["altered_seed_bbp"].prop("represents_affine_pi"), PROP_OPEN_CONJECTURED)
        self.assertEqual(gallery["decaying_dipole_D"].prop("irrational_limit"), PROP_ESTABLISHED_TRUE)
        self.assertEqual(gallery["decaying_dipole_D"].prop("transcendental_limit"), PROP_OPEN_CONJECTURED)
        self.assertEqual(gallery["decaying_dipole_D"].prop("represents_affine_pi"), PROP_OPEN_CONJECTURED)
        self.assertEqual(gallery["carlitz_fq_laurent"].prop("optimal_mu_le_7_11"), PROP_INAPPLICABLE)
        self.assertEqual(gallery["carlitz_fq_laurent"].prop("represents_affine_pi"), PROP_INAPPLICABLE)
        self.assertEqual(gallery["carlitz_fq_laurent"].prop("function_field_mu_le_3_at_q2"), PROP_ESTABLISHED_TRUE)
        # I37 Pass 12: `tele_star.summary` explicitly qualifies 100% window collisions by `r >= 2` (`0/1 at r = 1`).
        self.assertIn("r >= 2", gallery["tele_star"].summary)
        self.assertIn("0/1 at r = 1", gallery["tele_star"].summary)


if __name__ == "__main__":
    unittest.main()
