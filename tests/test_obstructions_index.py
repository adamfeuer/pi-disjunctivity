# Copyright (c) 2026 Adam Feuer. All rights reserved.
# SPDX-License-Identifier: MIT
"""Deterministic offline unit tests for Multiplier 3 (`docs/obstructions-index.json` & `tools/query_obstructions.py`)."""

from __future__ import annotations

from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from tools.check_docs import check as check_docs
from tools.query_obstructions import (
    PI_BLIND_PROJECTIONS,
    filter_entries,
    find_clean_room_bbp_leak,
    find_constant_blind_leak,
    format_compact_entries,
    load_index,
    main as query_main,
    validate_obstructions_index,
)

# Independent adversarial token lists (deliberately NOT importing the production regexes, per D6).
INDEPENDENT_BBP_TOKENS = (
    "bbp",
    "actual_pi_bbp",
    "altered_seed_bbp",
    "mybbprecurrence",
    "bailey",
    "crandall",
    "plouffe",
    "4c(",
    "4 c(",
    "null_4c",
    "wall-c",
    "wall_f",
    "tele_star",
    "twist_rb",
    "twist_pow3",
    "accelshadow",
    "r_{n,k}",
    "r_{n_r, k_r}",
)

INDEPENDENT_PI_BLIND_TOKENS = INDEPENDENT_BBP_TOKENS + (
    "real.pi",
    "π",
    "piorbit",
    "realpi",
    "affinepi",
    "hexorbit",
    "hexadecimal",
    "base-16",
    "base 16",
    "16^",
    "log_16",
    "log(16",
    "omega_16",
    "sigma_16",
    "3 + k_w",
    "3 + x_w",
    "schanuel",
    "dalzell",
)


REQUIRED_BACKFILLED_IDS = frozenset(
    {
        "OBS-ROOT-CANTOR-DIOPHANTINE",
        "OBS-ROOT-CANTOR-EXPECTED-COUNT",
        "OBS-ROOT-NONLINEAR-SQUARE-NORMALITY",
        "OBS-ROOT-BLACKBOX-CONJECTURES",
        "OBS-ROOT-SPARSE-PERIODIC-ORDER",
        "OBS-ROOT-SPARSE-ZERO-COLLISION-STRENGTH",
        "OBS-MULTIRADIX-MARGINAL-CROSSBASE",
        "OBS-PADE-WRONSKIAN-PROJECTIVE-COLLAPSE",
        "OBS-MAHLER-THUE-MORSE-AUTOMATIC",
        "OBS-CARLITZ-FF-CARRYFREE-SEAL",
        "OBS-BBP-ALTERED-SEED",
        "OBS-BBP-STONEHAM-PLATEAU-COLLAPSE",
        "OBS-BBP-SERIES-PADE-CLEARING",
        "OBS-BBP-ALGEBRAIC-GAUSSIAN-NORM5",
        "OBS-BBP-C1-DYADIC-PERMITTED-SHIFTS",
        "OBS-BBP-C2-UNGUIDED-JOINT-BLOCK",
        "OBS-BBP-C3-DESERT-MIRROR-DIPOLE",
        "OBS-BBP-C4-5ADIC-GRID-TELESCOPING",
        "OBS-BBP-C5-4C-RB-TOP-OCTAVE",
        "OBS-BBP-C6-COSET-AND-POW3-TWIST",
    }
)


class ObstructionsIndexUnitTest(unittest.TestCase):
    def setUp(self) -> None:
        self.repo_root = Path(__file__).resolve().parents[1]
        self.index_path = self.repo_root / "docs/obstructions-index.json"

    def test_live_obstructions_index_validates_cleanly(self) -> None:
        errors = validate_obstructions_index(self.repo_root)
        self.assertEqual(errors, [])
        payload = load_index(self.index_path)
        entries = payload["entries"]
        seen_ids = [e["id"] for e in entries]
        self.assertEqual(len(seen_ids), len(set(seen_ids)))
        self.assertGreaterEqual(len(entries), len(REQUIRED_BACKFILLED_IDS))
        self.assertTrue(REQUIRED_BACKFILLED_IDS.issubset(set(seen_ids)))
        bases = {e["basis"] for e in entries}
        self.assertTrue({"root", "bbp", "pade", "multiradix", "mahler", "carlitz"}.issubset(bases))

    def test_clean_room_and_pi_blind_modes_are_under_40_lines_and_leak_free(self) -> None:
        # 1. `--exclude-basis bbp` (pi-aware clean-room mode)
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = query_main(["--root", str(self.repo_root), "--exclude-basis", "bbp"])
        self.assertEqual(rc, 0)
        output = buf.getvalue().strip("\n")
        self.assertLess(len(output.splitlines()), 40)
        lower_out = output.lower()
        for tok in INDEPENDENT_BBP_TOKENS:
            self.assertNotIn(tok, lower_out, f"BBP token {tok!r} leaked in --exclude-basis bbp output")

        jbuf = io.StringIO()
        with redirect_stdout(jbuf):
            rc_j = query_main(["--root", str(self.repo_root), "--exclude-basis", "bbp", "--json"])
        self.assertEqual(rc_j, 0)
        jtext = jbuf.getvalue()
        for tok in INDEPENDENT_BBP_TOKENS:
            self.assertNotIn(tok, jtext.lower(), f"BBP token {tok!r} leaked in --exclude-basis bbp JSON")
        jdata = json.loads(jtext)
        self.assertTrue(jdata["excluded_frame_redacted"])
        self.assertFalse(jdata["constant_blind_mode"])

        # 2. `--pi-blind` (Multiplier 4 constant-blind operation-first mode)
        cb_buf = io.StringIO()
        with redirect_stdout(cb_buf):
            rc_cb = query_main(["--root", str(self.repo_root), "--pi-blind"])
        self.assertEqual(rc_cb, 0)
        cb_out = cb_buf.getvalue().strip("\n")
        self.assertLess(len(cb_out.splitlines()), 40)
        cb_low = cb_out.lower()
        for tok in INDEPENDENT_PI_BLIND_TOKENS:
            self.assertNotIn(tok, cb_low, f"Token {tok!r} leaked in --pi-blind output")
        # Also verify standalone word `pi` does not appear anywhere in `--pi-blind` output or JSON
        words = [w.strip(".,:;()[]{}\"'`") for w in cb_low.split()]
        self.assertNotIn("pi", words)
        self.assertNotIn("hex", words)

        cb_jbuf = io.StringIO()
        with redirect_stdout(cb_jbuf):
            rc_cbj = query_main(["--root", str(self.repo_root), "--pi-blind", "--json"])
        self.assertEqual(rc_cbj, 0)
        cb_jtext = cb_jbuf.getvalue()
        for tok in INDEPENDENT_PI_BLIND_TOKENS:
            self.assertNotIn(tok, cb_jtext.lower())
        cb_jwords = [w.strip(".,:;()[]{}\"'`") for w in cb_jtext.lower().split()]
        self.assertNotIn("pi", cb_jwords)

    def test_basis_keyword_and_max_line_truncation(self) -> None:
        payload = load_index(self.index_path)
        entries = payload["entries"]
        c5 = filter_entries(entries, include_bases={"bbp"}, keywords=["4C", "R_B"])
        self.assertEqual(len(c5), 1)
        self.assertEqual(c5[0]["id"], "OBS-BBP-C5-4C-RB-TOP-OCTAVE")

        truncated = format_compact_entries(
            entries, total_available=len(entries), clean_room_no_bbp=False, max_lines=10
        )
        self.assertLessEqual(len(truncated.splitlines()), 10)
        self.assertIn("more matched entries omitted", truncated)

        proc = subprocess.run(
            [sys.executable, "tools/query_obstructions.py", "--validate"],
            cwd=self.repo_root,
            capture_output=True,
            text=True,
            check=True,
        )
        self.assertIn("Obstructions index OK", proc.stdout)

    def test_negative_schema_nonstring_linebreak_anchorless_and_embedded_bbp_leak(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            root = Path(tmpdir)
            (root / "docs").mkdir()
            (root / "docs/session-prompts.md").write_text(
                "# Prompts\n\n## Current prompt: M4\n", encoding="utf-8"
            )
            (root / "README.md").write_text(
                "Active: <!-- current-prompt --> [Prompt](docs/session-prompts.md#current-prompt-m4)\n",
                encoding="utf-8",
            )
            (root / "docs/proof-attempt-session-prompt.md").write_text(
                "Active: <!-- current-prompt --> [Prompt](session-prompts.md#current-prompt-m4)\n",
                encoding="utf-8",
            )
            (root / "docs/owner.md").write_text("# Owner\n\n## Valid Section\n", encoding="utf-8")

            bad_index = {
                "schema_version": 1,
                "entries": [
                    # 1. Underscore-embedded `actual_pi_bbp` + `4C(n),` + anchorless source (D6 & I5)
                    {
                        "id": "OBS-ROOT-LEAK",
                        "basis": "root",
                        "mechanism": "Mentions actual_pi_bbp and 4C(n), inside a root entry.",
                        "killed_by": "Countermodel.",
                        "missing_invariant": "Missing.",
                        "source": "docs/owner.md (Cycle 1)",
                        "reopening_trigger": "Reopen.",
                    },
                    # 2. Non-string integer field must NOT raise TypeError (I5)
                    {
                        "id": "OBS-BBP-BADTYPE",
                        "basis": "bbp",
                        "mechanism": 12345,
                        "killed_by": "Countermodel.",
                        "missing_invariant": "Missing.",
                        "source": "docs/owner.md#valid-section (Cycle 1)",
                        "reopening_trigger": "Reopen.",
                    },
                    # 3. Unicode line separator \u2028 rejected (I5)
                    {
                        "id": "OBS-BBP-LINESEP",
                        "basis": "bbp",
                        "mechanism": "Line1\u2028Line2",
                        "killed_by": "Countermodel.",
                        "missing_invariant": "Missing.",
                        "source": "docs/owner.md#valid-section (Cycle 1)",
                        "reopening_trigger": "Reopen.",
                    },
                ],
            }
            (root / "docs/obstructions-index.json").write_text(
                json.dumps(bad_index), encoding="utf-8"
            )
            errs = validate_obstructions_index(root)
            self.assertTrue(any("BBP-framing token" in e for e in errs), errs)
            self.assertTrue(any("expected '<path.md>#<anchor>" in e for e in errs), errs)
            self.assertTrue(any("expected non-empty string" in e for e in errs), errs)
            self.assertTrue(any("without line separators" in e for e in errs), errs)

            doc_errs = check_docs(
                root,
                [
                    Path("README.md"),
                    Path("docs/proof-attempt-session-prompt.md"),
                    Path("docs/session-prompts.md"),
                    Path("docs/owner.md"),
                ],
            )
            self.assertTrue(any("BBP-framing token" in e for e in doc_errs))

    def test_d6_d7_isolated_single_token_leak_detection_and_scope_qualifications(self) -> None:
        # D6: Test EACH adversarial frame token in complete isolation on both guards
        isolated_bbp_samples = (
            "actual_pi_bbp",
            "myBBPRecurrence",
            "4C",
            "4 C",
            "4C(n),",
            "4 C(n)",
            "D - 4C",
            "R_B",
            "R_{B}",
            "R_B = 4C + lambda * (A - C)",
            "twist_RB",
            "twist_pow3",
            "tele_star",
            "A_*",
            "A_{*}",
            "wall_F",
            "R_{N,k}",
            "R_{N_r, k_r}",
        )
        for sample in isolated_bbp_samples:
            self.assertIsNotNone(
                find_clean_room_bbp_leak(f"Isolated frame mention {sample} here."),
                f"BBP guard missed isolated token {sample!r}",
            )
            self.assertIsNotNone(
                find_constant_blind_leak(f"Isolated frame mention {sample} here."),
                f"Constant-blind guard missed shared frame token {sample!r}",
            )

        # D6 & I15: Test EACH constant / camelCase / acronym-prefixed / spaced-power identifier in isolation
        isolated_constant_samples = (
            "PiOrbit",
            "piOrbit",
            "RealPi",
            "AffinePi",
            "CASPiOrbit",
            "Hpi",
            "Real.pi",
            "HexOrbit",
            "CASHexOrbit",
            "ratHexNearCollision",
            "base-16",
            "16 ^ n",
            "16**n",
            "16 ** n",
            "3 + K_w",
        )
        for sample in isolated_constant_samples:
            self.assertIsNotNone(
                find_constant_blind_leak(f"Isolated constant mention {sample} here."),
                f"Constant-blind guard missed isolated token {sample!r}",
            )

        # Ensure ordinary English words containing "pi" are NOT falsely flagged
        for safe_word in ("Typical", "Empirical", "Coprime", "Piecewise", "Pinning", "rapid", "topic"):
            self.assertIsNone(find_constant_blind_leak(safe_word), safe_word)

        # D6: Verify `validate_obstructions_index` checks retained `id` on constant-blind projections
        with tempfile.TemporaryDirectory() as tmpdir:
            root = Path(tmpdir)
            (root / "docs").mkdir()
            (root / "docs/owner.md").write_text("# Owner\n\n## Sec\n", encoding="utf-8")
            # Temporarily inject a clean projection keyed by a leaking ID `OBS-ROOT-PI-ID`
            PI_BLIND_PROJECTIONS["OBS-ROOT-PI-ID"] = {
                "mechanism": "Clean mechanism.",
                "killed_by": "Clean countermodel.",
                "missing_invariant": "Clean invariant.",
                "reopening_trigger": "Clean trigger.",
            }
            try:
                (root / "docs/obstructions-index.json").write_text(
                    json.dumps(
                        {
                            "schema_version": 1,
                            "entries": [
                                {
                                    "id": "OBS-ROOT-PI-ID",
                                    "basis": "root",
                                    "mechanism": "Clean mechanism.",
                                    "killed_by": "Clean countermodel.",
                                    "missing_invariant": "Clean invariant.",
                                    "source": "docs/owner.md#sec (Cycle 1)",
                                    "reopening_trigger": "Clean trigger.",
                                }
                            ],
                        }
                    ),
                    encoding="utf-8",
                )
                errs = validate_obstructions_index(root)
                self.assertTrue(
                    any("OBS-ROOT-PI-ID.pi_blind[id]" in e for e in errs),
                    errs,
                )
            finally:
                PI_BLIND_PROJECTIONS.pop("OBS-ROOT-PI-ID", None)

        # D7: Verify exact mathematical qualifications in live index and projections
        payload = load_index(self.index_path)
        by_id = {e["id"]: e for e in payload["entries"]}
        self.assertIn(
            "zero-density anchors (sum_{s <= r} d_s / N_r -> 0)",
            by_id["OBS-ROOT-SPARSE-ZERO-COLLISION-STRENGTH"]["killed_by"],
        )
        self.assertIn(
            "zero-density anchors (sum_{s <= r} d_s / N_r -> 0)",
            PI_BLIND_PROJECTIONS["OBS-ROOT-SPARSE-ZERO-COLLISION-STRENGTH"]["killed_by"],
        )
        self.assertIn(
            "7.103206 < 7.11",
            by_id["OBS-ROOT-CANTOR-EXPECTED-COUNT"]["killed_by"],
        )
        self.assertIn(
            "7.103206 < 7.11",
            by_id["OBS-MAHLER-THUE-MORSE-AUTOMATIC"]["mechanism"],
        )
        self.assertIn(
            "binom(max(0, d_r - ceil(log_16(H_r)) + 1), 2) = Omega(L_r^(3/2))",
            by_id["OBS-ROOT-SPARSE-ZERO-COLLISION-STRENGTH"]["killed_by"],
        )
        self.assertNotIn("Theta(L_r^(3/2))", by_id["OBS-ROOT-SPARSE-ZERO-COLLISION-STRENGTH"]["killed_by"])
        self.assertIn(
            "binom(max(0, d_r - ceil(log_b(H_r)) + 1), 2) = Omega(L_r^(3/2))",
            PI_BLIND_PROJECTIONS["OBS-ROOT-SPARSE-ZERO-COLLISION-STRENGTH"]["killed_by"],
        )
        self.assertIn(
            "10k^2 + k + 1 <= n < 10(k+1)^2 for all k >= 1",
            by_id["OBS-BBP-C3-DESERT-MIRROR-DIPOLE"]["killed_by"],
        )
        # D21: Explicit dimension hypothesis on second set B
        self.assertIn(
            "dim_H(B) > 1 - log_16(15)",
            by_id["OBS-MULTIRADIX-MARGINAL-CROSSBASE"]["killed_by"],
        )
        self.assertIn(
            "dim_H(B) > 1 - dim_H(K_w)",
            PI_BLIND_PROJECTIONS["OBS-MULTIRADIX-MARGINAL-CROSSBASE"]["killed_by"],
        )
        # Q9: Distinct construction attributions for beta = T^(-1) + alpha^2 vs binary Tribonacci
        self.assertIn(
            "beta = T^(-1) + alpha^2 achieves bounded CF deg a_k <= 2 (mu = 2)",
            by_id["OBS-CARLITZ-FF-CARRYFREE-SEAL"]["killed_by"],
        )
        self.assertIn(
            "beta = T^(-1) + alpha^2 achieves bounded CF deg a_k <= 2 (mu = 2)",
            PI_BLIND_PROJECTIONS["OBS-CARLITZ-FF-CARRYFREE-SEAL"]["killed_by"],
        )
        self.assertIn(
            "binary Tribonacci coding (0 -> 01, 1 -> 02, 2 -> 0 with 2 mapped to 0) has mu ~= 2.217 < 3 and exact subword complexity p(m) = 2m - 1 for m >= 2 (p(1) = 2)",
            PI_BLIND_PROJECTIONS["OBS-CARLITZ-FF-CARRYFREE-SEAL"]["killed_by"],
        )
        # I37 Pass 12: `OBS-BBP-C4-5ADIC-GRID-TELESCOPING` qualifies 100% window collisions by `r >= 2 (0/1 at r = 1)`.
        self.assertIn(
            "for all anchors r >= 2 (0/1 at r = 1)",
            by_id["OBS-BBP-C4-5ADIC-GRID-TELESCOPING"]["killed_by"],
        )

        # I38 & I39 Pass 12/13: `_validate_raw_pi_blind_projection` (shared by `validate_obstructions_index`
        # and `project_pi_blind_entry`) enforces the exact 4-key raw projection schema and single-line
        # non-empty strings, while `format_compact_entries` independently validates its 7 rendered single-line fields!
        orig_i38 = dict(PI_BLIND_PROJECTIONS["OBS-ROOT-CANTOR-DIOPHANTINE"])
        try:
            PI_BLIND_PROJECTIONS["OBS-ROOT-CANTOR-DIOPHANTINE"] = {
                **orig_i38,
                "mechanism": "First line of projection.\nSecond line breaking compact count.",
            }
            errs_i38 = validate_obstructions_index(self.repo_root)
            self.assertTrue(
                any(
                    "OBS-ROOT-CANTOR-DIOPHANTINE.pi_blind[mechanism]: must be single-line text" in e
                    for e in errs_i38
                ),
                errs_i38,
            )
            with self.assertRaises(ValueError):
                filter_entries(payload["entries"], pi_blind=True)

            # Extra raw projection key is rejected by BOTH `validate_obstructions_index` and `filter_entries(..., pi_blind=True)`!
            PI_BLIND_PROJECTIONS["OBS-ROOT-CANTOR-DIOPHANTINE"] = {
                **orig_i38,
                "unexpected_extra_key": "Extra field.",
            }
            errs_i39 = validate_obstructions_index(self.repo_root)
            self.assertTrue(
                any("OBS-ROOT-CANTOR-DIOPHANTINE.pi_blind: projection keys must match" in e for e in errs_i39),
                errs_i39,
            )
            with self.assertRaises(ValueError):
                filter_entries(payload["entries"], pi_blind=True)
        finally:
            PI_BLIND_PROJECTIONS["OBS-ROOT-CANTOR-DIOPHANTINE"] = orig_i38

        # Direct compact-renderer call with a pre-built multiline entry dict also raises `ValueError`!
        valid_pi_blind = filter_entries(payload["entries"], pi_blind=True)
        bad_render_entry = {**valid_pi_blind[0], "mechanism": "Line 1\nLine 2"}
        with self.assertRaises(ValueError):
            format_compact_entries([bad_render_entry], total_available=1, pi_blind=True)

        # I20: Unescaped field guard in `--pi-blind --json` catches literal Unicode `π` (`\u03c0`)
        # even though `json.dumps` ASCII-escapes it to `\u03c0`!
        orig_proj = dict(PI_BLIND_PROJECTIONS["OBS-ROOT-CANTOR-DIOPHANTINE"])
        try:
            PI_BLIND_PROJECTIONS["OBS-ROOT-CANTOR-DIOPHANTINE"] = {
                **orig_proj,
                "mechanism": "Leaked Unicode symbol \u03c0 inside projection.",
            }
            with self.assertRaises(AssertionError):
                with redirect_stdout(io.StringIO()):
                    query_main(["--root", str(self.repo_root), "--pi-blind", "--json"])
        finally:
            PI_BLIND_PROJECTIONS["OBS-ROOT-CANTOR-DIOPHANTINE"] = orig_proj


if __name__ == "__main__":
    unittest.main()
