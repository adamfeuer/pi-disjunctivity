# Copyright (c) 2026 Adam Feuer. All rights reserved.
# SPDX-License-Identifier: MIT
"""Unit tests for public documentation, MathJax, and boundary checking."""
from pathlib import Path
import tempfile
import unittest

from tools.check_docs import check, parse


class PublicModeCheckDocsTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        (self.root / "docs" / "formulation").mkdir(parents=True)
        self.write("README.md", "# Project\n\nSee [Formulation](docs/formulation/problem-formulation.md#overview).\n")
        self.write("docs/formulation/problem-formulation.md", "# Problem\n\n## Overview\n\nText.\n")
        self.write("PiDisjunctivity.lean", "import PiDisjunctivity.Definitions\n")

    def write(self, rel, text):
        p = self.root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")

    def md_files(self):
        return [p.relative_to(self.root) for p in self.root.rglob("*.md")]

    def test_clean_public_tree_passes_without_current_prompt_marker(self):
        self.assertEqual(check(self.root, self.md_files(), mode="public"), [])

    def test_public_mode_rejects_private_paths_on_disk(self):
        for rel in ("docs/private/notes.md", "GEMINI.md", ".agents/skills/a/SKILL.md",
                    ".codex/config.toml", "PiDisjunctivity/Private/Draft.lean",
                    "tools/private/x.py", "tests/private/test_x.py",
                    "vendor/pkg/LICENSE", "site/README.md", "docs/.obsidian/app.json"):
            with self.subTest(rel=rel):
                temp = tempfile.TemporaryDirectory()
                self.addCleanup(temp.cleanup)
                root = Path(temp.name)
                (root / "README.md").write_text("# Clean\n", encoding="utf-8")
                bad = root / rel
                bad.parent.mkdir(parents=True, exist_ok=True)
                bad.write_text("private\n", encoding="utf-8")
                errors = check(root, [Path("README.md")], mode="public")
                self.assertTrue(any("Private path present" in e for e in errors), errors)

    def test_public_mode_rejects_private_lean_import(self):
        self.write("PiDisjunctivity.lean", "import PiDisjunctivity.Private.Scratch\n")
        errors = check(self.root, self.md_files(), mode="public")
        self.assertTrue(any("PiDisjunctivity.Private" in e for e in errors), errors)

    def test_public_mode_rejects_private_targets_in_lakefile(self):
        for snippet in (
            '[[lean_lib]]\nname = "Ext"\nsrcDir = "vendor/pkg/lean"\n',
            '[[lean_lib]]\nname = "Research"\nglobs = ["PiDisjunctivity.Private.+*"]\n',
        ):
            with self.subTest(snippet=snippet):
                self.write("lakefile.toml", snippet)
                errors = check(self.root, self.md_files(), mode="public")
                self.assertTrue(
                    any("lakefile.toml:" in e and "private or vendored path" in e for e in errors),
                    errors,
                )

    def test_public_mode_rejects_missing_target_anchor_and_operatorname(self):
        self.write("docs/formulation/bad.md",
                   "[Missing](gone.md) [Bad](problem-formulation.md#absent)\n\n"
                   "Disallowed: $\\operatorname{fract}(x)$\n")
        errors = check(self.root, self.md_files(), mode="public")
        self.assertTrue(any("missing target" in e for e in errors), errors)
        self.assertTrue(any("missing anchor" in e for e in errors), errors)
        self.assertTrue(any("\\operatorname" in e for e in errors), errors)

    def test_public_mode_rejects_current_prompt_marker(self):
        self.write("README.md",
                   "Use <!-- current-prompt --> [Formulation](docs/formulation/problem-formulation.md#overview)\n")
        errors = check(self.root, self.md_files(), mode="public")
        self.assertTrue(any("unexpected current-prompt marker" in e for e in errors), errors)

    def test_fences_reference_links_encoded_paths_and_heading_ids(self):
        self.write("docs/target.md", "# Title\n\n## `API` & types\n\n## `API` & types\n")
        self.write("docs/a (b).md", "# Space\n")
        self.write("docs/history.md",
                   "[One][ref] [Space](a%20(b).md#space)\n\n"
                   "[ref]: target.md#api--types-1\n\n"
                   "```md\n[not a link](absent.md)\n```\n\n"
                   "Allowed in code: `\\operatorname{den}`\n")
        self.assertEqual(check(self.root, self.md_files(), mode="public"), [])
        self.assertIn("api--types-1", parse((self.root / "docs/target.md").read_text())[0])


if __name__ == "__main__":
    unittest.main()
