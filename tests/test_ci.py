# Copyright (c) 2026 Adam Feuer. All rights reserved.
# SPDX-License-Identifier: MIT
"""Guard the build/audit and offline process-check wiring, not remote execution."""
from pathlib import Path
import tomllib
import unittest

import yaml


class CIContract(unittest.TestCase):
    def setUp(self):
        self.root = Path(__file__).resolve().parents[1]
        self.workflow = yaml.load((self.root / ".github/workflows/lean_action_ci.yml").read_text(),
                                  Loader=yaml.BaseLoader)

    def test_required_jobs_and_checks(self):
        workflow = self.workflow
        self.assertEqual(set(workflow["on"]), {"push", "pull_request", "workflow_dispatch"})
        self.assertEqual(workflow["permissions"], {"contents": "read"})
        jobs = workflow["jobs"]
        self.assertEqual(jobs["build"], {
            "runs-on": "ubuntu-24.04",
            "steps": [{"uses": "actions/checkout@v7"},
                      {"uses": "leanprover/lean-action@v1"},
                      {"name": "Check formulation statements and axioms",
                       "run": "lake env lean Test.lean"}]})
        process = jobs["process"]
        self.assertNotIn("if", process)
        self.assertNotIn("continue-on-error", process)
        commands = [step["run"] for step in process["steps"] if "run" in step]
        self.assertEqual(commands, ["uv sync --locked",
                         "uv run --locked --offline python -m unittest discover -s tests -v",
                         "uv run --locked --offline python tools/check_docs.py"])
        for step in process["steps"]:
            self.assertNotIn("continue-on-error", step)
            self.assertNotIn("if", step)
        self.assertEqual(jobs["docs"]["needs"], "build")

    def test_pages_publication(self):
        workflow = self.workflow
        self.assertEqual(workflow["on"]["push"], "")
        publish = workflow["on"]["workflow_dispatch"]["inputs"]["publish_docs"]
        self.assertEqual((publish["type"], publish["default"]), ("boolean", "false"))
        docs = workflow["jobs"]["docs"]
        self.assertEqual(docs["if"].strip(), (
            "github.ref == 'refs/heads/main' && "
            "(github.event_name == 'push' || "
            "(github.event_name == 'workflow_dispatch' && inputs.publish_docs))"))
        self.assertEqual(docs["environment"], "github-pages")
        lake = tomllib.loads((self.root / "lakefile.toml").read_text())
        build = next(step for step in docs["steps"] if "DOCS_FACETS" in step.get("env", {}))
        self.assertEqual(build["env"]["NAME"], lake["name"])
        self.assertEqual(build["env"]["DOCS_FACETS"],
                         " ".join(f"{target}:docs" for target in lake["defaultTargets"]))
        upload, deploy = docs["steps"][-2:]
        self.assertEqual(upload["with"]["path"], build["env"]["HOMEPAGE"])
        self.assertTrue(upload["uses"].startswith("actions/upload-pages-artifact@"))
        self.assertTrue(deploy["uses"].startswith("actions/deploy-pages@"))

    def test_kernel_audit_job(self):
        workflow = self.workflow
        audit_input = workflow["on"]["workflow_dispatch"]["inputs"]["kernel_audit"]
        self.assertEqual((audit_input["type"], audit_input["default"]), ("boolean", "false"))
        audit = workflow["jobs"]["kernel_audit"]
        self.assertEqual(audit["needs"], "build")
        self.assertEqual(
            audit["if"].strip(),
            "github.event_name == 'workflow_dispatch' && inputs.kernel_audit",
        )
        self.assertEqual(audit["runs-on"], "ubuntu-24.04")
        run_cmds = "\n".join(step["run"] for step in audit["steps"] if "run" in step)
        self.assertIn("lake env leanexport PiDisjunctivity", run_cmds)
        self.assertIn("lake env con-leche --verified --jobs=4", run_cmds)
        self.assertIn("lake env con-ron --verified --jobs=4", run_cmds)
        self.assertIn("trap 'rm -f", run_cmds)


if __name__ == "__main__":
    unittest.main()
