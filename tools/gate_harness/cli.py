# Copyright (c) 2026 Adam Feuer. All rights reserved.
# SPDX-License-Identifier: MIT
"""Command-line runner for pre-Lean Gate 0 / Gate 1 countermodel falsification probes.

Note on `--script` trust boundary: `--script` imports and executes a user-supplied
local Python probe inside the caller's environment (intended for trusted local scratch
probes under `/tmp`). For subprocess-isolated execution with hard timeouts, use
`tools.evo_search.evaluate_script_candidate_isolated`.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
import types
from typing import Any, Sequence

_REPO_ROOT = Path(__file__).resolve().parents[2]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from tools.gate_harness.models import (
    CONCLUSION_MULTISHIFT_M4095_DELTA_1_18,
    CONCLUSION_UNIFORM_SINGLE_ANCHOR,
    CONCLUSION_UNIVERSAL_VISITATION,
    DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS,
    PROP_ESTABLISHED_FALSE,
    PROP_ESTABLISHED_TRUE,
    PROP_INAPPLICABLE,
    CountermodelSpec,
    bbp_partial_sum_rat,
    build_model_gallery,
    evaluate_approximant_family_gate1,
    evaluate_gate0_predicate,
    evaluate_padic_shadow_profile,
    fract_rat,
    prop_and,
    top_octave_1_5_mod8_pole_survival,
)
from tools.gate_harness.oracles import (
    FINITE_EVIDENCE_CAVEAT,
    _validate_affine_target,
    format_exact_int,
    format_exact_rational,
    parse_exact_int,
    parse_exact_rational,
    sanitize_large_ints,
)

BUILTIN_PROBES = (
    "list-models",
    "gate0-top-octave-poles",
    "gate0-diophantine-mu2",
    "gate0-multishift-delta17",
    "gate1-approximant-dispersion",
    "gate1-padic-profile",
)


def _pred_top_octave(spec: CountermodelSpec) -> str:
    if spec.forcing_fn is None:
        return PROP_INAPPLICABLE
    return (
        PROP_ESTABLISHED_TRUE
        if top_octave_1_5_mod8_pole_survival(spec.forcing_fn, n=78)
        else PROP_ESTABLISHED_FALSE
    )


def _pred_diophantine_mu2_and_normality(spec: CountermodelSpec) -> str:
    """Four-valued conjunction of transcendence + optimal mu = 2 + cross-base/square normality (`D11`, `I6`).

    Tests the exact `mu_equals_2` property advertised by `gate0-diophantine-mu2` (rather
    than the weaker `optimal_mu_le_7_11` bound): evaluates to `established_true` on
    `cantor_typical_existence` and `open_conjectured` on `Real.pi`.
    """
    return prop_and(
        spec.prop("transcendental_limit"),
        spec.prop("mu_equals_2"),
        spec.prop("normal_non_pow2_bases"),
        spec.prop("square_normal_base16"),
    )


def _pred_multishift_shift3_hits_interior(spec: CountermodelSpec) -> str:
    """Test whether M_u = 4095 shift-3 operator S_{n+3} - S_n visits (1/18, 17/18) on 15 <= n <= 42."""
    if spec.forcing_fn is None or not spec.prop_true("rational_seed_y0_zero"):
        return PROP_INAPPLICABLE
    lo, hi = Fraction(1, 18), Fraction(17, 18)
    for n in range(15, 43):
        s_n = bbp_partial_sum_rat(spec.forcing_fn, n)
        s_n3 = bbp_partial_sum_rat(spec.forcing_fn, n + 3)
        val = fract_rat(s_n3 - s_n)
        if lo < val < hi:
            return PROP_ESTABLISHED_TRUE
    return PROP_ESTABLISHED_FALSE


def load_module_from_source_bytes(script_path: Path, module_name: str = "gate_candidate_probe") -> tuple[Any, str]:
    """Compile and execute `script_path` directly from its hashed byte buffer (`Q7`).

    Bypasses `importlib` `__pycache__/*.pyc` timestamp/size caching so rapid same-length
    script edits never execute cached bytecode under a new source SHA-256.
    """
    if not script_path.is_file():
        raise FileNotFoundError(f"Candidate script not found: {script_path}")
    raw_bytes = script_path.read_bytes()
    sha256_hex = hashlib.sha256(raw_bytes).hexdigest()
    resolved = str(script_path.resolve())
    # D17: `dont_inherit=True` ensures `cli.py`'s own `from __future__ import annotations`
    # is NOT leaked into candidate scripts, matching isolated worker compilation identically.
    code_obj = compile(raw_bytes, resolved, "exec", dont_inherit=True)
    module = types.ModuleType(module_name)
    module.__file__ = resolved
    exec(code_obj, module.__dict__)
    return module, sha256_hex


def format_markdown_receipt(report: dict[str, Any]) -> str:
    """Render a compact Markdown Gate 0 / Gate 1 receipt suitable for cycle logs."""
    lines: list[str] = []
    kind = report.get("gate")
    if kind == "Gallery":
        lines.append("## Gate 0 / Gate 1 Countermodel Gallery")
        lines.append("")
        lines.append("| Model ID | Gate 0 Class | Scope | Kind | Summary |")
        lines.append("| --- | --- | --- | --- | --- |")
        for item in report["models"]:
            lines.append(
                f"| `{item['model_id']}` | `{item['gate0_class']}` | `{item['basis_scope']}` | "
                f"`{item['construction_kind']}` | {item['summary']} |"
            )
        return "\n".join(lines)

    if kind == "Gate 0":
        lines.append(f"## Gate 0 Falsification Receipt — `{report['predicate_name']}`")
        lines.append("")
        if "candidate_script" in report:
            cs = report["candidate_script"]
            lines.append(f"- **Candidate script:** `{cs['path']}` (SHA-256 `{cs['sha256']}`)")
        if report.get("predicate_params") is not None:
            lines.append(f"- **Predicate parameters:** `{json.dumps(report['predicate_params'], sort_keys=True)}`")
        lines.append(f"- **Target conclusion tested:** `{report['target_conclusion']}`")
        if report.get("conclusion_params") is not None:
            lines.append(f"- **Conclusion contract parameters:** `{json.dumps(report['conclusion_params'], sort_keys=True)}`")
        if report.get("single_anchor_geometry") is not None:
            lines.append(f"- **Single-anchor collision geometry:** `{json.dumps(report['single_anchor_geometry'], sort_keys=True)}`")
        lines.append(f"- **Verdict:** `{report['verdict']}` (`survives_gate0 = {report['survives_gate0']}`)")
        lines.append(
            f"- **Target (`{report['target_model_id']}`) premise / conclusion status:** "
            f"`{report['target_status']}` / `{report.get('target_conclusion_status', 'unknown')}`"
        )
        lines.append(
            f"- **Target-domain counterexamples (premise true, conclusion false):** "
            f"{', '.join(f'`{m}`' for m in report['triggered_target_counterexamples']) or 'none'}"
        )
        lines.append(
            f"- **Frame-specific countermodels (premise true, conclusion false):** "
            f"{', '.join(f'`{m}`' for m in report['triggered_frame_countermodels']) or 'none'}"
        )
        lines.append(
            f"- **Supporting models (premise true, conclusion true):** "
            f"{', '.join(f'`{m}`' for m in report.get('supporting_conclusion_models', ())) or 'none'}"
        )
        lines.append(
            f"- **Unresolved-conclusion models (scrutiny, not auto-rejected):** "
            f"{', '.join(f'`{m}`' for m in report.get('unresolved_conclusion_models', ())) or 'none'}"
        )
        lines.append(
            f"- **Inapplicable-conclusion models (scrutiny, not auto-rejected):** "
            f"{', '.join(f'`{m}`' for m in report.get('inapplicable_conclusion_models', ())) or 'none'}"
        )
        lines.append(
            f"- **Cross-domain analogues (scrutiny warning only):** "
            f"{', '.join(f'`{m}`' for m in report['triggered_cross_domain_analogues']) or 'none'}"
        )
        lines.append(f"- **Scope note:** {FINITE_EVIDENCE_CAVEAT}")
        return "\n".join(lines)

    if kind == "Gate 1" and "families" in report:
        lines.append("## Gate 1 Approximant Scale & Dispersion Receipt")
        lines.append("")
        if "candidate_script" in report:
            cs = report["candidate_script"]
            lines.append(f"- **Candidate script:** `{cs['path']}` (SHA-256 `{cs['sha256']}`)")
        h_disp = format_exact_int(16 ** parse_exact_int(report["word_depth"]))
        lines.append(
            f"- **Parameters:** scales `{report['scales']}`, `eta = {report['eta']}`, "
            f"`word_depth = {report['word_depth']}` (`H = {h_disp}`)"
        )
        lines.append("")
        lines.append(
            "| Family | Gate 0 Class | Nonzero Adj. Wronskians | Scan Truncated | Max Occupied Cells | Empirical Window Slack `Delta` | Last Scale `(L, ord_16, near_coll)` |"
        )
        lines.append("| --- | --- | --- | --- | --- | --- | --- |")
        for fam in report["families"]:
            last = fam["scale_diagnostics"][-1]
            w_disp = (
                "n/a"
                if fam["all_adjacent_wronskians_nonzero"] is None
                else fam["all_adjacent_wronskians_nonzero"]
            )
            delta_disp = (
                "n/a"
                if fam["empirical_window_growth_slack_delta"] is None
                else fam["empirical_window_growth_slack_delta"]
            )
            lines.append(
                f"| `{fam['family_name']}` | `{fam['gate0_class']}` | "
                f"`{w_disp}` | "
                f"`{fam['any_horizon_scan_truncated']}` | "
                f"`{fam['max_occupied_cells']}/{last['resolution_H']}` | "
                f"`{delta_disp}` | "
                f"`({last['usable_window_length_L']}, {last['ord_q_odd_16']}, {last['rat_hex_near_collisions']})` |"
            )
        lines.append("")
        lines.append(f"- **Scope note:** {FINITE_EVIDENCE_CAVEAT}")
        return "\n".join(lines)

    if kind == "Gate 1" and report.get("probe") == "gate1-padic-profile":
        lines.append("## Gate 1 5-Adic Accelerated-Shadow Profile Receipt")
        lines.append("")
        lines.append("| Anchor `r` (`N_r`, `L_r`) | Model | Gate 0 Class | `v_5(R_{N,k})` | Occupied `16`-Cells | Near Collisions / Pairs |")
        lines.append("| --- | --- | --- | --- | --- | --- |")
        for row in report["rows"]:
            lines.append(
                f"| `{row['anchor_r']}` (`{row['N_r']}`, `{row['L_r']}`) | `{row['model_id']}` | "
                f"`{row['gate0_class']}` | `{row['v5_shadow']}` | `{row['occupied_16_cells']}/16` | "
                f"`{row['near_collisions']}/{row['total_pairs']}` |"
            )
        lines.append("")
        lines.append(f"- **Scope note:** {FINITE_EVIDENCE_CAVEAT}")
        return "\n".join(lines)

    return "```json\n" + json.dumps(report, indent=2) + "\n```"


def run_probe(
    *,
    probe: str | None = None,
    script_path: Path | None = None,
    scales: Sequence[int] | None = None,
    eta: Fraction = Fraction(1, 64),
    word_depth: int = 1,
    basis_scope: str = "all",
    prefer_gp: bool = True,
) -> dict[str, Any]:
    """Execute a built-in or custom script Gate 0 / Gate 1 probe and return its JSON dict."""
    gallery = build_model_gallery()

    if script_path is not None:
        eff_scales = tuple(scales) if scales is not None else (1, 2, 3, 4)
        mod, script_sha = load_module_from_source_bytes(script_path)
        script_meta = {
            "path": str(script_path),
            "resolved_path": str(script_path.resolve()),
            "sha256": script_sha,
        }
        name = getattr(mod, "PROBE_NAME", script_path.stem)
        if hasattr(mod, "gate0_predicate"):
            target_id = getattr(mod, "TARGET_MODEL_ID", "actual_pi_bbp")
            scope = getattr(mod, "CANDIDATE_BASIS_SCOPE", basis_scope)
            conclusion = getattr(mod, "TARGET_CONCLUSION", CONCLUSION_UNIVERSAL_VISITATION)
            c_params = getattr(mod, "CONCLUSION_PARAMS", None)
            p_params = getattr(mod, "PREDICATE_PARAMS", None)
            rep = evaluate_gate0_predicate(
                name,
                mod.gate0_predicate,
                predicate_params=p_params,
                target_conclusion=conclusion,
                conclusion_params=c_params,
                target_model_id=target_id,
                candidate_basis_scope=scope,
                gallery=gallery,
            )
            rep["candidate_script"] = script_meta
            return rep
        has_g1 = hasattr(mod, "gate1_pair")
        has_cp = hasattr(mod, "candidate_pair")
        if has_g1 or has_cp:
            if has_g1 and has_cp and (mod.gate1_pair is not mod.candidate_pair):
                raise ValueError(
                    f"Ambiguous script interface in {script_path}: define `gate1_pair(n)` "
                    "or `candidate_pair(n)` (or alias them to the same function), not two distinct callables"
                )
            pair_callable = mod.gate1_pair if has_g1 else mod.candidate_pair
            target_r, target_s = _validate_affine_target(
                getattr(mod, "TARGET_R", 1),
                getattr(mod, "TARGET_S", 0),
            )
            fam = evaluate_approximant_family_gate1(
                name,
                pair_callable,
                eff_scales,
                target_r=target_r,
                target_s=target_s,
                eta=eta,
                word_depth=word_depth,
                prefer_gp=prefer_gp,
            )
            fam["gate0_class"] = "candidate_script"
            return sanitize_large_ints(
                {
                    "gate": "Gate 1",
                    "candidate_script": script_meta,
                    "scales": list(eff_scales),
                    "eta": format_exact_rational(eta),
                    "word_depth": word_depth,
                    "families": [fam],
                }
            )
        raise ValueError(
            f"Custom script {script_path} must define `gate0_predicate(spec)`, `gate1_pair(scale_n)`, or `candidate_pair(scale_n)`"
        )

    if probe == "list-models":
        return {
            "gate": "Gallery",
            "models": [
                {
                    "model_id": s.model_id,
                    "gate0_class": s.gate0_class,
                    "basis_scope": s.basis_scope,
                    "construction_kind": s.construction_kind,
                    "summary": s.summary,
                    "applicability_notes": s.applicability_notes,
                }
                for s in gallery.values()
            ],
        }

    if probe == "gate0-top-octave-poles":
        return evaluate_gate0_predicate(
            "top_octave_1_5_mod8_pole_survival",
            _pred_top_octave,
            predicate_params={
                "anchor_n": 78,
                "shadow_order_k": 39,
                "pole_octave_interval": "(315, 629]",
                "residue_classes_mod_8": [1, 5],
                "min_prime_survival_ratio": "9/10",
            },
            target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
            conclusion_params=dict(DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS),
            target_model_id="actual_pi_bbp",
            candidate_basis_scope="bbp",
            gallery=gallery,
        )

    if probe == "gate0-diophantine-mu2":
        return evaluate_gate0_predicate(
            "diophantine_mu2_and_non_pow2_normality_only",
            _pred_diophantine_mu2_and_normality,
            predicate_params={
                "conjuncts": [
                    "transcendental_limit",
                    "mu_equals_2",
                    "normal_non_pow2_bases",
                    "square_normal_base16",
                ]
            },
            target_conclusion=CONCLUSION_UNIVERSAL_VISITATION,
            target_model_id="actual_pi_bbp",
            candidate_basis_scope="all",
            gallery=gallery,
        )

    if probe == "gate0-multishift-delta17":
        return evaluate_gate0_predicate(
            "multishift_M4095_visits_1_18_to_17_18",
            _pred_multishift_shift3_hits_interior,
            predicate_params={
                "operator_M_u": 4095,
                "shift_span": 3,
                "target_open_interval": "(1/18, 17/18)",
                "existential_scan_n_min": 15,
                "existential_scan_n_max": 42,
            },
            target_conclusion=CONCLUSION_MULTISHIFT_M4095_DELTA_1_18,
            target_model_id="actual_pi_bbp",
            candidate_basis_scope="bbp",
            gallery=gallery,
        )

    if probe == "gate1-approximant-dispersion":
        eff_scales = tuple(scales) if scales is not None else (1, 2, 3, 4)
        selected_ids = [
            "dalzell_lucas_pi",
            "actual_pi_bbp",
            "collapsing_wronskian_impostor",
            "rational_sparse_block",
        ]
        families = []
        for mid in selected_ids:
            spec = gallery[mid]
            assert spec.approximant_pair_fn is not None
            res = evaluate_approximant_family_gate1(
                mid,
                spec.approximant_pair_fn,
                eff_scales,
                eta=eta,
                word_depth=word_depth,
                prefer_gp=prefer_gp,
            )
            res["gate0_class"] = spec.gate0_class
            families.append(res)
        return sanitize_large_ints(
            {
                "gate": "Gate 1",
                "probe": probe,
                "scales": list(eff_scales),
                "eta": format_exact_rational(eta),
                "word_depth": word_depth,
                "families": families,
            }
        )

    if probe == "gate1-padic-profile":
        # Never silently substitute requested anchor scales: default to (1, 2) only when --scales was omitted.
        eff_anchors = tuple(scales) if scales is not None else (1, 2)
        return evaluate_padic_shadow_profile(anchor_orders=eff_anchors)

    raise ValueError(f"Unknown probe {probe!r}; choose from {BUILTIN_PROBES} or supply --script")


def parse_args(argv: Sequence[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--probe", choices=BUILTIN_PROBES, help="Built-in Gate 0 / Gate 1 probe to run")
    group.add_argument(
        "--script",
        type=Path,
        help="Trusted local candidate Python script defining gate0_predicate or gate1_pair",
    )
    parser.add_argument(
        "--scales",
        default=None,
        help="Comma-separated positive integer scales (defaults: 1,2,3,4 for approximants; 1,2 for 5-adic anchors)",
    )
    parser.add_argument("--eta", default="1/64", help="Target interior rational error margin eta in (0, 1/2) (default: 1/64)")
    parser.add_argument("--word-depth", type=int, default=1, help="Hexadecimal word depth w >= 1 (resolution H = 16^w)")
    parser.add_argument("--basis-scope", default="all", help="Basis scope filter for Gate 0 custom scripts (default: all)")
    parser.add_argument("--format", choices=("markdown", "json", "both"), default="markdown", help="Console output format")
    parser.add_argument("--output-json", type=Path, help="Optional path to write JSON receipt")
    parser.add_argument("--output-md", type=Path, help="Optional path to write Markdown receipt")
    parser.add_argument("--no-gp", action="store_true", help="Disable optional Pari/GP binary lookup and use pure SymPy/Python")
    return parser.parse_args(argv)


def main(argv: Sequence[str] | None = None) -> int:
    args = parse_args(argv)
    scales = (
        [parse_exact_int(tok.strip()) for tok in args.scales.split(",") if tok.strip()]
        if args.scales is not None
        else None
    )
    eta = parse_exact_rational(args.eta)
    report = run_probe(
        probe=args.probe,
        script_path=args.script,
        scales=scales,
        eta=eta,
        word_depth=args.word_depth,
        basis_scope=args.basis_scope,
        prefer_gp=not args.no_gp,
    )
    md_text = format_markdown_receipt(report)
    json_text = json.dumps(report, indent=2, sort_keys=True)

    if args.output_json is not None:
        args.output_json.parent.mkdir(parents=True, exist_ok=True)
        args.output_json.write_text(json_text + "\n", encoding="utf-8")
    if args.output_md is not None:
        args.output_md.parent.mkdir(parents=True, exist_ok=True)
        args.output_md.write_text(md_text + "\n", encoding="utf-8")

    if args.format == "markdown":
        print(md_text)
    elif args.format == "json":
        print(json_text)
    else:
        print(md_text)
        print("\n" + json_text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
