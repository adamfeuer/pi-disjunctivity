# Literature and comparison reports

Reports prepared on 2026-11-24 for the hexadecimal formulation in
`adamfeuer/pi-disjunctivity`, reviewed at commit
`ae2ba3ffdd391bb9c5312de1a54668facdf09653`.

- [Lean literature review](2026-11-24-lean-literature-review.md): related
  formalizations, proof status, source snapshots, and search limitations.
- [DeepMind and linked proof comparison](2026-11-24-deepmind-comparison.md):
  detailed comparison of digit definitions, word quantifiers, interval
  correspondence, orbit density, and trust boundaries.
- [Phase 1 & Phase 2 research multipliers implementation and review](2026-12-25-research-multipliers-implementation.md):
  implementation receipts, deterministic Scout `(S1)` evolutionary pilot summary,
  offline validation, and independent ChatGPT Astra acceptance review record for
  Multipliers 1, 2, 3, 4, 5A, and 6 on `meta/process` (2026-12-25).
- [M4 Research Cycles 7–14 negative-knowledge obstruction index backfill and review](2026-12-26-m4-cycles-7-14-obstructions-backfill.md):
  backfill of six retired M4 Cycles 7–14 obstructions into `docs/obstructions-index.json`
  and `tools/query_obstructions.py` following PR #4 merge into `m4/bbp-5adic`,
  with offline validation receipts and independent ChatGPT Astra acceptance review record (2026-12-26).

The closest external proof source covers the same general equivalence as this
project's milestones A and B, with arbitrary bases and a circle-valued orbit.
No proof of pi disjunctivity was found in the inspected sources. External proof
bodies were inspected but were not independently rebuilt or axiom-audited in
this literature-review session.

These reports supplement the [milestone C formulation review](../formulation-review.md).
They introduce no Lean code, dependencies, or changes to the pinned versions.

Validation: relative Markdown links and new-file whitespace were checked
directly, and `git diff --check` passed. No tracked source or configuration file
changed. The Lean build and axiom audit were not rerun for this documentation-only
addition; their prior results are recorded in the milestone C review.
