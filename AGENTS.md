# Repository instructions

## Lean dependency and trust policy

This project uses **Mathlib** as its only direct external Lean library. Local
definitions, lemmas, and proofs may depend only on Mathlib, Lean's
core/standard libraries, and other project modules obeying the same rule.

- Do not add other external Lean libraries through Lake, vendoring, or direct
  imports. Preserve Mathlib's inherited transitive dependencies as supplied.
- Keep the Lean and Mathlib `v4.37.0-rc1` pins in
  [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml), and
  [lake-manifest.json](lake-manifest.json) unless an upgrade is explicitly
  requested.
- Every Lean proof must be kernel-checked: add no project-specific axioms,
  `sorry`, `admit`, `native_decide` proof bypasses, or unsafe proof shortcuts.
- Permitted axiom dependencies are restricted strictly to `propext`,
  `Classical.choice`, and `Quot.sound` (individual theorems may use fewer).
- Open conjectures live only as `Prop` definitions in
  [PiDisjunctivity/Conjectures.lean](PiDisjunctivity/Conjectures.lean) and are
  never assumed as axioms. Preserve and extend the guarded `#print axioms` and
  full-type checks in [Test.lean](Test.lean) whenever adding reviewed theorems.

See [dependencies and trust](docs/formulation/dependencies-and-trust.md) for
the full dependency inventory and trust boundary, and
[repository layout](docs/INDEX.md#repository-layout) for where Lean modules,
documentation, tools, and tests belong.

## Validation and checks

Run from the repository root (adding `$HOME/.elan/bin` to `PATH` if needed):

```sh
lake build
lake env lean Test.lean
uv run --locked --offline python -m unittest discover -s tests -v
uv run --locked --offline python tools/check_docs.py
git diff --check
```

## Code style and attribution

- Preserve the existing `module`, `public import`, `public section`, and linter
  conventions across all `.lean` files.
- Keep MIT SPDX headers and attribute copyright and authorship solely to Adam
  Feuer.
- Keep all relative links in `README.md`, `AGENTS.md`, and `docs/` valid and
  use `\mathrm` instead of `\operatorname` in Markdown math for GitHub MathJax
  compatibility.
- Retain every unproved hypothesis explicitly in theorem statements and
  documentation; a conditional reduction is not a proof of
  `PiHexadecimalDisjunctivity`.
