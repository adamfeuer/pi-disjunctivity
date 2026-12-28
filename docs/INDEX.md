# Documentation index

This repository formalizes the hexadecimal disjunctivity conjecture for π in
Lean 4 + Mathlib (`v4.37.0-rc1`), proves Steps 1–4 of the BBP reduction, and
establishes standalone positive normality theorems, sharp irrational avoidance
thresholds, and kernel-checked countermodels for Bailey–Crandall rational
orbits. **`PiHexadecimalDisjunctivity` remains open.**

## Formulation and trust

- [Problem formulation](formulation/problem-formulation.md): mathematical
  statement of hexadecimal disjunctivity, digit/cylinder/orbit definitions, and
  validation of the Lean encoding.
- [Dependencies and trust](formulation/dependencies-and-trust.md): Mathlib-only
  dependency policy, Lean `v4.37.0-rc1` pins, permitted foundational axioms,
  and the boundary between kernel checking and semantic review.
- [Formulation review](formulation/formulation-review.md): semantic comparison
  between the English problem statement and the Lean definitions, theorems, and
  axiom audits.

## Reduction architecture and Lean index

- [Reduction roadmap](architecture/reduction-roadmap.md): Steps 1–4 verified
  equivalences and BBP orbit bridge ($H(\pi) \iff V$), crisp statement of the
  open Step 5 universal visitation problem, and overview of proved barriers.
- [Declaration blueprint](architecture/blueprint.md): structured index of
  kernel-checked theorems, exact hypotheses, module locations, and remaining
  open obligations across `PiDisjunctivity/`.

## Proved results and structural obstructions

- [Multi-prime BBP and Stoneham normality](results/multi-prime-bbp-and-stoneham-normality.md):
  incomplete exponential-sum bounds, $S$-smooth and infinite-prime BBP
  normality, two-tier squarefree-prime ($e_p = 1$) normality, the sharp
  $g = 247$ Stoneham dichotomy, and Weyl-free one-sided disjunctivity.
- [Thue–Morse avoidance thresholds](results/thuemorse-avoidance-thresholds.md):
  the sharp universal irrational threshold $\tau_{\mathrm{TM}} \approx 0.0622701682$,
  minimal subshift $\Omega_{\mathrm{TM}}$ constraints, one-sided thresholds,
  and conditional supercritical $271/4352$ BBP criteria.
- [Countermodels and rigidity walls](results/countermodels-and-rigidity-walls.md):
  Hausdorff moment collapse, altered-seed / cancelling-dipole / $C^r(\mathbb{Z}_2)$
  / Wall-C avoiding models, $5$-adic shadow bridges and multi-anchor
  block-steering obstructions, and peer-reviewed Cantor-set barriers.
