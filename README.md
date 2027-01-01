# pi-disjunctivity

An independent Lean 4 and Mathlib formalization studying **hexadecimal
disjunctivity of π**:

> Every finite string of hexadecimal digits occurs contiguously after the radix
> point in the base-16 expansion of π.

Words use digits `0`–`9` and `A`–`F` with explicit lengths and leading zeros
preserved. Disjunctivity requires every finite word to occur; it imposes no
limiting frequency. Base 16 aligns with the Bailey–Borwein–Plouffe (BBP)
identity for π.

## Open-problem status

> **This repository does not prove hexadecimal disjunctivity of π
> (`PiHexadecimalDisjunctivity`), base-16 normality of π, or Bailey–Crandall
> Hypothesis A.** Steps 1–4 of the reduction (definitions, digit/cylinder/orbit
> equivalences, the BBP series identity, exact recurrence-to-orbit bridge, and
> tail control) are kernel-checked in Lean 4. **Step 5 (universal visitation
> `V`) remains open.** Open conjectures are defined as plain `Prop` values in
> [PiDisjunctivity/Conjectures.lean](PiDisjunctivity/Conjectures.lean) and are
> never assumed as axioms.

## Verified library summary

Across **75 Lean 4 + Mathlib (`v4.36.0`) modules under `PiDisjunctivity/`**
built and exposed via [PiDisjunctivity.lean](PiDisjunctivity.lean) and audited in
[Test.lean](Test.lean) with **zero `sorry`**, **zero custom axioms**, and all
guarded `#print axioms` checks strictly within
`[propext, Classical.choice, Quot.sound]`, the repository establishes four
bodies of kernel-checked mathematics:

1. **Formulation, orbit equivalences, and BBP reduction (Steps 1–4):**
   - Arbitrary-base digit foundations, finite-word-to-cylinder correspondence,
     orbit-closure equivalence (`PiHexadecimalDisjunctivity ↔ PiHexadecimalOrbitClosure`),
     rational-affine orbit invariance ($H(r\pi + s) \iff H(\pi)$ for nonzero
     $r, s \in \mathbb{Q}$), general vanishing-error interval transfer, and
     untruncated + finite-$H$ truncated LeVeque $L^2$ circle discrepancy bounds
     with $6/\pi^2$ Basel sharpness and finite-window hexadecimal word-occurrence
     consumers
     ([reduction-roadmap.md](docs/architecture/reduction-roadmap.md)).
   - Unconditional BBP series identity (`hasSum_bbpCoeff`), exact
     recurrence-to-orbit bridge (`fract_pow_mul_pi_eq_bbpRecurrence_add_bbpTail`),
     tail decay (`tendsto_bbpTail`), odd-denominator bounds, and complete-period
     $17$-adic and $5$-adic rational-prefix grids.
2. **Multi-prime BBP normality, Stoneham dichotomy, and Weyl-free disjunctivity:**
   - Unconditional base-$b$ normality (and `IsDisjunctive`) for $S$-smooth BBP
     constants, finite positive-weighted sums of multiplicatively independent or
     prime-power Stoneham constants, infinite-prime growing-smoothness BBP
     constants (including an explicit $\lfloor\log_2\log_2\log_2 m\rfloor$
     threshold), and two-tier smooth + squarefree-prime ($e_p = 1$) BBP
     constants, alongside an explicit $b = 2, g = 247$ non-normal counterexample
     and a Weyl-free disjunctive non-normal BBP constant
     ([multi-prime-bbp-and-stoneham-normality.md](docs/results/multi-prime-bbp-and-stoneham-normality.md)).
3. **Thue–Morse avoidance thresholds and supercritical BBP criteria:**
   - Sharp universal irrational central-interval threshold
     $\tau_{\mathrm{TM}} = 15\sum_{j \ge 0} t_j 16^{-(j+1)} \approx 0.0622701682$
     (sharp at irrational $\tau_{\mathrm{TM}}$), minimal Thue–Morse subshift
     $\Omega_{\mathrm{TM}}$ consequences, one-sided asymmetric thresholds,
     conditional parity-free supercritical $271/4352$ BBP criteria, clean-room
     Mathlib-only conditional exact critical $\delta = \tau_{\mathrm{TM}}$
     endpoints under `SmoothPartBoundAt 16 (1 / 150)` and pure `+1`
     `DyadicFermatPlusBoundAt 16 (1 / 150)` (with unconditional `{2, 3}`
     2-automatic strict-weakening separation), conditional quadratic/cubic and
     $[N, \lfloor N^{1+\varepsilon} \rfloor]$ critical waiting-time deadlines,
     and all-depth supercritical $\delta_j \to C^{(j)}$ Cantor reductions with
     binary annular visitation transfer, exact non-`1/32`-grid (and irrational
     binary-orbit) 5-bit short-interior-run subshift characterization (`14`
     forbidden / `18` allowed windows, strict one-way `2 / 17` and `1 / 33`
     separation) with `8`-state 4-bit run-length-`≥ 4` recurrent pruning and
     Pisot–Vijayaraghavan Perron quartic $t^4 - t^3 - 1$, universal
     measure-invariance Farkas coboundary ceilings ($a_0 \le \frac{951481}{1000000}$
     for unit-$\ell^1$ $\{1, 17\}$ minorants via the Fermat $1/17 + 1/257$
     cycle mixture), a certified 4-step $9514 / 10000 = 0.9514$ $\{1, 17\}$
     coboundary minorant reducing cofinal `(1 / 16, 15 / 16)` visits to a
     `< 0.9514` two-mode Weyl saving, and an exact `{15, 17}` quadratic-distance
     telescoping criterion for conditional cofinal `(1 / 16, 15 / 16)` visits from
     qualifying finitary window sums at arbitrarily late starting indices
     ([thuemorse-avoidance-thresholds.md](docs/results/thuemorse-avoidance-thresholds.md)).
4. **Countermodels, rigidity collapses, and structural obstructions:**
   - Hausdorff moment Chebyshev width and Leibniz rational-collapse theorems;
     altered-seed Cantor orbits with exact BBP forcing; $K$-monotone
     odd-polynomial-denominator cancelling dipoles; global $C^r(\mathbb{Z}_2)$
     isometries; Wall-C rational-forcing avoiding models ($4C(n)$, $F(n)$);
     accelerated $5$-adic shadow collision/exceptional-direction bridges;
     two-order $5$-adic bounded-height rigidity vs. growing-height twists;
     a single-series multi-anchor block-steering obstruction; the global
     product-formula Adelic Shift-Slack Conservation Law governing simultaneous
     $\mathbb{R} \times \mathbb{Q}_2$ rational approximations; and two-term
     complex orthogonality for nonzero integer pairs, Machin/Størmer/Gauss
     Gaussian-integer factorizations, and the conditional $\kappa > 2 / s$
     cylinder-covering Ahlfors-upper Cantor Borel–Cantelli inhomogeneous
     linear-form lower bound
     ([countermodels-and-rigidity-walls.md](docs/results/countermodels-and-rigidity-walls.md)).

## Quick start: build and audit

Install [Elan](https://lean-lang.org/install/), clone the repository, fetch
precompiled Mathlib artifacts, and run the build and audits from the repository
root:

```sh
git clone https://github.com/adamfeuer/pi-disjunctivity.git
cd pi-disjunctivity
lake exe cache get
lake build
lake env lean Test.lean
```

Pinned toolchain and dependency revisions:
- **Lean:** `leanprover/lean4:v4.36.0` ([lean-toolchain](lean-toolchain))
- **Mathlib:** `v4.36.0` ([lakefile.toml](lakefile.toml),
  [lake-manifest.json](lake-manifest.json)) — the sole direct external Lean
  library.

To run the local documentation and CI-contract checks:

```sh
uv sync --locked
uv run --locked --offline python -m unittest discover -s tests -v
uv run --locked --offline python tools/check_docs.py
```

Pushes to `main` build and publish the
[Lean API documentation](https://adamfeuer.github.io/pi-disjunctivity/docs/)
after `lake build` and `Test.lean` pass.

## Documentation map

See [docs/INDEX.md](docs/INDEX.md) for the complete documentation index and
[repository layout](docs/INDEX.md#repository-layout):

- **Formulation & trust:**
  [Problem formulation](docs/formulation/problem-formulation.md),
  [Dependencies and trust](docs/formulation/dependencies-and-trust.md),
  [Formulation review](docs/formulation/formulation-review.md)
- **Architecture:**
  [Reduction roadmap](docs/architecture/reduction-roadmap.md),
  [Declaration blueprint](docs/architecture/blueprint.md)
- **Proved results & obstructions:**
  [Multi-prime BBP & Stoneham normality](docs/results/multi-prime-bbp-and-stoneham-normality.md),
  [Thue–Morse avoidance thresholds](docs/results/thuemorse-avoidance-thresholds.md),
  [Countermodels & rigidity walls](docs/results/countermodels-and-rigidity-walls.md)
- **Contribution & Lean policy:** [AGENTS.md](AGENTS.md)

## License

MIT License. Copyright (c) 2026 Adam Feuer. See [LICENSE](LICENSE).
