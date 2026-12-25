# pi-disjunctivity

An independent Lean 4 and Mathlib project studying **hexadecimal disjunctivity
of π**:

> Every finite string of hexadecimal digits occurs contiguously after the radix
> point in the base-16 expansion of π.

Words use the digits `0`–`9` and `A`–`F`, including leading zeros. Disjunctivity
requires every finite word to occur; it imposes no limiting frequency.

Base 16 aligns the research with the Bailey–Borwein–Plouffe (BBP) method for
extracting hexadecimal digits of π. The
[problem formulation](docs/problem-formulation.md) explains this motivation,
links to the BBP paper, and specifies the mathematical statement.

Wikipedia article on general sequences: [Disjunctive sequence](https://en.wikipedia.org/wiki/Disjunctive_sequence)

## Scope and current status

> **Open-problem status:** **This repository does not prove hexadecimal
> disjunctivity of π (`PiHexadecimalDisjunctivity`), base-16 normality of π, or
> Bailey–Crandall Hypothesis A.** Steps 1–4 of the BBP reduction (definitions,
> digit/cylinder/orbit equivalences, BBP series, exact recurrence-to-orbit
> bridge, and tail/denominator asymptotics) are kernel-checked in Lean 4.
> **Step 5 (universal visitation `V`) remains open.** Open
> conjectures are strictly isolated as definitions in
> [PiDisjunctivity/Conjectures.lean](PiDisjunctivity/Conjectures.lean) and are
> never assumed as axioms.

**Paper manuscript:** For a self-contained synthesis of all kernel-checked Lean
4 theorems and the Cycles 1–9 + Wave-3 structural obstruction map, see the
**[Standalone Paper Draft (PDF, 21 pp.)](docs/standalone-paper-draft.pdf)**
([Markdown + LaTeX source](docs/standalone-paper-draft.md)) — *Multi-Prime
Smooth BBP Normality and the Structural Obstruction Map for Bailey–Crandall
Rational Orbits: A Lean 4 Formalization and Rigidity Analysis*.

Across **57 Lean 4 + Mathlib (`v4.37.0-rc1`) library modules (29,458 LOC)**,
verified with **zero `sorry`**, **zero custom axioms**, and **295 guarded
`#print axioms` checks** in [Test.lean](Test.lean) (all strictly
`[propext, Classical.choice, Quot.sound]`), the repository establishes two
complementary bodies of work:

1. **Core BBP & orbit-reduction infrastructure (38 modules, 6,740 LOC):**
   - Exact equivalence between `IsDisjunctive 16 Real.pi`, hexadecimal orbit
     closure, and universal open-interval visitation of the zero-initialized BBP
     recurrence $y_{n+1} = \{16 y_n + A(n)\}$ (`OrbitEquivalence`, `OrbitCriteria`).
   - Unconditional BBP series identity, exact rational prefix arithmetic, odd
     denominators, shifted tail asymptotics, dyadic tail shadows, and finite-word
     discrepancy reductions (`BBP/*`, `PrimeGrid17`, `RationalHexOrbit`,
     `RationalLock`).
2. **Standalone positive theorems & BBP obstruction formalizations (Wave-2 Priority 3 + Wave-3 + Wave-4 — 19 modules, 22,718 LOC):**
   - **Unconditional multi-prime normality, sharp Stoneham dichotomy, infinite-prime growing-$S(N)$ & two-tier $e_p = 1$ squarefree-prime BBP (`PiDisjunctivity/Stoneham/`, 12 modules, 14,913 LOC):**
     Elementary incomplete geometric exponential-sum power saving for all
     $S$-smooth moduli $M$ and lengths $L \ge M^\delta$ (via simultaneous
     Lifting-the-Exponent polynomialization, ultrametric leading-denominator
     bounds, and Vaughan Lemma 2.4 Weyl differencing), proving unconditional
     base-$b$ normality and `IsDisjunctive` for every $S$-smooth BBP constant
     $\theta_{\mathrm{smooth}}(b; S)$, every finite additive/positive-weighted
     sum of Stoneham constants with `PairwiseMultIndep` or dependent prime-power
     bases $c_r = p_r^{a_r}$, **infinite-prime** growing-smoothness BBP
     constants $\theta_{\mathrm{grow}}(b; y)$—both adaptive
     (`GrowingSmoothBBPNormal.lean`) and with the **explicit computable**
     threshold $y(m) = \max(\mathrm{minFac}(b+1), \lfloor \log_2\log_2\log_2 m \rfloor)$
     (`ExplicitGrowingSmoothBBP.lean`)—and **two-tier smooth + $e_p = 1$
     squarefree-prime BBP** constants (`TwoTierSquarefreeBBPNormal.lean`,
     crossing the $e_p = 1$ cliff for all $n_j \ge Q_j^{3+\varepsilon}$ via
     AP-splitting + adaptive Weyl degree $d$) in every base $b \ge 2$, together
     with the explicit $b = 2, g = 247 = 13 \cdot 19$ positive 4-term
     non-normal counterexample (`WeightedStonehamDichotomy.lean`) proving
     `PairwiseMultIndep` is sharp for composite bases.
   - **Hausdorff moment rigidity (Cycle 8 Theorems 2.1 & 2.2 — `PiDisjunctivity/Moments/`, 2 modules, 928 LOC):**
     Chebyshev–Hausdorff width bound $U_m - L_m \le 4^{1-m} c_0$ with finite-prefix
     finiteness for $\rho < 2$, and the 10-line elementary Leibniz collapse from
     fixed polynomial denominators $Q(n) c_n \in \mathbb{Z}$ to $c_n \in \mathbb{Q}(n)$.
   - **Avoiding rational-orbit countermodels & Wall-C arithmetic (Cycles 3, 7, 8, 9 — 5 modules in `PiDisjunctivity/BBP/`, 6,877 LOC):**
     Uncountable altered-seed Cantor countermodels with exact BBP forcing $A(n)$;
     arbitrary-$K$-monotone odd-polynomial-denominator ($O(n^{2K+8})/O(n^{2K+6})$)
     cancelling-dipole countermodels avoiding $>92.4\%$ of $[0, 1)$; global
     $C^r(\mathbb{Z}_2)$ exact $2$-adic isometries with odd $3$-power polynomial
     denominators $O(n^{r+K+3})$; unconditional all-$n$ $5$-adic non-cancellation
     on actual BBP $A(n)$; and avoiding Wall-C rational-forcing models $4 C(n)$
     (avoiding $>97.5\%$) and $F(n)$ with all-$(h,\ell)$ prime-compression
     non-vanishing, top-octave primorial divisibility, and the mirror forcing
     $-A^-(n)$ representing $\pi$ on disjoint $3 \bmod 4$ top-octave primes.

Use the [proof plan](docs/proof-plan.md) for the mathematical roadmap and exact
milestone contracts, the [blueprint](docs/proof-blueprint.md) for declarations
and hypotheses, and the [research log](docs/research-log.md) for dated evidence
and handoffs. The [formulation review](docs/formulation-review.md) and
[follow-up](docs/review-follow-up.md) record the semantic review of the problem.

Next session: <!-- current-prompt --> [Current prompt: M4 with Carbon and Astra](docs/session-prompts.md#current-prompt-m4-with-carbon-and-astra)
sets the M4 scope when invoked. Gemini Carbon supervises and ChatGPT Astra
provides [independent research support](docs/meta-proof-plan.md#cross-model-collaboration).
A fresh Astra reviewer handles independent review before acceptance.
See [the Carbon entry point](GEMINI.md). Saving the prompt starts no research.
The [M4 handoff](docs/m4-handoff.md) records
the full Cycles 1–9 status and Wave-2 Priority 3 formalizations. B3 is accepted;
universal visitation remains open.
The [tooling handoff](docs/b2-improvements-handoff.md) retains its tool limits.
Read [AGENTS.md](AGENTS.md), the [operating summary](docs/meta-proof-plan.md#operating-summary)
and the [workflow](docs/proof-workflow.md). The meta-plan explains
[how to find intermediate objects](docs/meta-proof-plan.md#5-finding-a-path-through-intermediate-objects)
and when to revise the [M4 priorities](docs/proof-plan.md#current-m4-priorities).
The [two source briefs](docs/meta/README.md) are archival only.

## What did not work and where the obstructions are

Across nine bounded research cycles (Cycles 1–9), every accessible analytic,
$p$-adic, dynamical, Diophantine, Mahler, and adelic route toward `V` either
failed via an explicit avoiding countermodel or collapsed identically onto
**Wall C (global rational forcing $c_n \in \mathbb{Q}(n)$ = Bailey–Crandall
Hypothesis A)**:

| Route Tested | Outcome & Exact Obstruction | Owning Record |
| --- | --- | --- |
| **17-adic / single-prime shadows (Cycles 1–2)** | **Suspended.** Growing 17-adic coherence rules out persistent tiny numerators on a positive density of scales, but single-scale large-$B$ countermodels still avoid across all $L$ shifts and exponential full-17 conductors exceed uniform Kerr–Mérai–Shparlinski covering ranges. | [m4-shared-residuals.md](docs/m4-shared-residuals.md) |
| **Diophantine / Cantor-proximity & $\rho_{\mathrm{BBP}}$ sparse sets (Cycles 3–4)** | **Closed.** $\mu(\pi) \le 7.1032$ is far below the $\tau_{\mathrm{crit}} \approx 42.96$ threshold needed even to thin out single-digit missing-digit Cantor sets; classic $\pi$ BBP is supercritical ($\rho_{\mathrm{BBP}} = 6/\log 16 \approx 2.164 > 1$), saturating $\mathbb{Z}/16^L\mathbb{Z}$ exponentially; altered seeds avoid permanently with exact forcing $A(n)$. | [m4-non-shadow-obstructions.md](docs/m4-non-shadow-obstructions.md) |
| **Multi-prime BBP / Stoneham interpolation (Cycle 5)** | **Standalone positive theorem; fails transfer to $\pi$.** Fixed-$s$ $S$-smooth BBP and multi-prime Stoneham sums are unconditionally normal (Theorems A & B), but moving to dense-prime $\log 2$ or $\pi$ hits a **triple cliff**: plateaus collapse to $L = O(1)$, $\delta_{\mathrm{eff}} = O(1/N) \to 0$, and squarefree primes $p \in (\sqrt{N}, N]$ ($e_p = 1$) kill $p$-adic LTE. Backward shell isolation fails via 100% anti-phase-locking. | [m4-multiprime-bbp-dynamics.md](docs/m4-multiprime-bbp-dynamics.md) |
| **$G$-function / period vs. $2$-Mahler separation (Cycle 6)** | **Closed.** Even the weaker claim "$\pi$ is not $16$-automatic" stalls at operator non-commutation ($\theta \circ \sigma_2 = 2\,\sigma_2 \circ \theta$) and $G$-function divergence ($\sigma(H) = e^6 \gg 16$), despite proving a new exact $2$-adic five-logarithm closed form and transcendence for $H(16)$. | [m4-mahler-separation.md](docs/m4-mahler-separation.md) |
| **Non-autonomous rational-orbit rigidity (Cycle 7)** | **Closed.** Positive odd-polynomial-denominator cancelling dipoles ($O(n^{2K+8})$, $O(n^6)$ buffered) achieve $y_0 = 0$, arbitrary finite $K$-monotonicity, exact BBP decay $\frac{15}{64 n^2}$, transcendental $\mu(\theta) = 2$, and $>92.4\%$ permanent avoidance. | [m4-rational-orbit-rigidity.md](docs/m4-rational-orbit-rigidity.md) |
| **Wall A ($K = \infty$ complete monotonicity) & Wall B ($2$-adic regularity) (Cycle 8)** | **Collapsed onto Wall C.** Wall B breaks for all finite $C^r(\mathbb{Z}_2)$ (down to $O(n^4)$ odd $3$-power denominators) and super-poly $C^\infty(\mathbb{Z}_2)$, then collapses to piecewise/global rationality past $C^{12D+3}(\mathbb{Z}_2)$ and Tate analyticity. Wall A collapses 100% onto $c_n \in \mathbb{Q}(n)$ for all polynomial and subexponential denominators ($\rho \le 1.0201$), sharp at exponential $O(n^4 \cdot 16^n)$ denominators. | [m4-global-rigidity-collapse.md](docs/m4-global-rigidity-collapse.md) |
| **Wall C global adelic / height / Sylow probes (Cycle 9)** | **Non-separating.** Avoiding Wall-C rational-forcing models $4 C(n)$ and $F(n)$ strictly *beat* $\pi$'s exponential Weil height ($\log v_{n+1} = 8n + o(n)$ vs. $6n + o(n)$) and match its top-octave Sylow/Rayleigh statistics; the sole surviving invariant separating $A(n)$ from $4 C(n)$ and $F(n)$ is irrationality of $\pi$ itself (Hypothesis A). | [m4-adelic-wall-c.md](docs/m4-adelic-wall-c.md) |
| **2026 playbook axioms & cross-field translations (Tier-1 audit)** | **Closed.** Schanuel ($\mathbb{C}, \mathbb{C}_2$), GPC/AGPC, effective $abc$ (vacuous via unconditional near-squarefreeness $\operatorname{rad}(v_{n+1}) = v_{n+1}^{1-O(n^{-1/2})}$), Vojta, ERH/GRH, Stepanov/Behrend chains, Carlitz $\mathbb{F}_q((T^{-1}))$ analogs ($\theta_{\log,\mathbb{F}_q}$ reproduces $\rho_{\mathrm{BBP}}=1$), and Shmerkin–Wu / Baker–Banaji fractal rigidity yield zero conditional bridges to $\pi$, $\log 2$, or non-automaticity. | [m4-2026-playbook-audit.md](docs/m4-2026-playbook-audit.md) |

## Promising ideas and frontier benchmarks for forward progress

We have **not** identified an unconditional path to `PiHexadecimalDisjunctivity`
within existing techniques. Rather than spinning further incremental BBP
variations, genuine forward progress requires a new theorem on one of four
sharp, cleanly isolated open benchmarks (see also
[standalone-paper-draft.md §8](docs/standalone-paper-draft.md#8-open-problems-and-frontier-benchmarks)):

1. **Simplest dense-prime Wall-C benchmark — $\log 2$ in base $2$ ($c_n = 1/(n+1)$):**
   Before attacking $\pi$, find *any* mechanism that separates non-telescoping
   dense-prime rational forcing $y_{n+1} = \{2 y_n + 1/(n+1)\}$ from avoiding
   Wall-C models ($4 C(n)$, $F(n)$) across the Regime-4 squarefree-prime cliff
   ($p \in (N/2, N]$ with $e_p = 1$, $L = O(1)$).
2. **Weaker stepping stone — non-automaticity of $\pi$ (or $\log 2$):**
   Develop a value-level transcendence/functional-equation bridge separating
   differential/$G$-function/period values from $b$-Mahler values at a fixed
   algebraic point $z_0 = 1/b$, overcoming the $\theta \circ \sigma_2 = 2\,\sigma_2 \circ \theta$
   commutation barrier (extending function-level differential hypertranscendence
   of Adamczewski–Dreyfus–Hardouin 2021 to values).
3. **Dependent composite-$g$ multi-prime Stoneham sums (RESOLVED & Lean-verified as a sharp dichotomy):**
   The naive extension of Theorem B(2) to arbitrary positive integer linear
   combinations $\sum_{r=1}^s w_r \alpha_{b, c_r}$ without `PairwiseMultIndep`
   is **false**: kernel-checked in [WeightedStonehamDichotomy.lean](PiDisjunctivity/Stoneham/WeightedStonehamDichotomy.lean),
   an explicit 4-term positive weighted sum at $b = 2, g = 247 = 13 \cdot 19$
   collapses every 6-term BBP block to an exact integer ($\ge 99.60\%$ zero bits,
   `¬ IsNormalInBase 2 counterexample247`), whereas weighted **prime-power**
   dependent sums are unconditionally normal. Alongside this, **infinite-prime
   growing-$S(N)$ smooth BBP** is kernel-checked in
   [GrowingSmoothBBPNormal.lean](PiDisjunctivity/Stoneham/GrowingSmoothBBPNormal.lean)
   (adaptive) and
   [ExplicitGrowingSmoothBBP.lean](PiDisjunctivity/Stoneham/ExplicitGrowingSmoothBBP.lean)
   (explicit computable $y(m) = \max(\mathrm{minFac}(b+1), \lfloor \log_2\log_2\log_2 m \rfloor)$).
4. **Period-specific structure of $\pi$ outside rational orbits:**
   Identify a genuinely new property of $\pi$ as a Kontsevich–Zagier period
   (beyond irrationality measure $\mu(\pi)$, transcendence, or the BBP
   recurrence) capable of bounding $\sum_{n < N} e(h \cdot 16^n \pi)$ or
   excluding $\pi \in 3 + K_{16, w}$.

## What this repository contains (concise map)

```text
pi-disjunctivity/
├── PiDisjunctivity.lean              # Root export wiring all 57 library modules
├── Test.lean                         # Executable audit: 295 #print axioms guards + concrete examples
├── PiDisjunctivity/                  # 57 Lean 4 + Mathlib modules (29,458 LOC, 0 sorry)
│   ├── Definitions.lean              # baseDigit, IsDisjunctive
│   ├── Conjectures.lean              # Isolated open conjectures (never imported by proofs)
│   ├── BlockValue.lean, Digits.lean, Disjunctivity.lean, Cylinders.lean
│   ├── OrbitEquivalence.lean, OrbitCriteria.lean, AffineOrbit.lean
│   ├── PrimeGrid17.lean, ShiftedGrid.lean, RationalHexOrbit.lean
│   ├── FiniteWordDiscrepancy.lean, RationalGridDiscrepancy.lean, RationalLock.lean
│   ├── Examples.lean                 # Concrete hexadecimal digit examples
│   ├── BBP/                          # BBP series, orbit bridge, tail/dyadic shadows, + Phase A/C:
│   │   ├── Series.lean, Orbit.lean, Tail.lean, TailAsymptotics.lean, ...
│   │   ├── AlteredSeedCountermodel.lean      # Phase A (Cycle 3 Thm 4.2, 449 LOC)
│   │   ├── FiveAdicNonCancellation.lean      # Phase A (Cycle 9 Thm 1.1, 676 LOC)
│   │   ├── WallCAvoidingModels.lean          # Phase C (Cycle 9 Thm 1.2, 1,990 LOC)
│   │   ├── CancellingDipoleCountermodel.lean # Phase C (Cycle 7 Thm 1.1, 1,879 LOC)
│   │   └── TwoAdicSmoothCountermodel.lean    # Phase C (Cycle 8 Thm 1.1, 1,883 LOC)
│   ├── Moments/                      # Phase A Wall-A rigidity (928 LOC):
│   │   ├── HausdorffChebyshev.lean           # Cycle 8 Thm 2.1 (378 LOC)
│   │   └── HausdorffLeibnizCollapse.lean     # Cycle 8 Thm 2.2 (550 LOC)
│   └── Stoneham/                     # Phase B + I1 + Wave-3/4 normality (12 modules, 14,913 LOC):
│       ├── Normality.lean, DivisorBound.lean, WeylDifferencing.lean
│       ├── SimultaneousLTE.lean, MultiPrimeExpSum.lean  # Cycle 5 Thm A + explicit/two-tier bounds
│       ├── PlateauHelpers.lean, SmoothBBPNormal.lean, MultiStonehamNormal.lean # Cycle 5 Thm B
│       ├── WeightedStonehamDichotomy.lean    # Sharp g=247 counterexample + weighted prime-power
│       ├── GrowingSmoothBBPNormal.lean       # Adaptive infinite-prime growing-S(N) BBP
│       ├── ExplicitGrowingSmoothBBP.lean     # Explicit computable log2^3 infinite-prime BBP
│       └── TwoTierSquarefreeBBPNormal.lean   # Toy A1: two-tier e_p=1 squarefree-prime BBP
├── docs/                             # Research records, paper draft, plans, & adversarial reviews
│   ├── standalone-paper-draft.pdf    # Rendered publication-ready manuscript (PDF, 21 pp.)
│   ├── standalone-paper-draft.md     # Paper draft Markdown + LaTeX source (18 modules, 20,444 LOC)
│   ├── m4-handoff.md                 # Authoritative current status & Cycles 1–9 / Wave-2 summary
│   ├── meta-proof-plan.md            # Current research and strategy review process
│   ├── meta/                         # Archived strategy briefs only
│   ├── research-log.md               # Chronological dated log of all cycles & formalizations
│   ├── m4-multiprime-bbp-dynamics.md # Cycle 5 Theorems A & B + 5-regime cliff
│   ├── m4-mahler-separation.md       # Cycle 6 H(16) 2-adic transcendence & Mahler barrier
│   ├── m4-rational-orbit-rigidity.md # Cycle 7 cancelling-dipole countermodel
│   ├── m4-global-rigidity-collapse.md# Cycle 8 Walls A & B collapse onto Wall C
│   ├── m4-adelic-wall-c.md           # Cycle 9 Wall-C theorems & adelic non-separation
│   ├── m4-2026-playbook-audit.md     # Tier-1 audit of 2026 axioms, growing S(N), & translations
│   ├── m4-sprint-stoneham-ff-mahler.md # Tier-1 sprint: g=247 dichotomy, growing S(N), FF, log 2 Mahler
│   ├── m4-cross-field-discovery-program.md # Playbook pass 2: 4-Gate Filter & cross-field discovery plan
│   ├── m4-cross-field-discovery-results.md # Playbook pass 2 results: Murmurations, CS/AddComb, Bridge Taxonomy
│   ├── m4-toys-a1-b1-b2.md           # Wave-1 Tier-1: e_p=1 two-tier normal BBP & Toys B1/B2
│   ├── m4-line1-two-tier-t-wall.md   # Tier-1 Line 1: elementary T~L crossing & Toy A1+ (5/2+ε)
│   ├── m4-line2-toy-a2-carlitz.md    # Tier-1 Line 2: Carlitz theta_deg transcendence & Sturmian wall
│   ├── m4-line3-kempner-wall.md      # Tier-1 Line 3: Kempner 1-parameter wall & wrap-around crossover
│   ├── m4-non-shadow-obstructions.md # Cycles 3–4 altered seeds, rho_BBP, Cantor-proximity
│   ├── m4-shared-residuals.md        # Cycles 1–2 17-adic coherence & shadow records
│   └── agy-reports/m4-continuation-review.md # Independent adversarial review dispositions
├── tools/                            # Documentation link & prompt-marker checker (check_docs.py)
└── tests/                            # Offline Python unit tests for process/doc tooling (38 tests)
```

## Installation

Install Git and `curl`, then install the Lean toolchain manager, **Elan**. On
macOS or Linux, run the command from the
[official Elan installation instructions](https://github.com/leanprover/elan#manual-installation):

```sh
curl -sSf https://elan.lean-lang.org/elan-init.sh | sh
```

Elan installs the `elan`, `lean`, and `lake` commands in **`$HOME/.elan/bin`**
(`~/.elan/bin`) by default. Add that directory to your current shell's `$PATH`:

```sh
export PATH="$HOME/.elan/bin:$PATH"
elan --version
```

To retain this setting in new terminals, add the same `export PATH=...` line to
your shell startup file if the installer has not already configured it. Use
`~/.zshrc` for Zsh, `~/.bashrc` for interactive Bash, or `~/.bash_profile` for a
macOS Bash login shell. If you set a custom `ELAN_HOME`, use `$ELAN_HOME/bin`
instead of `$HOME/.elan/bin`.

Elan selects and downloads the project's pinned Lean version when you first run
`lean` or `lake` inside the repository. For Windows or an editor-based setup, see
the [official Lean installation guide](https://lean-lang.org/install/). VS Code
with the Lean 4 extension is recommended for interactive development.

Clone the repository, then run the remaining commands from its root directory
(the directory containing `lakefile.toml`):

```sh
git clone https://github.com/adamfeuer/pi-disjunctivity.git
cd pi-disjunctivity
lake exe cache get
```

The cache command downloads precompiled Mathlib artifacts for the pinned
dependencies. Initial setup requires internet access. See the
[Mathlib project guide](https://leanprover-community.github.io/install/project.html#working-on-an-existing-project)
for additional setup guidance.

The current pins are:

- **Lean:** `leanprover/lean4:v4.37.0-rc1`, in [lean-toolchain](lean-toolchain).
- **Mathlib:** `v4.37.0-rc1`, declared in [lakefile.toml](lakefile.toml).
- **Exact dependency revisions:** recorded in [lake-manifest.json](lake-manifest.json).

Keep these files together when reproducing a build. `lake update` is for
intentional dependency updates and is not required for routine setup.

## Build and check

Build the library, including the hexadecimal examples:

```sh
lake build
```

Check the exported statements and axiom dependencies for the foundations and
both formulation equivalences:

```sh
lake env lean Test.lean
```

[Test.lean](Test.lean) is the executable inventory of full theorem types,
root-import definition/boundary checks, and guarded actual axiom lists. An
unexpected axiom such as `sorryAx` fails the audit; the permitted dependencies
are `propext`, `Classical.choice`, and `Quot.sound`. CI runs this after the build.
For process tooling and local documentation checks, also run:

```sh
uv run --locked --offline python -m unittest discover -s tests -v
uv run --locked --offline python tools/check_docs.py
```

See [process tools](docs/process-tools.md) for scope and limitations.

Pushes to `main` publish the [Lean API documentation](https://adamfeuer.github.io/pi-disjunctivity/docs/)
after the Lean build and axiom audit pass. Manual CI runs leave Pages unchanged
by default. To rebuild and publish from `main`, run:

```sh
gh workflow run lean_action_ci.yml --ref main -f publish_docs=true
```

To build selected modules explicitly:

```sh
lake build PiDisjunctivity.Definitions PiDisjunctivity.BlockValue \
  PiDisjunctivity.Digits PiDisjunctivity.Disjunctivity PiDisjunctivity.Cylinders \
  PiDisjunctivity.Conjectures PiDisjunctivity.OrbitEquivalence PiDisjunctivity.OrbitCriteria \
  PiDisjunctivity.BBP.Series PiDisjunctivity.BBP.Orbit PiDisjunctivity.BBP.Tail \
  PiDisjunctivity.Examples
```

For a quick check of one source file, or to inspect the selected Lean version:

```sh
lake env lean PiDisjunctivity/Definitions.lean
lake env lean --version
```

Open the repository root in VS Code to work with Lean's interactive proof state.
A successful build checks the definitions, theorems, and examples included. The
[implementation status](docs/problem-formulation.md#implementation-status)
records the completed foundations and milestones A, B, and C. The
[review report](docs/formulation-review.md) records the semantic review, actual
axiom lists, dependency inspection, validation results, and remaining limitations.

## Repository guide

- [Standalone paper draft (PDF)](docs/standalone-paper-draft.pdf) and
  [Markdown + LaTeX source](docs/standalone-paper-draft.md): publication-ready
  21-page manuscript synthesizing all 18 standalone Lean 4 modules (20,444 LOC)
  and the Cycles 1–9 + Wave-3 obstruction/rigidity-collapse map.
- [M4 handoff](docs/m4-handoff.md) and [research log](docs/research-log.md):
  authoritative current status and chronological cycle/formalization records.
- [Document responsibilities](docs/proof-workflow.md#records-and-project-memory):
  authoritative records, project memory, and handoff conventions.
- [Session entry point](docs/proof-attempt-session-prompt.md): current instructions
  and historical prompt archive.
- [Dependencies and trust](docs/dependencies-and-trust.md): permitted libraries,
  pins, proof checking, and statement-review boundaries.
- [Problem formulation](docs/problem-formulation.md) and
  [foundations plan](docs/foundations-plan.md): original problem and verification.
- [Library root](PiDisjunctivity.lean) and [Test.lean](Test.lean): exported modules
  and executable type/axiom audits; declaration details are in the blueprint.

## License

This project is licensed under the [MIT License](LICENSE).
Lean source files use `SPDX-License-Identifier: MIT` with copyright and author
headers. The header style linter is enabled and configured to check that license
line.
