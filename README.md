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

**Paper manuscript (historical Wave-3 snapshot):** For a self-contained
synthesis of **18 standalone Lean 4 modules (20,444 LOC)** and the earlier
Cycles 1–9 + Wave-3 structural obstruction map, see the
**[Standalone Paper Draft (PDF, 21 pp.)](docs/standalone-paper-draft.pdf)**
([Markdown + LaTeX source](docs/standalone-paper-draft.md)) — *Multi-Prime
Smooth BBP Normality and the Structural Obstruction Map for Bailey–Crandall
Rational Orbits: A Lean 4 Formalization and Rigidity Analysis*.

Across **66 Lean 4 + Mathlib (`v4.37.0-rc1`) modules under `PiDisjunctivity/`
(47,054 LOC)** wired (65 directly plus `Stoneham/PlateauHelpers.lean`
transitively) by [PiDisjunctivity.lean](PiDisjunctivity.lean), verified
with **zero `sorry`**, **zero custom axioms**, and **448 guarded `#print axioms`
checks** in [Test.lean](Test.lean) (the authoritative executable inventory, all
strictly within `[propext, Classical.choice, Quot.sound]`), the repository
establishes four complementary bodies of work:

1. **Foundations, BBP-free root orbit criteria & core BBP infrastructure (37 modules, 6,636 LOC):**
   - Root problem formulation and BBP-independent equivalences between
     `IsDisjunctive 16 Real.pi`, hexadecimal orbit closure, open-interval late
     visitation $H(\pi)$, and fixed nonzero rational-affine transforms
     $H((r : \mathbb{R})\pi + (s : \mathbb{R})) \iff H(\pi)$ for fixed
     $r, s \in \mathbb{Q}, r \neq 0$ ([Definitions.lean](PiDisjunctivity/Definitions.lean),
     [Conjectures.lean](PiDisjunctivity/Conjectures.lean),
     [OrbitEquivalence.lean](PiDisjunctivity/OrbitEquivalence.lean),
     [OrbitCriteria.lean](PiDisjunctivity/OrbitCriteria.lean),
     [AffineOrbit.lean](PiDisjunctivity/AffineOrbit.lean)).
   - Unconditional BBP series identity, exact recurrence-to-orbit bridge
     ($H(\pi) \iff V$, where `V` asserts arbitrarily late visits of the
     zero-initialized recurrence $y_0 = 0,\; y_{n+1} = \operatorname{fract}(16 y_n + A(n))$
     at index $n + 1$ to every nonempty open $(a, b) \subseteq [0, 1]$, via
     `fract_pow_mul_pi_eq_bbpRecurrence_add_bbpTail` and `tendsto_bbpTail`),
     odd denominators, shifted tail moments/shadows, and conditional
     rational-grid discrepancy criteria (`BBP/*`, `PrimeGrid17.lean`,
     `ShiftedGrid.lean`, `RationalHexOrbit.lean`,
     `FiniteWordDiscrepancy.lean`, `RationalGridDiscrepancy.lean`,
     `RationalLock.lean`, `Examples.lean`).
2. **Standalone positive normality & Weyl-free disjunctivity theorems (13 modules, 15,597 LOC):**
   - **Unconditional multi-prime normality, sharp Stoneham dichotomy, infinite-prime growing-$S(N)$ & two-tier $e_p = 1$ squarefree-prime BBP (`PiDisjunctivity/Stoneham/`, 12 modules, 14,913 LOC):**
     Elementary incomplete geometric exponential-sum power saving for all
     $S$-smooth moduli $M$ and lengths $L \ge M^\delta$ (via simultaneous
     Lifting-the-Exponent polynomialization, ultrametric leading-denominator
     bounds, and Vaughan Lemma 2.4 Weyl differencing), proving unconditional
     base-$b$ normality and `IsDisjunctive` for every $S$-smooth BBP constant
     $\theta_{\mathrm{smooth}}(b; S)$ (for finite nonempty $S$ consisting of
     primes coprime to $b$), every finite additive/positive-weighted
     sum of Stoneham constants with `PairwiseMultIndep` or dependent prime-power
     bases $c_r = p_r^{a_r}$, **infinite-prime** growing-smoothness BBP
     constants $\theta_{\mathrm{grow}}(b; y)$—both adaptive
     ([GrowingSmoothBBPNormal.lean](PiDisjunctivity/Stoneham/GrowingSmoothBBPNormal.lean))
     and with the **explicit computable** threshold
     $y(m) = \max(\mathrm{minFac}(b+1), \lfloor \log_2\log_2\log_2 m \rfloor)$
     ([ExplicitGrowingSmoothBBP.lean](PiDisjunctivity/Stoneham/ExplicitGrowingSmoothBBP.lean))—and
     **two-tier smooth + $e_p = 1$ squarefree-prime BBP** constants
     ([TwoTierSquarefreeBBPNormal.lean](PiDisjunctivity/Stoneham/TwoTierSquarefreeBBPNormal.lean),
     crossing the $e_p = 1$ cliff for all $n_j \ge Q_j^{3+\varepsilon}$ via
     AP-splitting + adaptive Weyl degree $d$) in every base $b \ge 2$, together
     with the explicit $b = 2, g = 247 = 13 \cdot 19$ positive 4-term
     non-normal counterexample
     ([WeightedStonehamDichotomy.lean](PiDisjunctivity/Stoneham/WeightedStonehamDichotomy.lean))
     proving `PairwiseMultIndep` is sharp for composite bases.
   - **Weyl-free one-sided BBP disjunctivity without normality ([OneSidedBBPDisjunctivity.lean](PiDisjunctivity/OneSidedBBPDisjunctivity.lean), 684 LOC):**
     Proves `IsDisjunctive 16 dipole17BBPConst` and
     `¬ IsNormalInBase 16 dipole17BBPConst` for a positive irrational BBP
     constant with zero `WeylDifferencing` modules in its transitive project
     closure.
3. **Active M4 reductions, sharp irrational Thue–Morse threshold & supercritical `271 / 4352` subshift criteria, accelerated $5$-adic shadows, exceptional-direction lifts, two-order height rigidity & cross-anchor block-steering obstruction (2026-12-25 / 2026-12-26 unified process Cycles 1–11 accepted — 9 modules in `PiDisjunctivity/BBP/`, 17,016 LOC):**
   - **Permitted dyadic shifts, multi-shift non-collapse, sharp irrational Thue–Morse threshold & supercritical `271 / 4352` depth-one criteria ([DyadicComparison.lean](PiDisjunctivity/BBP/DyadicComparison.lean), [MultiShiftNonCollapse.lean](PiDisjunctivity/BBP/MultiShiftNonCollapse.lean), [ThueMorseThreshold.lean](PiDisjunctivity/BBP/ThueMorseThreshold.lean), [ThueMorseSubshift.lean](PiDisjunctivity/BBP/ThueMorseSubshift.lean)):**
     Proves `↔` equivalence with `V` on sparse `2^s + J_s` windows and for
     every finite integer weight vector $u : \operatorname{Fin} d \to \mathbb{Z}$
     with $M_u = \sum u_j 16^j \neq 0$; separates two specific linear
     combinations from rational-sum avoiding models outside $(1/18, 17/18)$
     ($S_{n+1}^{(4C)} - S_n^{(4C)}$ for $n \ge 1$ and
     $S_{n+3}^{(F)} - S_n^{(F)}$ for $n \ge 15$); kernel-checks (`Traction-Ladder Rung 2`,
     explicitly distinct from `V`, zero `WeylDifferencing` imports;
     [m4-thuemorse-threshold.md](docs/m4-thuemorse-threshold.md)) the **sharp
     universal irrational threshold** $\tau_{\mathrm{TM}} = 15 \sum_{j \ge 0} t_j 16^{-(j+1)} \approx 0.0622701682$
     ($1/17 < 255/4096 < 16/257 < \tau_{\mathrm{TM}} < 271/4352 < 1/16$), sharp at
     $\tau_{\mathrm{TM}} \notin \mathbb{Q}$, together with the quantified
     critical carry-block implication
     $(\operatorname{Irrational}(x) \land A(x)) \implies \forall k \ge 1,\; \exists S_k,\; \forall j,\; \lVert(16^{2^{k-1}} + 1) 16^{S_k + j 2^k} x\rVert_{\mathbb{R}/\mathbb{Z}} \le 16^{-2^{k-1}}$
     and its contrapositive BBP-prefix criterion; and kernel-checks in Cycle 11
     ([m4-thuemorse-subshift.md](docs/m4-thuemorse-subshift.md)) the minimal
     Thue–Morse subshift $\Omega_{\mathrm{TM}}$ (`isInTMSubshift`, injective
     irrational `tmHexVal`, balanced `{0, F}` pair-alternation + necessary
     $\Omega_{\mathrm{TM}}$ $\omega$-limit consequences vs. `lacunaryHexZeroFConst`),
     sharp one-sided
     asymmetric thresholds $(a, 1 - \tau_{\mathrm{TM}})$ and $(\tau_{\mathrm{TM}}, b)$,
     and the **supercritical $\tau' < 271/4352$ depth-one circle-norm dichotomy**
     eliminating both $+\varepsilon$ and the parity quantifier via cofinal hits of
     $D_s = \operatorname{ratCircleNorm}(17 S_s^{(A)} + A(s + 1))$ in
     $[15/256, 1/16]$ or $\ge 271/4096$ (`222 / 247` certified BBP hits on
     $13 \le s \le 259$).
   - **Accelerated $5$-adic shadows, collision-to-`V` bridge, uniform $O_I(1)$ exceptional-direction lifts, two-order height rigidity & cross-anchor block-steering obstruction ([AcceleratedFiveAdicShadow.lean](PiDisjunctivity/BBP/AcceleratedFiveAdicShadow.lean), [CollisionVisitationBridge.lean](PiDisjunctivity/BBP/CollisionVisitationBridge.lean), [ExceptionalDirectionLift.lean](PiDisjunctivity/BBP/ExceptionalDirectionLift.lean), [TwoOrderHeightRigidity.lean](PiDisjunctivity/BBP/TwoOrderHeightRigidity.lean), [CrossAnchorObstruction.lean](PiDisjunctivity/BBP/CrossAnchorObstruction.lean)):**
     Formalizes Borel–Laplace integral shadows $R_{N,k}$ with Euler-cover-free
     denominator factorization $Q_{N_r,k} = \operatorname{den}(R_{N_r,k}) = 5^{2r+k} D_{N_r,k}$
     ($\gcd(D_{N_r,k}, 10) = 1$) and $< 1/5^k$ complete-period discrepancy at
     $N_r = (5^{2r} - 1)/8$ for $r \ge 1$ and $2k \le N_r + 1$; conditional
     sufficiency for `V` of the (still-open) cofinal arbitrarily-small-exponent
     collision hypothesis ($\forall \varepsilon > 0,\; \forall r_0,\; \exists r \ge r_0,\; \operatorname{ratHexNearCollisionCount}(R_{N_r, k_r}, L_r, H_r) \le L_r^{1+\varepsilon}$
     at $k_r = \lfloor N_r/2 \rfloor$, $L_r = \lfloor N_r/5 \rfloor$,
     $H_r = 16^{\lfloor \log_{16} L_r \rfloor}$) plus an unconditional
     $O(L \log L)$ slope-averaged first-moment bound; closed-form $\mathbb{Q}$
     Pochhammer steps; $(r, Y)$-uniform $O_I(1)$ fixed-hole Fourier/Fejér
     exceptional-direction lists mod $5^{2r}$ paired with the projectively
     compatible $5$-adic primary direction tower `bbpPrimaryDir`
     ($a_{r+1} \equiv a_r \pmod{5^{2r}}$), reducing `V` to cofinal
     non-membership of $a_r$ in the exceptional list of the complementary
     residual $Y_r = R_{N_r, k_r} - a_r / 5^{2r}$; Cycle 7's two-kernel
     $(A, 4C)$ integral split plus actual-BBP inherited and complementary
     $5^{2s}$-decimation finite-cutoff upper bounds (closing and suspending the
     5-model logarithmic valuation-matrix pilot), window-accurate two-order
     $(34, 35) \cdot 5^{2r-4}$ $5$-adic determinant ($v_5(\Delta_r) = 1$,
     $\Delta_r / 5 \in \mathbb{Z}_{(5)}^\times$) proving conditional
     bounded-height coefficient uniqueness on $\operatorname{span}\{4C, A - 4C\}$
     for $5$-integral $(u, w)$ matching both normalized measurements mod $5^s$
     under $2 H < 5^{s - 1}$, and the all-order $\bmod\,5^{2r+1}$
     normalized-measurement growing-height twist obstruction
     $4C + 3^{-4 \cdot 5^{2r-1}}(A - 4C)$
     ([m4-two-order-height-rigidity.md](docs/m4-two-order-height-rigidity.md));
     and Cycle 8's Pascal shift/order tautology, $1\mathrm{D}$ homogeneous
     kernel reconstruction + fixed-degree $\mathbb{Q}(m)$ step-$0$ uniqueness,
     PNT-free partial-fraction block modulus bound $B_L > \max(145, 8 L) \cdot 16^L$
     ($L \ge 15$), and single-series global multi-anchor block-steering
     obstruction `globalCrossAnchorCoeff` / `globalCrossAnchorReal` refuting the
     coherent single-series relaxation ($S'_0 = 47/15$, $S'_{n+1} = 16 S'_n + M(n + 1)$,
     $X_0 = S'_{N_r}$, matching $0 \le k < N_r - 2 L_r$ Pochhammer steps,
     all-order $\bmod\,5^{2r+1}$ measurement-difference congruences,
     `bbpPrimaryDir r`, and $D' \mid 3^k U_{N_r}$ while avoiding $(1/16, 15/16)$
     across $0 \le i < L_r$ at every $r \ge 2$;
     [m4-cross-anchor-obstruction.md](docs/m4-cross-anchor-obstruction.md);
     suspending Priority 3 at `R_same = 2`, followed by Cycle 9's Carbon-executed
     `(S1)` `Gate 0`–`Gate 1` period-integral probe, sharp irrational
     $\delta < \tau_{\mathrm{TM}} \approx 0.0622701682$ `Rung 2` & `(S2)` + `(S1-D)`
     single-return roadmap updates, and 9-Cycle Process Review in
     [m4-non-bbp-candidate-bases.md §5](docs/m4-non-bbp-candidate-bases.md#5-research-cycle-9-level-25-basis-point-audit-executed-s1-gate-1-probe-and-narrowed-s2--s3-queue-2026-12-26-utc)
     and [retrospective-2026-12-26-m4-cycle9.md](docs/retrospectives/retrospective-2026-12-26-m4-cycle9.md),
     independently accepted across 4 `gpt-6.3-astra` passes).
4. **Pre-compiled avoiding countermodels & rigidity-collapse formalizations (7 modules, 7,805 LOC):**
   - **Hausdorff moment rigidity (`PiDisjunctivity/Moments/`, 2 modules, 928 LOC):**
     Chebyshev–Hausdorff width bound $U_m - L_m \le 4^{1-m} c_0$ with
     finite-prefix finiteness for $\rho < 2$
     ([HausdorffChebyshev.lean](PiDisjunctivity/Moments/HausdorffChebyshev.lean)),
     and elementary Leibniz collapse from fixed polynomial denominators
     $Q(n) c_n \in \mathbb{Z}$ to $c_n \in \mathbb{Q}(n)$
     ([HausdorffLeibnizCollapse.lean](PiDisjunctivity/Moments/HausdorffLeibnizCollapse.lean)).
   - **Avoiding rational-orbit countermodels & Wall-C arithmetic (5 modules in `PiDisjunctivity/BBP/`, 6,877 LOC):**
     Uncountable altered-seed Cantor countermodels with exact BBP forcing $A(n)$
     ([AlteredSeedCountermodel.lean](PiDisjunctivity/BBP/AlteredSeedCountermodel.lean));
     arbitrary-$K$-monotone odd-polynomial-denominator ($O(n^{2K+8})/O(n^{2K+6})$)
     cancelling-dipole countermodels avoiding $>92.4\%$ of $[0, 1)$
     ([CancellingDipoleCountermodel.lean](PiDisjunctivity/BBP/CancellingDipoleCountermodel.lean));
     global $C^r(\mathbb{Z}_2)$ exact $2$-adic isometries with odd $3$-power
     polynomial denominators $O(n^{r+K+3})$
     ([TwoAdicSmoothCountermodel.lean](PiDisjunctivity/BBP/TwoAdicSmoothCountermodel.lean));
     unconditional all-$n$ $5$-adic non-cancellation on actual BBP $A(n)$
     ([FiveAdicNonCancellation.lean](PiDisjunctivity/BBP/FiveAdicNonCancellation.lean));
     and [WallCAvoidingModels.lean](PiDisjunctivity/BBP/WallCAvoidingModels.lean),
     formalizing null-BBP $4 C(n)$ (avoiding $>97.5\%$, with prime-compression
     non-vanishing $C_{h,\ell}^{(4C)} \neq 0$ for all $1 \le \ell \le 7$ and for
     $\ell = 0, h \ge 1$, plus $(4n+3, 8n+7]$ top-octave primorial divisibility),
     completely monotone $F(n)$ (avoiding outside $(31/350, 11/21)$, with
     $(\max(7, 4n+7), 8n+7]$ top-octave primorial divisibility), and mirror
     forcing $-A^-(n) = A(n) - 4C(n)$ (summing to $\pi$ with disjoint
     $3 \bmod 4$ top-octave prime support).

### Pre-compiled multi-gate countermodel filter & basis-point audits (for $\pi$-disjunctivity and formal/AI proof search)

A recurring risk in open-problem formalization and AI-assisted theorem proving
is investing thousands of lines of Lean in a plausible intermediate reduction
before noticing that a countermodel satisfies every retained premise, or
remaining locked inside one coordinate representation merely because a large
formal API already exists for it.

To address both risks, this project uses a **two-layer pre-formalization
screening procedure**—see the standalone technical briefing
**[multi-gate-filter-briefing.md](docs/multi-gate-filter-briefing.md)** for a
selected Lean declaration map, worked `Gate 0`/Gate-1 eliminations, and
adaptation patterns (no formal peer-reviewed methodology paper or unifying
wrapper module has been written yet; see the
[deferred paper & companion-artifact plan](docs/standalone-paper-draft.md#deferred-publication-and-companion-artifact-plan)):

1. **Pre-compiled 4-Gate Countermodel Filter ([m4-cross-field-discovery-program.md](docs/m4-cross-field-discovery-program.md#2-mandatory-4-gate-countermodel-filter)):**
   Candidate invariants and proof sketches under the discovery program are
   required to address four pre-cached negative-control classes on paper (with
   any inapplicable screen explicitly explained) before Lean formalization:
   - **Gate 1 (Wall-C & rational-orbit impostors):** Rational-forcing series
     $4C(n)$ (sum $0$, avoiding $>97.5\%$, identical top-octave $1 \bmod 4$
     pole-survival behavior) and completely monotone $F(n)$, telescoping
     $A_*(n)$, altered-seed Cantor orbits, odd-denominator $K$-monotone
     dipoles, $C^r(\mathbb{Z}_2)$ isometries, finite-scale twists ($R_B$,
     $\tilde{R}_B$), and carry-free $\mathbb{F}_2((T^{-1}))$ Countermodel **2E**.
   - **Gate 2 (Generic missing-word Cantor points $\xi \in 3 + K_w$, paper-level external theorems):**
     Under published metric theorems on self-similar fractal measures
     (Kleinbock–Lindenstrauss–Weiss, Weiss, Host, Hochman–Shmerkin,
     Mosquera–Shmerkin; see [m4-non-shadow-obstructions.md](docs/m4-non-shadow-obstructions.md)),
     $\mu_w$-almost every hex-word-avoiding point $\xi \in 3 + K_w$ has
     irrationality exponent $\mu(\xi) = 2$, Mahler $S$-number exponents
     $w_d(\xi) = d$ for all $d \ge 1$, normality in every non-power-of-$2$
     integer base, and $\xi^2$ normal in every integer base. Separately, for
     each fixed countable subfield $F \subset \mathbb{C}$ with
     $\pi \notin \overline{F}^{\,\mathrm{alg}}$, $\mu_w$-almost every
     $\xi \in 3 + K_w$ also satisfies $\xi \notin \overline{F}^{\,\mathrm{alg}}$—ruling
     out single-invariant Diophantine or marginal non-power-of-$2$ cross-base
     normality arguments.
   - **Gate 3 ($\mu = 2$ automatic & low-complexity models):** $2$-automatic
     series with $\mu = 2$ (Thue–Morse $\tau_{\mathrm{TM}} \in (1/17, 1/16)$,
     Kempner, paperfolding, Rudin–Shapiro, Baum–Sweet) and positive-characteristic
     period analogues ($\Pi_q^{-1}$).
   - **Gate 4 (Measure-to-point gap):** Atomless fractal measures $\mu_w$ on
     $3 + K_w$, screening out ergodic/Fourier-decay bounds that hold only
     $\mu_w$-almost everywhere without pinning the single deterministic point $\pi$.
2. **Level `2.5` Basis-Point Audits & `Gate 0`–`Gate 3` Cost Funnel ([meta-proof-plan.md](docs/meta-proof-plan.md#basis-point-audits-and-bounded-multi-basis-exploration), [m4-non-bbp-candidate-bases.md](docs/m4-non-bbp-candidate-bases.md)):**
   Separates **logical equivalence** ($T \iff V$) from **proof-search
   tractability** under bounded compute, pairing a provisional, unmeasured,
   reversible `K = 2` (~80/20 Primary + Scout) pilot with a four-stage gate
   funnel:
   - **`Gate 0` (single-pass paper litmus filter; provisional, unmeasured ~2–5% cycle-cost estimate):**
     Tests candidate bases against pre-cached impostors while explicitly
     distinguishing *(i) target-domain counterexamples* satisfying every premise
     of a claim, *(ii) frame-specific countermodels* defeating a restricted
     mechanism (such as $4C(n)$ summing to $0$), and *(iii) cross-domain
     analogues* (such as positive-characteristic $\Pi_q^{-1}$) that motivate
     scrutiny without automatically refuting a real-number theorem.
   - **`Gate 1` (exact-arithmetic scale & dispersion probe, zero Lean) $\to$ `Gate 2` (adversarial paper bridge leaving at most one non-conjunctive, non-reformulative obligation with new $\pi$ leverage) $\to$ `Gate 3` (Lean 4 formalization)**,
     governed by symmetric route-stopping triggers with no sunk-cost immunity
     for the incumbent frame.

**Intended usefulness beyond $\pi$-disjunctivity (provisional methodology, not benchmarked):**
- **Early paper-level falsification before Lean spend:** Turns known domain
  obstructions into structured negative-control substitutions before investing
  in large formalization layers.
- **Structured guardrail against framing bias in AI proof search:** Aims to
  counteract the tendency of autoregressive models and growing formal libraries
  to over-invest in whichever coordinate representation already has the largest
  local API—using basis-point audits, clean-room scouts, symmetric demotion
  triggers, and a plain-English Frame Card ([m4-handoff.md](docs/m4-handoff.md))
  to balance persistence against alternative representations.
- **Kernel-checked negative-control benchmark suite in Lean 4:** The core
  impostor models, rigidity collapses, and non-separation theorems are
  machine-checked and directly reusable:
  - *Avoiding orbit countermodels:*
    [WallCAvoidingModels.lean](PiDisjunctivity/BBP/WallCAvoidingModels.lean),
    [AlteredSeedCountermodel.lean](PiDisjunctivity/BBP/AlteredSeedCountermodel.lean),
    [CancellingDipoleCountermodel.lean](PiDisjunctivity/BBP/CancellingDipoleCountermodel.lean),
    [TwoAdicSmoothCountermodel.lean](PiDisjunctivity/BBP/TwoAdicSmoothCountermodel.lean).
  - *Wall-A moment-rigidity collapse:*
    [HausdorffChebyshev.lean](PiDisjunctivity/Moments/HausdorffChebyshev.lean),
    [HausdorffLeibnizCollapse.lean](PiDisjunctivity/Moments/HausdorffLeibnizCollapse.lean).
  - *Formalized impostor non-separation & positive discriminators:*
    [AcceleratedFiveAdicShadow.lean](PiDisjunctivity/BBP/AcceleratedFiveAdicShadow.lean)
    (telescoping $A_*(n)$ sharing $5$-adic valuation $-(2r + \lfloor N_r/2 \rfloor)$
    at $r \ge 1$),
    [CollisionVisitationBridge.lean](PiDisjunctivity/BBP/CollisionVisitationBridge.lean)
    (`prime_dvd_bbpAccelShadowRat_den_iff_nullBBP` and
    `nullBBPAccelShadow_all_pairs_collide`, proving that for $N \ge 1, k \le N$,
    $4C$ has identical top-octave $1 \bmod 4$ ($p > 4N + 3$) prime pole-survival
    behavior—including simultaneous cancellation—yet collapses to $\binom{L}{2}$
    near-collisions whenever $2k \le N + 1$ and $16^L (4/15)^k \le 1/H$),
    [MultiShiftNonCollapse.lean](PiDisjunctivity/BBP/MultiShiftNonCollapse.lean)
    (separating $\pi$ from $S_{n+1}^{(4C)} - S_n^{(4C)}$ and
    $S_{n+3}^{(F)} - S_n^{(F)}$ on $(1/18, 17/18)$),
    [ExceptionalDirectionLift.lean](PiDisjunctivity/BBP/ExceptionalDirectionLift.lean)
    (uniform $O_I(1)$ exceptional-direction bounds & compatible $5$-adic lifts),
    [TwoOrderHeightRigidity.lean](PiDisjunctivity/BBP/TwoOrderHeightRigidity.lean)
    (two-order $5$-adic conditional bounded-height rigidity under $2 H < 5^{s-1}$
    vs. all-order $\bmod\,5^{2r+1}$ normalized-measurement growing-height twist
    collapse),
    [CrossAnchorObstruction.lean](PiDisjunctivity/BBP/CrossAnchorObstruction.lean)
    (shift/order tautology, $1\mathrm{D}$ homogeneous kernel reconstruction, and
    single-series global multi-anchor block-steering $(1/16, 15/16)$ window
    collapse), and
    [ThueMorseThreshold.lean](PiDisjunctivity/BBP/ThueMorseThreshold.lean)
    (sharp irrational $\delta < \tau_{\mathrm{TM}} \approx 0.0622701682$
    central-interval ceiling, extremal irrationality/avoidance of
    $\tau_{\mathrm{TM}}$, and quantified critical carry-block contrapositives), and
    [ThueMorseSubshift.lean](PiDisjunctivity/BBP/ThueMorseSubshift.lean)
    (minimal Thue–Morse subshift $\Omega_{\mathrm{TM}}$, `lacunaryHexZeroFConst`
    separation, sharp one-sided thresholds, and supercritical `271 / 4352`
    parity-free zero-$\varepsilon$ BBP criteria).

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
The [M4 handoff](docs/m4-handoff.md) records the Plain-English Frame Card, the
active 2026-12-25 / 2026-12-26 unified-process Cycles 1–11 status (Cycles 1–10
accepted, Cycle 11 pending independent changed-file review), and earlier Cycles
1–9 / Wave-2–4 formalizations. B3 is accepted; universal visitation remains open.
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
4. **Sharp irrational Thue–Morse ceiling (`Rung 2`), critical carry-block gateway, & non-BBP `Gate 0`–`Gate 3` scouts:**
   With BBP local-invariant relaxations frozen at `R_same = 2` after Cycle 8's
   global multi-anchor block-steering obstruction ([m4-cross-anchor-obstruction.md](docs/m4-cross-anchor-obstruction.md))
   and Cycle 9's Level `2.5` Basis-Point Audit ([retrospective-2026-12-26-m4-cycle9.md](docs/retrospectives/retrospective-2026-12-26-m4-cycle9.md)),
   Cycle 10 kernel-checked the sharp universal irrational central-interval
   threshold $\delta < \tau_{\mathrm{TM}} \approx 0.0622701682$ and quantified
   critical carry-block contrapositives in
   [ThueMorseThreshold.lean](PiDisjunctivity/BBP/ThueMorseThreshold.lean)
   ([m4-thuemorse-threshold.md](docs/m4-thuemorse-threshold.md), explicitly
   distinct from `V`) while parking both standalone `(S1)` common-window
   dispersion and two-denominator `(S2) + (S1-D)` single-return period
   constructions at `Gate 1` ([m4-non-bbp-candidate-bases.md §§5–6](docs/m4-non-bbp-candidate-bases.md#6-research-cycle-10-s2--s1-d-single-return-gate-1-refutation-and-cycle-11-s3-subshift-scout-queue-2026-12-26-utc));
   Cycle 11 tests balanced $\{0, \mathrm{F}\}$ pair alternation, $\Omega_{\mathrm{TM}}$
   subshift closure ($S_k^{\min} < 2^k$) vs. excess minimal desubstitution offsets
   $\sup_k (S_k^{\min} - 2^k)$ (`(S3)`), and depth-$k = 1$ BBP prefix parity exceedance.

## What this repository contains (concise map)

```text
pi-disjunctivity/
├── PiDisjunctivity.lean              # Root export (65 direct imports + PlateauHelpers transitively)
├── Test.lean                         # Executable audit: 448 #print axioms guards + concrete examples
├── PiDisjunctivity/                  # 66 Lean 4 + Mathlib modules (47,054 LOC, 0 sorry)
│   ├── Definitions.lean              # baseDigit, IsDisjunctive
│   ├── Conjectures.lean              # Open conjecture propositions (defined without axioms)
│   ├── BlockValue.lean, Digits.lean, Disjunctivity.lean, Cylinders.lean
│   ├── OrbitEquivalence.lean, OrbitCriteria.lean, AffineOrbit.lean
│   ├── PrimeGrid17.lean, ShiftedGrid.lean, RationalHexOrbit.lean
│   ├── FiniteWordDiscrepancy.lean, RationalGridDiscrepancy.lean, RationalLock.lean
│   ├── OneSidedBBPDisjunctivity.lean # Weyl-free disjunctive non-normal BBP constant (684 LOC)
│   ├── Examples.lean                 # Concrete hexadecimal digit examples
│   ├── BBP/                          # BBP series, orbit bridge, 5-adic lifts, & countermodels:
│   │   ├── Series.lean, Orbit.lean, Tail.lean, TailAsymptotics.lean, ...
│   │   ├── DyadicComparison.lean, MultiShiftNonCollapse.lean
│   │   ├── ThueMorseThreshold.lean           # Cycle 10 sharp irrational tau_TM & carry blocks (1,785 LOC)
│   │   ├── ThueMorseSubshift.lean            # Cycle 11 Omega_TM subshift & supercritical 271/4352 (2,657 LOC)
│   │   ├── AcceleratedFiveAdicShadow.lean    # Cycle 4 5-adic Borel shadows & 1/5^k grids (1,467 LOC)
│   │   ├── CollisionVisitationBridge.lean    # Cycle 5 collision-to-V bridge & 4C collapse (2,196 LOC)
│   │   ├── ExceptionalDirectionLift.lean     # Cycle 6 O_I(1) exceptional lists & 5-adic lifts (1,909 LOC)
│   │   ├── TwoOrderHeightRigidity.lean       # Cycle 7 5^(2s)-decimation & two-order rigidity (2,820 LOC)
│   │   ├── CrossAnchorObstruction.lean       # Cycle 8 shift/order tautology & block steering (3,363 LOC)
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
│   ├── multi-gate-filter-briefing.md # Standalone briefing: 4-Gate Filter, Lean map, & Basis Audits
│   ├── standalone-paper-draft.pdf    # Rendered publication-ready manuscript (PDF, 21 pp.)
│   ├── standalone-paper-draft.md     # Paper draft Markdown + LaTeX source + deferred filter paper plan
│   ├── m4-handoff.md                 # Authoritative current status, Frame Card, & Cycles 1–11 summary
│   ├── meta-proof-plan.md            # Research strategy, Basis-Point Audits, & Gate 0–3 funnel
│   ├── m4-non-bbp-candidate-bases.md # Ranked non-BBP candidate bases (S1)–(S3) & Gate 0–1 outcomes
│   ├── m4-thuemorse-subshift.md          # Cycle 11 Omega_TM subshift, 271/4352 criteria & (S3) Gate 1
│   ├── m4-thuemorse-threshold.md         # Cycle 10 sharp irrational tau_TM & (S2)+(S1-D) Gate 1 screen
│   ├── m4-cross-anchor-obstruction.md    # Cycle 8 shift/order tautology & multi-anchor steering
│   ├── m4-two-order-height-rigidity.md   # Cycle 7 5^(2s)-decimation & two-order 5-adic rigidity
│   ├── m4-exceptional-direction-lifts.md # Cycle 6 O_I(1) exceptional lists & 25-decimation
│   ├── m4-collision-visitation-bridge.md # Cycle 5 collision-to-V bridge & 5^(2r-1) chord slopes
│   ├── m4-accelerated-5adic-shadows.md   # Cycle 4 Borel-Laplace 5-adic shadows & 1/5^k grids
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
└── tests/                            # Offline Python unit tests for process/doc tooling (39 tests)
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
  [Markdown + LaTeX source](docs/standalone-paper-draft.md): historical Wave-3
  21-page manuscript snapshot synthesizing 18 standalone Lean 4 modules
  (20,444 LOC) and the earlier Cycles 1–9 + Wave-3 obstruction/rigidity-collapse
  map (plus the deferred multi-gate filter paper plan).
- **[Pre-compiled multi-gate filter & Basis-Point Audit briefing](docs/multi-gate-filter-briefing.md)**
  (with operational details in
  [m4-cross-field-discovery-program.md](docs/m4-cross-field-discovery-program.md#2-mandatory-4-gate-countermodel-filter),
  [meta-proof-plan.md](docs/meta-proof-plan.md#basis-point-audits-and-bounded-multi-basis-exploration),
  and [ranked non-BBP candidate bases](docs/m4-non-bbp-candidate-bases.md)):
  self-contained reader-facing overview of pre-formalization negative-control
  screening, worked eliminations, framing-bias guardrails, and exact Lean 4
  declaration links.
- [M4 handoff](docs/m4-handoff.md) and [research log](docs/research-log.md):
  authoritative current status (including the Plain-English Frame Card and
  Cycles 1–11) and chronological cycle/formalization records.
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
