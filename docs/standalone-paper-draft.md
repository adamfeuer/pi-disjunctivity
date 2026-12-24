# Multi-Prime Smooth BBP Normality and the Structural Obstruction Map for Bailey–Crandall Rational Orbits: A Lean 4 Formalization and Rigidity Analysis

**Author:** Adam Feuer
**Repository Toolchain:** Lean 4 + Mathlib `v4.37.0-rc1`
**Keywords:** Base-$b$ normality, Stoneham constants, BBP-type formulas, incomplete exponential sums, Lifting the Exponent, Weyl differencing, Hausdorff moment problem, $p$-adic regularity, Bailey–Crandall Hypothesis A, formal verification in Lean 4
**MSC 2020:** 11K16, 11L07, 11J81, 11Y60, 44A60, 68V15

---

## Abstract

Bailey and Crandall's Hypothesis A reduces the base-$16$ normality (and hence hexadecimal disjunctivity) of $\pi$ to the equidistribution of the zero-initialized rational-forcing orbit $y_{n+1} = \{16 y_n + A(n)\}$ driven by the BBP rational function $A(n) = \frac{4}{8n+1} - \frac{2}{8n+4} - \frac{1}{8n+5} - \frac{1}{8n+6}$. While hexadecimal disjunctivity of $\pi$ and Hypothesis A for any non-lacunary irrational BBP constant remain completely open, this paper develops two complementary, self-contained contributions—backed by **15 kernel-checked Lean 4 + Mathlib (`v4.37.0-rc1`) modules totaling 14,641 lines of code** with zero `sorry` and strictly standard axioms (`[propext, Classical.choice, Quot.sound]`).

**Part I (Positive Theory):** We prove an elementary multi-prime incomplete geometric exponential-sum bound (**Theorem A**) for arbitrary $S$-smooth moduli $M = \prod_{r=1}^s p_r^{e_r}$ coprime to $b \ge 2$ over intervals of length $L \ge M^\delta$ ($\delta \in (0, 1]$), combining simultaneous Lifting-the-Exponent polynomialization (including $p = 2$ and prime-order resonances), strict ultrametric non-cancellation of the degree-$d$ leading denominator, and Vaughan's exact-rational Weyl differencing—without Bourgain–Chang sum-product machinery. As applications (**Theorem B**), we establish unconditional base-$b$ normality and disjunctivity for: (1) every $S$-smooth BBP constant $\theta_{\mathrm{smooth}}(b; S) = \sum_{m \in \mathcal{S}(S)} m^{-1} b^{-m}$, via a Smallest-Prime Non-Cancellation Lemma; and (2) every finite additive sum $\sum_{r=1}^s \alpha_{b, c_r}$ of Stoneham constants with pairwise multiplicatively independent $c_1, \dots, c_s \ge 2$ coprime to $b$, via a Strict Slope-Dominance Non-Cancellation Lemma. We then locate the exact five-regime phase-transition cliff separating fixed-$s$ smooth BBP constants from dense-prime BBP constants such as $\log 2$ and $\pi$.

**Part II (Obstruction & Rigidity-Collapse Map):** We chart the exact boundary between avoiding rational-orbit countermodels and global rationality across the three walls surrounding Hypothesis A. We construct (and formalize in Lean 4) avoiding countermodels with: (i) exact BBP forcing $A(n)$ and an uncountable Cantor family of altered seeds; (ii) zero-initialized rational orbits, strictly odd polynomial denominators $O(n^{2K+8})$, exact BBP decay $\frac{15}{64 n^2}$, arbitrary finite $K$-monotonicity, and permanent interval avoidance via $(16^r + 1)$ cancelling dipoles (with paper-level transcendence and exact irrationality exponent $\mu(\theta) = 2$); and (iii) global $C^r(\mathbb{Z}_2)$ exact $2$-adic isometries with odd $3$-power polynomial denominators $O(n^{r+K+3})$ via recursive nearest-integer Mahler interpolation. Complementing these countermodels, we prove that **both non-rational global walls collapse completely onto Wall C** ($c_n \in \mathbb{Q}(n)$): Wall A ($K = \infty$ complete monotonicity with polynomial/subexponential denominators) collapses via Chebyshev–Hausdorff width bounds and an elementary Leibniz finite-difference theorem (both Lean-formalized), upgraded on paper to varying denominators $\operatorname{den}(c_n) \le A \rho^n$ ($\rho \le 1.0201$) via Blaschke products and Hilbert's Irreducibility Theorem (sharp at exponential odd denominators $O(n^4 \cdot 16^n)$); Wall B ($2$-adic regularity, paper-level) collapses at $C^{12D+3}(\mathbb{Z}_2)$ and $C^\infty(\mathbb{Z}_2)$ to piecewise rationality (and under global Tate analyticity plus subexponential height to a single global rational function). Inside Wall C itself, we prove (and formalize) unconditional all-$n$ $5$-adic non-cancellation for $A(n)$, avoiding Wall-C models $4 C(n)$ and $F(n)$ whose top-octave primorials and exponential heights ($\log v_{n+1} = 8n + o(n)$) strictly exceed $\pi$'s ($6n + o(n)$), and a mirror forcing $-A^-(n)$ with disjoint $3 \bmod 4$ top-octave support—accompanied by a paper-level closure of auxiliary $2$-adic $H(16)$ five-logarithm transcendence, $G$-function/$2$-Mahler separation, and Cantor-proximity barriers.

---

## 1. Introduction & Summary of Main Results

### 1.1 Problem Statement and Scope

Let $b \ge 2$ be an integer base. A real number $x$ is **disjunctive in base $b$** (`IsDisjunctive b x`) if every finite digit block $w \in \{0, \dots, b-1\}^m$ occurs in the base-$b$ expansion of $x$, and **normal in base $b$** (`IsNormalInBase b x`) if every length-$m$ block occurs with asymptotic frequency $b^{-m}$—equivalently, by Weyl's criterion, if the orbit $(\{b^n x\})_{n \ge 0}$ is equidistributed modulo $1$. Every base-$b$ normal number is base-$b$ disjunctive, and base-$16$ disjunctivity of $\pi$ is equivalent to density of the hexadecimal orbit $\{\{16^n \pi\} : n \in \mathbb{N}\}$ in $[0, 1]$ (`piHexadecimalDisjunctivity_iff_orbitClosure`).

Bailey, Borwein, and Plouffe (1997) discovered the hexadecimal series
$$\pi = \sum_{k=0}^\infty \frac{A(k)}{16^k}, \qquad A(k) := \frac{4}{8k+1} - \frac{2}{8k+4} - \frac{1}{8k+5} - \frac{1}{8k+6}.$$
Writing $S_n := \sum_{k=0}^n 16^{n-k} A(k) \in \mathbb{Q}$ and $R(n) := \sum_{j=1}^\infty 16^{-j} A(n+j) = O(n^{-2})$, the zero-initialized rational orbit
$$y_0 = 0, \qquad y_{n+1} = \{16 y_n + A(n)\} = \{S_n\}$$
satisfies $\{16^n \pi\} = \{y_{n+1} + R(n)\}$ for all $n \ge 0$. Because $R(n) \to 0$, $(y_n)$ and $(\{16^n \pi\})$ share the exact same limit points and equidistribution properties (Lagarias 2001, Theorem 3.1). Bailey and Crandall (2001) formulated **Hypothesis A**: for any rational function $c(n) = P(n)/Q(n)$ with $\deg P < \deg Q$ and no non-negative integer poles, the zero-initialized base-$b$ recurrence $y_{n+1} = \{b y_n + c(n)\}$ either has a finite attractor (corresponding to rational $\theta = \sum c(n) b^{-n}$) or is equidistributed in $[0, 1)$.

> **Explicit Open-Problem Statement.** *Hexadecimal disjunctivity of $\pi$ (`PiHexadecimalDisjunctivity`), base-$16$ normality of $\pi$, and Bailey–Crandall Hypothesis A for every non-lacunary irrational BBP constant (including $\log 2$ and $\pi$) remain **completely open**. Nothing in this paper or its Lean 4 formalization proves—or claims partial proof progress toward—any of these conjectures. In the Lean repository, the open conjectures are strictly isolated in [`PiDisjunctivity/Conjectures.lean`](../PiDisjunctivity/Conjectures.lean) and never appear as axioms.*

Instead, this work establishes **two rigorous, complementary halves**:

1. **Part I (Unconditional Positive Normality Theory, §§2–3):** Completely elementary, kernel-checked proofs of multi-prime incomplete geometric exponential-sum bounds (**Theorem A**) and unconditional base-$b$ normality for all $S$-smooth BBP constants and all finite pairwise-multiplicatively-independent additive sums of Stoneham constants (**Theorem B**), together with the exact five-regime phase-transition cliff explaining why these methods halt before dense-prime BBP constants ($\log 2, \pi$).
2. **Part II (Exact Structural Obstruction & Rigidity-Collapse Map, §§4–6):** A complete classification of the hypotheses separating avoiding rational-orbit countermodels from Bailey–Crandall Hypothesis A across altered seeds, finite $K$-monotonicity, odd polynomial denominators, $C^r(\mathbb{Z}_2)$ $2$-adic isometries, complete monotonicity (**Wall A**), global $\mathbb{Z}_2$-regularity (**Wall B**), and global rational-function forcing (**Wall C**). Both Walls A and B collapse completely onto Wall C, while inside Wall C itself, neither exponential Weil height nor top-octave primorial divisibility nor the full all-primes Sylow tower separates $\pi$'s orbit from permanently avoiding rational-forcing orbits.

### 1.2 Complete Formalization Map and Paper-Level Distinction

To maintain absolute clarity between machine-checked theorems and paper-level results (which rely on complex analysis, Hilbert's Irreducibility Theorem, the $p$-adic Analytic Subgroup Theorem, or external Diophantine theorems not yet in Mathlib `v4.37.0-rc1`), **Table 1** catalogs all 15 kernel-checked Lean 4 modules (Phases A, B + I1 refactor, and C), while **Table 2** lists the paper-level results proved in the owning research documents.

#### Table 1: Complete Lean 4 + Mathlib (`v4.37.0-rc1`) Formalization Map (15 Modules, 14,641 LOC)

Every declaration listed below is verified by the Lean 4 kernel with zero `sorry` and strictly standard axioms `[propext, Classical.choice, Quot.sound]`, enforced by `#guard_msgs (whitespace := lax) in #print axioms` checks in [`Test.lean`](../Test.lean).

| Phase | Paper Reference | Lean 4 Module | Key Formalized Declarations | LOC | Status |
| :---: | --- | --- | --- | ---: | --- |
| **A** | §5.1 (Cycle 8 Thm 2.1) | [HausdorffChebyshev.lean](../PiDisjunctivity/Moments/HausdorffChebyshev.lean) | `shiftedMonicChebyshev_monic_and_degree`, `abs_eval_shiftedMonicChebyshev_le`, `hausdorff_moment_width_le`, `hausdorff_finite_prefix_unique_of_den_lt`, `hausdorff_poly_den_finite` | 378 | Kernel-checked (std. axioms) |
| **A** | §5.1 (Cycle 8 Thm 2.2) | [HausdorffLeibnizCollapse.lean](../PiDisjunctivity/Moments/HausdorffLeibnizCollapse.lean) | `fwdDiff_iter_mul`, `pow_mul_one_sub_pow_le`, `fwdDiff_iter_moment_eq`, `fixed_poly_den_hausdorff_collapse` | 550 | Kernel-checked (std. axioms) |
| **A** | §4.1 (Cycle 3 Thm 4.2) | [AlteredSeedCountermodel.lean](../PiDisjunctivity/BBP/AlteredSeedCountermodel.lean) | `bbpTail_mem_Ioo`, `bbpAlteredRecurrence_avoids_of_safe_orbit`, `cantorAlteredSeed_injective`, `bbpAlteredRecurrence_cantorAlteredSeed_mem_Ioo`, `exists_altered_seed_avoiding_bbpRecurrence` | 449 | Kernel-checked (std. axioms) |
| **A** | §6.1 (Cycle 9 Thm 1.1) | [FiveAdicNonCancellation.lean](../PiDisjunctivity/BBP/FiveAdicNonCancellation.lean) | `bbpPartialSumRat_five_leading_residue`, `bbpPartialSumRat_five_leading_residue_reduced`, `bbpPartialSumRat_padicValRat_five`, `bbpPartialSumRat_den_multiplicity_five`, `bbpPartialSumRat_den_padicValNat_five_eq_sup` | 676 | Kernel-checked (std. axioms) |
| *Subtotal* | *Phase A (4 modules)* | | *11 axiom guards, 12 concrete examples in `Test.lean`* | **2,053** | *0 `sorry`, std. axioms* |
| **B** | §2 (Weyl / Normality) | [Normality.lean](../PiDisjunctivity/Stoneham/Normality.lean) | `eCircle`, `isEquidistributed_of_weyl_criterion`, `isEquidistributed_of_weyl_criterion_pos`, `isNormalInBase_iff_digitBlockFreq`, `isDisjunctive_of_isNormalInBase` | 990 | Kernel-checked (std. axioms) |
| **B** | §2 (Divisor Bounds) | [DivisorBound.lean](../PiDisjunctivity/Stoneham/DivisorBound.lean) | `card_divisors_le_const_mul_rpow`, `prodTupleCount_le_card_divisors_pow`, `sum_prodTupleCount_bound` | 300 | Kernel-checked (std. axioms) |
| **B** | §2 (Vaughan Lem. 2.4) | [WeylDifferencing.lean](../PiDisjunctivity/Stoneham/WeylDifferencing.lean) | `weyl_squaring_step`, `weyl_differencing_iter`, `sum_min_inv_dist_exact_rat`, `weyl_inequality_exact_rat` | 1,332 | Kernel-checked (std. axioms) |
| **B** | §2 (LTE + CRT + Poly.) | [SimultaneousLTE.lean](../PiDisjunctivity/Stoneham/SimultaneousLTE.lean) | `lte_base_step`, `modOne_crt_decomp`, `simultaneous_poly_truncation`, `scaled_leading_den_eq_prod`, `scaled_leading_den_bounds`, `leading_den_bounds` | 947 | Kernel-checked (std. axioms) |
| **B** | §2 (Cycle 5 Thm A) | [MultiPrimeExpSum.lean](../PiDisjunctivity/Stoneham/MultiPrimeExpSum.lean) | `coprime_mul_pow_of_smooth`, `incomplete_geom_expSum_bound`, `incomplete_geom_expSum_power_saving`, `incomplete_geom_expSum_power_saving_Ico` | 758 | Kernel-checked (std. axioms) |
| **I1** | §3 (Shared Helpers) | [PlateauHelpers.lean](../PiDisjunctivity/Stoneham/PlateauHelpers.lean) | `splitIntervals_length`, `sum_Ico_partition_by_list`, `splitIntervals_mem_props`, `rat_add_den_factorization_eq_of_lt`, `rat_sum_den_factorization_lt` | 333 | Kernel-checked (std. axioms) |
| **B** | §3.1 (Cycle 5 Thm B(1)) | [SmoothBBPNormal.lean](../PiDisjunctivity/Stoneham/SmoothBBPNormal.lean) | `smooth_count_le_log_pow`, `smallest_prime_no_cancellation`, `tendsto_weyl_smoothBBP`, `isNormalInBase_smoothBBP`, `isDisjunctive_smoothBBP` | 968 | Kernel-checked (std. axioms) |
| **B** | §3.2 (Cycle 5 Thm B(2)) | [MultiStonehamNormal.lean](../PiDisjunctivity/Stoneham/MultiStonehamNormal.lean) | `PairwiseMultIndep`, `pairwiseMultIndep_of_pairwise_coprime`, `isNormalInBase_multiStonehamSum`, `isDisjunctive_multiStonehamSum`, `isNormalInBase_stonehamConst`, `isNormalInBase_stoneham_add`, `isDisjunctive_stoneham_add` | 1,208 | Kernel-checked (std. axioms) |
| *Subtotal* | *Phase B + I1 (8 modules)* | | *20 axiom guards, 11 concrete examples in `Test.lean`* | **6,836** | *0 `sorry`, std. axioms* |
| **C** | §6.2 (Cycle 9 Thm 1.2) | [WallCAvoidingModels.lean](../PiDisjunctivity/BBP/WallCAvoidingModels.lean) | `nullBBPFour_hasSum_zero`, `nullBBPFourRecurrence_avoids`, `nullBBPFourCompressionConst_ne_zero`, `prod_top_octave_primes_dvd_nullBBPFourPartialSumRat_den`, `wallCFKernel_nonneg`, `wallCFRecurrence_avoids`, `prod_top_octave_primes_dvd_wallCFPartialSumRat_den`, `mirrorBBP_hasSum_pi`, `prod_top_octave_three_mod_four_primes_dvd_mirrorBBPPartialSumRat_den`, `not_prime_dvd_mirrorBBPPartialSumRat_den_of_top_octave_one_mod_four` | 1,990 | Kernel-checked (std. axioms) |
| **C** | §4.2 (Cycle 7 Thm 1.1) | [CancellingDipoleCountermodel.lean](../PiDisjunctivity/BBP/CancellingDipoleCountermodel.lean) | `dipoleForcing_k_monotone`, `dipoleForcing_bbp_asymptotic`, `dipoleForcingRat_den_odd_and_poly`, `dipoleOrbitRat_den_odd_and_poly`, `dipoleForcing_hasSum_cantor`, `dipoleOrbit_avoids`, `dipoleLimit_not_isDisjunctive` | 1,879 | Kernel-checked (std. axioms) |
| **C** | §4.3 (Cycle 8 Thm 1.1) | [TwoAdicSmoothCountermodel.lean](../PiDisjunctivity/BBP/TwoAdicSmoothCountermodel.lean) | `mahlerCoeff_twoAdic_decay`, `mahlerB_twoAdic_isometry`, `mahlerG_twoAdic_isometry`, `mahlerG_den_odd_and_poly`, `mahlerG_k_monotone`, `mahlerG_bbp_asymptotic`, `mahlerG_hasSum_xi`, `twoAdicXi_not_isDisjunctive`, `mahlerOrbit_avoids`, `twoAdicSmoothCountermodel_theorem` | 1,883 | Kernel-checked (std. axioms) |
| *Subtotal* | *Phase C (3 modules)* | | *30 axiom guards, 20 concrete examples in `Test.lean`* | **5,752** | *0 `sorry`, std. axioms* |
| **Total** | **All 15 Modules** | **Phases A + B/I1 + C** | **61 Phase A/B/C axiom guards (263 repo-wide), 43 concrete examples** | **14,641** | **0 `sorry`, strictly std. axioms** |

#### Table 2: Paper-Level Theorems Not Formalized in Lean 4

| Section | Result | Source Document | Reason Paper-Level |
| --- | --- | --- | --- |
| §3.3 | Five-regime phase-transition cliff & Regimes 2–4 asymptotics | [m4-multiprime-bbp-dynamics.md](m4-multiprime-bbp-dynamics.md) | Analytic heuristic (BDG MVT) & PNT asymptotics |
| §4.2–4.3 | Transcendence & $\mu(\theta) = 2$ for Thue–Morse dipole/Mahler limits; Variants A & B; $C^\infty(\mathbb{Z}_2)$ Cor. 1.2 | [m4-rational-orbit-rigidity.md](m4-rational-orbit-rigidity.md), [m4-global-rigidity-collapse.md](m4-global-rigidity-collapse.md) | Uses Mahler (1929), Bugeaud (2011), and Schikhof divided-difference extension |
| §5.1 | Varying-denominator Wall-A collapse (Thm 5.3, $\rho \le 1.0201$) & exponential-denominator sharpness (Thm 5.4) | [m4-global-rigidity-collapse.md](m4-global-rigidity-collapse.md) | Uses Phragmén–Lindelöf, Hilbert's Irreducibility Theorem, Wall S-fractions |
| §5.2 | Wall-B rigidity collapse: fixed/$S$-unit $C^r(\mathbb{Z}_2)$ (Thm 5.5), $C^{12D+3}/C^\infty$ piecewise rationality (Thm 5.6), Tate-analytic global rationality (Thm 5.7) | [m4-global-rigidity-collapse.md](m4-global-rigidity-collapse.md) | Uses $2$-adic Popoviciu–Leibniz extrapolation, Siegel's Lemma, $2$-adic Schwarz Lemma |
| §6.2 | PNT height asymptotics $\log v_{n+1} = 8n + o(n)$ vs. $6n + o(n)$, Fermat-collapse shell recurrence, three-way Sylow non-separation | [m4-adelic-wall-c.md](m4-adelic-wall-c.md), [m4-multiprime-bbp-dynamics.md](m4-multiprime-bbp-dynamics.md) | Uses Chebyshev $\theta(x; 4, a)$ / PNT and exact rational verification scripts |
| §6.3 | Supercritical $\rho_{\mathrm{BBP}}$ saturation, Cantor-proximity no-go ($\tau_{\mathrm{crit}} \approx 42.96$), $H(16)$ exact $2$-adic five-logarithm identity & transcendence, $G$-function/$2$-Mahler barrier | [m4-non-shadow-obstructions.md](m4-non-shadow-obstructions.md), [m4-mahler-separation.md](m4-mahler-separation.md) | Uses Zeilberger–Zudilin $\mu(\pi) \le 7.1032$, Iwasawa $\log_2$, Fuchs–Pham $p$-adic Analytic Subgroup Theorem |

---

## 2. Multi-Prime Incomplete Geometric Exponential Sums (Theorem A)

For single-prime Stoneham constants $\alpha_{b, c} = \sum_{k \ge 1} c^{-k} b^{-c^k}$ ($\gcd(b, c) = 1$), Bailey and Crandall (2002) proved base-$b$ normality because each kick-free plateau has length $(c-1)c^k \ge \operatorname{ord}_{c^k}(b)$, spanning complete multiplicative periods. Once $s \ge 2$ distinct primes interact, denominators grow as $D_N \asymp N^s$ with multiplicative order $\operatorname{ord}_{D_N}(b) \asymp N^s$, while kick-free plateaus have length at most $N \approx D_N^{1/s}$—shorter than a single period by a factor of $N^{s-1}$.

To overcome this incomplete-period barrier completely elementarily (without Bourgain–Chang 2006 sum-product machinery, whose constants and dependencies are formidable to formalize), we prove a self-contained multi-prime Weyl bound for $S$-smooth moduli. Write $e(t) := \exp(2\pi i t)$ (`eCircle` in [Normality.lean](../PiDisjunctivity/Stoneham/Normality.lean)).

### Theorem A (Elementary Multi-Prime Incomplete Geometric Exponential Sum Bound)
*(Lean-formalized as `incomplete_geom_expSum_bound`, `incomplete_geom_expSum_power_saving`, and `incomplete_geom_expSum_power_saving_Ico` in [MultiPrimeExpSum.lean](../PiDisjunctivity/Stoneham/MultiPrimeExpSum.lean); source: [m4-multiprime-bbp-dynamics.md](m4-multiprime-bbp-dynamics.md) §3.1.)*

Fix an integer $b \ge 2$, a finite set of distinct primes $S = \{p_1, \dots, p_s\}$ coprime to $b$, and an integer $d \ge 2$.

1. *(Degree-$d$ incomplete bound):* For every $\varepsilon > 0$, there exists $C = C(b, S, d, \varepsilon) > 0$ such that for every $S$-smooth integer $M = \prod_{r=1}^s p_r^{e_r} \ge 1$, every $a \in \mathbb{Z}$ with $\gcd(|a|, M) = 1$, and every $L \ge 1$,
   $$\left|\sum_{n=0}^{L-1} e\!\left(\frac{a b^n}{M}\right)\right| \le C \cdot L^{1+\varepsilon} \left(M^{-\frac{1}{d+1}} + \frac{M^{\frac{1}{d+1}}}{L} + \frac{M}{L^d}\right)^{2^{1-d}}.$$
2. *(Uniform power-saving bound for all $L \ge M^\delta$):* For every $\delta \in (0, 1]$, setting $d = \lfloor 1/\delta \rfloor + 1 \ge 2$, there exist $\sigma = \sigma(\delta) > 0$ (any $0 < \sigma < 2^{1-d}\min\!\bigl(\frac{1}{d+1}, \delta - \frac{1}{d+1}, d\delta - 1\bigr)$) and $C = C(b, S, \delta) > 0$ such that for every $S$-smooth $M \ge 1$, every $a \in \mathbb{Z}$ with $\gcd(|a|, M) = 1$, and every interval $[N_1, N_2)$ of length $L = N_2 - N_1 \ge M^\delta$,
   $$\left|\sum_{n = N_1}^{N_2 - 1} e\!\left(\frac{a b^n}{M}\right)\right| \le C \cdot L \cdot M^{-\sigma}.$$

### Proof Architecture (Mapped to the Five Lean Modules)

The proof decomposes into five modular stages matching the Lean architecture under `PiDisjunctivity/Stoneham/`:

1. **Simultaneous LTE base period ([SimultaneousLTE.lean](../PiDisjunctivity/Stoneham/SimultaneousLTE.lean)):**
   Define `primeBasePeriod b p` to be $2$ if $p = 2$ (ensuring $4 \mid b^2 - 1$ for odd $b$) and $\operatorname{ord}_p(b)$ if $p$ is odd, and set $t_0 := \operatorname{lcm}_{p \in S} \mathrm{primeBasePeriod}(b, p)$ (`basePeriod b S`). Then $s_r' := v_{p_r}(b^{t_0} - 1) \ge 1$ for every $p_r \in S$ (and $s_r' \ge 2$ when $p_r = 2$). Using Mathlib's Lifting-the-Exponent lemmas (`Nat.multiplicity_pow_sub_pow`, `Nat.multiplicity_pow_two_sub_one`), `lte_base_step` proves that for **every** $P \ge 1$ and **every** $p_r \in S$—crucially including prime-order resonances $p_r \mid \operatorname{ord}_{p_l}(b)$—
   $$v_{p_r}(b^{t_0 P} - 1) = s_r' + v_{p_r}(P).$$

2. **Simultaneous degree-$d$ polynomial truncation and CRT splitting ([SimultaneousLTE.lean](../PiDisjunctivity/Stoneham/SimultaneousLTE.lean)):**
   For $M = \prod_{r=1}^s p_r^{e_r}$, set $a_r := \max(s_r', \lceil e_r/(d+1) \rceil)$, $j_r := a_r - s_r' \ge 0$, and $P := \prod_{r=1}^s p_r^{j_r}$ (`simultaneousStep`). Because $s_r' \ge 1$, we have $(d+1) j_r \le e_r$ and hence $P^{d+1} \le M$. By `lte_base_step`, $b^{t_0 P} = 1 + p_r^{a_r} v_r$ with $p_r \nmid v_r$. Partitioning $n = t_0 P z + w$ ($0 \le w < t_0 P$) and decomposing $\frac{a}{M} \equiv \sum_{r=1}^s \frac{c_r}{p_r^{e_r}} \pmod 1$ with $\gcd(c_r, p_r) = 1$ (`modOne_crt_decomp`), the binomial expansion $(1 + p_r^{a_r} v_r)^z = \sum_{t=0}^z p_r^{t a_r} v_r^t \binom{z}{t}$ vanishes modulo $1$ for all $t \ge d + 1$ because $(d+1)a_r \ge e_r$ and $\binom{z}{t} \in \mathbb{Z}$. Thus `simultaneous_poly_truncation` yields an exact degree-$\le d$ rational polynomial $f_w(z) = \sum_{m=0}^d \alpha_m(w) z^m$ (`polyTrunc`) with
   $$\frac{a b^{t_0 P z + w}}{M} \equiv f_w(z) \pmod 1, \qquad d!\,\alpha_d(w) \equiv \sum_{r=1}^s \frac{c_r b^w v_r^d}{p_r^{e_r - d a_r}} \pmod 1.$$

3. **Ultrametric non-cancellation of the leading denominator ([SimultaneousLTE.lean](../PiDisjunctivity/Stoneham/SimultaneousLTE.lean)):**
   For every $r$ with $e_r > d a_r$, the numerator $c_r b^w v_r^d$ is coprime to $p_r$, whereas every other summand $l \neq r$ has $p_r$-adic valuation $\ge 0$. By the strict ultrametric inequality, the reduced denominator $Q_d^{\mathrm{sc}}(w)$ of $d!\,\alpha_d(w)$ equals **identically** $\prod_{e_r > d a_r} p_r^{e_r - d a_r}$ (`scaled_leading_den_eq_prod`). Both cases $a_r = \lceil e_r/(d+1)\rceil$ and $a_r = s_r'$ give $\frac{e_r}{d+1} - \max(d, s_r') \le \max(0, e_r - d a_r) \le \frac{e_r}{d+1}$, establishing uniform two-sided bounds (`scaled_leading_den_bounds`, `leading_den_bounds`):
   $$c_1(b, S, d)\, M^{\frac{1}{d+1}} \le Q_d^{\mathrm{sc}}(w) \le M^{\frac{1}{d+1}}.$$

4. **Divisor bounds and exact-rational Weyl differencing ([DivisorBound.lean](../PiDisjunctivity/Stoneham/DivisorBound.lean), [WeylDifferencing.lean](../PiDisjunctivity/Stoneham/WeylDifferencing.lean)):**
   [DivisorBound.lean](../PiDisjunctivity/Stoneham/DivisorBound.lean) proves the elementary divisor bound $d(m) \le C_\varepsilon m^\varepsilon$ (`card_divisors_le_const_mul_rpow`) and bounds the count of $(d-1)$-tuples multiplying to $m$ by $d(m)^{d-2}$ (`sum_prodTupleCount_bound`). [WeylDifferencing.lean](../PiDisjunctivity/Stoneham/WeylDifferencing.lean) iterates the Weyl squaring step $d - 1$ times (`weyl_differencing_iter`) and evaluates the resulting reciprocal-distance sum $\sum \min(Z, \|h A / Q\|^{-1})$ directly for exact rationals $d!\,\alpha_d = A/Q$ ($\gcd(|A|, Q) = 1$, `sum_min_inv_dist_exact_rat`), yielding Vaughan's Lemma 2.4 (`weyl_inequality_exact_rat`) without Diophantine approximation machinery.

5. **Congruence-class summation and $L > M$ block-splitting ([MultiPrimeExpSum.lean](../PiDisjunctivity/Stoneham/MultiPrimeExpSum.lean)):**
   For $L < 2 t_0 P$, the bound in Part 1 is trivial since $M^{1/(d+1)}/L \gg 1$. For $L \ge 2 t_0 P$, each residue class $w \bmod t_0 P$ has length $Z_w \asymp L / (t_0 P) \gg L M^{-1/(d+1)}$; applying `weyl_inequality_exact_rat` to each class and summing over $t_0 P$ classes proves Part 1 (`incomplete_geom_expSum_bound`), using $Q_d^{\mathrm{sc}} / Z_w^d \ll M / L^d$. For Part 2 with $M^\delta \le L \le M$, choosing $\varepsilon > 0$ small absorbs $L^\varepsilon \le M^\varepsilon$ into $\sigma$. For $L > M$, splitting into $\lfloor L / M \rfloor$ blocks of length $M$ (each with shifted coprime numerator $a b^{jM}$ via `coprime_mul_pow_of_smooth`, bounded by $\ll M^{1-\sigma}$ using the $d = 2, \delta = 1$ case since $\sigma < \frac{1}{6}$) plus one remainder block of length $R < M$ (bounded directly at $d = 2$ by $\ll R^{1+\varepsilon}(M^{-1/3} + M^{1/3}/R + M/R^2)^{1/2} \le 3 M^{5/6+\varepsilon} < 3 L M^{-\sigma}$) yields `incomplete_geom_expSum_power_saving` and its shifted-interval form `incomplete_geom_expSum_power_saving_Ico`. $\square$

---

## 3. Unconditional Base-$b$ Normality for $S$-Smooth BBP Constants and Multi-Prime Stoneham Sums (Theorem B)

To bridge exponential-sum bounds to base-$b$ normality and disjunctivity, [Normality.lean](../PiDisjunctivity/Stoneham/Normality.lean) derives Weyl's equidistribution criterion (`isEquidistributed_of_weyl_criterion_pos`) directly from Mathlib's Fourier-density theorem `span_fourier_closure_eq_top` on `AddCircle (1 : ℝ)` (avoiding Erdős–Turán), proves the equivalence between equidistribution of $(\{b^n \theta\})$ and uniform digit-block frequencies (`isNormalInBase_iff_digitBlockFreq`), and deduces `isDisjunctive_of_isNormalInBase`. Shared plateau-partitioning and ultrametric rational-denominator lemmas are factored into [PlateauHelpers.lean](../PiDisjunctivity/Stoneham/PlateauHelpers.lean).

### 3.1 Theorem B(1): Unconditional Normality of $S$-Smooth BBP Constants

**Theorem B(1)** *(Lean-formalized as `isNormalInBase_smoothBBP` and `isDisjunctive_smoothBBP` in [SmoothBBPNormal.lean](../PiDisjunctivity/Stoneham/SmoothBBPNormal.lean); source: [m4-multiprime-bbp-dynamics.md](m4-multiprime-bbp-dynamics.md) §3.2.)*
*For every integer base $b \ge 2$ and every finite nonempty set of primes $S = \{p_1 < \dots < p_s\}$ coprime to $b$, the $S$-smooth BBP constant*
$$\theta_{\mathrm{smooth}}(b; S) := \sum_{\substack{m \ge 1 \\ p \mid m \Rightarrow p \in S}} \frac{1}{m b^m}$$
*is unconditionally normal in base $b$ and hence base-$b$ disjunctive.*

**Proof outline.** Fix a Weyl harmonic $h \ge 1$ and plateau cutoff $\theta = 3/4$. Discard indices $n \le N/\log N$ (measure $o(N)$) and partition $(N/\log N, N]$ along the $S$-smooth integers $m \le N$. By `smooth_count_le_log_pow`, the number of $S$-smooth integers in $[1, N]$ is at most $(\lfloor \log_2 N \rfloor + 1)^s = O_S((\log N)^s)$, giving at most $O_S((\log N)^s)$ kick-free plateaus $I_j$.

- *Short plateaus* ($|I_j| < N^\theta$): contribute at most $O_S(N^\theta (\log N)^s) = o(N)$.
- *Tail trimming on long plateaus* ($|I_j| \ge N^\theta$): trim the last $\Delta = \lceil 2\log_b N \rceil$ indices of each long plateau (total trimmed length $O_S((\log N)^{s+1}) = o(N)$). On the surviving subinterval $I_j' = [n_0, n_1 - \Delta)$ of length $L \ge \frac{1}{2} N^\theta$, the series tail beyond $n_1$ is $O(N^{-2})$, shifting the Weyl sum by $O_h(L N^{-2})$.
- *Smallest-Prime Non-Cancellation Lemma (`smallest_prime_no_cancellation`):* Write $p_1 = \min S$ and $e_1 = \lfloor \log_{p_1} n_0 \rfloor$. Any $S$-smooth $m \le n_0$ divisible by $p_1^{e_1}$ satisfies $m / p_1^{e_1} < p_1 = \min S$, which forces $m = p_1^{e_1}$ **uniquely**. Hence in the partial rational orbit sum $S(n_0) = \sum_{m \le n_0,\, S\text{-smooth}} b^{n_0 - m}/m$, the unique term $m = p_1^{e_1}$ has strictly smallest $p_1$-adic valuation $-e_1$, while every other term has valuation $\ge -(e_1 - 1)$. By the strict ultrametric inequality, writing $h S(n_0) = a_j / M_j$ in lowest terms gives an $S$-smooth denominator $M_j$ with
  $$\frac{n_0}{p_1^{v_{p_1}(h) + 1}} \le M_j \le n_0^s \le N^s.$$
- *Applying Theorem A:* On every long plateau $I_j'$, $L \ge \frac{1}{2} N^\theta \ge M_j^{\delta}$ for $\delta = \frac{9\theta}{10 s}$ (and large $N$). Applying `incomplete_geom_expSum_power_saving` yields $|\sum_{n \in I_j'} e(h b^n \theta_{\mathrm{smooth}})| \ll L M_j^{-\sigma} + O(L N^{-2}) = o(L)$, uniformly across all long plateaus. Summing over $j$ gives `tendsto_weyl_smoothBBP`, and Weyl's criterion concludes the proof. $\square$

### 3.2 Theorem B(2): Unconditional Normality of Multi-Prime Stoneham Sums

**Theorem B(2)** *(Lean-formalized as `isNormalInBase_multiStonehamSum`, `isDisjunctive_multiStonehamSum`, and corollaries `isNormalInBase_stonehamConst`, `isNormalInBase_stoneham_add`, `isDisjunctive_stoneham_add` in [MultiStonehamNormal.lean](../PiDisjunctivity/Stoneham/MultiStonehamNormal.lean); source: [m4-multiprime-bbp-dynamics.md](m4-multiprime-bbp-dynamics.md) §3.2.)*
*Let $b \ge 2$ and $s \ge 1$. For any family $c_1, \dots, c_s \ge 2$ of integers coprime to $b$ that are **pairwise multiplicatively independent** (`PairwiseMultIndep`: $c_r^u \neq c_{r'}^v$ for all $r \neq r'$ and $u, v \ge 1$; in particular, any pairwise coprime family by `pairwiseMultIndep_of_pairwise_coprime`), the finite additive sum of Stoneham constants*
$$\sum_{r=1}^s \alpha_{b, c_r} = \sum_{r=1}^s \sum_{k=1}^\infty \frac{1}{c_r^k b^{c_r^k}}$$
*is unconditionally normal in base $b$ and hence base-$b$ disjunctive.*

This resolves the additive multi-prime Stoneham normality question raised by Bailey and Borwein (2012, §§4 & 6) for arbitrary $s \ge 1$ and arbitrary pairwise multiplicatively independent bases $c_1, \dots, c_s$ (including non-coprime triples such as $(3, 5, 15)$ in base $16$, instantiated explicitly in `Test.lean`).

**Proof outline.** Let $S_{\mathrm{all}}$ be the finite set of prime factors of $\prod_{r=1}^s c_r$. The kick set up to $N$ has size at most $s (\lfloor \log_2 N \rfloor + 1) = O_s(\log N)$, and the plateau partition and tail-trimming proceed identically to Theorem B(1) with $D_j \le \prod_{r=1}^s c_r^{\lfloor \log_{c_r} n_0 \rfloor} \le n_0^s \le N^s$. The key new ingredient is **Strict Slope-Dominance Non-Cancellation**: fix any prime $p \in S_{\mathrm{all}}$. For any two indices $r, r'$ with $p \mid c_r$ and $p \mid c_{r'}$,
$$\frac{v_p(c_r)}{\log c_r} = \frac{v_p(c_{r'})}{\log c_{r'}} \iff c_r^{v_p(c_{r'})} = c_{r'}^{v_p(c_r)},$$
which is impossible for $r \neq r'$ under `PairwiseMultIndep`. Hence a **unique** index $r^* \in \{1, \dots, s\}$ maximizes the $p$-adic slope $v_p(c_r)/\log c_r > 0$. Setting $k^* := \lfloor \log_{c_{r^*}} n_0 \rfloor$, for all sufficiently large $n_0$ the single kick $c_{r^*}^{k^*}$ has strictly larger $p$-adic pole order $k^* v_p(c_{r^*})$ than every earlier kick of $c_{r^*}$ and every kick of every $r \neq r^*$. By the strict ultrametric inequality, no $p$-adic cancellation occurs, giving a power lower bound $M_j \gg (N/\log N)^\gamma$ with $\gamma = \frac{v_p(c_{r^*})\log p}{\log c_{r^*}} \in (0, 1]$. Theorem A then closes the Weyl sum exactly as in Theorem B(1). $\square$

*Remark on dependent composite-$g$ sums (open).* When multiplicatively dependent bases are allowed with multiplicities—for instance $\alpha_{2, 15} + 14\,\alpha_{2, 225}$—earlier kicks in the same multiplicative class can collide and cancel a prime factor identically ($v_5(M_j) = 0$ on $[15^{2k}, 15^{2k+1})$, although $p = 3$ survives there). Full generality for integer linear combinations of multiplicatively dependent composite-$g$ Stoneham constants remains an open follow-up problem (§8).

### 3.3 The Five-Regime Phase-Transition Cliff to Dense-Prime BBP ($\log 2, \pi$)

Interpolating $\Theta_b(y) := \sum_{P^+(m) \le y,\; \gcd(m, b) = 1} m^{-1} b^{-m}$ from single-prime Stoneham ($y = 3$) to $\frac{1}{2}\log 3$ ($y \to \infty$ for $b = 2$) reveals five sharp regimes (paper-level analysis, [m4-multiprime-bbp-dynamics.md](m4-multiprime-bbp-dynamics.md) §3.3):

| Regime | Smoothness Scale $s = |S|$ | Plateau vs. Denominator | Status / Mechanism |
| --- | --- | --- | --- |
| **Regime 0** | $s = 1$ (Stoneham) | $L \ge \operatorname{ord}_{D_N}(b)$ (complete periods) | Proved (Bailey–Crandall 2002) |
| **Regime 1** | Fixed $s = O(1)$ (M1/M2/M3) | $D_N \asymp N^s$, $L \approx D_N^{1/s}$ ($\delta = 1/s > 0$) | **Proved unconditionally & Lean-formalized (Theorems A & B)** |
| **Regime 2** | $s(N) \ll (\log N / \log\log N)^{1/4}$ | Heuristic Vinogradov/Wooley/BDG MVT boundary | Heuristic only (depends on explicit $C(d)$ in BDG 2016) |
| **Regime 3** | $(\log N)^{1/4} \ll s(N) \ll (\log N)^A$ | Polynomial plateaus, but $t_0 \le e^y$ and $d \asymp s$ blow up | Exponential-sum cliff (Weyl, BDG, and Bourgain–Chang fail) |
| **Regime 4** | All primes ($\log 2, \pi$) | $L = O(1)$, $\delta_{\mathrm{eff}} = O(1/N)$, squarefree $e_p = 1$ | **Triple simultaneous obstruction** (completely open) |

At **Regime 4** ($\log 2, \pi$), three independent obstructions strike simultaneously: (i) kick-free plateaus collapse to $L = O(1)$; (ii) the effective exponent $\delta_{\mathrm{eff}} = O(1/N) \to 0$ destroys Bourgain–Chang's fixed-$\delta$ bound exponentially; and (iii) primes $p \in (\sqrt{N}, N]$ contribute a **squarefree** factor of size $e^{cN}$ with exponent $e_p = 1$, where $p$-adic LTE polynomialization cannot even form a degree-$2$ Taylor polynomial.

---

## 4. Avoiding Rational-Orbit Countermodels Across Monotonicity and $2$-Adic Smoothness

Part II reverses perspective: rather than pushing lacunary normality closer to $\pi$, we determine the **exact hypotheses** that any valid proof of universal visitation for $y_{n+1} = \{16 y_n + A(n)\}$ must exploit, by constructing explicit avoiding countermodels that satisfy every weaker combination of properties.

### 4.1 Exact-Forcing Altered-Seed Cantor Family

First, any argument that keeps the **exact** BBP forcing $A(n)$ but ignores the exact rationality of the initial seed $y_0 = 0$ is refuted unconditionally.

**Theorem 4.1 (Exact-Forcing Altered-Seed Avoiding Countermodel)**
*(Lean-formalized in [AlteredSeedCountermodel.lean](../PiDisjunctivity/BBP/AlteredSeedCountermodel.lean); source: [m4-non-shadow-obstructions.md](m4-non-shadow-obstructions.md) §4.1, Cycle 3 Theorem 4.2.)*
Define the altered-seed BBP recurrence `bbpAlteredRecurrence α` by $y_0^{(\alpha)} = \alpha$ and $y_{n+1}^{(\alpha)} = \{16 y_n^{(\alpha)} + A(n)\}$.

1. The BBP coefficients $A(k)$ and tails $R(n) = \sum_{j=1}^\infty 16^{-j} A(n+j)$ are strictly positive and strictly decreasing, with $0 < R(n) \le R(0) = \pi - \frac{47}{15} < \frac{1}{120} < \frac{1}{15}$ for all $n \ge 0$ (`bbpCoeff_strictAnti`, `bbpTail_strictAnti`, `bbpTail_mem_Ioo`).
2. For any $\xi \in \mathbb{R}$ whose orbit satisfies $\{16^n \xi\} \in [\frac{1}{15}, \frac{14}{15}]$ for all $n \ge 0$, setting $\alpha := \{(\xi - \pi)/16\}$ yields $y_{n+1}^{(\alpha)} = \{16^n \xi\} - R(n) \in (\frac{1}{18}, \frac{14}{15})$ for all $n \ge 0$ with zero wrap-around (`bbpAlteredRecurrence_avoids_of_safe_orbit`), so the orbit permanently avoids $[0, \frac{1}{18}] \cup [\frac{14}{15}, 1)$ (`not_hitsOpenIntervals_bbpAlteredRecurrence`).
3. Mapping binary streams $f : \mathbb{N} \to \mathrm{Bool}$ to $\xi_f = \sum_{k=1}^\infty (2 + \mathbf{1}_{f(k-1)}) 16^{-k}$ defines an **injective** (hence uncountable) Cantor family `cantorAlteredSeed` of initial seeds (`cantorAlteredSeed_injective`) whose exact-forcing BBP orbits stay permanently inside $(\frac{1}{8}, \frac{1}{5})$ (`bbpAlteredRecurrence_cantorAlteredSeed_mem_Ioo`, avoiding $> 92.5\%$ of $[0, 1)$).

*Paper-level strengthenings ([m4-non-shadow-obstructions.md](m4-non-shadow-obstructions.md) §§2–4):* Picking $\xi$ typically with respect to the uniform Bernoulli measure $\mu_w$ on the safe Cantor set $K_w$ (digits in $\{1, \dots, 14\} \setminus \{d_w\}$, Hausdorff dimension $\ge \log_{16}(13) \approx 0.9251$) produces avoiding exact-forcing orbits whose limit constant $\xi$ is simultaneously: transcendental with optimal Mahler exponents $w_d(\xi) = d$ and $\mu(\xi) = 2$ (Kleinbock–Lindenstrauss–Weiss 2004; Weiss 2001), normal in every non-power-of-$2$ base (Host 1995; Hochman–Shmerkin 2015), and has $\xi^2$ normal in every base including base $16$ (Mosquera–Shmerkin 2018; Baker–Banaji 2025). Moreover, any finite collection of power-of-$2$ BBP recurrences for $\pi$ (such as classic base-$16$ BBP and Bellard's base-$-1024$ formula) collapses simultaneously under the matched seeds $\alpha_j = \{(\xi - \pi)/b_j\}$.

### 4.2 Odd-Polynomial-Denominator $K$-Monotone Cancelling-Dipole Countermodels

Restricting to **zero-initialized rational orbits** ($y_0 = 0$, $y_n \in \mathbb{Q}$) with strictly positive, $K$-monotone, BBP-decaying forcing and **strictly odd polynomial denominators** for *both* $c_n$ and $y_n$ still does not force visitation. The mechanism is the **cancelling dipole** of span $r$ with odd denominator $16^r + 1$: placing $\frac{1}{16^r + 1}$ at indices $m - r$ and $m$ injects the exact single hex digit $16^{-m}$ into $\sum c_n 16^{-n}$ while annihilating identically modulo $1$ in the orbit for all $n \ge m$:
$$\frac{1}{16^r + 1}\cdot 16^{-(m-r)} + \frac{1}{16^r + 1}\cdot 16^{-m} = 16^{-m}, \qquad \frac{16^{n-(m-r)} + 16^{n-m}}{16^r + 1} = 16^{n-m} \in \mathbb{Z} \quad (n \ge m).$$

Start from the completely monotone BBP-rate base forcing
$$t_n := \frac{1}{(8n+1)(8n+5)}, \qquad f_n := 16 t_n - t_{n+1} = \int_0^1 z^{8n} \frac{(16 - z^8)(1 - z^4)}{4}\,dz = \frac{15}{64 n^2} + O(n^{-3}),$$
whose exact prefix sum is $\sum_{j=0}^n f_j 16^{n-j} = 16^{n+1}\cdot\frac{1}{5} - t_{n+1} \equiv \frac{1}{5} - t_{n+1} \pmod 1$. For any $K \ge 1$ and binary stream $b : \mathbb{N} \to \mathrm{Bool}$, choose span $r_K(m) = \lceil \frac{K+2}{4}\log_2 m \rceil + R_K$ ($R_K = \lceil K/2 \rceil + 1$) above a threshold $m_0(K)$ and set
$$s_n := \sum_{\substack{m \ge m_0 \\ m - r_K(m) = n}} \frac{\mathbf{1}_{b_m}}{16^{r_K(m)} + 1} + \mathbf{1}_{n \ge m_0}\frac{\mathbf{1}_{b_n}}{16^{r_K(n)} + 1}, \qquad c_n := f_n + s_n.$$

**Theorem 4.2 (Odd-Polynomial-Denominator $K$-Monotone Cancelling-Dipole Countermodel)**
*(Lean-formalized in [CancellingDipoleCountermodel.lean](../PiDisjunctivity/BBP/CancellingDipoleCountermodel.lean); source: [m4-rational-orbit-rigidity.md](m4-rational-orbit-rigidity.md) §1.2, Cycle 7 Theorem 1.1.)*
For every $K \ge 1$ and every $b : \mathbb{N} \to \mathrm{Bool}$, the rational forcing `dipoleForcingRat K b` and zero-initialized orbit `dipoleOrbit K b` satisfy simultaneously:

1. **Strict $K$-monotonicity (`dipoleForcing_k_monotone`):** $(-1)^j \Delta^j c_n > 0$ for all $n \ge 0$ and all $0 \le j \le K$ (proved by combining the Beta-integral lower bound $(-1)^j \Delta^j f_n \ge \frac{15}{32(n+j+2)^{j+2}}$ with $s_x < 3\cdot 16^{-R_K} x^{-(K+2)}$).
2. **Exact BBP leading decay (`dipoleForcing_bbp_asymptotic`):** $c_n = \frac{15}{64 n^2} + O(n^{-3})$.
3. **Strictly odd polynomial denominators (`dipoleForcingRat_den_odd_and_poly`, `dipoleOrbitRat_den_odd_and_poly`):** $\operatorname{den}(c_n) = O((n+1)^{2K+8})$ and $\operatorname{den}(y_{n+1}) = O((n+1)^{2K+6})$, all odd.
4. **Exact non-disjunctive Cantor limit (`dipoleForcing_hasSum_cantor`, `dipoleLimit_not_isDisjunctive`):** $\theta = \sum_{n=0}^\infty c_n 16^{-n} = \frac{16}{5} + \sum_{m \ge m_0} \mathbf{1}_{b_m} 16^{-m}$ has all post-radix hex digits in $\{3, 4\}$, hence `¬ IsDisjunctive 16 θ`.
5. **Permanent strict interval avoidance (`dipoleOrbit_avoids`):** $y_{n+1} \in [\frac{112}{585}, \frac{4}{15})$ for all $n \ge 0$ (avoiding $> 92.4\%$ of $[0, 1)$).

*Paper-level strengthenings ([m4-rational-orbit-rigidity.md](m4-rational-orbit-rigidity.md) §§1.2–1.4):* Taking $b_m = s_2(m) \bmod 2$ (Thue–Morse) makes $\theta$ transcendental (Mahler 1929; Dekking 1977) with **exact irrationality exponent $\mu(\theta) = 2$** (Bugeaud 2011)—a sharp upgrade over non-cancelling $2$-adic shells $1/(16^{2^k}-1)$, which force doubly exponential spacing and Liouville $\mu(\theta) = \infty$. Zeroing $b_m$ on short jump buffers (Variant A) lowers odd denominators to $O(n^6)$ (cubic base) / $O(n^7)$ (BBP base) for $c_n$ and $O(n^5)$ for $y_n$, while shifted dipoles $16^{v(m)}/(16^{r(m)}+1)$ (Variant B) add asymptotic $2$-adic agreement $v_2(c_n - f_n) \to \infty$ while keeping $\mu(\theta) = 2$ and odd polynomial denominators $O(n^{12}) / O(n^{10})$.

### 4.3 Global $C^r(\mathbb{Z}_2)$ Exact $2$-Adic Isometry Countermodels

Can one further enforce **global $2$-adic smoothness** $C^r(\mathbb{Z}_2)$ and exact $2$-adic isometry alongside odd polynomial denominators and $K$-monotonicity? Yes—for every finite $r \ge 0$ and $K \ge 1$—via recursive nearest-integer Mahler interpolation.

Fix $r \ge 0$, $K \ge 1$, and a binary stream $b : \mathbb{N} \to \mathrm{Bool}$. Let $b_0 := f_0 = \frac{1867}{585}$ ($585 = 65 \cdot 3^2$) and $\xi := \frac{16}{5} + \sum_{m \ge m_0(K)} \mathbf{1}_{b_m} 16^{-m}$. Set the polynomial $2$-adic and $3$-adic schedules
$$v_n := (r + 1)\lfloor \log_2(n + 2) \rfloor + 1, \qquad e_n := \left\lfloor \log_3\!\bigl(850 \cdot 2^K \cdot 2^{v_n} (n + K + 3)^{K+2}\bigr) \right\rfloor + 1, \qquad s_n := \frac{2^{v_n}}{3^{e_n}}.$$
Recursively define the nearest-integer Mahler coefficients $a_n = p_n s_n$ (`mahlerCoeff`, $a_0 = 0$) so that $B(n) := b_0(n+1) + \sum_{j=1}^n a_j \binom{n+1}{j+1}$ (`mahlerB`) tracks $16^n \xi - t_{n+1}$ within $s_n / 2$, and set $g_0 = B(0)$, $g_{n+1} = B(n+1) - 16 B(n)$ (`mahlerG`).

**Theorem 4.3 (Global $C^r(\mathbb{Z}_2)$ Exact $2$-Adic Isometry Countermodels)**
*(Lean-formalized as `twoAdicSmoothCountermodel_theorem` and component theorems in [TwoAdicSmoothCountermodel.lean](../PiDisjunctivity/BBP/TwoAdicSmoothCountermodel.lean); source: [m4-global-rigidity-collapse.md](m4-global-rigidity-collapse.md) §1.1, Cycle 8 Theorem 1.1.)*
For every $r \ge 0$, $K \ge 1$, and $b : \mathbb{N} \to \mathrm{Bool}$:

1. **Schikhof $C^r(\mathbb{Z}_2)$ coefficient decay (`mahlerCoeff_twoAdic_decay`):** $\lim_{n \to \infty} n^m |a_n|_2 = 0$ for all $0 \le m \le r$, with $2^{v_n} \mid \operatorname{num}(a_n)$.
2. **Exact $2$-adic isometry (`mahlerB_twoAdic_isometry`, `mahlerG_twoAdic_isometry`):** $|B(n) - B(m)|_2 = |g(n) - g(m)|_2 = |n - m|_2$ for all $n, m \in \mathbb{N}$ (and $|B(n)|_2 = |n + 1|_2$, matching $B(-1) = 0$).
3. **Odd $3$-power polynomial denominators (`mahlerG_den_odd_and_poly`, `mahlerOrbitRat_den_odd_and_poly`):** All denominators of $B(n), g_n, y_{n+1}$ are odd, divide $65 \cdot 3^{\max(e_n, 2)}$, and grow polynomially as $O((n+1)^{r+K+3})$ (down to $O(n^4)$ for $r=0, K=1$ and $O(n^5)$ for $r=1, K=1$).
4. **Strict $K$-monotonicity & exact BBP decay (`mahlerG_k_monotone`, `mahlerG_bbp_asymptotic`):** $(-1)^j \Delta^j g_n > 0$ for all $0 \le j \le K$, and $g_n = \frac{15}{64 n^2} + O(n^{-3})$.
5. **Non-disjunctive limit & permanent avoidance (`mahlerG_hasSum_xi`, `twoAdicXi_not_isDisjunctive`, `mahlerOrbit_avoids`):** $\sum_{n \ge 0} g_n 16^{-n} = \xi$ (`¬ IsDisjunctive 16 ξ`) and $y_{n+1} \in [\frac{112}{585}, \frac{4}{15})$ for all $n \ge 0$.

*Paper-level extensions ([m4-global-rigidity-collapse.md](m4-global-rigidity-collapse.md) §1.1):* Because the $m$-th divided difference of $\binom{x}{n}$ has sup-norm $\le n^m$ on $\mathbb{Z}_2^{m+1}$, `mahlerCoeff_twoAdic_decay` guarantees $B, g \in C^r(\mathbb{Z}_2)$ globally with $B(-1) = 0$; taking $b$ to be Thue–Morse again yields transcendental $\xi$ with $\mu(\xi) = 2$. Moreover, replacing $v_n$ by $\max(2\lfloor\log_2(n+2)\rfloor + 1, \lfloor \psi(n)\log_2(n+2)\rfloor + 1)$ for any slowly growing $\psi(n) \uparrow \infty$ achieves **$C^\infty(\mathbb{Z}_2)$** at barely super-polynomial odd denominators $O(n^{\psi(n) + K + 2})$ (**Corollary 1.2**, paper-level).

---

## 5. Rigidity Collapse of Walls A and B onto Wall C

The countermodels of §4 leave exactly three global hypotheses unbroken:
- **Wall A:** Complete monotonicity ($K = \infty$, i.e., Hausdorff moments $c_n = \int_0^1 x^n\,d\mu(x)$) jointly with polynomial odd denominators;
- **Wall B:** Global $2$-adic smoothness above the linear smoothness-to-degree boundary ($C^\infty(\mathbb{Z}_2)$ or $C^{12D+3}(\mathbb{Z}_2)$) jointly with polynomial odd denominators;
- **Wall C:** Global rational-function forcing $c_n = P(n)/Q(n) \in \mathbb{Q}(n)$ (Bailey–Crandall Hypothesis A).

Remarkably, **neither Wall A nor Wall B is an independent intermediate wall**: both collapse completely onto Wall C.

| Wall | Hypothesis Class | Outcome | Controlling Results |
| --- | --- | --- | --- |
| **Wall A** | $K = \infty$ Hausdorff moments + poly./subexp. denominators | **100% collapsed onto Wall C** ($c_n \in \mathbb{Q}(n)$); sharp at exp. odd den. $O(n^4 \cdot 16^n)$ | Thms 5.1–5.2 (Lean), Thms 5.3–5.4 (paper) |
| **Wall B** | Global $\mathbb{Z}_2$-regularity + poly. odd denominators | **Sharp phase transition:** broken $\forall C^r(\mathbb{Z}_2)$ (Thm 4.3) & super-poly $C^\infty$; collapsed onto Wall C at $C^{12D+3}(\mathbb{Z}_2)$, $C^\infty(\mathbb{Z}_2)$, & Tate-analytic $h = o(n)$ | Thm 4.3 (Lean), Thms 5.5–5.7 (paper) |
| **Wall C** | Actual rational forcing $c_n = P(n)/Q(n) \in \mathbb{Q}(n)$ | **Sole remaining frontier** (= Bailey–Crandall Hypothesis A) | Open (obstructions in §6) |

### 5.1 Wall A: Complete Monotonicity and Hausdorff Moment Rigidity

#### Theorem 5.1 (Chebyshev–Hausdorff Width and Finite-Prefix Rigidity)
*(Lean-formalized in [HausdorffChebyshev.lean](../PiDisjunctivity/Moments/HausdorffChebyshev.lean); source: [m4-global-rigidity-collapse.md](m4-global-rigidity-collapse.md) §2.1, Cycle 8 Theorem 2.1.)*
Let $\mu, \nu$ be finite nonnegative Borel measures on $[0, 1]$ with moments $c_n(\mu) := \int_{[0, 1]} x^n\,d\mu(x)$.

1. *(Chebyshev width bound, `hausdorff_moment_width_le`):* If $m \ge 1$ and $c_k(\mu) = c_k(\nu)$ for all $0 \le k < m$, then
   $$|c_m(\mu) - c_m(\nu)| \le 4^{1 - m} c_0(\mu).$$
   *(Proof:* The monic shifted Chebyshev polynomial $P_m(x) = 2^{1-2m} T_m(2x - 1)$ has $|P_m(x)| \le 2^{1-2m}$ on $[0, 1]$ by `abs_eval_shiftedMonicChebyshev_le`, so $|\int P_m\,d\mu - \int P_m\,d\nu| \le 2 \cdot 2^{1-2m} c_0(\mu) = 4^{1-m} c_0(\mu)$.*)*
2. *(Finite-prefix determinacy, `hausdorff_finite_prefix_unique_of_den_lt`):* If two rational Hausdorff moment sequences with common $c_0 > 0$ agree on $0 \le k < M_0$ and satisfy $\operatorname{den}(c_m)^2 \cdot c_0 < 4^{m-1}$ for all $m \ge M_0$ (covering all polynomial bounds and all exponential growth rates $\rho < 2$), then they agree for all $m \ge 0$.
3. *(Finiteness, `hausdorff_poly_den_finite`):* For any $C, D \in \mathbb{N}$ and rational $c_0 > 0$, the set of rational Hausdorff moment sequences with $c(0) = c_0$ and $\operatorname{den}(c(m)) \le C(m+1)^D$ is **finite**—contrasting starkly with the $2^{\aleph_0}$ avoiding countermodels at every finite $K < \infty$ in Theorem 4.2.

#### Theorem 5.2 (Elementary Leibniz Collapse for Fixed Polynomial Denominators)
*(Lean-formalized as `fixed_poly_den_hausdorff_collapse` in [HausdorffLeibnizCollapse.lean](../PiDisjunctivity/Moments/HausdorffLeibnizCollapse.lean); source: [m4-global-rigidity-collapse.md](m4-global-rigidity-collapse.md) §2.2, Cycle 8 Theorem 2.2.)*
Let $\mu = \mu_+ - \mu_-$ be a finite signed Borel measure on $[0, 1]$ with moments $c_n = \int_{[0,1]} x^n\,d\mu(x)$. If $Q \in \mathbb{Z}[X]$ ($\deg Q = D$) satisfies $a_n := Q(n) c_n \in \mathbb{Z}$ for all $n \ge n_0$, then there exists $P \in \mathbb{Q}[X]$ with $\deg P \le D$ such that $Q(n) c_n = P(n)$ for all $n \ge n_1 := \max(n_0, 1)$.

*Proof (completely elementary, 10 lines on paper).* For $m > D$, the discrete Leibniz rule (`fwdDiff_iter_mul`) gives
$$(\Delta^m a)_{n_1} = \sum_{k=0}^D \binom{m}{k} (\Delta^k Q)(n_1)\, (\Delta^{m-k} c)_{n_1 + k} \in \mathbb{Z}.$$
Since $(\Delta^{m-k} c)_{n_1+k} = (-1)^{m-k}\int_{[0,1]} x^{n_1+k}(1-x)^{m-k}\,d\mu(x)$ (`fwdDiff_iter_moment_eq`), the elementary bound $x^a (1 - x)^b \le \bigl(\frac{a}{a+b}\bigr)^a$ on $[0, 1]$ (`pow_mul_one_sub_pow_le`) cancels the $\binom{m}{k} \le m^k/k!$ factor and yields $|(\Delta^m a)_{n_1}| \le C(n_1, Q, \mu)\, m^{-n_1} \to 0$ as $m \to \infty$ (since $n_1 \ge 1$). Integrality forces $(\Delta^m a)_{n_1} = 0$ for all sufficiently large $m$, so Newton's forward-difference formula represents $a_n$ as a polynomial $P(n)$ for all $n \ge n_1$, with $\deg P \le D$ from $|a_n| \le \|\mu\|_{\mathrm{TV}} |Q(n)|$. $\square$

Notice that Theorem 5.2 bypasses $G$-function theory completely (which fails even on the rational completely monotone sequence $c_n = 1/(n^2 + 3n + 1)$, whose denominator LCM grows super-exponentially as $e^{(1+o(1))N\log N}$ by Cilleruelo 2011).

#### Theorem 5.3 (Varying-Denominator Wall-A Collapse — Paper-Level)
*(Source: [m4-global-rigidity-collapse.md](m4-global-rigidity-collapse.md) §2.3, Cycle 8 Theorem 2.3.)*
Let $\mu$ be any finite signed or complex Borel measure on $[0, 1]$ with rational moments $c_n = \int_{[0,1]} x^n\,d\mu(x) \in \mathbb{Q}$ ($n \ge 1$) satisfying $\operatorname{den}(c_n) \le A \rho^n$ for all $n \ge 1$ with $1 \le \rho \le e^{0.005} \approx 1.00501$ (optimized to $\rho_0 \approx 1.0201$ via row-wise Bombieri–Vaaler Siegel; in particular **all polynomial** $O(n^D)$ and **all subexponential** $e^{o(n)}$ denominators). Then there exists a reduced rational function $R(s) = P(s)/Q(s) \in \mathbb{Q}(s)$ with $\deg P \le \deg Q$, all poles strictly in $\{\operatorname{Re}(s) < 0\}$, $c_n = R(n)$ for all $n \ge 1$, and $c_0 = R(0) + \mu(\{0\})$.

*Proof outline.* Normalize $F(s) := M_0^{-1} \int_{(0,1]} x^s\,d\mu(x)$ (holomorphic on $\{\operatorname{Re}(s) > 0\}$, $|F(s)| < 1$). Pigeonhole Siegel's Lemma constructs a nonzero auxiliary polynomial $P(s, y) = \sum_{i=0}^L \sum_{j=0}^{20} a_{i,j} \binom{s}{i} y^j$ with $\Phi(n) := P(n, F(n)) = 0$ for $1 \le n \le 10 L$. Centered-disk Blaschke extrapolation on $D_n = \{|s - n| \le n - \frac{1}{2}\}$ via the Maximum Modulus Principle forces the integer $q_n^{20} \Phi(n)$ to vanish for all $n \ge 10L + 1$ whenever $\ln\rho \le 0.005$. Half-plane Blaschke products and Phragmén–Lindelöf force $\Phi(s) \equiv 0$ identically on $\{\operatorname{Re}(s) \ge \frac{1}{2}\}$. Finally, choosing an irreducible factor $Q(s, y)$ of $P$ with $Q(s, F(s)) \equiv 0$, **Hilbert's Irreducibility Theorem** forces $\deg_y Q = 1$ (since $F(n) \in \mathbb{Q}$ for all $n \ge 1$), giving $F(s) \in \mathbb{Q}(s)$. $\square$

#### Theorem 5.4 (Sharpness at Exponential Odd Denominators — Paper-Level)
*(Source: [m4-global-rigidity-collapse.md](m4-global-rigidity-collapse.md) §2.4, Cycle 8 Theorem 2.4.)*
Relaxing the denominator bound from subexponential to **exponential odd denominators** $\operatorname{den}(c_n) = O(n^4 \cdot 16^n)$ immediately restores $2^{\aleph_0}$ strictly completely monotone ($K = \infty$), BBP-rate ($O(n^{-2})$) avoiding countermodels $c_n = f_n + 3^{-n} \tilde{s}_n$, constructed by Wall / Dette–Studden S-fraction canonical-moment Cantor steering ($p_m \in [0.27, 0.73]$) with odd denominator snapping, permanently avoiding digits `0` and `F` and keeping $y_{n+1} \notin [0, \frac{1}{20}] \cup [\frac{15}{16}, 1)$.

### 5.2 Wall B: Collapse of $2$-Adic Regularity onto Wall C (Paper-Level)

All three rigidity theorems below are proved on paper in [m4-global-rigidity-collapse.md](m4-global-rigidity-collapse.md) §1.2 and pin down the exact phase transition against Theorem 4.3:

- **Theorem 5.5 (Sharp $C^r(\mathbb{Z}_2)$ Rigidity for Fixed-Polynomial and $S$-Unit Denominators; Cycle 8 Theorem 1.2):**
  Let $c : \mathbb{Z}_{\ge 0} \to \mathbb{Q} \cap \mathbb{Z}_2$ satisfy $|c(n)|_\infty \le C'(n+1)^{-\alpha}$.
  1. If $Q(n) c(n) \in \mathbb{Z}$ for an odd-valued polynomial $Q \in \mathbb{Z}[z]$ ($\deg Q = D$) and $c \in C^r(\mathbb{Z}_2)$ with $r > \max(D - \alpha, 0)$, then $c(z) = P_a(z)/Q(z)$ on each residue class $a \bmod 2^{k_0}$.
  2. If $\operatorname{den}(c(n)) \le C(n+1)^D$ is supported on $s = |S|$ odd primes, $\alpha > 0$, and $c \in C^r(\mathbb{Z}_2)$ with $r > s D - \alpha$, then $c \equiv 0$. In particular, for $S = \{3\}$ and $\alpha = 2$, any nonzero $C^r(\mathbb{Z}_2)$ countermodel requires $D \ge r + 2$—matching Theorem 4.3's $O(n^{r+K+3})$ within $+1$ at $K = 0$.
- **Theorem 5.6 (Full Unrestricted Wall-B Collapse at $C^{12D+3}(\mathbb{Z}_2)$ and $C^\infty(\mathbb{Z}_2)$; Cycle 8 Theorem 1.3):**
  If $c(n) = p_n/q_n \in \mathbb{Q} \cap \mathbb{Z}_2$ ($q_n > 0$ odd) satisfies $\max(|p_n|, q_n) \le C_0 (n+1)^D$ and $c \in C^{12D+3}(\mathbb{Z}_2)$ (in particular, any $c \in C^\infty(\mathbb{Z}_2)$ or locally analytic $c$), then there exists $k_1 \ge 0$ such that on every residue class $a_0 \bmod 2^{k_1}$, $c(z) = P_{a_0}(z)/D_{a_0}(z) \in \mathbb{Q}(z)$ ($\deg \le 8D+2$, $D_{a_0}$ zero-free on $a_0 + 2^{k_1}\mathbb{Z}_2$). Decimating by $M = 2^{k_1}$ converts $z_m := y_{M m}$ into a **Wall-C** rational-forcing recurrence $z_{m+1} = \{16^M z_m + \tilde{R}(m)\}$ with $\tilde{R} \in \mathbb{Q}(m)$.
  *(Proof method: uniform Siegel's Lemma in the binomial basis on every $a + 2^k\mathbb{N}$, sliding-window Popoviciu–Leibniz divided-difference extrapolation to $m \le 2^{\delta k} - 1$, and dyadic tree gluing $R_{a, k+1}(w) = R_{a, k}(2w)$.)*
- **Theorem 5.7 (Global Tate Analyticity + Subexponential Height $\implies$ Single Global Rational Function; Cycle 8 Theorem 1.4):**
  If $c(z) = \sum_{m=0}^\infty \alpha_m z^m \in \mathbb{Q}_2[[z]]$ converges on $|z|_2 \le 1$ ($|\alpha_m|_2 \to 0$) and $c(n) = p_n/q_n \in \mathbb{Q} \cap \mathbb{Z}_2$ ($q_n$ odd) has subexponential height $h(c(n)) = \log\max(|p_n|, q_n) = o(n)$, then $c(z) = P(z)/Q(z) \in \mathbb{Q}(z)$ is a single global rational function (proving via the $2$-adic Schwarz Lemma on $\tilde{c}(w) = c(2^{12} w)$ that exponential odd denominators such as $5 \cdot 3^{4n+12}$ are provably height-optimal for non-rational Tate-analytic avoiding models).

---

## 6. Arithmetic Structure and Adelic Non-Separation Inside Wall C

Because Walls A and B both collapse onto Wall C, any attack on Bailey–Crandall Hypothesis A must operate directly on rational-function forcing $c_n = P(n)/Q(n) \in \mathbb{Q}(n)$ and its rational orbit $y_{n+1} = u_{n+1}/v_{n+1} = \{S_n\}$.

### 6.1 Unconditional All-$n$ $p = 5$ Non-Cancellation on Actual BBP $A(n)$

For a fixed prime $p$, one might ask whether cancellation can ever suppress $v_p(v_{n+1})$ below the naive LCM exponent $v_p(L_n)$. While primes such as $3, 7, 11, 13, 19, 31, 37, 41$ exhibit genuine inter-pole cancellation runs in $S_n$ ([m4-adelic-wall-c.md](m4-adelic-wall-c.md) §1.1), the prime $p = 5$ is **rigidly immune** at every $n \ge 0$.

**Theorem 6.1 (Unconditional All-$n$ $5$-Adic Non-Cancellation)**
*(Lean-formalized in [FiveAdicNonCancellation.lean](../PiDisjunctivity/BBP/FiveAdicNonCancellation.lean); source: [m4-adelic-wall-c.md](m4-adelic-wall-c.md) §1.2, Cycle 9 Theorem 1.1.)*
For every $n \ge 0$, let $e(n) := \lfloor \log_5(8n + 5) \rfloor = \max\{e \ge 1 : 5^e \le 8n + 5\}$ (`fiveExp n`). Then:
1. $5^{e(n)} S_n$ is $5$-integral with exact leading residue modulo $5$ (`bbpPartialSumRat_five_leading_residue_reduced`):
   $$5^{e(n)} S_n \equiv \begin{cases} -1 \pmod 5 & \text{if } 2n + 1 < 5^{e(n)}, \\ +1 \pmod 5 & \text{if } 2n + 1 \ge 5^{e(n)}. \end{cases}$$
2. Consequently, $v_5(S_n) = -e(n)$ (`bbpPartialSumRat_padicValRat_five`), $v_5(v_{n+1}) = e(n)$ (`bbpPartialSumRat_den_multiplicity_five`), and $v_5(v_{n+1}) = \max_{0 \le j \le n} v_5(\operatorname{den}(A(j)))$ (`bbpPartialSumRat_den_padicValNat_five_eq_sup`): the prime $5$ never cancels—not even partially—at any step $n \ge 0$.

*Proof sketch.* Because $5^e \equiv 5 \pmod 8$ ($e$ odd) and $5^e \equiv 1 \pmod 8$ ($e$ even), the multiples $k \cdot 5^e$ ($k \in \{1, 2, 3, 4\}$) meet the BBP denominator classes $\{1, 4, 5, 6\} \bmod 8$ only at $k = 1$ (first pole $j_0(e)$, contributing residue $-1 \bmod 5$) and $k = 4$ (second pole $j_*(e) = (5^e - 1)/2$, contributing $-2/(4 \cdot 5^e) = -1/(2 \cdot 5^e) \equiv +2 \cdot 5^{-e} \pmod{5^{1-e}}$). Because $16 \equiv 1 \pmod 5$, non-pole steps preserve $5^e S_n \bmod 5$, shifting $-1 \mapsto -1 + 2 = +1 \pmod 5$ at $j_*(e)$; neither residue vanishes modulo $5$. $\square$

### 6.2 Avoiding Wall-C Models $4 C(n)$ and $F(n)$, Mirror Forcing $-A^-(n)$, and Adelic Non-Separation

Does exponential denominator growth $\log v_{n+1} \asymp n$ or top-octave primorial divisibility force orbit density inside Wall C? Decisively **no**: avoiding Wall-C models achieve **strictly higher** exponential denominator growth than $\pi$ itself.

Consider the null-BBP rational forcing $4 C(n) = A^+(n) + A^-(n)$ (`nullBBPFourRat`), where $A^+ = A$ and
$$A^-(n) := -\frac{4}{8n+2} - \frac{2}{8n+3} - \frac{2}{8n+4} + \frac{1}{2(8n+7)},$$
the non-telescoping, strictly positive, completely monotone avoiding Wall-C forcing $F(n) := \frac{1}{2}(f_n - C(n) + C(n+1))$ (`wallCFModelRat`, with $f_n = 16 t_n - t_{n+1}$ from §4.2), and the mirror BBP forcing $-A^-(n) = A(n) - 4 C(n)$ (`mirrorBBPRat`).

**Theorem 6.2 (Wall-C Avoiding Models, Mirror Forcing, and Top-Octave Primorial Divisibility)**
*(Core algebraic, avoidance, prime-compression, and top-octave primorial results Lean-formalized in [WallCAvoidingModels.lean](../PiDisjunctivity/BBP/WallCAvoidingModels.lean); PNT height asymptotics and Sylow non-separation paper-level in [m4-adelic-wall-c.md](m4-adelic-wall-c.md) §§1.3–1.4, Cycle 9 Theorem 1.2.)*

1. *(Null-BBP avoiding model $4 C(n)$):* $\sum_{j=0}^\infty 4 C(j)\, 16^{-j} = 0$ (`nullBBPFour_hasSum_zero`); its zero-initialized orbit satisfies $y_{n+1}^{(4C)} \in (0, \frac{1}{40})$ for all $n \ge 1$ (`nullBBPFourRecurrence_avoids`, avoiding $> 97.5\%$ of $[0, 1)$); every prime-compression constant $C_{h, \ell}^{(4C)}$ is nonzero (`nullBBPFourCompressionConst_ne_zero`); and the reduced denominator of $S_n^{(4C)}$ is odd and divisible by **every** prime $p \in (4n+3, 8n+7]$ (`prod_top_octave_primes_dvd_nullBBPFourPartialSumRat_den`). On paper, prime-compression bounds plus PNT yield $\log v_{n+1}^{(4C)} = 8n + o(n)$ unconditionally.
2. *(Completely monotone non-telescoping avoiding model $F(n)$):* $F(n)$ is strictly positive and strictly decreasing (`wallCFModelRat_pos`, `wallCFModelRat_strictAnti`) with positive moment kernel on $[0, 1]$ (`wallCFModelRat_eq_integral`); its zero-initialized orbit satisfies $y_{n+1}^{(F)} \in (\frac{31}{350}, \frac{11}{21})$ for all $n \ge 0$ (`wallCFRecurrence_avoids`); and the reduced denominator of $S_n^{(F)}$ is divisible by every prime $p \in (\max(7, 4n+7), 8n+7]$ (`prod_top_octave_primes_dvd_wallCFPartialSumRat_den`). On paper, $\log v_{n+1}^{(F)} = 8n + o(n)$ unconditionally—strictly exceeding $\pi$'s $6n + o(n)$!
3. *(Mirror forcing $-A^-(n)$ for $\pi$):* $\sum_{j=0}^\infty (-A^-(j))\, 16^{-j} = \pi$ (`mirrorBBP_hasSum_pi`), yet its top-octave denominator support is **strictly disjoint** from $A(n)$'s: every prime $p \in (4n+3, 8n+7]$ with $p \equiv 3 \pmod 4$ divides $\operatorname{den}(S_n^{(-A^-)})$ (`prod_top_octave_three_mod_four_primes_dvd_mirrorBBPPartialSumRat_den`), whereas no prime $p \in (4n+3, 8n+5]$ with $p \equiv 1 \pmod 4$ divides it (`not_prime_dvd_mirrorBBPPartialSumRat_den_of_top_octave_one_mod_four`), giving $\log v_{n+1}^{(-A^-)} = 6n + o(n)$ on paper.

*Paper-level three-way adelic / Sylow non-separation ([m4-adelic-wall-c.md](m4-adelic-wall-c.md) §1.4; [m4-multiprime-bbp-dynamics.md](m4-multiprime-bbp-dynamics.md) §1):*
Decomposing $y_{n+1} \equiv \sum_{3 \le p \le 8n+5} y_{n+1}^{(p)} \pmod 1$ via $\mathbb{Q}/\mathbb{Z} \cong \bigoplus_p \mathbb{Z}[1/p]/\mathbb{Z}$ yields the exact decoupled Sylow recurrence $y_{n+1}^{(p)} = \{16 y_n^{(p)} + A^{(p)}(n)\}$. Neither the adelic product formula (giving only Liouville repulsion $e^{-6n + o(n)}$), nor raw BBP Diophantine quality ($\frac{\log 16}{6 + \log 16} \approx 0.31605$), nor the carry Mahler measure ($\frac{1}{n}\log M(P_n) \to 0$), nor the full Sylow tower separates $A(n)$ from avoiding orbits:
1. Irrational altered seeds $\alpha = \{(\xi - \pi)/16\}$ share the **exact** forcing and zero-initialized rational Sylow towers $(A^{(p)}(n))_p, (y_{n+1}^{(p)})_p$, differing only by the Archimedean twist $16^{n+1}\alpha$.
2. Rational altered seeds $\alpha = r/s$ preserve the product formula, $\log v_{n+1}$ up to $\log s$, and $(y_{n+1}^{(p)})$ at all $p \nmid s$.
3. Inside Wall C itself, $4 C(n)$ shares the **exact same** top-octave $1 \bmod 4$ Sylow components $y_{n+1}^{(4C, p)} = y_{n+1}^{(A, p)} = \{4 \cdot 16^n / p\}$ (satisfying the Fermat-collapse shell recurrence of [m4-multiprime-bbp-dynamics.md](m4-multiprime-bbp-dynamics.md) Proposition 1.1) and exhibits identical Rayleigh-independent pairwise small-prime correlations (RMS $0.0237$ vs. $0.0225$, Rayleigh $0.0224$ at $N = 2000$), yet its smooth and rough shells are **100% anti-phase-locked** ($|C(1, 1)| = 1.0000$). The sole invariant distinguishing $A(n)$ from $4 C(n)$ and $F(n)$ is irrationality of $\sum c_n 16^{-n}$ ($\pi$ vs. $0$ and $\frac{32}{21}$)—i.e., Bailey–Crandall Hypothesis A itself.

### 6.3 Summary of Closed Auxiliary Barriers (Paper-Level)

Three additional non-shadow frontiers were audited and closed on paper:

1. **BBP denominator-to-base phase transition $\rho_{\mathrm{BBP}}$ and Cantor-proximity no-go ([m4-non-shadow-obstructions.md](m4-non-shadow-obstructions.md) §6):** Defining $\rho_{\mathrm{BBP}}(\theta, b) := \lambda / \log |b|$ (where $\log L_n \sim \lambda n$), classic base-$16$ BBP for $\pi$ is **supercritical** ($\rho_{\mathrm{BBP}}(\pi, 16) = 6 / \log 16 \approx 2.1640 > 1$, as is $\log 2$ with $1/\log 2 \approx 1.4427$), so $2$-adic congruences mod $16^L$ cover every residue class $\sim e^{3.227 n}$ times and impose zero digit sparsity (in contrast to subcritical $\log(16/15)$ with $\rho \approx 0.3607$). Simultaneously, for any missing-digit Cantor set $K_{16}^{\neq d_w}$ of dimension $s_1 = \log_{16}(15) \approx 0.9767$, driving the expected count $q_n (15/16)^{\lceil \tau_n \log_{16} q_n \rceil}$ of rationals $p/q_n$ below $1$ requires approximation exponent $\tau_n > \tau_{\mathrm{crit}} = (1 - s_1)^{-1} \approx 42.96$ (and $> 705$ for length-$2$ words), impossible for any rational approximation sequence to $\pi$ by Zeilberger–Zudilin (2020) ($\mu(\pi) \le 7.1032$).
2. **Exact $2$-adic five-logarithm closed form and transcendence of $H(16)$, and the $G$-function/$2$-Mahler barrier ([m4-mahler-separation.md](m4-mahler-separation.md)):** Writing $H(z) = \sum_{n \ge 0} A(n) z^n$, exact partial-fraction integration in $\mathbb{Q}_2(\sqrt{2})$ proves the exact $2$-adic identity (verified mod $2^{100}$)
   $$64\, H(16) = 13\log_2(5) + 3\log_2(3) - 32\arctan_2(2) + 60\left(\frac{\log_2(1+\sqrt{2})}{\sqrt{2}} + \frac{\arctan_2(\sqrt{2})}{\sqrt{2}}\right) \in \mathbb{Z}_2^\times,$$
   identifies the reflected zero $B(-1) = 0$ geometrically as $H_\infty(1/16) = 0$ on $|z|_2 > 1$, and establishes **transcendence of $H(16)$ over $\mathbb{Q}$** by verifying multiplicative independence of $\{5, 3, \frac{1+2i}{1-2i}, 1+\sqrt{2}, \frac{1+i\sqrt{2}}{1-i\sqrt{2}}\}$ in $\mathbb{Q}(\zeta_8)$ and applying the **$p$-adic Analytic Subgroup Theorem** (Fuchs–Pham 2015/2016) to $\mathbb{G}_a \times \mathbb{G}_m^5$ at $4\log_2 \alpha_j$. Nevertheless, $z = 16$ imposes zero $2$-adic obstruction on $2$-Mahler carry series $K(z)$ (since $1 - 16^2 = -255 \in \mathbb{Z}_2^\times$), radial $z \to 1^-$ asymptotics decouple $H(z)$ into an $O(1)$ tail term $-z E(z)$, finite-prefix certification excludes homogeneous $2$-Mahler equations through order $r \le 10$ ($M = 600$) with $2$-kernel lower bound $|\mathrm{ker}_2(b)| \ge 254$, and hybrid $G$-function/Mahler transcendence engines are blocked by the operator non-commutation relation $\theta \circ \sigma_2 = 2\,\sigma_2 \circ \theta$ (together with $G$-function denominator growth $\sigma(H) = e^6 \approx 403.43 \gg 16$).
3. **Non-binary algebraic-integer BBP formulas & multi-base rigidity ([m4-non-shadow-obstructions.md](m4-non-shadow-obstructions.md) §3):** Exact Gaussian norm-$5$ ($\lambda_5 = 1 + 2i$, cf. Zudilin 2024) and Eisenstein norm-$13$ ($\lambda_{13} = 1 + 2i\sqrt{3}$) BBP identities for $\pi$ produce non-contractive real tails and open 2D torus recurrences, while Shmerkin (2019) / Wu (2019) dimension gaps ($1 - \dim_H(X_w) \le 0.0233$) and Host (1995) / Hochman–Shmerkin (2015) / Baker–Banaji (2025) prevent non-binary normality of $\pi$ or absolute normality of $\pi^2$ from ruling out $\pi \in 3 + X_w$.

---

## 7. Lean 4 Formalization Architecture, Trust Base, and Verification

### 7.1 Toolchain and Module Dependency Structure

All 15 modules are built and type-checked under `leanprover/lean4:v4.37.0-rc1` with Mathlib `v4.37.0-rc1` (part of a 53-file, 21,381-LOC `PiDisjunctivity` library, exported via [`PiDisjunctivity.lean`](../PiDisjunctivity.lean) and audited in [`Test.lean`](../Test.lean)). The dependency graph of the 15 standalone modules is cleanly layered with zero circular imports and zero dependencies on `PiDisjunctivity.Conjectures`:

```mermaid
flowchart TD
    subgraph Foundations["Foundations (existing library)"]
        DEF["Definitions.lean"]
        DIG["Digits.lean"]
        CYL["Cylinders.lean"]
        RPF["BBP/RationalPrefix.lean"]
    end

    subgraph PhaseA["Phase A (4 modules, 2,053 LOC)"]
        HC["Moments/HausdorffChebyshev.lean"]
        HLC["Moments/HausdorffLeibnizCollapse.lean"]
        ASC["BBP/AlteredSeedCountermodel.lean"]
        FAN["BBP/FiveAdicNonCancellation.lean"]
    end

    subgraph PhaseB["Phase B + I1 Refactor (8 modules, 6,836 LOC)"]
        NORM["Stoneham/Normality.lean"]
        DIV["Stoneham/DivisorBound.lean"]
        WEYL["Stoneham/WeylDifferencing.lean"]
        LTE["Stoneham/SimultaneousLTE.lean"]
        MPES["Stoneham/MultiPrimeExpSum.lean"]
        PH["Stoneham/PlateauHelpers.lean"]
        SBBP["Stoneham/SmoothBBPNormal.lean"]
        MSN["Stoneham/MultiStonehamNormal.lean"]
    end

    subgraph PhaseC["Phase C (3 modules, 5,752 LOC)"]
        WALLC["BBP/WallCAvoidingModels.lean"]
        DIP["BBP/CancellingDipoleCountermodel.lean"]
        TWO["BBP/TwoAdicSmoothCountermodel.lean"]
    end

    HC --> HLC
    RPF --> ASC
    RPF --> FAN
    RPF --> WALLC
    DEF --> DIP
    DEF --> TWO
    CYL --> TWO
    DEF --> NORM
    DIG --> NORM
    NORM --> WEYL
    DIV --> WEYL
    WEYL --> MPES
    LTE --> MPES
    MPES --> SBBP
    PH --> SBBP
    MPES --> MSN
    PH --> MSN
```

### 7.2 Trust Base, Conjecture Isolation, and `Test.lean` Audit

1. **Zero `sorry` and zero custom axioms:** Across all 15 modules (14,641 LOC), there are zero occurrences of `sorry`, zero `axiom` declarations, and zero unchecked `native_decide` trust shortcuts.
2. **Conjecture isolation:** Open conjectures (`PiHexadecimalDisjunctivity` and `PiHexadecimalOrbitClosure`) live exclusively as `def` predicates in [`PiDisjunctivity/Conjectures.lean`](../PiDisjunctivity/Conjectures.lean) (24 LOC) and are never imported by any of the 15 modules.
3. **Automated axiom and non-vacuity audit in [`Test.lean`](../Test.lean) (3,926 LOC):**
   - Across the entire repository, [`Test.lean`](../Test.lean) enforces **263** `#guard_msgs (whitespace := lax) in #print axioms` guards; **every single one of the 263 guarded declarations** depends solely on the standard Lean 4 axiom set `[propext, Classical.choice, Quot.sound]`.
   - Specifically for the 15 Phase A, B, and C modules, [`Test.lean`](../Test.lean) contains **61 axiom guards** and **43 concrete non-vacuous `example` instantiations**:
     - `Wave2PhaseAAudit`: **11** axiom guards and **12** concrete instantiations (including Dirac-measure sharp-boundary tests for `hausdorff_moment_width_le` and `fixed_poly_den_hausdorff_collapse`, `fiveExp 2 = 1 ∧ fiveExp 3 = 2`, and explicit Cantor altered-seed avoidance).
     - `Wave2PhaseBAudit`: **20** axiom guards and **11** concrete instantiations (including `IsNormalInBase 16 (smoothBBP 16 {3, 5})`, `IsNormalInBase 16 (stonehamConst 16 3 + stonehamConst 16 5)`, the non-coprime pairwise multiplicatively independent triple `multiStonehamSum 16 ![3, 5, 15]`, direct Theorem A instantiation on `{3, 5}`, and the odd-base resonance case `b = 3, S = {2, 7}` where $2 \mid \operatorname{ord}_7(3) = 6$).
     - `Wave2PhaseCAudit`: **30** axiom guards and **20** concrete instantiations (explicit avoidance, kernel positivity, and top-octave prime divisibility at $p = 11, 13$ for $4 C(n)$, $F(n)$, and $-A^-(n)$, plus concrete $K = 2$ cancelling-dipole, $r = 2, K = 2$ $2$-adic isometry, odd polynomial-denominator, and BBP-asymptotic checks).

---

## 8. Open Problems and Frontier Benchmarks

The positive results of Part I and the rigidity-collapse map of Part II sharpen four concrete open benchmarks:

1. **Dependent composite-$g$ multi-prime Stoneham sums:** Extend Theorem B(2) to arbitrary positive integer linear combinations $\sum_{r=1}^s w_r \alpha_{b, c_r}$ without `PairwiseMultIndep`, overcoming prime-specific partial cancellations such as $\alpha_{2, 15} + 14\,\alpha_{2, 225}$ (where $v_5$ cancels identically on alternating intervals while $v_3$ survives).
2. **Wall C / Bailey–Crandall Hypothesis A for $\log 2$ ($c_n = 1/n$):** Prove equidistribution (or even disjunctivity / non-trivial orbit density) for the simplest dense-prime supercritical Wall-C forcing $y_{n+1} = \{2 y_n + 1/(n+1)\}$ ($\rho_{\mathrm{BBP}}(\log 2, 2) = 1/\log 2 \approx 1.4427 > 1$), which already exhibits the full Regime-4 squarefree-prime cliff of §3.3.
3. **Value-level differential–Mahler separation (non-automaticity of $\pi$ and $\log 2$):** Establish that $\pi$ (or $\log 2$) is not $2$-automatic / not a $2$-Mahler number, bridging the gap between function-level differential hypertranscendence of $2$-Mahler functions (Adamczewski–Dreyfus–Hardouin 2021) and value-level disjointness at $z_0 = 1/16$ despite the non-commutation barrier $\theta \circ \sigma_2 = 2\,\sigma_2 \circ \theta$.
4. **Hexadecimal disjunctivity and base-$16$ normality of $\pi$:** Prove `PiHexadecimalDisjunctivity` (`IsDisjunctive 16 Real.pi`) or `IsNormalInBase 16 Real.pi`. By §§4–6, any proof operating through the BBP recurrence must simultaneously exploit global rationality of $A(n) \in \mathbb{Q}(n)$, exact initialization $y_0 = 0$, irrationality of $\pi$, and cross-shell decoupling across all odd primes $p \le 8n + 5$.

---

## References

- B. Adamczewski and J. P. Bell, *Diagonalization and rationalization of algebraic Laurent series*, Ann. Sci. Éc. Norm. Supér. 46 (2013), 963–1004; *A problem about Mahler functions*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 17 (2017), 1301–1355.
- B. Adamczewski and Y. Bugeaud, *On the complexity of algebraic numbers I. Expansions in integer bases*, Ann. of Math. 165 (2007), 547–565.
- B. Adamczewski, T. Dreyfus, and C. Hardouin, *Hypertranscendence and linear difference equations*, J. Amer. Math. Soc. 34 (2021), 475–503.
- B. Adamczewski and C. Faverjon, *Méthode de Mahler: relations linéaires, transcendance et applications aux nombres automatiques*, Proc. Lond. Math. Soc. 115 (2017), 55–90; *Transcendence of Mahler functions and Cobham's theorem for automatic numbers*, Ann. of Math. 204 (2026), 455–533.
- R. Aimino, M. Nicol, and S. Vaienti, *Annealed and quenched limit theorems for random expanding dynamical systems*, Probab. Theory Related Fields 162 (2015), 233–274.
- A. Algom, F. Rodriguez Hertz, and Z. Wang, *Polynomial Fourier decay and a cocycle version of Dolgopyat's method for self-conformal measures*, arXiv:2306.01275 (2024).
- D. H. Bailey and J. M. Borwein, *Nonnormality of Stoneham constants*, Ramanujan J. 29 (2012), 409–422; *Normal numbers and pseudorandom generators*, in *Computational and Analytical Mathematics*, Springer (2013), 1–18.
- D. H. Bailey, P. B. Borwein, and S. Plouffe, *On the rapid computation of various polylogarithmic constants*, Math. Comp. 66 (1997), 903–913.
- D. H. Bailey and R. E. Crandall, *On the random character of fundamental constant expansions*, Exp. Math. 10 (2001), 175–190.
- D. H. Bailey and R. E. Crandall, *Random generators and normal numbers*, Exp. Math. 11 (2002), 527–546.
- S. Baker and A. Banaji, *Polynomial Fourier decay for fractal measures and their pushforwards*, Math. Ann. 392 (2025), 209–261.
- J. P. Bell and M. Coons, *Transcendence tests for Mahler functions*, Proc. Amer. Math. Soc. 145 (2017), 1061–1070.
- J.-P. Bézivin, *Sur une classe d'équations fonctionnelles non linéaires*, Funkcial. Ekvac. 37 (1994), 263–271.
- J. M. Borwein, D. Borwein, and W. F. Galway, *Finding and excluding $b$-ary Machin-type BBP formulae*, Canad. J. Math. 56 (2004), 897–925.
- J. Bourgain and M.-C. Chang, *A sum-product estimate in algebraic extensions and exponential sums over subgroups*, J. Amer. Math. Soc. 19 (2006), 735–755.
- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184 (2016), 633–682.
- R. Broderick, L. Fishman, D. Kleinbock, A. Reich, and B. Weiss, *The set of badly approximable vectors is strongly $C^1$ incompressible*, Math. Proc. Cambridge Philos. Soc. 153 (2012), 319–339.
- A. Brumer, *On the units of algebraic number fields*, Mathematika 14 (1967), 121–124.
- Y. Bugeaud, *On the rational approximation to the Thue–Morse–Mahler numbers*, Ann. Inst. Fourier 61 (2011), 2065–2076.
- Y. Bugeaud, *Distribution Modulo One and Diophantine Approximation*, Cambridge Univ. Press, 2012.
- Y. Bugeaud, G.-N. Han, Z.-Y. Wen, and J.-Y. Yao, *Hankel determinants of the Thue–Morse sequence*, Int. Math. Res. Not. IMRN (2016), 1923–1955.
- Y. Bugeaud and D. H. Kim, *A new complexity function, repetitions in Sturmian words, and irrationality exponents of Sturmian numbers*, Trans. Amer. Math. Soc. 371 (2019), 3281–3308.
- J. Cilleruelo, *The least common multiple of a quadratic sequence*, Compos. Math. 147 (2011), 1129–1150.
- J.-P. Conze and A. Raugi, *Limit theorems for sequential expanding dynamical systems on $[0, 1]$*, Contemp. Math. 430 (2007), 89–121.
- F. M. Dekking, *Transcendance du nombre de Thue–Morse*, C. R. Acad. Sci. Paris Sér. A-B 285 (1977), A157–A160.
- H. Dette and W. J. Studden, *The Theory of Canonical Moments with Applications in Statistics, Probability, and Analysis*, Wiley, 1997.
- T. Eirola, O. Nevanlinna, and S. Yu. Pilyugin, *Limit shadowing property*, Numer. Funct. Anal. Optim. 18 (1997), 75–92.
- C. Fuchs and P. H. Pham, *The $p$-adic analytic subgroup theorem*, p-Adic Numbers Ultrametric Anal. Appl. 7 (2015), 143–156; *A $p$-adic version of the analytic subgroup theorem*, Glas. Mat. 51 (2016), 315–334.
- N. Haydn, M. Nicol, A. Török, and S. Vaienti, *Almost-sure invariance principle for sequential and non-stationary dynamical systems*, Trans. Amer. Math. Soc. 369 (2017), 5293–5316.
- M. Hochman and P. Shmerkin, *Equidistribution from fractal measures*, Invent. Math. 202 (2015), 427–479.
- B. Host, *Nombres normaux, entropie, translations*, Israel J. Math. 91 (1995), 419–428.
- D. Kleinbock, E. Lindenstrauss, and B. Weiss, *On fractal measures and Diophantine approximation*, Selecta Math. 10 (2004), 479–523.
- J. C. Lagarias, *On the normality of arithmetical constants*, Exp. Math. 10 (2001), 355–368.
- K. Mahler, *Arithmetische Eigenschaften der Lösungen einer Klasse von Funktionalgleichungen*, Math. Ann. 101 (1929), 342–366.
- K. Mischaikow, H. Smith, and H. R. Thieme, *Asymptotically autonomous semiflows: chain recurrence and Lyapunov functions*, Trans. Amer. Math. Soc. 347 (1995), 1669–1685.
- C. Mosquera and P. Shmerkin, *Self-similar measures: asymptotic bounds for the dimension and Fourier decay of smooth images*, Ann. Acad. Sci. Fenn. Math. 43 (2018), 823–834.
- K. Nishioka, *Mahler Functions and Transcendence*, Lecture Notes in Math. 1631, Springer, 1996.
- P. Philippon, *Groupes de Galois et nombres automatiques*, J. Lond. Math. Soc. 92 (2015), 596–614.
- M. Poulet and T. Rivoal, *Asymptotics of Mahler functions*, Int. J. Number Theory 20 (2024), 2187–2226.
- R. Schäfke and M. F. Singer, *Consistent systems of linear differential and difference equations*, J. Eur. Math. Soc. 21 (2019), 2751–2792.
- W. H. Schikhof, *Ultrametric Calculus: An Introduction to $p$-Adic Analysis*, Cambridge Univ. Press, 1984.
- J.-P. Serre, *Lectures on the Mordell–Weil Theorem*, 3rd ed., Vieweg, 1997.
- P. Shmerkin, *On Furstenberg's intersection conjecture, self-similar measures, and the $L^q$ norms of convolutions*, Ann. of Math. 189 (2019), 319–391.
- R. G. Stoneham, *On absolute $(j, \varepsilon)$-normality in the rational fractions with applications to normal numbers*, Acta Arith. 22 (1973), 277–286.
- R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Cambridge Univ. Press, 1997.
- M. Waldschmidt, *Transcendence measures for exponentials and logarithms*, J. Austral. Math. Soc. Ser. A 25 (1978), 445–465.
- B. Weiss, *Almost no points on a Cantor set are very well approximable*, Proc. R. Soc. Lond. Ser. A 457 (2001), 949–952.
- M. Wu, *A proof of Furstenberg's conjecture on the intersections of $\times p$- and $\times q$-invariant sets*, Ann. of Math. 189 (2019), 707–751.
- G. Wüstholz, *Algebraische Punkte auf analytischen Untergruppen algebraischer Gruppen*, Ann. of Math. 129 (1989), 501–517.
- D. Zeilberger and W. Zudilin, *The irrationality measure of $\pi$ is at most $7.103205334137\dots$*, Mosc. J. Comb. Number Theory 9 (2020), 407–419.
- W. Zudilin, *A BBP-style computation for $\pi$ in base $5$*, arXiv:2409.10097 (2024).
