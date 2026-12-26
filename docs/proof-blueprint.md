# Proof dependency and status index

Updated 2026-11-26 with the incomplete M4 research outcome; B3 remains checked. This indexes
[proof-plan.md](proof-plan.md), the sole mathematical roadmap. Validation and
review evidence are in [research-log.md](research-log.md). All Lean names below
are in namespace `PiDisjunctivity` and exported by the library root.

**Target remains unproved:** `PiHexadecimalDisjunctivity`, whose unchanged
definition is `IsDisjunctive 16 Real.pi`. B1 is implemented, including rational
algebra, the primitive derivative, integral evaluation, and the full `HasSum`.
B2 split, recurrence/range, the exact orbit bridge, and B3 tail control are
checked. Universal visitation remains unproved; B3 acceptance is in its handoff.

## Notation and status vocabulary

For this index only, put

\[
t_n(x)=\operatorname{fract}(16^n x),\qquad
I(k,m)=[m/16^k,(m+1)/16^k),
\]
\[
H(x)\iff\forall k,m\in\mathbb N,\ m<16^k\Rightarrow
  \exists n\in\mathbb N,\ t_n(x)\in I(k,m).
\]

`H` and `I` are mathematical abbreviations in this document, not new Lean
definitions. Bounds on `m` in Lean use naturals, so nonnegativity is implicit;
interval arithmetic uses reals. Each occurrence index may depend on `k,m`.

- **Checked:** compiled proof with type and axiom guards; conditional results
  still retain every stated hypothesis.
- **Known / unformalized:** established mathematics or a standard argument
  outlined in the roadmap; no project Lean proof is claimed.
- **Proposed:** precise candidate statement still needing verification.
- **Open / blocked:** missing mathematical argument, or a node depending on it.
- **Rejected route:** an invalid inference, not an unproved Lean theorem.

## Checked foundation and pilot

| Node | Exact claim and hypotheses | Dependencies and evidence | Role/status |
| --- | --- | --- | --- |
| F1: word range | For every `k : ℕ`, `s : Fin k → Fin 16`, `blockValue k s < 16 ^ k`. For every `m : ℕ` with `m < 16 ^ k`, there exists such an `s` with `blockValue k s = m`. | `blockValue_lt`, `exists_blockValue_eq` in [BlockValue.lean](../PiDisjunctivity/BlockValue.lean); recursive `blockValue`, natural quotient/remainder; guarded in `Test.lean`. | **Checked.** Converts between all fixed-length words and all cell indices; retains leading zeros. |
| F2: word/cell | For `x : ℝ`, `hx : 0 ≤ x`, `n k : ℕ`, `s : Fin k → Fin 16`: `(∀ i : Fin k, baseDigit 16 x (n + i.val) = (s i).val) ↔ t_n(x) ∈ I(k, blockValue k s)`. | `block_iff_mem_interval` in [Cylinders.lean](../PiDisjunctivity/Cylinders.lean); `baseDigit_fract_pow`, fixed-length injectivity, scaled-floor reconstruction; guarded in `Test.lean`. | **Checked.** Connects a visit to every digit of one contiguous word. Includes `k = 0`. |
| F3: alternative orbit criterion | For `x : ℝ`, `0 ≤ x`: `IsDisjunctive 16 x ↔ closure (hexadecimalOrbit x) = Set.Icc (0 : ℝ) 1`. Also `PiHexadecimalDisjunctivity ↔ PiHexadecimalOrbitClosure`. | `isDisjunctive_iff_orbitClosure`, `piHexadecimalDisjunctivity_iff_orbitClosure` in [OrbitEquivalence.lean](../PiDisjunctivity/OrbitEquivalence.lean); F1, F2, real topology, π positivity for specialization; guarded. | **Checked.** Alternative assembly route; proves neither side for π. |
| P1: interval criterion | For `x : ℝ`, `hx : 0 ≤ x`: `IsDisjunctive 16 x ↔ H(x)`. | `isDisjunctive_iff_hitsHexadecimalIntervals` in [OrbitCriteria.lean](../PiDisjunctivity/OrbitCriteria.lean); F1 and F2 only. New type/axiom guard in `Test.lean`. | **Checked in pilot.** Shows the interval obligation is exactly the existing conjecture for nonnegative inputs. |
| P2: π reduction | `H(Real.pi) → PiHexadecimalDisjunctivity`. | `piHexadecimalDisjunctivity_of_hitsHexadecimalIntervals` in the same module; P1 and Mathlib's `Real.pi_pos.le`; new type/axiom guard. | **Checked conditional theorem.** Step 2 complete. Its premise is still open. |
| F4: late occurrences | For `b : ℕ`, `2 ≤ b`, `x : ℝ`, **assuming** `IsDisjunctive b x`, every `k : ℕ`, `s : Fin k → Fin b`, `N : ℕ` admits `n ≥ N` with `∀ i : Fin k, baseDigit b x (n + i.val) = (s i).val`. | `isDisjunctive_occurs_ge` in [Disjunctivity.lean](../PiDisjunctivity/Disjunctivity.lean); zero-padding a word; guarded. | **Checked conditional theorem.** A consequence after solving the target, never an independent premise for it. |

[Test.lean](../Test.lean) is the executable audit inventory. The
[formulation follow-up](review-follow-up.md) and dated handoffs retain historical
counts and validation evidence. Each checked theorem keeps its actual guarded
axiom list; no claim here is an added axiom.

## Remaining BBP route

B1, B2 and B3 below are checked. V remains an unproved specification from
roadmap Step 5; no corresponding visitation theorem is claimed.
The general B4 and P3 lemmas are now checked and
exported; they contain no BBP-specific definitions. For the remaining nodes,
define, in real arithmetic,

\[
A(j)=\frac4{8j+1}-\frac2{8j+4}-\frac1{8j+5}-\frac1{8j+6},\quad
S_n=\sum_{j=0}^{n}16^{n-j}A(j),\quad
R_n=\sum_{r=0}^{\infty}\frac{A(n+r+1)}{16^{r+1}},
\]
\[
y_0=0,\qquad y_{n+1}=\operatorname{fract}(16y_n+A(n)).
\]

Here `A(j)`, `S_n`, `R_n`, and `y_n` are implemented as `bbpCoeff`,
`bbpPartialSum`, `bbpTail`, and `bbpRecurrence`. All indices are natural numbers. The tail is reindexed from
the roadmap's `r ≥ 1` sum to start at zero. The exported `hasSum_bbpTail` supplies convergence for the defined analytic tail.

| Node | Exact claim and hypotheses | Dependencies/evidence | Role/status |
| --- | --- | --- | --- |
| B1a: coefficient and term integral | For every `j : ℕ`, `∫ x in (0 : ℝ)..1, (x^8/16)^j * (4 - 2*x^3 - x^4 - x^5) = bbpCoeff j / (16 : ℝ)^j`. No hypotheses. | `bbpCoeff`, `integral_bbpTerm` in [Series.lean](../PiDisjunctivity/BBP/Series.lean); polynomial continuity, integral linearity, and Mathlib `integral_pow`. Root export, exact type/axiom guard, coefficient expansion and zero-index check in `Test.lean`. | **Checked.** Supplies only the term integral (T1). No series convergence, interchange, or π evaluation. |
| B1b: pointwise series and domination | For every `x ∈ Set.Icc (0 : ℝ) 1`, `HasSum (fun j : ℕ => (x^8/16)^j * (4 - 2*x^3 - x^4 - x^5)) ((4 - 2*x^3 - x^4 - x^5)/(1-x^8/16))`; for every such `x` and every `j : ℕ`, the term norm is at most `8*(1/16)^j`. | `hasSum_bbpTerm`, `norm_bbpTerm_le` in [Series.lean](../PiDisjunctivity/BBP/Series.lean); ratio/denominator bounds, geometric summation, power and absolute bounds. Root-exported; full type/axiom guards, endpoint and zero-index checks. | **Checked.** Supplies T2 and the pointwise bound for T3; not measurability, summability/integrability instances, interchange, or π evaluation. |
| B1c: sum/integral interchange | `HasSum (fun j : ℕ => bbpCoeff j / (16 : ℝ)^j) (∫ x in (0 : ℝ)..1, (4 - 2*x^3 - x^4 - x^5)/(1-x^8/16))`. No hypotheses. | `hasSum_bbpCoeff_integral` in [Series.lean](../PiDisjunctivity/BBP/Series.lean); B1a/B1b and pinned interval dominated convergence, with all five premises discharged locally. Root-import full type/axiom audit. | **Checked.** Supplies T3 and the coefficient-series bridge to the unevaluated integral. No π evaluation or visitation. |
| B1d: rational decomposition | For `x ∈ Icc (0 : ℝ) 1`, `(4-2*x^3-x^4-x^5)/(1-x^8/16) = (-4*x)/(2-x^2) - 4*(x-2)/(x^2-2*x+2)`. | `bbpKernel_eq_partialFractions` in [Series.lean](../PiDisjunctivity/BBP/Series.lean); local denominator bounds, field and ring algebra; full type/axiom guard. | **Checked.** T4 supplies the derivative normalization. |
| B1e: primitive derivative | For `x ∈ Icc (0 : ℝ) 1`, `HasDerivAt (fun y => 2*log(2-y^2)-2*log(y^2-2*y+2)+4*arctan(y-1)) ((4-2*x^3-x^4-x^5)/(1-x^8/16)) x`. | `hasDerivAt_bbpPrimitive`; positive log arguments, chain rules, T4; full type/axiom guard. | **Checked.** Ordinary derivative at every point including endpoints; no unproved analytic premise. |
| B1f: integral evaluation | `(∫ x in (0 : ℝ)..1, (4-2*x^3-x^4-x^5)/(1-x^8/16)) = Real.pi`. No hypotheses. | `integral_bbpKernel`; kernel continuity/integrability, B1e, FTC, exact log/arctangent endpoint values; full type/axiom guard. | **Checked.** Identifies the B1c integral with Mathlib's π. |
| B1: BBP series | `HasSum (fun j : ℕ => A(j) / (16 : ℝ) ^ j) Real.pi`, for the fixed `A` above. | `hasSum_bbpCoeff` in [Series.lean](../PiDisjunctivity/BBP/Series.lean); B1c rewritten with B1f. Full root-import type/axiom guard; [handoff](b1-handoff.md). | **Checked, unconditional.** Supplies the π-specific analytic identity and convergence. No density hypothesis, external adaptation, or visitation conclusion. |
| B2: orbit bridge | For every `n : ℕ`, the specified tail has sum `16^n*Real.pi-S_n` and has sum `R_n`; `16^n*Real.pi = S_n+R_n`, `0 ≤ y_n < 1`, `y_(n+1) = fract(S_n)`, and `t_n(Real.pi) = fract(y_(n+1)+R_n)`. No hypotheses. | Six public theorems in [Orbit.lean](../PiDisjunctivity/BBP/Orbit.lean): `hasSum_bbpTail_sub`, `hasSum_bbpTail`, `pow_mul_pi_eq_bbpPartialSum_add_bbpTail`, `bbpRecurrence_mem_Ico`, `bbpRecurrence_succ_eq_fract_bbpPartialSum`, `fract_pow_mul_pi_eq_bbpRecurrence_add_bbpTail`. B1, prefix split/scaling, private prefix recurrence, integer-floor witness; complete root types/guards and boundary checks. [Handoff](b2-handoff.md). | **Checked, unconditional; reviewed and committed.** Recurrence index `n+1` matches orbit index `n`. V remains open. |
| B3: tail control | For all `j,n : ℕ`, `abs(A(j)) ≤ 8/(8*j+1)` and `abs(R_n) ≤ 8/(15*(8*n+9))`; consequently `R_n → 0` as `n → ∞`. | `abs_bbpCoeff_le`, `abs_bbpTail_le`, `tendsto_bbpTail` in [Tail.lean](../PiDisjunctivity/BBP/Tail.lean); positive denominator comparison, local geometric `HasSum`, B2 `hasSum_bbpTail`, norm comparison and squeeze. Full root types/guards and boundary/B4 interface audits; [handoff](b3-handoff.md). | **Checked, unconditional.** Supplies vanishing error, gives no visits. |
| B4: general transfer | For `u r : ℕ → ℝ`, assume `Filter.Tendsto r Filter.atTop (nhds 0)` and `∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∀ N : ℕ, ∃ n ≥ N, u n ∈ Set.Ioo a b`. Then `∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ n : ℕ, Int.fract (u n + r n) ∈ Set.Ioo a b`. | `hitsOpenIntervals_fract_add_of_tendsto_zero` in [OrbitCriteria.lean](../PiDisjunctivity/OrbitCriteria.lean); `Metric.tendsto_atTop`, quarter-width margin, `Int.fract_eq_self`. Root-exported; complete type/axiom guards in `Test.lean`. | **Checked, conditional.** No global range hypothesis; signed errors and targets touching 0 or 1 included. Late visitation and vanishing error remain premises of the general theorem; B3 discharges only the latter for `bbpTail`. |
| P3: open intervals to cells | For `t : ℕ → ℝ`, assume `∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ n : ℕ, t n ∈ Set.Ioo a b`. Then `∀ k m : ℕ, m < 16 ^ k → ∃ n : ℕ, t n ∈ Set.Ico ((m : ℝ) / (16 : ℝ) ^ k) (((m : ℝ) + 1) / (16 : ℝ) ^ k)`. | `hitsHexadecimalIntervals_of_hitsOpenIntervals` in the same module; positive cell width, natural-to-real endpoint bounds, weakening the strict lower inequality. Root-exported; complete type/axiom guards. | **Checked, conditional.** Independent of B4 and BBP, with no range hypothesis. Includes `k = 0`, the first cell, and the last cell. Open-interval visitation remains a premise. |
| M4 rational-prefix support | Exact rational casts to `bbpCoeff` and inclusive `bbpPartialSum`; recurrence index `n+1`; positive coefficients/prefixes; odd denominator coprime to16 with every prime divisor at most8n+5. | [RationalPrefix.lean](../PiDisjunctivity/BBP/RationalPrefix.lean), root export and [Test.lean](../Test.lean); [elementary grid contract](m4-prime-compression.md#lean-formalization-of-the-elementary-grid-theorem). | **Kernel checked and reviewed initial support layer.** The complete elementary grid is indexed in the next row. No visitation conclusion. |
| M4 elementary actual-denominator grid | d>0, r>1, r≡1 mod `bbpCoverLcm d`; N=(17^(r+d)−1)/8. Every numerator coprime to den(S_N) has positive complete period and normalized Ico discrepancy <17^(−d); the actual prefix is included. For each fixed w, infinitely many actual prefixes contain all length-w words with starting index below their period. | [DenominatorGrid.lean](../PiDisjunctivity/BBP/DenominatorGrid.lean); exact terminal valuation/Euler covering, principal units/CRT, finite-period indexing, grid averaging and existing cylinder theorem; root types/definitions/axioms in [Test.lean](../Test.lean). | **Kernel checked and independently reviewed.** No distribution assumption in the actual-prefix theorem. No early forced-orbit visit, V or M4 conclusion. |
| M4 rational-affine visitation support | For x in R and r,s in Q with r nonzero, the full late open-interval visitation contract for r*x+s is equivalent to that for x. Negative r and all natural thresholds are included. | [AffineOrbit.lean](../PiDisjunctivity/AffineOrbit.lean), root export, exact types/axioms and BBP phase consumer in [Test.lean](../Test.lean); [formalization record](m4-generating-functions.md#lean-formalization-of-rational-affine-late-visitation). | **Kernel checked and independently reviewed.** No visits, early estimate or normality preservation are supplied. |
| M4 forced-entry visitation support | For fixed N and rational e, t_0=e and t_(j+1)=16*t_j+A(N+j+1) have full late fractional-part visitation iff V. The original entry S_N gives recurrence index N+j+1. | [RationalEntry.lean](../PiDisjunctivity/BBP/RationalEntry.lean), signed-error lemmas in [OrbitCriteria.lean](../PiDisjunctivity/OrbitCriteria.lean), root audits in [Test.lean](../Test.lean); [formalization record](m4-generating-functions.md#lean-transfer-for-exact-forced-entries). | **Kernel checked and independently reviewed.** Neither visitation premise is proved. |
| M4 actual tail asymptotics | For every k, actual coefficient a_k=B/8^(k+2) with integer B and0<mu_k<k!; for every N>0 and finite K,0<(-1)^K*(E_N-R_K(N))<(K+1)!/N^(K+2). | Concrete three-interval moments, finite integer convolution, geometric summability and signed remainder; [TailAsymptotics.lean](../PiDisjunctivity/BBP/TailAsymptotics.lean). | **Kernel checked and independently reviewed.** N=0 tail bound handled separately. No infinite asymptotic-series convergence, integer-clearing theorem or target-hit premise is assumed. |
| M4 shifted raw moments | For every natural k and signed integer D, the actual four-pole geometric moment has a finite binomial formula, converges, and is integral; first moments are0,1,16D-23. | [ShiftedTailMoments.lean](../PiDisjunctivity/BBP/ShiftedTailMoments.lean), root export and exact type/source-form/axiom audits in [Test.lean](../Test.lean). | **Kernel checked and independently reviewed.** This row records the raw-moment prerequisite; the shifted-tail finite expansion row records that step. The checked suffix and grid components are indexed below; actual initialized placement remains open. |
| M4 actual Taylor/Stirling residue bridge | Every actual raw moment is the finite Stirling transform of the integral coefficients of-y(1+y)^9/(1-2y-2y^3-y^4). For every Q dividing c!, one finite signed Pascal-weight set represents every actual shifted moment, all orders and signed shifts, modulo Q. Its odd-index weight sum is1 mod2 when2 divides c!. | [MomentTaylorWeights.lean](../PiDisjunctivity/BBP/MomentTaylorWeights.lean), root definitions/full types/low-coefficient/signed-shift/axiom audits in [Test.lean](../Test.lean). | **Kernel checked and independently reviewed.** The representative equality is discharged by checked moment integrality. No real asymptotic-series convergence, grid permutation or initialized phase-placement result is claimed. |
| M4 actual moment residue grid | Every actual odd moment of order>=3 is7 mod8. At odd k>=i+4 an odd stride d changes P_k(D) to P_(k+4*2^i)(D+d*2^i) by8*2^i mod16*2^i. For t>=1, the q=2^(4t-3) specified slots cover all7 mod8 classes modulo16^t, for every odd signed stride. | [MomentDyadicResidues.lean](../PiDisjunctivity/BBP/MomentDyadicResidues.lean), [MomentResidueGrid.lean](../PiDisjunctivity/BBP/MomentResidueGrid.lean), root/types/boundary/signed-stride/axiom audits in [Test.lean](../Test.lean). | **Kernel checked and independently reviewed.** This is exact actual-moment residue coverage. The joint-prefix grid row supplies analytic assembly; canonical placement remains open. No visitation conclusion. |
| M4 shifted-tail finite expansion | For all K,N,D with0<N and D<=N, the actual tail has its finite shifted-moment expansion and a convergent explicit four-pole remainder. Under2D<=N B=2[8(D+K+2)]^K/(8N)^(K+1) bounds abs(R), and16^E*B bounds abs(16^E*R) for every natural E. | [ShiftedTailExpansion.lean](../PiDisjunctivity/BBP/ShiftedTailExpansion.lean), root export and exact type, physical-index, boundary and axiom audits in [Test.lean](../Test.lean). | **Kernel checked and independently reviewed.** Supplies(SE), without signed endpoint, admissible-scale decay, suffix/grid or visitation claims. |
| M4 shifted dyadic endpoint signs | For N>0 and positive even order the D=1 remainder is negative. For K>=2,K+5<=D,2D<=N the remainder is at least(8N)^(-(K+1)), with no parity premise. At s>=512, all permitted h,v give oppositely signed tail errors bounded by2^(-s/8) and2^(-s/4), with integer corrections. | [ShiftedTailSigns.lean](../PiDisjunctivity/BBP/ShiftedTailSigns.lean), [ShiftedTailShadow.lean](../PiDisjunctivity/BBP/ShiftedTailShadow.lean), root exports and [Test.lean](../Test.lean). | **Kernel checked and independently reviewed.** Absolute endpoint errors and integral clearing are formalized. The actual suffix and joint-prefix grid rows record the checked consumers. Actual initialized placement remains open. |
| M4 actual suffix and initialized bracket | At s>=512 and all original permitted h>=1,v, the actual adjacent suffix is integer+eta with0<eta<=2*2^(-s/8). Integer lifts of the actual older and frozen prefixes bracket the actual output. The output is the older prefix lift plus0<delta<2^(-s/3); an older-prefix placement in(a,b-2^(-s/3)) transfers to recurrence index2^s+j+1, with0<=a,b<=1. | [ShiftedSuffix.lean](../PiDisjunctivity/BBP/ShiftedSuffix.lean), refined endpoint estimates in [ShiftedTailShadow.lean](../PiDisjunctivity/BBP/ShiftedTailShadow.lean), root exports and [Test.lean](../Test.lean). | **Kernel checked and independently reviewed.** Retains the actual initialized entry and the placement premise. No joint-grid permutation, initialized target placement or V conclusion. |
| M4 actual joint-prefix grid | Under s>=32 even, all original h>=1,v shifts and t>=1 with16^t<=s/(8log_2(s+2)), every7 mod8 residue modulo16^t occurs in an actual older-prefix sample at the common output. Its explicit error is at most16^(-t)*2^(-s/4). Slot geometry and integer clearing are checked; restoring each matching actual tail gives exactly the same true output phase. | [JointGridBounds.lean](../PiDisjunctivity/BBP/JointGridBounds.lean), [JointPrefixGrid.lean](../PiDisjunctivity/BBP/JointPrefixGrid.lean), root full-type/physical-slot/nonvacuity/axiom audits in [Test.lean](../Test.lean). | **Kernel checked and independently reviewed.** Different cutoffs share one output; these are not recurrence visits. No canonical initialized carry or placement of the specific suffix endpoint is supplied; V/M4 remain open. |
| M4 dyadic modular comparison | For s>=32, N=2^s, 1<=h<=floor(s/(16*log_2(s+2))) and 0<=v<=floor(s/16), j=h(s+3)+v satisfies16^j*E_N=z-epsilon for an integer z and0<epsilon<2^(-s/4). | Actual positive-measure remainder, exact dyadic coefficients, factorial moment bound and integer clearing; [paper proof and consumer](m4-fourier-windows.md#dyadic-anchors-give-later-modular-shadow-blocks). | **Full Lean implementation kernel checked and independently reviewed.** [DyadicTailShadow.lean](../PiDisjunctivity/BBP/DyadicTailShadow.lean) retains original bounds and general s>=128 nonvacuity. Selected-time target hits remain unproved; no V conclusion. |
| M4 compatible dyadic grids | For every d>0 there are arbitrarily large N=2^s with both the preceding modular comparison and complete-period interval discrepancy<17^(-d) for the actual rational prefix. Cofinal permitted-shift frozen-prefix placement with margin `dyadicShadowError s` is unconditionally equivalent (`↔`) to cofinal visitation of `bbpRecurrence (2^s+j+1)` and of `fract(16^(2^s+j)*pi)` restricted to `j=h(s+3)+v`, and implies `V`. | r=1 mod bbpCoverLcm(d+1), k=r+d,17^k<=8N<2*17^k; unique high17 pole, enlarged existing Euler cover and generic grid contract; [proof](m4-fourier-windows.md#compatible-fine-grids-at-nearby-dyadic-anchors) and [bidirectional sparse-window equivalence](m4-fourier-windows.md#exact-sparse-window-equivalence-irrational-sum-countermodels-and-wall-c-dyadic-rigidity). | **Kernel checked and independently reviewed (`DyadicGrid.lean`, `DyadicComparison.lean`, full `Test.lean` audits).** Includes `dyadic_pi_orbit_hit_of_frozen_prefix`, reverse margin transfers, `dyadic_frozen_prefix_placement_iff_sparse_recurrence`, `dyadic_frozen_prefix_placement_iff_sparse_pi_orbit`, and `bbpRecurrence_hitsOpenIntervals_late_of_dyadic_prefix_placement`. Selected-time hits and `V` remain open. |
| M4 quarter-anchor comparison classifier | For M=2^s=4m with sufficiently large even s and all original h,v,t shifts/precision, each actual older-prefix lift has a signed pure-dyadic predictor from the actual S_m, with error between exp(-8.05m) and exp(-7.4m), finer than1/den(S_m). At mostQ/8=o(s) v-columns can obstruct the old-lattice comparison, at most two for t=1. | [Paper derivation and exact checker receipt](m4-crt-phase.md#signed-quarter-anchor-prediction-on-the-actual-old-numerator-lattice); actual initialized p_j plus high dyadic carries retained. | **Paper result; independently reviewed, not formalized.** Bounds ambiguous classifications, not values of the unambiguous signs. The [subsequent ordinary-kick/cofinal-pole test](m4-crt-phase.md#ordinary-physical-kicks-and-four-actual-dyadic-anchor-pole-lifts) is independently reviewed at paper level. A target-band condition and cofinal exceptional triggers remain unproved; V/M4 open. |
| M4 distinct Pschill period head | At aligned physical m=15L, the exact signed-base prefix has log reduced denominator=(8/3)m+o(m). The actual A/Ahat/Pschill denominator gcd has that exponent when u,v=m+o(m). With initialized numerators relaxed, full reduced denominators and relative exact tails admit unit-preserving translated phases meeting every fixed open arc eventually; each fixed-scale phase set is finite modulo1. | [Paper identity, prime compression, finite fixtures and limits](m4-crt-phase.md#independent-pschill-head-and-the-unselected-common-phase). | **Paper result; independently reviewed, not formalized.** Translated phases change zero initialization and reconstructed period; they are not actual pi alternatives. No target placement, dyadic-tail bridge or V conclusion. |
| M4 nonlinear quadratic comparison | A full-conductor Apéry predictor crosses Q*width<1/2. For each nonzero rational edit k/g of W=16^N*pi, some test order<=C(1+N+log max(2,g,abs k)) rejects it; C is absolute but not numerically supplied. Actual mixed squares cancel a band of double poles, with raw/mixed conductor bounds. | [Paper precision bank, initialized evaluator, exact pole and density proofs](m4-shared-residuals.md#an-apéry-precision-test-for-rational-edits-of-the-initialized-orbit). | **Paper result; independently reviewed, not formalized.** Zero edit passes even under avoidance. Mixed residual grows as16^n*pi/(16n); density lower bounds are not pointwise at selected dyadic anchors. No target hit or V conclusion. |
| M4 finite rational locking support | Positive allowed D_i, den(q_i) dividing D_i, and abs(q_(i+1)−q_i)*lcm(D_(i+1),D_i)<1 for every edge0≤i<N imply q_i=q_0 for everyi≤N. With coprime D_0,D_N and abs(q_0)<1 all values are zero, including N=0. | Three public theorems in [RationalLock.lean](../PiDisjunctivity/RationalLock.lean), root exports and full type/boundary/standard-axiom guards in [Test.lean](../Test.lean). | **Kernel checked and independently reviewed.** Generic arithmetic only. The [second-digit source application](m4-shared-residuals.md#second-pole-digits-guarded-positive-square-roots-and-window-coherence) remains paper-level and does not supply a target word for the actual zero class. |
| M4 Weyl-free one-sided disjunctivity and block transfer | Discrepancy `< 1/(2*16^w)` (already met by `17^(-(w+1))`) gives strict quarter-interior `w`-cylinder hits within one period for all actual `17`-cover BBP prefixes; signed perturbations `abs(δ) < 1/(4*16^w)` transfer hits to contiguous words at `N+t` (making a joint `(hcell, hblock)` witness with `abs((S_(N+t) - 16^t*S_N) - z) < 1/(8*16^w)` sufficient for `π` words when `N ≥ 16^w`). Positive irrational BBP constant `dipole17BBPConst` satisfies `IsDisjunctive 16` without Weyl sums and violates `IsNormalInBase 16`. | Twelve public theorems in [OneSidedBBPDisjunctivity.lean](../PiDisjunctivity/OneSidedBBPDisjunctivity.lean) (zero `WeylDifferencing` modules in its 18-module transitive project closure), root export, `12` full-type checks, concrete `w=0,1` boundary checks and `12` standard-axiom guards in [Test.lean](../Test.lean); [transfer test](m4-one-sided-disjunctivity.md) and [review record](agy-reports/m4-continuation-review.md#research-cycle-2--2026-12-25). | **Kernel checked and independently reviewed** ([review record](agy-reports/m4-continuation-review.md#research-cycle-2--2026-12-25)). Removes Weyl-sum and equidistribution dependencies on 17-adic dipole BBP series; in the `N=36, 1≤t<240` digit-`12` diagnostic window both `A(n)` and `4C(n)` have `0` joint `(hcell, hblock)` witnesses (`0/6` and `0/3`), while `4C(n)` and `F(n)` analytically cancel target frozen visits via modulo-`1` anti-phase-locking. `V` and M4 remain open. |
| M4 multi-shift non-collapse and Gate 1/2 annihilation | For any `u : Fin d → ℤ` with `M_u = ∑ u_j * 16^j ≠ 0`, late open-interval visitation of `fract(∑ u_j * S_(n+j))` is equivalent (`↔`) to `V`. Every irrational `β` visits `Ioo δ (1 - δ)` cofinally under `fract(16^n * β)` for all `δ < 1/17` (sufficient irrational bound; sharp at rational two-cycle `β = 1/17` across never-eventually-integral real orbits). Via `irrational_pi`, `bbpRecurrence (n+1)` and every `M_u ≠ 0` combination visit `Ioo δ (1 - δ)` cofinally for all `δ < 1/17`, whereas `S_(n+1)^(4C) - S_n^(4C)` (`n ≥ 1`, `M_u = 15`) and `S_(n+3)^(F) - S_n^(F)` (`n ≥ 15`, `M_u = 4095`) avoid `Ioo (1/18) (17/18)`. | Ten public theorems in [MultiShiftNonCollapse.lean](../PiDisjunctivity/BBP/MultiShiftNonCollapse.lean), root export, `10` full-type checks, concrete `M_u ∈ {-1, 0, 15, 4095}` boundary checks (including nonempty zero `u = (-16, 1)`) and `10` standard-axiom guards in [Test.lean](../Test.lean); [analysis and Cycle 3 strategy synthesis](m4-multishift-noncollapse.md). | **Kernel checked and independently reviewed** ([review record](agy-reports/m4-continuation-review.md#independent-astra-changed-file-acceptance-review--cycle-3)). Separates `A(n)` unconditionally from rational-sum Wall-C models `4C(n)` (`n ≥ 1`) and `F(n)` (`n ≥ 15`) on `(1/18, 17/18)` (and hence `(δ, 1 - δ)` for `1/18 ≤ δ < 1/17`), while decaying-dipole mirror pairs `(D, D - 4C)` survive fixed-multiplier non-collapse and desert-index coprimality yet avoid `[1/3, 1)`. `V` and M4 remain open. |
| M4 accelerated 5-adic shadows and unconditional `1/5^k` grids | For `R_(N,k) = (16/15)^k * ∑_(j=0)^k (-1)^j * C(k,j) * S_(N-j)` and `2*k ≤ N + 1`, `abs(16^(N+t)*π - 16^t*R_(N,k)) ≤ 16^t*(4/15)^(k+1)` (`∀ t : ℕ`) and `0 < R_(N,k)`. At `N = (5^(2*r) - 1)/8` (`r ≥ 1`, `2*k ≤ N + 1`), `den(R_(N,k)) = 5^(2*r + k) * D` (`D.Coprime 10`, `(p - 1).factorization 5 ≤ 2*r - 1` for primes `p ∣ D`), every `1/5^k` circle translate occurs in one period, and complete-period `Ico` discrepancy is `< 1/5^k` with **no** Euler-cover congruence on `r`. Telescoping control `A_*(j) = 16/(8j+1) - 1/(8j+9)` (`S_n^* = 16^(n+1) - 1/(8n+9)`) has `padicValRat 5 (R_(N, ⌊N/2⌋)^*) = -(2*r + ⌊N/2⌋)` and `R_(N,k)^* < 16^(N+1)` for even `k ≤ N`; `b`-thickened circle arcs contain `< m*((v - u) + 2*b) + 1` `m`-grid points; Cauchy–Schwarz gives `L^2 ≤ card(image f)*(L + 2*strictCollisionCount L f)`. | Twenty public theorems in [AcceleratedFiveAdicShadow.lean](../PiDisjunctivity/BBP/AcceleratedFiveAdicShadow.lean) (reusing [FiveAdicNonCancellation.lean](../PiDisjunctivity/BBP/FiveAdicNonCancellation.lean)), root export, `20` full-type checks, direct concrete theorem applications across `k=0,2`, `r=1`, `L=0,4`, and wrapped `circleThickenedIco` grid counts, plus `20` standard-axiom guards in [Test.lean](../Test.lean); [analysis and `r=3` 4-Gate collision table](m4-accelerated-5adic-shadows.md). | **Kernel checked and independently reviewed** ([review record](agy-reports/m4-continuation-review.md#research-cycle-4--2026-12-25)). Discharges Priority 1's exponential linear-window shadow, Euler-cover-free `1/5^k` grid, `b`-thickened single-interval grid bound, `A_*(n)` negative control, and Cauchy–Schwarz collision interface; shared control grid `G^*_(N,k) ≥ 5^k`, paper digit-`F` proximity `0 < 16^(N+1) - R^*_(N,k) ≤ (1/9)*(4/15)^k < 1/16` for even `k ≥ 2, 2k ≤ N` (vs. `N=k=0` digit `E`), summed multi-cylinder `e^(-c_w N)` proportion, `∀ ε > 0` collision-to-`V` reduction, and `r=3` (`N=1953, L=390, H=256`) 4-Gate collision separation (`E_π = E_shadow = 608` vs. `A_* = 75855, 4C = 75855, F = 25155, TM = 20930, D = 75060`) remain paper/exact-checker results. Excluding persistent collisions of `P_N`, `V`, and M4 remain open. |
| M4 collision-to-`V` bridge, `4 C` non-separation, Euler–Beta steps, and `5^s` chord slopes | Base-`B` digit avoidance `(B - 1)^q` and padded sub-block bound; `(∀ ε > 0, ∀ r_0, ∃ r ≥ r_0, ratHexNearCollisionCount (R_(N_r, k_r)) L_r H_r ≤ L_r^(1+ε)) → V` (`N_r = (5^(2*r) - 1)/8`, `k_r = N_r / 2`, `L_r = N_r / 5`, `H_r = 16 ^ Nat.log 16 L_r`). For `N ≥ 1, k ≤ N` and primes `p ∈ (4*N + 3, 8*N + 5]` with `p % 8 ∈ {1, 5}`, `p ∣ den(R_(N,k)) ↔ ¬ p ∣ F_k(N - p / 8)` (witnessing half-order cancellation at `N = 33, k = 16, p = 257`), while `p ∣ den(R_(N,k)) ↔ p ∣ den(R_(N,k)^(4C))` for all `1 mod 4` primes `p > 4*N + 3` and `abs(R_(N,k)^(4C)) ≤ (1/2)*(4/15)^k` (`2*k ≤ N + 1`), forcing `ratHexNearCollisionCount (R_(N,k)^(4C)) L H = L*(L - 1)/2` once `16^L*(4/15)^k ≤ 1/H`. For `k < N`, `R_(N, k+1) - R_(N, k)` cancels `1/(16 - x^8)` identically (`R_(N, 2j) < 16^N * π` for `2j ≤ N` and `16^N * π < R_(N, 2j+1)` for `2j+1 ≤ N`). On `ZMod M`, `2 * modNearCollisionCount M L K v ≤ (2*K + 1)*(L + 2 * strictCollisionCount L v)`; `x_i = (16^i - 1)/5 mod 5^s` (`i < 5^s`) is injective and `∑_(c : ZMod (5^s)) chordSlopeCollisionCount s L b c ≤ s * L^2` (`L ≤ 5^s`). | Twenty public theorems in [CollisionVisitationBridge.lean](../PiDisjunctivity/BBP/CollisionVisitationBridge.lean), root export, `20` full-type checks, direct concrete boundary instantiations (including circular wrap-around threshold checks), and `20` standard-axiom guards in [Test.lean](../Test.lean); [analysis, irrational `R_B` twist, Pochhammer closed form, two-sided `C(4)` bridge, and floor-rounded `r = 3` chord-slope diagnostic](m4-collision-visitation-bridge.md). | **Kernel checked and independently reviewed** ([review record](agy-reports/m4-continuation-review.md#independent-astra-changed-file-acceptance-review--cycle-5)). Discharges `I5–I7`, formalizes the `∀ ε > 0` collision-to-`V` sufficiency theorem, retires pure `{1, 5} mod 8` top-octave pole survival via `4 C`, establishes the unconditional `O(L log L)` slope-averaged first-moment bound on `(ZMod (5^(2*r - 1)))^2`, and isolates active-direction `C(4)` / chord-slope variance (`0.5595 L^2` on `A` vs. `> 820.63 L^2` across the five tested controls at `r = 3`). Irrational `R_B(m)` finite-scale twist and two-sided `C(4)`-to-`E_N(H)` transfer remain paper results (Pochhammer closed form now kernel-checked in the next row); `V` and M4 remain open. |
| M4 uniform `O_I(1)` Fourier exceptional-direction lists, projective `5`-adic lifts, and Pochhammer steps | For `r ≥ 1, L ≥ 1, h ≠ 0, ∀ Y : ℝ`, `∑_(c < 5^(2*r)) norm(fiveAdicWindowExpSum r L h Y c)^2 ≤ 5^(2*r)/L + 5*gcd(abs(h), 5^(2*r - 1))`; for `0 ≤ a < b ≤ 1` and `m > 2/(b - a)^2`, at most `4*(m - 1)^2*(5^(2*r)/L + 5*(m - 1))` directions `c < 5^(2*r)` miss `Ioo a b` across `0 ≤ i < L`, bounded uniformly by `4*(m - 1)^2*(43 + 5*(m - 1))` across all `r ≥ 2` at `L_r = ((5^(2*r) - 1)/8)/5`. For all `r : ℕ`, `S_(N_r) - T_r = -2/(8*N_r + 4) - 1/(8*N_r + 5) - 1/(8*N_r + 6)`, `¬ 5 ∣ den(5^(2*r)*T_r)`, `5^(2*r + 1) ∣ num(5^(2*(r+1))*T_(r+1) - 5^(2*r)*T_r)`, `bbpPrimaryDir (r + 1) % 5^(2*r) = bbpPrimaryDir r` (`a_0 = 0, a_1 = 9`, `a_r % 5 = 4` for `r ≥ 1`), and `¬ 5 ∣ den(T_r - a_r/5^(2*r))`. Under the stated cofinal non-membership hypothesis of `bbpPrimaryDir r` in the `(a', b')`-exceptional list of `Y_r = R_(N_r, k_r) - a_r/5^(2*r)`, `V` follows (translation invariance shows bounded lists + compatibility alone do not exclude eventual membership). For `0 ≤ k < N`, `R_(N, k+1) - R_(N, k)` equals its exact `ℚ` four-term rising-denominator `bbpPochhammerDen` expression. | Four `@[expose]` definitions and fifteen public theorems in [ExceptionalDirectionLift.lean](../PiDisjunctivity/BBP/ExceptionalDirectionLift.lean) (zero `WeylDifferencing` modules in its `14`-module transitive project closure), root export, `15` full-type checks, `10` concrete boundary instantiations (including `r = 2` positive-window pointwise transfer, discriminating signed `5`-divisible `r = 2, h = -5` mean-square bounds at `L = 50 = 2*25` `≤ 75/2` and incomplete effective period `L = 20 < 25` `≤ 225/4 < 625`, and `r = 3, L = 390, (1/8, 7/8), m = 4` `card ≤ 1982`), and `15` standard-axiom guards in [Test.lean](../Test.lean); [analysis, Cycle 6 Strategy Review synthesis, `r = 2, 3` exceptional lists, `R~_200000` twist, and `25`-decimation `101`-adic norm split](m4-exceptional-direction-lifts.md). | **Kernel checked and independently reviewed** ([review record](agy-reports/m4-continuation-review.md#independent-astra-changed-file-acceptance-review--cycle-6)). Replaces full collision-entropy variance with `(r, Y)`-uniform `O_I(1)` fixed-hole exceptional lists, establishes the projectively compatible `5`-adic primary direction tower `a_(r+1) ≡ a_r mod 5^(2*r)`, and formalizes the `ℚ` Pochhammer step identity. Paper `v_5(S_(N_r) - T_r) = -1` (`r ≥ 1`, confirmed at `r = 1, 2, 3`), `r = 1..4` numerical towers (`a_1 = 9` also in Lean), `r = 3` `0 / 15625` BBP exceptional-list diagnostic vs. avoided-interval controls, `R~_200000` `7`-pole twist, and `25`-decimation `101`-adic logarithmic norm separation (`checker_v3.py`) are paper/exact-checker results; cofinal non-membership of `bbpPrimaryDir r`, `V`, and M4 remain open. |
| M4 weighted `5^(2s)`-decimation bounds, two-order `5`-adic height rigidity, and linear-precision twist obstruction | For `y ∈ Icc 0 1`, `∫_0^y 16*nullBBPKernel z dz = 4*log((2 - y^2)/(y^2 - 2*y + 2))` and `∫_0^y K_A(z) dz = (1/2)*∫_0^y 16*nullBBPKernel z dz + 4*arctan(y/(2 - y))`. For `0 ≤ s ≤ r`, `N_r = 5^(2*s)*N_(r-s) + N_s` (`bbpDecimatedCutoffRat r 0 = T_r`, `bbpDecimatedCutoffRat r r = 4/5^(2*r)`); for `1 ≤ s ≤ r`, actual-BBP cutoff upper bounds `abs(T_(r,s) - (16^(N_r)/5^(2*s))*∫_0^(16^(-N_s)) K_A) ≤ (8/5^(2*r))*16^(-3*N_s)` and `abs((T_r - T_(r,s)) - (16^(N_r)*π - (16^(N_r)/5^(2*s))*∫_0^(16^(-N_s)) K_A)) ≤ (68/15)/5^(2*r) + (8/5^(2*r))*16^(-3*N_s)`. For `r ≥ 2`, `(k_-, k_+) = (34, 35)*5^(2*r - 4)` satisfy `2*k ≤ N_r + 1`, `16^(L_r)*(4/15)^(k + 1) ≤ (4/15)*(3/5)^(5^(2*r - 4))`, and `¬ 5 ∣ den(Δ_r) ∧ 5 ∣ num(Δ_r) ∧ ¬ 25 ∣ num(Δ_r)` for the `(4 C, A - 4 C)` determinant `Δ_r` of normalized `fiveAdicShadowMeas`; for `s ≥ 1` and `5`-integral `u, w` (`¬ 5 ∣ den(u), den(w)`) matching `fiveAdicShadowMeas` of `A` mod `5^s` at **both** `k_-` and `k_+`, `5^s ∣ num(u - 1) ∧ 5^(s - 1) ∣ num(w - 1)`, and if reduced numerator/denominator heights also satisfy `2*H < 5^(s - 1)` then `u = 1 ∧ w = 1`. Conversely, at `B_r = 4*5^(2*r - 1)`, `4 C + 3^(-B_r)*(A - 4 C)` matches normalized `fiveAdicShadowMeas` of `A` mod `5^(2*r + 1)` at **every** `k : ℕ` (`r ≥ 1`) while `abs(16^i * R_(N_r, k_r)) < 1/4` and `fract(16^i * R_(N_r, k_r)) ∉ Ioo (1/4) (3/4)` across `0 ≤ i < L_r` (`r ≥ 2`); `R_(N, 1)^(4C) - R_(N, 0)^(4C) = 4*C(N)/15 < 0` (`N ≥ 1`). | Four `@[expose]` definitions and seventeen public theorems in [TwoOrderHeightRigidity.lean](../PiDisjunctivity/BBP/TwoOrderHeightRigidity.lean) (zero `WeylDifferencing` modules in its `15`-module transitive project closure), root export, `17` full-type checks, `7` concrete boundary/theorem-instantiating checks across `y = 0, 1`, `r = 1, 2, 3`, `H = 12, s = 3`, `B_2 = 500`, and `N = 1`, plus `17` standard-axiom guards in [Test.lean](../Test.lean); [analysis, `ℚ(i, √2)` Fourier weights, two-endpoint finite-boundary tightness ratios, `D_(N_r, k)^(A) ∣ 3^k * U_(N_r)` common-denominator bound, `I1`/`I5` separating sequences, and `23,409`-pair uniqueness + `H = 13` sharpness table](m4-two-order-height-rigidity.md). | **Kernel checked and independently reviewed** ([review record](agy-reports/m4-continuation-review.md#independent-astra-changed-file-acceptance-review--cycle-7)). Completes and suspends the Priority 2 `(A, 4 C)` decimation/valuation-matrix route (paper recombination cancels the logarithmic null direction identically back to `π` with a paper `Θ(5^(-2*r))` complementary boundary scale), proves conditional bounded-height two-order `5`-adic rigidity on `span{4 C, A - 4 C}`, and establishes the linear-precision growing-height `3`-adic twist obstruction. `ℚ(i, √2)` Fourier tables, `1 ≤ s ≤ r ≤ 3` two-endpoint tightness/complementary brackets, `H = 13` sharpness, `A_*` mod-`5` rejection, `U_(N_r)` common-denominator divisibility (`checker_v5.py`, full `r = 2` sweep and sampled `r = 3` orders/steps), and `I1`/`I5` separating constructions are paper/exact-checker results; real-phase selection of `Y_r`, `V`, and M4 remain open. |
| M4 cross-anchor shift/order tautology, homogeneous kernel reconstruction, and global multi-anchor block-steering obstruction | For any `S : ℕ → ℚ` and all `N, k : ℕ`, `R_S(N + 1, k) - 16*R_S(N, k) = 15*(R_S(N + 1, k + 1) - R_S(N + 1, k))`; for `N ≥ 1`, step `0` of `seqPrefixFromCoeff M` equals `M N / 15`; `(∀ k < N, R_(S_1)(N, k + 1) - R_(S_1)(N, k) = R_(S_2)(N, k + 1) - R_(S_2)(N, k)) ↔ (∀ n ≤ N, S_1 n - S_2 n = 16^n*(S_1 0 - S_2 0))` (so `S 0 = bbpPartialSumRat 0` + all `N` steps gives `S n = bbpPartialSumRat n` for `n ≤ N`); and for `P, Q : Polynomial ℚ` (`∀ m, Q.eval m ≠ 0`), cofinal `N ≥ 1` step-`0` agreement forces `P.eval m / Q.eval m = bbpCoeffRat m` for all `m`. For `0 ≤ k ≤ N`, `stripFiveNat (bbpAccelShadowRat N k).den ∣ 3^k * bbpCommonPrimeToFiveLcm N`; for `2*L ≤ N`, `bbpBlockFiveFiveLcm L ∣ bbpCommonPrimeToFiveLcm N`; `16^L < 2 * bbpBlockFiveFiveLcm L` (`∀ L : ℕ`) and `145*16^L < bbpBlockFiveFiveLcm L ∧ 8*L*16^L < bbpBlockFiveFiveLcm L` (`∀ L ≥ 15`). One single global computable sequence `globalCrossAnchorCoeff : ℕ → ℚ` (with convergent sum `globalCrossAnchorReal : ℝ`, refuting the coherent single-series relaxation `S'_0 = 47/15, S'_(n+1) = 16*S'_n + M(n + 1), X_0 = S'_(N_r)`) satisfies `M 0 = bbpCoeffRat 0`, `0 < M m < 14`, `N ≥ 1` step-`0` positivity, `bbpCoeffRat L_r + 5 ≤ M L_r` (`∀ r ≥ 2`), exact BBP Pochhammer step agreement on `0 ≤ k < N_r - 2*L_r` (`∀ r ≥ 2`), all-order `mod 5^(2*r + 1)` `fiveAdicShadowMeas`-difference congruence and `seqPrimaryDir globalCrossAnchorCoeff r = bbpPrimaryDir r` (`∀ r, k : ℕ`), exact `5^(2*r + k)*D'` denominator with `D'.Coprime 10 ∧ D' ∣ 3^k * bbpCommonPrimeToFiveLcm N_r` (`1 ≤ r, k ≤ N_r`), `norm(fiveAdicWindowExpSum r L_r h Y'_r (bbpPrimaryDir r) - 1) ≤ 7*abs(h)/(4350*L_r)`, and simultaneous `Ioo (1/16) (15/16)` avoidance across `0 ≤ i < L_r` at **every** `r ≥ 2` for both `R'_(N_r, k_r)` (`ratHexNearCollisionCount = L_r*(L_r - 1)/2`, `bbpPrimaryDir r` exceptional for `Ioo (1/4) (3/4)`) and `globalCrossAnchorReal`. | Fourteen `@[expose]` definitions (`13` computable + `noncomputable` `globalCrossAnchorReal`) and eighteen public theorems in [CrossAnchorObstruction.lean](../PiDisjunctivity/BBP/CrossAnchorObstruction.lean) (zero `WeylDifferencing` modules in its `16`-module transitive project closure), root export, `14` `rfl` checks, `18` full-type checks, concrete `N = 0, 1, 2`, `L = 0, 15`, `k = N = 3`, `r = 2`, discriminating `r = 3` (`L_3 = 390, H_3 = 256, 75855` collisions), `≤ 1/H` equality-threshold, and non-coprime-moduli `solvePrefixLcm` boundary checks, and `18` standard-axiom guards in [Test.lean](../Test.lean); [analysis and joint `r = 2, 3` exact rational checker `checker_v3.py`](m4-cross-anchor-obstruction.md). | **Kernel checked and independently reviewed** ([review record](agy-reports/m4-continuation-review.md#research-cycle-8--2026-12-26-utc)). Discharges Cycle 7's `D_(N, k)^(A) ∣ 3^k * U_N` paper bound in Lean, closes Priority 3's initial-prefix + cross-anchor coupling test via Outcomes `(c)` and `(b)`, and suspends Priority 3 under its strategy gate ahead of Cycle 9's Strategy Review, Level 2.5 Basis-Point Audit & `(S1)` scout, and Process Review. `V` and M4 remain open. |
| M4 sharp irrational Thue–Morse central-interval threshold and critical carry blocks | For `thueMorseBit n = (Nat.digits 2 n).sum % 2` (`t_0 = 0`, `t_n ≤ 1`, `t_(2*n) = t_n`, `t_(2*n+1) = 1 - t_n`) and `thueMorseHexConst = ∑' j, (15 * t_j) / 16^(j + 1)`, `HasSum thueMorseHexTerm thueMorseHexConst`, `1/17 < 255/4096 < 16/257 < thueMorseHexConst < 271/4352 < 1/16`, `6227016815 / 10^11 < thueMorseHexConst < 6227016825 / 10^11`, `Irrational thueMorseHexConst`, and `∀ n : ℕ, Int.fract (16^n * thueMorseHexConst) ∉ Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)`. For **every** irrational `β`, **every** `δ < thueMorseHexConst`, and **every** `N : ℕ`, `∃ n ≥ N, Int.fract (16^n * β) ∈ Set.Ioo δ (1 - δ)`, transferring unconditionally to `Int.fract (16^n * Real.pi)`, `bbpRecurrence (n + 1)`, and every `M_u ≠ 0` `bbpMultiShiftPrefix d u n`. For `realCircleNorm x = min (Int.fract x) (1 - Int.fract x)` (`realCircleNorm (q : ℝ) = (ratCircleNorm q : ℝ)`), eventual avoidance of `Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)` by **irrational** `x` (`Irrational x`) implies `∀ k ≥ 1, ∃ S : ℕ, ∀ j : ℕ, realCircleNorm ((16^(2^(k-1)) + 1) * 16^(S + j * 2^k) * x) ≤ 1 / 16^(2^(k-1))`; conversely, for **irrational** `x` (`Irrational x`, essential as `x = 1/17 ∈ ℚ` witnesses), cofinal `> 1 / 16^(2^(k-1))` violations across all `r < 2^k` at one fixed `k ≥ 1` (or, for `Real.pi`, cofinal `ratCircleNorm (bbpPartialSumRat (r + j*2^k + 2^(k-1)) + bbpPartialSumRat (r + j*2^k)) ≥ 1 / 16^(2^(k-1)) + ε` at one fixed `k ≥ 1` and one fixed `ε > 0` across every residue class `r < 2^k`) force cofinal visits to `Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)`. | Four `@[expose]` definitions and seventeen public theorems in [ThueMorseThreshold.lean](../PiDisjunctivity/BBP/ThueMorseThreshold.lean) (zero `WeylDifferencing` or `Stoneham` modules in its `19`-module transitive project closure), root export, `4` definition type + `4` `rfl` checks, `17` full-type checks, `5` concrete multi-clause boundary instantiations (including `δ = 16/257 > 1/17`, negative `δ = -1` on `thueMorseHexConst`, `bbpRecurrence`, and `M_u = 17` multi-shift, `k = 1, 2` on `thueMorseHexConst`, and `k = 1` contrapositive criteria), and `17` standard-axiom guards in [Test.lean](../Test.lean); [analysis, `A(π)` alignment probe, and `(S2) + (S1-D)` `Gate 1` screen `cycle10_probe_v4.py`](m4-thuemorse-threshold.md). | **Kernel checked and independently reviewed (`Traction-Ladder Rung 2`).** Establishes the sharp universal ceiling achievable from `Irrational Real.pi` alone (`δ < τ_TM ≈ 0.0622701682`, explicitly distinct from `V`) and reduces crossing `δ = τ_TM` on `π` to refuting aligned complementary carry blocks across `2^k` residue classes. Cofinal exceedance on `π`, `V`, and M4 remain open. |
| V: universal visitation | For the fixed recurrence above, `∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∀ N : ℕ, ∃ n ≥ N, a < y_(n+1) ∧ y_(n+1) < b`. | Particular BBP coefficients, initialization, and indexing; [Step 5](proof-plan.md#5-prove-the-missing-universal-visitation-theorem), [initial assessment](m4-visitation-obstruction.md), and [continued research checkpoint](m4-handoff.md#continued-research-checkpoint--2026-11-26). | **Open; M4 incomplete.** Source, countermodel and recovery work has not supplied a BBP-specific exclusion of infinite proper limit sets. Neither B1 nor B3 discharges V; research continues. |
| Hπ: actual cell visits | `H(Real.pi)` with no unproved premise. | B2 + B3 + B4 + V give visits to every open interval in `[0,1]`; P3 converts these to visits to each `I(k,m)`. | **Blocked.** Missing visitation V; B1/B2/B3 and conditional B4/P3 are checked. This is equivalent to the target, not independent progress. |
| T: final theorem | `PiHexadecimalDisjunctivity` with no distribution hypothesis. | P2 applied to an unconditional proof of Hπ; alternative F3 route also possible. | **Blocked.** No exported unconditional proof exists. |

Modular reduction of finite sums is optional computation support in Step 4;
it is not needed in the minimal logical chain above. Normality, arbitrary-base
orbit generalization, and numerical word searches are not prerequisites.

```text
B1 (checked BBP) ──> B2 (checked orbit identity) ──────────────────────┐
B3 (checked tail control) ──> vanishing error ─────────────────┤
V  (OPEN: late visits of the fixed recurrence) ────────┤
B4 (general conditional transfer) ────────────────────┤
P3 (general open-interval-to-cell conversion) ─────────┴─> Hπ (OPEN)
F1 + F2 ──> P1 ──> P2 (checked, conditional) ─────────────> T (OPEN)
                                                         ^
                         Hπ supplies P2's premise ────────┘
```

The arrows describe proof prerequisites, not evidence that the unproved nodes
hold. In particular, no edge may return from T or F4 to V. That would assume
disjunctivity while purporting to prove it.

## Rejected inferences and next task

The original pilot recorded the following review exclusions:
almost-everywhere density does not select π; finite word checks do not prove
universal occurrence; BBP extraction and a vanishing tail do not produce visits;
irrationality alone does not rule out infinite proper limit sets. A global bound
`abs(fract u - fract v) ≤ abs(u-v)` is false across an integer (take
`u = 99/100`, `v = 101/100`). The transfer must use an interior margin.

B1, B2, B3, B4, and P3 are checked. [The B3 handoff](b3-handoff.md)
records acceptance and publication. V, Hπ, T, and π disjunctivity remain open.
B4 retains its general vanishing-error and arbitrarily-late-visit premises;
B3 supplies only the former for the BBP tail. P3 retains open-interval visits.
Next session: <!-- current-prompt --> [Current prompt: M4 with Carbon and Astra](session-prompts.md#current-prompt-m4-with-carbon-and-astra)
is the research entry point. The earlier 2026-11-26 attempt left M4
incomplete. See [the handoff](m4-handoff.md) and [argument assessment](m4-visitation-obstruction.md)
for tested routes. Their historical stopping proposals are superseded by the current
[persistence protocol](meta-proof-plan.md#persistence-and-stopping-conditions);
discovery does not require a new estimate before resuming. A checked countermodel of a
different recurrence rejects a generic implication, not V. The tooling
milestone is complete with its existing limits.


The [actual quadratic word-scale comparison](m4-shared-residuals.md#actual-quadratic-cofactor-and-the-word-scale-collision-test)
is an independently reviewed paper conditional criterion. For an omitted
word with exponent s<1, actual square-root prefix blocks force ≫p^(2−s)
matching nonzero source differences. A cofinal-prime little-o upper bound
would contradict omission; no such bound is proved. The near-shift variant
is the next investigation. Source-only Weil estimates, nonsingular marginal
laws, and absolute CRT precision do not establish the required joint estimate.
V/M4 remain incomplete; no new kernel assertion.

For this comparison the total joint count differs by O(p log p) from the
root-block collision energy, which is within a factor four of true π
length-H block collision energy. No arithmetic saving has been obtained
by this change of presentation. Cofinal primes 2·16^H<p<4·16^H remove wrap.


The [initialized square-gap investigation](m4-shared-residuals.md#the-initialized-near-shift-square-gaps)
adds paper reflection/isometry, tagged-subset and nonperiodicity results,
with independent review complete. The full collision count and full recurring
gap-byte complexity remain unproved; the latter has the same exponential
rate as the ordinary digit language. Raw 2-adic congruences do not select
the Archimedean square-root branch. No new Lean assertion or V/M4 acceptance.


The [finite-precision gap comparison](m4-shared-residuals.md#canonical-gap-bytes-exact-adjacent-obstruction-and-finite-precision-comparison)
passed independent paper review. It keeps actual quadratic q, leading prime digits
and growing dyadic data, but changes the exact source and period. Gap
complexity can stay≤r+63 under that relaxed interface. Actual alphabet gains
from the failed parity-state draft are withdrawn; r+1 remains the reviewed
lower bound. No full collision estimate or new kernel theorem is asserted.


The [two-edge regular-gap screen](m4-shared-residuals.md#two-initialized-quadratic-edges-and-regular-gap-digits)
passed independent paper review and focused recheck. It gives actual forcing restrictions
and joint carry/residue fibre bounds, uniformly also for arbitrary bounded
trial carries. It gives no ordinary word-count upper or matching source
lower. No new Lean declaration or V/M4 acceptance.


The [moving linear prediction screen](m4-shared-residuals.md#moving-linear-head-predictions-and-sparse-regular-matches)
passed independent paper review and focused recheck. Sparse rational-target bounds give a
word-sensitive FULL-match upper at the critical logarithmic length, with no
actual initialized match lower. The quadratic forcing cancels; rounded
comparison identities cannot supply that lower. No new Lean declaration or
V/M4 acceptance.


The [exact signed-annulus screen](m4-shared-residuals.md#exact-signed-annulus-completion-cost-and-primitive-shadows)
passed independent paper review and focused rechecks. Alias-free completion retains the
full odd character and an exponentially growing absolute cost. No signed
joint source estimate or detector lower is proved. The next primitive-shadow
numerator predicate is sufficient with its stated margins and shifts, but
actual placement remains open; no new Lean declaration or V/M4 acceptance.


The [primitive-source screen](m4-shared-residuals.md#primitive-bbp-towers-signed-reservoirs-and-predecessor-complexity)
passed independent paper review and focused rechecks. Its actual suffix is dense modulo3,
but only before adding the unknown earlier head. Signed reservoir cancellation
and a necessary predecessor-proxy height bound do not supply joint placement.
A coarse old-head escape test is the next question. No new Lean declaration,
ordinary word hit or V/M4 acceptance.


The [consecutive-anchor and terminal-quotient screen](m4-shared-residuals.md#consecutive-anchor-escape-and-the-initialized-terminal-quotient)
passed independent paper review and focused rechecks. Broad coarse escape holds at all but
Oκ(L/log L) linear-window anchors for every real seed; the actual suffix
cancels its forcing. The primitive linear-window requirement fails for almost
every period. Enlarged windows H=L²16^L are metrically calibrated, but give
no actual π estimate. A sufficient aligned-word test on floor(L S_(2H))
retains its exact Euclidean remainder; size/gcd/very narrow real bounds still
leave every low-digit class available without the initialized numerator
congruence. Next test is joint control of that remainder and the dyadic suffix.
The isolated matched-anchor escape remains open, and the earlier Bugeaud
necessity is not transferred to the enlarged scale. No new Lean declaration,
actual primitive supply or V/M4 acceptance.


The [short-period shadow consumer](m4-shared-residuals.md#short-period-uncertainty-in-an-initialized-primitive-shadow)
passed independent paper review and focused recheck. A primitive q=3L shadow tolerates any
unknown r-periodic additive phase when r=o(L), uniformly over the permitted
L shifts, even if r does not divide L. The initialized source admits literal
17-primary elisions, with every other prime component and future kick retained.
A growing full incoming17 factor can also be removed, but later higher poles
remain. The discarded modulus has logE=o(L); no leading conductor reduction
or actual complementary hit follows. PeriodL can fail. The remaining premise
is cofinal signed primitive smallness for the exact complement, with strict
error, all permitted shifts and recurrence indexn+1. V/M4 remain incomplete;
no new Lean theorem or actual π word occurrence.


The [polynomial prime-power phase extension](m4-shared-residuals.md#polynomial-17-primary-uncertainty-in-an-initialized-primitive-shadow)
passed independent paper review and focused recheck. Repeated finite differencing tolerates
any17-primary phase of conductor≤L^C for fixedC, and the same for conductors
supported on a fixed finite set of odd primes excluding3. Full actual17 parts
at polynomial anchors qualify, including source clocks with phase period≥4L.
This strengthens the conditional shadow consumer beyondperiodoL, but supplies
no signed primitive placement of its initialized complement and exact kicks.
Adaptive polynomial17 elision still fails generically for each fixed sequence
of deterministic subexponential-size anchor sets, independent of the changed
period. Exponential17 phases can spoil covering, so no extension to full
primary factors at H=L²16^L follows. V/M4 remain incomplete; no Lean change.


The [mixed-modulus interval extension](m4-shared-residuals.md#a-uniform-mixed-modulus-interval-estimate-and-the-exact-17-part-of-the-initialized-denominator)
passed independent paper/source review. A fixed two-difference bridge applies
Kerr–Mérai–Shparlinski Cor2.12 to reduced17 conductors with
logE≤(logL)^(3/2−ε). All source parameters and unit/interval hypotheses remain.
The actual full17 denominator is exactly the greatest17-power≤8i+6 at EVERY
anchor. This covers explicit superpolynomial source clocks but not exponential
H=L²16^L clocks. A model matching the actual first-pole unit can still avoid
the target at exponential conductor. Actual signed placement of the retained
complement, other primes and all forward kicks remains open. V/M4 remain
incomplete; no source proof audit, Lean port or actual π-word occurrence.


The [coherent initialized17 residues](m4-shared-residuals.md#coherent-initialized-17-primary-residues-and-separation-of-small-primitive-numerators)
passed independent paper review and focused rechecks. Exact17-dilation gives sharp difference
K_(ν+1)−K_ν≡−2·17^ν mod17^(ν+1) and the second unit208mod289. Canonical
numerators are coherent across all pole scales. At exponential word scales,
primitive balanced lifts obeyB_(n+h)+3^hB_n≥E_n, excluding subexponential
small numerators on a density-one set and giving a limsup lower bound of1/3,
optimal under coherence alone.
Changed coherent units show sparse cofinal-small scales can still occur,
even matching any fixed actual jet and the sharp normalized difference law.
No omission-to-small-numerator implication or actual complementary hit is
proved. V/M4 remain incomplete; no Lean change or new source identification.


The [anchor-height calibration](m4-shared-residuals.md#the-required-shadow-precision-excludes-sublinear-anchors)
passed independent paper/source review and focused recheck. A relaxed actual primitive-shadow
hit with logE=o(L) requires liminf i/L≥1/(μ−1) under the stated rational
approximation lower bound; the assessed μ=8 choice gives1/7. The normalized
terminal complement retains odd denominator with liminf logd/L≥48/7 using
the existing actual denominator rate. This excludes small-head shortcuts at
o(L) successful anchors, not arbitrary early visits or V. It does not constrain
an auxiliary incoming prefix cutoff separately from its later anchor. No
actual hit, covering gain or V/M4 acceptance follows.
