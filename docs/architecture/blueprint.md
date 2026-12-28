# Declaration blueprint and theorem index

This index maps the **66 Lean 4 + Mathlib (`v4.37.0-rc1`) modules** under
`PiDisjunctivity/` built and exposed via [PiDisjunctivity.lean](../../PiDisjunctivity.lean)
and audited in [Test.lean](../../Test.lean). All theorems are kernel-checked
with zero `sorry` and permitted foundational axioms only
(`[propext, Classical.choice, Quot.sound]`).

**Open target:** `PiHexadecimalDisjunctivity` (`IsDisjunctive 16 Real.pi`),
$H(\pi)$, and universal BBP visitation `V` remain **unproved**. Open conjectures
are defined as plain `Prop` values in
[Conjectures.lean](../../PiDisjunctivity/Conjectures.lean) and are never
assumed as axioms.

See [reduction-roadmap.md](reduction-roadmap.md) for the high-level reduction
narrative and `docs/results/` for topical mathematical expositions.

## 1. Foundations, orbit equivalences, and general criteria

| Module | Key exported declarations | Mathematical role & status |
| --- | --- | --- |
| [Definitions.lean](../../PiDisjunctivity/Definitions.lean) | `baseDigit`, `IsDisjunctive`, `hexadecimalOrbit`, `blockValue` | Core definitions for base-$b$ digits, finite-word disjunctivity, hexadecimal orbit, and recursive word values. **Checked.** |
| [Conjectures.lean](../../PiDisjunctivity/Conjectures.lean) | `PiHexadecimalDisjunctivity`, `PiHexadecimalOrbitClosure` | Open conjecture definitions (`Prop`, not axioms). **Open.** |
| [BlockValue.lean](../../PiDisjunctivity/BlockValue.lean) | `blockValue_eq_sum`, `blockValue_lt`, `exists_blockValue_eq`, `blockValue_injective` | Bijection between length-$k$ hexadecimal words and $[0, 16^k)$ preserving leading zeros. **Checked.** |
| [Digits.lean](../../PiDisjunctivity/Digits.lean) | `baseDigit_lt`, `floor_pow_succ`, `floor_pow_eq_digits`, `truncation_error`, `baseDigit_div_pow_eq_zero`, `hasSum_baseDigit` | Arbitrary-base digit bounds, reconstruction, trailing-zero convention, and `HasSum` series identity. **Checked.** |
| [Disjunctivity.lean](../../PiDisjunctivity/Disjunctivity.lean) | `isDisjunctive_occurs_ge` | Disjunctivity implies arbitrarily late occurrences for every word. **Checked (conditional).** |
| [Cylinders.lean](../../PiDisjunctivity/Cylinders.lean) | `baseDigit_fract_pow`, `block_iff_mem_interval` | Exact equivalence between a contiguous word at offset $n$ and membership of $\mathrm{fract}(16^n x)$ in its half-open cylinder. **Checked.** |
| [OrbitEquivalence.lean](../../PiDisjunctivity/OrbitEquivalence.lean) | `isDisjunctive_iff_orbitClosure`, `piHexadecimalDisjunctivity_iff_orbitClosure` | Equivalence between base-$16$ disjunctivity and full orbit closure $[0, 1]$. **Checked.** |
| [OrbitCriteria.lean](../../PiDisjunctivity/OrbitCriteria.lean) | `isDisjunctive_iff_hitsHexadecimalIntervals`, `piHexadecimalDisjunctivity_of_hitsHexadecimalIntervals`, `hitsOpenIntervals_fract_add_of_tendsto_zero`, `hitsHexadecimalIntervals_of_hitsOpenIntervals` | Interval-hitting criterion and general vanishing-error interior transfer. **Checked (conditional transfers).** |
| [AffineOrbit.lean](../../PiDisjunctivity/AffineOrbit.lean) | `AffineOrbit.hitsOpenIntervals_late_rat_affine_iff` | Invariance of late open-interval visitation under nonzero rational-affine maps $x \mapsto r x + s$ ($r \in \mathbb{Q}^\times, s \in \mathbb{Q}$). **Checked.** |
| [Examples.lean](../../PiDisjunctivity/Examples.lean) | Concrete digit, cylinder, orbit, and `243F` checks | Sanity-check examples for foundations and initial hexadecimal digits of $\pi$. **Checked.** |

## 2. Core BBP series, orbit bridge, tails, and rational-grid infrastructure

| Module | Key exported declarations | Mathematical role & status |
| --- | --- | --- |
| [BBP/Series.lean](../../PiDisjunctivity/BBP/Series.lean) | `bbpCoeff`, `integral_bbpTerm`, `hasSum_bbpTerm`, `hasSum_bbpCoeff_integral`, `integral_bbpKernel`, `hasSum_bbpCoeff` | Unconditional proof of $\sum_{j=0}^\infty A(j)/16^j = \pi$. **Checked.** |
| [BBP/Orbit.lean](../../PiDisjunctivity/BBP/Orbit.lean) | `bbpPartialSum`, `bbpTail`, `bbpRecurrence`, `pow_mul_pi_eq_bbpPartialSum_add_bbpTail`, `bbpRecurrence_succ_eq_fract_bbpPartialSum`, `fract_pow_mul_pi_eq_bbpRecurrence_add_bbpTail` | Exact recurrence-to-orbit identity linking `bbpRecurrence (n + 1)` and $\mathrm{fract}(16^n \pi)$. **Checked.** |
| [BBP/Tail.lean](../../PiDisjunctivity/BBP/Tail.lean) | `abs_bbpCoeff_le`, `abs_bbpTail_le`, `tendsto_bbpTail` | Explicit tail decay $|R_n| \le \frac{8}{15(8n+9)} \to 0$. **Checked.** |
| [BBP/TailAsymptotics.lean](../../PiDisjunctivity/BBP/TailAsymptotics.lean) | `BBPAsymptotics.bbpCoeff_pos`, signed asymptotic remainder bounds | Exact signed remainder expansion of the BBP tail. **Checked.** |
| [BBP/RationalPrefix.lean](../../PiDisjunctivity/BBP/RationalPrefix.lean) | `bbpCoeffRat`, `bbpPartialSumRat`, `bbpCoeffRat_eq_positive_fraction`, `bbpPartialSumRat_den_odd`, `bbpPartialSumRat_den_prime_le` | Rational casts, odd denominator coprime to $16$, and prime bound $p \le 8n+5$. **Checked.** |
| [BBP/RationalEntry.lean](../../PiDisjunctivity/BBP/RationalEntry.lean) | `bbpRecurrence_hitsOpenIntervals_late_iff_pi`, `bbpRawEntry_hitsOpenIntervals_late_iff` | Bidirectional equivalence between `V`, late visitation of $\mathrm{fract}(16^n \pi)$, and any fixed rational entry $e \in \mathbb{Q}$. **Checked.** |
| [BBP/PrimeDenominator.lean](../../PiDisjunctivity/BBP/PrimeDenominator.lean), [BBP/EulerCover.lean](../../PiDisjunctivity/BBP/EulerCover.lean), [BBP/DenominatorGrid.lean](../../PiDisjunctivity/BBP/DenominatorGrid.lean), [PrimeGrid17.lean](../../PiDisjunctivity/PrimeGrid17.lean), [ShiftedGrid.lean](../../PiDisjunctivity/ShiftedGrid.lean), [RationalHexOrbit.lean](../../PiDisjunctivity/RationalHexOrbit.lean), [FiniteWordDiscrepancy.lean](../../PiDisjunctivity/FiniteWordDiscrepancy.lean), [RationalGridDiscrepancy.lean](../../PiDisjunctivity/RationalGridDiscrepancy.lean), [RationalLock.lean](../../PiDisjunctivity/RationalLock.lean) | `bbpPartialSumRat_den_anchor17`, `bbpCover_prime_exclusion`, `PrimeGrid17.rationalGrid17`, `shiftedGridIcoCount_normalized_discrepancy`, rational-locking lemmas | Complete-period $17$-adic rational-prefix discrepancy `< 17^(-d)` at Euler-covered anchors $N = (17^{r+d} - 1)/8$, plus generic finite-word discrepancy and rational-locking utilities. **Checked.** |
| [BBP/ShiftedTailMoments.lean](../../PiDisjunctivity/BBP/ShiftedTailMoments.lean), [BBP/MomentTaylorWeights.lean](../../PiDisjunctivity/BBP/MomentTaylorWeights.lean), [BBP/MomentDyadicResidues.lean](../../PiDisjunctivity/BBP/MomentDyadicResidues.lean), [BBP/MomentResidueGrid.lean](../../PiDisjunctivity/BBP/MomentResidueGrid.lean), [BBP/ShiftedTailExpansion.lean](../../PiDisjunctivity/BBP/ShiftedTailExpansion.lean), [BBP/ShiftedTailSigns.lean](../../PiDisjunctivity/BBP/ShiftedTailSigns.lean), [BBP/ShiftedTailShadow.lean](../../PiDisjunctivity/BBP/ShiftedTailShadow.lean), [BBP/ShiftedSuffix.lean](../../PiDisjunctivity/BBP/ShiftedSuffix.lean), [BBP/JointGridBounds.lean](../../PiDisjunctivity/BBP/JointGridBounds.lean), [BBP/JointPrefixGrid.lean](../../PiDisjunctivity/BBP/JointPrefixGrid.lean), [BBP/DyadicTailShadow.lean](../../PiDisjunctivity/BBP/DyadicTailShadow.lean), [BBP/DyadicGrid.lean](../../PiDisjunctivity/BBP/DyadicGrid.lean), [BBP/DyadicComparison.lean](../../PiDisjunctivity/BBP/DyadicComparison.lean) | `dyadic_frozen_prefix_placement_iff_sparse_recurrence`, `dyadic_frozen_prefix_placement_iff_sparse_pi_orbit`, `bbpRecurrence_hitsOpenIntervals_late_of_dyadic_prefix_placement` | Shifted four-pole moments, Stirling/dyadic residue grids, dyadic anchor shadows, and sparse-window equivalence with `V`. **Checked (placement premise open).** |

## 3. Standalone positive normality and Weyl-free disjunctivity theorems

Exposition: [multi-prime-bbp-and-stoneham-normality.md](../results/multi-prime-bbp-and-stoneham-normality.md).

| Module | Key exported declarations | Mathematical role & status |
| --- | --- | --- |
| [Stoneham/Normality.lean](../../PiDisjunctivity/Stoneham/Normality.lean), [Stoneham/DivisorBound.lean](../../PiDisjunctivity/Stoneham/DivisorBound.lean), [Stoneham/WeylDifferencing.lean](../../PiDisjunctivity/Stoneham/WeylDifferencing.lean), [Stoneham/SimultaneousLTE.lean](../../PiDisjunctivity/Stoneham/SimultaneousLTE.lean), [Stoneham/MultiPrimeExpSum.lean](../../PiDisjunctivity/Stoneham/MultiPrimeExpSum.lean) | `IsNormalInBase`, Weyl differencing, simultaneous LTE, incomplete geometric exponential-sum power saving | Elementary power-saving exponential-sum engine for $S$-smooth and two-tier moduli. **Checked.** |
| [Stoneham/PlateauHelpers.lean](../../PiDisjunctivity/Stoneham/PlateauHelpers.lean), [Stoneham/SmoothBBPNormal.lean](../../PiDisjunctivity/Stoneham/SmoothBBPNormal.lean), [Stoneham/MultiStonehamNormal.lean](../../PiDisjunctivity/Stoneham/MultiStonehamNormal.lean) | Unconditional base-$b$ normality of $S$-smooth BBP and multi-prime Stoneham sums | Unconditional normality and disjunctivity for $S$-smooth BBP constants and `PairwiseMultIndep` Stoneham sums. **Checked.** |
| [Stoneham/WeightedStonehamDichotomy.lean](../../PiDisjunctivity/Stoneham/WeightedStonehamDichotomy.lean) | `counterexample247`, prime-power weighted normality | Sharp dichotomy: non-normal $b=2, g=247$ composite counterexample vs. unconditional prime-power weighted normality. **Checked.** |
| [Stoneham/GrowingSmoothBBPNormal.lean](../../PiDisjunctivity/Stoneham/GrowingSmoothBBPNormal.lean), [Stoneham/ExplicitGrowingSmoothBBP.lean](../../PiDisjunctivity/Stoneham/ExplicitGrowingSmoothBBP.lean) | Adaptive and explicit $\lfloor\log_2\log_2\log_2 m\rfloor$ infinite-prime BBP normality | Unconditional base-$b$ normality for infinite-prime growing-smoothness BBP constants. **Checked.** |
| [Stoneham/TwoTierSquarefreeBBPNormal.lean](../../PiDisjunctivity/Stoneham/TwoTierSquarefreeBBPNormal.lean) | Two-tier smooth + $e_p = 1$ squarefree-prime BBP normality | Unconditional base-$b$ normality crossing the $e_p = 1$ squarefree cliff for $n_j \ge Q_j^{3+\varepsilon}$. **Checked.** |
| [OneSidedBBPDisjunctivity.lean](../../PiDisjunctivity/OneSidedBBPDisjunctivity.lean) | `dipole17BBPConst`, `isDisjunctive_dipole17BBPConst`, `not_isNormalInBase_dipole17BBPConst` | Weyl-free disjunctive non-normal BBP constant and conditional joint `(hcell, hblock)` transfer. **Checked.** |

## 4. Thue–Morse avoidance thresholds and supercritical BBP criteria

Exposition: [thuemorse-avoidance-thresholds.md](../results/thuemorse-avoidance-thresholds.md).

| Module | Key exported declarations | Mathematical role & status |
| --- | --- | --- |
| [BBP/MultiShiftNonCollapse.lean](../../PiDisjunctivity/BBP/MultiShiftNonCollapse.lean) | Multi-shift equivalence with `V`; irrational $1/17$ visitation; separation of $A$ from $4C$ and $F$ on $(1/18, 17/18)$ | Shows $M_u \neq 0$ linear combinations are equivalent to `V` and separate $A$ from rational-sum models. **Checked.** |
| [BBP/ThueMorseThreshold.lean](../../PiDisjunctivity/BBP/ThueMorseThreshold.lean) | `thueMorseBit`, `thueMorseHexConst`, `irrational_thueMorseHexConst`, `pi_orbit_cofinal_mem_Ioo_thueMorse`, `bbpRecurrence_cofinal_mem_Ioo_thueMorse`, `realCircleNorm` | Sharp universal irrational threshold $\tau_{\mathrm{TM}} \approx 0.0622701682$ and quantified critical carry-block contrapositives. **Checked.** |
| [BBP/ThueMorseSubshift.lean](../../PiDisjunctivity/BBP/ThueMorseSubshift.lean) | `isInTMSubshift`, `tmHexVal`, `lacunaryHexZeroFConst`, `bbp_supercritical_mem_Ioo_of_parity_free_gap_or_upper_wall` | Minimal subshift $\Omega_{\mathrm{TM}}$ consequences, one-sided thresholds, and conditional supercritical $271/4352$ BBP criteria. **Checked (cofinal $D_s$ premise open).** |

## 5. Countermodels, moment rigidity, and $5$-adic obstructions

Exposition: [countermodels-and-rigidity-walls.md](../results/countermodels-and-rigidity-walls.md).

| Module | Key exported declarations | Mathematical role & status |
| --- | --- | --- |
| [Moments/HausdorffChebyshev.lean](../../PiDisjunctivity/Moments/HausdorffChebyshev.lean), [Moments/HausdorffLeibnizCollapse.lean](../../PiDisjunctivity/Moments/HausdorffLeibnizCollapse.lean) | Chebyshev–Hausdorff width $4^{1-m} c_0$; fixed-polynomial-denominator collapse to $\mathbb{Q}(n)$ | Wall-A moment rigidity and collapse onto rational forcing. **Checked.** |
| [BBP/AlteredSeedCountermodel.lean](../../PiDisjunctivity/BBP/AlteredSeedCountermodel.lean) | `bbpAlteredRecurrence`, `exists_altered_seed_avoiding_bbpRecurrence`, `bbpTail_mem_Ioo`, `bbpCoeff_strictAnti` | Avoiding Cantor seed with exact BBP forcing $A(n)$, confining iterates to $(1/18, 14/15)$. **Checked.** |
| [BBP/CancellingDipoleCountermodel.lean](../../PiDisjunctivity/BBP/CancellingDipoleCountermodel.lean) | Arbitrary-$K$-monotone odd-polynomial-denominator cancelling dipoles | Zero-initialized avoiding orbits ($>92.4\%$ avoided) with exact BBP leading decay. **Checked.** |
| [BBP/TwoAdicSmoothCountermodel.lean](../../PiDisjunctivity/BBP/TwoAdicSmoothCountermodel.lean) | Global $C^r(\mathbb{Z}_2)$ exact $2$-adic isometry countermodels | Odd $3$-power polynomial-denominator $C^r(\mathbb{Z}_2)$ avoiding orbits confined to $[112/585, 4/15)$. **Checked.** |
| [BBP/FiveAdicNonCancellation.lean](../../PiDisjunctivity/BBP/FiveAdicNonCancellation.lean), [BBP/WallCAvoidingModels.lean](../../PiDisjunctivity/BBP/WallCAvoidingModels.lean) | `bbpPartialSumRat_den_multiplicity_five`, null BBP $4C(n)$, monotone $F(n)$, mirror $-A^-(n)$ | Exact all-$n$ $5$-adic non-cancellation and Wall-C rational-forcing avoiding models. **Checked.** |
| [BBP/AcceleratedFiveAdicShadow.lean](../../PiDisjunctivity/BBP/AcceleratedFiveAdicShadow.lean) | `bbpAccelShadowRat`, `PrimeGrid5.rationalGrid5`, telescoping control $A_*(n)$ | Euler-cover-free $1/5^k$ shadow grids and telescoping negative control. **Checked.** |
| [BBP/CollisionVisitationBridge.lean](../../PiDisjunctivity/BBP/CollisionVisitationBridge.lean) | `ratCircleNorm`, `bbpRecurrence_hitsOpenIntervals_late_of_subquadratic_collisions`, `prime_dvd_bbpAccelShadowRat_den_iff_nullBBP`, `nullBBPAccelShadow_all_pairs_collide` | Conditional subquadratic-collision bridge to `V`, $4C$ top-octave non-separation, and $O(L \log L)$ chord-slope average bound. **Checked (collision premise open).** |
| [BBP/ExceptionalDirectionLift.lean](../../PiDisjunctivity/BBP/ExceptionalDirectionLift.lean) | `bbpPrimaryDir`, `exists_uniform_bound_fiveAdicExceptionalDirections`, `bbpRecurrence_hitsOpenIntervals_late_of_cofinal_nonExceptional`, `bbpAccelShadowRat_succ_sub_eq_pochhammer` | Uniform $O_I(1)$ exceptional-direction bounds, projective $5$-adic direction tower, conditional bridge to `V`, and $\mathbb{Q}$ Pochhammer step identity. **Checked (non-membership premise open).** |
| [BBP/TwoOrderHeightRigidity.lean](../../PiDisjunctivity/BBP/TwoOrderHeightRigidity.lean) | `twoOrder_eq_bbp_of_height_lt`, `growingTwist_shadowMeas_congruence`, `growingTwist_window_not_mem_Ioo_quarter_threeQuarters` | Decimation bounds, conditional bounded-height two-order $5$-adic rigidity, and all-order growing-height twist obstruction. **Checked.** |
| [BBP/CrossAnchorObstruction.lean](../../PiDisjunctivity/BBP/CrossAnchorObstruction.lean) | `seqPrefix_eq_bbp_of_all_steps_and_init`, `ratFunc_eq_bbpCoeffRat_of_cofinal_step_zero`, `globalCrossAnchorCoeff`, `globalCrossAnchorReal_window_not_mem_Ioo` | Shift/order tautology, homogeneous kernel reconstruction, and single-series multi-anchor block-steering obstruction. **Checked.** |
