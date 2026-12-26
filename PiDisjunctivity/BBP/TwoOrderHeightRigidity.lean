/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.BBP.ExceptionalDirectionLift

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Weighted `5^(2s)`-decimation closed forms, two-order `5`-adic height rigidity on
# `span{4 C, A - 4 C}`, and linear-precision growing-height obstructions

This module formalizes Research Cycle 7 (completing and suspending Priority 2's weighted `(A, 4 C)`
decimation pilot and establishing Priority 3's two-order `5`-adic height-rigidity theorem and
linear-precision growing-height twist obstruction, with zero `WeylDifferencing` modules in its
`15`-module transitive project import closure):

1. **Weighted `(A, 4 C)` real-calculus decimation split and `5^(2s)` finite-boundary cutoff bounds
   (Priority 2 pilot):** On `y ∈ [0, 1]`, `16 * nullBBPKernel` integrates to the pure rational
   logarithm `4 * log ((2 - y^2) / (y^2 - 2y + 2))` (`integral_sixteen_mul_nullBBPKernel_Icc`,
   vanishing at `y = 1`), whereas the actual BBP kernel `(4 - 2 z^3 - z^4 - z^5) / (1 - z^8 / 16)`
   splits into `(1 / 2)` of the null-BBP logarithmic integral plus `4 * arctan (y / (2 - y))`
   (`integral_bbpKernel_eq_half_nullBBPKernel_add_arctan`). Using the exact anchor composition
   `N_r = 5^(2s) * N_{r-s} + N_s` (`bbpAnchor5_comp`), the `5^(2s)`-decimated cutoff sub-sum
   `bbpDecimatedCutoffRat r s` (`= bbpCutoffPrefixRat r` at `s = 0` and `4 / 5^(2r)` at `s = r`)
   approximates `(16^(N_r) / 5^(2s)) * ∫_0^((1/16)^(N_s)) K_A(z) dz` within
   `(8 / 5^(2r)) * (1/16)^(3 * N_s)` for all `1 ≤ s ≤ r` (`abs_bbpDecimatedCutoff_sub_integral_le`),
   while the complementary `5^(2s) ∤ d` cutoff sum
   `bbpCutoffPrefixRat r - bbpDecimatedCutoffRat r s` approximates
   `16^(N_r) * π - (16^(N_r) / 5^(2s)) * ∫_0^((1/16)^(N_s)) K_A(z) dz` within
   `(68 / 15) / 5^(2r) + (8 / 5^(2r)) * (1/16)^(3 * N_s)`
   (`abs_bbpComplementaryCutoff_sub_pi_sub_integral_le`). Recombining the inherited and
   complementary pieces cancels the logarithmic null direction identically back to `π` while leaving
   an `O(1 / 5^(2r))` complementary boundary term, triggering suspension of 5-model logarithmic
   valuation matrices and transcendence formalization under
   `docs/proof-plan.md#current-m4-priorities`.
2. **Two-order `5`-adic accelerated-shadow determinant and bounded-height coefficient rigidity on
   `span{4 C, A - 4 C}` (Priority 3):** For `r ≥ 2`, the window-accurate acceleration orders
   `bbpTwoOrderLow r = 34 * 5^(2r - 4)` and `bbpTwoOrderHigh r = 35 * 5^(2r - 4)` satisfy
   `2 * k ≤ N_r + 1` and `(16 : ℝ)^(L_r) * (4/15)^(k + 1) ≤ (4/15) * (3/5)^(5^(2r - 4))`
   (`bbpTwoOrder_window_bounds`). Their normalized `5`-adic shadow measurements
   `fiveAdicShadowMeas` on `nullBBPFourPartialSumRat` and `mirrorBBPPartialSumRat` have determinant
   `Δ_r` of exact `5`-adic valuation `1` (`not_five_dvd_twoOrderDet_div_five`), recovering `(u, w)`
   in `u * (4 C) + w * (A - 4 C)` modulo `(5^s, 5^(s - 1))`
   (`twoOrder_coeff_congruence_of_meas_congruence`) and uniquely forcing `u = 1 ∧ w = 1` whenever
   reduced numerator/denominator height satisfies `2 * H < 5^(s - 1)`
   (`twoOrder_eq_bbp_of_height_lt`).
3. **Linear-precision growing-height twist obstruction and Pochhammer step-`0` sign separation:**
   At `B_r = 4 * 5^(2r - 1)`, `4 C + 3^(-B_r) * (A - 4 C)` matches `fiveAdicShadowMeas` of actual
   BBP `A` modulo `5^(2r + 1)` at **every** order `k ≤ N_r` (`growingTwist_shadowMeas_congruence`),
   yet its half-order accelerated shadow satisfies `|16^i * R_{N_r, k_r}| < 1 / 4` and misses
   `Set.Ioo (1 / 4) (3 / 4)` across the entire window `0 ≤ i < L_r` for all `r ≥ 2`
   (`growingTwist_accelShadow_window_lt_quarter`,
   `growingTwist_window_not_mem_Ioo_quarter_threeQuarters`), while `nullBBPAccelShadowRat` violates
   actual BBP's step-`0` Pochhammer positivity at every `N ≥ 1`
   (`nullBBPAccelShadowRat_step_zero_neg`).

`V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain open.
-/

public section

namespace PiDisjunctivity

/-! ## Part 1: Weighted `(A, 4 C)` real-calculus decimation and `5^(2s)` finite-boundary bounds -/

private lemma two_sub_sq_pos_of_Icc {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 < 2 - y ^ 2 := by
  nlinarith [hy.1, hy.2]

private lemma quad_two_pos (y : ℝ) : 0 < y ^ 2 - 2 * y + 2 := by
  have h : y ^ 2 - 2 * y + 2 = (y - 1) ^ 2 + 1 := by ring
  linarith [sq_nonneg (y - 1)]

private lemma hasDerivAt_sixteen_mul_nullBBPKernel (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun y : ℝ => 4 * Real.log (2 - y ^ 2) - 4 * Real.log (y ^ 2 - 2 * y + 2))
      (16 * nullBBPKernel z) z := by
  have h1 : 0 < 2 - z ^ 2 := two_sub_sq_pos_of_Icc hz
  have h2 : 0 < z ^ 2 - 2 * z + 2 := quad_two_pos z
  have hd1 : HasDerivAt (fun y : ℝ => 2 - y ^ 2) (-(2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).const_sub 2
  have hd2 : HasDerivAt (fun y : ℝ => y ^ 2 - 2 * y + 2) (2 * z - 2) z := by
    simpa using ((hasDerivAt_pow 2 z).sub ((hasDerivAt_id z).const_mul 2)).add_const 2
  have h := ((hd1.log h1.ne').const_mul 4).sub ((hd2.log h2.ne').const_mul 4)
  convert h using 1
  unfold nullBBPKernel
  field_simp (disch := linarith)
  ring

/-- On `[0, y]` (`0 ≤ y ≤ 1`), the scaled Gate-1 Null-BBP kernel `16 * nullBBPKernel` integrates
to the pure rational logarithm `4 * log ((2 - y^2) / (y^2 - 2y + 2))` (zero `arctan` part,
vanishing at `y = 1`). -/
theorem integral_sixteen_mul_nullBBPKernel_Icc (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (∫ z in (0 : ℝ)..y, 16 * nullBBPKernel z) =
      4 * Real.log ((2 - y ^ 2) / (y ^ 2 - 2 * y + 2)) := by
  have hsub : Set.uIcc (0 : ℝ) y ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hy.1]
    exact Set.Icc_subset_Icc_right hy.2
  have hcont : ContinuousOn (fun z : ℝ => 16 * nullBBPKernel z) (Set.Icc (0 : ℝ) y) := by
    unfold nullBBPKernel
    refine continuousOn_const.mul ((by fun_prop : Continuous (fun z : ℝ =>
      z ^ 2 - 4 * z + 2)).continuousOn.div
      (by fun_prop : Continuous (fun z : ℝ =>
        2 * (2 - z ^ 2) * (z ^ 2 - 2 * z + 2))).continuousOn ?_)
    intro z hz
    have hz1 : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz.1, le_trans hz.2 hy.2⟩
    have hp1 := two_sub_sq_pos_of_Icc hz1
    have hp2 := quad_two_pos z
    positivity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := y)
    (fun z hz => hasDerivAt_sixteen_mul_nullBBPKernel z (hsub hz))
    (hcont.intervalIntegrable_of_Icc hy.1)
  rw [hftc, Real.log_div (two_sub_sq_pos_of_Icc hy).ne' (quad_two_pos y).ne']
  norm_num
  ring

private lemma hasDerivAt_arctan_div_two_sub (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => Real.arctan (y / (2 - y))) (1 / (z ^ 2 - 2 * z + 2)) z := by
  have hden : 2 - z ≠ 0 := by linarith [hz.2]
  have hquot : HasDerivAt (fun y : ℝ => y / (2 - y))
      ((1 * (2 - z) - z * (-1)) / (2 - z) ^ 2) z :=
    (hasDerivAt_id z).div ((hasDerivAt_id z).const_sub 2) hden
  have h := hquot.arctan
  convert h using 1
  have hq_ne : z ^ 2 - 2 * z + 2 ≠ 0 := (quad_two_pos z).ne'
  have hden2 : (2 - z) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  have h1 : 1 + (z / (2 - z)) ^ 2 = (2 * (z ^ 2 - 2 * z + 2)) / (2 - z) ^ 2 := by
    rw [div_pow, one_add_div hden2]
    ring
  have h2 : (1 * (2 - z) - z * (-1)) / (2 - z) ^ 2 = 2 / (2 - z) ^ 2 := by ring
  have hrhs_den : 2 * (z ^ 2 - 2 * z + 2) * (2 - z) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hq_ne) hden2
  rw [h1, h2, one_div_div, div_mul_div_comm, div_eq_div_iff hq_ne hrhs_den]
  ring

/-- **Real-calculus `(A, 4 C)` decimation decomposition:** on `[0, y]` (`0 ≤ y ≤ 1`), the actual
BBP generating integral equals `(1 / 2)` of the logarithmic `4 C` integral plus
`4 * arctan (y / (2 - y))`. At `y = (1/16)^(N_s)` (`q_s = 5^(2s) = 8 N_s + 1`), this separates
the `5^(2s)`-decimated `4 C` pure logarithm from actual BBP's `arctan (1 / (2 * 16^(N_s) - 1))`. -/
theorem integral_bbpKernel_eq_half_nullBBPKernel_add_arctan
    (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (∫ z in (0 : ℝ)..y, (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5) / (1 - z ^ 8 / 16)) =
      (1 / 2 : ℝ) * (∫ z in (0 : ℝ)..y, 16 * nullBBPKernel z) +
        4 * Real.arctan (y / (2 - y)) := by
  have hsub : Set.uIcc (0 : ℝ) y ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hy.1]
    exact Set.Icc_subset_Icc_right hy.2
  have hcontA :
      ContinuousOn (fun z : ℝ => (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5) / (1 - z ^ 8 / 16))
        (Set.Icc (0 : ℝ) y) := by
    refine (by fun_prop : Continuous (fun z : ℝ =>
      4 - 2 * z ^ 3 - z ^ 4 - z ^ 5)).continuousOn.div
      (by fun_prop : Continuous (fun z : ℝ => 1 - z ^ 8 / 16)).continuousOn ?_
    intro z hz
    have hz8 : z ^ 8 ≤ 1 := pow_le_one₀ hz.1 (le_trans hz.2 hy.2)
    linarith
  have hderiv (z : ℝ) (hz : z ∈ Set.uIcc (0 : ℝ) y) :
      HasDerivAt
        (fun u : ℝ =>
          2 * Real.log (2 - u ^ 2) - 2 * Real.log (u ^ 2 - 2 * u + 2) +
            4 * Real.arctan (u / (2 - u)))
        ((4 - 2 * z ^ 3 - z ^ 4 - z ^ 5) / (1 - z ^ 8 / 16)) z := by
    have hz1 := hsub hz
    have hnull := (hasDerivAt_sixteen_mul_nullBBPKernel z hz1).const_mul (1 / 2 : ℝ)
    have harc := (hasDerivAt_arctan_div_two_sub z hz1).const_mul 4
    have hsum := hnull.add harc
    convert hsum using 1
    · ext u; dsimp only [Pi.add_apply]; ring
    · unfold nullBBPKernel
      have h1 : 2 - z ^ 2 ≠ 0 := (two_sub_sq_pos_of_Icc hz1).ne'
      have h2 : z ^ 2 - 2 * z + 2 ≠ 0 := (quad_two_pos z).ne'
      have h3 : 1 - z ^ 8 / 16 ≠ 0 := by
        have hz8 : z ^ 8 ≤ 1 := pow_le_one₀ hz1.1 hz1.2
        linarith
      have h2p : 2 * (2 - z ^ 2) * (z ^ 2 - 2 * z + 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero h1) h2
      have hp : (2 - z ^ 2) * (z ^ 2 - 2 * z + 2) ≠ 0 := mul_ne_zero h1 h2
      have hrhs :
          (1 / 2 : ℝ) * (16 * ((z ^ 2 - 4 * z + 2) / (2 * (2 - z ^ 2) * (z ^ 2 - 2 * z + 2)))) +
            4 * (1 / (z ^ 2 - 2 * z + 2)) =
          (16 - 16 * z) / ((2 - z ^ 2) * (z ^ 2 - 2 * z + 2)) := by
        have hmul1 :
            (1 / 2 : ℝ) * (16 * ((z ^ 2 - 4 * z + 2) / (2 * (2 - z ^ 2) * (z ^ 2 - 2 * z + 2)))) =
              (8 * (z ^ 2 - 4 * z + 2)) / (2 * (2 - z ^ 2) * (z ^ 2 - 2 * z + 2)) := by ring
        have hmul2 : 4 * (1 / (z ^ 2 - 2 * z + 2)) = 4 / (z ^ 2 - 2 * z + 2) := by ring
        rw [hmul1, hmul2, div_add_div _ _ h2p h2, div_eq_div_iff (mul_ne_zero h2p h2) hp]
        ring
      rw [hrhs, div_eq_div_iff h3 hp]
      ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := y) hderiv (hcontA.intervalIntegrable_of_Icc hy.1)
  rw [hftc, integral_sixteen_mul_nullBBPKernel_Icc y hy,
    Real.log_div (two_sub_sq_pos_of_Icc hy).ne' (quad_two_pos y).ne']
  norm_num
  ring

private lemma eight_mul_anchor_add_one (t : ℕ) :
    8 * ((5 ^ (2 * t) - 1) / 8) + 1 = 5 ^ (2 * t) := by
  have hmod : 25 ^ t % 8 = 1 := by
    induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ, Nat.mul_mod, ih]
  have h25 : 5 ^ (2 * t) = 25 ^ t := by rw [pow_mul]; norm_num
  have hpos : 1 ≤ 5 ^ (2 * t) := Nat.one_le_pow _ _ (by norm_num)
  rw [h25] at hpos ⊢
  omega

/-- Exact `5^(2s)`-anchor composition law `N_r = 5^(2s) * N_{r-s} + N_s` (`0 ≤ s ≤ r`). -/
theorem bbpAnchor5_comp (r s : ℕ) (hs : s ≤ r) :
    (5 ^ (2 * r) - 1) / 8 =
      5 ^ (2 * s) * ((5 ^ (2 * (r - s)) - 1) / 8) + (5 ^ (2 * s) - 1) / 8 := by
  have hr := eight_mul_anchor_add_one r
  have hs' := eight_mul_anchor_add_one s
  have hrs := eight_mul_anchor_add_one (r - s)
  have hpow : 5 ^ (2 * r) = 5 ^ (2 * s) * 5 ^ (2 * (r - s)) := by
    rw [← pow_add, show 2 * s + 2 * (r - s) = 2 * r by omega]
  have h8 :
      8 * ((5 ^ (2 * r) - 1) / 8) + 1 =
        8 * (5 ^ (2 * s) * ((5 ^ (2 * (r - s)) - 1) / 8) + (5 ^ (2 * s) - 1) / 8) + 1 := by
    calc
      8 * ((5 ^ (2 * r) - 1) / 8) + 1 = 5 ^ (2 * r) := hr
      _ = 5 ^ (2 * s) * 5 ^ (2 * (r - s)) := hpow
      _ = 5 ^ (2 * s) * (8 * ((5 ^ (2 * (r - s)) - 1) / 8) + 1) := by rw [hrs]
      _ = 8 * (5 ^ (2 * s) * ((5 ^ (2 * (r - s)) - 1) / 8)) + 5 ^ (2 * s) := by ring
      _ = 8 * (5 ^ (2 * s) * ((5 ^ (2 * (r - s)) - 1) / 8)) +
            (8 * ((5 ^ (2 * s) - 1) / 8) + 1) := by rw [hs']
      _ = 8 * (5 ^ (2 * s) * ((5 ^ (2 * (r - s)) - 1) / 8) +
            (5 ^ (2 * s) - 1) / 8) + 1 := by ring
  omega

/-- The `5^(2s)`-decimated sub-sum of `bbpCutoffPrefixRat r`, summing those subterms with
denominator `d ≤ 5^(2r)` divisible by `5^(2s)`. -/
@[expose] def bbpDecimatedCutoffRat (r s : ℕ) : ℚ :=
  let q := 5 ^ (2 * r)
  let qs := 5 ^ (2 * s)
  let N := (q - 1) / 8
  ∑ m ∈ Finset.range (N + 1),
    (16 : ℚ) ^ (N - m) *
      ((if 8 * m + 1 ≤ q ∧ qs ∣ 8 * m + 1 then 4 / (8 * (m : ℚ) + 1) else 0) +
        (if 8 * m + 4 ≤ q ∧ qs ∣ 8 * m + 4 then -2 / (8 * (m : ℚ) + 4) else 0) +
        (if 8 * m + 5 ≤ q ∧ qs ∣ 8 * m + 5 then -1 / (8 * (m : ℚ) + 5) else 0) +
        (if 8 * m + 6 ≤ q ∧ qs ∣ 8 * m + 6 then -1 / (8 * (m : ℚ) + 6) else 0))

/-- At level `s = 0` (`5^0 = 1`), `bbpDecimatedCutoffRat r 0` recovers `bbpCutoffPrefixRat r`. -/
theorem bbpDecimatedCutoffRat_zero (r : ℕ) :
    bbpDecimatedCutoffRat r 0 = bbpCutoffPrefixRat r := by
  unfold bbpDecimatedCutoffRat bbpCutoffPrefixRat
  dsimp only
  set q := 5 ^ (2 * r)
  set N := (q - 1) / 8
  have hq : 8 * N + 1 = q := eight_mul_anchor_add_one r
  rw [Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro m hm
    have hm_lt : m < N := Finset.mem_range.mp hm
    have h1 : 8 * m + 1 ≤ q ∧ 5 ^ (2 * 0) ∣ 8 * m + 1 := ⟨by omega, by simp⟩
    have h4 : 8 * m + 4 ≤ q ∧ 5 ^ (2 * 0) ∣ 8 * m + 4 := ⟨by omega, by simp⟩
    have h5 : 8 * m + 5 ≤ q ∧ 5 ^ (2 * 0) ∣ 8 * m + 5 := ⟨by omega, by simp⟩
    have h6 : 8 * m + 6 ≤ q ∧ 5 ^ (2 * 0) ∣ 8 * m + 6 := ⟨by omega, by simp⟩
    simp only [h1, h4, h5, h6, and_self, ↓reduceIte]
    unfold bbpCoeffRat
    ring
  · have h1 : 8 * N + 1 ≤ q ∧ 5 ^ (2 * 0) ∣ 8 * N + 1 := ⟨by omega, by simp⟩
    have h4 : ¬ (8 * N + 4 ≤ q ∧ 5 ^ (2 * 0) ∣ 8 * N + 4) := by omega
    have h5 : ¬ (8 * N + 5 ≤ q ∧ 5 ^ (2 * 0) ∣ 8 * N + 5) := by omega
    have h6 : ¬ (8 * N + 6 ≤ q ∧ 5 ^ (2 * 0) ∣ 8 * N + 6) := by omega
    rw [Nat.sub_self, pow_zero, one_mul]
    simp only [h1, h4, h5, h6, and_self, ↓reduceIte]
    have hq_cast : (8 * (N : ℚ) + 1) = (5 : ℚ) ^ (2 * r) := by exact_mod_cast hq
    rw [hq_cast]
    ring

/-- At the top level `s = r` (`5^(2r)`), only `d = 5^(2r)` survives in `bbpDecimatedCutoffRat`. -/
theorem bbpDecimatedCutoffRat_self (r : ℕ) :
    bbpDecimatedCutoffRat r r = 4 / (5 : ℚ) ^ (2 * r) := by
  unfold bbpDecimatedCutoffRat
  dsimp only
  set q := 5 ^ (2 * r)
  set N := (q - 1) / 8
  have hq : 8 * N + 1 = q := eight_mul_anchor_add_one r
  rw [Finset.sum_range_succ]
  have hzero :
      ∑ m ∈ Finset.range N,
        (16 : ℚ) ^ (N - m) *
          ((if 8 * m + 1 ≤ q ∧ q ∣ 8 * m + 1 then 4 / (8 * (m : ℚ) + 1) else 0) +
            (if 8 * m + 4 ≤ q ∧ q ∣ 8 * m + 4 then -2 / (8 * (m : ℚ) + 4) else 0) +
            (if 8 * m + 5 ≤ q ∧ q ∣ 8 * m + 5 then -1 / (8 * (m : ℚ) + 5) else 0) +
            (if 8 * m + 6 ≤ q ∧ q ∣ 8 * m + 6 then -1 / (8 * (m : ℚ) + 6) else 0)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro m hm
    have hm_lt : m < N := Finset.mem_range.mp hm
    have hnd (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ6 : ℓ ≤ 6) : ¬ (8 * m + ℓ ≤ q ∧ q ∣ 8 * m + ℓ) := by
      rintro ⟨_, hdvd⟩
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hn1 := hnd 1 (by omega) (by omega)
    have hn4 := hnd 4 (by omega) (by omega)
    have hn5 := hnd 5 (by omega) (by omega)
    have hn6 := hnd 6 (by omega) (by omega)
    simp only [hn1, hn4, hn5, hn6, ↓reduceIte]
    ring
  rw [hzero, zero_add, Nat.sub_self, pow_zero, one_mul]
  have h1 : 8 * N + 1 ≤ q ∧ q ∣ 8 * N + 1 := ⟨by omega, by rw [hq]⟩
  have h4 : ¬ (8 * N + 4 ≤ q ∧ q ∣ 8 * N + 4) := by omega
  have h5 : ¬ (8 * N + 5 ≤ q ∧ q ∣ 8 * N + 5) := by omega
  have h6 : ¬ (8 * N + 6 ≤ q ∧ q ∣ 8 * N + 6) := by omega
  simp only [h1, h4, h5, h6, and_self, ↓reduceIte]
  have hq_cast : (8 * (N : ℚ) + 1) = (5 : ℚ) ^ (2 * r) := by exact_mod_cast hq
  rw [hq_cast]
  ring

private lemma sum_decimated_subterm_reindex (r s ℓ : ℕ) (hsr : s ≤ r)
    (hℓ1 : 1 ≤ ℓ) (hℓ6 : ℓ ≤ 6) (c : ℚ) :
    let q := 5 ^ (2 * r)
    let qs := 5 ^ (2 * s)
    let qrs := 5 ^ (2 * (r - s))
    let Nr := (q - 1) / 8
    let Ns := (qs - 1) / 8
    let Nrs := (qrs - 1) / 8
    (∑ m ∈ Finset.range (Nr + 1),
      (16 : ℚ) ^ (Nr - m) *
        (if 8 * m + ℓ ≤ q ∧ qs ∣ 8 * m + ℓ then c / (8 * (m : ℚ) + (ℓ : ℚ)) else 0)) =
      ∑ m0 ∈ Finset.range (Nrs + 1),
        if 8 * m0 + ℓ ≤ qrs then
          (16 : ℚ) ^ (Nr - (qs * m0 + Ns * ℓ)) *
            (c / ((qs : ℚ) * (8 * (m0 : ℚ) + (ℓ : ℚ))))
        else 0 := by
  intro q qs qrs Nr Ns Nrs
  have hq : 8 * Nr + 1 = q := eight_mul_anchor_add_one r
  have hqs : 8 * Ns + 1 = qs := eight_mul_anchor_add_one s
  have hqrs : 8 * Nrs + 1 = qrs := eight_mul_anchor_add_one (r - s)
  have hq_mul : q = qs * qrs := by
    dsimp only [q, qs, qrs]
    rw [← pow_add, show 2 * s + 2 * (r - s) = 2 * r by omega]
  have hNr_comp : Nr = qs * Nrs + Ns := bbpAnchor5_comp r s hsr
  let g : ℕ → ℕ := fun m0 => qs * m0 + Ns * ℓ
  have hg_den (m0 : ℕ) : 8 * g m0 + ℓ = qs * (8 * m0 + ℓ) := by
    dsimp only [g]
    calc
      8 * (qs * m0 + Ns * ℓ) + ℓ = qs * (8 * m0) + (8 * Ns + 1) * ℓ := by ring
      _ = qs * (8 * m0) + qs * ℓ := by rw [hqs]
      _ = qs * (8 * m0 + ℓ) := by ring
  let S_lhs := (Finset.range (Nr + 1)).filter (fun m => 8 * m + ℓ ≤ q ∧ qs ∣ 8 * m + ℓ)
  let S_rhs := (Finset.range (Nrs + 1)).filter (fun m0 => 8 * m0 + ℓ ≤ qrs)
  have hsum_lhs :
      (∑ m ∈ Finset.range (Nr + 1),
        (16 : ℚ) ^ (Nr - m) *
          (if 8 * m + ℓ ≤ q ∧ qs ∣ 8 * m + ℓ then c / (8 * (m : ℚ) + (ℓ : ℚ)) else 0)) =
        ∑ m ∈ S_lhs, (16 : ℚ) ^ (Nr - m) * (c / (8 * (m : ℚ) + (ℓ : ℚ))) := by
    simp only [mul_ite, mul_zero, S_lhs, Finset.sum_filter]
  have hsum_rhs :
      (∑ m0 ∈ Finset.range (Nrs + 1),
        if 8 * m0 + ℓ ≤ qrs then
          (16 : ℚ) ^ (Nr - g m0) * (c / ((qs : ℚ) * (8 * (m0 : ℚ) + (ℓ : ℚ))))
        else 0) =
        ∑ m0 ∈ S_rhs,
          (16 : ℚ) ^ (Nr - g m0) * (c / ((qs : ℚ) * (8 * (m0 : ℚ) + (ℓ : ℚ)))) := by
    simp only [S_rhs, Finset.sum_filter]
  rw [hsum_lhs, hsum_rhs]
  symm
  refine Finset.sum_nbij g ?_ ?_ ?_ ?_
  · intro m0 hm0
    rcases Finset.mem_filter.mp hm0 with ⟨_, hle⟩
    have hprod_le : qs * (8 * m0 + ℓ) ≤ q := by rw [hq_mul]; exact Nat.mul_le_mul_left qs hle
    have h8g : 8 * g m0 + ℓ ≤ q := by rw [hg_den]; exact hprod_le
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h8g, ⟨8 * m0 + ℓ, hg_den m0⟩⟩
  · intro a1 _ a2 _ hga
    have hqs_pos : 0 < qs := by omega
    have : qs * a1 = qs * a2 := by dsimp only [g] at hga; omega
    exact Nat.eq_of_mul_eq_mul_left hqs_pos this
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨_, hmq, ⟨d0, hd0⟩⟩
    have hqs_pos : 0 < qs := by omega
    have hd0_mod : d0 % 8 = ℓ := by
      have h1 : (qs * d0) % 8 = ℓ := by rw [← hd0]; omega
      have h2 : qs % 8 = 1 := by omega
      rw [Nat.mul_mod, h2, one_mul, Nat.mod_mod] at h1
      exact h1
    let m0 := d0 / 8
    have hd0_eq : d0 = 8 * m0 + ℓ := by
      have := Nat.div_add_mod d0 8
      omega
    have hd0_le : d0 ≤ qrs := by
      have : qs * d0 ≤ qs * qrs := by rw [← hd0, ← hq_mul]; exact hmq
      exact Nat.le_of_mul_le_mul_left this hqs_pos
    have hm_eq : g m0 = m := by
      have : 8 * g m0 + ℓ = 8 * m + ℓ := by rw [hg_den, ← hd0_eq, ← hd0]
      omega
    refine ⟨m0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, hm_eq⟩
  · intro m0 _
    have hcast : (8 * (g m0 : ℚ) + (ℓ : ℚ)) = (qs : ℚ) * (8 * (m0 : ℚ) + (ℓ : ℚ)) := by
      exact_mod_cast hg_den m0
    rw [hcast]

private lemma integral_pow_zero_to (y : ℝ) (n : ℕ) :
    (∫ z in (0 : ℝ)..y, z ^ n) = y ^ (n + 1) / ((n : ℝ) + 1) := by
  rw [integral_pow]
  have hn : n + 1 ≠ 0 := by omega
  rw [zero_pow hn]
  ring

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (h : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun z => ∑ i ∈ s, f i z) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
    have hfun : (fun z => ∑ i ∈ insert i₀ s, f i z) =
        fun z => f i₀ z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert hi₀
    rw [hfun]
    exact (h i₀ (Finset.mem_insert_self i₀ s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (h : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ z in a..b, ∑ i ∈ s, f i z) = ∑ i ∈ s, ∫ z in a..b, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
    have hsum_int :=
      intervalIntegrable_finset_sum s f a b (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hfun : (fun z => ∑ i ∈ insert i₀ s, f i z) =
        fun z => f i₀ z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert hi₀
    rw [hfun, intervalIntegral.integral_add (h i₀ (Finset.mem_insert_self i₀ s)) hsum_int,
      Finset.sum_insert hi₀, ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

/-- **Finite-boundary `5^(2s)`-decimation cutoff bound:** for every `1 ≤ s ≤ r`, the
`5^(2s)`-decimated cutoff sub-sum `bbpDecimatedCutoffRat r s` approximates the scaled truncated
BBP generating integral `(16^(N_r) / 5^(2s)) * ∫_0^((1/16)^(N_s)) K_A(z) dz` within
`(8 / 5^(2r)) * (1/16)^(3 * N_s)`. -/
theorem abs_bbpDecimatedCutoff_sub_integral_le (r s : ℕ) (hs1 : 1 ≤ s) (hsr : s ≤ r) :
    let Nr := (5 ^ (2 * r) - 1) / 8
    let Ns := (5 ^ (2 * s) - 1) / 8
    |(bbpDecimatedCutoffRat r s : ℝ) -
        ((16 : ℝ) ^ Nr / (5 : ℝ) ^ (2 * s)) *
          ∫ z in (0 : ℝ)..(1 / 16 : ℝ) ^ Ns,
            (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5) / (1 - z ^ 8 / 16)| ≤
      (8 / (5 : ℝ) ^ (2 * r)) * (1 / 16 : ℝ) ^ (3 * Ns) := by
  intro Nr Ns
  set q := 5 ^ (2 * r)
  set qs := 5 ^ (2 * s)
  set qrs := 5 ^ (2 * (r - s))
  set Nrs := (qrs - 1) / 8
  have hq : 8 * Nr + 1 = q := eight_mul_anchor_add_one r
  have hqs : 8 * Ns + 1 = qs := eight_mul_anchor_add_one s
  have hqrs : 8 * Nrs + 1 = qrs := eight_mul_anchor_add_one (r - s)
  have hq_mul : q = qs * qrs := by
    dsimp only [q, qs, qrs]
    rw [← pow_add, show 2 * s + 2 * (r - s) = 2 * r by omega]
  have hNr_comp : Nr = qs * Nrs + Ns := bbpAnchor5_comp r s hsr
  have hNs_ge : 3 ≤ Ns := by
    have h25 : 25 ≤ qs := by
      dsimp only [qs]
      calc
        25 = 5 ^ 2 := by norm_num
        _ ≤ 5 ^ (2 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  set ys : ℝ := (1 / 16 : ℝ) ^ Ns
  have hys_pos : 0 < ys := by positivity
  have hys_le_one : ys ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  -- Express `bbpDecimatedCutoffRat r s` via reindexed `m0 ∈ range (Nrs + 1)`
  have hT_reidx :
      bbpDecimatedCutoffRat r s =
        (∑ m0 ∈ Finset.range Nrs,
          ((16 : ℚ) ^ (Nr - (qs * m0 + Ns * 1)) * (4 / ((qs : ℚ) * (8 * (m0 : ℚ) + 1))) +
            (16 : ℚ) ^ (Nr - (qs * m0 + Ns * 4)) * (-2 / ((qs : ℚ) * (8 * (m0 : ℚ) + 4))) +
            (16 : ℚ) ^ (Nr - (qs * m0 + Ns * 5)) * (-1 / ((qs : ℚ) * (8 * (m0 : ℚ) + 5))) +
            (16 : ℚ) ^ (Nr - (qs * m0 + Ns * 6)) * (-1 / ((qs : ℚ) * (8 * (m0 : ℚ) + 6))))) +
          4 / (q : ℚ) := by
    unfold bbpDecimatedCutoffRat
    dsimp only
    conv_lhs => simp only [mul_add, Finset.sum_add_distrib]
    have hr1 := sum_decimated_subterm_reindex r s 1 hsr (by omega) (by omega) 4
    have hr4 := sum_decimated_subterm_reindex r s 4 hsr (by omega) (by omega) (-2)
    have hr5 := sum_decimated_subterm_reindex r s 5 hsr (by omega) (by omega) (-1)
    have hr6 := sum_decimated_subterm_reindex r s 6 hsr (by omega) (by omega) (-1)
    rw [Nat.cast_one] at hr1
    rw [Nat.cast_ofNat] at hr4 hr5 hr6
    dsimp only at hr1 hr4 hr5 hr6
    change _ = ∑ m0 ∈ Finset.range (Nrs + 1),
      if 8 * m0 + 1 ≤ qrs then
        (16 : ℚ) ^ (Nr - (qs * m0 + Ns * 1)) * (4 / ((qs : ℚ) * (8 * (m0 : ℚ) + 1)))
      else 0 at hr1
    change _ = ∑ m0 ∈ Finset.range (Nrs + 1),
      if 8 * m0 + 4 ≤ qrs then
        (16 : ℚ) ^ (Nr - (qs * m0 + Ns * 4)) * (-2 / ((qs : ℚ) * (8 * (m0 : ℚ) + 4)))
      else 0 at hr4
    change _ = ∑ m0 ∈ Finset.range (Nrs + 1),
      if 8 * m0 + 5 ≤ qrs then
        (16 : ℚ) ^ (Nr - (qs * m0 + Ns * 5)) * (-1 / ((qs : ℚ) * (8 * (m0 : ℚ) + 5)))
      else 0 at hr5
    change _ = ∑ m0 ∈ Finset.range (Nrs + 1),
      if 8 * m0 + 6 ≤ qrs then
        (16 : ℚ) ^ (Nr - (qs * m0 + Ns * 6)) * (-1 / ((qs : ℚ) * (8 * (m0 : ℚ) + 6)))
      else 0 at hr6
    rw [hr1, hr4, hr5, hr6]
    simp only [← Finset.sum_add_distrib]
    rw [Finset.sum_range_succ]
    have htop1 : 8 * Nrs + 1 ≤ qrs := by omega
    have htop4 : ¬ (8 * Nrs + 4 ≤ qrs) := by omega
    have htop5 : ¬ (8 * Nrs + 5 ≤ qrs) := by omega
    have htop6 : ¬ (8 * Nrs + 6 ≤ qrs) := by omega
    simp only [htop1, htop4, htop5, htop6, ↓reduceIte]
    have hexp0 : Nr - (qs * Nrs + Ns * 1) = 0 := by omega
    rw [hexp0, pow_zero, one_mul]
    have hden_q : (qs : ℚ) * (8 * (Nrs : ℚ) + 1) = (q : ℚ) := by
      have : qs * (8 * Nrs + 1) = q := by rw [hqrs, hq_mul]
      exact_mod_cast this
    rw [hden_q]
    have hbody :
        ∀ m0 ∈ Finset.range Nrs,
          (if 8 * m0 + 1 ≤ qrs then
              (16 : ℚ) ^ (Nr - (qs * m0 + Ns * 1)) * (4 / ((qs : ℚ) * (8 * (m0 : ℚ) + 1)))
            else 0) +
          (if 8 * m0 + 4 ≤ qrs then
              (16 : ℚ) ^ (Nr - (qs * m0 + Ns * 4)) * (-2 / ((qs : ℚ) * (8 * (m0 : ℚ) + 4)))
            else 0) +
          (if 8 * m0 + 5 ≤ qrs then
              (16 : ℚ) ^ (Nr - (qs * m0 + Ns * 5)) * (-1 / ((qs : ℚ) * (8 * (m0 : ℚ) + 5)))
            else 0) +
          (if 8 * m0 + 6 ≤ qrs then
              (16 : ℚ) ^ (Nr - (qs * m0 + Ns * 6)) * (-1 / ((qs : ℚ) * (8 * (m0 : ℚ) + 6)))
            else 0) =
          (16 : ℚ) ^ (Nr - (qs * m0 + Ns * 1)) * (4 / ((qs : ℚ) * (8 * (m0 : ℚ) + 1))) +
            (16 : ℚ) ^ (Nr - (qs * m0 + Ns * 4)) * (-2 / ((qs : ℚ) * (8 * (m0 : ℚ) + 4))) +
            (16 : ℚ) ^ (Nr - (qs * m0 + Ns * 5)) * (-1 / ((qs : ℚ) * (8 * (m0 : ℚ) + 5))) +
            (16 : ℚ) ^ (Nr - (qs * m0 + Ns * 6)) * (-1 / ((qs : ℚ) * (8 * (m0 : ℚ) + 6))) := by
      intro m0 hm0
      have hm0_lt : m0 < Nrs := Finset.mem_range.mp hm0
      have hb1 : 8 * m0 + 1 ≤ qrs := by omega
      have hb4 : 8 * m0 + 4 ≤ qrs := by omega
      have hb5 : 8 * m0 + 5 ≤ qrs := by omega
      have hb6 : 8 * m0 + 6 ≤ qrs := by omega
      simp only [hb1, hb4, hb5, hb6, ↓reduceIte]
    rw [Finset.sum_congr rfl hbody]
    ring
  -- Finite geometric decomposition of the kernel integral on `[0, ys]`
  have hgeom (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) ys) :
      (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5) / (1 - z ^ 8 / 16) =
        (∑ m0 ∈ Finset.range (Nrs + 1),
          (z ^ 8 / 16) ^ m0 * (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5)) +
        ((z ^ 8 / 16) ^ (Nrs + 1) * (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5)) / (1 - z ^ 8 / 16) := by
    have hz1 : z ≤ 1 := le_trans hz.2 hys_le_one
    have hz8 : z ^ 8 ≤ 1 := pow_le_one₀ hz.1 hz1
    have hden_ne : 1 - z ^ 8 / 16 ≠ 0 := by linarith
    have hgs :
        (∑ m0 ∈ Finset.range (Nrs + 1), (z ^ 8 / 16) ^ m0) * (1 - z ^ 8 / 16) =
          1 - (z ^ 8 / 16) ^ (Nrs + 1) := by
      have h := geom_sum_mul (z ^ 8 / 16) (Nrs + 1)
      linarith
    rw [← eq_div_iff hden_ne] at hgs
    calc
      (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5) / (1 - z ^ 8 / 16)
        = (1 / (1 - z ^ 8 / 16)) * (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5) := by ring
      _ = ((∑ m0 ∈ Finset.range (Nrs + 1), (z ^ 8 / 16) ^ m0) +
            (z ^ 8 / 16) ^ (Nrs + 1) / (1 - z ^ 8 / 16)) *
          (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5) := by
            have h1 :
                1 / (1 - z ^ 8 / 16) =
                  (∑ m0 ∈ Finset.range (Nrs + 1), (z ^ 8 / 16) ^ m0) +
                    (z ^ 8 / 16) ^ (Nrs + 1) / (1 - z ^ 8 / 16) := by
              rw [hgs]; ring
            rw [h1]
      _ = _ := by rw [add_mul, Finset.sum_mul]; ring
  let f_fin : ℝ → ℝ := fun z =>
    ∑ m0 ∈ Finset.range (Nrs + 1), (z ^ 8 / 16) ^ m0 * (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5)
  let f_rem : ℝ → ℝ := fun z =>
    ((z ^ 8 / 16) ^ (Nrs + 1) * (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5)) / (1 - z ^ 8 / 16)
  have hint_fin : IntervalIntegrable f_fin MeasureTheory.volume 0 ys :=
    (by fun_prop : Continuous f_fin).intervalIntegrable 0 ys
  have hint_rem : IntervalIntegrable f_rem MeasureTheory.volume 0 ys := by
    refine ((by fun_prop : Continuous (fun z : ℝ =>
      (z ^ 8 / 16) ^ (Nrs + 1) * (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5))).continuousOn.div
      (by fun_prop : Continuous (fun z : ℝ => 1 - z ^ 8 / 16)).continuousOn ?_
      |>.intervalIntegrable_of_Icc hys_pos.le)
    intro z hz
    have hz8 : z ^ 8 ≤ 1 := pow_le_one₀ hz.1 (le_trans hz.2 hys_le_one)
    linarith
  have hint_split :
      (∫ z in (0 : ℝ)..ys, (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5) / (1 - z ^ 8 / 16)) =
        (∫ z in (0 : ℝ)..ys, f_fin z) + ∫ z in (0 : ℝ)..ys, f_rem z := by
    rw [← intervalIntegral.integral_add hint_fin hint_rem]
    refine intervalIntegral.integral_congr ?_
    intro z hz
    rw [Set.uIcc_of_le hys_pos.le] at hz
    exact hgeom z hz
  -- Evaluate each `m0` term of `((16 : ℝ)^Nr / qs) * ∫_0^ys (z^8/16)^m0 * P_A(z) dz`
  have hterm_int (m0 ℓ : ℕ) (hℓ : 1 ≤ ℓ) (c : ℝ) :
      ((16 : ℝ) ^ Nr / (qs : ℝ)) *
          (∫ z in (0 : ℝ)..ys, (z ^ 8 / 16) ^ m0 * (c * z ^ (ℓ - 1))) =
        (16 : ℝ) ^ Nr * (1 / 16 : ℝ) ^ (qs * m0 + Ns * ℓ) *
          (c / ((qs : ℝ) * (8 * (m0 : ℝ) + (ℓ : ℝ)))) := by
    have hrew :
        (fun z : ℝ => (z ^ 8 / 16) ^ m0 * (c * z ^ (ℓ - 1))) =
          fun z : ℝ => (c * (1 / 16 : ℝ) ^ m0) * z ^ (8 * m0 + (ℓ - 1)) := by
      ext z
      rw [div_pow, ← pow_mul, one_div_pow]
      ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_pow_zero_to ys (8 * m0 + (ℓ - 1))]
    have hexp1 : 8 * m0 + (ℓ - 1) + 1 = 8 * m0 + ℓ := by omega
    rw [hexp1]
    have hys_pow :
        (1 / 16 : ℝ) ^ m0 * ys ^ (8 * m0 + ℓ) = (1 / 16 : ℝ) ^ (qs * m0 + Ns * ℓ) := by
      dsimp only [ys]
      rw [← pow_mul, ← pow_add]
      congr 1
      calc
        m0 + Ns * (8 * m0 + ℓ) = (8 * Ns + 1) * m0 + Ns * ℓ := by ring
        _ = qs * m0 + Ns * ℓ := by rw [hqs]
    have hcast_den :
        ((8 * m0 + (ℓ - 1) : ℕ) : ℝ) + 1 = 8 * (m0 : ℝ) + (ℓ : ℝ) := by
      have : (8 * m0 + (ℓ - 1)) + 1 = 8 * m0 + ℓ := by omega
      exact_mod_cast this
    rw [hcast_den]
    calc
      ((16 : ℝ) ^ Nr / (qs : ℝ)) *
          (c * (1 / 16 : ℝ) ^ m0 * (ys ^ (8 * m0 + ℓ) / (8 * (m0 : ℝ) + (ℓ : ℝ))))
        = ((16 : ℝ) ^ Nr / (qs : ℝ)) *
            ((c * (1 / 16 : ℝ) ^ m0 * ys ^ (8 * m0 + ℓ)) / (8 * (m0 : ℝ) + (ℓ : ℝ))) := by
          ring
      _ = ((16 : ℝ) ^ Nr * ((1 / 16 : ℝ) ^ m0 * ys ^ (8 * m0 + ℓ))) *
            (c / ((qs : ℝ) * (8 * (m0 : ℝ) + (ℓ : ℝ)))) := by
          rw [div_mul_div_comm, ← mul_div_assoc]
          ring
      _ = (16 : ℝ) ^ Nr * (1 / 16 : ℝ) ^ (qs * m0 + Ns * ℓ) *
            (c / ((qs : ℝ) * (8 * (m0 : ℝ) + (ℓ : ℝ)))) := by rw [hys_pow]
  have hpow_sub_ge {a b : ℕ} (hab : b ≤ a) :
      (16 : ℝ) ^ a * (1 / 16 : ℝ) ^ b = (16 : ℝ) ^ (a - b) := by
    have ha : a = (a - b) + b := by omega
    conv_lhs => rw [ha, pow_add]
    rw [mul_assoc, ← mul_pow]
    norm_num
  have hpow_sub_le {a b : ℕ} (hab : a ≤ b) :
      (16 : ℝ) ^ a * (1 / 16 : ℝ) ^ b = (1 / 16 : ℝ) ^ (b - a) := by
    have hb : b = a + (b - a) := by omega
    conv_lhs => rw [hb, pow_add]
    rw [← mul_assoc, ← mul_pow]
    norm_num
  have hblock_int (m0 : ℕ) :
      ((16 : ℝ) ^ Nr / (qs : ℝ)) *
          (∫ z in (0 : ℝ)..ys, (z ^ 8 / 16) ^ m0 * (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5)) =
        (16 : ℝ) ^ Nr * (1 / 16 : ℝ) ^ (qs * m0 + Ns * 1) *
            (4 / ((qs : ℝ) * (8 * (m0 : ℝ) + 1))) +
          (16 : ℝ) ^ Nr * (1 / 16 : ℝ) ^ (qs * m0 + Ns * 4) *
            (-2 / ((qs : ℝ) * (8 * (m0 : ℝ) + 4))) +
          (16 : ℝ) ^ Nr * (1 / 16 : ℝ) ^ (qs * m0 + Ns * 5) *
            (-1 / ((qs : ℝ) * (8 * (m0 : ℝ) + 5))) +
          (16 : ℝ) ^ Nr * (1 / 16 : ℝ) ^ (qs * m0 + Ns * 6) *
            (-1 / ((qs : ℝ) * (8 * (m0 : ℝ) + 6))) := by
    have hpoly :
        (fun z : ℝ => (z ^ 8 / 16) ^ m0 * (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5)) =
          fun z : ℝ =>
            ((z ^ 8 / 16) ^ m0 * (4 * z ^ 0) + (z ^ 8 / 16) ^ m0 * ((-2) * z ^ 3)) +
              ((z ^ 8 / 16) ^ m0 * ((-1) * z ^ 4) + (z ^ 8 / 16) ^ m0 * ((-1) * z ^ 5)) := by
      ext z; ring
    have hi (k : ℕ) (c : ℝ) :
        IntervalIntegrable (fun z : ℝ => (z ^ 8 / 16) ^ m0 * (c * z ^ k))
          MeasureTheory.volume 0 ys :=
      (by fun_prop : Continuous _).intervalIntegrable 0 ys
    rw [hpoly, intervalIntegral.integral_add ((hi 0 4).add (hi 3 (-2)))
        ((hi 4 (-1)).add (hi 5 (-1))),
      intervalIntegral.integral_add (hi 0 4) (hi 3 (-2)),
      intervalIntegral.integral_add (hi 4 (-1)) (hi 5 (-1))]
    rw [mul_add, mul_add, mul_add]
    have t1 := hterm_int m0 1 (by omega) 4
    have t4 := hterm_int m0 4 (by omega) (-2)
    have t5 := hterm_int m0 5 (by omega) (-1)
    have t6 := hterm_int m0 6 (by omega) (-1)
    rw [Nat.cast_one] at t1
    rw [Nat.cast_ofNat] at t4 t5 t6
    rw [t1, t4, t5, t6]
    ring
  have hfin_eval :
      ((16 : ℝ) ^ Nr / (qs : ℝ)) * (∫ z in (0 : ℝ)..ys, f_fin z) =
        (bbpDecimatedCutoffRat r s : ℝ) +
          ((1 / 16 : ℝ) ^ (3 * Ns) * (-2 / ((qs : ℝ) * (8 * (Nrs : ℝ) + 4))) +
            (1 / 16 : ℝ) ^ (4 * Ns) * (-1 / ((qs : ℝ) * (8 * (Nrs : ℝ) + 5))) +
            (1 / 16 : ℝ) ^ (5 * Ns) * (-1 / ((qs : ℝ) * (8 * (Nrs : ℝ) + 6)))) := by
    dsimp only [f_fin]
    rw [intervalIntegral_finset_sum _ _ _ _
      (fun m0 _ => (by fun_prop : Continuous _).intervalIntegrable 0 ys),
      Finset.mul_sum, Finset.sum_range_succ, hT_reidx]
    push_cast
    have hpre :
        ∀ m0 ∈ Finset.range Nrs,
          ((16 : ℝ) ^ Nr / (qs : ℝ)) *
              (∫ z in (0 : ℝ)..ys, (z ^ 8 / 16) ^ m0 * (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5)) =
            (16 : ℝ) ^ (Nr - (qs * m0 + Ns * 1)) * (4 / ((qs : ℝ) * (8 * (m0 : ℝ) + 1))) +
              (16 : ℝ) ^ (Nr - (qs * m0 + Ns * 4)) * (-2 / ((qs : ℝ) * (8 * (m0 : ℝ) + 4))) +
              (16 : ℝ) ^ (Nr - (qs * m0 + Ns * 5)) * (-1 / ((qs : ℝ) * (8 * (m0 : ℝ) + 5))) +
              (16 : ℝ) ^ (Nr - (qs * m0 + Ns * 6)) * (-1 / ((qs : ℝ) * (8 * (m0 : ℝ) + 6))) := by
      intro m0 hm0
      have hm0_lt : m0 < Nrs := Finset.mem_range.mp hm0
      have hle6 : qs * m0 + Ns * 6 ≤ Nr := by
        have h1 : qs * m0 + qs ≤ qs * Nrs := by nlinarith
        omega
      rw [hblock_int m0, hpow_sub_ge (by omega), hpow_sub_ge (by omega),
        hpow_sub_ge (by omega), hpow_sub_ge hle6]
    rw [Finset.sum_congr rfl hpre, hblock_int Nrs]
    have he1 : qs * Nrs + Ns * 1 = Nr := by omega
    have he4 : (qs * Nrs + Ns * 4) - Nr = 3 * Ns := by omega
    have he5 : (qs * Nrs + Ns * 5) - Nr = 4 * Ns := by omega
    have he6 : (qs * Nrs + Ns * 6) - Nr = 5 * Ns := by omega
    rw [hpow_sub_ge (by omega : qs * Nrs + Ns * 1 ≤ Nr), he1, Nat.sub_self, pow_zero, one_mul,
      hpow_sub_le (by omega), he4, hpow_sub_le (by omega), he5, hpow_sub_le (by omega), he6]
    have hden_q : (qs : ℝ) * (8 * (Nrs : ℝ) + 1) = (q : ℝ) := by
      have : qs * (8 * Nrs + 1) = q := by rw [hqrs, hq_mul]
      exact_mod_cast this
    rw [hden_q]
    ring
  -- Bound the three `m0 = Nrs` subterms and the geometric remainder integral
  set E_mid : ℝ :=
    (1 / 16 : ℝ) ^ (3 * Ns) * (-2 / ((qs : ℝ) * (8 * (Nrs : ℝ) + 4))) +
      (1 / 16 : ℝ) ^ (4 * Ns) * (-1 / ((qs : ℝ) * (8 * (Nrs : ℝ) + 5))) +
      (1 / 16 : ℝ) ^ (5 * Ns) * (-1 / ((qs : ℝ) * (8 * (Nrs : ℝ) + 6)))
  have hq_le_den (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : (q : ℝ) ≤ (qs : ℝ) * (8 * (Nrs : ℝ) + (ℓ : ℝ)) := by
    have : q ≤ qs * (8 * Nrs + ℓ) := by
      rw [hq_mul, ← hqrs]
      exact Nat.mul_le_mul_left qs (by omega)
    exact_mod_cast this
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    have : 0 < q := by positivity
    exact_mod_cast this
  have hEmid_abs : |E_mid| ≤ (4 / (q : ℝ)) * (1 / 16 : ℝ) ^ (3 * Ns) := by
    have hp4 : (1 / 16 : ℝ) ^ (4 * Ns) ≤ (1 / 16 : ℝ) ^ (3 * Ns) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hp5 : (1 / 16 : ℝ) ^ (5 * Ns) ≤ (1 / 16 : ℝ) ^ (3 * Ns) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hd4 : 2 / ((qs : ℝ) * (8 * (Nrs : ℝ) + 4)) ≤ 2 / (q : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hq_pos (hq_le_den 4 (by omega))
    have hd5 : 1 / ((qs : ℝ) * (8 * (Nrs : ℝ) + 5)) ≤ 1 / (q : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hq_pos (hq_le_den 5 (by omega))
    have hd6 : 1 / ((qs : ℝ) * (8 * (Nrs : ℝ) + 6)) ≤ 1 / (q : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hq_pos (hq_le_den 6 (by omega))
    have hEmid_neg :
        E_mid =
          -((1 / 16 : ℝ) ^ (3 * Ns) * (2 / ((qs : ℝ) * (8 * (Nrs : ℝ) + 4))) +
            (1 / 16 : ℝ) ^ (4 * Ns) * (1 / ((qs : ℝ) * (8 * (Nrs : ℝ) + 5))) +
            (1 / 16 : ℝ) ^ (5 * Ns) * (1 / ((qs : ℝ) * (8 * (Nrs : ℝ) + 6)))) := by
      dsimp only [E_mid]; ring
    rw [hEmid_neg, abs_neg, abs_of_nonneg (by positivity)]
    have m4 :
        (1 / 16 : ℝ) ^ (3 * Ns) * (2 / ((qs : ℝ) * (8 * (Nrs : ℝ) + 4))) ≤
          (1 / 16 : ℝ) ^ (3 * Ns) * (2 / (q : ℝ)) :=
      mul_le_mul_of_nonneg_left hd4 (by positivity)
    have m5 :
        (1 / 16 : ℝ) ^ (4 * Ns) * (1 / ((qs : ℝ) * (8 * (Nrs : ℝ) + 5))) ≤
          (1 / 16 : ℝ) ^ (3 * Ns) * (1 / (q : ℝ)) :=
      mul_le_mul hp4 hd5 (by positivity) (by positivity)
    have m6 :
        (1 / 16 : ℝ) ^ (5 * Ns) * (1 / ((qs : ℝ) * (8 * (Nrs : ℝ) + 6))) ≤
          (1 / 16 : ℝ) ^ (3 * Ns) * (1 / (q : ℝ)) :=
      mul_le_mul hp5 hd6 (by positivity) (by positivity)
    calc
      (1 / 16 : ℝ) ^ (3 * Ns) * (2 / ((qs : ℝ) * (8 * (Nrs : ℝ) + 4))) +
          (1 / 16 : ℝ) ^ (4 * Ns) * (1 / ((qs : ℝ) * (8 * (Nrs : ℝ) + 5))) +
          (1 / 16 : ℝ) ^ (5 * Ns) * (1 / ((qs : ℝ) * (8 * (Nrs : ℝ) + 6)))
        ≤ (1 / 16 : ℝ) ^ (3 * Ns) * (2 / (q : ℝ)) +
            (1 / 16 : ℝ) ^ (3 * Ns) * (1 / (q : ℝ)) +
            (1 / 16 : ℝ) ^ (3 * Ns) * (1 / (q : ℝ)) :=
          add_le_add (add_le_add m4 m5) m6
      _ = (4 / (q : ℝ)) * (1 / 16 : ℝ) ^ (3 * Ns) := by ring
  set E_rem : ℝ := ((16 : ℝ) ^ Nr / (qs : ℝ)) * ∫ z in (0 : ℝ)..ys, f_rem z
  have hErem_nonneg : 0 ≤ E_rem := by
    refine mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hys_pos.le ?_)
    intro z hz
    dsimp only [f_rem]
    have hz1 : z ≤ 1 := le_trans hz.2 hys_le_one
    have hz3 : z ^ 3 ≤ 1 := pow_le_one₀ hz.1 hz1
    have hz4 : z ^ 4 ≤ 1 := pow_le_one₀ hz.1 hz1
    have hz5 : z ^ 5 ≤ 1 := pow_le_one₀ hz.1 hz1
    have hz8 : z ^ 8 ≤ 1 := pow_le_one₀ hz.1 hz1
    exact div_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (by linarith)) (by linarith)
  have hErem_le : E_rem ≤ (4 / (q : ℝ)) * (1 / 16 : ℝ) ^ (3 * Ns) := by
    have hdom :
        ∀ z ∈ Set.Icc (0 : ℝ) ys,
          f_rem z ≤ ((64 / 15 : ℝ) * (1 / 16 : ℝ) ^ (Nrs + 1)) * z ^ (8 * (Nrs + 1)) := by
      intro z hz
      dsimp only [f_rem]
      have hz1 : z ≤ 1 := le_trans hz.2 hys_le_one
      have hz3 : 0 ≤ z ^ 3 := pow_nonneg hz.1 3
      have hz4 : 0 ≤ z ^ 4 := pow_nonneg hz.1 4
      have hz5 : 0 ≤ z ^ 5 := pow_nonneg hz.1 5
      have hz8 : z ^ 8 ≤ 1 := pow_le_one₀ hz.1 hz1
      have hP_le : 4 - 2 * z ^ 3 - z ^ 4 - z ^ 5 ≤ 4 := by linarith
      have hden_ge : (15 / 16 : ℝ) ≤ 1 - z ^ 8 / 16 := by linarith
      have hpow_z : (z ^ 8 / 16) ^ (Nrs + 1) = (1 / 16 : ℝ) ^ (Nrs + 1) * z ^ (8 * (Nrs + 1)) := by
        rw [div_pow, ← pow_mul, one_div_pow]
        ring
      calc
        ((z ^ 8 / 16) ^ (Nrs + 1) * (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5)) / (1 - z ^ 8 / 16)
          ≤ ((z ^ 8 / 16) ^ (Nrs + 1) * 4) / (15 / 16 : ℝ) := by
            have hnum_le :
                (z ^ 8 / 16) ^ (Nrs + 1) * (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5) ≤
                  (z ^ 8 / 16) ^ (Nrs + 1) * 4 :=
              mul_le_mul_of_nonneg_left hP_le (pow_nonneg (by positivity) _)
            exact le_trans (div_le_div_of_nonneg_right hnum_le (by linarith))
              (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge)
        _ = ((64 / 15 : ℝ) * (1 / 16 : ℝ) ^ (Nrs + 1)) * z ^ (8 * (Nrs + 1)) := by
            rw [hpow_z]; ring
    have hint_le :
        (∫ z in (0 : ℝ)..ys, f_rem z) ≤
          ∫ z in (0 : ℝ)..ys,
            ((64 / 15 : ℝ) * (1 / 16 : ℝ) ^ (Nrs + 1)) * z ^ (8 * (Nrs + 1)) :=
      intervalIntegral.integral_mono_on hys_pos.le hint_rem
        ((by fun_prop : Continuous _).intervalIntegrable 0 ys) hdom
    rw [intervalIntegral.integral_const_mul, integral_pow_zero_to ys (8 * (Nrs + 1))] at hint_le
    have hys_tot :
        (1 / 16 : ℝ) ^ (Nrs + 1) * ys ^ (8 * (Nrs + 1) + 1) =
          (1 / 16 : ℝ) ^ (qs * (Nrs + 1) + Ns) := by
      dsimp only [ys]
      rw [← pow_mul, ← pow_add]
      congr 1
      calc
        Nrs + 1 + Ns * (8 * (Nrs + 1) + 1) = (8 * Ns + 1) * (Nrs + 1) + Ns := by ring
        _ = qs * (Nrs + 1) + Ns := by rw [hqs]
    have hmul_succ : qs * (Nrs + 1) = qs * Nrs + qs := Nat.mul_succ qs Nrs
    have hrem_exp : Nr ≤ qs * (Nrs + 1) + Ns := by omega
    have hrem_diff : 3 * Ns + 1 ≤ (qs * (Nrs + 1) + Ns) - Nr := by
      have : (qs * (Nrs + 1) + Ns) - Nr = qs := by omega
      rw [this]
      omega
    have hden_ge_q : (q : ℝ) ≤ (qs : ℝ) * (((8 * (Nrs + 1) : ℕ) : ℝ) + 1) := by
      have : q ≤ qs * (8 * (Nrs + 1) + 1) := by
        rw [hq_mul, ← hqrs]
        exact Nat.mul_le_mul_left qs (by omega)
      exact_mod_cast this
    calc
      E_rem ≤ ((16 : ℝ) ^ Nr / (qs : ℝ)) *
          (((64 / 15 : ℝ) * (1 / 16 : ℝ) ^ (Nrs + 1)) *
            (ys ^ (8 * (Nrs + 1) + 1) / (((8 * (Nrs + 1) : ℕ) : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ((64 / 15 : ℝ) / ((qs : ℝ) * (((8 * (Nrs + 1) : ℕ) : ℝ) + 1))) *
            ((16 : ℝ) ^ Nr * ((1 / 16 : ℝ) ^ (Nrs + 1) * ys ^ (8 * (Nrs + 1) + 1))) := by
          rw [mul_div_assoc', div_mul_div_comm]
          ring
      _ = ((64 / 15 : ℝ) / ((qs : ℝ) * (((8 * (Nrs + 1) : ℕ) : ℝ) + 1))) *
            (1 / 16 : ℝ) ^ ((qs * (Nrs + 1) + Ns) - Nr) := by
          rw [hys_tot, hpow_sub_le hrem_exp]
      _ ≤ ((64 / 15 : ℝ) / (q : ℝ)) * (1 / 16 : ℝ) ^ (3 * Ns + 1) := by
          refine mul_le_mul
            (div_le_div_of_nonneg_left (by norm_num) hq_pos hden_ge_q)
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hrem_diff)
            (by positivity) (by positivity)
      _ ≤ (4 / (q : ℝ)) * (1 / 16 : ℝ) ^ (3 * Ns) := by
          rw [pow_succ]
          have : ((64 / 15 : ℝ) / (q : ℝ)) * ((1 / 16 : ℝ) ^ (3 * Ns) * (1 / 16)) =
              ((4 / 15 : ℝ) / (q : ℝ)) * (1 / 16 : ℝ) ^ (3 * Ns) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by norm_num) hq_pos.le) (by positivity)
  have hdiff_eq :
      (bbpDecimatedCutoffRat r s : ℝ) -
          ((16 : ℝ) ^ Nr / (qs : ℝ)) *
            (∫ z in (0 : ℝ)..ys, (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5) / (1 - z ^ 8 / 16)) =
        -(E_mid + E_rem) := by
    rw [hint_split, mul_add, hfin_eval]
    dsimp only [E_mid, E_rem]
    ring
  have hq_cast : (q : ℝ) = (5 : ℝ) ^ (2 * r) := by dsimp only [q]; push_cast; rfl
  have hqs_cast : (qs : ℝ) = (5 : ℝ) ^ (2 * s) := by dsimp only [qs]; push_cast; rfl
  rw [← hqs_cast, hdiff_eq, abs_neg, ← hq_cast]
  calc
    |E_mid + E_rem| ≤ |E_mid| + |E_rem| := abs_add_le _ _
    _ = |E_mid| + E_rem := by rw [abs_of_nonneg hErem_nonneg]
    _ ≤ (4 / (q : ℝ)) * (1 / 16 : ℝ) ^ (3 * Ns) +
          (4 / (q : ℝ)) * (1 / 16 : ℝ) ^ (3 * Ns) := add_le_add hEmid_abs hErem_le
    _ = (8 / (q : ℝ)) * (1 / 16 : ℝ) ^ (3 * Ns) := by ring

/-- **Complementary `5^(2s)`-decimation cutoff bound:** for every `1 ≤ s ≤ r`, the complementary
`5^(2s) ∤ d` cutoff sum `bbpCutoffPrefixRat r - bbpDecimatedCutoffRat r s` approximates
`16^(N_r) * π - (16^(N_r) / 5^(2s)) * ∫_0^((1/16)^(N_s)) K_A(z) dz` within
`(68 / 15) / 5^(2r) + (8 / 5^(2r)) * (1/16)^(3 * N_s)` (exhibiting the `O(1 / 5^(2r))`
complementary finite-boundary scale after cancelling the logarithmic null direction back to `π`). -/
theorem abs_bbpComplementaryCutoff_sub_pi_sub_integral_le (r s : ℕ) (hs1 : 1 ≤ s) (hsr : s ≤ r) :
    let Nr := (5 ^ (2 * r) - 1) / 8
    let Ns := (5 ^ (2 * s) - 1) / 8
    |((bbpCutoffPrefixRat r - bbpDecimatedCutoffRat r s : ℚ) : ℝ) -
        ((16 : ℝ) ^ Nr * Real.pi -
          ((16 : ℝ) ^ Nr / (5 : ℝ) ^ (2 * s)) *
            ∫ z in (0 : ℝ)..(1 / 16 : ℝ) ^ Ns,
              (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5) / (1 - z ^ 8 / 16))| ≤
      (68 / 15 : ℝ) / (5 : ℝ) ^ (2 * r) +
        (8 / (5 : ℝ) ^ (2 * r)) * (1 / 16 : ℝ) ^ (3 * Ns) := by
  intro Nr Ns
  have hq : 8 * Nr + 1 = 5 ^ (2 * r) := eight_mul_anchor_add_one r
  have hq_pos : (0 : ℝ) < (5 : ℝ) ^ (2 * r) := by positivity
  have hq_le (c : ℝ) (hc : 1 ≤ c) : (5 : ℝ) ^ (2 * r) ≤ 8 * (Nr : ℝ) + c := by
    have h1 : (8 * (Nr : ℝ) + 1) = (5 : ℝ) ^ (2 * r) := by exact_mod_cast hq
    linarith
  have hsplit := pow_mul_pi_eq_bbpPartialSum_add_bbpTail Nr
  have htail := abs_bbpTail_le Nr
  have htail_le : |bbpTail Nr| ≤ (8 / 15 : ℝ) / (5 : ℝ) ^ (2 * r) := by
    have hden_ge : 15 * (5 : ℝ) ^ (2 * r) ≤ 15 * (8 * (Nr : ℝ) + 9) :=
      mul_le_mul_of_nonneg_left (hq_le 9 (by norm_num)) (by norm_num)
    calc
      |bbpTail Nr| ≤ 8 / (15 * (8 * (Nr : ℝ) + 9)) := htail
      _ ≤ 8 / (15 * (5 : ℝ) ^ (2 * r)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
      _ = (8 / 15 : ℝ) / (5 : ℝ) ^ (2 * r) := by ring
  have hcut_rat := bbpPartialSumRat_sub_bbpCutoffPrefixRat r
  dsimp only at hcut_rat
  have hcut_real :
      bbpPartialSum Nr - (bbpCutoffPrefixRat r : ℝ) =
        -2 / (8 * (Nr : ℝ) + 4) - 1 / (8 * (Nr : ℝ) + 5) - 1 / (8 * (Nr : ℝ) + 6) := by
    rw [← cast_bbpPartialSumRat Nr]
    have := congrArg (fun x : ℚ => (x : ℝ)) hcut_rat
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one,
      Rat.cast_add, Rat.cast_mul, Rat.cast_natCast] using this
  have hcut_abs : |(bbpCutoffPrefixRat r : ℝ) - (16 : ℝ) ^ Nr * Real.pi| ≤
      (68 / 15 : ℝ) / (5 : ℝ) ^ (2 * r) := by
    have hdiff :
        (bbpCutoffPrefixRat r : ℝ) - (16 : ℝ) ^ Nr * Real.pi =
          -(bbpPartialSum Nr - (bbpCutoffPrefixRat r : ℝ)) - bbpTail Nr := by
      linarith [hsplit]
    have hb4 : 2 / (8 * (Nr : ℝ) + 4) ≤ 2 / (5 : ℝ) ^ (2 * r) :=
      div_le_div_of_nonneg_left (by norm_num) hq_pos (hq_le 4 (by norm_num))
    have hb5 : 1 / (8 * (Nr : ℝ) + 5) ≤ 1 / (5 : ℝ) ^ (2 * r) :=
      div_le_div_of_nonneg_left (by norm_num) hq_pos (hq_le 5 (by norm_num))
    have hb6 : 1 / (8 * (Nr : ℝ) + 6) ≤ 1 / (5 : ℝ) ^ (2 * r) :=
      div_le_div_of_nonneg_left (by norm_num) hq_pos (hq_le 6 (by norm_num))
    have hneg_sum :
        -(bbpPartialSum Nr - (bbpCutoffPrefixRat r : ℝ)) =
          2 / (8 * (Nr : ℝ) + 4) + 1 / (8 * (Nr : ℝ) + 5) + 1 / (8 * (Nr : ℝ) + 6) := by
      rw [hcut_real]; ring
    have h3_abs : |-(bbpPartialSum Nr - (bbpCutoffPrefixRat r : ℝ))| ≤
        4 / (5 : ℝ) ^ (2 * r) := by
      rw [hneg_sum, abs_of_nonneg (by positivity)]
      calc
        2 / (8 * (Nr : ℝ) + 4) + 1 / (8 * (Nr : ℝ) + 5) + 1 / (8 * (Nr : ℝ) + 6)
          ≤ 2 / (5 : ℝ) ^ (2 * r) + 1 / (5 : ℝ) ^ (2 * r) + 1 / (5 : ℝ) ^ (2 * r) :=
            add_le_add (add_le_add hb4 hb5) hb6
        _ = 4 / (5 : ℝ) ^ (2 * r) := by ring
    rw [hdiff]
    calc
      |-(bbpPartialSum Nr - (bbpCutoffPrefixRat r : ℝ)) - bbpTail Nr|
        ≤ |-(bbpPartialSum Nr - (bbpCutoffPrefixRat r : ℝ))| + |bbpTail Nr| :=
          abs_sub _ _
      _ ≤ 4 / (5 : ℝ) ^ (2 * r) + (8 / 15 : ℝ) / (5 : ℝ) ^ (2 * r) :=
          add_le_add h3_abs htail_le
      _ = (68 / 15 : ℝ) / (5 : ℝ) ^ (2 * r) := by ring
  have hdec := abs_bbpDecimatedCutoff_sub_integral_le r s hs1 hsr
  dsimp only at hdec
  set I_dec : ℝ :=
    ((16 : ℝ) ^ Nr / (5 : ℝ) ^ (2 * s)) *
      ∫ z in (0 : ℝ)..(1 / 16 : ℝ) ^ Ns,
        (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5) / (1 - z ^ 8 / 16)
  have hrew :
      ((bbpCutoffPrefixRat r - bbpDecimatedCutoffRat r s : ℚ) : ℝ) -
          ((16 : ℝ) ^ Nr * Real.pi - I_dec) =
        ((bbpCutoffPrefixRat r : ℝ) - (16 : ℝ) ^ Nr * Real.pi) -
          ((bbpDecimatedCutoffRat r s : ℝ) - I_dec) := by
    push_cast; ring
  rw [hrew]
  exact le_trans (abs_sub _ _) (add_le_add hcut_abs hdec)

/-! ## Part 2: Two-order `5`-adic accelerated-shadow determinant and bounded-height rigidity -/

/-- Lower window-accurate `5`-adic acceleration order `k_-(r) = 34 * 5^(2r - 4)` (`r ≥ 2`). -/
@[expose] def bbpTwoOrderLow (r : ℕ) : ℕ :=
  34 * 5 ^ (2 * r - 4)

/-- Upper window-accurate `5`-adic acceleration order `k_+(r) = 35 * 5^(2r - 4)` (`r ≥ 2`). -/
@[expose] def bbpTwoOrderHigh (r : ℕ) : ℕ :=
  35 * 5 ^ (2 * r - 4)

/-- Normalized `5`-adic backward-difference measurement
`5^(2r) * ∑_{j=0}^k (-1)^j C(k, j) S(N_r - j)` for any rational prefix sequence `S : ℕ → ℚ`. -/
@[expose] def fiveAdicShadowMeas (S : ℕ → ℚ) (r k : ℕ) : ℚ :=
  (5 : ℚ) ^ (2 * r) *
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * S ((5 ^ (2 * r) - 1) / 8 - j)

/-- Both two-order acceleration parameters `bbpTwoOrderLow r` and `bbpTwoOrderHigh r` (`r ≥ 2`)
lie inside the checked acceleration range `2 * k ≤ N_r + 1` and achieve exponentially decaying
propagated window error `≤ (4 / 15) * (3 / 5)^(5^(2r - 4))` across `L_r = N_r / 5`. -/
theorem bbpTwoOrder_window_bounds (r : ℕ) (hr : 2 ≤ r) :
    let N := (5 ^ (2 * r) - 1) / 8
    let L := N / 5
    2 * bbpTwoOrderLow r ≤ N + 1 ∧
      2 * bbpTwoOrderHigh r ≤ N + 1 ∧
      (16 : ℝ) ^ L * (4 / 15 : ℝ) ^ (bbpTwoOrderLow r + 1) ≤
        (4 / 15 : ℝ) * (3 / 5 : ℝ) ^ (5 ^ (2 * r - 4)) ∧
      (16 : ℝ) ^ L * (4 / 15 : ℝ) ^ (bbpTwoOrderHigh r + 1) ≤
        (4 / 15 : ℝ) * (3 / 5 : ℝ) ^ (5 ^ (2 * r - 4)) := by
  intro N L
  set v := 5 ^ (2 * r - 4)
  have hv_pos : 1 ≤ v := Nat.one_le_pow _ _ (by norm_num)
  have hq : 5 ^ (2 * r) = 625 * v := by
    dsimp only [v]
    have : 2 * r = 4 + (2 * r - 4) := by omega
    rw [this, pow_add]
    norm_num
  have hN_bound : 8 * N + 1 = 625 * v := by
    have := eight_mul_anchor_add_one r
    omega
  have hL_le : L ≤ 16 * v := by dsimp only [L]; omega
  have hbase : (16 : ℝ) ^ 16 * (4 / 15 : ℝ) ^ 34 ≤ 3 / 5 := by norm_num
  have herr_lo :
      (16 : ℝ) ^ L * (4 / 15 : ℝ) ^ (bbpTwoOrderLow r + 1) ≤
        (4 / 15 : ℝ) * (3 / 5 : ℝ) ^ v := by
    unfold bbpTwoOrderLow
    have hp16 : (16 : ℝ) ^ L ≤ ((16 : ℝ) ^ 16) ^ v := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) hL_le
    have hp415 : (4 / 15 : ℝ) ^ (34 * v + 1) = (4 / 15 : ℝ) * ((4 / 15 : ℝ) ^ 34) ^ v := by
      rw [pow_succ', ← pow_mul]
    rw [hp415]
    calc
      (16 : ℝ) ^ L * ((4 / 15 : ℝ) * ((4 / 15 : ℝ) ^ 34) ^ v)
        ≤ ((16 : ℝ) ^ 16) ^ v * ((4 / 15 : ℝ) * ((4 / 15 : ℝ) ^ 34) ^ v) :=
          mul_le_mul_of_nonneg_right hp16 (by positivity)
      _ = (4 / 15 : ℝ) * (((16 : ℝ) ^ 16) ^ v * ((4 / 15 : ℝ) ^ 34) ^ v) := by ring
      _ = (4 / 15 : ℝ) * ((16 : ℝ) ^ 16 * (4 / 15 : ℝ) ^ 34) ^ v := by rw [← mul_pow]
      _ ≤ (4 / 15 : ℝ) * (3 / 5 : ℝ) ^ v :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase v) (by norm_num)
  have herr_hi :
      (16 : ℝ) ^ L * (4 / 15 : ℝ) ^ (bbpTwoOrderHigh r + 1) ≤
        (4 / 15 : ℝ) * (3 / 5 : ℝ) ^ v := by
    refine le_trans ?_ herr_lo
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by unfold bbpTwoOrderLow bbpTwoOrderHigh; omega)
  exact ⟨by unfold bbpTwoOrderLow; omega, by unfold bbpTwoOrderHigh; omega, herr_lo, herr_hi⟩

/-- On actual BBP partial sums, `fiveAdicShadowMeas` equals
`5^(2r) * (15/16)^k * bbpAccelShadowRat N_r k`. -/
theorem fiveAdicShadowMeas_bbp_eq (r k : ℕ) :
    fiveAdicShadowMeas bbpPartialSumRat r k =
      (5 : ℚ) ^ (2 * r) * (15 / 16 : ℚ) ^ k * bbpAccelShadowRat ((5 ^ (2 * r) - 1) / 8) k := by
  unfold fiveAdicShadowMeas bbpAccelShadowRat bbpBackwardDiffRat
  have h1516 : (15 / 16 : ℚ) ^ k * (16 / 15 : ℚ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (5 : ℚ) ^ (2 * r) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * bbpPartialSumRat ((5 ^ (2 * r) - 1) / 8 - j)
      = (5 : ℚ) ^ (2 * r) * ((15 / 16 : ℚ) ^ k * (16 / 15 : ℚ) ^ k) *
          ∑ j ∈ Finset.range (k + 1),
            (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) *
              bbpPartialSumRat ((5 ^ (2 * r) - 1) / 8 - j) := by
          rw [h1516, mul_one]
    _ = _ := by ring

private lemma bbpPartialSumRat_eq_nullBBP_add_mirror (n : ℕ) :
    bbpPartialSumRat n = nullBBPFourPartialSumRat n + mirrorBBPPartialSumRat n := by
  unfold bbpPartialSumRat nullBBPFourPartialSumRat mirrorBBPPartialSumRat
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  have h := bbpCoeffRat_sub_nullBBPFourRat j
  have : bbpCoeffRat j = nullBBPFourRat j + mirrorBBPRat j := by linarith
  rw [this]
  ring

private lemma fiveAdicShadowMeas_linear (S₁ S₂ : ℕ → ℚ) (u w : ℚ) (r k : ℕ) :
    fiveAdicShadowMeas (fun n => u * S₁ n + w * S₂ n) r k =
      u * fiveAdicShadowMeas S₁ r k + w * fiveAdicShadowMeas S₂ r k := by
  unfold fiveAdicShadowMeas
  simp only [mul_add, Finset.sum_add_distrib]
  have h1 :
      (∑ x ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ x * (Nat.choose k x : ℚ) * (u * S₁ ((5 ^ (2 * r) - 1) / 8 - x))) =
      u * ∑ x ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ x * (Nat.choose k x : ℚ) * S₁ ((5 ^ (2 * r) - 1) / 8 - x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro x _; ring
  have h2 :
      (∑ x ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ x * (Nat.choose k x : ℚ) * (w * S₂ ((5 ^ (2 * r) - 1) / 8 - x))) =
      w * ∑ x ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ x * (Nat.choose k x : ℚ) * S₂ ((5 ^ (2 * r) - 1) / 8 - x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro x _; ring
  rw [h1, h2]
  ring

/-- Additive decomposition of `fiveAdicShadowMeas` across `A = 4 C + (A - 4 C)`. -/
theorem fiveAdicShadowMeas_bbp_eq_add (r k : ℕ) :
    fiveAdicShadowMeas bbpPartialSumRat r k =
      fiveAdicShadowMeas nullBBPFourPartialSumRat r k +
        fiveAdicShadowMeas mirrorBBPPartialSumRat r k := by
  have hfun :
      bbpPartialSumRat =
        fun n => (1 : ℚ) * nullBBPFourPartialSumRat n + (1 : ℚ) * mirrorBBPPartialSumRat n := by
    ext n
    simp only [one_mul, bbpPartialSumRat_eq_nullBBP_add_mirror]
  rw [hfun, fiveAdicShadowMeas_linear]
  ring

private lemma den_intCast_div_natCast_dvd (a : ℤ) (b : ℕ) :
    ((a : ℚ) / (b : ℚ)).den ∣ b := by
  apply Int.natCast_dvd_natCast.mp
  simpa only [Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd a (b : ℤ)

private lemma natCast_dvd_iff_dvd_natAbs (m : ℕ) (z : ℤ) :
    (m : ℤ) ∣ z ↔ m ∣ z.natAbs := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact dvd_mul_right m k.natAbs
  · rintro ⟨k, hk⟩
    rcases Int.natAbs_eq z with h | h
    · refine ⟨(k : ℤ), ?_⟩
      rw [h, hk]; push_cast; rfl
    · refine ⟨-(k : ℤ), ?_⟩
      rw [h, hk]; push_cast; ring

private lemma natCast_dvd_of_dvd_mul_right {m : ℕ} {x y : ℤ}
    (hcop : Nat.Coprime m y.natAbs) (hdvd : (m : ℤ) ∣ x * y) : (m : ℤ) ∣ x := by
  rw [natCast_dvd_iff_dvd_natAbs] at hdvd ⊢
  rw [Int.natAbs_mul] at hdvd
  exact hcop.dvd_of_dvd_mul_right hdvd

private lemma natCast_dvd_of_dvd_mul_left {m : ℕ} {x y : ℤ}
    (hcop : Nat.Coprime m x.natAbs) (hdvd : (m : ℤ) ∣ x * y) : (m : ℤ) ∣ y := by
  rw [mul_comm] at hdvd
  exact natCast_dvd_of_dvd_mul_right hcop hdvd

private lemma rat_num_den_of_coprime {q : ℚ} {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hcop : Nat.Coprime a.natAbs b) (hq : q = (a : ℚ) / (b : ℚ)) :
    q.num = a ∧ q.den = b := by
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcross_q : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) :=
    (div_eq_div_iff hqd_ne hb_ne).mp ((Rat.num_div_den q).trans hq)
  have hcross_z : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hcross_q
  have hcross_nat : q.num.natAbs * b = a.natAbs * q.den := by
    have := congrArg Int.natAbs hcross_z
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
  have hd1 : q.den ∣ b :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨a.natAbs, by linarith⟩
  have hd2 : b ∣ q.den :=
    hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩
  have hden : q.den = b := Nat.dvd_antisymm hd1 hd2
  rw [hden] at hcross_z
  have hb_z : (b : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact ⟨mul_right_cancel₀ hb_z hcross_z, hden⟩

/-- Local `5`-adic residue predicate: `q ∈ ℤ_(5)` with modulo-`5` reduction `c : ZMod 5`. -/
private def FiveRes (q : ℚ) (c : ZMod 5) : Prop :=
  ¬ 5 ∣ q.den ∧ (q.num : ZMod 5) = c * (q.den : ZMod 5)

private lemma fiveRes_of_divInt (a : ℤ) (b : ℕ) (hb : ¬ 5 ∣ b) :
    FiveRes ((a : ℚ) / (b : ℚ)) ((a : ZMod 5) * ((b : ZMod 5))⁻¹) := by
  have hb0 : b ≠ 0 := by intro h; subst h; exact hb (dvd_zero 5)
  have hcop : Nat.Coprime 5 b :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hb
  have hunit : IsUnit (b : ZMod 5) := (ZMod.isUnit_iff_coprime b 5).mpr hcop.symm
  have hden_dvd : ((a : ℚ) / (b : ℚ)).den ∣ b := den_intCast_div_natCast_dvd a b
  have hnd : ¬ 5 ∣ ((a : ℚ) / (b : ℚ)).den := fun hd => hb (dvd_trans hd hden_dvd)
  refine ⟨hnd, ?_⟩
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hcross_q : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hq_eq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := Rat.num_div_den q
    have hqd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
    exact (div_eq_div_iff hqd_ne hb_ne).mp hq_eq
  have hcross_z : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hcross_q
  have hcross_m : (q.num : ZMod 5) * (b : ZMod 5) = (a : ZMod 5) * (q.den : ZMod 5) := by
    have := congrArg (fun z : ℤ => (z : ZMod 5)) hcross_z
    simpa only [Int.cast_mul, Int.cast_natCast] using this
  rcases hunit with ⟨u, hu⟩
  have hinv : (b : ZMod 5) * ((b : ZMod 5))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit (b : ZMod 5) ⟨u, hu⟩
  calc
    (q.num : ZMod 5) = (q.num : ZMod 5) * ((b : ZMod 5) * ((b : ZMod 5))⁻¹) := by
      rw [hinv, mul_one]
    _ = ((q.num : ZMod 5) * (b : ZMod 5)) * ((b : ZMod 5))⁻¹ := by ring
    _ = ((a : ZMod 5) * (q.den : ZMod 5)) * ((b : ZMod 5))⁻¹ := by rw [hcross_m]
    _ = ((a : ZMod 5) * ((b : ZMod 5))⁻¹) * (q.den : ZMod 5) := by ring

private lemma fiveRes_intCast (z : ℤ) : FiveRes (z : ℚ) (z : ZMod 5) := by
  exact ⟨by norm_num, by simp⟩

private lemma fiveRes_zero : FiveRes 0 0 := fiveRes_intCast 0

private lemma fiveRes_add {x y : ℚ} {cx cy : ZMod 5}
    (hx : FiveRes x cx) (hy : FiveRes y cy) : FiveRes (x + y) (cx + cy) := by
  have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hnd : ¬ 5 ∣ x.den * y.den := fun hd =>
    ((Nat.Prime.dvd_mul (by norm_num)).mp hd).elim hx.1 hy.1
  have hsum :
      x + y =
        ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ) /
          ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    rw [div_add_div _ _ hx0 hy0]
    ring
  rw [hsum]
  have h := fiveRes_of_divInt (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)) (x.den * y.den) hnd
  convert h using 1
  have hux : IsUnit (x.den : ZMod 5) :=
    (ZMod.isUnit_iff_coprime x.den 5).mpr
      ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hx.1).symm
  have huy : IsUnit (y.den : ZMod 5) :=
    (ZMod.isUnit_iff_coprime y.den 5).mpr
      ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hy.1).symm
  have hix : (x.den : ZMod 5) * ((x.den : ZMod 5))⁻¹ = 1 := ZMod.mul_inv_of_unit _ hux
  have hiy : (y.den : ZMod 5) * ((y.den : ZMod 5))⁻¹ = 1 := ZMod.mul_inv_of_unit _ huy
  have hixy :
      ((x.den * y.den : ℕ) : ZMod 5) * (((x.den * y.den : ℕ) : ZMod 5))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _
      ((ZMod.isUnit_iff_coprime _ 5).mpr
        ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd).symm)
  push_cast at hixy ⊢
  rw [hx.2, hy.2]
  calc
    cx + cy = (cx + cy) * (((x.den : ZMod 5) * (y.den : ZMod 5)) *
        ((x.den : ZMod 5) * (y.den : ZMod 5))⁻¹) := by rw [hixy, mul_one]
    _ = (cx * (x.den : ZMod 5) * (y.den : ZMod 5) +
          cy * (y.den : ZMod 5) * (x.den : ZMod 5)) *
        ((x.den : ZMod 5) * (y.den : ZMod 5))⁻¹ := by ring

private lemma fiveRes_neg {x : ℚ} {c : ZMod 5} (hx : FiveRes x c) : FiveRes (-x) (-c) := by
  refine ⟨by simpa only [Rat.den_neg_eq_den] using hx.1, ?_⟩
  rw [Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den, Int.cast_neg, hx.2, neg_mul]

private lemma fiveRes_sub {x y : ℚ} {cx cy : ZMod 5}
    (hx : FiveRes x cx) (hy : FiveRes y cy) : FiveRes (x - y) (cx - cy) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact fiveRes_add hx (fiveRes_neg hy)

private lemma fiveRes_mul {x y : ℚ} {cx cy : ZMod 5}
    (hx : FiveRes x cx) (hy : FiveRes y cy) : FiveRes (x * y) (cx * cy) := by
  have hnd : ¬ 5 ∣ x.den * y.den := fun hd =>
    ((Nat.Prime.dvd_mul (by norm_num)).mp hd).elim hx.1 hy.1
  have hprod : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    rw [div_mul_div_comm]
  rw [hprod]
  have h := fiveRes_of_divInt (x.num * y.num) (x.den * y.den) hnd
  convert h using 1
  have hixy :
      ((x.den * y.den : ℕ) : ZMod 5) * (((x.den * y.den : ℕ) : ZMod 5))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _
      ((ZMod.isUnit_iff_coprime _ 5).mpr
        ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd).symm)
  push_cast at hixy ⊢
  rw [hx.2, hy.2]
  calc
    cx * cy = (cx * cy) * (((x.den : ZMod 5) * (y.den : ZMod 5)) *
        ((x.den : ZMod 5) * (y.den : ZMod 5))⁻¹) := by rw [hixy, mul_one]
    _ = ((cx * (x.den : ZMod 5)) * (cy * (y.den : ZMod 5))) *
        ((x.den : ZMod 5) * (y.den : ZMod 5))⁻¹ := by ring

private lemma fiveRes_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (g : ι → ZMod 5)
    (h : ∀ i ∈ s, FiveRes (f i) (g i)) :
    FiveRes (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fiveRes_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact fiveRes_add (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma fiveRes_zero_iff (q : ℚ) :
    FiveRes q 0 ↔ ¬ 5 ∣ q.den ∧ (5 : ℤ) ∣ q.num := by
  constructor
  · rintro ⟨hnd, hnum⟩
    rw [zero_mul] at hnum
    exact ⟨hnd, (ZMod.intCast_zmod_eq_zero_iff_dvd q.num 5).mp hnum⟩
  · rintro ⟨hnd, hdvd⟩
    exact ⟨hnd, by rw [zero_mul]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd q.num 5).mpr hdvd⟩

private lemma fiveRes_ne_zero {q : ℚ} {c : ZMod 5} (hq : FiveRes q c) (hc : c ≠ 0) :
    ¬ 5 ∣ q.den ∧ ¬ (5 : ℤ) ∣ q.num := by
  refine ⟨hq.1, fun hdvd => ?_⟩
  have hz : (q.num : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd q.num 5).mpr hdvd
  rw [hq.2] at hz
  have hu : IsUnit (q.den : ZMod 5) :=
    (ZMod.isUnit_iff_coprime q.den 5).mpr
      ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hq.1).symm
  rcases hu with ⟨u, hu⟩
  rw [← hu] at hz
  have : c = 0 := by
    calc
      c = (c * (u : ZMod 5)) * ((u⁻¹ : Units (ZMod 5)) : ZMod 5) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _ = 0 * ((u⁻¹ : Units (ZMod 5)) : ZMod 5) := by rw [hz]
      _ = 0 := zero_mul _
  exact hc this

private lemma five_pow_scaled_subterm_zero (M : ℕ) (_hM : 1 ≤ M) (a : ℤ) (d : ℕ)
    (hd0 : 0 < d) (hnot : ¬ 5 ^ M ∣ d) :
    FiveRes (((5 : ℚ) ^ M) * ((a : ℚ) / (d : ℚ))) 0 := by
  have hp5 : Nat.Prime 5 := by norm_num
  set e := d.factorization 5
  have he_dvd : 5 ^ e ∣ d := Nat.ordProj_dvd d 5
  have he_lt : e < M := by
    by_contra hge
    exact hnot (dvd_trans (Nat.pow_dvd_pow 5 (by omega : M ≤ e)) he_dvd)
  set d' := d / 5 ^ e
  have hd_eq : d = 5 ^ e * d' := (Nat.mul_div_cancel' he_dvd).symm
  have hd'_not : ¬ 5 ∣ d' := Nat.not_dvd_ordCompl hp5 (by omega)
  have hrew :
      ((5 : ℚ) ^ M) * ((a : ℚ) / (d : ℚ)) =
        ((a * (5 : ℤ) ^ (M - e) : ℤ) : ℚ) / (d' : ℚ) := by
    have hM_eq : M = (M - e) + e := by omega
    conv_lhs => rw [hd_eq, hM_eq, pow_add]
    push_cast
    have hp_ne : ((5 : ℚ) ^ e) ≠ 0 := by positivity
    have hd'_ne : (d' : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by intro h; rw [h, mul_zero] at hd_eq; omega)
    field_simp
  rw [hrew]
  have h := fiveRes_of_divInt (a * (5 : ℤ) ^ (M - e)) d' hd'_not
  convert h using 1
  push_cast
  have h50 : (5 : ZMod 5) = 0 := by decide
  rw [h50, zero_pow (by omega), mul_zero, zero_mul]

private lemma fiveRes_nullBBPMeas_four (r k : ℕ) (hr : 1 ≤ r) (hk : k ≤ (5 ^ (2 * r) - 1) / 8) :
    FiveRes (fiveAdicShadowMeas nullBBPFourPartialSumRat r k) 4 := by
  set q := 5 ^ (2 * r)
  set N := (q - 1) / 8
  have hq : 8 * N + 1 = q := eight_mul_anchor_add_one r
  have hM : 1 ≤ 2 * r := by omega
  have hsub_lt (m ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hq_lt : 8 * m + ℓ < q) (a : ℤ) (c : ℕ)
      (hc : ¬ 5 ∣ c) :
      FiveRes (((5 : ℚ) ^ (2 * r)) * ((a : ℚ) / ((c * (8 * m + ℓ) : ℕ) : ℚ))) 0 := by
    have hc_pos : 0 < c := by
      by_contra h0
      have : c = 0 := by omega
      subst this
      exact hc (dvd_zero 5)
    have h8_pos : 0 < 8 * m + ℓ := by omega
    have hprod_pos : 0 < c * (8 * m + ℓ) := Nat.mul_pos hc_pos h8_pos
    have hnot : ¬ 5 ^ (2 * r) ∣ c * (8 * m + ℓ) := by
      intro hdvd
      have hcop : Nat.Coprime (5 ^ (2 * r)) c :=
        ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hc).pow_left (2 * r)
      have h1 : 5 ^ (2 * r) ∣ 8 * m + ℓ := hcop.dvd_of_dvd_mul_left hdvd
      have hle := Nat.le_of_dvd h8_pos h1
      omega
    exact five_pow_scaled_subterm_zero (2 * r) hM a (c * (8 * m + ℓ)) hprod_pos hnot
  have hterm_m_lt (w : ℤ) (m : ℕ) (hm : m < N) :
      FiveRes (((5 : ℚ) ^ (2 * r)) * ((w : ℚ) * nullBBPFourRat m)) 0 := by
    have hexp :
        ((5 : ℚ) ^ (2 * r)) * ((w : ℚ) * nullBBPFourRat m) =
          (((5 : ℚ) ^ (2 * r)) * (((4 * w : ℤ) : ℚ) / ((1 * (8 * m + 1) : ℕ) : ℚ))) +
          (((5 : ℚ) ^ (2 * r)) * (((-4 * w : ℤ) : ℚ) / ((1 * (8 * m + 2) : ℕ) : ℚ))) +
          (((5 : ℚ) ^ (2 * r)) * (((-2 * w : ℤ) : ℚ) / ((1 * (8 * m + 3) : ℕ) : ℚ))) +
          (((5 : ℚ) ^ (2 * r)) * (((-4 * w : ℤ) : ℚ) / ((1 * (8 * m + 4) : ℕ) : ℚ))) +
          (((5 : ℚ) ^ (2 * r)) * (((-w : ℤ) : ℚ) / ((1 * (8 * m + 5) : ℕ) : ℚ))) +
          (((5 : ℚ) ^ (2 * r)) * (((-w : ℤ) : ℚ) / ((1 * (8 * m + 6) : ℕ) : ℚ))) +
          (((5 : ℚ) ^ (2 * r)) * (((w : ℤ) : ℚ) / ((2 * (8 * m + 7) : ℕ) : ℚ))) := by
      unfold nullBBPFourRat
      push_cast
      ring
    rw [hexp]
    have r1 := hsub_lt m 1 (by omega) (by omega) (4 * w) 1 (by norm_num)
    have r2 := hsub_lt m 2 (by omega) (by omega) (-4 * w) 1 (by norm_num)
    have r3 := hsub_lt m 3 (by omega) (by omega) (-2 * w) 1 (by norm_num)
    have r4 := hsub_lt m 4 (by omega) (by omega) (-4 * w) 1 (by norm_num)
    have r5 := hsub_lt m 5 (by omega) (by omega) (-w) 1 (by norm_num)
    have r6 := hsub_lt m 6 (by omega) (by omega) (-w) 1 (by norm_num)
    have r7 := hsub_lt m 7 (by omega) (by omega) w 2 (by norm_num)
    simpa using fiveRes_add (fiveRes_add (fiveRes_add (fiveRes_add (fiveRes_add
      (fiveRes_add r1 r2) r3) r4) r5) r6) r7
  have hprefix_lt (n : ℕ) (hn : n < N) :
      FiveRes (((5 : ℚ) ^ (2 * r)) * nullBBPFourPartialSumRat n) 0 := by
    unfold nullBBPFourPartialSumRat
    rw [Finset.mul_sum]
    have hs := fiveRes_sum (Finset.range (n + 1))
      (fun m => ((5 : ℚ) ^ (2 * r)) * ((16 : ℚ) ^ (n - m) * nullBBPFourRat m))
      (fun _ => 0)
      (fun m hm => by
        have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        simpa using hterm_m_lt ((16 : ℤ) ^ (n - m)) m (by omega))
    simpa using hs
  have hprefix_N :
      FiveRes (((5 : ℚ) ^ (2 * r)) * nullBBPFourPartialSumRat N) 4 := by
    unfold nullBBPFourPartialSumRat
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum, Nat.sub_self, pow_zero, one_mul]
    have hhead :
        FiveRes
          (∑ m ∈ Finset.range N,
            ((5 : ℚ) ^ (2 * r)) * ((16 : ℚ) ^ (N - m) * nullBBPFourRat m)) 0 := by
      simpa using fiveRes_sum (Finset.range N)
        (fun m => ((5 : ℚ) ^ (2 * r)) * ((16 : ℚ) ^ (N - m) * nullBBPFourRat m))
        (fun _ => 0)
        (fun m hm => by simpa using hterm_m_lt ((16 : ℤ) ^ (N - m)) m (Finset.mem_range.mp hm))
    have hnot_top (ℓ c : ℕ) (hℓ2 : 2 ≤ ℓ) (hℓ7 : ℓ ≤ 7) (hc : ¬ 5 ∣ c) :
        ¬ 5 ^ (2 * r) ∣ c * (8 * N + ℓ) := by
      intro hdvd
      have hcop : Nat.Coprime (5 ^ (2 * r)) c :=
        ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hc).pow_left (2 * r)
      have h1 : 5 ^ (2 * r) ∣ 8 * N + ℓ := hcop.dvd_of_dvd_mul_left hdvd
      rcases h1 with ⟨t, ht⟩
      have hq25 : 25 ≤ q := by
        dsimp only [q]
        calc
          25 = 5 ^ 2 := by norm_num
          _ ≤ 5 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 8 * N + ℓ = q * t := ht
      have ht1 : t = 1 := by nlinarith
      subst ht1
      omega
    have htop :
        FiveRes (((5 : ℚ) ^ (2 * r)) * nullBBPFourRat N) 4 := by
      have hexp :
          ((5 : ℚ) ^ (2 * r)) * nullBBPFourRat N =
            (4 : ℚ) +
            (((5 : ℚ) ^ (2 * r)) * (((-4 : ℤ) : ℚ) / ((1 * (8 * N + 2) : ℕ) : ℚ))) +
            (((5 : ℚ) ^ (2 * r)) * (((-2 : ℤ) : ℚ) / ((1 * (8 * N + 3) : ℕ) : ℚ))) +
            (((5 : ℚ) ^ (2 * r)) * (((-4 : ℤ) : ℚ) / ((1 * (8 * N + 4) : ℕ) : ℚ))) +
            (((5 : ℚ) ^ (2 * r)) * (((-1 : ℤ) : ℚ) / ((1 * (8 * N + 5) : ℕ) : ℚ))) +
            (((5 : ℚ) ^ (2 * r)) * (((-1 : ℤ) : ℚ) / ((1 * (8 * N + 6) : ℕ) : ℚ))) +
            (((5 : ℚ) ^ (2 * r)) * (((1 : ℤ) : ℚ) / ((2 * (8 * N + 7) : ℕ) : ℚ))) := by
        unfold nullBBPFourRat
        have hq_cast : (8 * (N : ℚ) + 1) = (5 : ℚ) ^ (2 * r) := by exact_mod_cast hq
        have hq_ne : ((5 : ℚ) ^ (2 * r)) ≠ 0 := by positivity
        rw [hq_cast]
        push_cast
        field_simp
        ring
      rw [hexp]
      have z2 := five_pow_scaled_subterm_zero (2 * r) hM (-4) (1 * (8 * N + 2)) (by omega)
        (hnot_top 2 1 (by omega) (by omega) (by norm_num))
      have z3 := five_pow_scaled_subterm_zero (2 * r) hM (-2) (1 * (8 * N + 3)) (by omega)
        (hnot_top 3 1 (by omega) (by omega) (by norm_num))
      have z4 := five_pow_scaled_subterm_zero (2 * r) hM (-4) (1 * (8 * N + 4)) (by omega)
        (hnot_top 4 1 (by omega) (by omega) (by norm_num))
      have z5 := five_pow_scaled_subterm_zero (2 * r) hM (-1) (1 * (8 * N + 5)) (by omega)
        (hnot_top 5 1 (by omega) (by omega) (by norm_num))
      have z6 := five_pow_scaled_subterm_zero (2 * r) hM (-1) (1 * (8 * N + 6)) (by omega)
        (hnot_top 6 1 (by omega) (by omega) (by norm_num))
      have z7 := five_pow_scaled_subterm_zero (2 * r) hM 1 (2 * (8 * N + 7)) (by omega)
        (hnot_top 7 2 (by omega) (by omega) (by norm_num))
      simpa using fiveRes_add (fiveRes_add (fiveRes_add (fiveRes_add (fiveRes_add
        (fiveRes_add (fiveRes_intCast 4) z2) z3) z4) z5) z6) z7
    simpa using fiveRes_add hhead htop
  unfold fiveAdicShadowMeas
  rw [Finset.mul_sum, Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  have htail :
      FiveRes
        (∑ j ∈ Finset.range k,
          ((5 : ℚ) ^ (2 * r)) *
            ((-1 : ℚ) ^ (j + 1) * (Nat.choose k (j + 1) : ℚ) *
              nullBBPFourPartialSumRat (N - (j + 1)))) 0 := by
    simpa using fiveRes_sum (Finset.range k)
      (fun j =>
        ((5 : ℚ) ^ (2 * r)) *
          ((-1 : ℚ) ^ (j + 1) * (Nat.choose k (j + 1) : ℚ) *
            nullBBPFourPartialSumRat (N - (j + 1))))
      (fun _ => 0)
      (fun j hj => by
        have hj_lt : j < k := Finset.mem_range.mp hj
        have h1 :
            ((5 : ℚ) ^ (2 * r)) *
                ((-1 : ℚ) ^ (j + 1) * (Nat.choose k (j + 1) : ℚ) *
                  nullBBPFourPartialSumRat (N - (j + 1))) =
              (((-1 : ℤ) ^ (j + 1) * (Nat.choose k (j + 1) : ℤ) : ℤ) : ℚ) *
                (((5 : ℚ) ^ (2 * r)) * nullBBPFourPartialSumRat (N - (j + 1))) := by
          push_cast; ring
        rw [h1]
        simpa using fiveRes_mul
          (fiveRes_intCast ((-1 : ℤ) ^ (j + 1) * (Nat.choose k (j + 1) : ℤ)))
          (hprefix_lt (N - (j + 1)) (by omega)))
  simpa using fiveRes_add htail hprefix_N

private lemma fiveRes_mirrorMeas_zero (r k : ℕ) (hr : 1 ≤ r) :
    FiveRes (fiveAdicShadowMeas mirrorBBPPartialSumRat r k) 0 := by
  set q := 5 ^ (2 * r)
  set N := (q - 1) / 8
  have hq : 8 * N + 1 = q := eight_mul_anchor_add_one r
  have hM : 1 ≤ 2 * r := by omega
  have hq25 : 25 ≤ q := by
    dsimp only [q]
    calc
      25 = 5 ^ 2 := by norm_num
      _ ≤ 5 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnot_mir (m ℓ c : ℕ) (hm : m ≤ N) (hℓ2 : 2 ≤ ℓ) (hℓ7 : ℓ ≤ 7) (hc : ¬ 5 ∣ c) :
      ¬ 5 ^ (2 * r) ∣ c * (8 * m + ℓ) := by
    intro hdvd
    have hcop : Nat.Coprime (5 ^ (2 * r)) c :=
      ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hc).pow_left (2 * r)
    have h1 : 5 ^ (2 * r) ∣ 8 * m + ℓ := hcop.dvd_of_dvd_mul_left hdvd
    rcases h1 with ⟨t, ht⟩
    have : 8 * m + ℓ = q * t := ht
    have ht1 : t = 1 := by nlinarith
    subst ht1
    omega
  have hterm (w : ℤ) (m : ℕ) (hm : m ≤ N) :
      FiveRes (((5 : ℚ) ^ (2 * r)) * ((w : ℚ) * mirrorBBPRat m)) 0 := by
    have hexp :
        ((5 : ℚ) ^ (2 * r)) * ((w : ℚ) * mirrorBBPRat m) =
          (((5 : ℚ) ^ (2 * r)) * (((4 * w : ℤ) : ℚ) / ((1 * (8 * m + 2) : ℕ) : ℚ))) +
          (((5 : ℚ) ^ (2 * r)) * (((2 * w : ℤ) : ℚ) / ((1 * (8 * m + 3) : ℕ) : ℚ))) +
          (((5 : ℚ) ^ (2 * r)) * (((2 * w : ℤ) : ℚ) / ((1 * (8 * m + 4) : ℕ) : ℚ))) +
          (((5 : ℚ) ^ (2 * r)) * (((-w : ℤ) : ℚ) / ((2 * (8 * m + 7) : ℕ) : ℚ))) := by
      unfold mirrorBBPRat
      push_cast; ring
    rw [hexp]
    have z2 := five_pow_scaled_subterm_zero (2 * r) hM (4 * w) (1 * (8 * m + 2)) (by omega)
      (hnot_mir m 2 1 hm (by omega) (by omega) (by norm_num))
    have z3 := five_pow_scaled_subterm_zero (2 * r) hM (2 * w) (1 * (8 * m + 3)) (by omega)
      (hnot_mir m 3 1 hm (by omega) (by omega) (by norm_num))
    have z4 := five_pow_scaled_subterm_zero (2 * r) hM (2 * w) (1 * (8 * m + 4)) (by omega)
      (hnot_mir m 4 1 hm (by omega) (by omega) (by norm_num))
    have z7 := five_pow_scaled_subterm_zero (2 * r) hM (-w) (2 * (8 * m + 7)) (by omega)
      (hnot_mir m 7 2 hm (by omega) (by omega) (by norm_num))
    simpa using fiveRes_add (fiveRes_add (fiveRes_add z2 z3) z4) z7
  have hprefix (n : ℕ) (hn : n ≤ N) :
      FiveRes (((5 : ℚ) ^ (2 * r)) * mirrorBBPPartialSumRat n) 0 := by
    unfold mirrorBBPPartialSumRat
    rw [Finset.mul_sum]
    simpa using fiveRes_sum (Finset.range (n + 1))
      (fun m => ((5 : ℚ) ^ (2 * r)) * ((16 : ℚ) ^ (n - m) * mirrorBBPRat m))
      (fun _ => 0)
      (fun m hm => by
        have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        simpa using hterm ((16 : ℤ) ^ (n - m)) m (le_trans hm_le hn))
  unfold fiveAdicShadowMeas
  rw [Finset.mul_sum]
  simpa using fiveRes_sum (Finset.range (k + 1))
    (fun j =>
      ((5 : ℚ) ^ (2 * r)) *
        ((-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * mirrorBBPPartialSumRat (N - j)))
    (fun _ => 0)
    (fun j _ => by
      have h1 :
          ((5 : ℚ) ^ (2 * r)) *
              ((-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * mirrorBBPPartialSumRat (N - j)) =
            (((-1 : ℤ) ^ j * (Nat.choose k j : ℤ) : ℤ) : ℚ) *
              (((5 : ℚ) ^ (2 * r)) * mirrorBBPPartialSumRat (N - j)) := by
        push_cast; ring
      rw [h1]
      simpa using fiveRes_mul
        (fiveRes_intCast ((-1 : ℤ) ^ j * (Nat.choose k j : ℤ)))
        (hprefix (N - j) (Nat.sub_le N j)))

private lemma choose_mul_five_pow_zmod5 (c a j : ℕ) :
    (Nat.choose (c * 5 ^ a) j : ZMod 5) =
      if 5 ^ a ∣ j then (Nat.choose c (j / 5 ^ a) : ZMod 5) else 0 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hluc :=
    Choose.choose_modEq_choose_mul_prod_range_choose (p := 5) (n := c * 5 ^ a) (k := j) a
  have hzmod :
      (Nat.choose (c * 5 ^ a) j : ZMod 5) =
        ((Nat.choose (c * 5 ^ a / 5 ^ a) (j / 5 ^ a) : ℤ) : ZMod 5) *
          ∏ i ∈ Finset.range a,
            ((Nat.choose (c * 5 ^ a / 5 ^ i % 5) (j / 5 ^ i % 5) : ℤ) : ZMod 5) := by
    have h1 := (ZMod.intCast_eq_intCast_iff _ _ 5).mpr hluc
    simpa only [Int.cast_mul, Int.cast_prod, Int.cast_natCast, Nat.cast_prod] using h1
  have hdiv_ca : c * 5 ^ a / 5 ^ a = c :=
    Nat.mul_div_cancel c (by positivity)
  rw [hdiv_ca] at hzmod
  have hdigit_zero (i : ℕ) (hi : i < a) : c * 5 ^ a / 5 ^ i % 5 = 0 := by
    have ha_eq : a = (a - i - 1) + 1 + i := by omega
    rw [ha_eq, pow_add, ← mul_assoc, Nat.mul_div_cancel _ (by positivity), pow_succ, ← mul_assoc,
      Nat.mul_mod_left]
  by_cases hdvd : 5 ^ a ∣ j
  · simp only [hdvd, ↓reduceIte]
    rw [hzmod]
    rcases hdvd with ⟨t, rfl⟩
    have hprod_one :
        (∏ i ∈ Finset.range a,
          ((Nat.choose (c * 5 ^ a / 5 ^ i % 5) (5 ^ a * t / 5 ^ i % 5) : ℤ) : ZMod 5)) = 1 := by
      refine Finset.prod_eq_one ?_
      intro i hi
      have hi_lt : i < a := Finset.mem_range.mp hi
      rw [hdigit_zero i hi_lt]
      have hj_zero : 5 ^ a * t / 5 ^ i % 5 = 0 := by
        have ha_eq : a = (a - i - 1) + 1 + i := by omega
        rw [ha_eq, pow_add, mul_right_comm, Nat.mul_div_cancel _ (by positivity), pow_succ,
          mul_right_comm _ 5 t, Nat.mul_mod_left]
      rw [hj_zero]
      simp
    rw [hprod_one, mul_one, Int.cast_natCast]
  · simp only [hdvd, ↓reduceIte]
    rw [hzmod]
    have hex_i : ∃ i < a, j / 5 ^ i % 5 ≠ 0 := by
      by_contra hall
      push Not at hall
      have hdiv_all : ∀ i ≤ a, 5 ^ i ∣ j := by
        intro i
        induction i with
        | zero => intro _; simp
        | succ i ih =>
          intro hi_le
          rcases ih (by omega) with ⟨q, hq⟩
          have hmod0 : j / 5 ^ i % 5 = 0 := hall i (by omega)
          have hq_eq : j / 5 ^ i = q := by
            rw [hq, Nat.mul_div_cancel_left q (by positivity)]
          rw [hq_eq] at hmod0
          rcases Nat.dvd_of_mod_eq_zero hmod0 with ⟨u, hu⟩
          refine ⟨u, ?_⟩
          rw [hq, hu, pow_succ]
          ring
      exact hdvd (hdiv_all a le_rfl)
    rcases hex_i with ⟨i₀, hi₀_lt, hi₀_ne⟩
    have hprod_zero :
        (∏ i ∈ Finset.range a,
          ((Nat.choose (c * 5 ^ a / 5 ^ i % 5) (j / 5 ^ i % 5) : ℤ) : ZMod 5)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hi₀_lt) ?_
      rw [hdigit_zero i₀ hi₀_lt, Nat.choose_eq_zero_of_lt (by omega : 0 < j / 5 ^ i₀ % 5)]
      simp
    rw [hprod_zero, mul_zero]

private lemma alt_choose_sum_mul_five_pow_zmod5 (c a J : ℕ) :
    (∑ j ∈ Finset.range (J + 1),
      (-1 : ZMod 5) ^ j * (Nat.choose (c * 5 ^ a) j : ZMod 5)) =
      ∑ t ∈ Finset.range (J / 5 ^ a + 1),
        (-1 : ZMod 5) ^ t * (Nat.choose c t : ZMod 5) := by
  have hrew :
      (∑ j ∈ Finset.range (J + 1),
        (-1 : ZMod 5) ^ j * (Nat.choose (c * 5 ^ a) j : ZMod 5)) =
      ∑ j ∈ (Finset.range (J + 1)).filter (fun j => 5 ^ a ∣ j),
        (-1 : ZMod 5) ^ j * (Nat.choose c (j / 5 ^ a) : ZMod 5) := by
    simp_rw [choose_mul_five_pow_zmod5, mul_ite, mul_zero, Finset.sum_filter]
  rw [hrew]
  symm
  have hp_pos : 0 < 5 ^ a := by positivity
  refine Finset.sum_nbij (fun t => t * 5 ^ a) ?_ ?_ ?_ ?_
  · intro t ht
    have ht_le : t ≤ J / 5 ^ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hmul_le : t * 5 ^ a ≤ J :=
      le_trans (Nat.mul_le_mul_right (5 ^ a) ht_le) (Nat.div_mul_le_self J (5 ^ a))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨t, mul_comm _ _⟩⟩
  · intro t1 _ t2 _ hEq
    exact Nat.eq_of_mul_eq_mul_right hp_pos hEq
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hj_rng, ⟨t, rfl⟩⟩
    have hle : 5 ^ a * t ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_rng)
    have ht_le : t ≤ J / 5 ^ a := (Nat.le_div_iff_mul_le hp_pos).mpr (by rw [mul_comm]; exact hle)
    exact ⟨t, Finset.mem_range.mpr (by omega), mul_comm t (5 ^ a)⟩
  · intro t _
    rw [Nat.mul_div_cancel t hp_pos]
    have hodd : Odd (5 ^ a) := Odd.pow (by decide)
    have hsign : (-1 : ZMod 5) ^ (t * 5 ^ a) = (-1 : ZMod 5) ^ t := by
      rw [mul_comm, pow_mul, hodd.neg_one_pow]
    rw [hsign]

private lemma alt_choose_complete_zero (k : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ Finset.range (k + 1), (-1 : ZMod 5) ^ j * (Nat.choose k j : ZMod 5)) = 0 := by
  have h := (add_pow (-1 : ZMod 5) (1 : ZMod 5) k).symm
  rw [neg_add_cancel, zero_pow (by omega)] at h
  simpa only [one_pow, mul_one] using h

private lemma alt_choose_partial_eq (c M : ℕ) (hc : 1 ≤ c) :
    (∑ t ∈ Finset.range (M + 1), (-1 : ZMod 5) ^ t * (Nat.choose c t : ZMod 5)) =
      (-1 : ZMod 5) ^ M * (Nat.choose (c - 1) M : ZMod 5) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0) with ⟨m, rfl⟩
  have hsub : m.succ - 1 = m := rfl
  rw [hsub]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ m M, Nat.cast_add, pow_succ]
    ring

private lemma fiveRes_mirrorRat_scaled (r m : ℕ) (hr : 2 ≤ r)
    (hm : m ≤ (5 ^ (2 * r) - 1) / 8) :
    let d1 := 5 ^ (2 * r - 1)
    let m2 := (2 * d1 - 2) / 8
    let m3 := (3 * d1 - 7) / 8
    let m4 := (4 * d1 - 4) / 8
    FiveRes ((5 : ℚ) ^ (2 * r - 1) * mirrorBBPRat m)
      ((if m = m2 then (2 : ZMod 5) else 0) +
        (if m = m3 then -(6 : ZMod 5)⁻¹ else 0) +
        (if m = m4 then (2 : ZMod 5)⁻¹ else 0)) := by
  intro d1 m2 m3 m4
  set q := 5 ^ (2 * r)
  set N := (q - 1) / 8
  have hq : 8 * N + 1 = q := eight_mul_anchor_add_one r
  have hv_pos : 1 ≤ 5 ^ (2 * r - 4) := Nat.one_le_pow _ _ (by norm_num)
  have hd1_eq : d1 = 125 * 5 ^ (2 * r - 4) := by
    dsimp only [d1]
    rw [show 2 * r - 1 = 3 + (2 * r - 4) by omega, pow_add]; norm_num
  have hq_d1 : q = 5 * d1 := by
    dsimp only [q, d1]
    conv_lhs => rw [show 2 * r = (2 * r - 1) + 1 by omega, pow_succ]
    ring
  have hd1_mod8 : d1 % 8 = 5 := by
    have hv_mod8 : 5 ^ (2 * r - 4) % 8 = 1 := by
      rw [show 2 * r - 4 = 2 * (r - 2) by omega, pow_mul]
      norm_num
      induction (r - 2) with
      | zero => rfl
      | succ t ih => rw [pow_succ, Nat.mul_mod, ih]
    rw [hd1_eq, Nat.mul_mod, hv_mod8]
  have hm2_eq : 8 * m2 + 2 = 2 * d1 := by dsimp only [m2]; omega
  have hm3_eq : 8 * m3 + 7 = 3 * d1 := by dsimp only [m3]; omega
  have hm4_eq : 8 * m4 + 4 = 4 * d1 := by dsimp only [m4]; omega
  have hM1 : 1 ≤ 2 * r - 1 := by omega
  have hexp :
      (5 : ℚ) ^ (2 * r - 1) * mirrorBBPRat m =
        (((5 : ℚ) ^ (2 * r - 1)) * (((4 : ℤ) : ℚ) / ((8 * m + 2 : ℕ) : ℚ))) +
        (((5 : ℚ) ^ (2 * r - 1)) * (((2 : ℤ) : ℚ) / ((8 * m + 3 : ℕ) : ℚ))) +
        (((5 : ℚ) ^ (2 * r - 1)) * (((2 : ℤ) : ℚ) / ((8 * m + 4 : ℕ) : ℚ))) +
        (((5 : ℚ) ^ (2 * r - 1)) * (((-1 : ℤ) : ℚ) / ((2 * (8 * m + 7) : ℕ) : ℚ))) := by
    unfold mirrorBBPRat; push_cast; ring
  rw [hexp]
  have hd1_ne : ((5 : ℚ) ^ (2 * r - 1)) ≠ 0 := by positivity
  -- Subterm `8m + 2`: divisible by `d1` iff `m = m2`
  have hr2 :
      FiveRes (((5 : ℚ) ^ (2 * r - 1)) * (((4 : ℤ) : ℚ) / ((8 * m + 2 : ℕ) : ℚ)))
        (if m = m2 then (2 : ZMod 5) else 0) := by
    by_cases hm2 : m = m2
    · simp only [hm2, ↓reduceIte]
      have hden_cast : ((8 * m2 + 2 : ℕ) : ℚ) = 2 * (5 : ℚ) ^ (2 * r - 1) := by
        rw [hm2_eq]; dsimp only [d1]; push_cast; ring
      have hval :
          ((5 : ℚ) ^ (2 * r - 1)) * (((4 : ℤ) : ℚ) / ((8 * m2 + 2 : ℕ) : ℚ)) = ((2 : ℤ) : ℚ) := by
        rw [hden_cast]; push_cast; field_simp; norm_num
      rw [hval]
      exact fiveRes_intCast 2
    · simp only [hm2, ↓reduceIte]
      refine five_pow_scaled_subterm_zero (2 * r - 1) hM1 4 (8 * m + 2) (by omega) ?_
      rintro ⟨t, ht⟩
      have hdt : 8 * m + 2 = d1 * t := ht
      have ht_le : t ≤ 5 := by nlinarith
      have ht_pos : 1 ≤ t := by nlinarith
      have ht_mod : (5 * t) % 8 = 2 := by
        have h1 : (d1 * t) % 8 = 2 := by rw [← hdt]; omega
        rw [Nat.mul_mod, hd1_mod8] at h1
        omega
      have ht2 : t = 2 := by interval_cases t <;> omega
      subst ht2
      exact hm2 (by omega)
  -- Subterm `8m + 3`: never divisible by `d1` for `m ≤ N`
  have hr3 :
      FiveRes (((5 : ℚ) ^ (2 * r - 1)) * (((2 : ℤ) : ℚ) / ((8 * m + 3 : ℕ) : ℚ))) 0 := by
    refine five_pow_scaled_subterm_zero (2 * r - 1) hM1 2 (8 * m + 3) (by omega) ?_
    rintro ⟨t, ht⟩
    have hdt : 8 * m + 3 = d1 * t := ht
    have ht_le : t ≤ 5 := by nlinarith
    have ht_pos : 1 ≤ t := by nlinarith
    have ht_mod : (5 * t) % 8 = 3 := by
      have h1 : (d1 * t) % 8 = 3 := by rw [← hdt]; omega
      rw [Nat.mul_mod, hd1_mod8] at h1
      omega
    interval_cases t <;> omega
  -- Subterm `8m + 4`: divisible by `d1` iff `m = m4`
  have hr4 :
      FiveRes (((5 : ℚ) ^ (2 * r - 1)) * (((2 : ℤ) : ℚ) / ((8 * m + 4 : ℕ) : ℚ)))
        (if m = m4 then (2 : ZMod 5)⁻¹ else 0) := by
    by_cases hm4 : m = m4
    · simp only [hm4, ↓reduceIte]
      have hden_cast : ((8 * m4 + 4 : ℕ) : ℚ) = 4 * (5 : ℚ) ^ (2 * r - 1) := by
        rw [hm4_eq]; dsimp only [d1]; push_cast; ring
      have hval :
          ((5 : ℚ) ^ (2 * r - 1)) * (((2 : ℤ) : ℚ) / ((8 * m4 + 4 : ℕ) : ℚ)) =
            ((1 : ℤ) : ℚ) / ((2 : ℕ) : ℚ) := by
        rw [hden_cast]; push_cast; field_simp; norm_num
      rw [hval]
      simpa using fiveRes_of_divInt 1 2 (by norm_num)
    · simp only [hm4, ↓reduceIte]
      refine five_pow_scaled_subterm_zero (2 * r - 1) hM1 2 (8 * m + 4) (by omega) ?_
      rintro ⟨t, ht⟩
      have hdt : 8 * m + 4 = d1 * t := ht
      have ht_le : t ≤ 5 := by nlinarith
      have ht_pos : 1 ≤ t := by nlinarith
      have ht_mod : (5 * t) % 8 = 4 := by
        have h1 : (d1 * t) % 8 = 4 := by rw [← hdt]; omega
        rw [Nat.mul_mod, hd1_mod8] at h1
        omega
      have ht4 : t = 4 := by interval_cases t <;> omega
      subst ht4
      exact hm4 (by omega)
  -- Subterm `2 * (8m + 7)`: divisible by `d1` iff `m = m3`
  have hr7 :
      FiveRes (((5 : ℚ) ^ (2 * r - 1)) * (((-1 : ℤ) : ℚ) / ((2 * (8 * m + 7) : ℕ) : ℚ)))
        (if m = m3 then -(6 : ZMod 5)⁻¹ else 0) := by
    by_cases hm3 : m = m3
    · simp only [hm3, ↓reduceIte]
      have hden_cast : ((2 * (8 * m3 + 7) : ℕ) : ℚ) = 6 * (5 : ℚ) ^ (2 * r - 1) := by
        rw [hm3_eq]; dsimp only [d1]; push_cast; ring
      have hval :
          ((5 : ℚ) ^ (2 * r - 1)) * (((-1 : ℤ) : ℚ) / ((2 * (8 * m3 + 7) : ℕ) : ℚ)) =
            ((-1 : ℤ) : ℚ) / ((6 : ℕ) : ℚ) := by
        rw [hden_cast]; push_cast; field_simp
      rw [hval]
      simpa using fiveRes_of_divInt (-1) 6 (by norm_num)
    · simp only [hm3, ↓reduceIte]
      refine five_pow_scaled_subterm_zero (2 * r - 1) hM1 (-1) (2 * (8 * m + 7)) (by omega) ?_
      intro hdvd
      have hcop : Nat.Coprime (5 ^ (2 * r - 1)) 2 :=
        ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by norm_num)).pow_left (2 * r - 1)
      rcases hcop.dvd_of_dvd_mul_left hdvd with ⟨t, ht⟩
      have hdt : 8 * m + 7 = d1 * t := ht
      have ht_le : t ≤ 5 := by nlinarith
      have ht_pos : 1 ≤ t := by nlinarith
      have ht_mod : (5 * t) % 8 = 7 := by
        have h1 : (d1 * t) % 8 = 7 := by rw [← hdt]; omega
        rw [Nat.mul_mod, hd1_mod8] at h1
        omega
      have ht3 : t = 3 := by interval_cases t <;> omega
      subst ht3
      exact hm3 (by omega)
  have htot := fiveRes_add (fiveRes_add (fiveRes_add hr2 hr3) hr4) hr7
  convert htot using 1
  ring

private lemma fiveRes_mirrorMeas_div_five (r c : ℕ) (hr : 2 ≤ r) (hc34 : 34 ≤ c) (hc35 : c ≤ 35) :
    let v := 5 ^ (2 * r - 4)
    let k := c * v
    let d1 := 5 ^ (2 * r - 1)
    let J3 := (2 * d1 + 6) / 8
    let J4 := (d1 + 3) / 8
    FiveRes (fiveAdicShadowMeas mirrorBBPPartialSumRat r k / 5)
      ((-(6 : ZMod 5)⁻¹) *
          (∑ t ∈ Finset.range (J3 / v + 1), (-1 : ZMod 5) ^ t * (Nat.choose c t : ZMod 5)) +
        (2 : ZMod 5)⁻¹ *
          (∑ t ∈ Finset.range (J4 / v + 1), (-1 : ZMod 5) ^ t * (Nat.choose c t : ZMod 5))) := by
  intro v k d1 J3 J4
  set q := 5 ^ (2 * r)
  set N := (q - 1) / 8
  have hq : 8 * N + 1 = q := eight_mul_anchor_add_one r
  have hv_pos : 1 ≤ v := Nat.one_le_pow _ _ (by norm_num)
  have hd1_eq : d1 = 125 * v := by
    dsimp only [d1, v]
    rw [show 2 * r - 1 = 3 + (2 * r - 4) by omega, pow_add]; norm_num
  have hq_d1 : q = 5 * d1 := by
    dsimp only [q, d1]
    conv_lhs => rw [show 2 * r = (2 * r - 1) + 1 by omega, pow_succ]
    ring
  have hd1_mod8 : d1 % 8 = 5 := by
    have hv_mod8 : v % 8 = 1 := by
      dsimp only [v]
      rw [show 2 * r - 4 = 2 * (r - 2) by omega, pow_mul]
      norm_num
      induction (r - 2) with
      | zero => rfl
      | succ t ih => rw [pow_succ, Nat.mul_mod, ih]
    rw [hd1_eq, Nat.mul_mod, hv_mod8]
  let m2 := (2 * d1 - 2) / 8
  let m3 := (3 * d1 - 7) / 8
  let m4 := (4 * d1 - 4) / 8
  have hm2_eq : 8 * m2 + 2 = 2 * d1 := by dsimp only [m2]; omega
  have hm3_eq : 8 * m3 + 7 = 3 * d1 := by dsimp only [m3]; omega
  have hm4_eq : 8 * m4 + 4 = 4 * d1 := by dsimp only [m4]; omega
  have hJ3_eq : N - m3 = J3 := by dsimp only [J3]; omega
  have hJ4_eq : N - m4 = J4 := by dsimp only [J4]; omega
  have hk_le_Nm2 : k ≤ N - m2 := by
    have : k ≤ 35 * v := Nat.mul_le_mul_right v hc35
    omega
  -- Swap `j` and `m` in `(fiveAdicShadowMeas mirrorBBPPartialSumRat r k) / 5`
  have hswap :
      fiveAdicShadowMeas mirrorBBPPartialSumRat r k / 5 =
        ∑ m ∈ Finset.range (N + 1),
          ((5 : ℚ) ^ (2 * r - 1) * mirrorBBPRat m) *
            ∑ j ∈ Finset.range (min k (N - m) + 1),
              (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * (16 : ℚ) ^ (N - j - m) := by
    unfold fiveAdicShadowMeas mirrorBBPPartialSumRat
    have hq_div5 : (5 : ℚ) ^ (2 * r) / 5 = (5 : ℚ) ^ (2 * r - 1) := by
      conv_lhs => rw [show 2 * r = (2 * r - 1) + 1 by omega, pow_succ]
      ring
    calc
      ((5 : ℚ) ^ (2 * r) *
          ∑ j ∈ Finset.range (k + 1),
            (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) *
              ∑ m ∈ Finset.range (N - j + 1), (16 : ℚ) ^ (N - j - m) * mirrorBBPRat m) / 5
        = ((5 : ℚ) ^ (2 * r) / 5) *
            ∑ j ∈ Finset.range (k + 1),
              ∑ m ∈ Finset.range (N + 1),
                if m ≤ N - j then
                  (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) *
                    ((16 : ℚ) ^ (N - j - m) * mirrorBBPRat m)
                else 0 := by
            rw [mul_div_right_comm]
            congr 1
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [Finset.mul_sum]
            have hsub_rng :
                Finset.range (N - j + 1) =
                  (Finset.range (N + 1)).filter (fun m => m ≤ N - j) := by
              ext m
              simp only [Finset.mem_range, Finset.mem_filter]
              omega
            rw [← Finset.sum_filter, ← hsub_rng]
      _ = (5 : ℚ) ^ (2 * r - 1) *
            ∑ m ∈ Finset.range (N + 1),
              ∑ j ∈ Finset.range (k + 1),
                if m ≤ N - j then
                  (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) *
                    ((16 : ℚ) ^ (N - j - m) * mirrorBBPRat m)
                else 0 := by
            rw [hq_div5, Finset.sum_comm]
      _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro m hm
            have hm_le_N : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            have hrng_j :
                (Finset.range (k + 1)).filter (fun j => m ≤ N - j) =
                  Finset.range (min k (N - m) + 1) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_range]
              omega
            rw [← Finset.sum_filter, hrng_j, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro j _; ring
  -- Combine with the `j`-sum (noting `(16 : ZMod 5) = 1`)
  have hjsum_res (m : ℕ) :
      FiveRes
        (∑ j ∈ Finset.range (min k (N - m) + 1),
          (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * (16 : ℚ) ^ (N - j - m))
        (∑ j ∈ Finset.range (min k (N - m) + 1),
          (-1 : ZMod 5) ^ j * (Nat.choose k j : ZMod 5)) := by
    refine fiveRes_sum _ _ _ ?_
    intro j _
    have hcast :
        (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * (16 : ℚ) ^ (N - j - m) =
          (((-1 : ℤ) ^ j * (Nat.choose k j : ℤ) * (16 : ℤ) ^ (N - j - m) : ℤ) : ℚ) := by
      push_cast; rfl
    rw [hcast]
    have h := fiveRes_intCast ((-1 : ℤ) ^ j * (Nat.choose k j : ℤ) * (16 : ℤ) ^ (N - j - m))
    convert h using 1
    push_cast
    have h16 : (16 : ZMod 5) = 1 := by decide
    rw [h16, one_pow, mul_one]
  rw [hswap]
  have hfull :=
    fiveRes_sum (Finset.range (N + 1))
      (fun m =>
        ((5 : ℚ) ^ (2 * r - 1) * mirrorBBPRat m) *
          ∑ j ∈ Finset.range (min k (N - m) + 1),
            (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * (16 : ℚ) ^ (N - j - m))
      (fun m =>
        ((if m = m2 then (2 : ZMod 5) else 0) +
          (if m = m3 then -(6 : ZMod 5)⁻¹ else 0) +
          (if m = m4 then (2 : ZMod 5)⁻¹ else 0)) *
          ∑ j ∈ Finset.range (min k (N - m) + 1),
            (-1 : ZMod 5) ^ j * (Nat.choose k j : ZMod 5))
      (fun m hm => fiveRes_mul
        (fiveRes_mirrorRat_scaled r m hr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
        (hjsum_res m))
  convert hfull using 1
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  have hm2_mem : m2 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have hm3_mem : m3 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have hm4_mem : m4 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_ite_eq' (Finset.range (N + 1)) m2,
    Finset.sum_ite_eq' (Finset.range (N + 1)) m3,
    Finset.sum_ite_eq' (Finset.range (N + 1)) m4]
  simp only [hm2_mem, hm3_mem, hm4_mem, ↓reduceIte]
  have hmin2 : min k (N - m2) = k := Nat.min_eq_left hk_le_Nm2
  have hk_pos : 1 ≤ k := by dsimp only [k]; nlinarith
  rw [hmin2, alt_choose_complete_zero k hk_pos, mul_zero, zero_add]
  have hmin3 : min k J3 = J3 := by
    refine Nat.min_eq_right ?_
    have : 34 * v ≤ k := Nat.mul_le_mul_right v hc34
    dsimp only [J3]
    omega
  have hmin4 : min k J4 = J4 := by
    refine Nat.min_eq_right ?_
    have : 34 * v ≤ k := Nat.mul_le_mul_right v hc34
    dsimp only [J4]
    omega
  rw [hJ3_eq, hmin3, hJ4_eq, hmin4,
    alt_choose_sum_mul_five_pow_zmod5 c (2 * r - 4) J3,
    alt_choose_sum_mul_five_pow_zmod5 c (2 * r - 4) J4]

/-- **Exact `5`-adic valuation `v_5(Δ_r) = 1` of the two-order accelerated-shadow determinant:**
for every anchor `r ≥ 2`, the determinant of `fiveAdicShadowMeas` on
`(nullBBPFourPartialSumRat, mirrorBBPPartialSumRat)` across `(bbpTwoOrderLow r, bbpTwoOrderHigh r)`
is `5`-integral, divisible by `5`, and not divisible by `25`. -/
theorem not_five_dvd_twoOrderDet_div_five (r : ℕ) (hr : 2 ≤ r) :
    let Δ :=
      fiveAdicShadowMeas nullBBPFourPartialSumRat r (bbpTwoOrderLow r) *
          fiveAdicShadowMeas mirrorBBPPartialSumRat r (bbpTwoOrderHigh r) -
        fiveAdicShadowMeas nullBBPFourPartialSumRat r (bbpTwoOrderHigh r) *
          fiveAdicShadowMeas mirrorBBPPartialSumRat r (bbpTwoOrderLow r)
    ¬ 5 ∣ Δ.den ∧ (5 : ℤ) ∣ Δ.num ∧ ¬ (25 : ℤ) ∣ Δ.num := by
  intro Δ
  have hwb := bbpTwoOrder_window_bounds r hr
  have hk_lo : bbpTwoOrderLow r ≤ (5 ^ (2 * r) - 1) / 8 := by omega
  have hk_hi : bbpTwoOrderHigh r ≤ (5 ^ (2 * r) - 1) / 8 := by omega
  have hC_lo := fiveRes_nullBBPMeas_four r (bbpTwoOrderLow r) (by omega) hk_lo
  have hC_hi := fiveRes_nullBBPMeas_four r (bbpTwoOrderHigh r) (by omega) hk_hi
  have hD_lo := fiveRes_mirrorMeas_div_five r 34 hr le_rfl (by omega)
  have hD_hi := fiveRes_mirrorMeas_div_five r 35 hr (by omega) le_rfl
  set v := 5 ^ (2 * r - 4)
  set d1 := 5 ^ (2 * r - 1)
  set J3 := (2 * d1 + 6) / 8
  set J4 := (d1 + 3) / 8
  change FiveRes (fiveAdicShadowMeas mirrorBBPPartialSumRat r (bbpTwoOrderLow r) / 5)
    ((-(6 : ZMod 5)⁻¹) *
        (∑ t ∈ Finset.range (J3 / v + 1), (-1 : ZMod 5) ^ t * (Nat.choose 34 t : ZMod 5)) +
      (2 : ZMod 5)⁻¹ *
        (∑ t ∈ Finset.range (J4 / v + 1), (-1 : ZMod 5) ^ t * (Nat.choose 34 t : ZMod 5))) at hD_lo
  change FiveRes (fiveAdicShadowMeas mirrorBBPPartialSumRat r (bbpTwoOrderHigh r) / 5)
    ((-(6 : ZMod 5)⁻¹) *
        (∑ t ∈ Finset.range (J3 / v + 1), (-1 : ZMod 5) ^ t * (Nat.choose 35 t : ZMod 5)) +
      (2 : ZMod 5)⁻¹ *
        (∑ t ∈ Finset.range (J4 / v + 1), (-1 : ZMod 5) ^ t * (Nat.choose 35 t : ZMod 5))) at hD_hi
  have hd1_eq : d1 = 125 * v := by
    dsimp only [d1, v]
    have : 2 * r - 1 = 3 + (2 * r - 4) := by omega
    rw [this, pow_add]; norm_num
  have hdiv_eq :
      Δ / 5 =
        fiveAdicShadowMeas nullBBPFourPartialSumRat r (bbpTwoOrderLow r) *
            (fiveAdicShadowMeas mirrorBBPPartialSumRat r (bbpTwoOrderHigh r) / 5) -
          fiveAdicShadowMeas nullBBPFourPartialSumRat r (bbpTwoOrderHigh r) *
            (fiveAdicShadowMeas mirrorBBPPartialSumRat r (bbpTwoOrderLow r) / 5) := by
    dsimp only [Δ]; ring
  -- Evaluate `(J3 / v, J4 / v)` at `r = 2` (`(32, 16)`) vs. `r ≥ 3` (`(31, 15)`)
  have h6inv : (6 : ZMod 5)⁻¹ = 1 := by
    have hu : IsUnit (6 : ZMod 5) := ⟨⟨1, 1, by decide, by decide⟩, by decide⟩
    have hm := ZMod.mul_inv_of_unit (6 : ZMod 5) hu
    have h61 : (6 : ZMod 5) = 1 := by decide
    rw [h61, one_mul] at hm
    exact hm
  have h2inv : (2 : ZMod 5)⁻¹ = 3 := by
    have hu : IsUnit (2 : ZMod 5) := ⟨⟨2, 3, by decide, by decide⟩, by decide⟩
    have hm := ZMod.mul_inv_of_unit (2 : ZMod 5) hu
    calc
      (2 : ZMod 5)⁻¹ = (3 * 2 : ZMod 5) * (2 : ZMod 5)⁻¹ := by
        have : (3 * 2 : ZMod 5) = 1 := by decide
        rw [this, one_mul]
      _ = 3 * ((2 : ZMod 5) * (2 : ZMod 5)⁻¹) := by ring
      _ = 3 := by rw [hm, mul_one]
  have hdet_res :
      ∃ c_det : ZMod 5, c_det ≠ 0 ∧ FiveRes (Δ / 5) c_det := by
    by_cases hr2 : r = 2
    · subst hr2
      have hJ3 : J3 / v = 32 := by dsimp only [J3, d1, v]; norm_num
      have hJ4 : J4 / v = 16 := by dsimp only [J4, d1, v]; norm_num
      rw [hJ3, hJ4, alt_choose_partial_eq 34 32 (by omega),
        alt_choose_partial_eq 34 16 (by omega)] at hD_lo
      rw [hJ3, hJ4, alt_choose_partial_eq 35 32 (by omega),
        alt_choose_partial_eq 35 16 (by omega)] at hD_hi
      let c_r2 : ZMod 5 :=
        (4 : ZMod 5) *
            ((-(6 : ZMod 5)⁻¹) * ((-1 : ZMod 5) ^ 32 * (Nat.choose (35 - 1) 32 : ZMod 5)) +
              (2 : ZMod 5)⁻¹ * ((-1 : ZMod 5) ^ 16 * (Nat.choose (35 - 1) 16 : ZMod 5))) -
          (4 : ZMod 5) *
            ((-(6 : ZMod 5)⁻¹) * ((-1 : ZMod 5) ^ 32 * (Nat.choose (34 - 1) 32 : ZMod 5)) +
              (2 : ZMod 5)⁻¹ * ((-1 : ZMod 5) ^ 16 * (Nat.choose (34 - 1) 16 : ZMod 5)))
      have hc_ne : c_r2 ≠ 0 := by
        dsimp only [c_r2]
        rw [h6inv, h2inv]
        decide
      refine ⟨c_r2, hc_ne, ?_⟩
      rw [hdiv_eq]
      exact fiveRes_sub (fiveRes_mul hC_lo hD_hi) (fiveRes_mul hC_hi hD_lo)
    · have hr3 : 3 ≤ r := by omega
      have hv_ge25 : 25 ≤ v := by
        dsimp only [v]
        calc
          25 = 5 ^ 2 := by norm_num
          _ ≤ 5 ^ (2 * r - 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hJ3 : J3 / v = 31 := by
        have hlo : 31 * v ≤ J3 := by dsimp only [J3]; omega
        have hhi : J3 < 32 * v := by dsimp only [J3]; omega
        exact Nat.div_eq_of_lt_le hlo hhi
      have hJ4 : J4 / v = 15 := by
        have hlo : 15 * v ≤ J4 := by dsimp only [J4]; omega
        have hhi : J4 < 16 * v := by dsimp only [J4]; omega
        exact Nat.div_eq_of_lt_le hlo hhi
      rw [hJ3, hJ4, alt_choose_partial_eq 34 31 (by omega),
        alt_choose_partial_eq 34 15 (by omega)] at hD_lo
      rw [hJ3, hJ4, alt_choose_partial_eq 35 31 (by omega),
        alt_choose_partial_eq 35 15 (by omega)] at hD_hi
      let c_r3 : ZMod 5 :=
        (4 : ZMod 5) *
            ((-(6 : ZMod 5)⁻¹) * ((-1 : ZMod 5) ^ 31 * (Nat.choose (35 - 1) 31 : ZMod 5)) +
              (2 : ZMod 5)⁻¹ * ((-1 : ZMod 5) ^ 15 * (Nat.choose (35 - 1) 15 : ZMod 5))) -
          (4 : ZMod 5) *
            ((-(6 : ZMod 5)⁻¹) * ((-1 : ZMod 5) ^ 31 * (Nat.choose (34 - 1) 31 : ZMod 5)) +
              (2 : ZMod 5)⁻¹ * ((-1 : ZMod 5) ^ 15 * (Nat.choose (34 - 1) 15 : ZMod 5)))
      have hc_ne : c_r3 ≠ 0 := by
        dsimp only [c_r3]
        rw [h6inv, h2inv]
        decide
      refine ⟨c_r3, hc_ne, ?_⟩
      rw [hdiv_eq]
      exact fiveRes_sub (fiveRes_mul hC_lo hD_hi) (fiveRes_mul hC_hi hD_lo)
  rcases hdet_res with ⟨c_det, hc_ne, hc_res⟩
  obtain ⟨hden_div5, hnum_div5⟩ := fiveRes_ne_zero hc_res hc_ne
  -- Also `FiveRes Δ 0` gives `¬ 5 ∣ Δ.den` and `5 ∣ Δ.num`
  have hD_lo0 := fiveRes_mirrorMeas_zero r (bbpTwoOrderLow r) (by omega)
  have hD_hi0 := fiveRes_mirrorMeas_zero r (bbpTwoOrderHigh r) (by omega)
  have hΔ0 : FiveRes Δ 0 := by
    dsimp only [Δ]
    simpa using fiveRes_sub (fiveRes_mul hC_lo hD_hi0) (fiveRes_mul hC_hi hD_lo0)
  obtain ⟨hΔ_den, hΔ_num5⟩ := (fiveRes_zero_iff Δ).mp hΔ0
  refine ⟨hΔ_den, hΔ_num5, ?_⟩
  intro h25
  rcases h25 with ⟨m, hm⟩
  have hΔ_div5_eq : Δ / 5 = ((5 * m : ℤ) : ℚ) / (Δ.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den Δ, hm]
    push_cast
    have hd_ne : (Δ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Δ.den_nz
    field_simp
    ring
  have h0 : FiveRes (Δ / 5) 0 := by
    rw [hΔ_div5_eq]
    have h := fiveRes_of_divInt (5 * m) Δ.den hΔ_den
    convert h using 1
    push_cast
    have : (5 : ZMod 5) = 0 := by decide
    rw [this, zero_mul, zero_mul]
  exact hnum_div5 ((fiveRes_zero_iff (Δ / 5)).mp h0).2

private lemma five_pow_dvd_num_mul {a b : ℚ} {s : ℕ}
    (ha_den : ¬ 5 ∣ a.den) (hb_den : ¬ 5 ∣ b.den) (hb_num : ((5 : ℤ) ^ s) ∣ b.num) :
    ¬ 5 ∣ (a * b).den ∧ ((5 : ℤ) ^ s) ∣ (a * b).num := by
  have hden : ¬ 5 ∣ (a * b).den := by
    intro hd
    have hmul : 5 ∣ a.den * b.den := dvd_trans hd (Rat.mul_den_dvd a b)
    exact ((Nat.Prime.dvd_mul (by norm_num)).mp hmul).elim ha_den hb_den
  refine ⟨hden, ?_⟩
  have hcross_q :
      ((a * b).num : ℚ) * ((a.den * b.den : ℕ) : ℚ) =
        ((a.num * b.num : ℤ) : ℚ) * (((a * b).den : ℕ) : ℚ) := by
    have h1 : ((a * b).num : ℚ) / ((a * b).den : ℚ) =
        ((a.num * b.num : ℤ) : ℚ) / ((a.den * b.den : ℕ) : ℚ) := by
      rw [Rat.num_div_den]
      conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
      push_cast; rw [div_mul_div_comm]
    have hd1 : ((a * b).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a * b).den_nz
    have hd2 : ((a.den * b.den : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero a.den_nz b.den_nz)
    exact (div_eq_div_iff hd1 hd2).mp h1
  have hcross_z :
      (a * b).num * ((a.den * b.den : ℕ) : ℤ) = (a.num * b.num) * ((a * b).den : ℤ) := by
    exact_mod_cast hcross_q
  have hdvd_rhs : ((5 : ℤ) ^ s) ∣ (a * b).num * ((a.den * b.den : ℕ) : ℤ) := by
    rw [hcross_z]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb_num a.num) _
  have hnd_prod : ¬ 5 ∣ a.den * b.den := fun hd =>
    ((Nat.Prime.dvd_mul (by norm_num)).mp hd).elim ha_den hb_den
  have hcop_nat : Nat.Coprime (5 ^ s) (a.den * b.den) :=
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd_prod).pow_left s
  have hdvd_cast : ((5 ^ s : ℕ) : ℤ) ∣ (a * b).num * ((a.den * b.den : ℕ) : ℤ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hdvd_rhs
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    natCast_dvd_of_dvd_mul_right (by simpa only [Int.natAbs_natCast] using hcop_nat) hdvd_cast

private lemma five_pow_dvd_num_sub {a b : ℚ} {s : ℕ}
    (ha_den : ¬ 5 ∣ a.den) (hb_den : ¬ 5 ∣ b.den)
    (ha_num : ((5 : ℤ) ^ s) ∣ a.num) (hb_num : ((5 : ℤ) ^ s) ∣ b.num) :
    ¬ 5 ∣ (a - b).den ∧ ((5 : ℤ) ^ s) ∣ (a - b).num := by
  have hden : ¬ 5 ∣ (a - b).den := by
    intro hd
    have hmul : 5 ∣ a.den * b.den := dvd_trans hd (Rat.sub_den_dvd a b)
    exact ((Nat.Prime.dvd_mul (by norm_num)).mp hmul).elim ha_den hb_den
  refine ⟨hden, ?_⟩
  have hcross_q :
      ((a - b).num : ℚ) * ((a.den * b.den : ℕ) : ℚ) =
        ((a.num * (b.den : ℤ) - b.num * (a.den : ℤ) : ℤ) : ℚ) * (((a - b).den : ℕ) : ℚ) := by
    have ha0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hb0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    have h1 : ((a - b).num : ℚ) / ((a - b).den : ℚ) =
        ((a.num * (b.den : ℤ) - b.num * (a.den : ℤ) : ℤ) : ℚ) / ((a.den * b.den : ℕ) : ℚ) := by
      rw [Rat.num_div_den]
      conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
      push_cast; rw [div_sub_div _ _ ha0 hb0]; ring
    have hd1 : ((a - b).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a - b).den_nz
    have hd2 : ((a.den * b.den : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero a.den_nz b.den_nz)
    exact (div_eq_div_iff hd1 hd2).mp h1
  have hcross_z :
      (a - b).num * ((a.den * b.den : ℕ) : ℤ) =
        (a.num * (b.den : ℤ) - b.num * (a.den : ℤ)) * ((a - b).den : ℤ) := by
    exact_mod_cast hcross_q
  have hdvd_rhs : ((5 : ℤ) ^ s) ∣ (a - b).num * ((a.den * b.den : ℕ) : ℤ) := by
    rw [hcross_z]
    exact dvd_mul_of_dvd_left
      (dvd_sub (dvd_mul_of_dvd_left ha_num _) (dvd_mul_of_dvd_left hb_num _)) _
  have hnd_prod : ¬ 5 ∣ a.den * b.den := fun hd =>
    ((Nat.Prime.dvd_mul (by norm_num)).mp hd).elim ha_den hb_den
  have hcop_nat : Nat.Coprime (5 ^ s) (a.den * b.den) :=
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd_prod).pow_left s
  have hdvd_cast : ((5 ^ s : ℕ) : ℤ) ∣ (a - b).num * ((a.den * b.den : ℕ) : ℤ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hdvd_rhs
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    natCast_dvd_of_dvd_mul_right (by simpa only [Int.natAbs_natCast] using hcop_nat) hdvd_cast

private lemma five_pow_dvd_of_mul_unit {q u : ℚ} {s : ℕ}
    (hq_den : ¬ 5 ∣ q.den) (hu_den : ¬ 5 ∣ u.den) (hu_num : ¬ (5 : ℤ) ∣ u.num)
    (hmul : ((5 : ℤ) ^ s) ∣ (u * q).num) :
    ((5 : ℤ) ^ s) ∣ q.num := by
  have hcross_q :
      ((u * q).num : ℚ) * ((u.den * q.den : ℕ) : ℚ) =
        ((u.num * q.num : ℤ) : ℚ) * (((u * q).den : ℕ) : ℚ) := by
    have h1 : ((u * q).num : ℚ) / ((u * q).den : ℚ) =
        ((u.num * q.num : ℤ) : ℚ) / ((u.den * q.den : ℕ) : ℚ) := by
      rw [Rat.num_div_den]
      conv_lhs => rw [← Rat.num_div_den u, ← Rat.num_div_den q]
      push_cast; rw [div_mul_div_comm]
    have hd1 : ((u * q).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (u * q).den_nz
    have hd2 : ((u.den * q.den : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero u.den_nz q.den_nz)
    exact (div_eq_div_iff hd1 hd2).mp h1
  have hcross_z :
      (u * q).num * ((u.den * q.den : ℕ) : ℤ) = (u.num * q.num) * ((u * q).den : ℤ) := by
    exact_mod_cast hcross_q
  have hdvd_rhs : ((5 : ℤ) ^ s) ∣ (u.num * ((u * q).den : ℤ)) * q.num := by
    have : (u.num * ((u * q).den : ℤ)) * q.num = (u.num * q.num) * ((u * q).den : ℤ) := by ring
    rw [this, ← hcross_z]
    exact dvd_mul_of_dvd_left hmul _
  have huq_den : ¬ 5 ∣ (u * q).den := by
    intro hd
    have h2 : 5 ∣ u.den * q.den := dvd_trans hd (Rat.mul_den_dvd u q)
    exact ((Nat.Prime.dvd_mul (by norm_num)).mp h2).elim hu_den hq_den
  have hnd_nat : ¬ 5 ∣ (u.num * ((u * q).den : ℤ)).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    intro hd
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp hd with h1 | h2
    · exact hu_num ((natCast_dvd_iff_dvd_natAbs 5 u.num).mpr h1)
    · exact huq_den h2
  have hcop_pow : Nat.Coprime (5 ^ s) (u.num * ((u * q).den : ℤ)).natAbs :=
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd_nat).pow_left s
  have hdvd_cast : ((5 ^ s : ℕ) : ℤ) ∣ (u.num * ((u * q).den : ℤ)) * q.num := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hdvd_rhs
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    natCast_dvd_of_dvd_mul_left hcop_pow hdvd_cast

/-- **Two-order `5`-adic coefficient recovery in `span{4 C, A - 4 C}`:**
matching actual BBP's `fiveAdicShadowMeas` modulo `5^s` (`s ≥ 1`, `r ≥ 2`) at both
`bbpTwoOrderLow r` and `bbpTwoOrderHigh r` forces `5^s ∣ (u - 1).num` and
`5^(s - 1) ∣ (w - 1).num`. -/
theorem twoOrder_coeff_congruence_of_meas_congruence (r s : ℕ) (hr : 2 ≤ r) (hs : 1 ≤ s)
    {u w : ℚ} (hu : ¬ 5 ∣ u.den) (hw : ¬ 5 ∣ w.den)
    (hlo :
      let diff :=
        fiveAdicShadowMeas
            (fun n => u * nullBBPFourPartialSumRat n + w * mirrorBBPPartialSumRat n)
            r (bbpTwoOrderLow r) -
          fiveAdicShadowMeas bbpPartialSumRat r (bbpTwoOrderLow r)
      ¬ 5 ∣ diff.den ∧ ((5 : ℤ) ^ s) ∣ diff.num)
    (hhi :
      let diff :=
        fiveAdicShadowMeas
            (fun n => u * nullBBPFourPartialSumRat n + w * mirrorBBPPartialSumRat n)
            r (bbpTwoOrderHigh r) -
          fiveAdicShadowMeas bbpPartialSumRat r (bbpTwoOrderHigh r)
      ¬ 5 ∣ diff.den ∧ ((5 : ℤ) ^ s) ∣ diff.num) :
    ((5 : ℤ) ^ s) ∣ (u - 1).num ∧ ((5 : ℤ) ^ (s - 1)) ∣ (w - 1).num := by
  set C_lo := fiveAdicShadowMeas nullBBPFourPartialSumRat r (bbpTwoOrderLow r)
  set C_hi := fiveAdicShadowMeas nullBBPFourPartialSumRat r (bbpTwoOrderHigh r)
  set D_lo := fiveAdicShadowMeas mirrorBBPPartialSumRat r (bbpTwoOrderLow r)
  set D_hi := fiveAdicShadowMeas mirrorBBPPartialSumRat r (bbpTwoOrderHigh r)
  set Δ := C_lo * D_hi - C_hi * D_lo
  have hwb := bbpTwoOrder_window_bounds r hr
  have hC_lo4 := fiveRes_nullBBPMeas_four r (bbpTwoOrderLow r) (by omega) (by omega)
  have hC_hi4 := fiveRes_nullBBPMeas_four r (bbpTwoOrderHigh r) (by omega) (by omega)
  have hD_lo0 := fiveRes_mirrorMeas_zero r (bbpTwoOrderLow r) (by omega)
  have hD_hi0 := fiveRes_mirrorMeas_zero r (bbpTwoOrderHigh r) (by omega)
  obtain ⟨hC_lo_den, hC_lo_n5⟩ := fiveRes_ne_zero hC_lo4 (by decide)
  obtain ⟨hC_hi_den, _⟩ := fiveRes_ne_zero hC_hi4 (by decide)
  obtain ⟨hD_lo_den, hD_lo_5⟩ := (fiveRes_zero_iff D_lo).mp hD_lo0
  obtain ⟨hD_hi_den, hD_hi_5⟩ := (fiveRes_zero_iff D_hi).mp hD_hi0
  obtain ⟨hΔ_den, hΔ_5, hΔ_n25⟩ := not_five_dvd_twoOrderDet_div_five r hr
  have hu1_den : ¬ 5 ∣ (u - 1).den := by
    intro hd
    have := dvd_trans hd (Rat.sub_den_dvd u 1)
    rw [Rat.den_one, mul_one] at this
    exact hu this
  have hw1_den : ¬ 5 ∣ (w - 1).den := by
    intro hd
    have := dvd_trans hd (Rat.sub_den_dvd w 1)
    rw [Rat.den_one, mul_one] at this
    exact hw this
  set E_lo := (u - 1) * C_lo + (w - 1) * D_lo
  set E_hi := (u - 1) * C_hi + (w - 1) * D_hi
  have hE_lo_eq :
      fiveAdicShadowMeas
          (fun n => u * nullBBPFourPartialSumRat n + w * mirrorBBPPartialSumRat n)
          r (bbpTwoOrderLow r) -
        fiveAdicShadowMeas bbpPartialSumRat r (bbpTwoOrderLow r) = E_lo := by
    rw [fiveAdicShadowMeas_linear, fiveAdicShadowMeas_bbp_eq_add]
    dsimp only [E_lo, C_lo, D_lo]; ring
  have hE_hi_eq :
      fiveAdicShadowMeas
          (fun n => u * nullBBPFourPartialSumRat n + w * mirrorBBPPartialSumRat n)
          r (bbpTwoOrderHigh r) -
        fiveAdicShadowMeas bbpPartialSumRat r (bbpTwoOrderHigh r) = E_hi := by
    rw [fiveAdicShadowMeas_linear, fiveAdicShadowMeas_bbp_eq_add]
    dsimp only [E_hi, C_hi, D_hi]; ring
  rw [hE_lo_eq] at hlo
  rw [hE_hi_eq] at hhi
  -- Eliminate `u - 1`: `C_lo * E_hi - C_hi * E_lo = Δ * (w - 1) = (Δ / 5) * (5 * (w - 1))`
  have hCram_w : C_lo * E_hi - C_hi * E_lo = (Δ / 5) * (5 * (w - 1)) := by
    dsimp only [E_lo, E_hi, Δ]; ring
  have hm1 := five_pow_dvd_num_mul hC_lo_den hhi.1 hhi.2
  have hm2 := five_pow_dvd_num_mul hC_hi_den hlo.1 hlo.2
  have hsub_w := five_pow_dvd_num_sub hm1.1 hm2.1 hm1.2 hm2.2
  rw [hCram_w] at hsub_w
  -- Verify `Δ / 5` is a `5`-adic unit (`¬ 5 ∣ (Δ / 5).den` and `¬ 5 ∣ (Δ / 5).num`)
  rcases hΔ_5 with ⟨m_Δ, hm_Δ⟩
  have hΔ5_eq : Δ / 5 = (m_Δ : ℚ) / (Δ.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den Δ, hm_Δ]
    push_cast
    have hd_ne : (Δ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Δ.den_nz
    field_simp
  have hΔ5_den : ¬ 5 ∣ (Δ / 5).den := by
    rw [hΔ5_eq]
    exact fun hd => hΔ_den (dvd_trans hd (den_intCast_div_natCast_dvd m_Δ Δ.den))
  have hΔ5_num : ¬ (5 : ℤ) ∣ (Δ / 5).num := by
    intro hd5
    have hm_dvd : (5 : ℤ) ∣ m_Δ := by
      have hcross_q :
          ((Δ / 5).num : ℚ) * (Δ.den : ℚ) = (m_Δ : ℚ) * ((Δ / 5).den : ℚ) := by
        have h1 : ((Δ / 5).num : ℚ) / ((Δ / 5).den : ℚ) = (m_Δ : ℚ) / (Δ.den : ℚ) := by
          rw [Rat.num_div_den, hΔ5_eq]
        exact (div_eq_div_iff (Nat.cast_ne_zero.mpr (Δ / 5).den_nz)
          (Nat.cast_ne_zero.mpr Δ.den_nz)).mp h1
      have hcross_z : (Δ / 5).num * (Δ.den : ℤ) = m_Δ * ((Δ / 5).den : ℤ) := by
        exact_mod_cast hcross_q
      have hd_rhs : ((5 : ℕ) : ℤ) ∣ m_Δ * ((Δ / 5).den : ℤ) := by
        have : (5 : ℤ) ∣ m_Δ * ((Δ / 5).den : ℤ) := by
          rw [← hcross_z]; exact dvd_mul_of_dvd_left hd5 _
        simpa using this
      have hcop : Nat.Coprime 5 ((Δ / 5).den : ℤ).natAbs := by
        simpa only [Int.natAbs_natCast] using
          (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hΔ5_den
      simpa using natCast_dvd_of_dvd_mul_right hcop hd_rhs
    rcases hm_dvd with ⟨t, rfl⟩
    exact hΔ_n25 ⟨t, by rw [hm_Δ]; ring⟩
  have h5w_den : ¬ 5 ∣ (5 * (w - 1)).den := by
    intro hd
    have hmul_den := dvd_trans hd (Rat.mul_den_dvd 5 (w - 1))
    have h5d : (5 : ℚ).den = 1 := rfl
    rw [h5d, one_mul] at hmul_den
    exact hw1_den hmul_den
  have h5w_dvd : ((5 : ℤ) ^ s) ∣ (5 * (w - 1)).num :=
    five_pow_dvd_of_mul_unit h5w_den hΔ5_den hΔ5_num hsub_w.2
  have h5w_num_eq : (5 * (w - 1)).num = 5 * (w - 1).num := by
    have hcop5 : Nat.Coprime 5 (w - 1).den :=
      (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hw1_den
    have h1 : (5 : ℚ) * (w - 1) = ((5 * (w - 1).num : ℤ) : ℚ) / ((w - 1).den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den (w - 1)]
      push_cast; ring
    have hcop_prod : Nat.Coprime (5 * (w - 1).num).natAbs (w - 1).den := by
      rw [Int.natAbs_mul]
      exact hcop5.mul_left (w - 1).reduced
    exact (rat_num_den_of_coprime (w - 1).den_pos hcop_prod h1).1
  rw [h5w_num_eq] at h5w_dvd
  have hw_dvd : ((5 : ℤ) ^ (s - 1)) ∣ (w - 1).num := by
    have hs_eq : (5 : ℤ) ^ s = 5 * (5 : ℤ) ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    rw [hs_eq] at h5w_dvd
    exact (mul_dvd_mul_iff_left (by norm_num : (5 : ℤ) ≠ 0)).mp h5w_dvd
  -- Deduce `5^s ∣ (u - 1).num` from `(u - 1) * C_lo = E_lo - (w - 1) * D_lo`
  have hwD_5s : ¬ 5 ∣ ((w - 1) * D_lo).den ∧ ((5 : ℤ) ^ s) ∣ ((w - 1) * D_lo).num := by
    rcases hD_lo_5 with ⟨m_D, hm_D⟩
    have hcross_q :
        (((w - 1) * D_lo).num : ℚ) * (((w - 1).den * D_lo.den : ℕ) : ℚ) =
          (((w - 1).num * D_lo.num : ℤ) : ℚ) * ((((w - 1) * D_lo).den : ℕ) : ℚ) := by
      have h1 : (((w - 1) * D_lo).num : ℚ) / (((w - 1) * D_lo).den : ℚ) =
          (((w - 1).num * D_lo.num : ℤ) : ℚ) / (((w - 1).den * D_lo.den : ℕ) : ℚ) := by
        rw [Rat.num_div_den]
        conv_lhs => rw [← Rat.num_div_den (w - 1), ← Rat.num_div_den D_lo]
        push_cast; rw [div_mul_div_comm]
      exact (div_eq_div_iff (Nat.cast_ne_zero.mpr ((w - 1) * D_lo).den_nz)
        (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (w - 1).den_nz D_lo.den_nz))).mp h1
    have hcross_z :
        ((w - 1) * D_lo).num * (((w - 1).den * D_lo.den : ℕ) : ℤ) =
          ((w - 1).num * D_lo.num) * (((w - 1) * D_lo).den : ℤ) := by
      exact_mod_cast hcross_q
    have hnd : ¬ 5 ∣ ((w - 1) * D_lo).den := by
      intro hd
      have := dvd_trans hd (Rat.mul_den_dvd (w - 1) D_lo)
      exact ((Nat.Prime.dvd_mul (by norm_num)).mp this).elim hw1_den hD_lo_den
    refine ⟨hnd, ?_⟩
    have hd_prod : ((5 : ℤ) ^ s) ∣ (w - 1).num * D_lo.num := by
      rw [hm_D, show s = (s - 1) + 1 by omega, pow_succ]
      rcases hw_dvd with ⟨tw, htw⟩
      refine ⟨tw * m_D, ?_⟩
      rw [htw]; ring
    have hd_lhs :
        ((5 ^ s : ℕ) : ℤ) ∣ ((w - 1) * D_lo).num * (((w - 1).den * D_lo.den : ℕ) : ℤ) := by
      have : ((5 : ℤ) ^ s) ∣ ((w - 1) * D_lo).num * (((w - 1).den * D_lo.den : ℕ) : ℤ) := by
        rw [hcross_z]; exact dvd_mul_of_dvd_left hd_prod _
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using this
    have hnd_p : ¬ 5 ∣ (w - 1).den * D_lo.den := fun hd =>
      ((Nat.Prime.dvd_mul (by norm_num)).mp hd).elim hw1_den hD_lo_den
    have hcop : Nat.Coprime (5 ^ s) (((w - 1).den * D_lo.den : ℕ) : ℤ).natAbs := by
      simpa only [Int.natAbs_natCast] using
        ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd_p).pow_left s
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using natCast_dvd_of_dvd_mul_right hcop hd_lhs
  have huC_eq : E_lo - (w - 1) * D_lo = C_lo * (u - 1) := by dsimp only [E_lo]; ring
  have huC_sub := five_pow_dvd_num_sub hlo.1 hwD_5s.1 hlo.2 hwD_5s.2
  rw [huC_eq] at huC_sub
  have hu_dvd : ((5 : ℤ) ^ s) ∣ (u - 1).num :=
    five_pow_dvd_of_mul_unit hu1_den hC_lo_den hC_lo_n5 huC_sub.2
  exact ⟨hu_dvd, hw_dvd⟩

private lemma coprime_natAbs_sub_natCast {a : ℤ} {b : ℕ} (h : Nat.Coprime a.natAbs b) :
    Nat.Coprime (a - (b : ℤ)).natAbs b := by
  refine Nat.coprime_of_dvd' ?_
  intro p _hp hp1 hp2
  have hp_z1 : (p : ℤ) ∣ a - (b : ℤ) := (natCast_dvd_iff_dvd_natAbs p (a - (b : ℤ))).mpr hp1
  have hp_z2 : (p : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr hp2
  have hp_a : p ∣ a.natAbs := (natCast_dvd_iff_dvd_natAbs p a).mp (by
    have := dvd_add hp_z1 hp_z2
    simpa only [sub_add_cancel] using this)
  have hg : p ∣ Nat.gcd a.natAbs b := Nat.dvd_gcd hp_a hp2
  rw [h.gcd_eq_one] at hg
  exact hg

private lemma rat_eq_one_of_height_and_dvd {q : ℚ} {H M : ℕ}
    (hnum : q.num.natAbs ≤ H) (hden : q.den ≤ H) (hH : 2 * H < M)
    (hdvd : (M : ℤ) ∣ (q - 1).num) : q = 1 := by
  have hsub_eq : q - 1 = ((q.num - (q.den : ℤ) : ℤ) : ℚ) / (q.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    push_cast
    field_simp
  have hcop : Nat.Coprime (q.num - (q.den : ℤ)).natAbs q.den :=
    coprime_natAbs_sub_natCast q.reduced
  have hnum_eq : (q - 1).num = q.num - (q.den : ℤ) :=
    (rat_num_den_of_coprime q.den_pos hcop hsub_eq).1
  rw [hnum_eq] at hdvd
  have habs_lt : |q.num - (q.den : ℤ)| < (M : ℤ) := by
    have h1 : |q.num| ≤ (H : ℤ) := by
      have : (q.num.natAbs : ℤ) ≤ (H : ℤ) := by exact_mod_cast hnum
      simpa only [Int.natCast_natAbs] using this
    have h2 : ((q.den : ℕ) : ℤ) ≤ (H : ℤ) := by exact_mod_cast hden
    have h3 : (2 * (H : ℤ)) < (M : ℤ) := by exact_mod_cast hH
    have hden_abs : |(q.den : ℤ)| = (q.den : ℤ) := abs_of_nonneg (Nat.cast_nonneg q.den)
    calc
      |q.num - (q.den : ℤ)| ≤ |q.num| + |(q.den : ℤ)| := abs_sub _ _
      _ = |q.num| + (q.den : ℤ) := by rw [hden_abs]
      _ ≤ (H : ℤ) + (H : ℤ) := add_le_add h1 h2
      _ < (M : ℤ) := by linarith
  have hzero : q.num - (q.den : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd hdvd habs_lt
  have hnum_den : (q.num : ℚ) = (q.den : ℚ) := by
    have : q.num = (q.den : ℤ) := sub_eq_zero.mp hzero
    exact_mod_cast this
  rw [← Rat.num_div_den q, hnum_den, div_self (Nat.cast_ne_zero.mpr q.den_nz)]

/-- **Bounded-height coefficient rigidity in `span{4 C, A - 4 C}`:**
if `u * (4 C) + w * (A - 4 C)` (`¬ 5 ∣ u.den`, `¬ 5 ∣ w.den`) has reduced numerator and
denominator heights at most `H` with `2 * H < 5^(s - 1)` (`r ≥ 2`, `s ≥ 1`) and matches actual
BBP's `fiveAdicShadowMeas` modulo `5^s` at both `bbpTwoOrderLow r` and `bbpTwoOrderHigh r`, then
`u = 1 ∧ w = 1` identically. -/
theorem twoOrder_eq_bbp_of_height_lt (r s H : ℕ) (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hH : 2 * H < 5 ^ (s - 1)) {u w : ℚ} (hu : ¬ 5 ∣ u.den) (hw : ¬ 5 ∣ w.den)
    (hu_num : u.num.natAbs ≤ H) (hu_den : u.den ≤ H)
    (hw_num : w.num.natAbs ≤ H) (hw_den : w.den ≤ H)
    (hlo :
      let diff :=
        fiveAdicShadowMeas
            (fun n => u * nullBBPFourPartialSumRat n + w * mirrorBBPPartialSumRat n)
            r (bbpTwoOrderLow r) -
          fiveAdicShadowMeas bbpPartialSumRat r (bbpTwoOrderLow r)
      ¬ 5 ∣ diff.den ∧ ((5 : ℤ) ^ s) ∣ diff.num)
    (hhi :
      let diff :=
        fiveAdicShadowMeas
            (fun n => u * nullBBPFourPartialSumRat n + w * mirrorBBPPartialSumRat n)
            r (bbpTwoOrderHigh r) -
          fiveAdicShadowMeas bbpPartialSumRat r (bbpTwoOrderHigh r)
      ¬ 5 ∣ diff.den ∧ ((5 : ℤ) ^ s) ∣ diff.num) :
    u = 1 ∧ w = 1 := by
  obtain ⟨hu_dvd, hw_dvd⟩ :=
    twoOrder_coeff_congruence_of_meas_congruence r s hr hs hu hw hlo hhi
  have hs_le : 5 ^ (s - 1) ≤ 5 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨rat_eq_one_of_height_and_dvd hu_num hu_den (lt_of_lt_of_le hH hs_le)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hu_dvd),
    rat_eq_one_of_height_and_dvd hw_num hw_den hH
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hw_dvd)⟩

/-! ## Part 3: Linear-precision growing-height twist obstruction and Pochhammer step-`0` sign -/

private lemma five_pow_dvd_three_pow_four_mul_sub_one (t : ℕ) :
    ((5 : ℤ) ^ (t + 1)) ∣ ((3 : ℤ) ^ (4 * 5 ^ t) - 1) := by
  induction t with
  | zero => decide
  | succ t ih =>
    set X : ℤ := (3 : ℤ) ^ (4 * 5 ^ t)
    rcases ih with ⟨m, hm⟩
    have hX : X = 1 + (5 : ℤ) ^ (t + 1) * m := by linarith
    have hpow5 : (3 : ℤ) ^ (4 * 5 ^ (t + 1)) - 1 = X ^ 5 - 1 := by
      dsimp only [X]
      rw [pow_succ, ← mul_assoc, pow_mul]
    rw [hpow5]
    have hfact :
        X ^ 5 - 1 =
          (X - 1) * (5 + (X - 1) * (10 + (X - 1) * (10 + (X - 1) * (5 + (X - 1))))) := by
      ring
    have hsub : X - 1 = (5 : ℤ) ^ (t + 1) * m := by linarith
    rw [hfact, hsub]
    refine ⟨m * (1 + (5 : ℤ) ^ t * m *
      (10 + ((5 : ℤ) ^ (t + 1) * m) * (10 + ((5 : ℤ) ^ (t + 1) * m) *
        (5 + (5 : ℤ) ^ (t + 1) * m)))), ?_⟩
    have hp1 : (5 : ℤ) ^ (t + 1 + 1) = (5 : ℤ) ^ (t + 1) * 5 := pow_succ _ _
    have hp2 : (5 : ℤ) ^ (t + 1) = (5 : ℤ) ^ t * 5 := pow_succ _ _
    rw [hp1]
    conv_rhs => rw [hp2]
    ring

/-- **Linear-precision `5`-adic indistinguishability of the growing-height twist:**
for `r ≥ 1`, `B_r = 4 * 5^(2r - 1)`, and **every** order `k : ℕ`, the twisted prefix family
`4 C + 3^(-B_r) * (A - 4 C)` matches `fiveAdicShadowMeas bbpPartialSumRat r k` modulo
`5^(2r + 1)`. -/
theorem growingTwist_shadowMeas_congruence (r k : ℕ) (hr : 1 ≤ r) :
    let B := 4 * 5 ^ (2 * r - 1)
    let w : ℚ := 1 / (3 : ℚ) ^ B
    let diff :=
      fiveAdicShadowMeas
          (fun n => nullBBPFourPartialSumRat n + w * mirrorBBPPartialSumRat n) r k -
        fiveAdicShadowMeas bbpPartialSumRat r k
    ¬ 5 ∣ diff.den ∧ ((5 : ℤ) ^ (2 * r + 1)) ∣ diff.num := by
  intro B w diff
  have hdiff_eq : diff = (w - 1) * fiveAdicShadowMeas mirrorBBPPartialSumRat r k := by
    dsimp only [diff]
    have h1 :
        (fun n => nullBBPFourPartialSumRat n + w * mirrorBBPPartialSumRat n) =
          fun n => (1 : ℚ) * nullBBPFourPartialSumRat n + w * mirrorBBPPartialSumRat n := by
      ext n; simp
    rw [h1, fiveAdicShadowMeas_linear, fiveAdicShadowMeas_bbp_eq_add]
    ring
  rw [hdiff_eq]
  have hw1_eq : w - 1 = (((1 - (3 : ℤ) ^ B : ℤ) : ℚ) / (((3 ^ B : ℕ) : ℚ))) := by
    dsimp only [w]
    have h3_ne : ((3 : ℚ) ^ B) ≠ 0 := by positivity
    push_cast
    field_simp
  have hcop3 : Nat.Coprime (1 - ((3 ^ B : ℕ) : ℤ)).natAbs (3 ^ B) :=
    coprime_natAbs_sub_natCast (Nat.coprime_one_left (3 ^ B))
  have hw1_eq' : w - 1 = ((1 - ((3 ^ B : ℕ) : ℤ) : ℤ) : ℚ) / ((3 ^ B : ℕ) : ℚ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hw1_eq
  obtain ⟨hw1_num', hw1_den⟩ := rat_num_den_of_coprime (by positivity) hcop3 hw1_eq'
  have hw1_num : (w - 1).num = 1 - (3 : ℤ) ^ B := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hw1_num'
  have hnd_w1 : ¬ 5 ∣ (w - 1).den := by
    rw [hw1_den]
    intro hd
    exact absurd (Nat.Prime.dvd_of_dvd_pow (by norm_num) hd) (by norm_num)
  have hdvd_w1 : ((5 : ℤ) ^ (2 * r)) ∣ (w - 1).num := by
    rw [hw1_num]
    have h := five_pow_dvd_three_pow_four_mul_sub_one (2 * r - 1)
    rw [show (2 * r - 1) + 1 = 2 * r by omega] at h
    have : 1 - (3 : ℤ) ^ B = -((3 : ℤ) ^ (4 * 5 ^ (2 * r - 1)) - 1) := by dsimp only [B]; ring
    rw [this]
    exact dvd_neg.mpr h
  obtain ⟨hD_den, hD_5⟩ :=
    (fiveRes_zero_iff _).mp (fiveRes_mirrorMeas_zero r k hr)
  set D := fiveAdicShadowMeas mirrorBBPPartialSumRat r k
  have hnd_prod : ¬ 5 ∣ ((w - 1) * D).den := by
    intro hd
    have := dvd_trans hd (Rat.mul_den_dvd (w - 1) D)
    exact ((Nat.Prime.dvd_mul (by norm_num)).mp this).elim hnd_w1 hD_den
  refine ⟨hnd_prod, ?_⟩
  have hcross_q :
      (((w - 1) * D).num : ℚ) * (((w - 1).den * D.den : ℕ) : ℚ) =
        (((w - 1).num * D.num : ℤ) : ℚ) * ((((w - 1) * D).den : ℕ) : ℚ) := by
    have h1 : (((w - 1) * D).num : ℚ) / (((w - 1) * D).den : ℚ) =
        (((w - 1).num * D.num : ℤ) : ℚ) / (((w - 1).den * D.den : ℕ) : ℚ) := by
      rw [Rat.num_div_den]
      conv_lhs => rw [← Rat.num_div_den (w - 1), ← Rat.num_div_den D]
      push_cast; rw [div_mul_div_comm]
    exact (div_eq_div_iff (Nat.cast_ne_zero.mpr ((w - 1) * D).den_nz)
      (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (w - 1).den_nz D.den_nz))).mp h1
  have hcross_z :
      ((w - 1) * D).num * (((w - 1).den * D.den : ℕ) : ℤ) =
        ((w - 1).num * D.num) * (((w - 1) * D).den : ℤ) := by
    exact_mod_cast hcross_q
  have hd_prod : ((5 : ℤ) ^ (2 * r + 1)) ∣ (w - 1).num * D.num := by
    rw [pow_succ]
    exact mul_dvd_mul hdvd_w1 hD_5
  have hd_lhs :
      ((5 ^ (2 * r + 1) : ℕ) : ℤ) ∣ ((w - 1) * D).num * (((w - 1).den * D.den : ℕ) : ℤ) := by
    have : ((5 : ℤ) ^ (2 * r + 1)) ∣ ((w - 1) * D).num * (((w - 1).den * D.den : ℕ) : ℤ) := by
      rw [hcross_z]; exact dvd_mul_of_dvd_left hd_prod _
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using this
  have hnd_p : ¬ 5 ∣ (w - 1).den * D.den := fun hd =>
    ((Nat.Prime.dvd_mul (by norm_num)).mp hd).elim hnd_w1 hD_den
  have hcop : Nat.Coprime (5 ^ (2 * r + 1)) (((w - 1).den * D.den : ℕ) : ℤ).natAbs := by
    simpa only [Int.natAbs_natCast] using
      ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd_p).pow_left (2 * r + 1)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using natCast_dvd_of_dvd_mul_right hcop hd_lhs

/-- **Archimedean window collapse of the linear-precision growing-height twist:**
for every `r ≥ 2` and every window step `0 ≤ i < L_r`, the half-order accelerated shadow of
`4 C + 3^(-4 * 5^(2r - 1)) * (A - 4 C)` satisfies `|16^i * R_tw| < 1 / 4`. -/
theorem growingTwist_accelShadow_window_lt_quarter (r i : ℕ) (hr : 2 ≤ r)
    (hi : i < ((5 ^ (2 * r) - 1) / 8) / 5) :
    let N := (5 ^ (2 * r) - 1) / 8
    let k := N / 2
    let B := 4 * 5 ^ (2 * r - 1)
    let R_tw : ℚ :=
      nullBBPAccelShadowRat N k +
        (1 / (3 : ℚ) ^ B) * (bbpAccelShadowRat N k - nullBBPAccelShadowRat N k)
    |(16 : ℝ) ^ i * (R_tw : ℝ)| < 1 / 4 := by
  intro N k B R_tw
  set L := N / 5
  set v := 5 ^ (2 * r - 4)
  have hv_pos : 1 ≤ v := Nat.one_le_pow _ _ (by norm_num)
  have hq : 8 * N + 1 = 625 * v := by
    have h1 := eight_mul_anchor_add_one r
    have h2 : 5 ^ (2 * r) = 625 * v := by
      dsimp only [v]
      rw [show 2 * r = 4 + (2 * r - 4) by omega, pow_add]; norm_num
    omega
  have hk_bound : 2 * k ≤ N + 1 := by dsimp only [k]; omega
  -- 1. Null-BBP half-order contribution: `|16^i * R^(4C)| < 1 / 8`
  have hnull_le : |(16 : ℝ) ^ i * (nullBBPAccelShadowRat N k : ℝ)| < 1 / 8 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have h1 := abs_nullBBPAccelShadow_le N k hk_bound
    have hi_le : i ≤ 16 * v := by dsimp only [L] at hi; omega
    have hk_ge : 39 * v ≤ k + 1 := by dsimp only [k]; omega
    have hp16 : (16 : ℝ) ^ i ≤ ((16 : ℝ) ^ 16) ^ v := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) hi_le
    have hp415 : (4 / 15 : ℝ) ^ k ≤ (15 / 4 : ℝ) * ((4 / 15 : ℝ) ^ 39) ^ v := by
      have : (4 / 15 : ℝ) ^ k = (15 / 4 : ℝ) * (4 / 15 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; ring
      rw [this, ← pow_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_ge) (by norm_num)
    have hbase_null : (16 : ℝ) ^ 16 * (4 / 15 : ℝ) ^ 39 ≤ 1 / 16 := by norm_num
    calc
      (16 : ℝ) ^ i * |(nullBBPAccelShadowRat N k : ℝ)|
        ≤ (16 : ℝ) ^ i * ((1 / 2 : ℝ) * (4 / 15 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ((16 : ℝ) ^ 16) ^ v * ((1 / 2 : ℝ) * ((15 / 4 : ℝ) * ((4 / 15 : ℝ) ^ 39) ^ v)) :=
          mul_le_mul hp16 (mul_le_mul_of_nonneg_left hp415 (by norm_num))
            (by positivity) (by positivity)
      _ = (15 / 8 : ℝ) * (((16 : ℝ) ^ 16) ^ v * ((4 / 15 : ℝ) ^ 39) ^ v) := by ring
      _ = (15 / 8 : ℝ) * ((16 : ℝ) ^ 16 * (4 / 15 : ℝ) ^ 39) ^ v := by rw [← mul_pow]
      _ ≤ (15 / 8 : ℝ) * (1 / 16 : ℝ) ^ v :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_null v) (by norm_num)
      _ ≤ (15 / 8 : ℝ) * (1 / 16 : ℝ) ^ 1 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hv_pos) (by norm_num)
      _ < 1 / 8 := by norm_num
  -- 2. Perturbation `16^i * 3^(-B) * |R^(A) - R^(4C)| < 1 / 8`
  have hRA_le : |(bbpAccelShadowRat N k : ℝ)| ≤ 5 * (16 : ℝ) ^ N := by
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    have herr := abs_pow_mul_pi_sub_bbpAccelShadow_le N k hk_bound
    have h415_le : (4 / 15 : ℝ) ^ (k + 1) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have h16N : (1 : ℝ) ≤ (16 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    have htri :
        |(bbpAccelShadowRat N k : ℝ)| ≤
          (16 : ℝ) ^ N * Real.pi + |(16 : ℝ) ^ N * Real.pi - (bbpAccelShadowRat N k : ℝ)| := by
      have hpos : 0 ≤ (16 : ℝ) ^ N * Real.pi := by positivity
      have := abs_sub_le ((bbpAccelShadowRat N k : ℝ)) ((16 : ℝ) ^ N * Real.pi) 0
      rw [sub_zero, sub_zero, abs_sub_comm, abs_of_nonneg hpos] at this
      linarith
    have hpi_mul : (16 : ℝ) ^ N * Real.pi ≤ 4 * (16 : ℝ) ^ N := by nlinarith
    linarith [htri, herr, h415_le, h16N, hpi_mul]
  have hRC_le : |(nullBBPAccelShadowRat N k : ℝ)| ≤ (16 : ℝ) ^ N := by
    have h1 := abs_nullBBPAccelShadow_le N k hk_bound
    have h2 : (4 / 15 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 : (1 : ℝ) ≤ (16 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    linarith
  have hdiff_le :
      |(bbpAccelShadowRat N k : ℝ) - (nullBBPAccelShadowRat N k : ℝ)| ≤ 6 * (16 : ℝ) ^ N := by
    calc
      |(bbpAccelShadowRat N k : ℝ) - (nullBBPAccelShadowRat N k : ℝ)|
        ≤ |(bbpAccelShadowRat N k : ℝ)| + |(nullBBPAccelShadowRat N k : ℝ)| := abs_sub _ _
      _ ≤ 5 * (16 : ℝ) ^ N + (16 : ℝ) ^ N := add_le_add hRA_le hRC_le
      _ = 6 * (16 : ℝ) ^ N := by ring
  have hpert_lt :
      |(16 : ℝ) ^ i * ((1 / (3 : ℝ) ^ B) *
          ((bbpAccelShadowRat N k : ℝ) - (nullBBPAccelShadowRat N k : ℝ)))| < 1 / 8 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hNi_le : N + i ≤ 125 * v := by dsimp only [L] at hi; omega
    have hB_eq : B = 4 * (125 * v) := by
      dsimp only [B, v]
      rw [show 2 * r - 1 = 3 + (2 * r - 4) by omega, pow_add]; norm_num
    have h16_125 : (16 : ℝ) ^ (N + i) ≤ (16 : ℝ) ^ (125 * v) :=
      pow_le_pow_right₀ (by norm_num) hNi_le
    have h3_81 : (1 / (3 : ℝ) ^ B) = (1 / 81 : ℝ) ^ (125 * v) := by
      rw [hB_eq, pow_mul, one_div_pow]
      norm_num
    have h125_ge3 : 3 ≤ 125 * v := by omega
    calc
      (16 : ℝ) ^ i * ((1 / (3 : ℝ) ^ B) *
          |(bbpAccelShadowRat N k : ℝ) - (nullBBPAccelShadowRat N k : ℝ)|)
        ≤ (16 : ℝ) ^ i * ((1 / (3 : ℝ) ^ B) * (6 * (16 : ℝ) ^ N)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdiff_le (by positivity)) (by positivity)
      _ = 6 * ((16 : ℝ) ^ (N + i) * (1 / (3 : ℝ) ^ B)) := by rw [pow_add]; ring
      _ ≤ 6 * ((16 : ℝ) ^ (125 * v) * (1 / 81 : ℝ) ^ (125 * v)) := by
          rw [h3_81]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h16_125 (by positivity)) (by norm_num)
      _ = 6 * (16 / 81 : ℝ) ^ (125 * v) := by
          rw [← mul_pow]; norm_num
      _ ≤ 6 * (16 / 81 : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) h125_ge3) (by norm_num)
      _ < 1 / 8 := by norm_num
  have hcast :
      (16 : ℝ) ^ i * (R_tw : ℝ) =
        (16 : ℝ) ^ i * (nullBBPAccelShadowRat N k : ℝ) +
          (16 : ℝ) ^ i * ((1 / (3 : ℝ) ^ B) *
            ((bbpAccelShadowRat N k : ℝ) - (nullBBPAccelShadowRat N k : ℝ))) := by
    dsimp only [R_tw]
    push_cast
    ring
  rw [hcast]
  calc
    |(16 : ℝ) ^ i * (nullBBPAccelShadowRat N k : ℝ) +
        (16 : ℝ) ^ i * ((1 / (3 : ℝ) ^ B) *
          ((bbpAccelShadowRat N k : ℝ) - (nullBBPAccelShadowRat N k : ℝ)))|
      ≤ |(16 : ℝ) ^ i * (nullBBPAccelShadowRat N k : ℝ)| +
          |(16 : ℝ) ^ i * ((1 / (3 : ℝ) ^ B) *
            ((bbpAccelShadowRat N k : ℝ) - (nullBBPAccelShadowRat N k : ℝ)))| :=
        abs_add_le _ _
    _ < 1 / 8 + 1 / 8 := add_lt_add hnull_le hpert_lt
    _ = 1 / 4 := by norm_num

/-- Consequently, the linear-precision growing-height twist misses `Set.Ioo (1 / 4) (3 / 4)` across
the entire window `0 ≤ i < L_r` at **every** anchor `r ≥ 2`. -/
theorem growingTwist_window_not_mem_Ioo_quarter_threeQuarters (r i : ℕ) (hr : 2 ≤ r)
    (hi : i < ((5 ^ (2 * r) - 1) / 8) / 5) :
    let N := (5 ^ (2 * r) - 1) / 8
    let k := N / 2
    let B := 4 * 5 ^ (2 * r - 1)
    let R_tw : ℚ :=
      nullBBPAccelShadowRat N k +
        (1 / (3 : ℚ) ^ B) * (bbpAccelShadowRat N k - nullBBPAccelShadowRat N k)
    Int.fract ((16 : ℝ) ^ i * (R_tw : ℝ)) ∉ Set.Ioo (1 / 4 : ℝ) (3 / 4) := by
  intro N k B R_tw hmem
  have habs := growingTwist_accelShadow_window_lt_quarter r i hr hi
  dsimp only at habs
  set x : ℝ := (16 : ℝ) ^ i * (R_tw : ℝ)
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  rcases lt_or_ge x 0 with hx_neg | hx_nonneg
  · have hfl : ⌊x⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    have hfr : Int.fract x = x + 1 := by
      unfold Int.fract; rw [hfl]; norm_num
    rw [hfr] at hmem
    linarith [hmem.2]
  · have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx_nonneg, by linarith⟩
    rw [hfr] at hmem
    linarith [hmem.1]

/-- **Archimedean Pochhammer step-`0` sign separation:** unlike actual BBP where
`R_{N, 1} - R_{N, 0} > 0`, Gate-1 Null BBP satisfies
`nullBBPAccelShadowRat N 1 - nullBBPAccelShadowRat N 0 = nullBBPFourRat N / 15 < 0` for every
`N ≥ 1`. -/
theorem nullBBPAccelShadowRat_step_zero_neg (N : ℕ) (hN : 1 ≤ N) :
    nullBBPAccelShadowRat N 1 - nullBBPAccelShadowRat N 0 = nullBBPFourRat N / 15 ∧
      nullBBPAccelShadowRat N 1 - nullBBPAccelShadowRat N 0 < 0 := by
  have hstep : nullBBPAccelShadowRat N 1 - nullBBPAccelShadowRat N 0 = nullBBPFourRat N / 15 := by
    unfold nullBBPAccelShadowRat
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul]
    have hrec :
        nullBBPFourPartialSumRat N =
          16 * nullBBPFourPartialSumRat (N - 1) + nullBBPFourRat N := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨m, rfl⟩
      change nullBBPFourPartialSumRat (m + 1) =
        16 * nullBBPFourPartialSumRat m + nullBBPFourRat (m + 1)
      unfold nullBBPFourPartialSumRat
      rw [Finset.sum_range_succ, Finset.mul_sum, Nat.sub_self, pow_zero, one_mul]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ]
      ring
    linarith
  refine ⟨hstep, ?_⟩
  rw [hstep]
  have hneg : nullBBPFourRat N < 0 := by
    by_cases hsmall : N ≤ 7
    · unfold nullBBPFourRat
      interval_cases N <;> norm_num
    · unfold nullBBPFourRat
      have hN8 : (8 : ℚ) ≤ (N : ℚ) := by exact_mod_cast (by omega : 8 ≤ N)
      have hd1 : (0 : ℚ) < 8 * (N : ℚ) + 1 := by linarith
      have hd2 : (0 : ℚ) < 8 * (N : ℚ) + 2 := by linarith
      have hd4 : (0 : ℚ) < 8 * (N : ℚ) + 4 := by linarith
      have hd7 : (0 : ℚ) < 2 * (8 * (N : ℚ) + 7) := by linarith
      have h12' :
          4 / (8 * (N : ℚ) + 1) - 4 / (8 * (N : ℚ) + 2) < 3 / (8 * (N : ℚ) + 4) := by
        have hdiff :
            4 / (8 * (N : ℚ) + 1) - 4 / (8 * (N : ℚ) + 2) =
              4 / ((8 * (N : ℚ) + 1) * (8 * (N : ℚ) + 2)) := by
          field_simp; ring
        rw [hdiff, div_lt_div_iff₀ (mul_pos hd1 hd2) hd4]
        nlinarith
      have h47 :
          3 / (8 * (N : ℚ) + 4) ≤ 4 / (8 * (N : ℚ) + 4) - 1 / (2 * (8 * (N : ℚ) + 7)) := by
        have h17 : 1 / (2 * (8 * (N : ℚ) + 7)) ≤ 1 / (8 * (N : ℚ) + 4) :=
          (div_le_div_iff₀ hd7 hd4).mpr (by linarith)
        have h41 : 4 / (8 * (N : ℚ) + 4) - 1 / (8 * (N : ℚ) + 4) = 3 / (8 * (N : ℚ) + 4) := by
          ring
        linarith
      have h3_pos : (0 : ℚ) < 2 / (8 * (N : ℚ) + 3) := by positivity
      have h5_pos : (0 : ℚ) < 1 / (8 * (N : ℚ) + 5) := by positivity
      have h6_pos : (0 : ℚ) < 1 / (8 * (N : ℚ) + 6) := by positivity
      linarith
  exact div_neg_of_neg_of_pos hneg (by norm_num)

end PiDisjunctivity
