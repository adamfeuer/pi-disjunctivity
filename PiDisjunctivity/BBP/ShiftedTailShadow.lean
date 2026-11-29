/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.BBP.ShiftedTailSigns
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-! Shifted-tail integer cancellation and explicit endpoint errors at dyadic anchors. -/
public section
namespace PiDisjunctivity.BBPAsymptotics
private theorem logb_le_s_div_51 (s : ℕ) (hs : 512 ≤ s) :
    Real.logb 2 ((s : ℝ) + 2) ≤ (s : ℝ) / 51 := by
  have hsR : (512 : ℝ) ≤ s := by exact_mod_cast hs
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hbase : Real.logb 2 (514 : ℝ) ≤ 10 := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num)).mpr
    norm_num
  have hratio : Real.log (((s : ℝ) + 2) / 514) ≤ ((s : ℝ) - 512) / 514 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((s : ℝ) + 2) / 514)
    linarith
  have hdiv : Real.log (((s : ℝ) + 2) / 514) / Real.log 2 ≤ ((s : ℝ) - 512) / 257 := by
    calc
      _ ≤ (((s : ℝ) - 512) / 514) / Real.log 2 := div_le_div_of_nonneg_right hratio hlog2.le
      _ ≤ (((s : ℝ) - 512) / 514) / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hhalf
      _ = _ := by ring
  have heq : Real.logb 2 ((s : ℝ) + 2) =
      Real.logb 2 (514 : ℝ) + Real.log (((s : ℝ) + 2) / 514) / Real.log 2 := by
    unfold Real.logb
    rw [Real.log_div (by positivity : (s : ℝ) + 2 ≠ 0) (by norm_num : (514 : ℝ) ≠ 0)]
    ring
  rw [heq]
  linarith

private theorem admissible_product (s h : ℕ) (hs : 32 ≤ s)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊) :
    (h : ℝ) * (16 * Real.logb 2 ((s : ℝ) + 2)) ≤ s := by
  have hL : 0 < Real.logb 2 ((s : ℝ) + 2) :=
    Real.logb_pos (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) s; linarith)
  have hf := Nat.floor_le
    (show (0 : ℝ) ≤ (s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2)) by positivity)
  have hh : (h : ℝ) ≤ (⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊ : ℝ) := by
    exact_mod_cast hsize
  exact (le_div_iff₀ (by positivity)).mp (hh.trans hf)

private theorem shifted_poly_bound (s h D K : ℕ) (hs : 512 ≤ s)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊)
    (hD : (D : ℝ) ≤ (s : ℝ) / 2 + 2) (hK : K ≤ 4 * h + 2) :
    (8 * ((D : ℝ) + K + 2)) ^ K ≤ (2 : ℝ) ^ (5 * (s : ℝ) / 12) := by
  have hsR : (512 : ℝ) ≤ s := by exact_mod_cast hs
  have hL9 : 9 ≤ Real.logb 2 ((s : ℝ) + 2) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr
    norm_num
    linarith
  have hp := admissible_product s h (by omega) hsize
  have hh : (h : ℝ) * 144 ≤ s := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL9) (Nat.cast_nonneg (α := ℝ) h)]
  have hKR : (K : ℝ) ≤ 4 * h + 2 := by exact_mod_cast hK
  have harg : 8 * ((D : ℝ) + K + 2) ≤ 16 * ((s : ℝ) + 2) := by
    linarith
  have hl : Real.logb 2 (8 * ((D : ℝ) + K + 2)) ≤
      4 + Real.logb 2 ((s : ℝ) + 2) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < 8 * ((D : ℝ) + K + 2)) harg
    rw [Real.logb_mul (by norm_num : (16 : ℝ) ≠ 0) (by positivity : (s : ℝ) + 2 ≠ 0)] at h
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow] at h
    norm_num at h
    exact h
  have hlpow : Real.logb 2 ((8 * ((D : ℝ) + K + 2)) ^ K) ≤ 5 * (s : ℝ) / 12 := by
    rw [Real.logb_pow]
    have h := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg K)
    have hl51 := logb_le_s_div_51 s hs
    nlinarith [mul_le_mul_of_nonneg_right hKR (show 0 ≤ 4 + Real.logb 2 ((s : ℝ) + 2) by linarith)]
  exact (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).mp hlpow

private theorem dyadic_amplification (s K E : ℕ) :
    (16 : ℝ) ^ E / (8 * ((2 ^ s : ℕ) : ℝ)) ^ (K + 1) =
      (2 : ℝ) ^ (4 * (E : ℝ) - ((s : ℝ) + 3) * ((K : ℝ) + 1)) := by
  have hden : (8 * ((2 ^ s : ℕ) : ℝ)) ^ (K + 1) =
      (2 : ℝ) ^ ((s + 3) * (K + 1)) := by
    push_cast
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← pow_add, ← pow_mul]
    congr 1
    ring
  have hnum : (16 : ℝ) ^ E = (2 : ℝ) ^ (4 * E) := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← pow_mul]
  rw [hden, hnum, Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  congr 1 <;> norm_cast

private theorem shifted_dyadic_bound (s h D K E : ℕ) (hs : 512 ≤ s)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊)
    (hD : (D : ℝ) ≤ (s : ℝ) / 2 + 2) (hK : K ≤ 4 * h + 2)
    (hhalf : 2 * D ≤ 2 ^ s) :
    |(16 : ℝ) ^ E * shiftedTailRemainder K (2 ^ s) D| ≤
      (2 : ℝ) ^ (1 + 4 * (E : ℝ) - ((s : ℝ) + 3) * ((K : ℝ) + 1) + 5 * (s : ℝ) / 12) := by
  have hb := shiftedTail_remainder_scaled_bound K (2 ^ s) D E (by positivity) hhalf
  have hp := shifted_poly_bound s h D K hs hsize hD hK
  calc
    _ ≤ 2 * (16 : ℝ) ^ E * (8 * ((D : ℝ) + K + 2)) ^ K /
        (8 * ((2 ^ s : ℕ) : ℝ)) ^ (K + 1) := hb
    _ ≤ 2 * (16 : ℝ) ^ E * (2 : ℝ) ^ (5 * (s : ℝ) / 12) /
        (8 * ((2 ^ s : ℕ) : ℝ)) ^ (K + 1) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
    _ = _ := by
      rw [show 2 * (16 : ℝ) ^ E * (2 : ℝ) ^ (5 * (s : ℝ) / 12) /
          (8 * ((2 ^ s : ℕ) : ℝ)) ^ (K + 1) =
          2 * ((16 : ℝ) ^ E / (8 * ((2 ^ s : ℕ) : ℝ)) ^ (K + 1)) *
            (2 : ℝ) ^ (5 * (s : ℝ) / 12) by ring]
      rw [dyadic_amplification]
      conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring

private theorem linear_le_two_pow (s : ℕ) (hs : 4 ≤ s) : s + 4 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

/-- Both shifted endpoint errors shrink uniformly over the permitted shifts. -/
theorem shifted_endpoint_absolute_bounds (s h v : ℕ) (hs : 512 ≤ s)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊)
    (hv : v ≤ s / 16) :
    |(16 : ℝ) ^ (h * (s + 3) + v + 1) * shiftedTailRemainder (4 * h) (2 ^ s) 1| ≤
        (2 : ℝ) ^ (-(s : ℝ) / 8) ∧
    |(16 : ℝ) ^ (h * (s + 3) + v + (s / 2 + 2)) *
        shiftedTailRemainder (4 * h + 2) (2 ^ s) (s / 2 + 2)| ≤
        (2 : ℝ) ^ (-(s : ℝ) / 4) := by
  have hsR : (512 : ℝ) ≤ s := by exact_mod_cast hs
  have hvN : v * 16 ≤ s := (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mp hv
  have hvR : (v : ℝ) * 16 ≤ s := by exact_mod_cast hvN
  have hpow := linear_le_two_pow s (by omega)
  have hfloorN : s / 2 * 2 ≤ s := Nat.div_mul_le_self s 2
  have hfloorR : (s / 2 : ℕ) ≤ (s : ℝ) / 2 := by
    have hc : (s / 2 : ℕ) * (2 : ℝ) ≤ s := by exact_mod_cast hfloorN
    linarith
  constructor
  · have hb := shifted_dyadic_bound s h 1 (4 * h) (h * (s + 3) + v + 1) hs hsize
      (by norm_num; linarith) (by omega) (by omega)
    apply hb.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    push_cast
    nlinarith
  · have hb := shifted_dyadic_bound s h (s / 2 + 2) (4 * h + 2)
      (h * (s + 3) + v + (s / 2 + 2)) hs hsize
      (by push_cast; linarith) (by omega) (by omega)
    apply hb.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    push_cast
    nlinarith

/-- Refined endpoint decay retains the original one-third exponent interior margin. -/
theorem shifted_endpoint_absolute_bounds_refined (s h v : ℕ) (hs : 512 ≤ s)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊)
    (hv : v ≤ s / 16) :
    |(16 : ℝ) ^ (h * (s + 3) + v + 1) * shiftedTailRemainder (4 * h) (2 ^ s) 1| ≤
        (2 : ℝ) ^ (-(s : ℝ) / 4) ∧
    |(16 : ℝ) ^ (h * (s + 3) + v + (s / 2 + 2)) *
        shiftedTailRemainder (4 * h + 2) (2 ^ s) (s / 2 + 2)| ≤
        (2 : ℝ) ^ (-(s : ℝ) / 3) := by
  have hsR : (512 : ℝ) ≤ s := by exact_mod_cast hs
  have hvN : v * 16 ≤ s := (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mp hv
  have hvR : (v : ℝ) * 16 ≤ s := by exact_mod_cast hvN
  have hpow := linear_le_two_pow s (by omega)
  have hfloorN : s / 2 * 2 ≤ s := Nat.div_mul_le_self s 2
  have hfloorR : (s / 2 : ℕ) ≤ (s : ℝ) / 2 := by
    have hc : (s / 2 : ℕ) * (2 : ℝ) ≤ s := by exact_mod_cast hfloorN
    linarith
  constructor
  · have hb := shifted_dyadic_bound s h 1 (4 * h) (h * (s + 3) + v + 1) hs hsize
      (by norm_num; linarith) (by omega) (by omega)
    apply hb.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    push_cast
    nlinarith
  · have hb := shifted_dyadic_bound s h (s / 2 + 2) (4 * h + 2)
      (h * (s + 3) + v + (s / 2 + 2)) hs hsize
      (by push_cast; linarith) (by omega) (by omega)
    apply hb.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    push_cast
    nlinarith

/-- Integer shifted moments clear at a dyadic anchor when the scale covers every denominator. -/
theorem shiftedTailCorrection_dyadic_integer (s K D E : ℕ)
    (hclear : (s + 3) * K ≤ 4 * E) :
    ∃ z : ℤ, (16 : ℝ) ^ E * shiftedTailCorrection K (2 ^ s) D = (z : ℝ) := by
  choose B hB using fun k => shiftedNumeratorMoment_integer k (D : ℤ)
  refine ⟨∑ k ∈ Finset.range K, B k * (2 : ℤ) ^ (4 * E - (s + 3) * (k + 1)), ?_⟩
  unfold shiftedTailCorrection
  rw [Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  have hk1 : k + 1 ≤ K := by have := Finset.mem_range.mp hk; omega
  have he : (s + 3) * (k + 1) ≤ 4 * E := (Nat.mul_le_mul_left _ hk1).trans hclear
  rw [← hB k]
  have hden : (8 * ((2 ^ s : ℕ) : ℝ)) ^ (k + 1) = (2 : ℝ) ^ ((s + 3) * (k + 1)) := by
    push_cast
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← pow_add, ← pow_mul]
    congr 1
    ring
  have hnum : (16 : ℝ) ^ E = (2 : ℝ) ^ (4 * E) := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← pow_mul]
  push_cast at hden
  rw [hden, hnum, pow_sub₀ _ (by norm_num : (2 : ℝ) ≠ 0) he]
  ring

/-- The two actual shifted tails approach integers from opposite sides at all permitted shifts. -/
theorem shifted_dyadic_endpoint_shadow (s h v : ℕ) (hs : 512 ≤ s) (hh : 1 ≤ h)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊)
    (hv : v ≤ s / 16) :
    ∃ (z₁ z₂ : ℤ) (ε₁ ε₂ : ℝ),
      (16 : ℝ) ^ (h * (s + 3) + v + 1) * bbpTail (2 ^ s - 1) = (z₁ : ℝ) - ε₁ ∧
      0 < ε₁ ∧ ε₁ ≤ (2 : ℝ) ^ (-(s : ℝ) / 8) ∧
      (16 : ℝ) ^ (h * (s + 3) + v + (s / 2 + 2)) * bbpTail (2 ^ s - (s / 2 + 2)) =
        (z₂ : ℝ) + ε₂ ∧ 0 < ε₂ ∧ ε₂ ≤ (2 : ℝ) ^ (-(s : ℝ) / 4) := by
  have hN : 0 < (2 : ℕ) ^ s := by positivity
  have hneg := shiftedTailRemainder_one_lt_zero (4 * h) (2 ^ s) (by omega)
    (show Even (4 * h) from ⟨2 * h, by omega⟩) hN
  have hL8 : 8 ≤ Real.logb 2 ((s : ℝ) + 2) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr
    have hsR : (512 : ℝ) ≤ s := by exact_mod_cast hs
    norm_num
    linarith
  have hp := admissible_product s h (by omega) hsize
  have hh128R : (h : ℝ) * 128 ≤ s := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL8) (Nat.cast_nonneg (α := ℝ) h)]
  have hh128N : h * 128 ≤ s := by exact_mod_cast hh128R
  have hhalf : 2 * (s / 2 + 2) ≤ 2 ^ s := by
    have := linear_le_two_pow s (by omega)
    have := Nat.div_mul_le_self s 2
    omega
  have hlo := shiftedTailRemainder_lower (4 * h + 2) (2 ^ s) (s / 2 + 2)
    (by omega) (by omega) hhalf
  have hpos : 0 < shiftedTailRemainder (4 * h + 2) (2 ^ s) (s / 2 + 2) :=
    lt_of_lt_of_le (by positivity) hlo
  have hclear₁ : (s + 3) * (4 * h) ≤ 4 * (h * (s + 3) + v + 1) := by nlinarith
  have hclear₂ : (s + 3) * (4 * h + 2) ≤
      4 * (h * (s + 3) + v + (s / 2 + 2)) := by
    have := Nat.mod_add_div s 2
    have := Nat.mod_lt s (by decide : 0 < 2)
    nlinarith
  obtain ⟨z₁, hz₁⟩ := shiftedTailCorrection_dyadic_integer s (4 * h) 1
    (h * (s + 3) + v + 1) hclear₁
  obtain ⟨z₂, hz₂⟩ := shiftedTailCorrection_dyadic_integer s (4 * h + 2) (s / 2 + 2)
    (h * (s + 3) + v + (s / 2 + 2)) hclear₂
  have hb := shifted_endpoint_absolute_bounds s h v hs hsize hv
  let ε₁ := -((16 : ℝ) ^ (h * (s + 3) + v + 1) * shiftedTailRemainder (4 * h) (2 ^ s) 1)
  let ε₂ := (16 : ℝ) ^ (h * (s + 3) + v + (s / 2 + 2)) *
    shiftedTailRemainder (4 * h + 2) (2 ^ s) (s / 2 + 2)
  have he₁ : 0 < ε₁ := neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) hneg)
  have he₂ : 0 < ε₂ := mul_pos (by positivity) hpos
  refine ⟨z₁, z₂, ε₁, ε₂, ?_, he₁, ?_, ?_, he₂, ?_⟩
  · have hone : 1 ≤ 2 ^ s := by have := linear_le_two_pow s (by omega); omega
    rw [shiftedTail_expansion (4 * h) (2 ^ s) 1 (by positivity) hone, mul_add, hz₁]
    dsimp [ε₁]
    ring
  · have := hb.1
    rw [abs_of_neg (by linarith only [he₁] :
      (16 : ℝ) ^ (h * (s + 3) + v + 1) * shiftedTailRemainder (4 * h) (2 ^ s) 1 < 0)] at this
    exact this
  · have hd : s / 2 + 2 ≤ 2 ^ s := by have := linear_le_two_pow s (by omega); omega
    rw [shiftedTail_expansion (4 * h + 2) (2 ^ s) (s / 2 + 2) (by positivity) hd, mul_add, hz₂]
  · have := hb.2
    rw [abs_of_pos he₂] at this
    exact this

end PiDisjunctivity.BBPAsymptotics
