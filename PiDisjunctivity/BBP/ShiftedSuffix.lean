/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.BBP.ShiftedTailShadow
public import PiDisjunctivity.BBP.DyadicTailShadow
import Mathlib.Tactic

/-! Actual finite BBP suffixes and a signed bracket for the initialized output. -/
public section
namespace PiDisjunctivity.BBPAsymptotics

private theorem tail_step (n : ℕ) : 16 * bbpTail n = bbpCoeff (n + 1) + bbpTail (n + 1) := by
  have hs := (hasSum_nat_add_iff' 1).2 ((hasSum_bbpTail n).mul_left 16)
  have he : (fun i : ℕ => 16 * (bbpCoeff (n + (i + 1) + 1) / (16 : ℝ) ^ (i + 1 + 1))) =
      (fun i : ℕ => bbpCoeff (n + 1 + i + 1) / (16 : ℝ) ^ (i + 1)) := by
    funext i
    rw [show n + (i + 1) + 1 = n + 1 + i + 1 by omega, pow_succ]
    field_simp
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_one, mul_div_cancel₀ _ (by norm_num : (16 : ℝ) ≠ 0)] at hs
  rw [he] at hs
  have h := hs.unique (hasSum_bbpTail (n + 1))
  linarith

private theorem finite_suffix_identity (m B : ℕ) (hB : B ≤ m) :
    (∑ i ∈ Finset.range B, (16 : ℝ) ^ i * bbpCoeff (m - i)) =
      (16 : ℝ) ^ B * bbpTail (m - B) - bbpTail m := by
  induction B with
  | zero => simp
  | succ B ih =>
    have hbm : B ≤ m := by omega
    rw [Finset.sum_range_succ, ih hbm]
    have he : m - B = (m - (B + 1)) + 1 := by omega
    have ht := tail_step (m - (B + 1))
    rw [← he] at ht
    rw [pow_succ]
    have ht' := congrArg (fun x : ℝ => (16 : ℝ) ^ B * x) ht
    nlinarith only [ht']

/-- Actual adjacent BBP coefficients before the anchor, amplified to one output.
The endpoint identity below applies to `B < N`; outside that domain this total
definition retains natural subtraction, which can repeat coefficient zero. -/
@[expose] noncomputable def bbpSuffixBlock (N B j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range B, (16 : ℝ) ^ (j + i + 1) * bbpCoeff (N - (i + 1))

/-- An actual finite suffix is the difference of its two amplified endpoint tails. -/
theorem bbpSuffixBlock_eq_tail_difference (N B j : ℕ) (hB : B < N) :
    bbpSuffixBlock N B j = (16 : ℝ) ^ (j + B + 1) * bbpTail (N - (B + 1)) -
      (16 : ℝ) ^ (j + 1) * bbpTail (N - 1) := by
  have he : bbpSuffixBlock N B j = (16 : ℝ) ^ (j + 1) *
      (∑ i ∈ Finset.range B, (16 : ℝ) ^ i * bbpCoeff ((N - 1) - i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hidx : N - (i + 1) = (N - 1) - i := by omega
    rw [hidx, ← mul_assoc, ← pow_add]
    congr 2
    omega
  rw [he, finite_suffix_identity (N - 1) B (by omega), mul_sub]
  have hidx : (N - 1) - B = N - (B + 1) := by omega
  rw [hidx, ← mul_assoc, ← pow_add, show j + 1 + B = j + B + 1 by omega]

/-- The full adjacent suffix approaches an integer from above at every permitted shift. -/
theorem dyadic_suffix_shadow (s h v : ℕ) (hs : 512 ≤ s) (hh : 1 ≤ h)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊)
    (hv : v ≤ s / 16) :
    ∃ (z : ℤ) (η : ℝ), bbpSuffixBlock (2 ^ s) (s / 2 + 1) (h * (s + 3) + v) =
      (z : ℝ) + η ∧ 0 < η ∧ η ≤ 2 * (2 : ℝ) ^ (-(s : ℝ) / 8) := by
  obtain ⟨z₁,z₂,ε₁,ε₂,he₁,hp₁,hb₁,he₂,hp₂,hb₂⟩ :=
    shifted_dyadic_endpoint_shadow s h v hs hh hsize hv
  have hpow : s + 4 ≤ 2 ^ s := by
    have hg : ∀ n : ℕ, 4 ≤ n → n + 4 ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih => rw [pow_succ]; omega
    exact hg s (by omega)
  have hB : s / 2 + 1 < 2 ^ s := by have := Nat.div_mul_le_self s 2; omega
  rw [bbpSuffixBlock_eq_tail_difference _ _ _ hB]
  have hidx : s / 2 + 1 + 1 = s / 2 + 2 := by omega
  rw [hidx, show h * (s + 3) + v + (s / 2 + 1) + 1 =
      h * (s + 3) + v + (s / 2 + 2) by omega, he₁, he₂]
  refine ⟨z₂-z₁,ε₁+ε₂,?_,add_pos hp₁ hp₂,?_⟩
  · push_cast
    ring
  · have hsR : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
    have he : (2 : ℝ) ^ (-(s : ℝ) / 4) ≤ (2 : ℝ) ^ (-(s : ℝ) / 8) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith

private theorem shifted_large_geometry (s h : ℕ) (hs : 512 ≤ s)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊) :
    4 * h + 2 + 5 ≤ s / 2 + 2 ∧ 2 * (s / 2 + 2) ≤ 2 ^ s := by
  have hsR : (512 : ℝ) ≤ s := by exact_mod_cast hs
  have hL8 : 8 ≤ Real.logb 2 ((s : ℝ) + 2) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr
    norm_num
    linarith
  have hfloor := Nat.floor_le
    (show 0 ≤ (s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2)) by positivity)
  have hhr : (h : ℝ) ≤ (⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊ : ℝ) := by
    exact_mod_cast hsize
  have hp := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * Real.logb 2 ((s : ℝ) + 2))).mp
    (hhr.trans hfloor)
  have hhR : (h : ℝ) * 128 ≤ s := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL8) (Nat.cast_nonneg (α := ℝ) h)]
  have hhN : h * 128 ≤ s := by exact_mod_cast hhR
  have hexp : ∀ n : ℕ, 4 ≤ n → n + 4 ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  have := hexp s (by omega)
  have := Nat.div_mul_le_self s 2
  omega

/-- The positive shifted endpoint error dominates one reciprocal anchor. -/
theorem shifted_large_endpoint_lower (s h v : ℕ) (hs : 512 ≤ s)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊) :
    1 / (8 * ((2 ^ s : ℕ) : ℝ)) ≤
      (16 : ℝ) ^ (h * (s + 3) + v + (s / 2 + 2)) *
        shiftedTailRemainder (4 * h + 2) (2 ^ s) (s / 2 + 2) := by
  have hg := shifted_large_geometry s h hs hsize
  let E := h * (s + 3) + v + (s / 2 + 2)
  let K := 4 * h + 2
  let X : ℝ := 8 * ((2 ^ s : ℕ) : ℝ)
  have hX : 0 < X := by dsimp [X]; positivity
  have hclear : (s + 3) * K ≤ 4 * E := by
    dsimp [K,E]
    have := Nat.mod_add_div s 2
    have := Nat.mod_lt s (by decide : 0 < 2)
    nlinarith
  have hden : X ^ K = (2 : ℝ) ^ ((s + 3) * K) := by
    dsimp [X]
    push_cast
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← pow_add, ← pow_mul]
    congr 1
    ring
  have hnum : (16 : ℝ) ^ E = (2 : ℝ) ^ (4 * E) := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← pow_mul]
  have hc : X ^ K ≤ (16 : ℝ) ^ E := by
    rw [hden,hnum]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hclear
  have hlo := shiftedTailRemainder_lower K (2 ^ s) (s / 2 + 2) (by dsimp [K]; omega) hg.1 hg.2
  have hl := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 16 ^ E)
  change 1 / X ≤ (16 : ℝ) ^ E * shiftedTailRemainder K (2 ^ s) (s / 2 + 2)
  calc
    _ = X ^ K / X ^ (K + 1) := by
      rw [pow_succ X K]
      field_simp
    _ ≤ (16 : ℝ) ^ E / X ^ (K + 1) := div_le_div_of_nonneg_right hc (by positivity)
    _ = (16 : ℝ) ^ E * (1 / X ^ (K + 1)) := by ring
    _ ≤ _ := hl

private theorem prefix_scaled (N D j : ℕ) (hD : D ≤ N) :
    (16 : ℝ) ^ (j + D) * bbpPartialSum (N - D) =
      (16 : ℝ) ^ (N + j) * Real.pi - (16 : ℝ) ^ (j + D) * bbpTail (N - D) := by
  have hp : bbpPartialSum (N - D) = (16 : ℝ) ^ (N - D) * Real.pi - bbpTail (N - D) := by
    linarith only [pow_mul_pi_eq_bbpPartialSum_add_bbpTail (N - D)]
  rw [hp, mul_sub, ← mul_assoc, ← pow_add, show j + D + (N - D) = N + j by omega]

/-- Integer lifts of the actual older and frozen prefixes bracket the initialized output. -/
theorem shifted_prefix_bracket (s h v : ℕ) (hs : 512 ≤ s) (hh : 1 ≤ h)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊) (hv : v ≤ s / 16) :
    let N := 2 ^ s
    let j := h * (s + 3) + v
    let D := s / 2 + 2
    let W := (16 : ℝ) ^ (N + j) * Real.pi
    ∃ (z₁ z₂ : ℤ) (ε₁ ε₂ : ℝ),
      (16 : ℝ) ^ (j + D) * bbpPartialSum (N - D) + z₁ = W - ε₁ ∧
      (16 : ℝ) ^ j * bbpPartialSum N + z₂ = W + ε₂ ∧
      1 / (8 * (N : ℝ)) ≤ ε₁ ∧ ε₁ ≤ (2 : ℝ) ^ (-(s : ℝ) / 3) ∧
      0 < ε₂ ∧ ε₂ < (2 : ℝ) ^ (-(s : ℝ) / 4) ∧
      (16 : ℝ) ^ (j + D) * bbpPartialSum (N - D) + z₁ < bbpPartialSum (N + j) ∧
      bbpPartialSum (N + j) < (16 : ℝ) ^ j * bbpPartialSum N + z₂ := by
  dsimp only []
  let N := 2 ^ s
  let j := h * (s + 3) + v
  let D := s / 2 + 2
  let K := 4 * h + 2
  let E := j + D
  let ε₁ := (16 : ℝ) ^ E * shiftedTailRemainder K N D
  have hN : 0 < N := by dsimp [N]; positivity
  have hg := shifted_large_geometry s h hs hsize
  have hDN : D ≤ N := by dsimp [D,N]; omega
  have hclear : (s + 3) * K ≤ 4 * E := by
    dsimp [K,E,j,D]
    have := Nat.mod_add_div s 2
    have := Nat.mod_lt s (by decide : 0 < 2)
    nlinarith
  obtain ⟨z₁,hz₁⟩ := shiftedTailCorrection_dyadic_integer s K D E hclear
  obtain ⟨z₂,ε₂,hz₂,hp₂,hb₂⟩ := dyadic_tail_shadow s h v (by omega) hh hsize hv
  have hlo : 1 / (8 * (N : ℝ)) ≤ ε₁ := shifted_large_endpoint_lower s h v hs hsize
  have hhi : ε₁ ≤ (2 : ℝ) ^ (-(s : ℝ) / 3) :=
    (le_abs_self ε₁).trans (shifted_endpoint_absolute_bounds_refined s h v hs hsize hv).2
  have hlow : (16 : ℝ) ^ E * bbpPartialSum (N - D) + z₁ =
      (16 : ℝ) ^ (N + j) * Real.pi - ε₁ := by
    rw [prefix_scaled N D j hDN, shiftedTail_expansion K N D hN hDN, mul_add, hz₁]
    dsimp [ε₁]
    ring
  have hupp : (16 : ℝ) ^ j * bbpPartialSum N + z₂ =
      (16 : ℝ) ^ (N + j) * Real.pi + ε₂ := by
    have hp := prefix_scaled N 0 j (by omega)
    simp only [add_zero, Nat.sub_zero] at hp
    rw [hp,hz₂]
    ring
  have ht : bbpTail (N + j) < 1 / (8 * (N : ℝ)) := by
    have hmass := bbpTail_le_mass_bound (N + j) (by omega)
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hjR : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    apply hmass.trans_lt
    apply div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1) (by positivity)
    push_cast
    nlinarith
  have hout := pow_mul_pi_eq_bbpPartialSum_add_bbpTail (N + j)
  refine ⟨z₁,z₂,ε₁,ε₂,hlow,hupp,hlo,hhi,hp₂,hb₂,?_,?_⟩
  · linarith only [hlow,hlo,ht,hout]
  · linarith only [hupp,hp₂,bbpTail_pos (N + j),hout]

/-- The actual output is a small positive displacement of the lifted older prefix. -/
theorem shifted_prefix_output_error (s h v : ℕ) (hs : 512 ≤ s) (hh : 1 ≤ h)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊) (hv : v ≤ s / 16) :
    let N := 2 ^ s
    let j := h * (s + 3) + v
    let D := s / 2 + 2
    ∃ (z : ℤ) (δ : ℝ), bbpPartialSum (N + j) =
      (16 : ℝ) ^ (j + D) * bbpPartialSum (N - D) + z + δ ∧
      0 < δ ∧ δ < (2 : ℝ) ^ (-(s : ℝ) / 3) := by
  obtain ⟨z₁,z₂,ε₁,ε₂,hlow,hupp,hlo,hhi,hp₂,hb₂,hleft,hright⟩ :=
    shifted_prefix_bracket s h v hs hh hsize hv
  dsimp only [] at *
  refine ⟨z₁, bbpPartialSum (2 ^ s + (h * (s + 3) + v)) -
    ((16 : ℝ) ^ (h * (s + 3) + v + (s / 2 + 2)) *
      bbpPartialSum (2 ^ s - (s / 2 + 2)) + z₁), ?_, ?_, ?_⟩
  · ring
  · linarith only [hleft]
  · have ho := pow_mul_pi_eq_bbpPartialSum_add_bbpTail (2 ^ s + (h * (s + 3) + v))
    have ht := bbpTail_pos (2 ^ s + (h * (s + 3) + v))
    linarith only [hlow,hhi,ho,ht]

/-- An older-prefix placement with an interior margin transfers to the actual recurrence. -/
theorem shifted_prefix_interval_transfer (s h v : ℕ) (hs : 512 ≤ s) (hh : 1 ≤ h)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊) (hv : v ≤ s / 16)
    (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hentry : Int.fract ((16 : ℝ) ^ (h * (s + 3) + v + (s / 2 + 2)) *
      bbpPartialSum (2 ^ s - (s / 2 + 2))) ∈
      Set.Ioo a (b - (2 : ℝ) ^ (-(s : ℝ) / 3))) :
    bbpRecurrence (2 ^ s + (h * (s + 3) + v) + 1) ∈ Set.Ioo a b := by
  obtain ⟨z,δ,heq,hpos,hbound⟩ := shifted_prefix_output_error s h v hs hh hsize hv
  let L := (16 : ℝ) ^ (h * (s + 3) + v + (s / 2 + 2)) *
    bbpPartialSum (2 ^ s - (s / 2 + 2))
  change Int.fract L ∈ Set.Ioo a (b - (2 : ℝ) ^ (-(s : ℝ) / 3)) at hentry
  have h0 : 0 ≤ Int.fract L + δ := by linarith [hentry.1]
  have h1 : Int.fract L + δ < 1 := by linarith [hentry.2]
  rw [bbpRecurrence_succ_eq_fract_bbpPartialSum,heq]
  change Int.fract (L + z + δ) ∈ Set.Ioo a b
  rw [show L + (z : ℝ) + δ = (L + δ) + z by ring,Int.fract_add_intCast,
    ← Int.fract_fract_add,Int.fract_eq_self.mpr ⟨h0,h1⟩]
  constructor <;> linarith [hentry.1,hentry.2]

end PiDisjunctivity.BBPAsymptotics
