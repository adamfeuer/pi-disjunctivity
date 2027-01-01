/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.BBP.ShiftedTailMoments
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-! Finite expansions and explicit absolute bounds for shifted BBP tails. -/
public section
namespace PiDisjunctivity.BBPAsymptotics

private theorem finite_inv_shift (K : ℕ) (X x : ℝ) (hX : X ≠ 0) (hx : X - x ≠ 0) :
    1 / (X - x) = (∑ k ∈ Finset.range K, x ^ k / X ^ (k + 1)) +
      x ^ K / (X ^ K * (X - x)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    calc
      _ = (∑ k ∈ Finset.range K, x ^ k / X ^ (k + 1)) +
          x ^ K / (X ^ K * (X - x)) := ih
      _ = _ := by
        simp only [pow_succ]
        field_simp [hX, hx]
        ring_nf

/-- Finite correction at an integer anchor with a shifted BBP tail. -/
@[expose] noncomputable def shiftedTailCorrection (K N D : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, shiftedNumeratorMoment k (D : ℤ) / (8 * (N : ℝ)) ^ (k + 1)

/-- The actual geometric remainder after finite reciprocal division. -/
@[expose] noncomputable def shiftedTailRemainderTerm (K N D r : ℕ) : ℝ :=
  bbpMomentNumerator
    (fun a => (8 * (D : ℝ) - (a : ℝ)) ^ K /
      ((8 * (N : ℝ)) ^ K * (8 * (N : ℝ) - (8 * (D : ℝ) - (a : ℝ)))))
    (8 * r) / (16 : ℝ) ^ (r + 1)

/-- Finite geometric division at each actual BBP tail term. -/
theorem shiftedTail_term_expansion (K N D r : ℕ) (hN : 0 < N) (hD : D ≤ N) :
    bbpCoeff (N - D + r + 1) / (16 : ℝ) ^ (r + 1) =
      (∑ k ∈ Finset.range K,
        shiftedNumeratorTerm k (D : ℤ) r / (8 * (N : ℝ)) ^ (k + 1)) +
      shiftedTailRemainderTerm K N D r := by
  have hdR : (D : ℝ) ≤ N := by exact_mod_cast hD
  have hp (a : ℕ) (ha : 0 < a) :
      1 / (8 * (N : ℝ) - (8 * (D : ℝ) - (a : ℝ))) =
        (∑ k ∈ Finset.range K,
          (8 * (D : ℝ) - (a : ℝ)) ^ k / (8 * (N : ℝ)) ^ (k + 1)) +
        (8 * (D : ℝ) - (a : ℝ)) ^ K /
          ((8 * (N : ℝ)) ^ K * (8 * (N : ℝ) - (8 * (D : ℝ) - (a : ℝ)))) := by
    have haR : 0 < (a : ℝ) := by exact_mod_cast ha
    apply finite_inv_shift
    · positivity
    · linarith
  have hc : bbpCoeff (N - D + r + 1) =
      bbpMomentNumerator
        (fun a => 1 / (8 * (N : ℝ) - (8 * (D : ℝ) - (a : ℝ)))) (8 * r) := by
    simp only [bbpCoeff, bbpMomentNumerator, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one, Nat.cast_ofNat, Nat.cast_sub hD]
    ring_nf
  rw [hc]
  simp only [shiftedTailRemainderTerm, shiftedNumeratorTerm, bbpMomentNumerator,
    Int.cast_natCast]
  rw [hp (8 * r + 9) (by omega), hp (8 * r + 12) (by omega),
    hp (8 * r + 13) (by omega), hp (8 * r + 14) (by omega)]
  simp only [mul_add, add_div, sub_div, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_div, mul_div_assoc]
  ring_nf

/-- Sum of the actual four-pole geometric remainder terms. -/
@[expose] noncomputable def shiftedTailRemainder (K N D : ℕ) : ℝ :=
  ∑' r : ℕ, shiftedTailRemainderTerm K N D r

private theorem hasSum_shiftedTailRemainder_sub (K N D : ℕ) (hN : 0 < N) (hD : D ≤ N) :
    HasSum (shiftedTailRemainderTerm K N D)
      (bbpTail (N - D) - shiftedTailCorrection K N D) := by
  have hc := hasSum_sum (s := Finset.range K) (fun k _ =>
    (hasSum_shiftedNumeratorMoment k (D : ℤ)).div_const
      ((8 * (N : ℝ)) ^ (k + 1)))
  have ht := (hasSum_bbpTail (N - D)).sub hc
  convert ht using 1
  · funext r
    have hp := shiftedTail_term_expansion K N D r hN hD
    linarith only [hp]
  · rfl

/-- Exact finite expansion with the convergent, explicitly defined remainder. -/
theorem shiftedTail_expansion (K N D : ℕ) (hN : 0 < N) (hD : D ≤ N) :
    bbpTail (N - D) = shiftedTailCorrection K N D + shiftedTailRemainder K N D := by
  have h := (hasSum_shiftedTailRemainder_sub K N D hN hD).tsum_eq
  change shiftedTailRemainder K N D = _ at h
  linarith only [h]

private theorem shifted_power_geometric_bound (a : ℝ) (ha : 0 ≤ a) (K r : ℕ) :
    (a + (r : ℝ)) ^ K ≤ (a + (K : ℝ)) ^ K * (3 : ℝ) ^ r := by
  have he : Real.exp (r : ℝ) ≤ (3 : ℝ) ^ r := by
    rw [show (r : ℝ) = (r : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le r
  have hp (i : ℕ) (hi : i ≤ K) : (r : ℝ) ^ i ≤ (K : ℝ) ^ i * (3 : ℝ) ^ r := by
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial i : ℝ))).mp
      (Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) i)
    have hf : (Nat.factorial i : ℝ) ≤ (K : ℝ) ^ i := by
      exact_mod_cast (Nat.factorial_le_pow i).trans (Nat.pow_le_pow_left hi i)
    calc
      (r : ℝ) ^ i ≤ Real.exp r * (Nat.factorial i : ℝ) := h
      _ ≤ (3 : ℝ) ^ r * (K : ℝ) ^ i := mul_le_mul he hf (by positivity) (by positivity)
      _ = _ := by ring
  calc
    (a + (r : ℝ)) ^ K = ∑ i ∈ Finset.range (K + 1),
        (r : ℝ) ^ i * a ^ (K - i) * (Nat.choose K i : ℝ) := by
      rw [add_comm a, add_pow]
    _ ≤ ∑ i ∈ Finset.range (K + 1),
        ((K : ℝ) ^ i * (3 : ℝ) ^ r) * a ^ (K - i) * (Nat.choose K i : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (hp i (by have := Finset.mem_range.mp hi; omega))
        (pow_nonneg ha _)
    _ = (a + (K : ℝ)) ^ K * (3 : ℝ) ^ r := by
      rw [add_comm a, add_pow, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring_nf

private theorem shifted_kernel_bound (K N D r : ℕ) (hN : 0 < N) (hD : 2 * D ≤ N)
    (c : ℝ) (hc : 0 ≤ c) (hc16 : c ≤ 16) :
    |(8 * (D : ℝ) - (8 * (r : ℝ) + c)) ^ K /
      ((8 * (N : ℝ)) ^ K *
        (8 * (N : ℝ) - (8 * (D : ℝ) - (8 * (r : ℝ) + c))))| ≤
      (2 * (8 * ((D : ℝ) + K + 2)) ^ K / (8 * (N : ℝ)) ^ (K + 1)) * 3 ^ r := by
  let X : ℝ := 8 * N
  let x : ℝ := 8 * D - (8 * r + c)
  have hX : 0 < X := by dsimp [X]; positivity
  have hdR : 2 * (D : ℝ) ≤ N := by exact_mod_cast hD
  have hden : X / 2 ≤ X - x := by
    dsimp [X, x]
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hdenpos : 0 < X - x := lt_of_lt_of_le (by positivity) hden
  have hab : |x| ≤ 8 * ((D : ℝ) + r + 2) := by
    rw [abs_le]
    dsimp [x]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) D, Nat.cast_nonneg (α := ℝ) r]
  have hp : |x| ^ K ≤ (8 * ((D : ℝ) + K + 2)) ^ K * 3 ^ r := by
    calc
      |x| ^ K ≤ (8 * ((D : ℝ) + r + 2)) ^ K :=
        pow_le_pow_left₀ (abs_nonneg x) hab K
      _ = 8 ^ K * (((D : ℝ) + 2) + r) ^ K := by
        rw [mul_pow]
        congr 1
        ring
      _ ≤ 8 ^ K * ((((D : ℝ) + 2) + K) ^ K * 3 ^ r) :=
        mul_le_mul_of_nonneg_left
          (shifted_power_geometric_bound ((D : ℝ) + 2) (by positivity) K r) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  change |x ^ K / (X ^ K * (X - x))| ≤ _
  rw [abs_div, abs_pow, abs_mul, abs_of_pos (pow_pos hX K), abs_of_pos hdenpos]
  have hd : X ^ (K + 1) / 2 ≤ X ^ K * (X - x) := by
    calc
      X ^ (K + 1) / 2 = X ^ K * (X / 2) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (pow_nonneg hX.le K)
  calc
    |x| ^ K / (X ^ K * (X - x)) ≤
        ((8 * ((D : ℝ) + K + 2)) ^ K * 3 ^ r) / (X ^ (K + 1) / 2) :=
      div_le_div₀ (by positivity) hp (by positivity) hd
    _ = _ := by dsimp [X]; ring

private theorem four_pole_abs_le (a b c d : ℝ) :
    |4 * a - 2 * b - c - d| ≤ 4 * |a| + 2 * |b| + |c| + |d| := by
  calc
    |4 * a - 2 * b - c - d| ≤ |4 * a - 2 * b - c| + |d| := abs_sub (4 * a - 2 * b - c) d
    _ ≤ (|4 * a - 2 * b| + |c|) + |d| := add_le_add (abs_sub (4 * a - 2 * b) c) (le_refl |d|)
    _ ≤ ((|4 * a| + |2 * b|) + |c|) + |d| :=
      add_le_add (add_le_add (abs_sub (4 * a) (2 * b)) (le_refl |c|)) (le_refl |d|)
    _ = _ := by norm_num [abs_mul]

private theorem shiftedTailRemainderTerm_bound (K N D r : ℕ) (hN : 0 < N)
    (hD : 2 * D ≤ N) :
    |shiftedTailRemainderTerm K N D r| ≤
      ((8 * ((D : ℝ) + K + 2)) ^ K / (8 * (N : ℝ)) ^ (K + 1)) *
        (3 / 16 : ℝ) ^ r := by
  let f : ℝ → ℝ := fun c => (8 * (D : ℝ) - (8 * (r : ℝ) + c)) ^ K /
    ((8 * (N : ℝ)) ^ K * (8 * (N : ℝ) - (8 * (D : ℝ) - (8 * (r : ℝ) + c))))
  let B : ℝ := (2 * (8 * ((D : ℝ) + K + 2)) ^ K / (8 * (N : ℝ)) ^ (K + 1)) * 3 ^ r
  have hf (c : ℝ) (hc : 0 ≤ c) (hc16 : c ≤ 16) : |f c| ≤ B :=
    shifted_kernel_bound K N D r hN hD c hc hc16
  have hw := four_pole_abs_le (f 9) (f 12) (f 13) (f 14)
  have hab : |4 * f 9 - 2 * f 12 - f 13 - f 14| ≤ 8 * B := by
    linarith only [hw, hf 9 (by norm_num) (by norm_num),
      hf 12 (by norm_num) (by norm_num), hf 13 (by norm_num) (by norm_num),
      hf 14 (by norm_num) (by norm_num)]
  have he : shiftedTailRemainderTerm K N D r =
      (4 * f 9 - 2 * f 12 - f 13 - f 14) / (16 : ℝ) ^ (r + 1) := by
    simp only [shiftedTailRemainderTerm, bbpMomentNumerator, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat]
    rfl
  rw [he, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 16 ^ (r + 1))]
  calc
    |4 * f 9 - 2 * f 12 - f 13 - f 14| / (16 : ℝ) ^ (r + 1) ≤
        (8 * B) / (16 : ℝ) ^ (r + 1) :=
      div_le_div_of_nonneg_right hab (by positivity)
    _ = _ := by
      dsimp [B]
      rw [div_pow, pow_succ]
      ring

/-- An absolute shifted-tail remainder bound, uniform in all natural parameters. -/
theorem shiftedTail_remainder_bound (K N D : ℕ) (hN : 0 < N) (hD : 2 * D ≤ N) :
    |shiftedTailRemainder K N D| ≤
      2 * (8 * ((D : ℝ) + K + 2)) ^ K / (8 * (N : ℝ)) ^ (K + 1) := by
  let C : ℝ := (8 * ((D : ℝ) + K + 2)) ^ K / (8 * (N : ℝ)) ^ (K + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hg : HasSum (fun r : ℕ => C * (3 / 16 : ℝ) ^ r) (C * (16 / 13)) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 16)
      (by norm_num : (3 / 16 : ℝ) < 1)).mul_left C
    norm_num at h
    exact h
  have hb : ‖∑' r : ℕ, shiftedTailRemainderTerm K N D r‖ ≤ C * (16 / 13) := by
    apply tsum_of_norm_bounded hg
    intro r
    simpa only [Real.norm_eq_abs] using shiftedTailRemainderTerm_bound K N D r hN hD
  change |shiftedTailRemainder K N D| ≤ _
  calc
    |shiftedTailRemainder K N D| ≤ C * (16 / 13) := by
      simpa only [shiftedTailRemainder, Real.norm_eq_abs] using hb
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left (by norm_num) hC
    _ = _ := by dsimp [C]; ring

/-- The explicit shifted remainder is a convergent series. -/
theorem hasSum_shiftedTailRemainder (K N D : ℕ) (hN : 0 < N) (hD : D ≤ N) :
    HasSum (shiftedTailRemainderTerm K N D) (shiftedTailRemainder K N D) :=
  (hasSum_shiftedTailRemainder_sub K N D hN hD).summable.hasSum

/-- Forward amplification retains the explicit absolute shifted-tail error bound. -/
theorem shiftedTail_remainder_scaled_bound (K N D E : ℕ) (hN : 0 < N)
    (hD : 2 * D ≤ N) :
    |(16 : ℝ) ^ E * shiftedTailRemainder K N D| ≤
      2 * (16 : ℝ) ^ E * (8 * ((D : ℝ) + K + 2)) ^ K /
        (8 * (N : ℝ)) ^ (K + 1) := by
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 16 ^ E)]
  have h := mul_le_mul_of_nonneg_left (shiftedTail_remainder_bound K N D hN hD)
    (by positivity : (0 : ℝ) ≤ 16 ^ E)
  exact h.trans_eq (by ring)

end PiDisjunctivity.BBPAsymptotics
