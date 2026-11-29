/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.BBP.TailAsymptotics
import Mathlib.Tactic

/-! Integral shifted raw moments for finite BBP tail expansions. -/
public section
namespace PiDisjunctivity.BBPAsymptotics

/-- Raw BBP numerator term expanded about an integer-shifted anchor. -/
@[expose] noncomputable def shiftedNumeratorTerm (k : ℕ) (D : ℤ) (r : ℕ) : ℝ :=
  bbpMomentNumerator (fun n => (8 * (D : ℝ) - (n : ℝ)) ^ k) (8 * r) /
    (16 : ℝ) ^ (r + 1)

/-- Geometric raw numerator moment at the signed shift `D`. -/
@[expose] noncomputable def shiftedNumeratorMoment (k : ℕ) (D : ℤ) : ℝ :=
  ∑' r : ℕ, shiftedNumeratorTerm k D r

/-- Finite translation preserves the actual four coefficients and their signs. -/
theorem shiftedNumeratorTerm_binomial (k : ℕ) (D : ℤ) (r : ℕ) :
    shiftedNumeratorTerm k D r = ∑ i ∈ Finset.range (k + 1),
      (Nat.choose k i : ℝ) * (8 * (D : ℝ)) ^ (k - i) * (-1 : ℝ) ^ i *
        numeratorTerm i 0 r := by
  simp only [shiftedNumeratorTerm, numeratorTerm, bbpMomentNumerator, Nat.add_zero,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hp (c : ℝ) : (8 * (D : ℝ) - (8 * (r : ℝ) + c)) ^ k =
      ∑ i ∈ Finset.range (k + 1),
        (8 * (r : ℝ) + c) ^ i * (8 * (D : ℝ)) ^ (k - i) *
          (Nat.choose k i : ℝ) * (-1 : ℝ) ^ i := by
    rw [show 8 * (D : ℝ) - (8 * (r : ℝ) + c) =
      -(8 * (r : ℝ) + c) + 8 * (D : ℝ) by ring, add_pow]
    apply Finset.sum_congr rfl
    intro i hi
    rw [neg_pow]
    ring
  rw [hp 9, hp 12, hp 13, hp 14]
  simp only [mul_sub, sub_div, mul_div_assoc, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_div]
  congr 3 <;> first
    | (apply Finset.sum_congr rfl; intro i hi; ring)
    | (funext i; ring)

private theorem hasSum_shiftedNumeratorTerm_binomial (k : ℕ) (D : ℤ) :
    HasSum (shiftedNumeratorTerm k D)
      (∑ i ∈ Finset.range (k + 1),
        (Nat.choose k i : ℝ) * (8 * (D : ℝ)) ^ (k - i) * (-1 : ℝ) ^ i *
          numeratorMomentShift i 0) := by
  have h := hasSum_sum (s := Finset.range (k + 1)) (fun i _ =>
    (hasSum_numeratorMomentShift i 0).mul_left
      ((Nat.choose k i : ℝ) * (8 * (D : ℝ)) ^ (k - i) * (-1 : ℝ) ^ i))
  simpa only [← shiftedNumeratorTerm_binomial] using h

/-- The infinite geometric moment equals a finite binomial combination of raw moments. -/
theorem shiftedNumeratorMoment_eq_binomial (k : ℕ) (D : ℤ) :
    shiftedNumeratorMoment k D = ∑ i ∈ Finset.range (k + 1),
      (Nat.choose k i : ℝ) * (8 * (D : ℝ)) ^ (k - i) * (-1 : ℝ) ^ i *
        numeratorMomentShift i 0 :=
  (hasSum_shiftedNumeratorTerm_binomial k D).tsum_eq

/-- Every signed integer shift retains integral raw numerator moments. -/
theorem shiftedNumeratorMoment_integer (k : ℕ) (D : ℤ) :
    ∃ z : ℤ, shiftedNumeratorMoment k D = (z : ℝ) := by
  choose z hz using numeratorMoment_integer
  refine ⟨∑ i ∈ Finset.range (k + 1),
    (Nat.choose k i : ℤ) * (8 * D) ^ (k - i) * (-1 : ℤ) ^ i * z i, ?_⟩
  rw [shiftedNumeratorMoment_eq_binomial]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [hz i]

/-- Summability of the translated four-pole raw moment. -/
theorem hasSum_shiftedNumeratorMoment (k : ℕ) (D : ℤ) :
    HasSum (shiftedNumeratorTerm k D) (shiftedNumeratorMoment k D) :=
  (hasSum_shiftedNumeratorTerm_binomial k D).summable.hasSum

private theorem rawMoment_zero : numeratorMomentShift 0 0 = 0 := by
  have h := numeratorMoment_recurrence 0
  norm_num at h
  exact h

private theorem rawMoment_one : numeratorMomentShift 1 0 = -1 := by
  have h := numeratorMoment_recurrence 1
  norm_num [Finset.sum_range_succ, rawMoment_zero, denomMoment] at h
  exact h

private theorem rawMoment_two : numeratorMomentShift 2 0 = -23 := by
  have h := numeratorMoment_recurrence 2
  norm_num [Finset.sum_range_succ, rawMoment_zero, rawMoment_one, denomMoment] at h
  linarith only [h]

/-- The constant numerator moment vanishes at every shifted anchor. -/
theorem shiftedNumeratorMoment_zero (D : ℤ) : shiftedNumeratorMoment 0 D = 0 := by
  rw [shiftedNumeratorMoment_eq_binomial]
  norm_num [Finset.sum_range_succ, rawMoment_zero]

/-- The first numerator moment is one, independently of the shifted anchor. -/
theorem shiftedNumeratorMoment_one (D : ℤ) : shiftedNumeratorMoment 1 D = 1 := by
  rw [shiftedNumeratorMoment_eq_binomial]
  norm_num [Finset.sum_range_succ, rawMoment_zero, rawMoment_one]

/-- The next coefficient detects both the signed shift and the raw-pole offset. -/
theorem shiftedNumeratorMoment_two (D : ℤ) :
    shiftedNumeratorMoment 2 D = 16 * (D : ℝ) - 23 := by
  rw [shiftedNumeratorMoment_eq_binomial]
  norm_num [Finset.sum_range_succ, rawMoment_zero, rawMoment_one, rawMoment_two]
  ring

end PiDisjunctivity.BBPAsymptotics
