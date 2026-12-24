/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.BBP.RationalPrefix
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
Wall-C avoiding rational-forcing models and mirror BBP representation (Cycle 9 Theorem 1.2).

This module formalizes:
1. The null-BBP Wall-C forcing `nullBBPFourRat` (`4 C(n)`), its exact integral representation
   `S_n^(4C) = ∫ z in 0..1, z^(8n+8) * (-K(z))`, strict positivity and upper bound
   `0 < S_n^(4C) < 1 / (2 * (8n + 9))`, zero-sum identity `∑ (4 C(j)) / 16^j = 0`, permanent
   avoidance in `(0, 1 / 40)` for `n ≥ 1`, and oddness of reduced denominators.
2. Exact all-`(h, ℓ)` prime-compression non-vanishing for `4 C(n)` and unconditional top-octave
   primorial divisibility for all primes `p ∈ (4n + 3, 8n + 7]`.
3. The non-telescoping, strictly positive, completely monotone avoiding Wall-C forcing
   `wallCFModelRat` (`F(n)`), its exact summation-by-parts identity, permanent avoidance in
   `(31 / 350, 11 / 21)`, and unconditional top-octave primorial divisibility for all primes
   `p ∈ (max 7 (4n + 7), 8n + 7]`.
4. The mirror BBP forcing `mirrorBBPRat` (`-A^-(n) = A(n) - 4 C(n)`), its `π`-sum identity,
   and its top-octave `3 mod 4` primorial divisibility (disjoint from `1 mod 4` primes).

This module establishes standalone properties of Wall-C rational-forcing models and asserts no
progress on `PiHexadecimalDisjunctivity` or universal visitation of the actual BBP orbit.
-/

public section

namespace PiDisjunctivity

/-! ### Exact definitions -/

/-- The rational null-BBP forcing `4 C(j)`. -/
@[expose] def nullBBPFourRat (j : ℕ) : ℚ :=
  4 / (8 * (j : ℚ) + 1) - 4 / (8 * (j : ℚ) + 2)
    - 2 / (8 * (j : ℚ) + 3) - 4 / (8 * (j : ℚ) + 4)
    - 1 / (8 * (j : ℚ) + 5) - 1 / (8 * (j : ℚ) + 6)
    + 1 / (2 * (8 * (j : ℚ) + 7))

/-- The scaled rational prefix `S_n^(4C)` of the null-BBP forcing `4 C(j)`. -/
@[expose] def nullBBPFourPartialSumRat (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1), (16 : ℚ) ^ (n - j) * nullBBPFourRat j

/-- The zero-initialized hexadecimal recurrence driven by `4 C(n)`. -/
@[expose] noncomputable def nullBBPFourRecurrence : ℕ → ℝ
  | 0 => 0
  | n + 1 => Int.fract (16 * nullBBPFourRecurrence n + (nullBBPFourRat n : ℝ))

/-- The rational integral kernel `K(z) = (z² - 4z + 2) / (2 (2 - z²)(z² - 2z + 2))`. -/
@[expose] noncomputable def nullBBPKernel (z : ℝ) : ℝ :=
  (z ^ 2 - 4 * z + 2) / (2 * (2 - z ^ 2) * (z ^ 2 - 2 * z + 2))

/-- The ordered residue weights `[4, -4, -2, -4, -1, -1, 1 / 2]` of `4 C(n)`. -/
@[expose] def nullBBPFourWeight : ℕ → ℚ
  | 1 => 4
  | 2 => -4
  | 3 => -2
  | 4 => -4
  | 5 => -1
  | 6 => -1
  | 7 => 1 / 2
  | _ => 0

/-- The prime-compression constant `C_{h, ℓ}^(4C)` for `4 C(n)`. -/
@[expose] def nullBBPFourCompressionConst (h ℓ : ℕ) : ℚ :=
  (match h with
    | 0 => 0
    | h' + 1 => 16 * nullBBPFourPartialSumRat h') +
    ∑ d ∈ Finset.Icc 1 ℓ, nullBBPFourWeight d / (8 * (h : ℚ) + d)

/-- The dipole base sequence `t(j) = 1 / ((8j + 1)(8j + 5))`. -/
@[expose] def wallCBaseTRat (j : ℕ) : ℚ :=
  1 / ((8 * (j : ℚ) + 1) * (8 * (j : ℚ) + 5))

/-- The non-telescoping avoiding Wall-C forcing `F(j) = (f(j) - C(j) + C(j + 1)) / 2`. -/
@[expose] def wallCFModelRat (j : ℕ) : ℚ :=
  (1 / 2 : ℚ) *
    ((16 / ((8 * (j : ℚ) + 1) * (8 * (j : ℚ) + 5)) -
      1 / ((8 * (j : ℚ) + 9) * (8 * (j : ℚ) + 13))) -
      nullBBPFourRat j / 4 + nullBBPFourRat (j + 1) / 4)

/-- The scaled rational prefix `S_n^(F)` of the avoiding Wall-C forcing `F(j)`. -/
@[expose] def wallCFPartialSumRat (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1), (16 : ℚ) ^ (n - j) * wallCFModelRat j

/-- The zero-initialized hexadecimal recurrence driven by `F(n)`. -/
@[expose] noncomputable def wallCFRecurrence : ℕ → ℝ
  | 0 => 0
  | n + 1 => Int.fract (16 * wallCFRecurrence n + (wallCFModelRat n : ℝ))

/-- The positive moment kernel of `F(j)` on `[0, 1]`. -/
@[expose] noncomputable def wallCFKernel (z : ℝ) : ℝ :=
  ((16 - z ^ 8) * (1 - z ^ 4) / 8) * (1 - (1 + z ^ 4) * nullBBPKernel z)

/-- The mirror BBP rational forcing `-A^-(j) = A(j) - 4 C(j)`. -/
@[expose] def mirrorBBPRat (j : ℕ) : ℚ :=
  4 / (8 * (j : ℚ) + 2) + 2 / (8 * (j : ℚ) + 3) +
    2 / (8 * (j : ℚ) + 4) - 1 / (2 * (8 * (j : ℚ) + 7))

/-- The scaled rational prefix `S_n^(-A^-)` of the mirror BBP forcing `-A^-(j)`. -/
@[expose] def mirrorBBPPartialSumRat (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1), (16 : ℚ) ^ (n - j) * mirrorBBPRat j

/-! ### Internal rational and ultrametric helpers -/

private theorem partialSum_zero (f : ℕ → ℚ) :
    (∑ j ∈ Finset.range 1, (16 : ℚ) ^ (0 - j) * f j) = f 0 := by
  simp

private theorem partialSum_succ (f : ℕ → ℚ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 2), (16 : ℚ) ^ (n + 1 - j) * f j) =
      16 * (∑ j ∈ Finset.range (n + 1), (16 : ℚ) ^ (n - j) * f j) + f (n + 1) := by
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.sub_self, pow_zero, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Nat.succ_sub hjn, pow_succ]
  ring

private theorem recurrence_succ_eq_fract_partialSum (f : ℕ → ℚ) (r : ℕ → ℝ)
    (hr0 : r 0 = 0)
    (hrs : ∀ n, r (n + 1) = Int.fract (16 * r n + (f n : ℝ))) (n : ℕ) :
    r (n + 1) =
      Int.fract ((∑ j ∈ Finset.range (n + 1), (16 : ℚ) ^ (n - j) * f j : ℚ) : ℝ) := by
  induction n with
  | zero =>
    rw [hrs 0, hr0, partialSum_zero]
    simp
  | succ n ih =>
    rw [hrs (n + 1), ih, partialSum_succ]
    rw [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
    apply Int.fract_eq_fract.mpr
    refine ⟨-16 *
      ⌊((∑ j ∈ Finset.range (n + 1), (16 : ℚ) ^ (n - j) * f j : ℚ) : ℝ)⌋, ?_⟩
    simp only [Int.fract, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
    ring

private theorem den_intCast_div_natCast_dvd (a : ℤ) (b : ℕ) :
    ((a : ℚ) / (b : ℚ)).den ∣ b := by
  apply Int.natCast_dvd_natCast.mp
  simpa only [Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd a (b : ℤ)

private theorem odd_den_add {a b : ℚ} (ha : Odd a.den) (hb : Odd b.den) :
    Odd (a + b).den :=
  Odd.of_dvd_nat (ha.mul hb) (Rat.add_den_dvd a b)

private theorem odd_den_sub {a b : ℚ} (ha : Odd a.den) (hb : Odd b.den) :
    Odd (a - b).den :=
  Odd.of_dvd_nat (ha.mul hb) (Rat.sub_den_dvd a b)

private theorem odd_den_div_nat (a : ℤ) {b : ℕ} (hb : Odd b) :
    Odd ((a : ℚ) / (b : ℚ)).den :=
  Odd.of_dvd_nat hb (den_intCast_div_natCast_dvd a b)

private theorem padicValRat_add_nonneg {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : 0 ≤ padicValRat p a) (hb : 0 ≤ padicValRat p b) :
    0 ≤ padicValRat p (a + b) := by
  by_cases hab : a + b = 0
  · rw [hab, padicValRat.zero]
  · exact le_trans (le_min ha hb) (padicValRat.min_le_padicValRat_add hab)

private theorem padicValRat_sub_nonneg {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : 0 ≤ padicValRat p a) (hb : 0 ≤ padicValRat p b) :
    0 ≤ padicValRat p (a - b) := by
  rw [sub_eq_add_neg]
  exact padicValRat_add_nonneg ha (by simpa only [padicValRat.neg] using hb)

private theorem padicValRat_sum_nonneg {ι : Type*} {p : ℕ} [Fact p.Prime]
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, 0 ≤ padicValRat p (f i)) :
    0 ≤ padicValRat p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [padicValRat.zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact padicValRat_add_nonneg (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem padicValRat_mul_nonneg {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : 0 ≤ padicValRat p a) (hb : 0 ≤ padicValRat p b) :
    0 ≤ padicValRat p (a * b) := by
  by_cases ha0 : a = 0
  · simp [ha0, padicValRat.zero]
  · by_cases hb0 : b = 0
    · simp [hb0, padicValRat.zero]
    · rw [padicValRat.mul ha0 hb0]
      linarith

private theorem padicValRat_int_div_nat_nonneg {p : ℕ} [Fact p.Prime]
    (a : ℤ) {b : ℕ} (hb : ¬ p ∣ b) :
    0 ≤ padicValRat p ((a : ℚ) / (b : ℚ)) := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb (dvd_zero p)
  by_cases ha : a = 0
  · simp [ha, padicValRat.zero]
  · rw [padicValRat.div (by exact_mod_cast ha) (by exact_mod_cast hb0),
      padicValRat.of_int, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd hb]
    simp

private theorem padicValRat_int_div_nat_eq_neg_one {p : ℕ} [Fact p.Prime]
    {a : ℤ} {b : ℕ} (ha : ¬ p ∣ a.natAbs) (hb1 : p ∣ b) (hb2 : ¬ p ^ 2 ∣ b) :
    padicValRat p ((a : ℚ) / (b : ℚ)) = -1 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha (by simp)
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb2 (dvd_zero _)
  have hma : padicValInt p a = 0 := by
    unfold padicValInt
    exact multiplicity_eq_zero_of_not_dvd ha
  have hmb : multiplicity p b = 1 := by
    have hge : 1 ≤ multiplicity p b := one_le_multiplicity_of_dvd hb0 hb1
    have hlt : multiplicity p b < 2 := by
      by_contra h
      push Not at h
      exact hb2 ((multiplicity_dvd_iff_le hb0).mpr h)
    omega
  rw [padicValRat.div (by exact_mod_cast ha0) (by exact_mod_cast hb0),
    padicValRat.of_int, padicValRat.of_nat, hma, hmb]
  norm_num

private theorem padicValRat_add_eq_neg_one_of_nonneg {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : padicValRat p a = -1) (hb : 0 ≤ padicValRat p b) :
    padicValRat p (a + b) = -1 := by
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, padicValRat.zero] at ha
    omega
  by_cases hb0 : b = 0
  · simpa [hb0] using ha
  · have hab : a + b ≠ 0 := by
      intro h
      have heq : a = -b := eq_neg_of_add_eq_zero_left h
      rw [heq, padicValRat.neg] at ha
      omega
    rw [padicValRat.add_eq_of_lt hab ha0 hb0 (by omega), ha]

private theorem padicValRat_pow_sixteen_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) :
    padicValRat p ((16 : ℚ) ^ k) = 0 := by
  have hp16 : ¬ p ∣ 16 := by
    intro h
    have hd : p ∣ 2 ^ 4 := by simpa using h
    have h2 : p ∣ 2 := (Fact.out : p.Prime).dvd_of_dvd_pow hd
    have hle := Nat.le_of_dvd (by norm_num) h2
    have hge := (Fact.out : p.Prime).two_le
    omega
  rw [padicValRat.pow,
    show (16 : ℚ) = ((16 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd hp16]
  simp

private theorem prime_dvd_den_of_padicValRat_lt_zero {p : ℕ} [Fact p.Prime] {q : ℚ}
    (hq : padicValRat p q < 0) : p ∣ q.den := by
  by_contra hnd
  have hm : multiplicity p q.den = 0 := multiplicity_eq_zero_of_not_dvd hnd
  unfold padicValRat at hq
  rw [hm] at hq
  omega

private theorem not_prime_dvd_den_of_padicValRat_nonneg {p : ℕ} [Fact p.Prime] {q : ℚ}
    (hq : 0 ≤ padicValRat p q) : ¬ p ∣ q.den := by
  intro hd
  have hpos : 0 < multiplicity p q.den :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_multiplicity_of_dvd q.den_nz hd)
  have hz := Rat.num_or_den_zero_padicVal q (Fact.out : p.Prime)
  unfold padicValRat at hq
  rcases hz with hn | hdn
  · rw [hn] at hq
    omega
  · omega

private theorem prod_primes_dvd_of_dvd (s : Finset ℕ) (D : ℕ)
    (hp : ∀ p ∈ s, p.Prime) (hd : ∀ p ∈ s, p ∣ D) :
    (∏ p ∈ s, p) ∣ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : a.Prime := hp a (Finset.mem_insert_self a s)
    have hcop : a.Coprime (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hq_prime : q.Prime := hp q (Finset.mem_insert_of_mem hq)
      have hne : a ≠ q := fun h => ha (h ▸ hq)
      exact (Nat.coprime_primes ha_prime hq_prime).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd
      (hd a (Finset.mem_insert_self a s))
      (ih (fun p hp' => hp p (Finset.mem_insert_of_mem hp'))
        (fun p hp' => hd p (Finset.mem_insert_of_mem hp')))

/-! ### Part 1: Exact `4 C(n)` integral, positivity, avoidance, zero-sum, and odd denominator -/

private theorem two_sub_sq_pos {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) : 0 < 2 - z ^ 2 := by
  linarith [pow_le_one₀ hz.1 hz.2 (n := 2)]

private theorem quad_pos (z : ℝ) : 0 < z ^ 2 - 2 * z + 2 := by
  nlinarith [sq_nonneg (z - 1)]

private theorem nullBBPKernel_continuousOn :
    ContinuousOn nullBBPKernel (Set.Icc (0 : ℝ) 1) := by
  refine (by fun_prop : Continuous (fun z : ℝ => z ^ 2 - 4 * z + 2)).continuousOn.div
    (by fun_prop : Continuous (fun z : ℝ =>
      2 * (2 - z ^ 2) * (z ^ 2 - 2 * z + 2))).continuousOn ?_
  intro z hz
  have h1 := two_sub_sq_pos hz
  have h2 := quad_pos z
  positivity

private theorem hasDerivAt_nullBBPKernelPrimitive (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun y : ℝ => (1 / 4 : ℝ) * Real.log (2 - y ^ 2) -
        (1 / 4 : ℝ) * Real.log (y ^ 2 - 2 * y + 2))
      (nullBBPKernel z) z := by
  have h1 : 0 < 2 - z ^ 2 := two_sub_sq_pos hz
  have h2 : 0 < z ^ 2 - 2 * z + 2 := quad_pos z
  have hd1 : HasDerivAt (fun y : ℝ => 2 - y ^ 2) (-(2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).const_sub 2
  have hd2 : HasDerivAt (fun y : ℝ => y ^ 2 - 2 * y + 2) (2 * z - 2) z := by
    simpa using ((hasDerivAt_pow 2 z).sub ((hasDerivAt_id z).const_mul 2)).add_const 2
  have h := ((hd1.log h1.ne').const_mul (1 / 4 : ℝ)).sub
    ((hd2.log h2.ne').const_mul (1 / 4 : ℝ))
  convert h using 1
  unfold nullBBPKernel
  field_simp (disch := linarith)
  ring

/-- The rational kernel `nullBBPKernel` has zero integral on `[0, 1]`. -/
theorem integral_nullBBPKernel_eq_zero :
    (∫ z in (0 : ℝ)..1, nullBBPKernel z) = 0 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1)
    (fun z hz => hasDerivAt_nullBBPKernelPrimitive z
      (by simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hz))
    (nullBBPKernel_continuousOn.intervalIntegrable_of_Icc (by norm_num))
  rw [hftc]
  norm_num

private theorem sixteen_sub_pow_eight_mul_nullBBPKernel (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (16 - z ^ 8) * nullBBPKernel z =
      4 - 4 * z - 2 * z ^ 2 - 4 * z ^ 3 - z ^ 4 - z ^ 5 + (1 / 2) * z ^ 6 := by
  have h1 : 0 < 2 - z ^ 2 := two_sub_sq_pos hz
  have h2 : 0 < z ^ 2 - 2 * z + 2 := quad_pos z
  unfold nullBBPKernel
  field_simp (disch := linarith)
  ring

/-- Exact integral representation for each coefficient `4 C(j)`. -/
theorem nullBBPFourRat_eq_integral (j : ℕ) :
    (nullBBPFourRat j : ℝ) =
      ∫ z in (0 : ℝ)..1, z ^ (8 * j) * (16 - z ^ 8) * nullBBPKernel z := by
  have hpoly :
      (∫ z in (0 : ℝ)..1,
        z ^ (8 * j) * (4 - 4 * z - 2 * z ^ 2 - 4 * z ^ 3 - z ^ 4 - z ^ 5 + (1 / 2) * z ^ 6)) =
        (nullBBPFourRat j : ℝ) := by
    have hp (k : ℕ) : IntervalIntegrable (fun z : ℝ => z ^ k) MeasureTheory.volume 0 1 :=
      (continuous_id.pow k).intervalIntegrable 0 1
    have hexp (z : ℝ) :
        z ^ (8 * j) * (4 - 4 * z - 2 * z ^ 2 - 4 * z ^ 3 - z ^ 4 - z ^ 5 + (1 / 2) * z ^ 6) =
          4 * z ^ (8 * j) - 4 * z ^ (8 * j + 1) - 2 * z ^ (8 * j + 2) - 4 * z ^ (8 * j + 3) -
            z ^ (8 * j + 4) - z ^ (8 * j + 5) + (1 / 2) * z ^ (8 * j + 6) := by
      simp only [pow_add]
      ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_add
          (((((hp _).const_mul 4).sub ((hp _).const_mul 4)).sub ((hp _).const_mul 2)).sub
            ((hp _).const_mul 4) |>.sub (hp _) |>.sub (hp _))
          ((hp _).const_mul (1 / 2)),
      intervalIntegral.integral_sub
          (((((hp _).const_mul 4).sub ((hp _).const_mul 4)).sub ((hp _).const_mul 2)).sub
            ((hp _).const_mul 4) |>.sub (hp _))
          (hp _),
      intervalIntegral.integral_sub
          (((((hp _).const_mul 4).sub ((hp _).const_mul 4)).sub ((hp _).const_mul 2)).sub
            ((hp _).const_mul 4))
          (hp _),
      intervalIntegral.integral_sub
          ((((hp _).const_mul 4).sub ((hp _).const_mul 4)).sub ((hp _).const_mul 2))
          ((hp _).const_mul 4),
      intervalIntegral.integral_sub
          (((hp _).const_mul 4).sub ((hp _).const_mul 4))
          ((hp _).const_mul 2),
      intervalIntegral.integral_sub ((hp _).const_mul 4) ((hp _).const_mul 4)]
    simp only [intervalIntegral.integral_const_mul, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    unfold nullBBPFourRat
    push_cast
    have h7 : (8 * (j : ℝ) + 7) ≠ 0 := by positivity
    rw [show (1 : ℝ) / (2 * (8 * (j : ℝ) + 7)) =
      (1 / 2 : ℝ) * (1 / (8 * (j : ℝ) + 7)) by field_simp]
    ring
  rw [← hpoly]
  apply intervalIntegral.integral_congr
  intro z hz
  dsimp only
  have hz' : z ∈ Set.Icc (0 : ℝ) 1 := by
    simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hz
  rw [mul_assoc, sixteen_sub_pow_eight_mul_nullBBPKernel z hz']

private theorem telescope_pow_sixteen_sub (z : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (16 : ℝ) ^ (n - j) * (z ^ (8 * j) * (16 - z ^ 8))) =
      (16 : ℝ) ^ (n + 1) - z ^ (8 * n + 8) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hshift :
        (∑ j ∈ Finset.range (n + 1),
            (16 : ℝ) ^ (n + 1 - j) * (z ^ (8 * j) * (16 - z ^ 8))) =
          16 * ∑ j ∈ Finset.range (n + 1),
            (16 : ℝ) ^ (n - j) * (z ^ (8 * j) * (16 - z ^ 8)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [Nat.succ_sub hjn, pow_succ]
      ring
    rw [hshift, ih]
    simp only [Nat.sub_self, pow_zero, one_mul, pow_succ, mul_add]
    ring

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1) :
    (∫ z in (0 : ℝ)..1, ∑ i ∈ s, f i z) = ∑ i ∈ s, ∫ z in (0 : ℝ)..1, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : IntervalIntegrable (f a) MeasureTheory.volume 0 1 :=
      hf a (Finset.mem_insert_self a s)
    have hfs : IntervalIntegrable (fun z => ∑ i ∈ s, f i z) MeasureTheory.volume 0 1 := by
      have hsub : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1 :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      clear ha ih hfa hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        simp_rw [Finset.sum_insert hb]
        exact (hsub b (Finset.mem_insert_self b t)).add
          (iht (fun i hi => hsub i (Finset.mem_insert_of_mem hi)))
    simp_rw [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add hfa hfs,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- **Exact integral representation for `S_n^(4C)`:**
`(nullBBPFourPartialSumRat n : ℝ) = ∫ z in 0..1, z ^ (8 * n + 8) * (-nullBBPKernel z)`. -/
theorem nullBBPFourPartialSum_eq_integral (n : ℕ) :
    (nullBBPFourPartialSumRat n : ℝ) =
      ∫ z in (0 : ℝ)..1, z ^ (8 * n + 8) * (-nullBBPKernel z) := by
  have hint_j (j : ℕ) :
      IntervalIntegrable
        (fun z : ℝ => (16 : ℝ) ^ (n - j) * (z ^ (8 * j) * (16 - z ^ 8) * nullBBPKernel z))
        MeasureTheory.volume 0 1 := by
    have hc : ContinuousOn
        (fun z : ℝ => (16 : ℝ) ^ (n - j) * (z ^ (8 * j) * (16 - z ^ 8) * nullBBPKernel z))
        (Set.Icc 0 1) :=
      continuousOn_const.mul
        (((by fun_prop : Continuous (fun z : ℝ => z ^ (8 * j) * (16 - z ^ 8))).continuousOn).mul
          nullBBPKernel_continuousOn)
    exact hc.intervalIntegrable_of_Icc (by norm_num)
  have hsum :
      (nullBBPFourPartialSumRat n : ℝ) =
        ∫ z in (0 : ℝ)..1,
          ∑ j ∈ Finset.range (n + 1),
            (16 : ℝ) ^ (n - j) * (z ^ (8 * j) * (16 - z ^ 8) * nullBBPKernel z) := by
    unfold nullBBPFourPartialSumRat
    push_cast
    simp_rw [nullBBPFourRat_eq_integral, ← intervalIntegral.integral_const_mul]
    exact (intervalIntegral_finset_sum _ _ (fun j _ => hint_j j)).symm
  rw [hsum]
  have hcongr :
      (∫ z in (0 : ℝ)..1,
        ∑ j ∈ Finset.range (n + 1),
          (16 : ℝ) ^ (n - j) * (z ^ (8 * j) * (16 - z ^ 8) * nullBBPKernel z)) =
        ∫ z in (0 : ℝ)..1, ((16 : ℝ) ^ (n + 1) - z ^ (8 * n + 8)) * nullBBPKernel z := by
    apply intervalIntegral.integral_congr
    intro z _
    dsimp only
    have hfactor :
        (∑ j ∈ Finset.range (n + 1),
          (16 : ℝ) ^ (n - j) * (z ^ (8 * j) * (16 - z ^ 8) * nullBBPKernel z)) =
          (∑ j ∈ Finset.range (n + 1),
            (16 : ℝ) ^ (n - j) * (z ^ (8 * j) * (16 - z ^ 8))) * nullBBPKernel z := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hfactor, telescope_pow_sixteen_sub]
  rw [hcongr]
  have hi1 : IntervalIntegrable
      (fun z : ℝ => (16 : ℝ) ^ (n + 1) * nullBBPKernel z) MeasureTheory.volume 0 1 :=
    (nullBBPKernel_continuousOn.intervalIntegrable_of_Icc (by norm_num)).const_mul _
  have hi2 : IntervalIntegrable
      (fun z : ℝ => z ^ (8 * n + 8) * nullBBPKernel z) MeasureTheory.volume 0 1 :=
    (((continuous_id.pow (8 * n + 8)).continuousOn).mul
      nullBBPKernel_continuousOn).intervalIntegrable_of_Icc (by norm_num)
  have hsplit :
      (fun z : ℝ => ((16 : ℝ) ^ (n + 1) - z ^ (8 * n + 8)) * nullBBPKernel z) =
        fun z : ℝ =>
          (16 : ℝ) ^ (n + 1) * nullBBPKernel z - z ^ (8 * n + 8) * nullBBPKernel z := by
    funext z
    ring
  rw [hsplit, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    integral_nullBBPKernel_eq_zero, mul_zero, zero_sub, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro z _
  ring

private theorem half_add_nullBBPKernel_eq (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) + nullBBPKernel z =
      ((1 - z) * (6 - 2 * z - z ^ 2 + z ^ 3)) /
        (2 * (2 - z ^ 2) * (z ^ 2 - 2 * z + 2)) := by
  have h1 : 0 < 2 - z ^ 2 := two_sub_sq_pos hz
  have h2 : 0 < z ^ 2 - 2 * z + 2 := quad_pos z
  unfold nullBBPKernel
  field_simp (disch := linarith)
  ring

private theorem half_add_nullBBPKernel_nonneg {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (1 / 2 : ℝ) + nullBBPKernel z := by
  rw [half_add_nullBBPKernel_eq z hz]
  have h1 : 0 < 2 - z ^ 2 := two_sub_sq_pos hz
  have h2 : 0 < z ^ 2 - 2 * z + 2 := quad_pos z
  have h3 : 0 ≤ 1 - z := by linarith [hz.2]
  have h4 : 0 ≤ 6 - 2 * z - z ^ 2 + z ^ 3 := by
    have hsq : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
    have hcb : 0 ≤ z ^ 3 := pow_nonneg hz.1 3
    linarith [hz.2]
  positivity

/-- Strict positivity and sharp upper bound `0 < S_n^(4C) < 1 / (2 * (8n + 9))` for all `n`. -/
theorem nullBBPFourPartialSum_pos_and_lt (n : ℕ) :
    0 < (nullBBPFourPartialSumRat n : ℝ) ∧
      (nullBBPFourPartialSumRat n : ℝ) < 1 / (2 * (8 * (n : ℝ) + 9)) := by
  rw [nullBBPFourPartialSum_eq_integral]
  constructor
  · let z0 : ℝ := 2 - Real.sqrt 2
    have hsq2_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hsq2_lt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hz0_pos : 0 < z0 := by dsimp [z0]; linarith
    have hz0_lt : z0 < 1 := by dsimp [z0]; linarith
    have hshift :
        (∫ z in (0 : ℝ)..1, z ^ (8 * n + 8) * (-nullBBPKernel z)) =
          ∫ z in (0 : ℝ)..1, (z ^ (8 * n + 8) - z0 ^ (8 * n + 8)) * (-nullBBPKernel z) := by
      have hi1 : IntervalIntegrable
          (fun z : ℝ => z ^ (8 * n + 8) * (-nullBBPKernel z)) MeasureTheory.volume 0 1 :=
        (((continuous_id.pow (8 * n + 8)).continuousOn).mul
          nullBBPKernel_continuousOn.neg).intervalIntegrable_of_Icc (by norm_num)
      have hi2 : IntervalIntegrable
          (fun z : ℝ => z0 ^ (8 * n + 8) * (-nullBBPKernel z)) MeasureTheory.volume 0 1 :=
        (nullBBPKernel_continuousOn.neg.intervalIntegrable_of_Icc (by norm_num)).const_mul _
      have heq :
          (fun z : ℝ => (z ^ (8 * n + 8) - z0 ^ (8 * n + 8)) * (-nullBBPKernel z)) =
            fun z : ℝ => z ^ (8 * n + 8) * (-nullBBPKernel z) -
              z0 ^ (8 * n + 8) * (-nullBBPKernel z) := by
        funext z
        ring
      rw [heq, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_neg, integral_nullBBPKernel_eq_zero, neg_zero, mul_zero,
        sub_zero]
    rw [hshift]
    have hcont : ContinuousOn
        (fun z : ℝ => (z ^ (8 * n + 8) - z0 ^ (8 * n + 8)) * (-nullBBPKernel z))
        (Set.Icc 0 1) :=
      (((continuous_id.pow (8 * n + 8)).sub continuous_const).continuousOn).mul
        nullBBPKernel_continuousOn.neg
    have hfactor (z : ℝ) :
        -(z ^ 2 - 4 * z + 2) = (z - z0) * (2 + Real.sqrt 2 - z) := by
      dsimp [z0]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hnonneg : ∀ z ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ (z ^ (8 * n + 8) - z0 ^ (8 * n + 8)) * (-nullBBPKernel z) := by
      intro z hz
      have hden : 0 < 2 * (2 - z ^ 2) * (z ^ 2 - 2 * z + 2) := by
        have h1 := two_sub_sq_pos hz
        have h2 := quad_pos z
        positivity
      have hpos2 : 0 < 2 + Real.sqrt 2 - z := by linarith [hz.2]
      have hrewrite :
          -nullBBPKernel z =
            ((z - z0) * (2 + Real.sqrt 2 - z)) / (2 * (2 - z ^ 2) * (z ^ 2 - 2 * z + 2)) := by
        unfold nullBBPKernel
        rw [← neg_div, hfactor z]
      rw [hrewrite, ← mul_div_assoc]
      apply div_nonneg _ hden.le
      rw [← mul_assoc]
      apply mul_nonneg _ hpos2.le
      rcases le_or_gt z z0 with hle | hgt
      · have hp : z ^ (8 * n + 8) ≤ z0 ^ (8 * n + 8) :=
          pow_le_pow_left₀ hz.1 hle (8 * n + 8)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hp) (sub_nonpos.mpr hle)
      · have hp : z0 ^ (8 * n + 8) ≤ z ^ (8 * n + 8) :=
          pow_le_pow_left₀ hz0_pos.le hgt.le (8 * n + 8)
        exact mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hgt.le)
    have hpos1 : 0 < ((1 : ℝ) ^ (8 * n + 8) - z0 ^ (8 * n + 8)) * (-nullBBPKernel 1) := by
      have hp : z0 ^ (8 * n + 8) < (1 : ℝ) ^ (8 * n + 8) :=
        pow_lt_pow_left₀ hz0_lt hz0_pos.le (by omega)
      have hk : -nullBBPKernel 1 = 1 / 2 := by
        unfold nullBBPKernel
        norm_num
      rw [hk]
      linarith
    exact intervalIntegral.integral_pos (by norm_num) hcont
      (fun z hz => hnonneg z (Set.Ioc_subset_Icc_self hz)) ⟨1, ⟨by norm_num, le_rfl⟩, hpos1⟩
  · have hhalf :
        (∫ z in (0 : ℝ)..1, z ^ (8 * n + 8) * (1 / 2 : ℝ)) =
          1 / (2 * (8 * (n : ℝ) + 9)) := by
      rw [intervalIntegral.integral_mul_const, integral_pow, one_pow,
        zero_pow (Nat.succ_ne_zero _), sub_zero]
      push_cast
      have h9 : (8 * (n : ℝ) + 9) ≠ 0 := by positivity
      field_simp
      ring
    rw [← hhalf, ← sub_pos]
    have hi1 : IntervalIntegrable
        (fun z : ℝ => z ^ (8 * n + 8) * (1 / 2 : ℝ)) MeasureTheory.volume 0 1 :=
      ((continuous_id.pow (8 * n + 8)).mul continuous_const).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable
        (fun z : ℝ => z ^ (8 * n + 8) * (-nullBBPKernel z)) MeasureTheory.volume 0 1 :=
      (((continuous_id.pow (8 * n + 8)).continuousOn).mul
        nullBBPKernel_continuousOn.neg).intervalIntegrable_of_Icc (by norm_num)
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hdiff :
        (fun z : ℝ => z ^ (8 * n + 8) * (1 / 2 : ℝ) - z ^ (8 * n + 8) * (-nullBBPKernel z)) =
          fun z : ℝ => z ^ (8 * n + 8) * ((1 / 2 : ℝ) + nullBBPKernel z) := by
      funext z
      ring
    rw [hdiff]
    have hcont : ContinuousOn
        (fun z : ℝ => z ^ (8 * n + 8) * ((1 / 2 : ℝ) + nullBBPKernel z)) (Set.Icc 0 1) :=
      ((continuous_id.pow (8 * n + 8)).continuousOn).mul
        (continuousOn_const.add nullBBPKernel_continuousOn)
    have hnonneg : ∀ z ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ z ^ (8 * n + 8) * ((1 / 2 : ℝ) + nullBBPKernel z) := fun z hz =>
      mul_nonneg (pow_nonneg hz.1 _) (half_add_nullBBPKernel_nonneg hz)
    have hpos_half :
        0 < ((1 / 2 : ℝ) ^ (8 * n + 8)) * ((1 / 2 : ℝ) + nullBBPKernel (1 / 2)) := by
      have hk : (1 / 2 : ℝ) + nullBBPKernel (1 / 2) = 39 / 70 := by
        unfold nullBBPKernel
        norm_num
      rw [hk]
      positivity
    exact intervalIntegral.integral_pos (by norm_num) hcont
      (fun z hz => hnonneg z (Set.Ioc_subset_Icc_self hz))
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hpos_half⟩

/-- Every rational prefix `nullBBPFourPartialSumRat n` is strictly positive. -/
theorem nullBBPFourPartialSumRat_pos (n : ℕ) : 0 < nullBBPFourPartialSumRat n := by
  exact_mod_cast (nullBBPFourPartialSum_pos_and_lt n).1

private theorem abs_nullBBPFourRat_le (j : ℕ) : |(nullBBPFourRat j : ℝ)| ≤ 17 := by
  have hle (c r : ℝ) (hc : 0 ≤ c) (hr : 1 ≤ r) :
      |c / (8 * (j : ℝ) + r)| ≤ c := by
    have hd : (1 : ℝ) ≤ 8 * (j : ℝ) + r := by
      linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [abs_of_nonneg (div_nonneg hc (by linarith))]
    exact div_le_self hc hd
  unfold nullBBPFourRat
  push_cast
  have h1 := hle 4 1 (by norm_num) (by norm_num)
  have h2 := hle 4 2 (by norm_num) (by norm_num)
  have h3 := hle 2 3 (by norm_num) (by norm_num)
  have h4 := hle 4 4 (by norm_num) (by norm_num)
  have h5 := hle 1 5 (by norm_num) (by norm_num)
  have h6 := hle 1 6 (by norm_num) (by norm_num)
  have h7 : |1 / (2 * (8 * (j : ℝ) + 7))| ≤ 1 := by
    have hd : (1 : ℝ) ≤ 2 * (8 * (j : ℝ) + 7) := by
      linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [abs_of_nonneg (div_nonneg (by norm_num) (by linarith))]
    exact div_le_self (by norm_num) hd
  have htri :
      |4 / (8 * (j : ℝ) + 1) - 4 / (8 * (j : ℝ) + 2) - 2 / (8 * (j : ℝ) + 3) -
          4 / (8 * (j : ℝ) + 4) - 1 / (8 * (j : ℝ) + 5) - 1 / (8 * (j : ℝ) + 6) +
          1 / (2 * (8 * (j : ℝ) + 7))| ≤
        |4 / (8 * (j : ℝ) + 1)| + |4 / (8 * (j : ℝ) + 2)| + |2 / (8 * (j : ℝ) + 3)| +
          |4 / (8 * (j : ℝ) + 4)| + |1 / (8 * (j : ℝ) + 5)| + |1 / (8 * (j : ℝ) + 6)| +
          |1 / (2 * (8 * (j : ℝ) + 7))| := by
    have t1 := abs_add_le
      (4 / (8 * (j : ℝ) + 1) - 4 / (8 * (j : ℝ) + 2) - 2 / (8 * (j : ℝ) + 3) -
        4 / (8 * (j : ℝ) + 4) - 1 / (8 * (j : ℝ) + 5) - 1 / (8 * (j : ℝ) + 6))
      (1 / (2 * (8 * (j : ℝ) + 7)))
    have t2 := abs_sub
      (4 / (8 * (j : ℝ) + 1) - 4 / (8 * (j : ℝ) + 2) - 2 / (8 * (j : ℝ) + 3) -
        4 / (8 * (j : ℝ) + 4) - 1 / (8 * (j : ℝ) + 5))
      (1 / (8 * (j : ℝ) + 6))
    have t3 := abs_sub
      (4 / (8 * (j : ℝ) + 1) - 4 / (8 * (j : ℝ) + 2) - 2 / (8 * (j : ℝ) + 3) -
        4 / (8 * (j : ℝ) + 4))
      (1 / (8 * (j : ℝ) + 5))
    have t4 := abs_sub
      (4 / (8 * (j : ℝ) + 1) - 4 / (8 * (j : ℝ) + 2) - 2 / (8 * (j : ℝ) + 3))
      (4 / (8 * (j : ℝ) + 4))
    have t5 := abs_sub
      (4 / (8 * (j : ℝ) + 1) - 4 / (8 * (j : ℝ) + 2))
      (2 / (8 * (j : ℝ) + 3))
    have t6 := abs_sub (4 / (8 * (j : ℝ) + 1)) (4 / (8 * (j : ℝ) + 2))
    linarith
  linarith

/-- The null-BBP series `∑ (4 C(j)) / 16^j` converges to `0`. -/
theorem nullBBPFour_hasSum_zero :
    HasSum (fun j : ℕ => (nullBBPFourRat j : ℝ) / (16 : ℝ) ^ j) 0 := by
  have hsumm : Summable (fun j : ℕ => (nullBBPFourRat j : ℝ) / (16 : ℝ) ^ j) := by
    apply Summable.of_norm_bounded (g := fun j : ℕ => 17 * (1 / (16 : ℝ)) ^ j)
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 17
    · intro j
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (16 : ℝ) ^ j)]
      calc
        |(nullBBPFourRat j : ℝ)| / (16 : ℝ) ^ j ≤ 17 / (16 : ℝ) ^ j :=
          div_le_div_of_nonneg_right (abs_nullBBPFourRat_le j) (by positivity)
        _ = 17 * (1 / (16 : ℝ)) ^ j := by rw [one_div_pow]; ring
  have hpart (n : ℕ) :
      (∑ j ∈ Finset.range (n + 1), (nullBBPFourRat j : ℝ) / (16 : ℝ) ^ j) =
        (nullBBPFourPartialSumRat n : ℝ) / (16 : ℝ) ^ n := by
    unfold nullBBPFourPartialSumRat
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [pow_sub₀ (16 : ℝ) (by norm_num : (16 : ℝ) ≠ 0) hjn]
    field_simp
  have htend0 : Filter.Tendsto
      (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), (nullBBPFourRat j : ℝ) / (16 : ℝ) ^ j)
      Filter.atTop (nhds 0) := by
    simp_rw [hpart]
    apply squeeze_zero
    · intro n
      exact div_nonneg (nullBBPFourPartialSum_pos_and_lt n).1.le (by positivity)
    · intro n
      have hlt := (nullBBPFourPartialSum_pos_and_lt n).2
      have h1 : (nullBBPFourPartialSumRat n : ℝ) ≤ 1 := by
        have hden : (1 : ℝ) ≤ 2 * (8 * (n : ℝ) + 9) := by
          linarith [Nat.cast_nonneg (α := ℝ) n]
        exact le_trans hlt.le (div_le_one_of_le₀ hden (by linarith))
      calc
        (nullBBPFourPartialSumRat n : ℝ) / (16 : ℝ) ^ n ≤ 1 / (16 : ℝ) ^ n :=
          div_le_div_of_nonneg_right h1 (by positivity)
        _ = (1 / (16 : ℝ)) ^ n := by rw [one_div_pow]
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htend_tsum : Filter.Tendsto
      (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), (nullBBPFourRat j : ℝ) / (16 : ℝ) ^ j)
      Filter.atTop (nhds (∑' j : ℕ, (nullBBPFourRat j : ℝ) / (16 : ℝ) ^ j)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hsumm.hasSum.tendsto_sum_nat
  have htsum_eq : (∑' j : ℕ, (nullBBPFourRat j : ℝ) / (16 : ℝ) ^ j) = 0 :=
    tendsto_nhds_unique htend_tsum htend0
  rw [← htsum_eq]
  exact hsumm.hasSum

/-- At every step `n`, `nullBBPFourRecurrence (n + 1)` equals the exact prefix `S_n^(4C)`. -/
theorem nullBBPFourRecurrence_succ_eq (n : ℕ) :
    nullBBPFourRecurrence (n + 1) = (nullBBPFourPartialSumRat n : ℝ) := by
  have hfr := recurrence_succ_eq_fract_partialSum nullBBPFourRat nullBBPFourRecurrence
    rfl (fun _ => rfl) n
  change nullBBPFourRecurrence (n + 1) = Int.fract (nullBBPFourPartialSumRat n : ℝ) at hfr
  rw [hfr]
  obtain ⟨hpos, hlt⟩ := nullBBPFourPartialSum_pos_and_lt n
  have hlt1 : (nullBBPFourPartialSumRat n : ℝ) < 1 := by
    have hden : (1 : ℝ) < 2 * (8 * (n : ℝ) + 9) := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact hlt.trans ((div_lt_one (by linarith)).mpr hden)
  exact Int.fract_eq_self.mpr ⟨hpos.le, hlt1⟩

/-- The `4 C(n)` recurrence permanently stays in `(0, 1 / 40)` for all `n ≥ 1`. -/
theorem nullBBPFourRecurrence_avoids (n : ℕ) (hn : 1 ≤ n) :
    nullBBPFourRecurrence (n + 1) ∈ Set.Ioo (0 : ℝ) (1 / 40) := by
  rw [nullBBPFourRecurrence_succ_eq]
  obtain ⟨hpos, hlt⟩ := nullBBPFourPartialSum_pos_and_lt n
  refine ⟨hpos, ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h1 : nullBBPFourPartialSumRat 1 < (1 / 40 : ℚ) := by
      norm_num [nullBBPFourPartialSumRat, nullBBPFourRat, Finset.sum_range_succ]
    have h1R : (nullBBPFourPartialSumRat 1 : ℝ) < ((1 / 40 : ℚ) : ℝ) := Rat.cast_lt.mpr h1
    simpa using h1R
  · have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hden : (40 : ℝ) < 2 * (8 * (n : ℝ) + 9) := by linarith
    have hbound : 1 / (2 * (8 * (n : ℝ) + 9)) < 1 / 40 :=
      one_div_lt_one_div_of_lt (by norm_num) hden
    exact hlt.trans hbound

/-- The first positive iterate of the `4 C(n)` recurrence lies in `(0, 1 / 18)`. -/
theorem nullBBPFourRecurrence_one_mem_Ioo :
    nullBBPFourRecurrence 1 ∈ Set.Ioo (0 : ℝ) (1 / 18) := by
  rw [nullBBPFourRecurrence_succ_eq 0]
  obtain ⟨h1, h2⟩ := nullBBPFourPartialSum_pos_and_lt 0
  refine ⟨h1, ?_⟩
  norm_num at h2
  linarith

private theorem nullBBPFourRat_eq_odd_terms (j : ℕ) :
    nullBBPFourRat j =
      ((4 : ℤ) : ℚ) / ((8 * j + 1 : ℕ) : ℚ) -
      ((2 : ℤ) : ℚ) / ((4 * j + 1 : ℕ) : ℚ) -
      ((2 : ℤ) : ℚ) / ((8 * j + 3 : ℕ) : ℚ) -
      ((1 : ℤ) : ℚ) / ((2 * j + 1 : ℕ) : ℚ) -
      ((1 : ℤ) : ℚ) / ((8 * j + 5 : ℕ) : ℚ) -
      ((2 * (j + 1) : ℤ) : ℚ) / (((4 * j + 3) * (8 * j + 7) : ℕ) : ℚ) := by
  unfold nullBBPFourRat
  push_cast
  have h1 : (8 * (j : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (8 * (j : ℚ) + 2) ≠ 0 := by positivity
  have h2' : (4 * (j : ℚ) + 1) ≠ 0 := by positivity
  have h3 : (8 * (j : ℚ) + 3) ≠ 0 := by positivity
  have h4 : (8 * (j : ℚ) + 4) ≠ 0 := by positivity
  have h4' : (2 * (j : ℚ) + 1) ≠ 0 := by positivity
  have h5 : (8 * (j : ℚ) + 5) ≠ 0 := by positivity
  have h6 : (8 * (j : ℚ) + 6) ≠ 0 := by positivity
  have h6' : (4 * (j : ℚ) + 3) ≠ 0 := by positivity
  have h7 : (8 * (j : ℚ) + 7) ≠ 0 := by positivity
  field_simp [h1, h2, h2', h3, h4, h4', h5, h6, h6', h7]
  ring

/-- Every coefficient `4 C(j)` has an odd reduced denominator (lies in `ℤ_(2)`). -/
theorem nullBBPFourRat_den_odd (j : ℕ) : Odd (nullBBPFourRat j).den := by
  rw [nullBBPFourRat_eq_odd_terms]
  have o1 : Odd (8 * j + 1) := ⟨4 * j, by ring⟩
  have o2 : Odd (4 * j + 1) := ⟨2 * j, by ring⟩
  have o3 : Odd (8 * j + 3) := ⟨4 * j + 1, by ring⟩
  have o4 : Odd (2 * j + 1) := ⟨j, by ring⟩
  have o5 : Odd (8 * j + 5) := ⟨4 * j + 2, by ring⟩
  have o6 : Odd ((4 * j + 3) * (8 * j + 7)) :=
    Odd.mul ⟨2 * j + 1, by ring⟩ ⟨4 * j + 3, by ring⟩
  exact odd_den_sub
    (odd_den_sub
      (odd_den_sub
        (odd_den_sub
          (odd_den_sub (odd_den_div_nat _ o1) (odd_den_div_nat _ o2))
          (odd_den_div_nat _ o3))
        (odd_den_div_nat _ o4))
      (odd_den_div_nat _ o5))
    (odd_den_div_nat _ o6)

private theorem odd_den_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, Odd (f i).den) : Odd (∑ i ∈ s, f i).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact odd_den_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Every reduced prefix denominator of `S_n^(4C)` is odd. -/
theorem nullBBPFourPartialSumRat_den_odd (n : ℕ) : Odd (nullBBPFourPartialSumRat n).den := by
  unfold nullBBPFourPartialSumRat
  apply odd_den_finset_sum
  intro j _
  have h := Rat.mul_den_dvd ((16 : ℚ) ^ (n - j)) (nullBBPFourRat j)
  have hpow : ((16 : ℚ) ^ (n - j)).den = 1 := by
    rw [show (16 : ℚ) ^ (n - j) = ((16 ^ (n - j) : ℕ) : ℚ) by norm_cast]
    simp
  rw [hpow, one_mul] at h
  exact Odd.of_dvd_nat (nullBBPFourRat_den_odd j) h

/-! ### Part 2: Prime-compression non-vanishing and top-octave primorial for `4 C(n)` -/

private theorem nullBBPFourCompressionConst_seven (h : ℕ) :
    nullBBPFourCompressionConst h 7 = nullBBPFourPartialSumRat h := by
  have hsum :
      (∑ d ∈ Finset.Icc 1 7, nullBBPFourWeight d / (8 * (h : ℚ) + d)) =
        nullBBPFourRat h := by
    have hIcc : Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} := by decide
    rw [hIcc]
    simp only [Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, or_self,
      not_false_eq_true, Finset.sum_insert, Nat.cast_one, Nat.reduceEqDiff, Nat.cast_ofNat,
      Finset.sum_singleton, nullBBPFourWeight, nullBBPFourRat]
    have h7 : (8 * (h : ℚ) + 7) ≠ 0 := by positivity
    rw [show (1 : ℚ) / (2 * (8 * (h : ℚ) + 7)) =
      (1 / 2 : ℚ) / (8 * (h : ℚ) + 7) by field_simp]
    ring
  cases h with
  | zero =>
    simp only [nullBBPFourCompressionConst, zero_add, hsum, nullBBPFourPartialSumRat,
      partialSum_zero]
  | succ h' =>
    simp only [nullBBPFourCompressionConst, hsum]
    exact (partialSum_succ nullBBPFourRat h').symm

private theorem nullBBPFourCompressionConst_succ_step (h ℓ : ℕ) :
    nullBBPFourCompressionConst h (ℓ + 1) =
      nullBBPFourCompressionConst h ℓ +
        nullBBPFourWeight (ℓ + 1) / (8 * (h : ℚ) + (ℓ + 1 : ℕ)) := by
  unfold nullBBPFourCompressionConst
  rw [show Finset.Icc 1 (ℓ + 1) = insert (ℓ + 1) (Finset.Icc 1 ℓ) by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega, Finset.sum_insert (by simp)]
  ring

/-- Every prime-compression constant `C_{h, ℓ}^(4C)` is strictly nonzero for `1 ≤ ℓ ≤ 7`,
and for `ℓ = 0, h ≥ 1`. -/
theorem nullBBPFourCompressionConst_ne_zero (h ℓ : ℕ)
    (hℓ : (1 ≤ ℓ ∧ ℓ ≤ 7) ∨ (ℓ = 0 ∧ 1 ≤ h)) :
    nullBBPFourCompressionConst h ℓ ≠ 0 := by
  rcases hℓ with ⟨h1, h7⟩ | ⟨rfl, hh⟩
  · have hS_pos : (0 : ℚ) < nullBBPFourPartialSumRat h := nullBBPFourPartialSumRat_pos h
    have hS_lt : nullBBPFourPartialSumRat h < 1 / (2 * (8 * (h : ℚ) + 7)) := by
      have hR := (nullBBPFourPartialSum_pos_and_lt h).2
      have hcomp : 1 / (2 * (8 * (h : ℝ) + 9)) < 1 / (2 * (8 * (h : ℝ) + 7)) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have hltR : (nullBBPFourPartialSumRat h : ℝ) <
          ((1 / (2 * (8 * (h : ℚ) + 7)) : ℚ) : ℝ) := by
        push_cast
        exact hR.trans hcomp
      exact Rat.cast_lt.mp hltR
    have h7eq : nullBBPFourCompressionConst h 7 = nullBBPFourPartialSumRat h :=
      nullBBPFourCompressionConst_seven h
    have h6eq : nullBBPFourCompressionConst h 6 =
        nullBBPFourPartialSumRat h - 1 / (2 * (8 * (h : ℚ) + 7)) := by
      have hstep := nullBBPFourCompressionConst_succ_step h 6
      rw [h7eq] at hstep
      norm_num [nullBBPFourWeight] at hstep
      have hdiv : (1 / 2 : ℚ) / (8 * (h : ℚ) + 7) = 1 / (2 * (8 * (h : ℚ) + 7)) := by
        have : (8 * (h : ℚ) + 7) ≠ 0 := by positivity
        field_simp
      linarith
    have h5eq : nullBBPFourCompressionConst h 5 =
        nullBBPFourCompressionConst h 6 + 1 / (8 * (h : ℚ) + 6) := by
      have hstep := nullBBPFourCompressionConst_succ_step h 5
      norm_num [nullBBPFourWeight] at hstep
      have hdiv : (-1 : ℚ) / (8 * (h : ℚ) + 6) = -(1 / (8 * (h : ℚ) + 6)) := by ring
      linarith
    have h5pos : 0 < nullBBPFourCompressionConst h 5 := by
      rw [h5eq, h6eq]
      have hdiff : (0 : ℚ) < 1 / (8 * (h : ℚ) + 6) - 1 / (2 * (8 * (h : ℚ) + 7)) := by
        have h6 : (0 : ℚ) < 8 * (h : ℚ) + 6 := by positivity
        rw [sub_pos]
        exact one_div_lt_one_div_of_lt h6 (by linarith)
      linarith
    have h4pos : 0 < nullBBPFourCompressionConst h 4 := by
      have hstep := nullBBPFourCompressionConst_succ_step h 4
      norm_num [nullBBPFourWeight] at hstep
      have hdiv : (-1 : ℚ) / (8 * (h : ℚ) + 5) = -(1 / (8 * (h : ℚ) + 5)) := by ring
      have hterm : (0 : ℚ) < 1 / (8 * (h : ℚ) + 5) := by positivity
      linarith
    have h3pos : 0 < nullBBPFourCompressionConst h 3 := by
      have hstep := nullBBPFourCompressionConst_succ_step h 3
      norm_num [nullBBPFourWeight] at hstep
      have hdiv : (-4 : ℚ) / (8 * (h : ℚ) + 4) = -(4 / (8 * (h : ℚ) + 4)) := by ring
      have hterm : (0 : ℚ) < 4 / (8 * (h : ℚ) + 4) := by positivity
      linarith
    have h2pos : 0 < nullBBPFourCompressionConst h 2 := by
      have hstep := nullBBPFourCompressionConst_succ_step h 2
      norm_num [nullBBPFourWeight] at hstep
      have hdiv : (-2 : ℚ) / (8 * (h : ℚ) + 3) = -(2 / (8 * (h : ℚ) + 3)) := by ring
      have hterm : (0 : ℚ) < 2 / (8 * (h : ℚ) + 3) := by positivity
      linarith
    have h1pos : 0 < nullBBPFourCompressionConst h 1 := by
      have hstep := nullBBPFourCompressionConst_succ_step h 1
      norm_num [nullBBPFourWeight] at hstep
      have hdiv : (-4 : ℚ) / (8 * (h : ℚ) + 2) = -(4 / (8 * (h : ℚ) + 2)) := by ring
      have hterm : (0 : ℚ) < 4 / (8 * (h : ℚ) + 2) := by positivity
      linarith
    interval_cases ℓ
    · exact h1pos.ne'
    · exact h2pos.ne'
    · exact h3pos.ne'
    · exact h4pos.ne'
    · exact h5pos.ne'
    · rw [h6eq]
      exact (sub_neg.mpr hS_lt).ne
    · rw [h7eq]
      exact hS_pos.ne'
  · cases h with
    | zero => omega
    | succ h' =>
      have hpos : (0 : ℚ) < 16 * nullBBPFourPartialSumRat h' :=
        mul_pos (by norm_num) (nullBBPFourPartialSumRat_pos h')
      simpa [nullBBPFourCompressionConst] using hpos.ne'

private theorem top_octave_dvd_iff_eq {n p j r : ℕ} (hlo : 4 * n + 3 < p)
    (hj : j ≤ n) (hr1 : 1 ≤ r) (hr7 : r ≤ 7) :
    p ∣ 8 * j + r ↔ 8 * j + r = p := by
  constructor
  · rintro ⟨k, hk⟩
    have hk0 : k ≠ 0 := by
      rintro rfl
      omega
    have hk2 : k < 2 := by nlinarith
    have hk1 : k = 1 := by omega
    rw [hk1, mul_one] at hk
    exact hk
  · intro heq
    rw [heq]

private theorem padicValRat_nullBBPFourRat_nonneg_of_ne {n p j : ℕ} [Fact p.Prime]
    (hlo : 4 * n + 3 < p) (hj : j ≤ n) (hne : j ≠ p / 8) :
    0 ≤ padicValRat p (nullBBPFourRat j) := by
  have hp5 : 5 ≤ p := by
    have hp := (Fact.out : p.Prime)
    have h3 : 3 < p := by omega
    have hne4 : p ≠ 4 := by
      rintro rfl
      norm_num at hp
    omega
  have hp2 : p ≠ 2 := by omega
  have hnd (r : ℕ) (hr1 : 1 ≤ r) (hr7 : r ≤ 7) : ¬ p ∣ 8 * j + r := by
    rw [top_octave_dvd_iff_eq hlo hj hr1 hr7]
    intro heq
    have : j = p / 8 := by omega
    exact hne this
  have hnd7 : ¬ p ∣ 2 * (8 * j + 7) := by
    intro h
    rcases (Fact.out : p.Prime).dvd_mul.mp h with h2 | h7
    · have := Nat.le_of_dvd (by norm_num) h2
      omega
    · exact hnd 7 (by omega) (by omega) h7
  have hterm (a : ℤ) (b : ℕ) (hb : ¬ p ∣ b) : 0 ≤ padicValRat p ((a : ℚ) / (b : ℚ)) :=
    padicValRat_int_div_nat_nonneg a hb
  have hrewrite :
      nullBBPFourRat j =
        ((4 : ℤ) : ℚ) / ((8 * j + 1 : ℕ) : ℚ) -
        ((4 : ℤ) : ℚ) / ((8 * j + 2 : ℕ) : ℚ) -
        ((2 : ℤ) : ℚ) / ((8 * j + 3 : ℕ) : ℚ) -
        ((4 : ℤ) : ℚ) / ((8 * j + 4 : ℕ) : ℚ) -
        ((1 : ℤ) : ℚ) / ((8 * j + 5 : ℕ) : ℚ) -
        ((1 : ℤ) : ℚ) / ((8 * j + 6 : ℕ) : ℚ) +
        ((1 : ℤ) : ℚ) / ((2 * (8 * j + 7) : ℕ) : ℚ) := by
    unfold nullBBPFourRat
    push_cast
    ring
  rw [hrewrite]
  exact padicValRat_add_nonneg
    (padicValRat_sub_nonneg
      (padicValRat_sub_nonneg
        (padicValRat_sub_nonneg
          (padicValRat_sub_nonneg
            (padicValRat_sub_nonneg
              (hterm 4 _ (hnd 1 (by omega) (by omega)))
              (hterm 4 _ (hnd 2 (by omega) (by omega))))
            (hterm 2 _ (hnd 3 (by omega) (by omega))))
          (hterm 4 _ (hnd 4 (by omega) (by omega))))
        (hterm 1 _ (hnd 5 (by omega) (by omega))))
      (hterm 1 _ (hnd 6 (by omega) (by omega))))
    (hterm 1 _ hnd7)

private theorem padicValRat_nullBBPFourRat_at_div8 {n p : ℕ} [Fact p.Prime]
    (hlo : 4 * n + 3 < p) (hhi : p ≤ 8 * n + 7) :
    padicValRat p (nullBBPFourRat (p / 8)) = -1 := by
  set j0 := p / 8
  have hj0 : j0 ≤ n := by omega
  have hp : p.Prime := Fact.out
  have hp5 : 5 ≤ p := by
    have h3 : 3 < p := by omega
    have hne4 : p ≠ 4 := by
      rintro rfl
      norm_num at hp
    omega
  have hp_odd : p % 2 = 1 := by
    have hnd2 : ¬ 2 ∣ p := by
      intro h
      rcases (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h with rfl
      omega
    omega
  have hmod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have hnd (r : ℕ) (hr1 : 1 ≤ r) (hr7 : r ≤ 7) (hne : r ≠ p % 8) : ¬ p ∣ 8 * j0 + r := by
    rw [top_octave_dvd_iff_eq hlo hj0 hr1 hr7]
    omega
  have hnd7 (hne : 7 ≠ p % 8) : ¬ p ∣ 2 * (8 * j0 + 7) := by
    intro h
    rcases hp.dvd_mul.mp h with h2 | h7
    · have := Nat.le_of_dvd (by norm_num) h2
      omega
    · exact hnd 7 (by omega) (by omega) hne h7
  have hnp2 : ¬ p ^ 2 ∣ p := by
    intro h
    have hle := Nat.le_of_dvd (by omega : 0 < p) h
    nlinarith
  have hnp2_2p : ¬ p ^ 2 ∣ 2 * p := by
    intro h
    have hle := Nat.le_of_dvd (by omega : 0 < 2 * p) h
    nlinarith
  have hna (a : ℤ) (ha1 : 0 < a.natAbs) (ha4 : a.natAbs ≤ 4) : ¬ p ∣ a.natAbs := by
    intro h
    have := Nat.le_of_dvd ha1 h
    omega
  have hterm (a : ℤ) (b : ℕ) (hb : ¬ p ∣ b) : 0 ≤ padicValRat p ((a : ℚ) / (b : ℚ)) :=
    padicValRat_int_div_nat_nonneg a hb
  rcases hmod8 with hm | hm | hm | hm
  · have hsplit :
        nullBBPFourRat j0 =
          ((4 : ℤ) : ℚ) / ((8 * j0 + 1 : ℕ) : ℚ) +
          (-(((4 : ℤ) : ℚ) / ((8 * j0 + 2 : ℕ) : ℚ)) -
            ((2 : ℤ) : ℚ) / ((8 * j0 + 3 : ℕ) : ℚ) -
            ((4 : ℤ) : ℚ) / ((8 * j0 + 4 : ℕ) : ℚ) -
            ((1 : ℤ) : ℚ) / ((8 * j0 + 5 : ℕ) : ℚ) -
            ((1 : ℤ) : ℚ) / ((8 * j0 + 6 : ℕ) : ℚ) +
            ((1 : ℤ) : ℚ) / ((2 * (8 * j0 + 7) : ℕ) : ℚ)) := by
      unfold nullBBPFourRat; push_cast; ring
    rw [hsplit]
    apply padicValRat_add_eq_neg_one_of_nonneg
    · have heq : 8 * j0 + 1 = p := by omega
      rw [heq]
      exact padicValRat_int_div_nat_eq_neg_one (hna 4 (by decide) (by decide)) dvd_rfl hnp2
    · exact padicValRat_add_nonneg
        (padicValRat_sub_nonneg
          (padicValRat_sub_nonneg
            (padicValRat_sub_nonneg
              (padicValRat_sub_nonneg
                (by
                  simpa [padicValRat.neg] using
                    hterm 4 _ (hnd 2 (by omega) (by omega) (by omega)))
                (hterm 2 _ (hnd 3 (by omega) (by omega) (by omega))))
              (hterm 4 _ (hnd 4 (by omega) (by omega) (by omega))))
            (hterm 1 _ (hnd 5 (by omega) (by omega) (by omega))))
          (hterm 1 _ (hnd 6 (by omega) (by omega) (by omega))))
        (hterm 1 _ (hnd7 (by omega)))
  · have hsplit :
        nullBBPFourRat j0 =
          ((-2 : ℤ) : ℚ) / ((8 * j0 + 3 : ℕ) : ℚ) +
          (((4 : ℤ) : ℚ) / ((8 * j0 + 1 : ℕ) : ℚ) -
            ((4 : ℤ) : ℚ) / ((8 * j0 + 2 : ℕ) : ℚ) -
            ((4 : ℤ) : ℚ) / ((8 * j0 + 4 : ℕ) : ℚ) -
            ((1 : ℤ) : ℚ) / ((8 * j0 + 5 : ℕ) : ℚ) -
            ((1 : ℤ) : ℚ) / ((8 * j0 + 6 : ℕ) : ℚ) +
            ((1 : ℤ) : ℚ) / ((2 * (8 * j0 + 7) : ℕ) : ℚ)) := by
      unfold nullBBPFourRat; push_cast; ring
    rw [hsplit]
    apply padicValRat_add_eq_neg_one_of_nonneg
    · have heq : 8 * j0 + 3 = p := by omega
      rw [heq]
      exact padicValRat_int_div_nat_eq_neg_one (hna (-2) (by decide) (by decide)) dvd_rfl hnp2
    · exact padicValRat_add_nonneg
        (padicValRat_sub_nonneg
          (padicValRat_sub_nonneg
            (padicValRat_sub_nonneg
              (padicValRat_sub_nonneg
                (hterm 4 _ (hnd 1 (by omega) (by omega) (by omega)))
                (hterm 4 _ (hnd 2 (by omega) (by omega) (by omega))))
              (hterm 4 _ (hnd 4 (by omega) (by omega) (by omega))))
            (hterm 1 _ (hnd 5 (by omega) (by omega) (by omega))))
          (hterm 1 _ (hnd 6 (by omega) (by omega) (by omega))))
        (hterm 1 _ (hnd7 (by omega)))
  · have hsplit :
        nullBBPFourRat j0 =
          ((-1 : ℤ) : ℚ) / ((8 * j0 + 5 : ℕ) : ℚ) +
          (((4 : ℤ) : ℚ) / ((8 * j0 + 1 : ℕ) : ℚ) -
            ((4 : ℤ) : ℚ) / ((8 * j0 + 2 : ℕ) : ℚ) -
            ((2 : ℤ) : ℚ) / ((8 * j0 + 3 : ℕ) : ℚ) -
            ((4 : ℤ) : ℚ) / ((8 * j0 + 4 : ℕ) : ℚ) -
            ((1 : ℤ) : ℚ) / ((8 * j0 + 6 : ℕ) : ℚ) +
            ((1 : ℤ) : ℚ) / ((2 * (8 * j0 + 7) : ℕ) : ℚ)) := by
      unfold nullBBPFourRat; push_cast; ring
    rw [hsplit]
    apply padicValRat_add_eq_neg_one_of_nonneg
    · have heq : 8 * j0 + 5 = p := by omega
      rw [heq]
      exact padicValRat_int_div_nat_eq_neg_one (hna (-1) (by decide) (by decide)) dvd_rfl hnp2
    · exact padicValRat_add_nonneg
        (padicValRat_sub_nonneg
          (padicValRat_sub_nonneg
            (padicValRat_sub_nonneg
              (padicValRat_sub_nonneg
                (hterm 4 _ (hnd 1 (by omega) (by omega) (by omega)))
                (hterm 4 _ (hnd 2 (by omega) (by omega) (by omega))))
              (hterm 2 _ (hnd 3 (by omega) (by omega) (by omega))))
            (hterm 4 _ (hnd 4 (by omega) (by omega) (by omega))))
          (hterm 1 _ (hnd 6 (by omega) (by omega) (by omega))))
        (hterm 1 _ (hnd7 (by omega)))
  · have hsplit :
        nullBBPFourRat j0 =
          ((1 : ℤ) : ℚ) / ((2 * (8 * j0 + 7) : ℕ) : ℚ) +
          (((4 : ℤ) : ℚ) / ((8 * j0 + 1 : ℕ) : ℚ) -
            ((4 : ℤ) : ℚ) / ((8 * j0 + 2 : ℕ) : ℚ) -
            ((2 : ℤ) : ℚ) / ((8 * j0 + 3 : ℕ) : ℚ) -
            ((4 : ℤ) : ℚ) / ((8 * j0 + 4 : ℕ) : ℚ) -
            ((1 : ℤ) : ℚ) / ((8 * j0 + 5 : ℕ) : ℚ) -
            ((1 : ℤ) : ℚ) / ((8 * j0 + 6 : ℕ) : ℚ)) := by
      unfold nullBBPFourRat; push_cast; ring
    rw [hsplit]
    apply padicValRat_add_eq_neg_one_of_nonneg
    · have heq : 2 * (8 * j0 + 7) = 2 * p := by omega
      rw [heq]
      exact padicValRat_int_div_nat_eq_neg_one (hna 1 (by decide) (by decide))
        (dvd_mul_left p 2) hnp2_2p
    · exact padicValRat_sub_nonneg
        (padicValRat_sub_nonneg
          (padicValRat_sub_nonneg
            (padicValRat_sub_nonneg
              (padicValRat_sub_nonneg
                (hterm 4 _ (hnd 1 (by omega) (by omega) (by omega)))
                (hterm 4 _ (hnd 2 (by omega) (by omega) (by omega))))
              (hterm 2 _ (hnd 3 (by omega) (by omega) (by omega))))
            (hterm 4 _ (hnd 4 (by omega) (by omega) (by omega))))
          (hterm 1 _ (hnd 5 (by omega) (by omega) (by omega))))
        (hterm 1 _ (hnd 6 (by omega) (by omega) (by omega)))

private theorem padicValRat_nullBBPFourPartialSumRat_of_top_octave {n p : ℕ} [Fact p.Prime]
    (hlo : 4 * n + 3 < p) (hhi : p ≤ 8 * n + 7) :
    padicValRat p (nullBBPFourPartialSumRat n) = -1 := by
  have hp2 : p ≠ 2 := by omega
  set j0 := p / 8
  have hj0_mem : j0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  unfold nullBBPFourPartialSumRat
  rw [← Finset.add_sum_erase _ _ hj0_mem]
  apply padicValRat_add_eq_neg_one_of_nonneg
  · have hcj0 : padicValRat p (nullBBPFourRat j0) = -1 :=
      padicValRat_nullBBPFourRat_at_div8 hlo hhi
    have hcne : nullBBPFourRat j0 ≠ 0 := by
      intro h
      rw [h, padicValRat.zero] at hcj0
      omega
    rw [padicValRat.mul (by positivity) hcne,
      padicValRat_pow_sixteen_eq_zero hp2, hcj0, zero_add]
  · apply padicValRat_sum_nonneg
    intro j hj
    have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
    exact padicValRat_mul_nonneg
      (by rw [padicValRat_pow_sixteen_eq_zero hp2])
      (padicValRat_nullBBPFourRat_nonneg_of_ne hlo hjn hne)

/-- **Unconditional top-octave prime survival for `4 C(n)`:**
Every prime `p ∈ (4n + 3, 8n + 7]` (both `1 mod 4` and `3 mod 4`) divides the reduced
denominator `(nullBBPFourPartialSumRat n).den`. -/
theorem prime_dvd_nullBBPFourPartialSumRat_den_of_top_octave (n p : ℕ)
    (hp : p.Prime) (hlo : 4 * n + 3 < p) (hhi : p ≤ 8 * n + 7) :
    p ∣ (nullBBPFourPartialSumRat n).den := by
  have : Fact p.Prime := ⟨hp⟩
  exact prime_dvd_den_of_padicValRat_lt_zero
    (by rw [padicValRat_nullBBPFourPartialSumRat_of_top_octave hlo hhi]; norm_num)

/-- Unconditional top-octave primorial divisibility for `4 C(n)`. -/
theorem prod_top_octave_primes_dvd_nullBBPFourPartialSumRat_den (n : ℕ) :
    (∏ p ∈ (Finset.Ioc (4 * n + 3) (8 * n + 7)).filter Nat.Prime, p) ∣
      (nullBBPFourPartialSumRat n).den := by
  apply prod_primes_dvd_of_dvd
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hIoc, hp'⟩
    rcases Finset.mem_Ioc.mp hIoc with ⟨hlo, hhi⟩
    exact prime_dvd_nullBBPFourPartialSumRat_den_of_top_octave n p hp' hlo hhi

/-! ### Part 3: Wall-C non-telescoping avoiding model `F(n)` -/

/-- Exact summation-by-parts identity for `2 S_n^(F)`. -/
theorem two_mul_wallCFPartialSumRat (n : ℕ) :
    2 * wallCFPartialSumRat n =
      (16 : ℚ) ^ (n + 1) * (4 / 21) - wallCBaseTRat (n + 1) +
        nullBBPFourRat (n + 1) / 4 + (15 / 4) * nullBBPFourPartialSumRat n := by
  induction n with
  | zero =>
    have h0 : wallCFPartialSumRat 0 = wallCFModelRat 0 := partialSum_zero _
    have hC0 : nullBBPFourPartialSumRat 0 = nullBBPFourRat 0 := partialSum_zero _
    have hc0val : nullBBPFourRat 0 = 4 / 105 := by
      norm_num [nullBBPFourRat]
    rw [h0, hC0]
    unfold wallCFModelRat wallCBaseTRat
    rw [hc0val]
    norm_num
    ring
  | succ n ih =>
    have hFs : wallCFPartialSumRat (n + 1) =
        16 * wallCFPartialSumRat n + wallCFModelRat (n + 1) :=
      partialSum_succ wallCFModelRat n
    have hCs : nullBBPFourPartialSumRat (n + 1) =
        16 * nullBBPFourPartialSumRat n + nullBBPFourRat (n + 1) :=
      partialSum_succ nullBBPFourRat n
    have hF1 : 2 * wallCFModelRat (n + 1) =
        16 * wallCBaseTRat (n + 1) - wallCBaseTRat (n + 2) -
          nullBBPFourRat (n + 1) / 4 + nullBBPFourRat (n + 2) / 4 := by
      unfold wallCFModelRat wallCBaseTRat
      push_cast
      ring
    calc
      2 * wallCFPartialSumRat (n + 1)
          = 16 * (2 * wallCFPartialSumRat n) + 2 * wallCFModelRat (n + 1) := by
            rw [hFs]; ring
      _ = 16 * ((16 : ℚ) ^ (n + 1) * (4 / 21) - wallCBaseTRat (n + 1) +
              nullBBPFourRat (n + 1) / 4 + (15 / 4) * nullBBPFourPartialSumRat n) +
            (16 * wallCBaseTRat (n + 1) - wallCBaseTRat (n + 2) -
              nullBBPFourRat (n + 1) / 4 + nullBBPFourRat (n + 2) / 4) := by
            rw [ih, hF1]
      _ = (16 : ℚ) ^ (n + 2) * (4 / 21) - wallCBaseTRat (n + 2) +
            nullBBPFourRat (n + 2) / 4 + (15 / 4) * nullBBPFourPartialSumRat (n + 1) := by
            rw [hCs, pow_succ]
            ring

private theorem wallCBaseTRat_eq_integral (j : ℕ) :
    (wallCBaseTRat j : ℝ) =
      ∫ z in (0 : ℝ)..1, z ^ (8 * j) * ((1 - z ^ 4) / 4) := by
  have hp (k : ℕ) : IntervalIntegrable (fun z : ℝ => z ^ k) MeasureTheory.volume 0 1 :=
    (continuous_id.pow k).intervalIntegrable 0 1
  have hexp (z : ℝ) :
      z ^ (8 * j) * ((1 - z ^ 4) / 4) = (z ^ (8 * j) - z ^ (8 * j + 4)) / 4 := by
    rw [pow_add]
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hp _) (hp _)]
  simp only [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  unfold wallCBaseTRat
  push_cast
  have h1 : (8 * (j : ℝ) + 1) ≠ 0 := by positivity
  have h5 : (8 * (j : ℝ) + 5) ≠ 0 := by positivity
  field_simp [h1, h5]
  ring

private theorem nullBBPKernel_le_quarter {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    nullBBPKernel z ≤ 1 / 4 := by
  rw [← sub_nonneg]
  have h1 : 0 < 2 - z ^ 2 := two_sub_sq_pos hz
  have h2 : 0 < z ^ 2 - 2 * z + 2 := quad_pos z
  have heq :
      (1 / 4 : ℝ) - nullBBPKernel z =
        (z * (4 - 2 * z + z ^ 2 * (2 - z))) /
          (4 * (2 - z ^ 2) * (z ^ 2 - 2 * z + 2)) := by
    unfold nullBBPKernel
    field_simp (disch := linarith)
    ring
  rw [heq]
  have hnum : 0 ≤ z * (4 - 2 * z + z ^ 2 * (2 - z)) := by
    have h4 : 0 ≤ 4 - 2 * z := by linarith [hz.2]
    have h2z : 0 ≤ 2 - z := by linarith [hz.2]
    have hsq : 0 ≤ z ^ 2 := sq_nonneg z
    have hmul : 0 ≤ z ^ 2 * (2 - z) := mul_nonneg hsq h2z
    exact mul_nonneg hz.1 (by linarith)
  positivity

private theorem one_sub_one_add_pow_four_mul_kernel_bounds {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) ≤ 1 - (1 + z ^ 4) * nullBBPKernel z ∧
      1 - (1 + z ^ 4) * nullBBPKernel z ≤ 2 := by
  have hp4_nonneg : 0 ≤ z ^ 4 := pow_nonneg hz.1 4
  have hp4_le : z ^ 4 ≤ 1 := pow_le_one₀ hz.1 hz.2
  have hK_le : nullBBPKernel z ≤ 1 / 4 := nullBBPKernel_le_quarter hz
  have hK_ge : -(1 / 2 : ℝ) ≤ nullBBPKernel z := by
    linarith [half_add_nullBBPKernel_nonneg hz]
  constructor
  · rcases le_or_gt (nullBBPKernel z) 0 with hKn | hKp
    · have : (1 + z ^ 4) * nullBBPKernel z ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hKn
      linarith
    · have : (1 + z ^ 4) * nullBBPKernel z ≤ 2 * (1 / 4 : ℝ) :=
        mul_le_mul (by linarith) hK_le hKp.le (by norm_num)
      linarith
  · rcases le_or_gt 0 (nullBBPKernel z) with hKp | hKn
    · have : 0 ≤ (1 + z ^ 4) * nullBBPKernel z := mul_nonneg (by linarith) hKp
      linarith
    · have : -(2 * (1 / 2 : ℝ)) ≤ (1 + z ^ 4) * nullBBPKernel z := by
        nlinarith
      linarith

private theorem wallCFKernel_continuousOn :
    ContinuousOn wallCFKernel (Set.Icc (0 : ℝ) 1) := by
  unfold wallCFKernel
  refine ((by fun_prop : Continuous (fun z : ℝ =>
    (16 - z ^ 8) * (1 - z ^ 4) / 8)).continuousOn).mul ?_
  exact continuousOn_const.sub
    (((by fun_prop : Continuous (fun z : ℝ => 1 + z ^ 4)).continuousOn).mul
      nullBBPKernel_continuousOn)

/-- The Wall-C forcing kernel `wallCFKernel` is nonnegative on `[0, 1]`. -/
theorem wallCFKernel_nonneg {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ wallCFKernel z := by
  unfold wallCFKernel
  have h1 : 0 ≤ (16 - z ^ 8) * (1 - z ^ 4) / 8 := by
    have h8 : z ^ 8 ≤ 1 := pow_le_one₀ hz.1 hz.2
    have h4 : z ^ 4 ≤ 1 := pow_le_one₀ hz.1 hz.2
    nlinarith
  have h2 : (1 / 2 : ℝ) ≤ 1 - (1 + z ^ 4) * nullBBPKernel z :=
    (one_sub_one_add_pow_four_mul_kernel_bounds hz).1
  exact mul_nonneg h1 (by linarith)

/-- Exact positive-kernel integral representation for `F(j)`. -/
theorem wallCFModelRat_eq_integral (j : ℕ) :
    (wallCFModelRat j : ℝ) = ∫ z in (0 : ℝ)..1, z ^ (8 * j) * wallCFKernel z := by
  have hf :
      (wallCFModelRat j : ℝ) =
        (1 / 2 : ℝ) * (16 * (wallCBaseTRat j : ℝ) - (wallCBaseTRat (j + 1) : ℝ) -
          (nullBBPFourRat j : ℝ) / 4 + (nullBBPFourRat (j + 1) : ℝ) / 4) := by
    unfold wallCFModelRat wallCBaseTRat
    push_cast
    ring
  rw [hf, wallCBaseTRat_eq_integral j, wallCBaseTRat_eq_integral (j + 1),
    nullBBPFourRat_eq_integral j, nullBBPFourRat_eq_integral (j + 1)]
  have hi_t (k : ℕ) : IntervalIntegrable
      (fun z : ℝ => z ^ (8 * k) * ((1 - z ^ 4) / 4)) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun z : ℝ => z ^ (8 * k) * ((1 - z ^ 4) / 4))).intervalIntegrable
      0 1
  have hi_c (k : ℕ) : IntervalIntegrable
      (fun z : ℝ => z ^ (8 * k) * (16 - z ^ 8) * nullBBPKernel z) MeasureTheory.volume 0 1 :=
    (((by fun_prop : Continuous (fun z : ℝ => z ^ (8 * k) * (16 - z ^ 8))).continuousOn).mul
      nullBBPKernel_continuousOn).intervalIntegrable_of_Icc (by norm_num)
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_div, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub ((hi_t j).const_mul 16) (hi_t (j + 1)),
    ← intervalIntegral.integral_sub
      (((hi_t j).const_mul 16).sub (hi_t (j + 1))) ((hi_c j).div_const 4),
    ← intervalIntegral.integral_add
      ((((hi_t j).const_mul 16).sub (hi_t (j + 1))).sub ((hi_c j).div_const 4))
      ((hi_c (j + 1)).div_const 4),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z _
  dsimp only
  unfold wallCFKernel
  have hpow : z ^ (8 * (j + 1)) = z ^ (8 * j) * z ^ 8 := by
    rw [mul_add, pow_add]
  rw [hpow]
  ring

/-- Every coefficient `F(j)` is strictly positive. -/
theorem wallCFModelRat_pos (j : ℕ) : 0 < wallCFModelRat j := by
  have hR : (0 : ℝ) < (wallCFModelRat j : ℝ) := by
    rw [wallCFModelRat_eq_integral]
    have hcont : ContinuousOn (fun z : ℝ => z ^ (8 * j) * wallCFKernel z) (Set.Icc 0 1) :=
      ((continuous_id.pow (8 * j)).continuousOn).mul wallCFKernel_continuousOn
    have hnonneg : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ z ^ (8 * j) * wallCFKernel z :=
      fun z hz => mul_nonneg (pow_nonneg hz.1 _) (wallCFKernel_nonneg hz)
    have hpos : 0 < (1 / 2 : ℝ) ^ (8 * j) * wallCFKernel (1 / 2) := by
      have hz : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
      have h2 := (one_sub_one_add_pow_four_mul_kernel_bounds hz).1
      unfold wallCFKernel
      have h1 : (0 : ℝ) < (16 - (1 / 2 : ℝ) ^ 8) * (1 - (1 / 2 : ℝ) ^ 4) / 8 := by norm_num
      have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (8 * j) := by positivity
      exact mul_pos hp (mul_pos h1 (by linarith))
    exact intervalIntegral.integral_pos (by norm_num) hcont
      (fun z hz => hnonneg z (Set.Ioc_subset_Icc_self hz))
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hpos⟩
  exact_mod_cast hR

/-- The avoiding Wall-C forcing `F(j)` is strictly decreasing. -/
theorem wallCFModelRat_strictAnti : StrictAnti wallCFModelRat := by
  intro i j hij
  have hR : (wallCFModelRat j : ℝ) < (wallCFModelRat i : ℝ) := by
    rw [wallCFModelRat_eq_integral i, wallCFModelRat_eq_integral j, ← sub_pos]
    have hi (k : ℕ) : IntervalIntegrable
        (fun z : ℝ => z ^ (8 * k) * wallCFKernel z) MeasureTheory.volume 0 1 :=
      (((continuous_id.pow (8 * k)).continuousOn).mul
        wallCFKernel_continuousOn).intervalIntegrable_of_Icc (by norm_num)
    rw [← intervalIntegral.integral_sub (hi i) (hi j)]
    have hdiff :
        (fun z : ℝ => z ^ (8 * i) * wallCFKernel z - z ^ (8 * j) * wallCFKernel z) =
          fun z : ℝ => (z ^ (8 * i) - z ^ (8 * j)) * wallCFKernel z := by
      funext z; ring
    rw [hdiff]
    have hcont : ContinuousOn
        (fun z : ℝ => (z ^ (8 * i) - z ^ (8 * j)) * wallCFKernel z) (Set.Icc 0 1) :=
      (((continuous_id.pow (8 * i)).sub (continuous_id.pow (8 * j))).continuousOn).mul
        wallCFKernel_continuousOn
    have hnonneg : ∀ z ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ (z ^ (8 * i) - z ^ (8 * j)) * wallCFKernel z := by
      intro z hz
      have hpow : z ^ (8 * j) ≤ z ^ (8 * i) :=
        pow_le_pow_of_le_one hz.1 hz.2 (by omega)
      exact mul_nonneg (sub_nonneg.mpr hpow) (wallCFKernel_nonneg hz)
    have hpos : 0 < ((1 / 2 : ℝ) ^ (8 * i) - (1 / 2 : ℝ) ^ (8 * j)) * wallCFKernel (1 / 2) := by
      have hpow : (1 / 2 : ℝ) ^ (8 * j) < (1 / 2 : ℝ) ^ (8 * i) :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have hz : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
      have h2 := (one_sub_one_add_pow_four_mul_kernel_bounds hz).1
      unfold wallCFKernel
      have h1 : (0 : ℝ) < (16 - (1 / 2 : ℝ) ^ 8) * (1 - (1 / 2 : ℝ) ^ 4) / 8 := by norm_num
      exact mul_pos (sub_pos.mpr hpow) (mul_pos h1 (by linarith))
    exact intervalIntegral.integral_pos (by norm_num) hcont
      (fun z hz => hnonneg z (Set.Ioc_subset_Icc_self hz))
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hpos⟩
  exact_mod_cast hR

private theorem wallCF_error_eq_integral (n : ℕ) :
    (wallCBaseTRat (n + 1) : ℝ) / 2 - (nullBBPFourRat (n + 1) : ℝ) / 8 -
        (15 / 8 : ℝ) * (nullBBPFourPartialSumRat n : ℝ) =
      ∫ z in (0 : ℝ)..1,
        z ^ (8 * n + 8) * (((1 - z ^ 4) / 8) * (1 - (1 + z ^ 4) * nullBBPKernel z)) := by
  rw [wallCBaseTRat_eq_integral (n + 1), nullBBPFourRat_eq_integral (n + 1),
    nullBBPFourPartialSum_eq_integral n]
  have hi1 : IntervalIntegrable
      (fun z : ℝ => z ^ (8 * (n + 1)) * ((1 - z ^ 4) / 4)) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun z : ℝ =>
      z ^ (8 * (n + 1)) * ((1 - z ^ 4) / 4))).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable
      (fun z : ℝ => z ^ (8 * (n + 1)) * (16 - z ^ 8) * nullBBPKernel z)
      MeasureTheory.volume 0 1 :=
    (((by fun_prop : Continuous (fun z : ℝ =>
      z ^ (8 * (n + 1)) * (16 - z ^ 8))).continuousOn).mul
      nullBBPKernel_continuousOn).intervalIntegrable_of_Icc (by norm_num)
  have hi3 : IntervalIntegrable
      (fun z : ℝ => z ^ (8 * n + 8) * (-nullBBPKernel z)) MeasureTheory.volume 0 1 :=
    (((continuous_id.pow (8 * n + 8)).continuousOn).mul
      nullBBPKernel_continuousOn.neg).intervalIntegrable_of_Icc (by norm_num)
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hi1.div_const 2) (hi2.div_const 8),
    ← intervalIntegral.integral_sub ((hi1.div_const 2).sub (hi2.div_const 8))
      (hi3.const_mul (15 / 8))]
  apply intervalIntegral.integral_congr
  intro z _
  have hpow : 8 * (n + 1) = 8 * n + 8 := by omega
  rw [hpow]
  ring

private theorem wallCF_error_bounds (n : ℕ) :
    0 < (wallCBaseTRat (n + 1) : ℝ) / 2 - (nullBBPFourRat (n + 1) : ℝ) / 8 -
        (15 / 8 : ℝ) * (nullBBPFourPartialSumRat n : ℝ) ∧
      (wallCBaseTRat (n + 1) : ℝ) / 2 - (nullBBPFourRat (n + 1) : ℝ) / 8 -
        (15 / 8 : ℝ) * (nullBBPFourPartialSumRat n : ℝ) ≤
        1 / ((8 * (n : ℝ) + 9) * (8 * (n : ℝ) + 13)) := by
  rw [wallCF_error_eq_integral n]
  have hcont : ContinuousOn
      (fun z : ℝ =>
        z ^ (8 * n + 8) * (((1 - z ^ 4) / 8) * (1 - (1 + z ^ 4) * nullBBPKernel z)))
      (Set.Icc 0 1) :=
    ((continuous_id.pow (8 * n + 8)).continuousOn).mul
      (((by fun_prop : Continuous (fun z : ℝ => (1 - z ^ 4) / 8)).continuousOn).mul
        (continuousOn_const.sub
          (((by fun_prop : Continuous (fun z : ℝ => 1 + z ^ 4)).continuousOn).mul
            nullBBPKernel_continuousOn)))
  constructor
  · have hnonneg : ∀ z ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ z ^ (8 * n + 8) * (((1 - z ^ 4) / 8) * (1 - (1 + z ^ 4) * nullBBPKernel z)) := by
      intro z hz
      have h4 : z ^ 4 ≤ 1 := pow_le_one₀ hz.1 hz.2
      have h2 := (one_sub_one_add_pow_four_mul_kernel_bounds hz).1
      exact mul_nonneg (pow_nonneg hz.1 _) (mul_nonneg (by linarith) (by linarith))
    have hpos :
        0 < (1 / 2 : ℝ) ^ (8 * n + 8) *
          (((1 - (1 / 2 : ℝ) ^ 4) / 8) *
            (1 - (1 + (1 / 2 : ℝ) ^ 4) * nullBBPKernel (1 / 2))) := by
      have hz : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
      have h2 := (one_sub_one_add_pow_four_mul_kernel_bounds hz).1
      have h1 : (0 : ℝ) < (1 - (1 / 2 : ℝ) ^ 4) / 8 := by norm_num
      have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (8 * n + 8) := by positivity
      exact mul_pos hp (mul_pos h1 (by linarith))
    exact intervalIntegral.integral_pos (by norm_num) hcont
      (fun z hz => hnonneg z (Set.Ioc_subset_Icc_self hz))
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hpos⟩
  · have hub :
        (∫ z in (0 : ℝ)..1, z ^ (8 * n + 8) * ((1 - z ^ 4) / 4)) =
          1 / ((8 * (n : ℝ) + 9) * (8 * (n : ℝ) + 13)) := by
      have h := wallCBaseTRat_eq_integral (n + 1)
      have hpow : 8 * (n + 1) = 8 * n + 8 := by omega
      rw [hpow] at h
      rw [← h]
      unfold wallCBaseTRat
      push_cast
      ring
    rw [← hub]
    apply intervalIntegral.integral_mono_on (by norm_num)
      (hcont.intervalIntegrable_of_Icc (by norm_num))
      ((by fun_prop : Continuous (fun z : ℝ =>
        z ^ (8 * n + 8) * ((1 - z ^ 4) / 4))).intervalIntegrable 0 1)
    intro z hz
    have h4 : z ^ 4 ≤ 1 := pow_le_one₀ hz.1 hz.2
    have h2 := (one_sub_one_add_pow_four_mul_kernel_bounds hz).2
    have hmul :
        ((1 - z ^ 4) / 8) * (1 - (1 + z ^ 4) * nullBBPKernel z) ≤ (1 - z ^ 4) / 4 := by
      have hle : ((1 - z ^ 4) / 8) * (1 - (1 + z ^ 4) * nullBBPKernel z) ≤
          ((1 - z ^ 4) / 8) * 2 :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      linarith
    exact mul_le_mul_of_nonneg_left hmul (pow_nonneg hz.1 _)

private theorem pow_sixteen_mul_two_mod_21 (n : ℕ) :
    (16 ^ (n + 1) * 2) % 21 =
      if n % 3 = 0 then 11 else if n % 3 = 1 then 8 else 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hstep : 16 ^ (n + 2) * 2 = 16 * (16 ^ (n + 1) * 2) := by
      rw [pow_succ]
      ring
    rw [hstep, Nat.mul_mod, ih]
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with h | h | h <;> simp [h, Nat.add_mod]

/-- **Permanent strict interval avoidance for `F(n)`:**
Every positive iterate of `wallCFRecurrence` lies strictly inside `(31 / 350, 11 / 21)`. -/
theorem wallCFRecurrence_avoids (n : ℕ) :
    wallCFRecurrence (n + 1) ∈ Set.Ioo (31 / 350 : ℝ) (11 / 21) := by
  have hfr := recurrence_succ_eq_fract_partialSum wallCFModelRat wallCFRecurrence
    rfl (fun _ => rfl) n
  change wallCFRecurrence (n + 1) = Int.fract (wallCFPartialSumRat n : ℝ) at hfr
  rw [hfr]
  set E : ℝ := (wallCBaseTRat (n + 1) : ℝ) / 2 - (nullBBPFourRat (n + 1) : ℝ) / 8 -
      (15 / 8 : ℝ) * (nullBBPFourPartialSumRat n : ℝ)
  have hdecomp : (wallCFPartialSumRat n : ℝ) = (16 : ℝ) ^ (n + 1) * (2 / 21 : ℝ) - E := by
    have h2 := congrArg (Rat.cast (K := ℝ)) (two_mul_wallCFPartialSumRat n)
    push_cast at h2
    dsimp [E]
    linarith
  obtain ⟨hEpos, hEle⟩ := wallCF_error_bounds n
  change 0 < E at hEpos
  change E ≤ 1 / ((8 * (n : ℝ) + 9) * (8 * (n : ℝ) + 13)) at hEle
  set q : ℕ := (16 ^ (n + 1) * 2) / 21
  set r : ℕ := (16 ^ (n + 1) * 2) % 21
  have hqr : 16 ^ (n + 1) * 2 = 21 * q + r := by
    dsimp [q, r]
    exact (Nat.div_add_mod _ 21).symm
  have hphase : (16 : ℝ) ^ (n + 1) * (2 / 21 : ℝ) = (q : ℝ) + (r : ℝ) / 21 := by
    have hqrR : ((16 : ℝ) ^ (n + 1)) * 2 = 21 * (q : ℝ) + (r : ℝ) := by
      exact_mod_cast hqr
    linarith
  have hr_mod := pow_sixteen_mul_two_mod_21 n
  have hmem : (r : ℝ) / 21 - E ∈ Set.Ioo (31 / 350 : ℝ) (11 / 21) := by
    cases n with
    | zero =>
      have hr0 : r = 11 := by
        change (16 ^ 1 * 2) % 21 = 11
        norm_num
      have hE0 : E ≤ 1 / 117 := by
        norm_num at hEle
        exact hEle
      rw [hr0]
      norm_num
      exact ⟨by linarith, by linarith⟩
    | succ m =>
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hden :
          (357 : ℝ) ≤ (8 * ((m + 1 : ℕ) : ℝ) + 9) * (8 * ((m + 1 : ℕ) : ℝ) + 13) := by
        push_cast
        nlinarith
      have hEm : E ≤ 1 / 357 := hEle.trans (one_div_le_one_div_of_le (by norm_num) hden)
      have hrcases : r = 11 ∨ r = 8 ∨ r = 2 := by
        dsimp [r]
        rw [hr_mod]
        split_ifs <;> simp
      rcases hrcases with hr | hr | hr
      · rw [hr]; norm_num; exact ⟨by linarith, by linarith⟩
      · rw [hr]; norm_num; exact ⟨by linarith, by linarith⟩
      · rw [hr]; norm_num; exact ⟨by linarith, by linarith⟩
  have hfract_eq : Int.fract (wallCFPartialSumRat n : ℝ) = (r : ℝ) / 21 - E := by
    rw [hdecomp, hphase]
    have hqcast : (q : ℝ) + (r : ℝ) / 21 - E = ((q : ℤ) : ℝ) + ((r : ℝ) / 21 - E) := by
      push_cast
      ring
    rw [hqcast, Int.fract_intCast_add]
    exact Int.fract_eq_self.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  rw [hfract_eq]
  exact hmem

/-- **Unconditional top-octave prime survival for `F(n)`:**
Every prime `p ∈ (max 7 (4n + 7), 8n + 7]` (both `1 mod 4` and `3 mod 4`) divides the reduced
denominator `(wallCFPartialSumRat n).den`. -/
theorem prime_dvd_wallCFPartialSumRat_den_of_top_octave (n p : ℕ)
    (hp : p.Prime) (hlo : max 7 (4 * n + 7) < p) (hhi : p ≤ 8 * n + 7) :
    p ∣ (wallCFPartialSumRat n).den := by
  have : Fact p.Prime := ⟨hp⟩
  have hp7 : 7 < p := lt_of_le_of_lt (le_max_left _ _) hlo
  have h4n7 : 4 * n + 7 < p := lt_of_le_of_lt (le_max_right _ _) hlo
  have hp2 : p ≠ 2 := by omega
  have hnd_small (m : ℕ) (hm1 : 0 < m) (hm7 : m ≤ 7) : ¬ p ∣ m := by
    intro h
    have := Nat.le_of_dvd hm1 h
    omega
  have hnd_range (m : ℕ) (hm1 : 8 * n + 9 ≤ m) (hm2 : m ≤ 8 * n + 15) : ¬ p ∣ m := by
    rintro ⟨k, hk⟩
    have hk0 : k ≠ 0 := by
      rintro rfl
      omega
    have hk1 : k ≠ 1 := by
      rintro rfl
      omega
    have hk2 : 2 ≤ k := by omega
    nlinarith
  have hnd21 : ¬ p ∣ 21 := by
    intro h
    have hmul : p ∣ 3 * 7 := by simpa using h
    rcases hp.dvd_mul.mp hmul with h3 | h7
    · exact hnd_small 3 (by norm_num) (by norm_num) h3
    · exact hnd_small 7 (by norm_num) (by norm_num) h7
  have hnd15 : ¬ p ∣ 15 := by
    intro h
    have hmul : p ∣ 3 * 5 := by simpa using h
    rcases hp.dvd_mul.mp hmul with h3 | h5
    · exact hnd_small 3 (by norm_num) (by norm_num) h3
    · exact hnd_small 5 (by norm_num) (by norm_num) h5
  have hnd4 : ¬ p ∣ 4 := hnd_small 4 (by norm_num) (by norm_num)
  have hnd8 : ¬ p ∣ 8 := by
    intro h
    have hmul : p ∣ 2 * 4 := by simpa using h
    rcases hp.dvd_mul.mp hmul with h2 | h4
    · exact hnd_small 2 (by norm_num) (by norm_num) h2
    · exact hnd4 h4
  have hmul_nd {a b : ℕ} (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) : ¬ p ∣ a * b := fun h =>
    (hp.dvd_mul.mp h).elim ha hb
  have hv1 : 0 ≤ padicValRat p ((16 : ℚ) ^ (n + 1) * (4 / 21)) :=
    padicValRat_mul_nonneg
      (by rw [padicValRat_pow_sixteen_eq_zero hp2])
      (padicValRat_int_div_nat_nonneg 4 hnd21)
  have hv2 : 0 ≤ padicValRat p (wallCBaseTRat (n + 1)) := by
    have heq : wallCBaseTRat (n + 1) =
        ((1 : ℤ) : ℚ) / (((8 * n + 9) * (8 * n + 13) : ℕ) : ℚ) := by
      unfold wallCBaseTRat
      push_cast
      ring
    rw [heq]
    exact padicValRat_int_div_nat_nonneg 1
      (hmul_nd (hnd_range (8 * n + 9) (by omega) (by omega))
        (hnd_range (8 * n + 13) (by omega) (by omega)))
  have hv3 : 0 ≤ padicValRat p (nullBBPFourRat (n + 1) / 4) := by
    have heq : nullBBPFourRat (n + 1) / 4 =
        ((1 : ℤ) : ℚ) / ((8 * n + 9 : ℕ) : ℚ) -
        ((1 : ℤ) : ℚ) / ((8 * n + 10 : ℕ) : ℚ) -
        ((1 : ℤ) : ℚ) / ((2 * (8 * n + 11) : ℕ) : ℚ) -
        ((1 : ℤ) : ℚ) / ((8 * n + 12 : ℕ) : ℚ) -
        ((1 : ℤ) : ℚ) / ((4 * (8 * n + 13) : ℕ) : ℚ) -
        ((1 : ℤ) : ℚ) / ((4 * (8 * n + 14) : ℕ) : ℚ) +
        ((1 : ℤ) : ℚ) / ((8 * (8 * n + 15) : ℕ) : ℚ) := by
      unfold nullBBPFourRat
      push_cast
      have h9 : (8 * (n : ℚ) + 9) ≠ 0 := by positivity
      have h10 : (8 * (n : ℚ) + 10) ≠ 0 := by positivity
      have h11 : (8 * (n : ℚ) + 11) ≠ 0 := by positivity
      have h12 : (8 * (n : ℚ) + 12) ≠ 0 := by positivity
      have h13 : (8 * (n : ℚ) + 13) ≠ 0 := by positivity
      have h14 : (8 * (n : ℚ) + 14) ≠ 0 := by positivity
      have h15 : (8 * (n : ℚ) + 15) ≠ 0 := by positivity
      field_simp
      ring
    rw [heq]
    exact padicValRat_add_nonneg
      (padicValRat_sub_nonneg
        (padicValRat_sub_nonneg
          (padicValRat_sub_nonneg
            (padicValRat_sub_nonneg
              (padicValRat_sub_nonneg
                (padicValRat_int_div_nat_nonneg 1 (hnd_range (8 * n + 9) (by omega) (by omega)))
                (padicValRat_int_div_nat_nonneg 1 (hnd_range (8 * n + 10) (by omega) (by omega))))
              (padicValRat_int_div_nat_nonneg 1
                (hmul_nd (hnd_small 2 (by norm_num) (by norm_num))
                  (hnd_range (8 * n + 11) (by omega) (by omega)))))
            (padicValRat_int_div_nat_nonneg 1 (hnd_range (8 * n + 12) (by omega) (by omega))))
          (padicValRat_int_div_nat_nonneg 1
            (hmul_nd hnd4 (hnd_range (8 * n + 13) (by omega) (by omega)))))
        (padicValRat_int_div_nat_nonneg 1
          (hmul_nd hnd4 (hnd_range (8 * n + 14) (by omega) (by omega)))))
      (padicValRat_int_div_nat_nonneg 1
        (hmul_nd hnd8 (hnd_range (8 * n + 15) (by omega) (by omega))))
  have hv4 : padicValRat p ((15 / 4 : ℚ) * nullBBPFourPartialSumRat n) = -1 := by
    have hvC : padicValRat p (nullBBPFourPartialSumRat n) = -1 :=
      padicValRat_nullBBPFourPartialSumRat_of_top_octave (by omega) hhi
    have hCne : nullBBPFourPartialSumRat n ≠ 0 := (nullBBPFourPartialSumRat_pos n).ne'
    have hv15_4 : padicValRat p (15 / 4 : ℚ) = 0 := by
      rw [padicValRat.div (by norm_num) (by norm_num),
        show (15 : ℚ) = ((15 : ℕ) : ℚ) by norm_num,
        show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num,
        padicValRat.of_nat, padicValRat.of_nat,
        multiplicity_eq_zero_of_not_dvd hnd15,
        multiplicity_eq_zero_of_not_dvd hnd4]
      norm_num
    rw [padicValRat.mul (by norm_num) hCne, hv15_4, hvC, zero_add]
  have hv2F : padicValRat p (2 * wallCFPartialSumRat n) = -1 := by
    rw [two_mul_wallCFPartialSumRat, add_comm]
    exact padicValRat_add_eq_neg_one_of_nonneg hv4
      (padicValRat_add_nonneg (padicValRat_sub_nonneg hv1 hv2) hv3)
  have hFne : wallCFPartialSumRat n ≠ 0 := by
    intro h
    rw [h, mul_zero, padicValRat.zero] at hv2F
    omega
  have hv2_zero : padicValRat p (2 : ℚ) = 0 := by
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (hnd_small 2 (by norm_num) (by norm_num))]
    rfl
  have hvF : padicValRat p (wallCFPartialSumRat n) = -1 := by
    rw [padicValRat.mul (by norm_num) hFne, hv2_zero, zero_add] at hv2F
    exact hv2F
  exact prime_dvd_den_of_padicValRat_lt_zero (by rw [hvF]; norm_num)

/-- Unconditional top-octave primorial divisibility for `F(n)`. -/
theorem prod_top_octave_primes_dvd_wallCFPartialSumRat_den (n : ℕ) :
    (∏ p ∈ (Finset.Ioc (max 7 (4 * n + 7)) (8 * n + 7)).filter Nat.Prime, p) ∣
      (wallCFPartialSumRat n).den := by
  apply prod_primes_dvd_of_dvd
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hIoc, hp'⟩
    rcases Finset.mem_Ioc.mp hIoc with ⟨hlo, hhi⟩
    exact prime_dvd_wallCFPartialSumRat_den_of_top_octave n p hp' hlo hhi

/-! ### Part 4: Mirror BBP forcing `-A^-(n)` -/

/-- Exact relation `-A^-(j) = A(j) - 4 C(j)`. -/
theorem bbpCoeffRat_sub_nullBBPFourRat (j : ℕ) :
    mirrorBBPRat j = bbpCoeffRat j - nullBBPFourRat j := by
  unfold mirrorBBPRat bbpCoeffRat nullBBPFourRat
  ring

/-- The mirror BBP series `∑ (-A^-(j)) / 16^j` converges to `Real.pi`. -/
theorem mirrorBBP_hasSum_pi :
    HasSum (fun j : ℕ => (mirrorBBPRat j : ℝ) / (16 : ℝ) ^ j) Real.pi := by
  have hsub := hasSum_bbpCoeff.sub nullBBPFour_hasSum_zero
  rw [sub_zero] at hsub
  convert hsub using 1
  funext j
  rw [bbpCoeffRat_sub_nullBBPFourRat, Rat.cast_sub, cast_bbpCoeffRat]
  ring

private theorem padicValRat_mirrorBBPRat_nonneg_of_ne {n p j : ℕ} [Fact p.Prime]
    (hlo : 4 * n + 3 < p) (hj : j ≤ n) (hne : j ≠ p / 8) :
    0 ≤ padicValRat p (mirrorBBPRat j) := by
  have hp : p.Prime := Fact.out
  have hp5 : 5 ≤ p := by
    have h3 : 3 < p := by omega
    have hne4 : p ≠ 4 := by
      rintro rfl
      norm_num at hp
    omega
  have hnd (r : ℕ) (hr1 : 1 ≤ r) (hr7 : r ≤ 7) : ¬ p ∣ 8 * j + r := by
    rw [top_octave_dvd_iff_eq hlo hj hr1 hr7]
    intro heq
    have : j = p / 8 := by omega
    exact hne this
  have hnd7 : ¬ p ∣ 2 * (8 * j + 7) := by
    intro h
    rcases hp.dvd_mul.mp h with h2 | h7
    · have := Nat.le_of_dvd (by norm_num) h2
      omega
    · exact hnd 7 (by omega) (by omega) h7
  have hrewrite :
      mirrorBBPRat j =
        ((4 : ℤ) : ℚ) / ((8 * j + 2 : ℕ) : ℚ) +
        ((2 : ℤ) : ℚ) / ((8 * j + 3 : ℕ) : ℚ) +
        ((2 : ℤ) : ℚ) / ((8 * j + 4 : ℕ) : ℚ) -
        ((1 : ℤ) : ℚ) / ((2 * (8 * j + 7) : ℕ) : ℚ) := by
    unfold mirrorBBPRat
    push_cast
    ring
  rw [hrewrite]
  exact padicValRat_sub_nonneg
    (padicValRat_add_nonneg
      (padicValRat_add_nonneg
        (padicValRat_int_div_nat_nonneg 4 (hnd 2 (by omega) (by omega)))
        (padicValRat_int_div_nat_nonneg 2 (hnd 3 (by omega) (by omega))))
      (padicValRat_int_div_nat_nonneg 2 (hnd 4 (by omega) (by omega))))
    (padicValRat_int_div_nat_nonneg 1 hnd7)

/-- **Unconditional top-octave `3 mod 4` prime survival for `-A^-(n)`:**
Every prime `p ∈ (4n + 3, 8n + 7]` with `p % 4 = 3` divides `(mirrorBBPPartialSumRat n).den`. -/
theorem prime_dvd_mirrorBBPPartialSumRat_den_of_top_octave_three_mod_four (n p : ℕ)
    (hp : p.Prime) (hlo : 4 * n + 3 < p) (hhi : p ≤ 8 * n + 7) (hmod : p % 4 = 3) :
    p ∣ (mirrorBBPPartialSumRat n).den := by
  have : Fact p.Prime := ⟨hp⟩
  have hp7 : 7 ≤ p := by omega
  have hp2 : p ≠ 2 := by omega
  set j0 := p / 8
  have hj0 : j0 ≤ n := by omega
  have hj0_mem : j0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hnd (r : ℕ) (hr1 : 1 ≤ r) (hr7 : r ≤ 7) (hne : r ≠ p % 8) : ¬ p ∣ 8 * j0 + r := by
    rw [top_octave_dvd_iff_eq hlo hj0 hr1 hr7]
    omega
  have hnd7 (hne : 7 ≠ p % 8) : ¬ p ∣ 2 * (8 * j0 + 7) := by
    intro h
    rcases hp.dvd_mul.mp h with h2 | h7
    · have := Nat.le_of_dvd (by norm_num) h2
      omega
    · exact hnd 7 (by omega) (by omega) hne h7
  have hnp2 : ¬ p ^ 2 ∣ p := by
    intro h
    have := Nat.le_of_dvd (by omega : 0 < p) h
    nlinarith
  have hnp2_2p : ¬ p ^ 2 ∣ 2 * p := by
    intro h
    have := Nat.le_of_dvd (by omega : 0 < 2 * p) h
    nlinarith
  have hna (a : ℤ) (ha1 : 0 < a.natAbs) (ha4 : a.natAbs ≤ 4) : ¬ p ∣ a.natAbs := by
    intro h
    have := Nat.le_of_dvd ha1 h
    omega
  have hvj0 : padicValRat p (mirrorBBPRat j0) = -1 := by
    have hmod8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
    rcases hmod8 with hm | hm
    · have hsplit :
          mirrorBBPRat j0 =
            ((2 : ℤ) : ℚ) / ((8 * j0 + 3 : ℕ) : ℚ) +
            (((4 : ℤ) : ℚ) / ((8 * j0 + 2 : ℕ) : ℚ) +
              ((2 : ℤ) : ℚ) / ((8 * j0 + 4 : ℕ) : ℚ) -
              ((1 : ℤ) : ℚ) / ((2 * (8 * j0 + 7) : ℕ) : ℚ)) := by
        unfold mirrorBBPRat; push_cast; ring
      rw [hsplit]
      apply padicValRat_add_eq_neg_one_of_nonneg
      · have heq : 8 * j0 + 3 = p := by omega
        rw [heq]
        exact padicValRat_int_div_nat_eq_neg_one (hna 2 (by decide) (by decide)) dvd_rfl hnp2
      · exact padicValRat_sub_nonneg
          (padicValRat_add_nonneg
            (padicValRat_int_div_nat_nonneg 4 (hnd 2 (by omega) (by omega) (by omega)))
            (padicValRat_int_div_nat_nonneg 2 (hnd 4 (by omega) (by omega) (by omega))))
          (padicValRat_int_div_nat_nonneg 1 (hnd7 (by omega)))
    · have hsplit :
          mirrorBBPRat j0 =
            ((-1 : ℤ) : ℚ) / ((2 * (8 * j0 + 7) : ℕ) : ℚ) +
            (((4 : ℤ) : ℚ) / ((8 * j0 + 2 : ℕ) : ℚ) +
              ((2 : ℤ) : ℚ) / ((8 * j0 + 3 : ℕ) : ℚ) +
              ((2 : ℤ) : ℚ) / ((8 * j0 + 4 : ℕ) : ℚ)) := by
        unfold mirrorBBPRat; push_cast; ring
      rw [hsplit]
      apply padicValRat_add_eq_neg_one_of_nonneg
      · have heq : 2 * (8 * j0 + 7) = 2 * p := by omega
        rw [heq]
        exact padicValRat_int_div_nat_eq_neg_one (hna (-1) (by decide) (by decide))
          (dvd_mul_left p 2) hnp2_2p
      · exact padicValRat_add_nonneg
          (padicValRat_add_nonneg
            (padicValRat_int_div_nat_nonneg 4 (hnd 2 (by omega) (by omega) (by omega)))
            (padicValRat_int_div_nat_nonneg 2 (hnd 3 (by omega) (by omega) (by omega))))
          (padicValRat_int_div_nat_nonneg 2 (hnd 4 (by omega) (by omega) (by omega)))
  have hv_sum : padicValRat p (mirrorBBPPartialSumRat n) = -1 := by
    unfold mirrorBBPPartialSumRat
    rw [← Finset.add_sum_erase _ _ hj0_mem]
    apply padicValRat_add_eq_neg_one_of_nonneg
    · have hne : mirrorBBPRat j0 ≠ 0 := by
        intro h
        rw [h, padicValRat.zero] at hvj0
        omega
      rw [padicValRat.mul (by positivity) hne,
        padicValRat_pow_sixteen_eq_zero hp2, hvj0, zero_add]
    · apply padicValRat_sum_nonneg
      intro j hj
      have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
      have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
      exact padicValRat_mul_nonneg
        (by rw [padicValRat_pow_sixteen_eq_zero hp2])
        (padicValRat_mirrorBBPRat_nonneg_of_ne hlo hjn hne)
  exact prime_dvd_den_of_padicValRat_lt_zero (by rw [hv_sum]; norm_num)

/-- Unconditional top-octave `3 mod 4` primorial divisibility for `-A^-(n)`. -/
theorem prod_top_octave_three_mod_four_primes_dvd_mirrorBBPPartialSumRat_den (n : ℕ) :
    (∏ p ∈ (Finset.Ioc (4 * n + 3) (8 * n + 7)).filter (fun p => p.Prime ∧ p % 4 = 3), p) ∣
      (mirrorBBPPartialSumRat n).den := by
  apply prod_primes_dvd_of_dvd
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hIoc, hp', hmod⟩
    rcases Finset.mem_Ioc.mp hIoc with ⟨hlo, hhi⟩
    exact prime_dvd_mirrorBBPPartialSumRat_den_of_top_octave_three_mod_four n p hp' hlo hhi hmod

/-- Top-octave `1 mod 4` primes do not divide `(mirrorBBPPartialSumRat n).den`, confirming
disjoint top-octave support from `bbpPartialSumRat`. -/
theorem not_prime_dvd_mirrorBBPPartialSumRat_den_of_top_octave_one_mod_four (n p : ℕ)
    (hp : p.Prime) (hlo : 4 * n + 3 < p) (hmod : p % 4 = 1) :
    ¬ p ∣ (mirrorBBPPartialSumRat n).den := by
  have : Fact p.Prime := ⟨hp⟩
  have hp5 : 5 ≤ p := by omega
  have hp2 : p ≠ 2 := by omega
  have hv : 0 ≤ padicValRat p (mirrorBBPPartialSumRat n) := by
    unfold mirrorBBPPartialSumRat
    apply padicValRat_sum_nonneg
    intro j hj
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    apply padicValRat_mul_nonneg (by rw [padicValRat_pow_sixteen_eq_zero hp2])
    have hnd (r : ℕ) (hr1 : 1 ≤ r) (hr7 : r ≤ 7) (hrmod : r % 4 ≠ 1) :
        ¬ p ∣ 8 * j + r := by
      rw [top_octave_dvd_iff_eq hlo hjn hr1 hr7]
      omega
    have hnd7 : ¬ p ∣ 2 * (8 * j + 7) := by
      intro h
      rcases hp.dvd_mul.mp h with h2 | h7
      · have := Nat.le_of_dvd (by norm_num) h2
        omega
      · exact hnd 7 (by omega) (by omega) (by omega) h7
    have hrewrite :
        mirrorBBPRat j =
          ((4 : ℤ) : ℚ) / ((8 * j + 2 : ℕ) : ℚ) +
          ((2 : ℤ) : ℚ) / ((8 * j + 3 : ℕ) : ℚ) +
          ((2 : ℤ) : ℚ) / ((8 * j + 4 : ℕ) : ℚ) -
          ((1 : ℤ) : ℚ) / ((2 * (8 * j + 7) : ℕ) : ℚ) := by
      unfold mirrorBBPRat
      push_cast
      ring
    rw [hrewrite]
    exact padicValRat_sub_nonneg
      (padicValRat_add_nonneg
        (padicValRat_add_nonneg
          (padicValRat_int_div_nat_nonneg 4 (hnd 2 (by omega) (by omega) (by omega)))
          (padicValRat_int_div_nat_nonneg 2 (hnd 3 (by omega) (by omega) (by omega))))
        (padicValRat_int_div_nat_nonneg 2 (hnd 4 (by omega) (by omega) (by omega))))
      (padicValRat_int_div_nat_nonneg 1 hnd7)
  exact not_prime_dvd_den_of_padicValRat_nonneg hv

end PiDisjunctivity
