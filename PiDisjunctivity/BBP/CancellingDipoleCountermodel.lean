/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.Definitions
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
Polynomial-odd-denominator `K`-monotone cancelling-dipole countermodel.

For every integer `K ≥ 1` and every binary sequence `b : ℕ → Bool`, we construct an explicit
positive rational forcing sequence `dipoleForcingRat K b : ℕ → ℚ` initialized at `y₀ = 0`
whose hexadecimal recurrence `y_{n+1} = Int.fract (16 * y_n + dipoleForcingRat K b n)`
simultaneously satisfies:
1. Strict `K`-monotonicity: `0 < altDiff (dipoleForcingRat K b) j n` for all `0 ≤ j ≤ K`, `n`.
2. Exact BBP leading decay: `dipoleForcingRat K b n = 15 / (64 * n ^ 2) + O(n ^ (-3))`.
3. Strictly odd polynomial denominators for both the forcing (`O((n + 1) ^ (2K + 8))`) and the
   rational partial sums / orbit values (`O((n + 1) ^ (2K + 6))`).
4. Exact weighted sum `dipoleLimit K b = 16 / 5 + ∑' m, [m ≥ m₀ ∧ b m] / 16 ^ m`, whose
   post-radix hex digits all lie in `{3, 4}` (hence `¬ IsDisjunctive 16 (dipoleLimit K b)`).
5. Permanent strict interval avoidance `dipoleOrbit K b (n + 1) ∈ [112 / 585, 4 / 15)`.

Scope note: this is a standalone countermodel theorem in `PiDisjunctivity/BBP/` and makes no claim
on `PiHexadecimalDisjunctivity` or `V`, which remain open.
-/

public section

namespace PiDisjunctivity

open MeasureTheory

/-! ### Section 1: Base forcing `t_n`, `f_n`, and Beta-integral `K`-monotonicity -/

/-- Base rational sequence `t_n = 1 / ((8n + 1)(8n + 5))`. -/
@[expose] def dipoleBaseTRat (n : ℕ) : ℚ :=
  1 / ((8 * (n : ℚ) + 1) * (8 * (n : ℚ) + 5))

/-- Base forcing sequence `f_n = 16 t_n - t_{n+1}`. -/
@[expose] def dipoleBaseFRat (n : ℕ) : ℚ :=
  16 * dipoleBaseTRat n - dipoleBaseTRat (n + 1)

/-- Alternating forward difference `(-1)^j Δ^j a_n = ∑_{i=0}^j (-1)^i C(j, i) a_{n+i}`. -/
@[expose] def altDiff (a : ℕ → ℝ) (j n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * a (n + i)

/-- Every base rational term `t_n` is strictly positive. -/
theorem dipoleBaseTRat_pos (n : ℕ) : 0 < dipoleBaseTRat n := by
  unfold dipoleBaseTRat
  positivity

/-- The base forcing `f_n` admits the positive Hausdorff moment integral representation
`∫_0^1 z^(8n) ((16 - z^8)(1 - z^4) / 4) dz`. -/
theorem dipoleBaseFRat_eq_integral (n : ℕ) :
    (dipoleBaseFRat n : ℝ) =
      ∫ z in (0 : ℝ)..1, z ^ (8 * n) * ((16 - z ^ 8) * (1 - z ^ 4) / 4) := by
  have hexpand :
      (fun z : ℝ => z ^ (8 * n) * ((16 - z ^ 8) * (1 - z ^ 4) / 4)) =
      fun z : ℝ =>
        ((4 : ℝ) * z ^ (8 * n) - (4 : ℝ) * z ^ (8 * n + 4)) -
          ((1 / 4 : ℝ) * z ^ (8 * n + 8) - (1 / 4 : ℝ) * z ^ (8 * n + 12)) := by
    funext z
    simp only [pow_add]
    ring
  rw [hexpand]
  have hint : ∀ c : ℝ, ∀ k : ℕ, IntervalIntegrable (fun z : ℝ => c * z ^ k) volume 0 1 :=
    fun c k => (continuous_const.mul (continuous_pow k)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub ((hint 4 (8 * n)).sub (hint 4 (8 * n + 4)))
      ((hint (1 / 4) (8 * n + 8)).sub (hint (1 / 4) (8 * n + 12))),
    intervalIntegral.integral_sub (hint 4 (8 * n)) (hint 4 (8 * n + 4)),
    intervalIntegral.integral_sub (hint (1 / 4) (8 * n + 8)) (hint (1 / 4) (8 * n + 12)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, integral_pow, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  unfold dipoleBaseFRat dipoleBaseTRat
  push_cast
  have h1 : (8 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h5 : (8 * (n : ℝ) + 5) ≠ 0 := by positivity
  have h9 : (8 * (n : ℝ) + 9) ≠ 0 := by positivity
  have h13 : (8 * (n : ℝ) + 13) ≠ 0 := by positivity
  have h9' : (8 * ((n : ℝ) + 1) + 1) ≠ 0 := by positivity
  have h13' : (8 * ((n : ℝ) + 1) + 5) ≠ 0 := by positivity
  field_simp
  ring

/-- Exact prefix sum identity for the base forcing `f_n`. -/
theorem dipoleBaseFRat_prefix_sum (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (16 : ℚ) ^ (n - j) * dipoleBaseFRat j =
      (16 : ℚ) ^ (n + 1) * (1 / 5) - dipoleBaseTRat (n + 1) := by
  induction n with
  | zero =>
    simp only [dipoleBaseFRat, dipoleBaseTRat]
    norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hshift :
        ∑ j ∈ Finset.range (n + 1), (16 : ℚ) ^ (n + 1 - j) * dipoleBaseFRat j =
          16 * ∑ j ∈ Finset.range (n + 1), (16 : ℚ) ^ (n - j) * dipoleBaseFRat j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]
      ring
    rw [hshift, ih, dipoleBaseFRat, pow_succ]
    ring

/-- The base forcing `f_n` is strictly positive for all `n`. -/
theorem dipoleBaseFRat_pos (n : ℕ) : 0 < dipoleBaseFRat n := by
  unfold dipoleBaseFRat dipoleBaseTRat
  have h1 : (0 : ℚ) < 8 * (n : ℚ) + 1 := by positivity
  have h5 : (0 : ℚ) < 8 * (n : ℚ) + 5 := by positivity
  have hmul : (8 * (n : ℚ) + 1) * (8 * (n : ℚ) + 5) <
      (8 * ((n : ℚ) + 1) + 1) * (8 * ((n : ℚ) + 1) + 5) := by
    nlinarith
  have hlt : 1 / ((8 * ((n : ℚ) + 1) + 1) * (8 * ((n : ℚ) + 1) + 5)) <
      1 / ((8 * (n : ℚ) + 1) * (8 * (n : ℚ) + 5)) :=
    one_div_lt_one_div_of_lt (mul_pos h1 h5) hmul
  have hpos : (0 : ℚ) < 1 / ((8 * (n : ℚ) + 1) * (8 * (n : ℚ) + 5)) := by positivity
  push_cast
  linarith

/-- The weighted hexadecimal series of the base forcing converges to `16 / 5`. -/
theorem dipoleBaseFRat_hasSum :
    HasSum (fun n : ℕ => (dipoleBaseFRat n : ℝ) / (16 : ℝ) ^ n) (16 / 5) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n =>
    div_nonneg (by exact_mod_cast (dipoleBaseFRat_pos n).le) (by positivity))]
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hpartial : ∀ n : ℕ,
      ∑ j ∈ Finset.range (n + 1), (dipoleBaseFRat j : ℝ) / (16 : ℝ) ^ j =
        16 / 5 - (dipoleBaseTRat (n + 1) : ℝ) / (16 : ℝ) ^ n := by
    intro n
    have hq := congrArg (fun x : ℚ => (x : ℝ)) (dipoleBaseFRat_prefix_sum n)
    push_cast at hq
    have hpow : (16 : ℝ) ^ n ≠ 0 := by positivity
    have hlhs :
        ∑ j ∈ Finset.range (n + 1), (dipoleBaseFRat j : ℝ) / (16 : ℝ) ^ j =
          (∑ j ∈ Finset.range (n + 1), (16 : ℝ) ^ (n - j) * (dipoleBaseFRat j : ℝ)) /
            (16 : ℝ) ^ n := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h16 : (16 : ℝ) ^ (n - j) * (16 : ℝ) ^ j = (16 : ℝ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hjn]
      field_simp [hpow]
      rw [mul_assoc, mul_comm ((16 : ℝ) ^ j), h16]
    rw [hlhs, hq, sub_div, pow_succ]
    field_simp [hpow]
  simp_rw [hpartial]
  have hzero : Filter.Tendsto (fun n : ℕ => (dipoleBaseTRat (n + 1) : ℝ) / (16 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => div_nonneg (by exact_mod_cast (dipoleBaseTRat_pos _).le)
      (by positivity)) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
        (by norm_num : (1 / 16 : ℝ) < 1))
    have ht : (dipoleBaseTRat (n + 1) : ℝ) ≤ 1 := by
      unfold dipoleBaseTRat
      push_cast
      rw [div_le_one (by positivity)]
      nlinarith
    calc (dipoleBaseTRat (n + 1) : ℝ) / (16 : ℝ) ^ n
        ≤ 1 / (16 : ℝ) ^ n := div_le_div_of_nonneg_right ht (by positivity)
      _ = (1 / 16 : ℝ) ^ n := by rw [one_div_pow]
  simpa only [sub_zero] using tendsto_const_nhds.sub hzero

/-- Exact moment integral representation for all alternating forward differences of `f_n`. -/
theorem dipoleBaseF_altDiff_eq_integral (j n : ℕ) :
    altDiff (fun m => (dipoleBaseFRat m : ℝ)) j n =
      ∫ z in (0 : ℝ)..1,
        z ^ (8 * n) * (1 - z ^ 8) ^ j * ((16 - z ^ 8) * (1 - z ^ 4) / 4) := by
  unfold altDiff
  simp_rw [dipoleBaseFRat_eq_integral]
  have hpull :
      ∑ i ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ i * (j.choose i : ℝ) *
            ∫ z in (0 : ℝ)..1, z ^ (8 * (n + i)) * ((16 - z ^ 8) * (1 - z ^ 4) / 4) =
        ∑ i ∈ Finset.range (j + 1),
          ∫ z in (0 : ℝ)..1,
            (-1 : ℝ) ^ i * (j.choose i : ℝ) *
              (z ^ (8 * (n + i)) * ((16 - z ^ 8) * (1 - z ^ 4) / 4)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul]
  have hsum_int :
      ∀ s : Finset ℕ,
        ∑ i ∈ s,
            ∫ z in (0 : ℝ)..1,
              (-1 : ℝ) ^ i * (j.choose i : ℝ) *
                (z ^ (8 * (n + i)) * ((16 - z ^ 8) * (1 - z ^ 4) / 4)) =
          ∫ z in (0 : ℝ)..1,
            ∑ i ∈ s,
              (-1 : ℝ) ^ i * (j.choose i : ℝ) *
                (z ^ (8 * (n + i)) * ((16 - z ^ 8) * (1 - z ^ 4) / 4)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih]
      simp_rw [Finset.sum_insert ha]
      rw [← intervalIntegral.integral_add]
      · exact (by fun_prop : Continuous fun z : ℝ =>
          (-1 : ℝ) ^ a * (j.choose a : ℝ) *
            (z ^ (8 * (n + a)) * ((16 - z ^ 8) * (1 - z ^ 4) / 4))).intervalIntegrable 0 1
      · exact (by fun_prop : Continuous fun z : ℝ =>
          ∑ i ∈ s,
            (-1 : ℝ) ^ i * (j.choose i : ℝ) *
              (z ^ (8 * (n + i)) * ((16 - z ^ 8) * (1 - z ^ 4) / 4))).intervalIntegrable 0 1
  rw [hpull, hsum_int]
  refine intervalIntegral.integral_congr fun z _ => ?_
  have hbin : (1 - z ^ 8) ^ j =
      ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * z ^ (8 * i) := by
    rw [show (1 - z ^ 8 : ℝ) = -(z ^ 8) + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, neg_pow, ← pow_mul]
    ring
  rw [hbin, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.mul_add, pow_add]
  ring

private lemma beta_integral_eq (m n : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ m =
      (n.factorial : ℝ) * (m.factorial : ℝ) / ((n + m + 1).factorial : ℝ) := by
  induction m generalizing n with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero, integral_pow,
      one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.factorial_succ, Nat.cast_mul]
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast
    field_simp [hnf]
  | succ m ih =>
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 1)
      (u := fun x : ℝ => (1 - x) ^ (m + 1))
      (u' := fun x : ℝ => -(((m + 1 : ℕ) : ℝ) * (1 - x) ^ m))
      (v := fun x : ℝ => x ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
      (v' := fun x : ℝ => x ^ n)
      (fun x _ => by
        have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
        convert h1.pow (m + 1) using 1
        simp only [Nat.add_sub_cancel]
        ring)
      (fun x _ => by
        have h2 := (hasDerivAt_pow (n + 1) x).div_const ((n + 1 : ℕ) : ℝ)
        have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        convert h2 using 1
        simp only [Nat.add_sub_cancel]
        field_simp [hne])
      ((by fun_prop : Continuous fun x : ℝ =>
        -(((m + 1 : ℕ) : ℝ) * (1 - x) ^ m)).intervalIntegrable 0 1)
      ((continuous_pow n).intervalIntegrable 0 1)
    have hcomm :
        ∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ (m + 1) =
          ∫ u in (0 : ℝ)..1, (1 - u) ^ (m + 1) * u ^ n :=
      intervalIntegral.integral_congr fun u _ => mul_comm _ _
    rw [hcomm, hparts]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero _), zero_mul, sub_zero, zero_div, mul_zero]
    have hsimp :
        ∫ x in (0 : ℝ)..1,
            -(((m + 1 : ℕ) : ℝ) * (1 - x) ^ m) * (x ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) =
          -(((m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            ∫ x in (0 : ℝ)..1, x ^ (n + 1) * (1 - x) ^ m := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => by ring
    rw [hsimp, ih (n + 1)]
    have hidx : n + 1 + m + 1 = n + (m + 1) + 1 := by omega
    rw [hidx, Nat.factorial_succ n, Nat.factorial_succ m]
    push_cast
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hn1]
    ring

private lemma factorial_div_le_pow (n k : ℕ) :
    (n + k).factorial ≤ n.factorial * (n + k) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (n + (k + 1)).factorial = (n + k + 1) * (n + k).factorial := by
      rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ]
    rw [h1]
    calc (n + k + 1) * (n + k).factorial
        ≤ (n + k + 1) * (n.factorial * (n + k) ^ k) := Nat.mul_le_mul_left _ ih
      _ ≤ (n + k + 1) * (n.factorial * (n + (k + 1)) ^ k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k))
      _ = n.factorial * (n + (k + 1)) ^ (k + 1) := by
          rw [pow_succ]
          ring

private lemma dipoleBaseF_altDiff_beta_ge (j n : ℕ) :
    (15 / 64 : ℝ) *
        ((n.factorial : ℝ) * ((j + 1).factorial : ℝ) / ((n + j + 2).factorial : ℝ)) ≤
      altDiff (fun m => (dipoleBaseFRat m : ℝ)) j n := by
  rw [dipoleBaseF_altDiff_eq_integral]
  have hpoint :
      ∀ z ∈ Set.uIcc (0 : ℝ) 1,
        (15 / 64 : ℝ) * ((z ^ 8) ^ n * (1 - z ^ 8) ^ (j + 1) * (8 * z ^ 7)) ≤
          z ^ (8 * n) * (1 - z ^ 8) ^ j * ((16 - z ^ 8) * (1 - z ^ 4) / 4) := by
    intro z hz
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hz
    obtain ⟨hz0, hz1⟩ := hz
    have hz4 : z ^ 4 ≤ 1 := pow_le_one₀ hz0 hz1
    have hz7 : z ^ 7 ≤ 1 := pow_le_one₀ hz0 hz1
    have hz8 : z ^ 8 ≤ 1 := pow_le_one₀ hz0 hz1
    have h1z4 : 0 ≤ 1 - z ^ 4 := sub_nonneg.mpr hz4
    have h1z8 : 0 ≤ 1 - z ^ 8 := sub_nonneg.mpr hz8
    have hG : (15 / 8 : ℝ) * (1 - z ^ 8) ≤ (16 - z ^ 8) * (1 - z ^ 4) / 4 := by
      have hdiff : (16 - z ^ 8) * (1 - z ^ 4) / 4 - (15 / 8 : ℝ) * (1 - z ^ 8) =
          (1 - z ^ 4) * (15 * (1 - z ^ 4) + 2 * (1 - z ^ 8)) / 8 := by ring
      have hnn : 0 ≤ (1 - z ^ 4) * (15 * (1 - z ^ 4) + 2 * (1 - z ^ 8)) / 8 := by positivity
      linarith
    have hpow : (z ^ 8) ^ n * z ^ 7 ≤ z ^ (8 * n) := by
      rw [← pow_mul]
      calc z ^ (8 * n) * z ^ 7 ≤ z ^ (8 * n) * 1 :=
            mul_le_mul_of_nonneg_left hz7 (pow_nonneg hz0 _)
        _ = z ^ (8 * n) := mul_one _
    calc (15 / 64 : ℝ) * ((z ^ 8) ^ n * (1 - z ^ 8) ^ (j + 1) * (8 * z ^ 7))
        = (15 / 8 : ℝ) * ((z ^ 8) ^ n * z ^ 7 * (1 - z ^ 8) ^ j * (1 - z ^ 8)) := by
          rw [pow_succ]; ring
      _ ≤ (15 / 8 : ℝ) * (z ^ (8 * n) * (1 - z ^ 8) ^ j * (1 - z ^ 8)) := by gcongr
      _ = z ^ (8 * n) * (1 - z ^ 8) ^ j * ((15 / 8 : ℝ) * (1 - z ^ 8)) := by ring
      _ ≤ z ^ (8 * n) * (1 - z ^ 8) ^ j * ((16 - z ^ 8) * (1 - z ^ 4) / 4) := by gcongr
  have hint_le :
      ∫ z in (0 : ℝ)..1,
          (15 / 64 : ℝ) * ((z ^ 8) ^ n * (1 - z ^ 8) ^ (j + 1) * (8 * z ^ 7)) ≤
        ∫ z in (0 : ℝ)..1,
          z ^ (8 * n) * (1 - z ^ 8) ^ j * ((16 - z ^ 8) * (1 - z ^ 4) / 4) := by
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ (fun z hz => hpoint z (by
      rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]))
    · exact (by fun_prop : Continuous fun z : ℝ =>
        (15 / 64 : ℝ) * ((z ^ 8) ^ n * (1 - z ^ 8) ^ (j + 1) * (8 * z ^ 7))).intervalIntegrable
          0 1
    · exact (by fun_prop : Continuous fun z : ℝ =>
        z ^ (8 * n) * (1 - z ^ 8) ^ j * ((16 - z ^ 8) * (1 - z ^ 4) / 4)).intervalIntegrable 0 1
  have hsub :
      ∫ z in (0 : ℝ)..1, (z ^ 8) ^ n * (1 - z ^ 8) ^ (j + 1) * (8 * z ^ 7) =
        ∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ (j + 1) := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := 1)
      (f := fun z : ℝ => z ^ 8)
      (f' := fun z : ℝ => 8 * z ^ 7)
      (g := fun u : ℝ => u ^ n * (1 - u) ^ (j + 1))
      (fun x _ => by simpa using hasDerivAt_pow 8 x)
      (by fun_prop : Continuous fun z : ℝ => 8 * z ^ 7).continuousOn
      (by fun_prop : Continuous fun u : ℝ => u ^ n * (1 - u) ^ (j + 1))
    simpa only [zero_pow (by norm_num : 8 ≠ 0), one_pow, Function.comp_apply] using hcomp
  rw [intervalIntegral.integral_const_mul, hsub, beta_integral_eq,
    show n + (j + 1) + 1 = n + j + 2 by omega] at hint_le
  exact hint_le

/-- Universal Beta-integral lower bound for all `j ≥ 0` and `n ≥ 0`. -/
theorem dipoleBaseF_altDiff_ge_all (j n : ℕ) :
    15 / (64 * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2)) ≤
      altDiff (fun m => (dipoleBaseFRat m : ℝ)) j n := by
  have hfac : ((n + j + 2).factorial : ℝ) ≤
      (n.factorial : ℝ) * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2) := by
    have h := factorial_div_le_pow n (j + 2)
    rw [show n + (j + 2) = n + j + 2 by omega] at h
    exact_mod_cast h
  have hj1 : (1 : ℝ) ≤ ((j + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (j + 1)
  have hden2 : (0 : ℝ) < ((n + j + 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (n + j + 2)
  have hbound :
      15 / (64 * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2)) ≤
        (15 / 64 : ℝ) *
          ((n.factorial : ℝ) * ((j + 1).factorial : ℝ) / ((n + j + 2).factorial : ℝ)) := by
    rw [div_le_iff₀ (by positivity)]
    have hstep : ((n + j + 2).factorial : ℝ) ≤
        (n.factorial : ℝ) * ((j + 1).factorial : ℝ) * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2) := by
      calc ((n + j + 2).factorial : ℝ)
          ≤ (n.factorial : ℝ) * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2) := hfac
        _ = (n.factorial : ℝ) * 1 * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2) := by ring
        _ ≤ (n.factorial : ℝ) * ((j + 1).factorial : ℝ) *
              ((n + j + 2 : ℕ) : ℝ) ^ (j + 2) := by
            gcongr
    have hdiv : 1 ≤ ((n.factorial : ℝ) * ((j + 1).factorial : ℝ) /
        ((n + j + 2).factorial : ℝ)) * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2) := by
      rw [div_mul_eq_mul_div, one_le_div hden2]
      exact hstep
    calc (15 : ℝ) = (15 : ℝ) * 1 := by ring
      _ ≤ (15 : ℝ) * (((n.factorial : ℝ) * ((j + 1).factorial : ℝ) /
            ((n + j + 2).factorial : ℝ)) * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2)) := by gcongr
      _ = (15 / 64 : ℝ) * ((n.factorial : ℝ) * ((j + 1).factorial : ℝ) /
            ((n + j + 2).factorial : ℝ)) * (64 * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2)) := by ring
  exact hbound.trans (dipoleBaseF_altDiff_beta_ge j n)

/-- Sharper Beta-integral lower bound for `1 ≤ j` (using `(j + 1)! ≥ 2`). -/
theorem dipoleBaseF_altDiff_ge (j n : ℕ) (hj : 1 ≤ j) :
    15 / (32 * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2)) ≤
      altDiff (fun m => (dipoleBaseFRat m : ℝ)) j n := by
  have hfac : ((n + j + 2).factorial : ℝ) ≤
      (n.factorial : ℝ) * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2) := by
    have h := factorial_div_le_pow n (j + 2)
    rw [show n + (j + 2) = n + j + 2 by omega] at h
    exact_mod_cast h
  have hj2 : (2 : ℝ) ≤ ((j + 1).factorial : ℝ) := by
    have hnat : 2 ≤ (j + 1).factorial := by
      calc 2 = (2 : ℕ).factorial := by norm_num
        _ ≤ (j + 1).factorial := Nat.factorial_le (by omega)
    exact_mod_cast hnat
  have hden2 : (0 : ℝ) < ((n + j + 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (n + j + 2)
  have hbound :
      15 / (32 * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2)) ≤
        (15 / 64 : ℝ) *
          ((n.factorial : ℝ) * ((j + 1).factorial : ℝ) / ((n + j + 2).factorial : ℝ)) := by
    rw [div_le_iff₀ (by positivity)]
    have hstep : 2 * ((n + j + 2).factorial : ℝ) ≤
        (n.factorial : ℝ) * ((j + 1).factorial : ℝ) * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2) := by
      calc 2 * ((n + j + 2).factorial : ℝ)
          ≤ 2 * ((n.factorial : ℝ) * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2)) := by gcongr
        _ = (n.factorial : ℝ) * 2 * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2) := by ring
        _ ≤ (n.factorial : ℝ) * ((j + 1).factorial : ℝ) *
              ((n + j + 2 : ℕ) : ℝ) ^ (j + 2) := by
            gcongr
    have hdiv : 2 ≤ ((n.factorial : ℝ) * ((j + 1).factorial : ℝ) /
        ((n + j + 2).factorial : ℝ)) * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hden2]
      exact hstep
    calc (15 : ℝ) = (15 / 2 : ℝ) * 2 := by ring
      _ ≤ (15 / 2 : ℝ) * (((n.factorial : ℝ) * ((j + 1).factorial : ℝ) /
            ((n + j + 2).factorial : ℝ)) * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2)) := by gcongr
      _ = (15 / 64 : ℝ) * ((n.factorial : ℝ) * ((j + 1).factorial : ℝ) /
            ((n + j + 2).factorial : ℝ)) * (32 * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2)) := by ring
  exact hbound.trans (dipoleBaseF_altDiff_beta_ge j n)

/-! ### Section 2: Pure-integer dipole span `dipoleSpan` and threshold `dipoleThreshold` -/

/-- Safety offset `R_K = ⌈K / 2⌉ + 1` in the dipole span. -/
@[expose] def dipoleRK (K : ℕ) : ℕ :=
  (K + 1) / 2 + 1

/-- Pure-integer dipole span `r_K(m) = ⌊log_16(m^(K+2))⌋ + 1 + R_K`. -/
@[expose] def dipoleSpan (K m : ℕ) : ℕ :=
  Nat.log 16 (m ^ (K + 2)) + 1 + dipoleRK K

/-- Explicit polynomial threshold `m₀(K) = 144 (K + 2)^4` above which all span regularity
bounds hold. -/
@[expose] def dipoleThreshold (K : ℕ) : ℕ :=
  144 * (K + 2) ^ 4

/-- `dipoleSpan K` is monotone in `m`. -/
theorem dipoleSpan_mono (K : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    dipoleSpan K m₁ ≤ dipoleSpan K m₂ := by
  unfold dipoleSpan
  have hp : m₁ ^ (K + 2) ≤ m₂ ^ (K + 2) := Nat.pow_le_pow_left h (K + 2)
  have hl : Nat.log 16 (m₁ ^ (K + 2)) ≤ Nat.log 16 (m₂ ^ (K + 2)) := Nat.log_mono_right hp
  omega

/-- Strict lower bound `16 ^ R_K * m ^ (K + 2) < 16 ^ r_K(m)`. -/
theorem dipoleSpan_pow_gt (K m : ℕ) :
    16 ^ dipoleRK K * m ^ (K + 2) < 16 ^ dipoleSpan K m := by
  unfold dipoleSpan
  rw [pow_add 16, mul_comm (16 ^ (Nat.log 16 (m ^ (K + 2)) + 1))]
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 16) (m ^ (K + 2))) (by positivity)

/-- Polynomial upper bound `16 ^ r_K(m) ≤ 16 ^ (R_K + 1) * (m + 1) ^ (K + 2)` for all `m`. -/
theorem dipoleSpan_pow_le_succ (K m : ℕ) :
    16 ^ dipoleSpan K m ≤ 16 ^ (dipoleRK K + 1) * (m + 1) ^ (K + 2) := by
  unfold dipoleSpan
  have hlog : 16 ^ Nat.log 16 (m ^ (K + 2)) ≤ (m + 1) ^ (K + 2) := by
    by_cases hm : m = 0
    · subst hm
      simp [zero_pow (by omega : K + 2 ≠ 0)]
    · have hne : m ^ (K + 2) ≠ 0 := pow_ne_zero _ hm
      exact (Nat.pow_log_le_self 16 hne).trans (Nat.pow_le_pow_left (Nat.le_succ m) (K + 2))
  calc 16 ^ (Nat.log 16 (m ^ (K + 2)) + 1 + dipoleRK K)
      = 16 ^ (dipoleRK K + 1) * 16 ^ Nat.log 16 (m ^ (K + 2)) := by
        rw [show Nat.log 16 (m ^ (K + 2)) + 1 + dipoleRK K =
          (dipoleRK K + 1) + Nat.log 16 (m ^ (K + 2)) by omega, pow_add]
    _ ≤ 16 ^ (dipoleRK K + 1) * (m + 1) ^ (K + 2) := Nat.mul_le_mul_left _ hlog

private lemma log16_le_succ_of_le_mul {a b : ℕ} (h : b ≤ 16 * a) :
    Nat.log 16 b ≤ Nat.log 16 a + 1 := by
  by_cases hb : b = 0
  · subst hb
    simp
  · have hlt : b < 16 ^ (Nat.log 16 a + 2) := by
      have ha : a < 16 ^ (Nat.log 16 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
      calc b ≤ 16 * a := h
        _ < 16 * 16 ^ (Nat.log 16 a + 1) := Nat.mul_lt_mul_of_pos_left ha (by norm_num)
        _ = 16 ^ (Nat.log 16 a + 2) := by
            rw [← pow_succ', show Nat.log 16 a + 1 + 1 = Nat.log 16 a + 2 by omega]
    have hlog := Nat.log_lt_of_lt_pow hb hlt
    omega

private lemma pow_le_sixteen_mul_pow_of_sub {a b d : ℕ} (hab : a ≤ b) (hb : 0 < b)
    (h : 2 * d * (b - a) ≤ b) : b ^ d ≤ 16 * a ^ d := by
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  let x : ℚ := -(((b - a : ℕ) : ℚ) / (b : ℚ))
  have hx_ge : (-2 : ℚ) ≤ x := by
    dsimp [x]
    have hba : ((b - a : ℕ) : ℚ) ≤ (b : ℚ) := by exact_mod_cast Nat.sub_le b a
    have hdiv : ((b - a : ℕ) : ℚ) / (b : ℚ) ≤ 1 := (div_le_one hbQ).mpr hba
    linarith
  have hbern := one_add_mul_le_pow hx_ge d
  have h1x : 1 + x = (a : ℚ) / (b : ℚ) := by
    dsimp [x]
    rw [Nat.cast_sub hab]
    field_simp [hbQ.ne']
    ring
  have hdx : (1 / 2 : ℚ) ≤ 1 + (d : ℚ) * x := by
    dsimp [x]
    have hQ : (2 : ℚ) * (d : ℚ) * ((b - a : ℕ) : ℚ) ≤ (b : ℚ) := by exact_mod_cast h
    rw [show 1 + (d : ℚ) * -(((b - a : ℕ) : ℚ) / (b : ℚ)) =
      1 - (d : ℚ) * ((b - a : ℕ) : ℚ) / (b : ℚ) by ring]
    have hdiv : (d : ℚ) * ((b - a : ℕ) : ℚ) / (b : ℚ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hbQ (by norm_num)]
      linarith
    linarith
  have hpowQ : (1 / 2 : ℚ) ≤ ((a : ℚ) / (b : ℚ)) ^ d := by
    rw [← h1x]
    exact hdx.trans hbern
  rw [div_pow, le_div_iff₀ (pow_pos hbQ d)] at hpowQ
  have hQ16 : ((b ^ d : ℕ) : ℚ) ≤ ((16 * a ^ d : ℕ) : ℚ) := by
    push_cast
    have ha0 : (0 : ℚ) ≤ (a : ℚ) ^ d := by positivity
    linarith
  exact_mod_cast hQ16

private lemma mul_log16_succ_le_of_sq {B m : ℕ} (hm : 4 * B ^ 2 ≤ m) :
    B * (Nat.log 16 m + 1) ≤ m := by
  by_cases hB : B = 0
  · subst hB; simp
  · have hm_pos : 0 < m := by
      have hB1 : 1 ≤ B := Nat.pos_of_ne_zero hB
      nlinarith
    set k := Nat.log 16 m
    by_cases hk : k + 1 ≤ 4 * B
    · calc B * (k + 1) ≤ B * (4 * B) := Nat.mul_le_mul_left B hk
        _ = 4 * B ^ 2 := by ring
        _ ≤ m := hm
    · have hlt : k < 2 ^ k := Nat.lt_two_pow_self
      have hk2 : k + 1 ≤ 2 ^ k := hlt
      have hB2 : B ≤ 2 ^ k := by omega
      have h16 : 16 ^ k ≤ m := Nat.pow_log_le_self 16 (Nat.ne_of_gt hm_pos)
      calc B * (k + 1) ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul hB2 hk2
        _ = (2 * 2) ^ k := (mul_pow 2 2 k).symm
        _ = 4 ^ k := by norm_num
        _ ≤ 16 ^ k := Nat.pow_le_pow_left (by norm_num) k
        _ ≤ m := h16

/-- Above `dipoleThreshold K`, the span satisfies `2 * (K + 2) * dipoleSpan K m ≤ m`. -/
theorem two_mul_dipoleSpan_le (K m : ℕ) (hm : dipoleThreshold K ≤ m) :
    2 * (K + 2) * dipoleSpan K m ≤ m := by
  have hm_pos : 0 < m := by
    have h1 : 144 * 2 ^ 4 ≤ dipoleThreshold K := by
      unfold dipoleThreshold
      exact Nat.mul_le_mul_left 144 (Nat.pow_le_pow_left (by omega) 4)
    omega
  have hlog_pow : Nat.log 16 (m ^ (K + 2)) ≤ (K + 2) * (Nat.log 16 m + 1) := by
    have hm_lt : m < 16 ^ (Nat.log 16 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hp_lt : m ^ (K + 2) < 16 ^ ((K + 2) * (Nat.log 16 m + 1)) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_lt_pow_left hm_lt (by omega)
    exact (Nat.log_lt_of_lt_pow (pow_ne_zero _ (Nat.ne_of_gt hm_pos)) hp_lt).le
  have hrk : 1 + dipoleRK K ≤ 2 * (K + 2) := by
    unfold dipoleRK
    omega
  have hspan_le : dipoleSpan K m ≤ 3 * (K + 2) * (Nat.log 16 m + 1) := by
    unfold dipoleSpan
    have hmul : 2 * (K + 2) ≤ 2 * (K + 2) * (Nat.log 16 m + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    calc Nat.log 16 (m ^ (K + 2)) + 1 + dipoleRK K
        ≤ (K + 2) * (Nat.log 16 m + 1) + 2 * (K + 2) := by omega
      _ ≤ (K + 2) * (Nat.log 16 m + 1) + 2 * (K + 2) * (Nat.log 16 m + 1) :=
          Nat.add_le_add_left hmul _
      _ = 3 * (K + 2) * (Nat.log 16 m + 1) := by ring
  have hsq : 4 * (6 * (K + 2) ^ 2) ^ 2 ≤ m := by
    calc 4 * (6 * (K + 2) ^ 2) ^ 2 = 144 * (K + 2) ^ 4 := by ring
      _ = dipoleThreshold K := rfl
      _ ≤ m := hm
  calc 2 * (K + 2) * dipoleSpan K m
      ≤ 2 * (K + 2) * (3 * (K + 2) * (Nat.log 16 m + 1)) := Nat.mul_le_mul_left _ hspan_le
    _ = (6 * (K + 2) ^ 2) * (Nat.log 16 m + 1) := by ring
    _ ≤ m := mul_log16_succ_le_of_sq hsq

/-- Above `dipoleThreshold K`, the span is at most `m / 2`. -/
theorem two_mul_span_le (K m : ℕ) (hm : dipoleThreshold K ≤ m) :
    2 * dipoleSpan K m ≤ m := by
  have h := two_mul_dipoleSpan_le K m hm
  have h2 : 2 ≤ 2 * (K + 2) := by omega
  exact (Nat.mul_le_mul_right _ h2).trans h

/-- Above `dipoleThreshold K`, `m - dipoleSpan K m ≥ 2 * K + 2`. -/
theorem sub_dipoleSpan_ge (K m : ℕ) (hm : dipoleThreshold K ≤ m) :
    2 * K + 2 ≤ m - dipoleSpan K m := by
  have hhalf := two_mul_span_le K m hm
  have hm_ge : 4 * (K + 2) ≤ m := by
    have hpow : K + 2 ≤ (K + 2) ^ 4 := by
      calc K + 2 = (K + 2) ^ 1 := (pow_one _).symm
        _ ≤ (K + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc 4 * (K + 2) ≤ 144 * (K + 2) ^ 4 := by omega
      _ = dipoleThreshold K := rfl
      _ ≤ m := hm
  omega

/-- Above `dipoleThreshold K`, advancing `m` by `2` increases `dipoleSpan K` by at most `1`. -/
theorem dipoleSpan_add_two_le (K m : ℕ) (hm : dipoleThreshold K ≤ m) :
    dipoleSpan K (m + 2) ≤ dipoleSpan K m + 1 := by
  have hm_ge : 4 * (K + 2) ≤ m := by
    have hpow : K + 2 ≤ (K + 2) ^ 4 := by
      calc K + 2 = (K + 2) ^ 1 := (pow_one _).symm
        _ ≤ (K + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc 4 * (K + 2) ≤ 144 * (K + 2) ^ 4 := by omega
      _ = dipoleThreshold K := rfl
      _ ≤ m := hm
  have hpow : (m + 2) ^ (K + 2) ≤ 16 * m ^ (K + 2) := by
    refine pow_le_sixteen_mul_pow_of_sub (by omega) (by omega) ?_
    rw [Nat.add_sub_cancel_left]
    omega
  have hlog := log16_le_succ_of_le_mul hpow
  unfold dipoleSpan
  omega

/-- Above `dipoleThreshold K`, advancing `m` by `1` increases `dipoleSpan K` by at most `1`. -/
theorem dipoleSpan_add_one_le (K m : ℕ) (hm : dipoleThreshold K ≤ m) :
    dipoleSpan K (m + 1) ≤ dipoleSpan K m + 1 :=
  (dipoleSpan_mono K (by omega : m + 1 ≤ m + 2)).trans (dipoleSpan_add_two_le K m hm)

/-- Above `dipoleThreshold K`, `m ↦ m - dipoleSpan K m` is nondecreasing. -/
theorem sub_dipoleSpan_mono (K : ℕ) {m₁ m₂ : ℕ}
    (hm₁ : dipoleThreshold K ≤ m₁) (h : m₁ ≤ m₂) :
    m₁ - dipoleSpan K m₁ ≤ m₂ - dipoleSpan K m₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep :
        m₁ + k - dipoleSpan K (m₁ + k) ≤ m₁ + (k + 1) - dipoleSpan K (m₁ + (k + 1)) := by
      have hm : dipoleThreshold K ≤ m₁ + k := by omega
      have h1 := dipoleSpan_add_one_le K (m₁ + k) hm
      have h2 := two_mul_span_le K (m₁ + k) hm
      rw [← add_assoc]
      omega
    exact ih.trans hstep

/-- Above `dipoleThreshold K`, `dipoleSpan K m ≤ dipoleSpan K (m - dipoleSpan K m) + 1`. -/
theorem dipoleSpan_le_succ_sub (K m : ℕ) (hm : dipoleThreshold K ≤ m) :
    dipoleSpan K m ≤ dipoleSpan K (m - dipoleSpan K m) + 1 := by
  have h2 := two_mul_dipoleSpan_le K m hm
  have hle : dipoleSpan K m ≤ m := by
    have := two_mul_span_le K m hm
    omega
  have hm_pos : 0 < m := by
    have := sub_dipoleSpan_ge K m hm
    omega
  have hpow : m ^ (K + 2) ≤ 16 * (m - dipoleSpan K m) ^ (K + 2) := by
    refine pow_le_sixteen_mul_pow_of_sub (Nat.sub_le _ _) hm_pos ?_
    rw [Nat.sub_sub_self hle]
    exact h2
  have hlog := log16_le_succ_of_le_mul hpow
  change Nat.log 16 (m ^ (K + 2)) + 1 + dipoleRK K ≤
    Nat.log 16 ((m - dipoleSpan K m) ^ (K + 2)) + 1 + dipoleRK K + 1
  omega

/-! ### Section 3: Dipole perturbation, forcing, partial sums, and orbit identities -/

/-- Single dipole weight `b_m / (16 ^ r_K(m) + 1)` active for `m ≥ dipoleThreshold K`. -/
@[expose] def dipoleTermRat (K : ℕ) (b : ℕ → Bool) (m : ℕ) : ℚ :=
  if dipoleThreshold K ≤ m ∧ b m then 1 / ((16 : ℚ) ^ dipoleSpan K m + 1) else 0

/-- Start-of-dipole contributions arriving at index `n` (`m ≥ m₀` with `m - r_K(m) = n`). -/
@[expose] def dipoleStartSumRat (K : ℕ) (b : ℕ → Bool) (n : ℕ) : ℚ :=
  ∑ m ∈ (Finset.Icc (dipoleThreshold K) (2 * n)).filter (fun m => m - dipoleSpan K m = n),
    dipoleTermRat K b m

/-- Total dipole perturbation `s_n`. -/
@[expose] def dipolePertRat (K : ℕ) (b : ℕ → Bool) (n : ℕ) : ℚ :=
  dipoleStartSumRat K b n + dipoleTermRat K b n

/-- Complete positive rational forcing `c_n = f_n + s_n`. -/
@[expose] def dipoleForcingRat (K : ℕ) (b : ℕ → Bool) (n : ℕ) : ℚ :=
  dipoleBaseFRat n + dipolePertRat K b n

/-- Exact rational partial sum `∑_{j=0}^n 16^{n - j} c_j`. -/
@[expose] def dipolePartialSumRat (K : ℕ) (b : ℕ → Bool) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1), (16 : ℚ) ^ (n - j) * dipoleForcingRat K b j

/-- Active-dipole remainder `σ_n` at step `n`. -/
@[expose] def dipoleSigmaRat (K : ℕ) (b : ℕ → Bool) (n : ℕ) : ℚ :=
  ∑ m ∈ (Finset.Icc (dipoleThreshold K) (2 * n)).filter
      (fun m => n < m ∧ m - dipoleSpan K m ≤ n),
    (16 : ℚ) ^ (n - (m - dipoleSpan K m)) * dipoleTermRat K b m

/-- Integer contribution of completed dipoles `m ∈ [m₀, n]`. -/
@[expose] def dipoleCompletedInt (K : ℕ) (b : ℕ → Bool) (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc (dipoleThreshold K) n, if b m then 16 ^ (n - m) else 0

/-- Exact rational value of the cancelling-dipole orbit. -/
@[expose] def dipoleOrbitRat (K : ℕ) (b : ℕ → Bool) : ℕ → ℚ
  | 0 => 0
  | n + 1 => 1 / 5 - dipoleBaseTRat (n + 1) + dipoleSigmaRat K b n

/-- Hexadecimal recurrence initialized at `0` driven by `dipoleForcingRat K b`. -/
@[expose] noncomputable def dipoleOrbit (K : ℕ) (b : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | n + 1 => Int.fract (16 * dipoleOrbit K b n + (dipoleForcingRat K b n : ℝ))

/-- Weighted hexadecimal limit `θ = 16 / 5 + ∑' m, [m ≥ m₀ ∧ b m] / 16 ^ m`. -/
@[expose] noncomputable def dipoleLimit (K : ℕ) (b : ℕ → Bool) : ℝ :=
  16 / 5 + ∑' m : ℕ, if dipoleThreshold K ≤ m ∧ b m then (1 : ℝ) / (16 : ℝ) ^ m else 0

private lemma dipoleTermRat_nonneg (K : ℕ) (b : ℕ → Bool) (m : ℕ) :
    0 ≤ dipoleTermRat K b m := by
  unfold dipoleTermRat
  split_ifs
  · positivity
  · exact le_rfl

private lemma dipolePertRat_nonneg (K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    0 ≤ dipolePertRat K b n := by
  unfold dipolePertRat dipoleStartSumRat
  exact add_nonneg (Finset.sum_nonneg fun _ _ => dipoleTermRat_nonneg K b _)
    (dipoleTermRat_nonneg K b n)

/-- At most two indices `m ≥ dipoleThreshold K` satisfy `m - dipoleSpan K m = n`. -/
theorem dipoleStartFilter_card_le_two (K n : ℕ) :
    ((Finset.Icc (dipoleThreshold K) (2 * n)).filter
      (fun m => m - dipoleSpan K m = n)).card ≤ 2 := by
  set S := (Finset.Icc (dipoleThreshold K) (2 * n)).filter (fun m => m - dipoleSpan K m = n)
  by_cases hS : S.Nonempty
  · set m₀ := S.min' hS
    have hm₀ : m₀ ∈ S := S.min'_mem hS
    have hsub : S ⊆ ({m₀, m₀ + 1} : Finset ℕ) := by
      intro m hm
      have hge : m₀ ≤ m := S.min'_le m hm
      have hm₀_ge : dipoleThreshold K ≤ m₀ :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₀).1).1
      have hm₀_eq : m₀ - dipoleSpan K m₀ = n := (Finset.mem_filter.mp hm₀).2
      have hm_eq : m - dipoleSpan K m = n := (Finset.mem_filter.mp hm).2
      have hle : m ≤ m₀ + 1 := by
        by_contra hgt
        have h2 : m₀ + 2 ≤ m := by omega
        have hmono := sub_dipoleSpan_mono K (by omega : dipoleThreshold K ≤ m₀ + 2) h2
        have hstep := dipoleSpan_add_two_le K m₀ hm₀_ge
        have hspan := two_mul_span_le K m₀ hm₀_ge
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

/-- Exact rational decomposition of the dipole perturbation prefix sum into an integer
completed-dipole sum plus the active remainder `dipoleSigmaRat`. -/
theorem dipolePertRat_prefix_sum (K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (16 : ℚ) ^ (n - j) * dipolePertRat K b j =
      (dipoleCompletedInt K b n : ℚ) + dipoleSigmaRat K b n := by
  unfold dipolePertRat
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  have hstart :
      ∑ j ∈ Finset.range (n + 1), (16 : ℚ) ^ (n - j) * dipoleStartSumRat K b j =
        ∑ m ∈ (Finset.Icc (dipoleThreshold K) (2 * n)).filter
            (fun m => m - dipoleSpan K m ≤ n),
          (16 : ℚ) ^ (n - (m - dipoleSpan K m)) * dipoleTermRat K b m := by
    unfold dipoleStartSumRat
    simp_rw [Finset.mul_sum]
    have hre :
        ∑ j ∈ Finset.range (n + 1),
            ∑ m ∈ (Finset.Icc (dipoleThreshold K) (2 * j)).filter
                (fun m => m - dipoleSpan K m = j),
              (16 : ℚ) ^ (n - j) * dipoleTermRat K b m =
          ∑ j ∈ Finset.range (n + 1),
            ∑ m ∈ (Finset.Icc (dipoleThreshold K) (2 * n)).filter
                (fun m => m - dipoleSpan K m = j),
              (16 : ℚ) ^ (n - j) * dipoleTermRat K b m := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hm1, hm2⟩, heq⟩
        exact ⟨⟨hm1, by omega⟩, heq⟩
      · rintro ⟨⟨hm1, _⟩, heq⟩
        have hspan := two_mul_span_le K m hm1
        exact ⟨⟨hm1, by omega⟩, heq⟩
    rw [hre]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.Icc (dipoleThreshold K) (2 * n)).filter (fun m => m - dipoleSpan K m ≤ n))
      (t := Finset.range (n + 1))
      (g := fun m => m - dipoleSpan K m)
      (f := fun m => (16 : ℚ) ^ (n - (m - dipoleSpan K m)) * dipoleTermRat K b m)
      (fun m hm => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hm).2))
    rw [← hfib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hset :
        ((Finset.Icc (dipoleThreshold K) (2 * n)).filter (fun m => m - dipoleSpan K m ≤ n)).filter
            (fun m => m - dipoleSpan K m = j) =
          (Finset.Icc (dipoleThreshold K) (2 * n)).filter (fun m => m - dipoleSpan K m = j) := by
      ext m
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hm, _⟩, heq⟩; exact ⟨hm, heq⟩
      · rintro ⟨hm, heq⟩; exact ⟨⟨hm, by omega⟩, heq⟩
    rw [hset]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.mp hm).2]
  have hend :
      ∑ j ∈ Finset.range (n + 1), (16 : ℚ) ^ (n - j) * dipoleTermRat K b j =
        ∑ m ∈ Finset.Icc (dipoleThreshold K) n, (16 : ℚ) ^ (n - m) * dipoleTermRat K b m := by
    have hsub : Finset.Icc (dipoleThreshold K) n ⊆ Finset.range (n + 1) := by
      intro m hm
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)
    symm
    refine Finset.sum_subset hsub fun m hm hmnot => ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hlt : ¬ dipoleThreshold K ≤ m := by
      intro hge
      exact hmnot (Finset.mem_Icc.mpr ⟨hge, hmn⟩)
    simp [dipoleTermRat, hlt]
  have hsplit :
      ∑ m ∈ (Finset.Icc (dipoleThreshold K) (2 * n)).filter (fun m => m - dipoleSpan K m ≤ n),
          (16 : ℚ) ^ (n - (m - dipoleSpan K m)) * dipoleTermRat K b m =
        (∑ m ∈ Finset.Icc (dipoleThreshold K) n,
            (16 : ℚ) ^ (n - (m - dipoleSpan K m)) * dipoleTermRat K b m) +
          dipoleSigmaRat K b n := by
    unfold dipoleSigmaRat
    have hpart := Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc (dipoleThreshold K) (2 * n)).filter (fun m => m - dipoleSpan K m ≤ n))
      (fun m => m ≤ n)
      (fun m => (16 : ℚ) ^ (n - (m - dipoleSpan K m)) * dipoleTermRat K b m)
    rw [← hpart]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨h1, _⟩, _⟩, hle⟩; exact ⟨h1, hle⟩
      · rintro ⟨h1, hle⟩; exact ⟨⟨⟨h1, by omega⟩, by omega⟩, hle⟩
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, not_le]
      tauto
  rw [hstart, hend, hsplit, add_right_comm, ← Finset.sum_add_distrib]
  refine congrArg (· + dipoleSigmaRat K b n) ?_
  unfold dipoleCompletedInt
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
  have hspan := two_mul_span_le K m hm1
  have hexp : n - (m - dipoleSpan K m) = (n - m) + dipoleSpan K m := by omega
  unfold dipoleTermRat
  by_cases hbm : b m = true
  · simp only [hm1, hbm, and_self, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
    rw [hexp, pow_add]
    have hden : ((16 : ℚ) ^ dipoleSpan K m + 1) ≠ 0 := by positivity
    field_simp [hden]
  · simp [hbm]

/-- Exact rational decomposition of `dipolePartialSumRat K b n` into an integer plus
`dipoleOrbitRat K b (n + 1)`. -/
theorem dipolePartialSumRat_eq_nat_add_orbitRat (K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    dipolePartialSumRat K b n =
      (((16 ^ (n + 1) - 1) / 5 + dipoleCompletedInt K b n : ℕ) : ℚ) +
        dipoleOrbitRat K b (n + 1) := by
  unfold dipolePartialSumRat dipoleForcingRat dipoleOrbitRat
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, dipoleBaseFRat_prefix_sum, dipolePertRat_prefix_sum]
  have hdvd : 5 ∣ 16 ^ (n + 1) - 1 := by
    have hmod : 16 ^ (n + 1) % 5 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    have hpos : 1 ≤ 16 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have h16 : (16 : ℚ) ^ (n + 1) * (1 / 5) = (((16 ^ (n + 1) - 1) / 5 : ℕ) : ℚ) + 1 / 5 := by
    have hnat : 5 * ((16 ^ (n + 1) - 1) / 5) + 1 = 16 ^ (n + 1) := by
      have hpos : 1 ≤ 16 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hm := Nat.mul_div_cancel' hdvd
      omega
    have hq : (5 : ℚ) * (((16 ^ (n + 1) - 1) / 5 : ℕ) : ℚ) + 1 = (16 : ℚ) ^ (n + 1) := by
      exact_mod_cast hnat
    linarith
  push_cast
  linarith

private lemma geom_sum_Icc_sixteen (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, (1 / 16 : ℚ) ^ d = (1 - (1 / 16 : ℚ) ^ n) / 15 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hins : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    rw [hins, Finset.sum_insert hnot, ih, pow_succ]
    ring

/-- Active-dipole remainder bounds: `0 ≤ dipoleSigmaRat K b n < 1 / 15`. -/
theorem dipoleSigmaRat_bounds (K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    0 ≤ dipoleSigmaRat K b n ∧ dipoleSigmaRat K b n < 1 / 15 := by
  constructor
  · unfold dipoleSigmaRat
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (dipoleTermRat_nonneg K b _)
  · unfold dipoleSigmaRat
    set S := (Finset.Icc (dipoleThreshold K) (2 * n)).filter
      (fun m => n < m ∧ m - dipoleSpan K m ≤ n)
    have hterm :
        ∀ m ∈ S,
          (16 : ℚ) ^ (n - (m - dipoleSpan K m)) * dipoleTermRat K b m ≤
            (1 / 16 : ℚ) ^ (m - n) := by
      intro m hm
      obtain ⟨hIcc, hgt, hle⟩ := Finset.mem_filter.mp hm
      have hm1 : dipoleThreshold K ≤ m := (Finset.mem_Icc.mp hIcc).1
      have hspan := two_mul_span_le K m hm1
      have hexp : n - (m - dipoleSpan K m) + (m - n) = dipoleSpan K m := by omega
      unfold dipoleTermRat
      split_ifs
      · rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul : (16 : ℚ) ^ (n - (m - dipoleSpan K m)) * (16 : ℚ) ^ (m - n) =
            (16 : ℚ) ^ dipoleSpan K m := by
          rw [← pow_add, hexp]
        rw [hmul, one_mul]
        linarith
      · rw [mul_zero]
        positivity
    have hinj : Set.InjOn (fun m => m - n) (S : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have h1 : n < m₁ := (Finset.mem_filter.mp hm₁).2.1
      have h2 : n < m₂ := (Finset.mem_filter.mp hm₂).2.1
      dsimp at heq
      omega
    have hsub : S.image (fun m => m - n) ⊆ Finset.Icc 1 n := by
      intro d hd
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hIcc, hgt, _⟩ := Finset.mem_filter.mp hm
      have hle2 : m ≤ 2 * n := (Finset.mem_Icc.mp hIcc).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum_le :
        ∑ m ∈ S, (16 : ℚ) ^ (n - (m - dipoleSpan K m)) * dipoleTermRat K b m ≤
          ∑ d ∈ Finset.Icc 1 n, (1 / 16 : ℚ) ^ d := by
      calc ∑ m ∈ S, (16 : ℚ) ^ (n - (m - dipoleSpan K m)) * dipoleTermRat K b m
          ≤ ∑ m ∈ S, (1 / 16 : ℚ) ^ (m - n) := Finset.sum_le_sum hterm
        _ = ∑ d ∈ S.image (fun m => m - n), (1 / 16 : ℚ) ^ d :=
            (Finset.sum_image hinj).symm
        _ ≤ ∑ d ∈ Finset.Icc 1 n, (1 / 16 : ℚ) ^ d :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    rw [geom_sum_Icc_sixteen] at hsum_le
    have hpow_pos : (0 : ℚ) < (1 / 16 : ℚ) ^ n := by positivity
    linarith

/-- Every positive rational orbit value lies in `[112 / 585, 4 / 15)`. -/
theorem dipoleOrbitRat_succ_bounds (K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    112 / 585 ≤ dipoleOrbitRat K b (n + 1) ∧ dipoleOrbitRat K b (n + 1) < 4 / 15 := by
  unfold dipoleOrbitRat
  have ht_pos : 0 < dipoleBaseTRat (n + 1) := dipoleBaseTRat_pos (n + 1)
  have ht_le : dipoleBaseTRat (n + 1) ≤ 1 / 117 := by
    unfold dipoleBaseTRat
    have hden :
        (117 : ℚ) ≤ (8 * ((n + 1 : ℕ) : ℚ) + 1) * (8 * ((n + 1 : ℕ) : ℚ) + 5) := by
      push_cast
      nlinarith
    exact one_div_le_one_div_of_le (by norm_num) hden
  obtain ⟨hs0, hs1⟩ := dipoleSigmaRat_bounds K b n
  constructor <;> linarith

/-- The `(n + 1)`-st iterate of `dipoleOrbit` equals `Int.fract (dipolePartialSumRat K b n)`. -/
theorem dipoleOrbit_succ_eq_fract_partialSum (K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    dipoleOrbit K b (n + 1) = Int.fract (dipolePartialSumRat K b n : ℝ) := by
  induction n with
  | zero =>
    simp [dipoleOrbit, dipolePartialSumRat]
  | succ n ih =>
    change Int.fract (16 * dipoleOrbit K b (n + 1) + (dipoleForcingRat K b (n + 1) : ℝ)) = _
    rw [ih]
    have hstep :
        (dipolePartialSumRat K b (n + 1) : ℝ) =
          16 * (dipolePartialSumRat K b n : ℝ) + (dipoleForcingRat K b (n + 1) : ℝ) := by
      have hq : dipolePartialSumRat K b (n + 1) =
          16 * dipolePartialSumRat K b n + dipoleForcingRat K b (n + 1) := by
        unfold dipolePartialSumRat
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]
        ring
      exact_mod_cast hq
    rw [hstep]
    apply Int.fract_eq_fract.mpr
    refine ⟨-16 * ⌊(dipolePartialSumRat K b n : ℝ)⌋, ?_⟩
    simp only [Int.fract, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
    ring

/-- Zero wrap-around: `dipoleOrbit K b (n + 1)` equals the exact rational
`(dipoleOrbitRat K b (n + 1) : ℝ)`. -/
theorem dipoleOrbit_succ_eq_rat (K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    dipoleOrbit K b (n + 1) = (dipoleOrbitRat K b (n + 1) : ℝ) := by
  rw [dipoleOrbit_succ_eq_fract_partialSum]
  have hdec := congrArg (fun x : ℚ => (x : ℝ)) (dipolePartialSumRat_eq_nat_add_orbitRat K b n)
  rw [Rat.cast_add, Rat.cast_natCast] at hdec
  rw [hdec, ← Int.cast_natCast ((16 ^ (n + 1) - 1) / 5 + dipoleCompletedInt K b n),
    Int.fract_intCast_add]
  obtain ⟨hlo, hhi⟩ := dipoleOrbitRat_succ_bounds K b n
  have hloR : (112 / 585 : ℝ) ≤ (dipoleOrbitRat K b (n + 1) : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hlo
  have hhiR : (dipoleOrbitRat K b (n + 1) : ℝ) < (4 / 15 : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hhi
  exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

/-- **Cancelling-dipole countermodel (permanent strict interval avoidance):**
Every positive iterate of `dipoleOrbit K b` stays in `[112 / 585, 4 / 15)`. -/
theorem dipoleOrbit_avoids :
    ∀ K : ℕ, 1 ≤ K → ∀ (b : ℕ → Bool) (n : ℕ),
      dipoleOrbit K b (n + 1) ∈ Set.Ico (112 / 585 : ℝ) (4 / 15) := by
  intro K _ b n
  rw [dipoleOrbit_succ_eq_rat]
  obtain ⟨hlo, hhi⟩ := dipoleOrbitRat_succ_bounds K b n
  exact ⟨by simpa using (Rat.cast_le (K := ℝ)).mpr hlo,
    by simpa using (Rat.cast_lt (K := ℝ)).mpr hhi⟩

/-! ### Section 4: Strictly odd polynomial denominators for forcing and orbit -/

private lemma rat_den_dvd_of_mul_eq_int {q : ℚ} {D : ℕ}
    (h : ∃ a : ℤ, q * (D : ℚ) = (a : ℚ)) : q.den ∣ D := by
  obtain ⟨a, ha⟩ := h
  rw [← Rat.num_div_den q] at ha
  have hqden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q.num : ℚ) * (D : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    field_simp [hqden] at ha
    linarith
  have hZ : q.num * (D : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hmul
  have hnat : q.num.natAbs * D = a.natAbs * q.den := by
    have habs := congrArg Int.natAbs hZ
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using habs
  have hdvd : q.den ∣ q.num.natAbs * D := ⟨a.natAbs, by linarith⟩
  exact q.reduced.symm.dvd_of_dvd_mul_left hdvd

private lemma exists_mul_eq_int_of_dvd {q : ℚ} {D₁ D₂ : ℕ} (hdvd : D₁ ∣ D₂)
    (h : ∃ a : ℤ, q * (D₁ : ℚ) = (a : ℚ)) :
    ∃ b : ℤ, q * (D₂ : ℚ) = (b : ℚ) := by
  obtain ⟨k, rfl⟩ := hdvd
  obtain ⟨a, ha⟩ := h
  refine ⟨a * (k : ℤ), ?_⟩
  push_cast
  rw [← mul_assoc, ha]

private lemma exists_mul_eq_int_add {q₁ q₂ : ℚ} {D : ℕ}
    (h₁ : ∃ a : ℤ, q₁ * (D : ℚ) = (a : ℚ))
    (h₂ : ∃ b : ℤ, q₂ * (D : ℚ) = (b : ℚ)) :
    ∃ c : ℤ, (q₁ + q₂) * (D : ℚ) = (c : ℚ) := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  refine ⟨a + b, ?_⟩
  push_cast
  rw [add_mul, ha, hb]

private lemma exists_mul_eq_int_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (D : ℕ)
    (hf : ∀ x ∈ s, ∃ a : ℤ, f x * (D : ℚ) = (a : ℚ)) :
    ∃ a : ℤ, (∑ x ∈ s, f x) * (D : ℚ) = (a : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact exists_mul_eq_int_add
      (hf x (Finset.mem_insert_self x s))
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

private lemma exists_mul_eq_int_dipoleTerm (K : ℕ) (b : ℕ → Bool) (m n : ℕ)
    (hr : dipoleSpan K m = dipoleSpan K n ∨ dipoleSpan K m = dipoleSpan K n + 1) :
    ∃ a : ℤ, dipoleTermRat K b m *
      (((16 ^ dipoleSpan K n + 1) * (16 ^ (dipoleSpan K n + 1) + 1) : ℕ) : ℚ) = (a : ℚ) := by
  have hself :
      ∃ a : ℤ, dipoleTermRat K b m * (((16 ^ dipoleSpan K m + 1 : ℕ) : ℚ)) = (a : ℚ) := by
    unfold dipoleTermRat
    split_ifs
    · refine ⟨1, ?_⟩
      push_cast
      have hne : ((16 : ℚ) ^ dipoleSpan K m + 1) ≠ 0 := by positivity
      field_simp [hne]
    · exact ⟨0, by simp⟩
  rcases hr with heq | heq
  · rw [← heq]
    exact exists_mul_eq_int_of_dvd (dvd_mul_right _ _) hself
  · rw [← heq]
    exact exists_mul_eq_int_of_dvd (dvd_mul_left _ _) hself

private lemma odd_pow_sixteen_add_one {r : ℕ} (hr : 1 ≤ r) : Odd (16 ^ r + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  refine ⟨8 * 16 ^ k, ?_⟩
  rw [pow_succ]
  ring

private lemma dipoleSpan_pos (K n : ℕ) : 1 ≤ dipoleSpan K n := by
  unfold dipoleSpan
  omega

/-- Exact odd-factor divisibility for the denominator of `dipoleForcingRat K b n`. -/
theorem dipoleForcingRat_den_dvd (K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    (dipoleForcingRat K b n).den ∣
      (8 * n + 1) * (8 * n + 5) * (8 * n + 9) * (8 * n + 13) *
        ((16 ^ dipoleSpan K n + 1) * (16 ^ (dipoleSpan K n + 1) + 1)) := by
  set Df := (8 * n + 1) * (8 * n + 5) * (8 * n + 9) * (8 * n + 13)
  set Dq := (16 ^ dipoleSpan K n + 1) * (16 ^ (dipoleSpan K n + 1) + 1)
  refine rat_den_dvd_of_mul_eq_int ?_
  unfold dipoleForcingRat
  refine exists_mul_eq_int_add ?_ ?_
  · refine exists_mul_eq_int_of_dvd (dvd_mul_right Df Dq) ?_
    unfold dipoleBaseFRat dipoleBaseTRat
    refine ⟨16 * ((8 * (n : ℤ) + 9) * (8 * n + 13)) - (8 * n + 1) * (8 * n + 5), ?_⟩
    dsimp [Df]
    push_cast
    have h1 : (8 * (n : ℚ) + 1) ≠ 0 := by positivity
    have h5 : (8 * (n : ℚ) + 5) ≠ 0 := by positivity
    have h9 : (8 * ((n : ℚ) + 1) + 1) ≠ 0 := by positivity
    have h13 : (8 * ((n : ℚ) + 1) + 5) ≠ 0 := by positivity
    field_simp [h1, h5, h9, h13]
    ring
  · refine exists_mul_eq_int_of_dvd (dvd_mul_left Dq Df) ?_
    unfold dipolePertRat dipoleStartSumRat
    refine exists_mul_eq_int_add ?_ (exists_mul_eq_int_dipoleTerm K b n n (Or.inl rfl))
    refine exists_mul_eq_int_sum _ _ Dq fun m hm => ?_
    obtain ⟨hIcc, heq⟩ := Finset.mem_filter.mp hm
    have hm1 : dipoleThreshold K ≤ m := (Finset.mem_Icc.mp hIcc).1
    have hlo : dipoleSpan K n ≤ dipoleSpan K m := dipoleSpan_mono K (by omega)
    have hhi : dipoleSpan K m ≤ dipoleSpan K n + 1 := by
      have h := dipoleSpan_le_succ_sub K m hm1
      rw [heq] at h
      exact h
    exact exists_mul_eq_int_dipoleTerm K b m n (by omega)

/-- Exact odd-factor divisibility for the denominator of `dipoleOrbitRat K b (n + 1)`. -/
theorem dipoleOrbitRat_den_dvd (K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    (dipoleOrbitRat K b (n + 1)).den ∣
      5 * (8 * n + 9) * (8 * n + 13) *
        ((16 ^ dipoleSpan K n + 1) * (16 ^ (dipoleSpan K n + 1) + 1)) := by
  set Dt := 5 * (8 * n + 9) * (8 * n + 13)
  set Dq := (16 ^ dipoleSpan K n + 1) * (16 ^ (dipoleSpan K n + 1) + 1)
  refine rat_den_dvd_of_mul_eq_int ?_
  unfold dipoleOrbitRat
  refine exists_mul_eq_int_add ?_ ?_
  · refine exists_mul_eq_int_of_dvd (dvd_mul_right Dt Dq) ?_
    unfold dipoleBaseTRat
    refine ⟨(8 * (n : ℤ) + 9) * (8 * n + 13) - 5, ?_⟩
    dsimp [Dt]
    push_cast
    have h9 : (8 * ((n : ℚ) + 1) + 1) ≠ 0 := by positivity
    have h13 : (8 * ((n : ℚ) + 1) + 5) ≠ 0 := by positivity
    field_simp [h9, h13]
    ring
  · refine exists_mul_eq_int_of_dvd (dvd_mul_left Dq Dt) ?_
    unfold dipoleSigmaRat
    refine exists_mul_eq_int_sum _ _ Dq fun m hm => ?_
    obtain ⟨hIcc, hgt, hle⟩ := Finset.mem_filter.mp hm
    have hm1 : dipoleThreshold K ≤ m := (Finset.mem_Icc.mp hIcc).1
    have hlo : dipoleSpan K n ≤ dipoleSpan K m := dipoleSpan_mono K (by omega)
    have hhi : dipoleSpan K m ≤ dipoleSpan K n + 1 :=
      (dipoleSpan_le_succ_sub K m hm1).trans
        (Nat.add_le_add_right (dipoleSpan_mono K hle) 1)
    obtain ⟨a, ha⟩ := exists_mul_eq_int_dipoleTerm K b m n (by omega)
    refine ⟨(16 : ℤ) ^ (n - (m - dipoleSpan K m)) * a, ?_⟩
    push_cast
    rw [mul_assoc, ha]

/-- Exact odd-factor divisibility for the denominator of `dipolePartialSumRat K b n`. -/
theorem dipolePartialSumRat_den_dvd (K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    (dipolePartialSumRat K b n).den ∣
      5 * (8 * n + 9) * (8 * n + 13) *
        ((16 ^ dipoleSpan K n + 1) * (16 ^ (dipoleSpan K n + 1) + 1)) := by
  set D := 5 * (8 * n + 9) * (8 * n + 13) *
    ((16 ^ dipoleSpan K n + 1) * (16 ^ (dipoleSpan K n + 1) + 1))
  refine rat_den_dvd_of_mul_eq_int ?_
  rw [dipolePartialSumRat_eq_nat_add_orbitRat]
  refine exists_mul_eq_int_add ?_ ?_
  · refine ⟨(((16 ^ (n + 1) - 1) / 5 + dipoleCompletedInt K b n : ℕ) : ℤ) * (D : ℤ), ?_⟩
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  · obtain ⟨k, hk⟩ := dipoleOrbitRat_den_dvd K b n
    set q := dipoleOrbitRat K b (n + 1)
    refine ⟨q.num * (k : ℤ), ?_⟩
    have hD_eq : (D : ℚ) = (q.den : ℚ) * (k : ℚ) := by exact_mod_cast hk
    have hmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    rw [hD_eq, ← mul_assoc, hmul, Int.cast_mul, Int.cast_natCast]

private lemma dipoleQ_pair_bound (K n : ℕ) :
    (16 ^ dipoleSpan K n + 1) * (16 ^ (dipoleSpan K n + 1) + 1) ≤
      (16 ^ (dipoleRK K + 1) + 1) * (16 ^ (dipoleRK K + 2) + 1) * (n + 1) ^ (2 * K + 4) := by
  have h1 : 16 ^ dipoleSpan K n + 1 ≤ (16 ^ (dipoleRK K + 1) + 1) * (n + 1) ^ (K + 2) := by
    have hp := dipoleSpan_pow_le_succ K n
    have hpos : 1 ≤ (n + 1) ^ (K + 2) := Nat.one_le_pow _ _ (by omega)
    calc 16 ^ dipoleSpan K n + 1
        ≤ 16 ^ (dipoleRK K + 1) * (n + 1) ^ (K + 2) + (n + 1) ^ (K + 2) := by omega
      _ = (16 ^ (dipoleRK K + 1) + 1) * (n + 1) ^ (K + 2) := by ring
  have h2 : 16 ^ (dipoleSpan K n + 1) + 1 ≤ (16 ^ (dipoleRK K + 2) + 1) * (n + 1) ^ (K + 2) := by
    have hp := dipoleSpan_pow_le_succ K n
    have hpos : 1 ≤ (n + 1) ^ (K + 2) := Nat.one_le_pow _ _ (by omega)
    have hp16 : 16 ^ (dipoleSpan K n + 1) ≤ 16 ^ (dipoleRK K + 2) * (n + 1) ^ (K + 2) := by
      rw [pow_succ, pow_succ]
      calc 16 ^ dipoleSpan K n * 16
          ≤ (16 ^ (dipoleRK K + 1) * (n + 1) ^ (K + 2)) * 16 := Nat.mul_le_mul_right 16 hp
        _ = 16 ^ (dipoleRK K + 1) * 16 * (n + 1) ^ (K + 2) := by ring
    calc 16 ^ (dipoleSpan K n + 1) + 1
        ≤ 16 ^ (dipoleRK K + 2) * (n + 1) ^ (K + 2) + (n + 1) ^ (K + 2) := by omega
      _ = (16 ^ (dipoleRK K + 2) + 1) * (n + 1) ^ (K + 2) := by ring
  calc (16 ^ dipoleSpan K n + 1) * (16 ^ (dipoleSpan K n + 1) + 1)
      ≤ ((16 ^ (dipoleRK K + 1) + 1) * (n + 1) ^ (K + 2)) *
          ((16 ^ (dipoleRK K + 2) + 1) * (n + 1) ^ (K + 2)) := Nat.mul_le_mul h1 h2
    _ = (16 ^ (dipoleRK K + 1) + 1) * (16 ^ (dipoleRK K + 2) + 1) *
          ((n + 1) ^ (K + 2) * (n + 1) ^ (K + 2)) := by ring
    _ = (16 ^ (dipoleRK K + 1) + 1) * (16 ^ (dipoleRK K + 2) + 1) * (n + 1) ^ (2 * K + 4) := by
        rw [← pow_add, show K + 2 + (K + 2) = 2 * K + 4 by omega]

/-- **Cancelling-dipole countermodel (odd polynomial forcing denominators):**
`dipoleForcingRat K b n` has strictly odd denominator bounded by `C * (n + 1) ^ (2K + 8)`. -/
theorem dipoleForcingRat_den_odd_and_poly :
    ∀ K : ℕ, 1 ≤ K → ∃ C : ℕ, ∀ (b : ℕ → Bool) (n : ℕ),
      Odd (dipoleForcingRat K b n).den ∧
        (dipoleForcingRat K b n).den ≤ C * (n + 1) ^ (2 * K + 8) := by
  intro K _
  refine ⟨13 ^ 4 * ((16 ^ (dipoleRK K + 1) + 1) * (16 ^ (dipoleRK K + 2) + 1)), fun b n => ?_⟩
  have hdvd := dipoleForcingRat_den_dvd K b n
  set D := (8 * n + 1) * (8 * n + 5) * (8 * n + 9) * (8 * n + 13) *
    ((16 ^ dipoleSpan K n + 1) * (16 ^ (dipoleSpan K n + 1) + 1))
  have hD_odd : Odd D := by
    dsimp [D]
    exact (((Odd.mul (Odd.mul (Odd.mul ⟨4 * n, by omega⟩ ⟨4 * n + 2, by omega⟩)
      ⟨4 * n + 4, by omega⟩) ⟨4 * n + 6, by omega⟩).mul
      ((odd_pow_sixteen_add_one (dipoleSpan_pos K n)).mul
        (odd_pow_sixteen_add_one (by omega)))))
  have hD_pos : 0 < D := by positivity
  refine ⟨hD_odd.of_dvd_nat hdvd, (Nat.le_of_dvd hD_pos hdvd).trans ?_⟩
  have hpoly4 :
      (8 * n + 1) * (8 * n + 5) * (8 * n + 9) * (8 * n + 13) ≤ 13 ^ 4 * (n + 1) ^ 4 := by
    have h1 : 8 * n + 1 ≤ 13 * (n + 1) := by omega
    have h5 : 8 * n + 5 ≤ 13 * (n + 1) := by omega
    have h9 : 8 * n + 9 ≤ 13 * (n + 1) := by omega
    have h13 : 8 * n + 13 ≤ 13 * (n + 1) := by omega
    calc (8 * n + 1) * (8 * n + 5) * (8 * n + 9) * (8 * n + 13)
        ≤ (13 * (n + 1)) * (13 * (n + 1)) * (13 * (n + 1)) * (13 * (n + 1)) := by gcongr
      _ = 13 ^ 4 * (n + 1) ^ 4 := by ring
  calc D ≤ (13 ^ 4 * (n + 1) ^ 4) *
          ((16 ^ (dipoleRK K + 1) + 1) * (16 ^ (dipoleRK K + 2) + 1) * (n + 1) ^ (2 * K + 4)) :=
        Nat.mul_le_mul hpoly4 (dipoleQ_pair_bound K n)
    _ = 13 ^ 4 * ((16 ^ (dipoleRK K + 1) + 1) * (16 ^ (dipoleRK K + 2) + 1)) *
          ((n + 1) ^ 4 * (n + 1) ^ (2 * K + 4)) := by ring
    _ = 13 ^ 4 * ((16 ^ (dipoleRK K + 1) + 1) * (16 ^ (dipoleRK K + 2) + 1)) *
          (n + 1) ^ (2 * K + 8) := by
        rw [← pow_add, show 4 + (2 * K + 4) = 2 * K + 8 by omega]

/-- **Cancelling-dipole countermodel (odd polynomial partial-sum denominators):**
`dipolePartialSumRat K b n` has strictly odd denominator bounded by `C * (n + 1) ^ (2K + 6)`. -/
theorem dipolePartialSumRat_den_odd_and_poly :
    ∀ K : ℕ, 1 ≤ K → ∃ C : ℕ, ∀ (b : ℕ → Bool) (n : ℕ),
      Odd (dipolePartialSumRat K b n).den ∧
        (dipolePartialSumRat K b n).den ≤ C * (n + 1) ^ (2 * K + 6) := by
  intro K _
  refine ⟨5 * 13 ^ 2 * ((16 ^ (dipoleRK K + 1) + 1) * (16 ^ (dipoleRK K + 2) + 1)), ?_⟩
  intro b n
  have hdvd := dipolePartialSumRat_den_dvd K b n
  set D := 5 * (8 * n + 9) * (8 * n + 13) *
    ((16 ^ dipoleSpan K n + 1) * (16 ^ (dipoleSpan K n + 1) + 1))
  have hD_odd : Odd D := by
    dsimp [D]
    exact ((Odd.mul (Odd.mul ⟨2, by norm_num⟩ ⟨4 * n + 4, by omega⟩)
      ⟨4 * n + 6, by omega⟩).mul
      ((odd_pow_sixteen_add_one (dipoleSpan_pos K n)).mul
        (odd_pow_sixteen_add_one (by omega))))
  have hD_pos : 0 < D := by positivity
  refine ⟨hD_odd.of_dvd_nat hdvd, (Nat.le_of_dvd hD_pos hdvd).trans ?_⟩
  have hpoly2 : 5 * (8 * n + 9) * (8 * n + 13) ≤ 5 * 13 ^ 2 * (n + 1) ^ 2 := by
    have h9 : 8 * n + 9 ≤ 13 * (n + 1) := by omega
    have h13 : 8 * n + 13 ≤ 13 * (n + 1) := by omega
    calc 5 * (8 * n + 9) * (8 * n + 13)
        ≤ 5 * (13 * (n + 1)) * (13 * (n + 1)) := by gcongr
      _ = 5 * 13 ^ 2 * (n + 1) ^ 2 := by ring
  calc D ≤ (5 * 13 ^ 2 * (n + 1) ^ 2) *
          ((16 ^ (dipoleRK K + 1) + 1) * (16 ^ (dipoleRK K + 2) + 1) * (n + 1) ^ (2 * K + 4)) :=
        Nat.mul_le_mul hpoly2 (dipoleQ_pair_bound K n)
    _ = 5 * 13 ^ 2 * ((16 ^ (dipoleRK K + 1) + 1) * (16 ^ (dipoleRK K + 2) + 1)) *
          ((n + 1) ^ 2 * (n + 1) ^ (2 * K + 4)) := by ring
    _ = 5 * 13 ^ 2 * ((16 ^ (dipoleRK K + 1) + 1) * (16 ^ (dipoleRK K + 2) + 1)) *
          (n + 1) ^ (2 * K + 6) := by
        rw [← pow_add, show 2 + (2 * K + 4) = 2 * K + 6 by omega]

/-- **Cancelling-dipole countermodel (odd polynomial rational-orbit denominators):**
`dipoleOrbitRat K b (n + 1)` has strictly odd denominator bounded by `C * (n + 1) ^ (2K + 6)`. -/
theorem dipoleOrbitRat_den_odd_and_poly :
    ∀ K : ℕ, 1 ≤ K → ∃ C : ℕ, ∀ (b : ℕ → Bool) (n : ℕ),
      Odd (dipoleOrbitRat K b (n + 1)).den ∧
        (dipoleOrbitRat K b (n + 1)).den ≤ C * (n + 1) ^ (2 * K + 6) := by
  intro K _
  refine ⟨5 * 13 ^ 2 * ((16 ^ (dipoleRK K + 1) + 1) * (16 ^ (dipoleRK K + 2) + 1)), ?_⟩
  intro b n
  have hdvd := dipoleOrbitRat_den_dvd K b n
  set D := 5 * (8 * n + 9) * (8 * n + 13) *
    ((16 ^ dipoleSpan K n + 1) * (16 ^ (dipoleSpan K n + 1) + 1))
  have hD_odd : Odd D := by
    dsimp [D]
    exact ((Odd.mul (Odd.mul ⟨2, by norm_num⟩ ⟨4 * n + 4, by omega⟩)
      ⟨4 * n + 6, by omega⟩).mul
      ((odd_pow_sixteen_add_one (dipoleSpan_pos K n)).mul
        (odd_pow_sixteen_add_one (by omega))))
  have hD_pos : 0 < D := by positivity
  refine ⟨hD_odd.of_dvd_nat hdvd, (Nat.le_of_dvd hD_pos hdvd).trans ?_⟩
  have hpoly2 : 5 * (8 * n + 9) * (8 * n + 13) ≤ 5 * 13 ^ 2 * (n + 1) ^ 2 := by
    have h9 : 8 * n + 9 ≤ 13 * (n + 1) := by omega
    have h13 : 8 * n + 13 ≤ 13 * (n + 1) := by omega
    calc 5 * (8 * n + 9) * (8 * n + 13)
        ≤ 5 * (13 * (n + 1)) * (13 * (n + 1)) := by gcongr
      _ = 5 * 13 ^ 2 * (n + 1) ^ 2 := by ring
  calc D ≤ (5 * 13 ^ 2 * (n + 1) ^ 2) *
          ((16 ^ (dipoleRK K + 1) + 1) * (16 ^ (dipoleRK K + 2) + 1) * (n + 1) ^ (2 * K + 4)) :=
        Nat.mul_le_mul hpoly2 (dipoleQ_pair_bound K n)
    _ = 5 * 13 ^ 2 * ((16 ^ (dipoleRK K + 1) + 1) * (16 ^ (dipoleRK K + 2) + 1)) *
          ((n + 1) ^ 2 * (n + 1) ^ (2 * K + 4)) := by ring
    _ = 5 * 13 ^ 2 * ((16 ^ (dipoleRK K + 1) + 1) * (16 ^ (dipoleRK K + 2) + 1)) *
          (n + 1) ^ (2 * K + 6) := by
        rw [← pow_add, show 2 + (2 * K + 4) = 2 * K + 6 by omega]

/-! ### Section 5: Strict `K`-monotonicity and exact BBP leading decay -/

private lemma dipolePertRat_le_bound (K : ℕ) (b : ℕ → Bool) (x : ℕ) (hx : 1 ≤ x) :
    (dipolePertRat K b x : ℝ) ≤ 3 / ((16 : ℝ) ^ dipoleRK K * (x : ℝ) ^ (K + 2)) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hden_pos : (0 : ℝ) < (16 : ℝ) ^ dipoleRK K * (x : ℝ) ^ (K + 2) := by positivity
  have hterm : ∀ m : ℕ, x ≤ m →
      (dipoleTermRat K b m : ℝ) ≤ 1 / ((16 : ℝ) ^ dipoleRK K * (x : ℝ) ^ (K + 2)) := by
    intro m hxm
    unfold dipoleTermRat
    split_ifs
    · push_cast
      have hspan : dipoleSpan K x ≤ dipoleSpan K m := dipoleSpan_mono K hxm
      have hgt : 16 ^ dipoleRK K * x ^ (K + 2) < 16 ^ dipoleSpan K m + 1 := by
        calc 16 ^ dipoleRK K * x ^ (K + 2)
            < 16 ^ dipoleSpan K x := dipoleSpan_pow_gt K x
          _ ≤ 16 ^ dipoleSpan K m := Nat.pow_le_pow_right (by norm_num) hspan
          _ < 16 ^ dipoleSpan K m + 1 := Nat.lt_succ_self _
      have hgtR :
          (16 : ℝ) ^ dipoleRK K * (x : ℝ) ^ (K + 2) ≤ (16 : ℝ) ^ dipoleSpan K m + 1 := by
        exact_mod_cast hgt.le
      exact one_div_le_one_div_of_le hden_pos hgtR
    · push_cast
      positivity
  unfold dipolePertRat dipoleStartSumRat
  push_cast
  have hstart_le :
      ∑ m ∈ (Finset.Icc (dipoleThreshold K) (2 * x)).filter (fun m => m - dipoleSpan K m = x),
          (dipoleTermRat K b m : ℝ) ≤
        2 * (1 / ((16 : ℝ) ^ dipoleRK K * (x : ℝ) ^ (K + 2))) := by
    calc ∑ m ∈ (Finset.Icc (dipoleThreshold K) (2 * x)).filter
              (fun m => m - dipoleSpan K m = x),
            (dipoleTermRat K b m : ℝ)
        ≤ ∑ _m ∈ (Finset.Icc (dipoleThreshold K) (2 * x)).filter
              (fun m => m - dipoleSpan K m = x),
            (1 / ((16 : ℝ) ^ dipoleRK K * (x : ℝ) ^ (K + 2))) := by
          refine Finset.sum_le_sum fun m hm => hterm m ?_
          have heq : m - dipoleSpan K m = x := (Finset.mem_filter.mp hm).2
          omega
      _ = (((Finset.Icc (dipoleThreshold K) (2 * x)).filter
            (fun m => m - dipoleSpan K m = x)).card : ℝ) *
            (1 / ((16 : ℝ) ^ dipoleRK K * (x : ℝ) ^ (K + 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (1 / ((16 : ℝ) ^ dipoleRK K * (x : ℝ) ^ (K + 2))) := by
          have hcard : (((Finset.Icc (dipoleThreshold K) (2 * x)).filter
              (fun m => m - dipoleSpan K m = x)).card : ℝ) ≤ 2 := by
            exact_mod_cast dipoleStartFilter_card_le_two K x
          gcongr
  have hend_le := hterm x le_rfl
  calc (∑ m ∈ (Finset.Icc (dipoleThreshold K) (2 * x)).filter (fun m => m - dipoleSpan K m = x),
          (dipoleTermRat K b m : ℝ)) + (dipoleTermRat K b x : ℝ)
      ≤ 2 * (1 / ((16 : ℝ) ^ dipoleRK K * (x : ℝ) ^ (K + 2))) +
          1 / ((16 : ℝ) ^ dipoleRK K * (x : ℝ) ^ (K + 2)) := add_le_add hstart_le hend_le
    _ = 3 / ((16 : ℝ) ^ dipoleRK K * (x : ℝ) ^ (K + 2)) := by ring

private lemma dipolePertRat_pos_imp_ge (K : ℕ) (b : ℕ → Bool) (x : ℕ)
    (hpos : 0 < dipolePertRat K b x) : 2 * K + 2 ≤ x := by
  by_contra hlt
  have hzero : dipolePertRat K b x = 0 := by
    unfold dipolePertRat dipoleStartSumRat
    have h1 : ∀ m ∈ (Finset.Icc (dipoleThreshold K) (2 * x)).filter
        (fun m => m - dipoleSpan K m = x), dipoleTermRat K b m = 0 := by
      intro m hm
      have hm1 : dipoleThreshold K ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have heq : m - dipoleSpan K m = x := (Finset.mem_filter.mp hm).2
      have hge := sub_dipoleSpan_ge K m hm1
      omega
    have h2 : dipoleTermRat K b x = 0 := by
      unfold dipoleTermRat
      have hnot : ¬ dipoleThreshold K ≤ x := by
        intro hge
        have hge2 := sub_dipoleSpan_ge K x hge
        omega
      simp [hnot]
    rw [Finset.sum_eq_zero h1, h2, add_zero]
  linarith

private lemma sum_odd_choose (j : ℕ) (hj : 1 ≤ j) :
    ∑ i ∈ (Finset.range (j + 1)).filter Odd, (j.choose i : ℝ) = (2 : ℝ) ^ (j - 1) := by
  have hall : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ) ^ j := by
    have h := add_pow (1 : ℝ) 1 j
    simp only [one_pow, mul_one, one_mul] at h
    norm_num at h
    exact h.symm
  have halt : ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) = 0 := by
    have h := add_pow (-1 : ℝ) 1 j
    simp only [one_pow, mul_one, neg_add_cancel, zero_pow (by omega : j ≠ 0)] at h
    exact h.symm
  have hdiff :
      ∑ i ∈ Finset.range (j + 1), (1 - (-1 : ℝ) ^ i) * (j.choose i : ℝ) =
        (2 : ℝ) ^ j := by
    have h :
        ∑ i ∈ Finset.range (j + 1),
            ((j.choose i : ℝ) - (-1 : ℝ) ^ i * (j.choose i : ℝ)) =
          (2 : ℝ) ^ j := by
      rw [Finset.sum_sub_distrib, hall, halt, sub_zero]
    convert h using 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (j + 1)) Odd] at hdiff
  have heven :
      ∑ i ∈ (Finset.range (j + 1)).filter (fun i => ¬ Odd i),
        (1 - (-1 : ℝ) ^ i) * (j.choose i : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hev : Even i := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hi).2
    rw [hev.neg_one_pow, sub_self, zero_mul]
  have hodd :
      ∑ i ∈ (Finset.range (j + 1)).filter Odd, (1 - (-1 : ℝ) ^ i) * (j.choose i : ℝ) =
        2 * ∑ i ∈ (Finset.range (j + 1)).filter Odd, (j.choose i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hod : Odd i := (Finset.mem_filter.mp hi).2
    rw [hod.neg_one_pow]
    ring
  rw [heven, add_zero, hodd] at hdiff
  have h2 : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hj]
  linarith

/-- **Cancelling-dipole countermodel (strict `K`-monotonicity):**
For every `K ≥ 1`, binary sequence `b`, index `n`, and difference order `0 ≤ j ≤ K`,
the alternating forward difference `(-1)^j Δ^j c_n` is strictly positive. -/
theorem dipoleForcing_k_monotone :
    ∀ K : ℕ, 1 ≤ K → ∀ (b : ℕ → Bool) (n j : ℕ), j ≤ K →
      0 < altDiff (fun m => (dipoleForcingRat K b m : ℝ)) j n := by
  intro K hK b n j hjK
  have hlin :
      altDiff (fun m => (dipoleForcingRat K b m : ℝ)) j n =
        altDiff (fun m => (dipoleBaseFRat m : ℝ)) j n +
          altDiff (fun m => (dipolePertRat K b m : ℝ)) j n := by
    unfold altDiff dipoleForcingRat
    push_cast
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
  rw [hlin]
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp [altDiff]
    have hf : (0 : ℝ) < (dipoleBaseFRat n : ℝ) := by exact_mod_cast dipoleBaseFRat_pos n
    have hs : (0 : ℝ) ≤ (dipolePertRat K b n : ℝ) := by
      exact_mod_cast dipolePertRat_nonneg K b n
    linarith
  · have hbase := dipoleBaseF_altDiff_ge j n hj_pos
    set B : ℝ := 3 * (2 : ℝ) ^ (K + 2) /
      ((16 : ℝ) ^ dipoleRK K * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2))
    have hB_nonneg : 0 ≤ B := by positivity
    have hs_bound :
        ∀ i : ℕ, 1 ≤ i → i ≤ j → (dipolePertRat K b (n + i) : ℝ) ≤ B := by
      intro i hi1 hij
      set x := n + i
      by_cases hx0 : dipolePertRat K b x = 0
      · rw [hx0, Rat.cast_zero]
        exact hB_nonneg
      · have hx_posQ : 0 < dipolePertRat K b x :=
          lt_of_le_of_ne (dipolePertRat_nonneg K b x) (Ne.symm hx0)
        have hx_ge : 2 * K + 2 ≤ x := dipolePertRat_pos_imp_ge K b x hx_posQ
        have h2x : n + j + 2 ≤ 2 * x := by omega
        have hx1 : 1 ≤ x := by omega
        have hsx := dipolePertRat_le_bound K b x hx1
        have hxpow : (x : ℝ) ^ (j + 2) ≤ (x : ℝ) ^ (K + 2) :=
          pow_le_pow_right₀ (by exact_mod_cast hx1) (by omega)
        have hden_le :
            ((n + j + 2 : ℕ) : ℝ) ^ (j + 2) ≤ (2 : ℝ) ^ (j + 2) * (x : ℝ) ^ (j + 2) := by
          calc ((n + j + 2 : ℕ) : ℝ) ^ (j + 2)
              ≤ (2 * (x : ℝ)) ^ (j + 2) := by
                have h2xR : ((n + j + 2 : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast h2x
                exact pow_le_pow_left₀ (by positivity) h2xR (j + 2)
            _ = (2 : ℝ) ^ (j + 2) * (x : ℝ) ^ (j + 2) := mul_pow _ _ _
        have h2pow : (2 : ℝ) ^ (j + 2) ≤ (2 : ℝ) ^ (K + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hx_posR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
        calc (dipolePertRat K b x : ℝ)
            ≤ 3 / ((16 : ℝ) ^ dipoleRK K * (x : ℝ) ^ (K + 2)) := hsx
          _ ≤ 3 / ((16 : ℝ) ^ dipoleRK K * (x : ℝ) ^ (j + 2)) := by gcongr
          _ ≤ 3 * (2 : ℝ) ^ (j + 2) /
                ((16 : ℝ) ^ dipoleRK K * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              calc 3 * ((16 : ℝ) ^ dipoleRK K * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2))
                  ≤ 3 * ((16 : ℝ) ^ dipoleRK K *
                      ((2 : ℝ) ^ (j + 2) * (x : ℝ) ^ (j + 2))) := by
                    gcongr
                _ = 3 * (2 : ℝ) ^ (j + 2) *
                      ((16 : ℝ) ^ dipoleRK K * (x : ℝ) ^ (j + 2)) := by ring
          _ ≤ B := by dsimp [B]; gcongr
    have halt_pert :
        -(2 : ℝ) ^ (j - 1) * B ≤ altDiff (fun m => (dipolePertRat K b m : ℝ)) j n := by
      unfold altDiff
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (j + 1)) Odd]
      have heven_nn :
          0 ≤ ∑ i ∈ (Finset.range (j + 1)).filter (fun i => ¬ Odd i),
            (-1 : ℝ) ^ i * (j.choose i : ℝ) * (dipolePertRat K b (n + i) : ℝ) := by
        refine Finset.sum_nonneg fun i hi => ?_
        have hev : Even i := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hi).2
        rw [hev.neg_one_pow, one_mul]
        exact mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast dipolePertRat_nonneg K b (n + i))
      have hodd_ge :
          -(2 : ℝ) ^ (j - 1) * B ≤
            ∑ i ∈ (Finset.range (j + 1)).filter Odd,
              (-1 : ℝ) ^ i * (j.choose i : ℝ) * (dipolePertRat K b (n + i) : ℝ) := by
        rw [← sum_odd_choose j hj_pos, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨hrng, hod⟩ := Finset.mem_filter.mp hi
        have hi1 : 1 ≤ i := by
          rcases hod with ⟨k, rfl⟩
          omega
        have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrng)
        rw [hod.neg_one_pow]
        have hle := hs_bound i hi1 hij
        have hch : (0 : ℝ) ≤ (j.choose i : ℝ) := Nat.cast_nonneg _
        nlinarith
      linarith
    have hfinal : (2 : ℝ) ^ (j - 1) * B < 15 / (32 * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2)) := by
      dsimp [B]
      have h2j : (2 : ℝ) ^ (j - 1) ≤ (2 : ℝ) ^ (K - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hnum :
          (2 : ℝ) ^ (j - 1) * (3 * (2 : ℝ) ^ (K + 2)) ≤ 3 * (2 : ℝ) ^ (2 * K + 1) := by
        calc (2 : ℝ) ^ (j - 1) * (3 * (2 : ℝ) ^ (K + 2))
            ≤ (2 : ℝ) ^ (K - 1) * (3 * (2 : ℝ) ^ (K + 2)) := by gcongr
          _ = 3 * ((2 : ℝ) ^ (K - 1) * (2 : ℝ) ^ (K + 2)) := by ring
          _ = 3 * (2 : ℝ) ^ (2 * K + 1) := by
              rw [← pow_add, show K - 1 + (K + 2) = 2 * K + 1 by omega]
      have hrk_exp : 2 * K + 4 ≤ 4 * dipoleRK K := by
        unfold dipoleRK
        omega
      have h16_ge : (2 : ℝ) ^ (2 * K + 4) ≤ (16 : ℝ) ^ dipoleRK K := by
        calc (2 : ℝ) ^ (2 * K + 4)
            ≤ (2 : ℝ) ^ (4 * dipoleRK K) := pow_le_pow_right₀ (by norm_num) hrk_exp
          _ = ((2 : ℝ) ^ 4) ^ dipoleRK K := by rw [pow_mul]
          _ = (16 : ℝ) ^ dipoleRK K := by norm_num
      have hconst : 3 * (2 : ℝ) ^ (2 * K + 1) / (16 : ℝ) ^ dipoleRK K < 15 / 32 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have h2pow : (2 : ℝ) ^ (2 * K + 4) = 8 * (2 : ℝ) ^ (2 * K + 1) := by
          rw [show 2 * K + 4 = (2 * K + 1) + 3 by omega, pow_add]
          ring
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (2 * K + 1) := by positivity
        nlinarith
      have hden_pos : (0 : ℝ) < ((n + j + 2 : ℕ) : ℝ) ^ (j + 2) := by positivity
      calc (2 : ℝ) ^ (j - 1) *
            (3 * (2 : ℝ) ^ (K + 2) /
              ((16 : ℝ) ^ dipoleRK K * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2)))
          = ((2 : ℝ) ^ (j - 1) * (3 * (2 : ℝ) ^ (K + 2))) /
              ((16 : ℝ) ^ dipoleRK K * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2)) := by ring
        _ ≤ (3 * (2 : ℝ) ^ (2 * K + 1)) /
              ((16 : ℝ) ^ dipoleRK K * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2)) := by gcongr
        _ = (3 * (2 : ℝ) ^ (2 * K + 1) / (16 : ℝ) ^ dipoleRK K) /
              ((n + j + 2 : ℕ) : ℝ) ^ (j + 2) := by ring
        _ < (15 / 32) / ((n + j + 2 : ℕ) : ℝ) ^ (j + 2) :=
            div_lt_div_of_pos_right hconst hden_pos
        _ = 15 / (32 * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2)) := by ring
    linarith

/-- **Cancelling-dipole countermodel (exact BBP leading decay):**
For every `K ≥ 1`, `dipoleForcingRat K b n = 15 / (64 * n^2) + O(n^(-3))` uniformly in `b`. -/
theorem dipoleForcing_bbp_asymptotic :
    ∀ K : ℕ, 1 ≤ K → ∃ C : ℝ, ∀ (b : ℕ → Bool) (n : ℕ), 1 ≤ n →
      |(dipoleForcingRat K b n : ℝ) - 15 / (64 * (n : ℝ) ^ 2)| ≤ C / (n : ℝ) ^ 3 := by
  intro K hK
  refine ⟨5, fun b n hn => ?_⟩
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h1 : (0 : ℝ) < 8 * (n : ℝ) + 1 := by positivity
  have h5 : (0 : ℝ) < 8 * (n : ℝ) + 5 := by positivity
  have h9 : (0 : ℝ) < 8 * (n : ℝ) + 9 := by positivity
  have h13 : (0 : ℝ) < 8 * (n : ℝ) + 13 := by positivity
  have hbase_diff :
      |(dipoleBaseFRat n : ℝ) - 15 / (64 * (n : ℝ) ^ 2)| ≤ 2 / (n : ℝ) ^ 3 := by
    have hsplit :
        (dipoleBaseFRat n : ℝ) - 15 / (64 * (n : ℝ) ^ 2) =
          (16 / ((8 * (n : ℝ) + 1) * (8 * (n : ℝ) + 5)) - 1 / (4 * (n : ℝ) ^ 2)) +
            (1 / (64 * (n : ℝ) ^ 2) - 1 / ((8 * (n : ℝ) + 9) * (8 * (n : ℝ) + 13))) := by
      unfold dipoleBaseFRat dipoleBaseTRat
      push_cast
      ring
    rw [hsplit]
    have hterm1 :
        |16 / ((8 * (n : ℝ) + 1) * (8 * (n : ℝ) + 5)) - 1 / (4 * (n : ℝ) ^ 2)| ≤
          1 / (n : ℝ) ^ 3 := by
      have heq :
          16 / ((8 * (n : ℝ) + 1) * (8 * (n : ℝ) + 5)) - 1 / (4 * (n : ℝ) ^ 2) =
            -((48 * (n : ℝ) + 5) /
              (4 * (n : ℝ) ^ 2 * (8 * (n : ℝ) + 1) * (8 * (n : ℝ) + 5))) := by
        field_simp
        ring
      rw [heq, abs_neg, abs_of_nonneg (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hterm2 :
        |1 / (64 * (n : ℝ) ^ 2) - 1 / ((8 * (n : ℝ) + 9) * (8 * (n : ℝ) + 13))| ≤
          1 / (n : ℝ) ^ 3 := by
      have heq :
          1 / (64 * (n : ℝ) ^ 2) - 1 / ((8 * (n : ℝ) + 9) * (8 * (n : ℝ) + 13)) =
            (176 * (n : ℝ) + 117) /
              (64 * (n : ℝ) ^ 2 * (8 * (n : ℝ) + 9) * (8 * (n : ℝ) + 13)) := by
        field_simp
        ring
      rw [heq, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc |(16 / ((8 * (n : ℝ) + 1) * (8 * (n : ℝ) + 5)) - 1 / (4 * (n : ℝ) ^ 2)) +
            (1 / (64 * (n : ℝ) ^ 2) - 1 / ((8 * (n : ℝ) + 9) * (8 * (n : ℝ) + 13)))|
        ≤ |16 / ((8 * (n : ℝ) + 1) * (8 * (n : ℝ) + 5)) - 1 / (4 * (n : ℝ) ^ 2)| +
            |1 / (64 * (n : ℝ) ^ 2) - 1 / ((8 * (n : ℝ) + 9) * (8 * (n : ℝ) + 13))| :=
          abs_add_le _ _
      _ ≤ 1 / (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 3 := add_le_add hterm1 hterm2
      _ = 2 / (n : ℝ) ^ 3 := by ring
  have hpert_le : |(dipolePertRat K b n : ℝ)| ≤ 3 / (n : ℝ) ^ 3 := by
    rw [abs_of_nonneg (by exact_mod_cast dipolePertRat_nonneg K b n)]
    have h1 := dipolePertRat_le_bound K b n hn
    have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ dipoleRK K := one_le_pow₀ (by norm_num)
    have hpow : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ (K + 2) := pow_le_pow_right₀ hnR (by omega)
    calc (dipolePertRat K b n : ℝ)
        ≤ 3 / ((16 : ℝ) ^ dipoleRK K * (n : ℝ) ^ (K + 2)) := h1
      _ ≤ 3 / (1 * (n : ℝ) ^ 3) := by gcongr
      _ = 3 / (n : ℝ) ^ 3 := by rw [one_mul]
  unfold dipoleForcingRat
  push_cast
  calc |(dipoleBaseFRat n : ℝ) + (dipolePertRat K b n : ℝ) - 15 / (64 * (n : ℝ) ^ 2)|
      = |((dipoleBaseFRat n : ℝ) - 15 / (64 * (n : ℝ) ^ 2)) + (dipolePertRat K b n : ℝ)| := by
        ring_nf
    _ ≤ |(dipoleBaseFRat n : ℝ) - 15 / (64 * (n : ℝ) ^ 2)| + |(dipolePertRat K b n : ℝ)| :=
        abs_add_le _ _
    _ ≤ 2 / (n : ℝ) ^ 3 + 3 / (n : ℝ) ^ 3 := add_le_add hbase_diff hpert_le
    _ = 5 / (n : ℝ) ^ 3 := by ring

/-! ### Section 6: Exact weighted sum and non-disjunctivity of `dipoleLimit` -/

private lemma summable_dipoleBitTerm (K : ℕ) (b : ℕ → Bool) :
    Summable
      (fun m : ℕ =>
        if dipoleThreshold K ≤ m ∧ b m then (1 : ℝ) / (16 : ℝ) ^ m else 0) := by
  refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => ?_)
    (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
      (by norm_num : (1 / 16 : ℝ) < 1)).summable
  split_ifs
  · rw [one_div_pow]
  · positivity

/-- **Cancelling-dipole countermodel (exact weighted Cantor sum):**
The weighted hexadecimal series of `dipoleForcingRat K b` converges to `dipoleLimit K b`. -/
theorem dipoleForcing_hasSum_cantor (K : ℕ) (b : ℕ → Bool) :
    HasSum (fun n : ℕ => (dipoleForcingRat K b n : ℝ) / (16 : ℝ) ^ n)
      (16 / 5 + ∑' m : ℕ,
        if dipoleThreshold K ≤ m ∧ b m then (1 : ℝ) / (16 : ℝ) ^ m else 0) := by
  let g : ℕ → ℝ :=
    fun m => if dipoleThreshold K ≤ m ∧ b m then (1 : ℝ) / (16 : ℝ) ^ m else 0
  have hpert :
      HasSum (fun n : ℕ => (dipolePertRat K b n : ℝ) / (16 : ℝ) ^ n) (∑' m : ℕ, g m) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n =>
      div_nonneg (by exact_mod_cast dipolePertRat_nonneg K b n) (by positivity))]
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have hpartial : ∀ n : ℕ,
        ∑ j ∈ Finset.range (n + 1), (dipolePertRat K b j : ℝ) / (16 : ℝ) ^ j =
          (∑ m ∈ Finset.range (n + 1), g m) +
            (dipoleSigmaRat K b n : ℝ) / (16 : ℝ) ^ n := by
      intro n
      have hq := congrArg (fun x : ℚ => (x : ℝ)) (dipolePertRat_prefix_sum K b n)
      push_cast at hq
      have hpow : (16 : ℝ) ^ n ≠ 0 := by positivity
      have hlhs :
          ∑ j ∈ Finset.range (n + 1), (dipolePertRat K b j : ℝ) / (16 : ℝ) ^ j =
            (∑ j ∈ Finset.range (n + 1), (16 : ℝ) ^ (n - j) * (dipolePertRat K b j : ℝ)) /
              (16 : ℝ) ^ n := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h16 : (16 : ℝ) ^ (n - j) * (16 : ℝ) ^ j = (16 : ℝ) ^ n := by
          rw [← pow_add, Nat.sub_add_cancel hjn]
        field_simp [hpow]
        rw [mul_assoc, mul_comm ((16 : ℝ) ^ j), h16]
      have hcomp :
          (dipoleCompletedInt K b n : ℝ) / (16 : ℝ) ^ n =
            ∑ m ∈ Finset.range (n + 1), g m := by
        unfold dipoleCompletedInt
        rw [Nat.cast_sum, Finset.sum_div]
        have hsub : Finset.Icc (dipoleThreshold K) n ⊆ Finset.range (n + 1) := by
          intro m hm
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)
        have hstep1 :
            ∑ m ∈ Finset.Icc (dipoleThreshold K) n,
                ((if b m then 16 ^ (n - m) else 0 : ℕ) : ℝ) / (16 : ℝ) ^ n =
              ∑ m ∈ Finset.Icc (dipoleThreshold K) n, g m := by
          refine Finset.sum_congr rfl fun m hm => ?_
          obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
          dsimp [g]
          by_cases hbm : b m = true
          · simp only [hm1, hbm, and_self, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
            have h16 : (16 : ℝ) ^ (n - m) * (16 : ℝ) ^ m = (16 : ℝ) ^ n := by
              rw [← pow_add, Nat.sub_add_cancel hm2]
            have h16m : (16 : ℝ) ^ m ≠ 0 := by positivity
            rw [div_eq_div_iff hpow h16m, one_mul, h16]
          · simp [hbm]
        rw [hstep1]
        refine Finset.sum_subset hsub fun m hm hmnot => ?_
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hlt : ¬ dipoleThreshold K ≤ m := by
          intro hge
          exact hmnot (Finset.mem_Icc.mpr ⟨hge, hmn⟩)
        simp [g, hlt]
      rw [hlhs, hq, add_div, hcomp]
    simp_rw [hpartial]
    have hg_tend :
        Filter.Tendsto (fun n : ℕ => ∑ m ∈ Finset.range (n + 1), g m)
          Filter.atTop (nhds (∑' m : ℕ, g m)) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr (summable_dipoleBitTerm K b).hasSum.tendsto_sum_nat
    have hsig_tend :
        Filter.Tendsto (fun n : ℕ => (dipoleSigmaRat K b n : ℝ) / (16 : ℝ) ^ n)
          Filter.atTop (nhds 0) := by
      refine squeeze_zero
        (fun n => div_nonneg (by exact_mod_cast (dipoleSigmaRat_bounds K b n).1) (by positivity))
        (fun n => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
          (by norm_num : (1 / 16 : ℝ) < 1))
      have hs : (dipoleSigmaRat K b n : ℝ) ≤ 1 := by
        have hlt : (dipoleSigmaRat K b n : ℝ) < 1 / 15 := by
          simpa using (Rat.cast_lt (K := ℝ)).mpr (dipoleSigmaRat_bounds K b n).2
        linarith
      calc (dipoleSigmaRat K b n : ℝ) / (16 : ℝ) ^ n
          ≤ 1 / (16 : ℝ) ^ n := div_le_div_of_nonneg_right hs (by positivity)
        _ = (1 / 16 : ℝ) ^ n := by rw [one_div_pow]
    simpa only [add_zero] using hg_tend.add hsig_tend
  have hsum := dipoleBaseFRat_hasSum.add hpert
  convert hsum using 1
  funext n
  unfold dipoleForcingRat
  push_cast
  ring

private lemma hasSum_inv_sixteen_pow_succ :
    HasSum (fun r : ℕ => (1 : ℝ) / (16 : ℝ) ^ (r + 1)) (1 / 15) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (by norm_num : (1 / 16 : ℝ) < 1)).mul_left (1 / 16 : ℝ)
  convert h using 1
  · funext r
    simp only [one_div, inv_pow, pow_succ]
    ring
  · ring

/-- Every hexadecimal orbit point of `dipoleLimit K b` lies in `[1 / 5, 4 / 15]`. -/
theorem dipoleLimit_fract_mem_Icc (K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    Int.fract ((16 : ℝ) ^ n * dipoleLimit K b) ∈ Set.Icc (1 / 5 : ℝ) (4 / 15) := by
  let g : ℕ → ℝ :=
    fun m => if dipoleThreshold K ≤ m ∧ b m then (1 : ℝ) / (16 : ℝ) ^ m else 0
  have hsum : Summable g := summable_dipoleBitTerm K b
  have hsplit := (hsum.sum_add_tsum_nat_add (n + 1)).symm
  have hcomp :
      (16 : ℝ) ^ n * ∑ m ∈ Finset.range (n + 1), g m = (dipoleCompletedInt K b n : ℝ) := by
    unfold dipoleCompletedInt
    rw [Finset.mul_sum, Nat.cast_sum]
    have hsub : Finset.Icc (dipoleThreshold K) n ⊆ Finset.range (n + 1) := by
      intro m hm
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)
    symm
    refine Finset.sum_subset_zero_on_sdiff hsub ?_ ?_
    · intro m hm
      obtain ⟨hmr, hmnot⟩ := Finset.mem_sdiff.mp hm
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmr)
      have hlt : ¬ dipoleThreshold K ≤ m := by
        intro hge
        exact hmnot (Finset.mem_Icc.mpr ⟨hge, hmn⟩)
      simp [g, hlt]
    · intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      dsimp [g]
      by_cases hbm : b m = true
      · simp only [hm1, hbm, and_self, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
        have h16 : (16 : ℝ) ^ (n - m) * (16 : ℝ) ^ m = (16 : ℝ) ^ n := by
          rw [← pow_add, Nat.sub_add_cancel hm2]
        have h16m : (16 : ℝ) ^ m ≠ 0 := by positivity
        rw [mul_one_div, eq_div_iff h16m, h16]
      · simp [hbm]
  have htail_sum : Summable (fun r : ℕ => (16 : ℝ) ^ n * g (r + (n + 1))) :=
    ((summable_nat_add_iff (n + 1)).mpr hsum).mul_left ((16 : ℝ) ^ n)
  have htail_nonneg : 0 ≤ ∑' r : ℕ, (16 : ℝ) ^ n * g (r + (n + 1)) :=
    tsum_nonneg fun r => mul_nonneg (by positivity) (by dsimp [g]; split_ifs <;> positivity)
  have htail_le : ∑' r : ℕ, (16 : ℝ) ^ n * g (r + (n + 1)) ≤ 1 / 15 := by
    rw [← hasSum_inv_sixteen_pow_succ.tsum_eq]
    refine htail_sum.tsum_le_tsum (fun r => ?_) hasSum_inv_sixteen_pow_succ.summable
    dsimp [g]
    split_ifs
    · have hexp : r + (n + 1) = n + (r + 1) := by omega
      rw [hexp, pow_add]
      have h16n : (16 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [h16n]
      exact le_rfl
    · rw [mul_zero]
      positivity
  have h16_fifth :
      (16 : ℝ) ^ n * (16 / 5 : ℝ) = (((16 ^ (n + 1) - 1) / 5 : ℕ) : ℝ) + 1 / 5 := by
    have hdvd : 5 ∣ 16 ^ (n + 1) - 1 := by
      have hmod : 16 ^ (n + 1) % 5 = 1 := by
        rw [Nat.pow_mod]
        norm_num
      have hpos : 1 ≤ 16 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hnat : 5 * ((16 ^ (n + 1) - 1) / 5) + 1 = 16 ^ (n + 1) := by
      have hpos : 1 ≤ 16 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hm := Nat.mul_div_cancel' hdvd
      omega
    have hR : (5 : ℝ) * (((16 ^ (n + 1) - 1) / 5 : ℕ) : ℝ) + 1 = (16 : ℝ) ^ (n + 1) := by
      exact_mod_cast hnat
    have h16p : (16 : ℝ) ^ (n + 1) = (16 : ℝ) ^ n * 16 := pow_succ (16 : ℝ) n
    linarith
  have heq :
      (16 : ℝ) ^ n * dipoleLimit K b =
        ((((16 ^ (n + 1) - 1) / 5 + dipoleCompletedInt K b n : ℕ) : ℤ) : ℝ) +
          (1 / 5 + ∑' r : ℕ, (16 : ℝ) ^ n * g (r + (n + 1))) := by
    unfold dipoleLimit
    change (16 : ℝ) ^ n * (16 / 5 + ∑' m : ℕ, g m) = _
    rw [mul_add, h16_fifth, hsplit, mul_add, hcomp, ← tsum_mul_left,
      Int.cast_natCast, Nat.cast_add]
    ring
  rw [heq, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  exact ⟨by linarith, by linarith⟩

/-- Every post-radix hexadecimal digit of `dipoleLimit K b` is `3` or `4`. -/
theorem dipoleLimit_baseDigit (K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    baseDigit 16 (dipoleLimit K b) n = 3 ∨ baseDigit 16 (dipoleLimit K b) n = 4 := by
  have hx0 : 0 ≤ dipoleLimit K b := by
    unfold dipoleLimit
    have hnn :
        0 ≤ ∑' m : ℕ,
          if dipoleThreshold K ≤ m ∧ b m then (1 : ℝ) / (16 : ℝ) ^ m else 0 :=
      tsum_nonneg fun m => by split_ifs <;> positivity
    linarith
  obtain ⟨hlo, hhi⟩ := dipoleLimit_fract_mem_Icc K b n
  set x := (16 : ℝ) ^ n * dipoleLimit K b
  have hx_nn : 0 ≤ x := mul_nonneg (by positivity) hx0
  have hsplit : (16 : ℝ) ^ (n + 1) * dipoleLimit K b =
      ((16 * Nat.floor x : ℕ) : ℝ) + 16 * Int.fract x := by
    have hfl : (Nat.floor x : ℝ) + Int.fract x = x := by
      rw [natCast_floor_eq_intCast_floor hx_nn, add_comm, Int.fract_add_floor]
    calc (16 : ℝ) ^ (n + 1) * dipoleLimit K b
        = 16 * x := by dsimp [x]; rw [pow_succ]; ring
      _ = 16 * ((Nat.floor x : ℝ) + Int.fract x) := by rw [hfl]
      _ = ((16 * Nat.floor x : ℕ) : ℝ) + 16 * Int.fract x := by push_cast; ring
  have hd_lo : 3 ≤ Nat.floor (16 * Int.fract x) := by
    exact Nat.le_floor (by norm_num; linarith)
  have hd_lt : Nat.floor (16 * Int.fract x) < 5 := by
    exact (Nat.floor_lt (by linarith)).mpr (by norm_num; linarith)
  unfold baseDigit
  simp only [Nat.cast_ofNat]
  rw [hsplit, add_comm, Nat.floor_add_natCast (by linarith), add_comm,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Cancelling-dipole countermodel (failure of hexadecimal disjunctivity):**
Since every post-radix hex digit of `dipoleLimit K b` is `3` or `4`, it never contains digit `0`
and is not base-16 disjunctive. -/
theorem dipoleLimit_not_isDisjunctive (K : ℕ) (b : ℕ → Bool) :
    ¬ IsDisjunctive 16 (dipoleLimit K b) := by
  intro hdisj
  obtain ⟨n, hn⟩ := hdisj 1 (fun _ => ⟨0, by norm_num⟩)
  have h0 := hn ⟨0, by norm_num⟩
  simp only [Nat.add_zero] at h0
  rcases dipoleLimit_baseDigit K b n with h3 | h4 <;> omega

end PiDisjunctivity
