/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import PiDisjunctivity.Moments.HausdorffChebyshev
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic

/-!
# Elementary Finite-Difference Collapse for Fixed-Polynomial-Denominator Hausdorff Moments

This file formalizes fixed-polynomial-denominator Hausdorff collapse:
1. The discrete Leibniz rule `fwdDiff_iter_mul` for iterated forward differences of a product.
2. The elementary bound `pow_mul_one_sub_pow_le`:
   `x ^ a * (1 - x) ^ b ≤ (a / (a + b)) ^ a` for `1 ≤ a`, `1 ≤ b`, `x ∈ [0, 1]`.
3. The integral identity `fwdDiff_iter_moment_eq` for iterated forward differences of moments.
4. `fixed_poly_den_hausdorff_collapse`: if a finite signed Borel measure `μ₊ - μ₋` on `[0, 1]`
   has moments `c n = moment μ₊ n - moment μ₋ n` satisfying `Q(n) * c n = a n ∈ ℤ` for all
   `n ≥ n₀` (`Q : Polynomial ℤ`), then there exists `P : Polynomial ℚ` with
   `P.natDegree ≤ Q.natDegree` such that `Q(n) * c n = P(n)` and `a n = P(n)` for all
   `n ≥ max n₀ 1`.

Scope note: this formalizes the elementary `n ≥ max n₀ 1` collapse to rational forcing without
the `D! * P ∈ ℤ[X]` integrality refinement or the complex-analytic Blaschke continuation to all
`n ≥ 1` with poles in `Re(s) < 0`.
-/

public section

namespace PiDisjunctivity.Moments

open MeasureTheory Polynomial

/-- Discrete Leibniz rule for iterated forward differences of a product. -/
theorem fwdDiff_iter_mul {R : Type*} [CommRing R] (f g : ℕ → R) (m n : ℕ) :
    (fwdDiff (1 : ℕ))^[m] (fun k ↦ f k * g k) n =
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : R) * ((fwdDiff (1 : ℕ))^[k] f n) *
          ((fwdDiff (1 : ℕ))^[m - k] g (n + k)) := by
  induction m generalizing f g n with
  | zero =>
    simp
  | succ m ih =>
    have hstep :
        fwdDiff (1 : ℕ) (fun k ↦ f k * g k) =
          (fun k ↦ f k * fwdDiff (1 : ℕ) g k) +
            (fun k ↦ fwdDiff (1 : ℕ) f k * g (k + 1)) := by
      ext k
      simp only [fwdDiff, Pi.add_apply]
      ring
    rw [Function.iterate_succ_apply, hstep, fwdDiff_iter_add, Pi.add_apply, ih, ih]
    have hsum1 :
        ∑ k ∈ Finset.range (m + 1),
            (Nat.choose m k : R) * ((fwdDiff (1 : ℕ))^[k] f n) *
              ((fwdDiff (1 : ℕ))^[m - k] (fwdDiff (1 : ℕ) g) (n + k)) =
          (∑ k ∈ Finset.range m,
              (Nat.choose m (k + 1) : R) * ((fwdDiff (1 : ℕ))^[k + 1] f n) *
                ((fwdDiff (1 : ℕ))^[m - k] g (n + (k + 1)))) +
            (fwdDiff (1 : ℕ))^[0] f n * ((fwdDiff (1 : ℕ))^[m + 1] g n) := by
      rw [Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k < m := Finset.mem_range.mp hk
        rw [← Function.iterate_succ_apply (fwdDiff (1 : ℕ)) (m - (k + 1)) g]
        have hsub : (m - (k + 1)).succ = m - k := by omega
        rw [hsub]
      · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, add_zero]
        rw [← Function.iterate_succ_apply (fwdDiff (1 : ℕ)) m g]
    have hsum2 :
        ∑ k ∈ Finset.range (m + 1),
            (Nat.choose m k : R) * ((fwdDiff (1 : ℕ))^[k] (fwdDiff (1 : ℕ) f) n) *
              ((fwdDiff (1 : ℕ))^[m - k] (fun r ↦ g (r + 1)) (n + k)) =
          (∑ k ∈ Finset.range m,
              (Nat.choose m k : R) * ((fwdDiff (1 : ℕ))^[k + 1] f n) *
                ((fwdDiff (1 : ℕ))^[m - k] g (n + (k + 1)))) +
            ((fwdDiff (1 : ℕ))^[m + 1] f n) * g (n + (m + 1)) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Function.iterate_succ_apply (fwdDiff (1 : ℕ)) k f,
          fwdDiff_iter_comp_add (1 : ℕ) g 1 (m - k) (n + k), add_assoc]
      · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
          Function.iterate_zero_apply, ← Function.iterate_succ_apply (fwdDiff (1 : ℕ)) m f,
          add_assoc]
    rw [hsum1, hsum2]
    have hrhs :
        ∑ k ∈ Finset.range (m + 1 + 1),
            (Nat.choose (m + 1) k : R) * ((fwdDiff (1 : ℕ))^[k] f n) *
              ((fwdDiff (1 : ℕ))^[m + 1 - k] g (n + k)) =
          ((∑ k ∈ Finset.range m,
              ((Nat.choose m k : R) + (Nat.choose m (k + 1) : R)) *
                ((fwdDiff (1 : ℕ))^[k + 1] f n) *
                ((fwdDiff (1 : ℕ))^[m - k] g (n + (k + 1)))) +
            (fwdDiff (1 : ℕ))^[0] f n * ((fwdDiff (1 : ℕ))^[m + 1] g n)) +
            ((fwdDiff (1 : ℕ))^[m + 1] f n) * g (n + (m + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
        Nat.sub_zero, Nat.sub_self, add_zero, Function.iterate_zero_apply]
      congr 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]
    rw [hrhs]
    have hsplit :
        ∑ k ∈ Finset.range m,
            ((Nat.choose m k : R) + (Nat.choose m (k + 1) : R)) *
              ((fwdDiff (1 : ℕ))^[k + 1] f n) *
              ((fwdDiff (1 : ℕ))^[m - k] g (n + (k + 1))) =
          (∑ k ∈ Finset.range m,
              (Nat.choose m k : R) * ((fwdDiff (1 : ℕ))^[k + 1] f n) *
                ((fwdDiff (1 : ℕ))^[m - k] g (n + (k + 1)))) +
          (∑ k ∈ Finset.range m,
              (Nat.choose m (k + 1) : R) * ((fwdDiff (1 : ℕ))^[k + 1] f n) *
                ((fwdDiff (1 : ℕ))^[m - k] g (n + (k + 1)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsplit]
    ring

/-- Elementary upper bound for `x ^ a * (1 - x) ^ b` on `[0, 1]`. -/
theorem pow_mul_one_sub_pow_le (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (x : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x ^ a * (1 - x) ^ b ≤ ((a : ℝ) / ((a : ℝ) + b)) ^ a := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hab_pos : (0 : ℝ) < (a : ℝ) + b := add_pos ha_pos hb_pos
  set t : ℝ := (a : ℝ) / ((a : ℝ) + b)
  have ht_pos : 0 < t := div_pos ha_pos hab_pos
  have h1t_eq : 1 - t = (b : ℝ) / ((a : ℝ) + b) := by
    simp only [t]
    field_simp
    ring
  have h1t_pos : 0 < 1 - t := by
    rw [h1t_eq]
    exact div_pos hb_pos hab_pos
  have h1t_le : 1 - t ≤ 1 := by linarith
  set u : ℝ := x / t
  set v : ℝ := (1 - x) / (1 - t)
  have hu_nonneg : 0 ≤ u := div_nonneg hx.1 ht_pos.le
  have hv_nonneg : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx.2) h1t_pos.le
  have hu_exp : u ^ a ≤ Real.exp ((a : ℝ) * (u - 1)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hu_nonneg (by linarith [Real.add_one_le_exp (u - 1)]) a
  have hv_exp : v ^ b ≤ Real.exp ((b : ℝ) * (v - 1)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hv_nonneg (by linarith [Real.add_one_le_exp (v - 1)]) b
  have hsum_zero : (a : ℝ) * (u - 1) + (b : ℝ) * (v - 1) = 0 := by
    simp only [u, v, h1t_eq, t]
    field_simp
    ring
  have huv : u ^ a * v ^ b ≤ 1 := by
    calc
      u ^ a * v ^ b
        ≤ Real.exp ((a : ℝ) * (u - 1)) * Real.exp ((b : ℝ) * (v - 1)) :=
          mul_le_mul hu_exp hv_exp (pow_nonneg hv_nonneg b) (Real.exp_pos _).le
      _ = Real.exp ((a : ℝ) * (u - 1) + (b : ℝ) * (v - 1)) := (Real.exp_add _ _).symm
      _ = 1 := by rw [hsum_zero, Real.exp_zero]
  have hdenom_pos : 0 < t ^ a * (1 - t) ^ b := mul_pos (pow_pos ht_pos a) (pow_pos h1t_pos b)
  have hprod : x ^ a * (1 - x) ^ b ≤ t ^ a * (1 - t) ^ b := by
    have hrew : u ^ a * v ^ b = (x ^ a * (1 - x) ^ b) / (t ^ a * (1 - t) ^ b) := by
      simp only [u, v, div_pow, div_mul_div_comm]
    rw [hrew, div_le_one hdenom_pos] at huv
    exact huv
  calc
    x ^ a * (1 - x) ^ b ≤ t ^ a * (1 - t) ^ b := hprod
    _ ≤ t ^ a * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ h1t_pos.le h1t_le) (pow_nonneg ht_pos.le a)
    _ = t ^ a := mul_one _

/-- Iterated forward differences of Hausdorff moments equal integrals of `x ^ n * (x - 1) ^ m`. -/
theorem fwdDiff_iter_moment_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (m n : ℕ) :
    (fwdDiff (1 : ℕ))^[m] (moment μ) n =
      ∫ x in Set.Icc (0 : ℝ) 1, x ^ n * (x - 1) ^ m ∂μ := by
  induction m generalizing n with
  | zero =>
    simp [moment]
  | succ m ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih (n + 1), ih n]
    have hint₁ : IntegrableOn (fun x : ℝ ↦ x ^ (n + 1) * (x - 1) ^ m) (Set.Icc 0 1) μ :=
      ((continuous_pow (n + 1)).mul
        ((continuous_id.sub continuous_const).pow m)).continuousOn.integrableOn_compact
        isCompact_Icc
    have hint₂ : IntegrableOn (fun x : ℝ ↦ x ^ n * (x - 1) ^ m) (Set.Icc 0 1) μ :=
      ((continuous_pow n).mul
        ((continuous_id.sub continuous_const).pow m)).continuousOn.integrableOn_compact
        isCompact_Icc
    rw [← integral_sub hint₁ hint₂]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    ring

private theorem fwdDiff_iter_sub {G : Type*} [AddCommGroup G] (f g : ℕ → G) (m : ℕ) :
    (fwdDiff (1 : ℕ))^[m] (f - g) = (fwdDiff (1 : ℕ))^[m] f - (fwdDiff (1 : ℕ))^[m] g := by
  ext n
  simp only [fwdDiff_iter_eq_sum_shift, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

private theorem fwdDiff_iter_congr_of_ge {G : Type*} [AddCommGroup G] {f g : ℕ → G} {n₀ : ℕ}
    (h : ∀ n ≥ n₀, f n = g n) (m : ℕ) {n : ℕ} (hn : n₀ ≤ n) :
    (fwdDiff (1 : ℕ))^[m] f n = (fwdDiff (1 : ℕ))^[m] g n := by
  simp only [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h (n + k • 1) (by omega)]

private theorem fwdDiff_iter_intCast (a : ℕ → ℤ) (m n : ℕ) :
    (((fwdDiff (1 : ℕ))^[m] a n : ℤ) : ℝ) =
      (fwdDiff (1 : ℕ))^[m] (fun k ↦ (a k : ℝ)) n := by
  simp only [fwdDiff_iter_eq_sum_shift, zsmul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast]

private theorem fwdDiff_iter_eval_int_eq_zero (Q : Polynomial ℤ) {k : ℕ}
    (hk : Q.natDegree < k) (n : ℕ) :
    (fwdDiff (1 : ℕ))^[k] (fun r : ℕ ↦ ((Q.eval (r : ℤ) : ℤ) : ℝ)) n = 0 := by
  have hZ : (fwdDiff (1 : ℕ))^[k] (fun r : ℕ ↦ Q.eval (r : ℤ)) n =
      (fwdDiff (1 : ℤ))^[k] Q.eval (n : ℤ) := by
    simp only [fwdDiff_iter_eq_sum_shift]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [smul_eq_mul, Nat.cast_add]
  have hzero : (fwdDiff (1 : ℤ))^[k] Q.eval (n : ℤ) = 0 := by
    have hfun := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hk
    exact congr_fun hfun (n : ℤ)
  rw [← fwdDiff_iter_intCast (fun r : ℕ ↦ Q.eval (r : ℤ)) k n, hZ, hzero, Int.cast_zero]

private theorem choose_le_pow_real (m k : ℕ) : (Nat.choose m k : ℝ) ≤ (m : ℝ) ^ k := by
  have hnat : Nat.choose m k ≤ m ^ k :=
    (Nat.choose_le_descFactorial m k).trans (Nat.descFactorial_le_pow m k)
  exact_mod_cast hnat

private theorem abs_eval_le_sum_coeff_mul_pow (F : Polynomial ℝ) {x : ℝ} (hx : 1 ≤ x) :
    |F.eval x| ≤ (∑ i ∈ Finset.range (F.natDegree + 1), |F.coeff i|) * x ^ F.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_le : i ≤ F.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hx0 : 0 ≤ x := le_trans zero_le_one hx
  rw [abs_mul, abs_pow, abs_of_nonneg hx0]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hi_le) (abs_nonneg _)

private theorem leadingCoeff_mul_pow_le_abs_eval_add (F : Polynomial ℝ) (hdeg : 1 ≤ F.natDegree)
    {x : ℝ} (hx : 1 ≤ x) :
    |F.leadingCoeff| * x ^ F.natDegree ≤
      |F.eval x| +
        (∑ i ∈ Finset.range F.natDegree, |F.coeff i|) * x ^ (F.natDegree - 1) := by
  have hx0 : 0 ≤ x := le_trans zero_le_one hx
  have heval : F.eval x =
      F.leadingCoeff * x ^ F.natDegree +
        ∑ i ∈ Finset.range F.natDegree, F.coeff i * x ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm, Polynomial.leadingCoeff]
  have hlower :
      |∑ i ∈ Finset.range F.natDegree, F.coeff i * x ^ i| ≤
        (∑ i ∈ Finset.range F.natDegree, |F.coeff i|) * x ^ (F.natDegree - 1) := by
    rw [Finset.sum_mul]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ F.natDegree - 1 := by
      have := Finset.mem_range.mp hi
      omega
    rw [abs_mul, abs_pow, abs_of_nonneg hx0]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hi_le) (abs_nonneg _)
  have hlead : |F.leadingCoeff| * x ^ F.natDegree = |F.leadingCoeff * x ^ F.natDegree| := by
    rw [abs_mul, abs_pow, abs_of_nonneg hx0]
  have htri : |F.leadingCoeff * x ^ F.natDegree| ≤
      |F.eval x| + |∑ i ∈ Finset.range F.natDegree, F.coeff i * x ^ i| := by
    have hsub : F.leadingCoeff * x ^ F.natDegree =
        F.eval x - ∑ i ∈ Finset.range F.natDegree, F.coeff i * x ^ i := by
      linarith [heval]
    rw [hsub]
    exact abs_sub _ _
  linarith [hlead, htri, hlower]

private theorem abs_fwdDiff_iter_moment_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    {j r : ℕ} (hj : 1 ≤ j) (hr : 1 ≤ r) :
    |(fwdDiff (1 : ℕ))^[r] (moment μ) j| ≤
      ((j : ℝ) / ((j : ℝ) + r)) ^ j * moment μ 0 := by
  rw [fwdDiff_iter_moment_eq μ r j, moment_zero, ← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_nonneg hx.1,
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2)]
  exact pow_mul_one_sub_pow_le j r hj hr x hx

/-- **Fixed-Polynomial-Denominator Collapse for Signed Hausdorff Measures:**
Let `μPos, μNeg` be finite Borel measures on `[0, 1]` with signed moments
`c n = moment μPos n - moment μNeg n`. If a polynomial `Q : Polynomial ℤ` clears denominators to
integers `a n` for all `n ≥ n₀`, then there exists `P : Polynomial ℚ` of degree at most
`Q.natDegree` agreeing with `Q(n) * c n` and `a n` for all `n ≥ max n₀ 1`. -/
theorem fixed_poly_den_hausdorff_collapse
    (μPos μNeg : Measure ℝ) [IsFiniteMeasure μPos] [IsFiniteMeasure μNeg]
    (Q : Polynomial ℤ) (n₀ : ℕ) (a : ℕ → ℤ)
    (ha : ∀ n ≥ n₀,
      ((Q.eval (n : ℤ) : ℤ) : ℝ) * (moment μPos n - moment μNeg n) = (a n : ℝ)) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ Q.natDegree ∧
      (∀ n ≥ max n₀ 1,
        ((Q.eval (n : ℤ) : ℤ) : ℝ) * (moment μPos n - moment μNeg n) =
          ((P.eval (n : ℚ) : ℚ) : ℝ)) ∧
      (∀ n ≥ max n₀ 1, (a n : ℚ) = P.eval (n : ℚ)) := by
  let c : ℕ → ℝ := fun n ↦ moment μPos n - moment μNeg n
  let qR : ℕ → ℝ := fun n ↦ ((Q.eval (n : ℤ) : ℤ) : ℝ)
  let n₁ : ℕ := max n₀ 1
  have hn₀_le : n₀ ≤ n₁ := le_max_left n₀ 1
  have hn₁_ge1 : 1 ≤ n₁ := le_max_right n₀ 1
  let Mtot : ℝ := moment μPos 0 + moment μNeg 0
  have hMtot_nonneg : 0 ≤ Mtot := add_nonneg (moment_nonneg μPos 0) (moment_nonneg μNeg 0)
  have hc_abs_le : ∀ n, |c n| ≤ Mtot := by
    intro n
    calc
      |moment μPos n - moment μNeg n| ≤ |moment μPos n| + |moment μNeg n| := abs_sub _ _
      _ = moment μPos n + moment μNeg n := by
        rw [abs_of_nonneg (moment_nonneg μPos n), abs_of_nonneg (moment_nonneg μNeg n)]
      _ ≤ moment μPos 0 + moment μNeg 0 :=
        add_le_add (moment_le_moment_zero μPos n) (moment_le_moment_zero μNeg n)
  have hdiff_c : ∀ {j r : ℕ}, 1 ≤ j → 1 ≤ r →
      |(fwdDiff (1 : ℕ))^[r] c j| ≤ ((j : ℝ) / ((j : ℝ) + r)) ^ j * Mtot := by
    intro j r hj hr
    have hsub : (fwdDiff (1 : ℕ))^[r] c j =
        (fwdDiff (1 : ℕ))^[r] (moment μPos) j - (fwdDiff (1 : ℕ))^[r] (moment μNeg) j := by
      exact congr_fun (fwdDiff_iter_sub (moment μPos) (moment μNeg) r) j
    rw [hsub]
    calc
      |(fwdDiff (1 : ℕ))^[r] (moment μPos) j - (fwdDiff (1 : ℕ))^[r] (moment μNeg) j|
        ≤ |(fwdDiff (1 : ℕ))^[r] (moment μPos) j| +
            |(fwdDiff (1 : ℕ))^[r] (moment μNeg) j| :=
          abs_sub _ _
      _ ≤ ((j : ℝ) / ((j : ℝ) + r)) ^ j * moment μPos 0 +
            ((j : ℝ) / ((j : ℝ) + r)) ^ j * moment μNeg 0 :=
          add_le_add
            (abs_fwdDiff_iter_moment_le μPos hj hr)
            (abs_fwdDiff_iter_moment_le μNeg hj hr)
      _ = ((j : ℝ) / ((j : ℝ) + r)) ^ j * Mtot := by ring
  let K : ℝ := ∑ k ∈ Finset.range (Q.natDegree + 1),
    |(fwdDiff (1 : ℕ))^[k] qR n₁| * ((n₁ + k : ℝ) ^ (n₁ + k) * Mtot)
  have hK_nonneg : 0 ≤ K := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    positivity
  let M : ℕ := max (Q.natDegree + 1) (Nat.floor K + 2)
  have hfwd_zero : ∀ m ≥ M, (fwdDiff (1 : ℕ))^[m] a n₁ = 0 := by
    intro m hm
    have hQm : Q.natDegree < m :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_left _ _) hm)
    have hm_gt_K : K < (m : ℝ) := by
      have h1 : Nat.floor K + 2 ≤ m := le_trans (le_max_right _ _) hm
      have h2 : K < (Nat.floor K : ℝ) + 1 := Nat.lt_floor_add_one K
      have h3 : ((Nat.floor K + 2 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h1
      push_cast at h3
      linarith
    have hm_ge1 : 1 ≤ m := by
      have : Nat.floor K + 2 ≤ m := le_trans (le_max_right _ _) hm
      omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
    have hle_K : |(((fwdDiff (1 : ℕ))^[m] a n₁ : ℤ) : ℝ)| ≤ K / (m : ℝ) ^ n₁ := by
      rw [fwdDiff_iter_intCast a m n₁]
      have hcongr :
          (fwdDiff (1 : ℕ))^[m] (fun k ↦ (a k : ℝ)) n₁ =
            (fwdDiff (1 : ℕ))^[m] (fun k ↦ qR k * c k) n₁ := by
        refine fwdDiff_iter_congr_of_ge (n₀ := n₁) ?_ m le_rfl
        intro k hk
        exact (ha k (le_trans hn₀_le hk)).symm
      rw [hcongr, fwdDiff_iter_mul qR c m n₁]
      have htrunc :
          ∑ k ∈ Finset.range (m + 1),
              (Nat.choose m k : ℝ) * ((fwdDiff (1 : ℕ))^[k] qR n₁) *
                ((fwdDiff (1 : ℕ))^[m - k] c (n₁ + k)) =
            ∑ k ∈ Finset.range (Q.natDegree + 1),
              (Nat.choose m k : ℝ) * ((fwdDiff (1 : ℕ))^[k] qR n₁) *
                ((fwdDiff (1 : ℕ))^[m - k] c (n₁ + k)) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
        have hgt : Q.natDegree < k := by
          simp only [Finset.mem_range, not_lt] at hk
          omega
        rw [fwdDiff_iter_eval_int_eq_zero Q hgt n₁, mul_zero, zero_mul]
      rw [htrunc, Finset.sum_div]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_le : k ≤ Q.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hkm : k < m := lt_of_le_of_lt hk_le hQm
      have hj : 1 ≤ n₁ + k := by omega
      have hr : 1 ≤ m - k := by omega
      have hchoose : (Nat.choose m k : ℝ) ≤ (m : ℝ) ^ k := choose_le_pow_real m k
      have hden_ge : (m : ℝ) ≤ ((n₁ + k : ℕ) : ℝ) + ((m - k : ℕ) : ℝ) := by
        have hnat : m ≤ (n₁ + k) + (m - k) := by omega
        exact_mod_cast hnat
      have hfrac_le :
          (((n₁ + k : ℕ) : ℝ) /
              (((n₁ + k : ℕ) : ℝ) + ((m - k : ℕ) : ℝ))) ^ (n₁ + k) ≤
            (((n₁ + k : ℕ) : ℝ) / (m : ℝ)) ^ (n₁ + k) := by
        refine pow_le_pow_left₀ (by positivity) ?_ (n₁ + k)
        exact div_le_div_of_nonneg_left (by positivity) hm_pos hden_ge
      have hterm_c :
          |(fwdDiff (1 : ℕ))^[m - k] c (n₁ + k)| ≤
            (((n₁ + k : ℕ) : ℝ) / (m : ℝ)) ^ (n₁ + k) * Mtot := by
        exact le_trans (hdiff_c hj hr) (mul_le_mul_of_nonneg_right hfrac_le hMtot_nonneg)
      have halg :
          (m : ℝ) ^ k * |(fwdDiff (1 : ℕ))^[k] qR n₁| *
              ((((n₁ + k : ℕ) : ℝ) / (m : ℝ)) ^ (n₁ + k) * Mtot) =
            |(fwdDiff (1 : ℕ))^[k] qR n₁| * ((n₁ + k : ℝ) ^ (n₁ + k) * Mtot) /
              (m : ℝ) ^ n₁ := by
        rw [div_pow, pow_add (m : ℝ) n₁ k]
        push_cast
        have hm_pow_ne : (m : ℝ) ^ k ≠ 0 := by positivity
        have hm_n1_ne : (m : ℝ) ^ n₁ ≠ 0 := by positivity
        field_simp
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        (Nat.choose m k : ℝ) * |(fwdDiff (1 : ℕ))^[k] qR n₁| *
            |(fwdDiff (1 : ℕ))^[m - k] c (n₁ + k)|
          ≤ (m : ℝ) ^ k * |(fwdDiff (1 : ℕ))^[k] qR n₁| *
              ((((n₁ + k : ℕ) : ℝ) / (m : ℝ)) ^ (n₁ + k) * Mtot) := by
            have h1 : (Nat.choose m k : ℝ) * |(fwdDiff (1 : ℕ))^[k] qR n₁| ≤
                (m : ℝ) ^ k * |(fwdDiff (1 : ℕ))^[k] qR n₁| :=
              mul_le_mul_of_nonneg_right hchoose (abs_nonneg _)
            exact mul_le_mul h1 hterm_c (abs_nonneg _) (by positivity)
        _ = |(fwdDiff (1 : ℕ))^[k] qR n₁| * ((n₁ + k : ℝ) ^ (n₁ + k) * Mtot) /
              (m : ℝ) ^ n₁ :=
          halg
    have hm_le_pow : (m : ℝ) ≤ (m : ℝ) ^ n₁ :=
      le_self_pow₀ (by exact_mod_cast hm_ge1) (by omega)
    have hlt1 : |(((fwdDiff (1 : ℕ))^[m] a n₁ : ℤ) : ℝ)| < 1 := by
      calc
        |(((fwdDiff (1 : ℕ))^[m] a n₁ : ℤ) : ℝ)| ≤ K / (m : ℝ) ^ n₁ := hle_K
        _ ≤ K / (m : ℝ) := div_le_div_of_nonneg_left hK_nonneg hm_pos hm_le_pow
        _ < 1 := (div_lt_one hm_pos).mpr hm_gt_K
    have hlt1_int : |(fwdDiff (1 : ℕ))^[m] a n₁| < 1 := by
      exact_mod_cast hlt1
    have ⟨h1, h2⟩ := abs_lt.mp hlt1_int
    omega
  -- Construct the Newton interpolating polynomial `P₀` on `r ↦ a (n₁ + r)` and shift to `P`.
  let P₀ : Polynomial ℚ :=
    ∑ k ∈ Finset.range M,
      Polynomial.C ((((fwdDiff (1 : ℕ))^[k] a n₁ : ℤ) : ℚ) / (k.factorial : ℚ)) *
        descPochhammer ℚ k
  let P : Polynomial ℚ := P₀.comp (Polynomial.X - Polynomial.C (n₁ : ℚ))
  have hP₀_eval : ∀ r : ℕ, P₀.eval (r : ℚ) = (a (n₁ + r) : ℚ) := by
    intro r
    have hnewton := shift_eq_sum_fwdDiff_iter (1 : ℕ) a r n₁
    simp only [smul_eq_mul, nsmul_eq_mul, mul_one] at hnewton
    have hsum_eq :
        ∑ k ∈ Finset.range (r + 1), (r.choose k : ℤ) * ((fwdDiff (1 : ℕ))^[k] a n₁) =
          ∑ k ∈ Finset.range M, (r.choose k : ℤ) * ((fwdDiff (1 : ℕ))^[k] a n₁) := by
      by_cases hle : r + 1 ≤ M
      · refine Finset.sum_subset (Finset.range_mono hle) fun k _ hk ↦ ?_
        have hgt : r < k := by
          simp only [Finset.mem_range, not_lt] at hk
          omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]
      · have hgt : M < r + 1 := Nat.lt_of_not_ge hle
        symm
        refine Finset.sum_subset (Finset.range_mono hgt.le) fun k _ hk ↦ ?_
        have hge : M ≤ k := by
          simp only [Finset.mem_range, not_lt] at hk
          exact hk
        rw [hfwd_zero k hge, mul_zero]
    rw [hnewton, hsum_eq]
    simp only [P₀, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      descPochhammer_eval_eq_descFactorial, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfac_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hdesc : (r.descFactorial k : ℚ) = (k.factorial : ℚ) * (r.choose k : ℚ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose r k
    rw [hdesc]
    field_simp
  have hPa : ∀ n ≥ n₁, (a n : ℚ) = P.eval (n : ℚ) := by
    intro n hn
    have hsub_cast : ((n : ℚ) - (n₁ : ℚ)) = ((n - n₁ : ℕ) : ℚ) := by
      rw [Nat.cast_sub hn]
    have hadd : n₁ + (n - n₁) = n := Nat.add_sub_of_le hn
    simp only [P, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [hsub_cast, hP₀_eval (n - n₁), hadd]
  have hPQ : ∀ n ≥ n₁,
      ((Q.eval (n : ℤ) : ℤ) : ℝ) * c n = ((P.eval (n : ℚ) : ℚ) : ℝ) := by
    intro n hn
    rw [ha n (le_trans hn₀_le hn)]
    have h1 := hPa n hn
    exact_mod_cast h1
  -- Show `P.natDegree ≤ Q.natDegree` from the polynomial growth bound `|P(n)| ≤ Mtot * |Q(n)|`.
  have hdeg : P.natDegree ≤ Q.natDegree := by
    by_contra hlt
    have hQltP : Q.natDegree < P.natDegree := Nat.lt_of_not_ge hlt
    let PR : Polynomial ℝ := P.map (Rat.castHom ℝ)
    let QR : Polynomial ℝ := Q.map (Int.castRingHom ℝ)
    have hPR_deg : PR.natDegree = P.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Rat.cast_injective P
    have hQR_deg : QR.natDegree = Q.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective Q
    have hPR_ge1 : 1 ≤ PR.natDegree := by omega
    have hQR_le : QR.natDegree ≤ PR.natDegree - 1 := by omega
    have hPR_ne : PR ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hPR_ge1
      omega
    have hlc_pos : 0 < |PR.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPR_ne)
    let B₁ : ℝ := ∑ i ∈ Finset.range PR.natDegree, |PR.coeff i|
    let B₂ : ℝ := ∑ i ∈ Finset.range (QR.natDegree + 1), |QR.coeff i|
    have hB₂_nonneg : 0 ≤ B₂ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    let N : ℕ := max n₁ (Nat.floor ((B₂ * Mtot + B₁) / |PR.leadingCoeff|) + 1)
    have hN_ge_n₁ : n₁ ≤ N := le_max_left _ _
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ N := le_trans hn₁_ge1 hN_ge_n₁
      exact_mod_cast this
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN_ge1
    have hN_gt : (B₂ * Mtot + B₁) / |PR.leadingCoeff| < (N : ℝ) := by
      have h1 : Nat.floor ((B₂ * Mtot + B₁) / |PR.leadingCoeff|) + 1 ≤ N := le_max_right _ _
      have h2 := Nat.lt_floor_add_one ((B₂ * Mtot + B₁) / |PR.leadingCoeff|)
      have h3 :
          ((Nat.floor ((B₂ * Mtot + B₁) / |PR.leadingCoeff|) + 1 : ℕ) : ℝ) ≤ (N : ℝ) :=
        Nat.cast_le.mpr h1
      push_cast at h3
      linarith
    have hPR_eval : PR.eval (N : ℝ) = ((P.eval (N : ℚ) : ℚ) : ℝ) := by
      simp [PR]
    have hQR_eval : QR.eval (N : ℝ) = ((Q.eval (N : ℤ) : ℤ) : ℝ) := by
      simp [QR]
    have hbound_eval : |PR.eval (N : ℝ)| ≤ |QR.eval (N : ℝ)| * Mtot := by
      rw [hPR_eval, ← hPQ N hN_ge_n₁, hQR_eval, abs_mul]
      exact mul_le_mul_of_nonneg_left (hc_abs_le N) (abs_nonneg _)
    have hpow_le : (N : ℝ) ^ QR.natDegree ≤ (N : ℝ) ^ (PR.natDegree - 1) :=
      pow_le_pow_right₀ hN_ge1 hQR_le
    have hmain : |PR.leadingCoeff| * (N : ℝ) ^ PR.natDegree ≤
        (B₂ * Mtot + B₁) * (N : ℝ) ^ (PR.natDegree - 1) := by
      calc
        |PR.leadingCoeff| * (N : ℝ) ^ PR.natDegree
          ≤ |PR.eval (N : ℝ)| + B₁ * (N : ℝ) ^ (PR.natDegree - 1) :=
            leadingCoeff_mul_pow_le_abs_eval_add PR hPR_ge1 hN_ge1
        _ ≤ |QR.eval (N : ℝ)| * Mtot + B₁ * (N : ℝ) ^ (PR.natDegree - 1) :=
            add_le_add hbound_eval le_rfl
        _ ≤ (B₂ * (N : ℝ) ^ QR.natDegree) * Mtot + B₁ * (N : ℝ) ^ (PR.natDegree - 1) := by
            refine add_le_add ?_ le_rfl
            exact mul_le_mul_of_nonneg_right
              (abs_eval_le_sum_coeff_mul_pow QR hN_ge1) hMtot_nonneg
        _ ≤ (B₂ * (N : ℝ) ^ (PR.natDegree - 1)) * Mtot +
              B₁ * (N : ℝ) ^ (PR.natDegree - 1) := by
            refine add_le_add ?_ le_rfl
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le hB₂_nonneg) hMtot_nonneg
        _ = (B₂ * Mtot + B₁) * (N : ℝ) ^ (PR.natDegree - 1) := by ring
    have hpow_split : (N : ℝ) ^ PR.natDegree = (N : ℝ) * (N : ℝ) ^ (PR.natDegree - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hPR_ge1, pow_succ']
    have hpow_pos : 0 < (N : ℝ) ^ (PR.natDegree - 1) := pow_pos hN_pos _
    rw [hpow_split, ← mul_assoc] at hmain
    have hlin : |PR.leadingCoeff| * (N : ℝ) ≤ B₂ * Mtot + B₁ :=
      le_of_mul_le_mul_right hmain hpow_pos
    have hcontra : B₂ * Mtot + B₁ < |PR.leadingCoeff| * (N : ℝ) := by
      have := (div_lt_iff₀ hlc_pos).mp hN_gt
      linarith
    linarith
  exact ⟨P, hdeg, hPQ, hPa⟩

end PiDisjunctivity.Moments
