/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Chebyshev–Hausdorff Moment Width and Finite-Prefix Rigidity

This file formalizes Cycle 8 Theorem 2.1:
1. Shifted monic Chebyshev polynomials on `[0, 1]` have uniform norm at most `2 ^ (-(2m - 1))`.
2. Any two finite measures on `[0, 1]` agreeing on moments `0, ..., m - 1` (`1 ≤ m`) satisfy
   `|moment μ m - moment ν m| ≤ 4 / 4 ^ m * moment μ 0`.
3. Consequently, rational Hausdorff moment sequences with sub-`2 ^ m` denominators are uniquely
   determined by a finite prefix, and the set of rational Hausdorff moment sequences with fixed
   `c 0 = c₀ > 0` and polynomial denominator bound `(c m).den ≤ C * (m + 1) ^ D` is finite.

Scope note: this module works directly with integral moments `∫ x in Icc 0 1, x ^ n ∂μ` of finite
measures on `[0, 1]`; Hausdorff's representation theorem (complete monotonicity ↔ Borel measure on
`[0, 1]`) and arcsine sharpness are not formalized here.
-/

public section

namespace PiDisjunctivity.Moments

open MeasureTheory Polynomial

/-- The `n`-th Hausdorff moment of a measure `μ` on `[0, 1]`. -/
@[expose] noncomputable def moment (μ : Measure ℝ) (n : ℕ) : ℝ :=
  ∫ x in Set.Icc (0 : ℝ) 1, x ^ n ∂μ

/-- The monic shifted Chebyshev polynomial of degree `m` on `[0, 1]`,
defined as `2 ^ (-(2m - 1)) * T_m(2x - 1)`. -/
@[expose] noncomputable def shiftedMonicChebyshev (m : ℕ) : Polynomial ℝ :=
  (1 / (2 : ℝ) ^ (2 * m - 1)) • (Polynomial.Chebyshev.T ℝ m).comp (2 * Polynomial.X - 1)

/-- The zeroth Hausdorff moment equals the real measure of `[0, 1]`. -/
theorem moment_zero (μ : Measure ℝ) : moment μ 0 = μ.real (Set.Icc (0 : ℝ) 1) := by
  simp [moment]

/-- Every Hausdorff moment of a measure on `[0, 1]` is nonnegative. -/
theorem moment_nonneg (μ : Measure ℝ) (n : ℕ) : 0 ≤ moment μ n := by
  apply setIntegral_nonneg measurableSet_Icc
  intro x hx
  exact pow_nonneg hx.1 n

/-- Every Hausdorff moment of a finite measure on `[0, 1]` is bounded by the zeroth moment. -/
theorem moment_le_moment_zero (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    moment μ n ≤ moment μ 0 := by
  unfold moment
  refine setIntegral_mono_on ?_ ?_ measurableSet_Icc ?_
  · exact (continuous_pow n).continuousOn.integrableOn_compact isCompact_Icc
  · exact continuousOn_const.integrableOn_compact isCompact_Icc
  · intro x hx
    simpa only [pow_zero] using pow_le_one₀ hx.1 hx.2

private theorem affineShift_natDegree : (2 * Polynomial.X - 1 : Polynomial ℝ).natDegree = 1 := by
  have h2x : (2 * Polynomial.X : Polynomial ℝ) = Polynomial.C 2 * Polynomial.X := by
    rw [map_ofNat]
  have hdeg2x : (2 * Polynomial.X : Polynomial ℝ).natDegree = 1 := by
    rw [h2x, Polynomial.natDegree_C_mul_X 2 (by norm_num : (2 : ℝ) ≠ 0)]
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact hdeg2x
  · rw [hdeg2x, Polynomial.natDegree_one]
    exact zero_lt_one

private theorem affineShift_leadingCoeff :
    (2 * Polynomial.X - 1 : Polynomial ℝ).leadingCoeff = 2 := by
  rw [Polynomial.leadingCoeff, affineShift_natDegree, Polynomial.coeff_sub,
    show (2 * Polynomial.X : Polynomial ℝ) = Polynomial.C 2 * Polynomial.X by rw [map_ofNat],
    Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
  norm_num

/-- For `1 ≤ m`, `shiftedMonicChebyshev m` is monic of degree `m`. -/
theorem shiftedMonicChebyshev_monic_and_degree (m : ℕ) (hm : 1 ≤ m) :
    (shiftedMonicChebyshev m).Monic ∧ (shiftedMonicChebyshev m).natDegree = m := by
  set q : Polynomial ℝ := 2 * Polynomial.X - 1
  set t : Polynomial ℝ := Polynomial.Chebyshev.T ℝ m
  have ht_deg : t.natDegree = m := by
    simp [t, Polynomial.Chebyshev.natDegree_T]
  have ht_lc : t.leadingCoeff = (2 : ℝ) ^ (m - 1) := by
    simp [t, Polynomial.Chebyshev.leadingCoeff_T]
  have hq_deg : q.natDegree = 1 := affineShift_natDegree
  have hq_lc : q.leadingCoeff = 2 := affineShift_leadingCoeff
  have hcomp_deg : (t.comp q).natDegree = m := by
    rw [Polynomial.natDegree_comp, ht_deg, hq_deg, mul_one]
  have hcomp_lc : (t.comp q).leadingCoeff = (2 : ℝ) ^ (2 * m - 1) := by
    rw [Polynomial.leadingCoeff_comp (by rw [hq_deg]; exact one_ne_zero),
      ht_lc, hq_lc, ht_deg, ← pow_add]
    congr 1
    omega
  have hc_ne : (1 / (2 : ℝ) ^ (2 * m - 1)) ≠ 0 := by positivity
  have hsmul_eq : shiftedMonicChebyshev m =
      Polynomial.C (1 / (2 : ℝ) ^ (2 * m - 1)) * (t.comp q) := by
    rw [shiftedMonicChebyshev, Polynomial.smul_eq_C_mul]
  constructor
  · rw [Polynomial.Monic, hsmul_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      hcomp_lc]
    field_simp
  · rw [hsmul_eq, Polynomial.natDegree_C_mul hc_ne, hcomp_deg]

/-- On `[0, 1]`, the shifted monic Chebyshev polynomial has magnitude at most
`1 / 2 ^ (2 * m - 1)`. -/
theorem abs_eval_shiftedMonicChebyshev_le (m : ℕ) (_hm : 1 ≤ m) (x : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(shiftedMonicChebyshev m).eval x| ≤ 1 / (2 : ℝ) ^ (2 * m - 1) := by
  have h2x : |2 * x - 1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hT : |(Polynomial.Chebyshev.T ℝ m).eval (2 * x - 1)| ≤ 1 :=
    Polynomial.Chebyshev.abs_eval_T_real_le_one (m : ℤ) h2x
  have hcoeff : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 * m - 1) := by positivity
  rw [shiftedMonicChebyshev, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_comp]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_one]
  rw [abs_mul, abs_of_nonneg hcoeff]
  exact mul_le_of_le_one_right hcoeff hT

private theorem setIntegral_eval_eq_sum_moment (μ : Measure ℝ) [IsFiniteMeasure μ]
    (P : Polynomial ℝ) :
    ∫ x in Set.Icc (0 : ℝ) 1, P.eval x ∂μ =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * moment μ k := by
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl ?_
    intro k _
    rw [integral_const_mul, moment]
  · intro k _
    exact (continuous_const.mul (continuous_pow k)).continuousOn.integrableOn_compact isCompact_Icc

/-- **Cycle 8 Theorem 2.1(1) (Chebyshev–Hausdorff Width):**
If two finite measures on `[0, 1]` agree on all moments `k < m` (`1 ≤ m`), then their `m`-th
moments differ by at most `4 / 4 ^ m * moment μ 0`. -/
theorem hausdorff_moment_width_le
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {m : ℕ} (hm : 1 ≤ m)
    (hagree : ∀ k < m, moment μ k = moment ν k) :
    |moment μ m - moment ν m| ≤ 4 / (4 : ℝ) ^ m * moment μ 0 := by
  set P := shiftedMonicChebyshev m
  obtain ⟨hP_monic, hP_deg⟩ := shiftedMonicChebyshev_monic_and_degree m hm
  have hcoeff_m : P.coeff m = 1 := by
    rw [← hP_deg]
    exact hP_monic.leadingCoeff
  have hint_eq : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ],
      ∫ x in Set.Icc (0 : ℝ) 1, P.eval x ∂ρ =
        moment ρ m + ∑ k ∈ Finset.range m, P.coeff k * moment ρ k := by
    intro ρ _
    rw [setIntegral_eval_eq_sum_moment ρ P, hP_deg, Finset.sum_range_succ, hcoeff_m, one_mul,
      add_comm]
  have hsum_eq :
      ∑ k ∈ Finset.range m, P.coeff k * moment μ k =
        ∑ k ∈ Finset.range m, P.coeff k * moment ν k := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [hagree k (Finset.mem_range.mp hk)]
  have hdiff :
      moment μ m - moment ν m =
        (∫ x in Set.Icc (0 : ℝ) 1, P.eval x ∂μ) -
          (∫ x in Set.Icc (0 : ℝ) 1, P.eval x ∂ν) := by
    rw [hint_eq μ, hint_eq ν, hsum_eq]
    ring
  have hbound : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ],
      |∫ x in Set.Icc (0 : ℝ) 1, P.eval x ∂ρ| ≤
        (1 / (2 : ℝ) ^ (2 * m - 1)) * moment ρ 0 := by
    intro ρ _
    rw [moment_zero, ← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top ρ _) fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact abs_eval_shiftedMonicChebyshev_le m hm x hx
  have hm0 : moment ν 0 = moment μ 0 := (hagree 0 hm).symm
  have hpow : 2 * (1 / (2 : ℝ) ^ (2 * m - 1)) = 4 / (4 : ℝ) ^ m := by
    have h4 : (4 : ℝ) ^ m = 2 * (2 : ℝ) ^ (2 * m - 1) := by
      have h1 : (4 : ℝ) ^ m = ((2 : ℝ) ^ 2) ^ m := by norm_num
      rw [h1, ← pow_mul, ← pow_succ']
      congr 1
      omega
    rw [h4]
    have hne : (2 : ℝ) ^ (2 * m - 1) ≠ 0 := by positivity
    field_simp
    ring
  calc
    |moment μ m - moment ν m|
      = |(∫ x in Set.Icc (0 : ℝ) 1, P.eval x ∂μ) -
          (∫ x in Set.Icc (0 : ℝ) 1, P.eval x ∂ν)| := by rw [hdiff]
    _ ≤ |∫ x in Set.Icc (0 : ℝ) 1, P.eval x ∂μ| +
          |∫ x in Set.Icc (0 : ℝ) 1, P.eval x ∂ν| := abs_sub _ _
    _ ≤ (1 / (2 : ℝ) ^ (2 * m - 1)) * moment μ 0 +
          (1 / (2 : ℝ) ^ (2 * m - 1)) * moment ν 0 := add_le_add (hbound μ) (hbound ν)
    _ = 2 * (1 / (2 : ℝ) ^ (2 * m - 1)) * moment μ 0 := by rw [hm0]; ring
    _ = 4 / (4 : ℝ) ^ m * moment μ 0 := by rw [hpow]

private theorem one_le_abs_sub_mul_den_mul_den {p q : ℚ} (hpq : p ≠ q) :
    (1 : ℝ) ≤ |(p : ℝ) - (q : ℝ)| * ((p.den : ℝ) * (q.den : ℝ)) := by
  have hp_pos : (0 : ℝ) < p.den := Nat.cast_pos.mpr p.pos
  have hq_pos : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.pos
  have hnum_ne : p.num * (q.den : ℤ) - q.num * (p.den : ℤ) ≠ 0 := by
    intro hzero
    apply hpq
    apply Rat.ext
    · have heq : p.num * (q.den : ℤ) = q.num * (p.den : ℤ) := sub_eq_zero.mp hzero
      exact (Rat.eq_iff_mul_eq_mul.mpr heq ▸ rfl : p.num = q.num)
    · have heq : p.num * (q.den : ℤ) = q.num * (p.den : ℤ) := sub_eq_zero.mp hzero
      exact (Rat.eq_iff_mul_eq_mul.mpr heq ▸ rfl : p.den = q.den)
  have hint : (1 : ℤ) ≤ |p.num * (q.den : ℤ) - q.num * (p.den : ℤ)| :=
    Int.one_le_abs hnum_ne
  have hreal : (1 : ℝ) ≤ |(p.num : ℝ) * (q.den : ℝ) - (q.num : ℝ) * (p.den : ℝ)| := by
    exact_mod_cast hint
  have hcast : ((p : ℝ) - (q : ℝ)) * ((p.den : ℝ) * (q.den : ℝ)) =
      (p.num : ℝ) * (q.den : ℝ) - (q.num : ℝ) * (p.den : ℝ) := by
    rw [Rat.cast_def p, Rat.cast_def q]
    field_simp
  calc
    (1 : ℝ) ≤ |(p.num : ℝ) * (q.den : ℝ) - (q.num : ℝ) * (p.den : ℝ)| := hreal
    _ = |((p : ℝ) - (q : ℝ)) * ((p.den : ℝ) * (q.den : ℝ))| := by rw [hcast]
    _ = |(p : ℝ) - (q : ℝ)| * ((p.den : ℝ) * (q.den : ℝ)) := by
      rw [abs_mul, abs_of_pos (mul_pos hp_pos hq_pos)]

/-- **Cycle 8 Theorem 2.1(2) (Finite-Prefix Uniqueness):**
Two rational Hausdorff moment sequences agreeing on indices `< M₀` (`1 ≤ M₀`) whose
denominators stay strictly below the Chebyshev–Hausdorff resolution threshold for all `m ≥ M₀`
must coincide identically. -/
theorem hausdorff_finite_prefix_unique_of_den_lt
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {c₁ c₂ : ℕ → ℚ}
    (hc₁ : ∀ n, (c₁ n : ℝ) = moment μ n)
    (hc₂ : ∀ n, (c₂ n : ℝ) = moment ν n)
    {D : ℕ → ℕ} {M₀ : ℕ} (hM₀ : 1 ≤ M₀)
    (hD : ∀ m ≥ M₀, (c₁ m).den ≤ D m ∧ (c₂ m).den ≤ D m ∧
      ((D m : ℝ) ^ 2) * (4 / (4 : ℝ) ^ m * moment μ 0) < 1)
    (hprefix : ∀ k < M₀, c₁ k = c₂ k) :
    ∀ n, c₁ n = c₂ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < M₀
    · exact hprefix m hm
    · have hm' : M₀ ≤ m := Nat.not_lt.mp hm
      have hm1 : 1 ≤ m := le_trans hM₀ hm'
      have hagree : ∀ k < m, moment μ k = moment ν k := by
        intro k hk
        rw [← hc₁ k, ← hc₂ k, ih k hk]
      have hwidth : |(c₁ m : ℝ) - (c₂ m : ℝ)| ≤ 4 / (4 : ℝ) ^ m * moment μ 0 := by
        rw [hc₁ m, hc₂ m]
        exact hausdorff_moment_width_le hm1 hagree
      obtain ⟨hd₁, hd₂, hlt⟩ := hD m hm'
      by_contra hne
      have hsep := one_le_abs_sub_mul_den_mul_den hne
      have hd_prod : ((c₁ m).den : ℝ) * ((c₂ m).den : ℝ) ≤ (D m : ℝ) ^ 2 := by
        rw [sq]
        have h1 : ((c₁ m).den : ℝ) ≤ (D m : ℝ) := Nat.cast_le.mpr hd₁
        have h2 : ((c₂ m).den : ℝ) ≤ (D m : ℝ) := Nat.cast_le.mpr hd₂
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hcontra : (1 : ℝ) < 1 := calc
        (1 : ℝ) ≤ |(c₁ m : ℝ) - (c₂ m : ℝ)| *
            (((c₁ m).den : ℝ) * ((c₂ m).den : ℝ)) := hsep
        _ ≤ |(c₁ m : ℝ) - (c₂ m : ℝ)| * (D m : ℝ) ^ 2 := by
          exact mul_le_mul_of_nonneg_left hd_prod (abs_nonneg _)
        _ = (D m : ℝ) ^ 2 * |(c₁ m : ℝ) - (c₂ m : ℝ)| := mul_comm _ _
        _ ≤ (D m : ℝ) ^ 2 * (4 / (4 : ℝ) ^ m * moment μ 0) := by
          exact mul_le_mul_of_nonneg_left hwidth (sq_nonneg _)
        _ < 1 := hlt
      exact lt_irrefl 1 hcontra

private theorem finite_rat_Icc_den_le (B : ℚ) (hB : 0 ≤ B) (Q : ℕ) :
    Set.Finite {q : ℚ | 0 ≤ q ∧ q ≤ B ∧ q.den ≤ Q} := by
  let N : ℤ := ⌈B⌉ * (Q : ℤ)
  let box : Finset (ℤ × ℕ) := Finset.Icc 0 N ×ˢ Finset.Icc 1 Q
  refine Set.Finite.of_finite_image (f := fun q : ℚ ↦ (q.num, q.den)) ?_ ?_
  · refine box.finite_toSet.subset ?_
    rintro _ ⟨q, ⟨hq0, hqB, hqden⟩, rfl⟩
    simp only [Finset.mem_coe, box, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨Rat.num_nonneg.mpr hq0, ?_⟩, ⟨q.pos, hqden⟩⟩
    have hnum_le_rat : (q.num : ℚ) ≤ B * (q.den : ℚ) := by
      have hpos : (0 : ℚ) < q.den := Nat.cast_pos.mpr q.pos
      rw [← Rat.mul_den_eq_num q]
      exact mul_le_mul_of_nonneg_right hqB hpos.le
    have hB_ceil : B ≤ (⌈B⌉ : ℚ) := Int.le_ceil B
    have hceil_nonneg : (0 : ℚ) ≤ (⌈B⌉ : ℚ) := le_trans hB hB_ceil
    have hden_le : (q.den : ℚ) ≤ (Q : ℚ) := Nat.cast_le.mpr hqden
    have hnum_le_N : (q.num : ℚ) ≤ (N : ℚ) := by
      calc
        (q.num : ℚ) ≤ B * (q.den : ℚ) := hnum_le_rat
        _ ≤ (⌈B⌉ : ℚ) * (Q : ℚ) := mul_le_mul hB_ceil hden_le (by positivity) hceil_nonneg
        _ = (N : ℚ) := by simp [N]
    exact_mod_cast hnum_le_N
  · intro q₁ _ q₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Rat.ext h.1 h.2

/-- **Cycle 8 Theorem 2.1(2) (Finiteness Corollary):**
For fixed `C D : ℕ` and `c₀ : ℚ` (`0 < c₀`), the set of rational Hausdorff moment sequences
with `c 0 = c₀` and polynomial denominator bound `(c m).den ≤ C * (m + 1) ^ D` is finite. -/
theorem hausdorff_poly_den_finite (C D : ℕ) (c₀ : ℚ) (hc₀ : 0 < c₀) :
    Set.Finite {c : ℕ → ℚ |
      c 0 = c₀ ∧
      (∀ m, (c m).den ≤ C * (m + 1) ^ D) ∧
      ∃ (μ : Measure ℝ) (_ : IsFiniteMeasure μ), ∀ n, (c n : ℝ) = moment μ n} := by
  let S : Set (ℕ → ℚ) := {c : ℕ → ℚ |
    c 0 = c₀ ∧
    (∀ m, (c m).den ≤ C * (m + 1) ^ D) ∧
    ∃ (μ : Measure ℝ) (_ : IsFiniteMeasure μ), ∀ n, (c n : ℝ) = moment μ n}
  have htend_base :
      Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (2 * D) / (4 : ℝ) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt (2 * D) (by norm_num : (1 : ℝ) < 4)
  have htend_shift :
      Filter.Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (2 * D) / (4 : ℝ) ^ (m + 1))
        Filter.atTop (nhds 0) :=
    htend_base.comp (Filter.tendsto_add_atTop_nat 1)
  have htend :
      Filter.Tendsto
        (fun m : ℕ ↦
          (((C * (m + 1) ^ D : ℕ) : ℝ) ^ 2) * (4 / (4 : ℝ) ^ m * (c₀ : ℝ)))
        Filter.atTop (nhds 0) := by
    have hconst :
        Filter.Tendsto
          (fun m : ℕ ↦
            (16 * (C : ℝ) ^ 2 * (c₀ : ℝ)) *
              (((m + 1 : ℕ) : ℝ) ^ (2 * D) / (4 : ℝ) ^ (m + 1)))
          Filter.atTop (nhds ((16 * (C : ℝ) ^ 2 * (c₀ : ℝ)) * 0)) :=
      htend_shift.const_mul (16 * (C : ℝ) ^ 2 * (c₀ : ℝ))
    rw [mul_zero] at hconst
    refine hconst.congr fun m ↦ ?_
    push_cast
    rw [pow_succ, mul_pow, ← pow_mul]
    have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
    ring
  have hev : ∀ᶠ m in Filter.atTop,
      (((C * (m + 1) ^ D : ℕ) : ℝ) ^ 2) * (4 / (4 : ℝ) ^ m * (c₀ : ℝ)) < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp hev
  let M₀ : ℕ := max M₁ 1
  have hM₀_ge1 : 1 ≤ M₀ := le_max_right M₁ 1
  let T : Set ℚ := {q : ℚ | 0 ≤ q ∧ q ≤ c₀ ∧ q.den ≤ C * M₀ ^ D}
  have hT_fin : T.Finite := finite_rat_Icc_den_le c₀ hc₀.le (C * M₀ ^ D)
  let res : (ℕ → ℚ) → (Fin M₀ → ℚ) := fun c i ↦ c i.val
  refine Set.Finite.of_finite_image (f := res) ?_ ?_
  · have hpi : (Set.univ.pi fun _ : Fin M₀ ↦ T).Finite :=
      Set.Finite.pi fun _ ↦ hT_fin
    refine hpi.subset ?_
    rintro f ⟨c, ⟨hc0, hcden, μ, hμfin, hμeq⟩, rfl⟩ i _
    have : IsFiniteMeasure μ := hμfin
    refine ⟨?_, ?_, ?_⟩
    · have h0 : (0 : ℝ) ≤ (c i.val : ℝ) := by
        rw [hμeq i.val]
        exact moment_nonneg μ i.val
      exact_mod_cast h0
    · have hle : (c i.val : ℝ) ≤ (c₀ : ℝ) := by
        rw [hμeq i.val, ← hc0, hμeq 0]
        exact moment_le_moment_zero μ i.val
      exact_mod_cast hle
    · refine le_trans (hcden i.val) ?_
      exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left i.isLt D)
  · intro c₁ hc₁ c₂ hc₂ hres
    rcases hc₁ with ⟨hc₁0, hc₁den, μ, hμfin, hμeq⟩
    rcases hc₂ with ⟨hc₂0, hc₂den, ν, hνfin, hνeq⟩
    have : IsFiniteMeasure μ := hμfin
    have : IsFiniteMeasure ν := hνfin
    funext n
    refine hausdorff_finite_prefix_unique_of_den_lt hμeq hνeq (D := fun m ↦ C * (m + 1) ^ D)
      hM₀_ge1 ?_ ?_ n
    · intro m hm
      refine ⟨hc₁den m, hc₂den m, ?_⟩
      have hm0 : moment μ 0 = (c₀ : ℝ) := by rw [← hμeq 0, hc₁0]
      rw [hm0]
      exact hM₁ m (le_trans (le_max_left M₁ 1) hm)
    · intro k hk
      exact congr_fun hres ⟨k, hk⟩

end PiDisjunctivity.Moments
