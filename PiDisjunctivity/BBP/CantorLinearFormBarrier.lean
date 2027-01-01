/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

import Mathlib.Tactic

/-!
# Cantor linear-form Borel–Cantelli barrier, complex orthogonality, and Machin-type factorizations

This module formalizes two-term complex
orthogonality, Gaussian-integer and real arctangent factorizations for Machin, Størmer, and Gauss
with smooth argument perturbations, and the sufficient `κ > 2 / s` cylinder-covering Ahlfors-upper
Borel–Cantelli inhomogeneous linear-form lower bound (explaining why two-term `(i * π, log 2)`
complex linear forms and polynomial-exponent `κ > 2 / s` three-term `a * π + b * log 2 + c` bounds
on sets carrying a nonzero Ahlfors upper `s`-regular measure cannot separate `Real.pi` from such
missing-digit Cantor subsets):

1. **Two-term complex orthogonality and Machin / Størmer / Gauss factorizations:**
   - For any reals `ξ, β` and integers `a, b`, `b * β` and `a * ξ * I` are orthogonal in `ℂ`
     (`complex_orthogonality_norm`), forcing `‖(b : ℂ) * β + (a : ℂ) * ξ * I‖ ≥ min ξ β` for all
     nonzero `(a, b) ∈ ℤ²` (`complex_orthogonality_ge_min`), and specifically `≥ Real.log 2` for
     every `ξ ≥ Real.log 2` and nonzero `(a, b) ∈ ℤ²` (`complex_orthogonality_log_two_ge`),
     including `Real.pi` (`pi_complex_orthogonality_log_two_ge`) and every `ξ ∈ [3, 4]`.
   - Exact `ℤ[i]` (`ℂ`) Gaussian-integer phase factorizations over `{2, 5, 13}` and real arctan
     identities for Machin (`machin_gaussian_factorization`), Størmer
     (`stormer_gaussian_factorization`, `stormer_arctan_eq_pi_div_four`), and Gauss
     (`gauss_gaussian_factorization`, `gauss_arctan_eq_pi_div_four`), together with smooth
     monotonicity, derivative `200 / 13` at `0`, and interval surjectivity of the perturbed Machin
     family `machinPerturb δ = 16 * arctan (1 / 5 + δ) - 4 * arctan (1 / 239)`
     (`machinPerturb_zero`, `hasDerivAt_machinPerturb`, `hasDerivAt_machinPerturb_zero`,
     `strictMono_machinPerturb`, `machinPerturb_surjOn_Icc`).

2. **Sufficient `κ > 2 / s` cylinder-covering Ahlfors-upper Cantor Borel–Cantelli lower bound:**
   - For any `M`-branch radix-`b` set `K ⊆ ℝ` (`2 ≤ M < b`, similarity dimension
     `s = cantorRadixDim b M = log M / log b ∈ (0, 1)`) covered at each depth `k` by at most `M ^ k`
     closed intervals of length `b ^ (-k)`, and any Borel measure `μ` satisfying the Ahlfors upper
     `s`-regularity bound `μ [x, y] ≤ C₀ * (y - x) ^ s` (existence of concrete nonzero Cantor
     measures and `κ ≤ 2 / s` optimality converses are external to this module), cylinder covering
     cancels `|a| ^ s` against `|a| ^ (-s)` (`resonant_c_mem_Icc_of_cylinder`) while `s > 0` forces
     `μ {x} = 0` automatically (`measure_singleton_eq_zero_of_ahlfors_upper`).
   - Applying the First Borel–Cantelli Lemma (`MeasureTheory.ae_eventually_notMem`), for each fixed
     real slope `β` and each fixed exponent `κ > 2 / cantorRadixDim b M`, `μ`-almost every `ξ`
     (conditional on `ξ ∈ K`) admits `c_ξ > 0` such that
     `c_ξ * (maxCoeffHeight a b_coeff c) ^ (-κ) ≤ |a * ξ + b_coeff * β + c|`
     for all `(a, b_coeff, c) ∈ ℤ³` with `a ≠ 0` (`ae_cantor_linear_form_lower_bound`).
   - Concrete base-`16` `β = Real.log 2` specializations establish the sufficient cylinder-covering
     thresholds `2 / cantorRadixDim 16 2 = 8` (`sharpThreshold_sixteen_two`,
     `ae_zerof_hex_cantor_log_two_linear_form_lower_bound`) and
     `2 / cantorRadixDim 16 15 ∈ (43 / 21, 256 / 125)` (`sharpThreshold_sixteen_fifteen_mem_Ioo`,
     `ae_missing_hex_cantor_log_two_linear_form_lower_bound`).

Universal base-`16` visitation `V`, `H(Real.pi)`, `SmoothPartBoundAt 16 (1 / 150) Real.pi`
(locally within this Mathlib-only dependency boundary), `SmoothPartBound 16 Real.pi`,
`DyadicFermatPlusBoundAt 16 (1 / 150) Real.pi`, cofinal `{15, 17}` and binary-annular premises, M4,
and `PiHexadecimalDisjunctivity` remain open.
-/

public section

namespace PiDisjunctivity

/-! ## Section 1: Definitions, complex orthogonality, and Machin / Størmer / Gauss identities -/

/-- Supremum coefficient height `max(|a|, |b|, |c|)` of an integer triple `(a, b, c) ∈ ℤ³`. -/
@[expose] def maxCoeffHeight (a b c : ℤ) : ℕ :=
  max (max a.natAbs b.natAbs) c.natAbs

/-- Similarity Hausdorff dimension `log M / log b` of an `M`-branch radix-`b` Cantor set. -/
@[expose] noncomputable def cantorRadixDim (b M : ℕ) : ℝ :=
  Real.log (M : ℝ) / Real.log (b : ℝ)

/-- One-parameter smooth perturbation `16 * arctan(1 / 5 + δ) - 4 * arctan(1 / 239)` of Machin's
formula for `Real.pi`. -/
@[expose] noncomputable def machinPerturb (δ : ℝ) : ℝ :=
  16 * Real.arctan (1 / 5 + δ) - 4 * Real.arctan (1 / 239)

/-- If `a ≠ 0`, then `maxCoeffHeight a b c` is strictly positive. -/
theorem maxCoeffHeight_pos_of_ne_zero {a : ℤ} (b c : ℤ) (ha : a ≠ 0) :
    0 < maxCoeffHeight a b c := by
  unfold maxCoeffHeight
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  exact lt_of_lt_of_le ha_pos (le_trans (le_max_left _ _) (le_max_left _ _))

/-- Exact Euclidean norm decomposition of a two-term complex linear form
`(b : ℂ) * β + (a : ℂ) * ξ * I` with real `ξ, β` and integer `a, b`. -/
theorem complex_orthogonality_norm (a b : ℤ) (ξ β : ℝ) :
    ‖(b : ℂ) * (β : ℂ) + (a : ℂ) * (ξ : ℂ) * Complex.I‖ =
      √(((b : ℝ) * β) ^ 2 + ((a : ℝ) * ξ) ^ 2) := by
  have hcast :
      (b : ℂ) * (β : ℂ) + (a : ℂ) * (ξ : ℂ) * Complex.I =
        (((b : ℝ) * β : ℝ) : ℂ) + (((a : ℝ) * ξ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hcast, Complex.norm_add_mul_I]

/-- For non-negative `ξ, β` and any nonzero integer pair `(a, b)`, complex orthogonality bounds
`‖(b : ℂ) * β + (a : ℂ) * ξ * I‖` below by `min ξ β`. -/
theorem complex_orthogonality_ge_min {a b : ℤ} {ξ β : ℝ}
    (hab : a ≠ 0 ∨ b ≠ 0) (hξ : 0 ≤ ξ) (hβ : 0 ≤ β) :
    min ξ β ≤ ‖(b : ℂ) * (β : ℂ) + (a : ℂ) * (ξ : ℂ) * Complex.I‖ := by
  rw [complex_orthogonality_norm]
  apply Real.le_sqrt_of_sq_le
  rcases hab with ha | hb
  · have ha1 : (1 : ℝ) ≤ |(a : ℝ)| := by
      have hZ : (1 : ℤ) ≤ |a| := Int.one_le_abs ha
      exact_mod_cast hZ
    have hle : min ξ β ≤ |(a : ℝ)| * ξ :=
      le_trans (min_le_left ξ β) (by nlinarith)
    have hmin0 : 0 ≤ min ξ β := le_min hξ hβ
    have hsq : (min ξ β) ^ 2 ≤ ((a : ℝ) * ξ) ^ 2 := by
      have habs : (|(a : ℝ)| * ξ) ^ 2 = ((a : ℝ) * ξ) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]
      nlinarith
    have hnonneg : 0 ≤ ((b : ℝ) * β) ^ 2 := sq_nonneg _
    linarith
  · have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by
      have hZ : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
      exact_mod_cast hZ
    have hle : min ξ β ≤ |(b : ℝ)| * β :=
      le_trans (min_le_right ξ β) (by nlinarith)
    have hmin0 : 0 ≤ min ξ β := le_min hξ hβ
    have hsq : (min ξ β) ^ 2 ≤ ((b : ℝ) * β) ^ 2 := by
      have habs : (|(b : ℝ)| * β) ^ 2 = ((b : ℝ) * β) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]
      nlinarith
    have hnonneg : 0 ≤ ((a : ℝ) * ξ) ^ 2 := sq_nonneg _
    linarith

/-- Uniform `Real.log 2` lower bound on `‖(b : ℂ) * log 2 + (a : ℂ) * ξ * I‖` for every real
`ξ ≥ Real.log 2` and nonzero `(a, b) ∈ ℤ²`. -/
theorem complex_orthogonality_log_two_ge {a b : ℤ} {ξ : ℝ}
    (hab : a ≠ 0 ∨ b ≠ 0) (hξ : Real.log 2 ≤ ξ) :
    Real.log 2 ≤ ‖(b : ℂ) * (Real.log 2 : ℂ) + (a : ℂ) * (ξ : ℂ) * Complex.I‖ := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc Real.log 2
      = min ξ (Real.log 2) := (min_eq_right hξ).symm
    _ ≤ ‖(b : ℂ) * (Real.log 2 : ℂ) + (a : ℂ) * (ξ : ℂ) * Complex.I‖ :=
        complex_orthogonality_ge_min hab (le_trans hlog hξ) hlog

/-- Specialization of `complex_orthogonality_log_two_ge` to `Real.pi`. -/
theorem pi_complex_orthogonality_log_two_ge {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) :
    Real.log 2 ≤
      ‖(b : ℂ) * (Real.log 2 : ℂ) + (a : ℂ) * (Real.pi : ℂ) * Complex.I‖ := by
  apply complex_orthogonality_log_two_ge hab
  have hexp : (2 : ℝ) < Real.exp 1 := by
    have h1 := Real.add_one_lt_exp (x := (1 : ℝ)) (by norm_num)
    linarith
  have hlog1 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  linarith

/-- Machin's exact Gaussian-integer factorization
`(5 + I)^4 * (239 - I) = 2^2 * 13^4 * (1 + I)`. -/
theorem machin_gaussian_factorization :
    ((5 : ℂ) + Complex.I) ^ 4 * ((239 : ℂ) - Complex.I) =
      ((2 : ℂ) ^ 2 * 13 ^ 4) * (1 + Complex.I) := by
  apply Complex.ext <;> simp [pow_succ] <;> norm_num

/-- Størmer's exact Gaussian-integer factorization
`(8 + I)^6 * (57 + I)^2 * (239 + I) = 2 * 5^6 * 13^6 * (1 + I)`. -/
theorem stormer_gaussian_factorization :
    ((8 : ℂ) + Complex.I) ^ 6 * ((57 : ℂ) + Complex.I) ^ 2 * ((239 : ℂ) + Complex.I) =
      ((2 : ℂ) * 5 ^ 6 * 13 ^ 6) * (1 + Complex.I) := by
  apply Complex.ext <;> simp [pow_succ] <;> norm_num

/-- Gauss's exact Gaussian-integer factorization
`(18 + I)^12 * (57 + I)^8 * (239 - I)^5 = 2^6 * 5^24 * 13^20 * (1 + I)`. -/
theorem gauss_gaussian_factorization :
    ((18 : ℂ) + Complex.I) ^ 12 * ((57 : ℂ) + Complex.I) ^ 8 *
        ((239 : ℂ) - Complex.I) ^ 5 =
      ((2 : ℂ) ^ 6 * 5 ^ 24 * 13 ^ 20) * (1 + Complex.I) := by
  apply Complex.ext <;> simp [pow_succ] <;> norm_num

/-- Størmer's dyadic-anchored arctangent formula for `Real.pi / 4`. -/
theorem stormer_arctan_eq_pi_div_four :
    6 * Real.arctan (1 / 8) + 2 * Real.arctan (1 / 57) + Real.arctan (1 / 239) =
      Real.pi / 4 := by
  have h2_8 : 2 * Real.arctan (1 / 8 : ℝ) = Real.arctan (16 / 63) := by
    rw [Real.two_mul_arctan (by norm_num) (by norm_num)]
    congr 1; norm_num
  have h4_8 : 2 * Real.arctan (16 / 63 : ℝ) = Real.arctan (2016 / 3713) := by
    rw [Real.two_mul_arctan (by norm_num) (by norm_num)]
    congr 1; norm_num
  have h6_8 : 6 * Real.arctan (1 / 8 : ℝ) = Real.arctan (186416 / 201663) := by
    calc 6 * Real.arctan (1 / 8 : ℝ)
        = 2 * (2 * Real.arctan (1 / 8 : ℝ)) + 2 * Real.arctan (1 / 8 : ℝ) := by ring
      _ = Real.arctan (2016 / 3713) + Real.arctan (16 / 63) := by rw [h2_8, h4_8]
      _ = Real.arctan (186416 / 201663) := by
          rw [Real.arctan_add (by norm_num)]; congr 1; norm_num
  have h2_57 : 2 * Real.arctan (1 / 57 : ℝ) = Real.arctan (57 / 1624) := by
    rw [Real.two_mul_arctan (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hsum1 :
      Real.arctan (186416 / 201663 : ℝ) + Real.arctan (57 / 1624) =
        Real.arctan (119 / 120) := by
    rw [Real.arctan_add (by norm_num)]; congr 1; norm_num
  rw [h6_8, h2_57, hsum1, Real.arctan_add (by norm_num)]
  norm_num [Real.arctan_one]

/-- Gauss's three-term arctangent formula for `Real.pi / 4`. -/
theorem gauss_arctan_eq_pi_div_four :
    12 * Real.arctan (1 / 18) + 8 * Real.arctan (1 / 57) - 5 * Real.arctan (1 / 239) =
      Real.pi / 4 := by
  have h2_18 : 2 * Real.arctan (1 / 18 : ℝ) = Real.arctan (36 / 323) := by
    rw [Real.two_mul_arctan (by norm_num) (by norm_num)]; congr 1; norm_num
  have h4_18 : 2 * Real.arctan (36 / 323 : ℝ) = Real.arctan (23256 / 103033) := by
    rw [Real.two_mul_arctan (by norm_num) (by norm_num)]; congr 1; norm_num
  have h8_18 : 2 * Real.arctan (23256 / 103033 : ℝ) =
      Real.arctan (4792270896 / 10074957553) := by
    rw [Real.two_mul_arctan (by norm_num) (by norm_num)]; congr 1; norm_num
  have h12_18 : 12 * Real.arctan (1 / 18 : ℝ) =
      Real.arctan (728065260080136 / 926604049600873) := by
    calc 12 * Real.arctan (1 / 18 : ℝ)
        = 2 * (2 * (2 * Real.arctan (1 / 18 : ℝ))) +
            2 * (2 * Real.arctan (1 / 18 : ℝ)) := by ring
      _ = Real.arctan (4792270896 / 10074957553) + Real.arctan (23256 / 103033) := by
          rw [h2_18, h4_18, h8_18]
      _ = Real.arctan (728065260080136 / 926604049600873) := by
          rw [Real.arctan_add (by norm_num)]; congr 1; norm_num
  have h2_57 : 2 * Real.arctan (1 / 57 : ℝ) = Real.arctan (57 / 1624) := by
    rw [Real.two_mul_arctan (by norm_num) (by norm_num)]; congr 1; norm_num
  have h4_57 : 2 * Real.arctan (57 / 1624 : ℝ) = Real.arctan (185136 / 2634127) := by
    rw [Real.two_mul_arctan (by norm_num) (by norm_num)]; congr 1; norm_num
  have h8_57 : 8 * Real.arctan (1 / 57 : ℝ) =
      Real.arctan (975343472544 / 6904349713633) := by
    calc 8 * Real.arctan (1 / 57 : ℝ)
        = 2 * (2 * (2 * Real.arctan (1 / 57 : ℝ))) := by ring
      _ = 2 * Real.arctan (185136 / 2634127) := by rw [h2_57, h4_57]
      _ = Real.arctan (975343472544 / 6904349713633) := by
          rw [Real.two_mul_arctan (by norm_num) (by norm_num)]; congr 1; norm_num
  have h2_239 : 2 * Real.arctan (1 / 239 : ℝ) = Real.arctan (239 / 28560) := by
    rw [Real.two_mul_arctan (by norm_num) (by norm_num)]; congr 1; norm_num
  have h4_239 : 2 * Real.arctan (239 / 28560 : ℝ) =
      Real.arctan (13651680 / 815616479) := by
    rw [Real.two_mul_arctan (by norm_num) (by norm_num)]; congr 1; norm_num
  have h5_239 : 5 * Real.arctan (1 / 239 : ℝ) =
      Real.arctan (4078367999 / 194918686801) := by
    calc 5 * Real.arctan (1 / 239 : ℝ)
        = 2 * (2 * Real.arctan (1 / 239 : ℝ)) + Real.arctan (1 / 239 : ℝ) := by ring
      _ = Real.arctan (13651680 / 815616479) + Real.arctan (1 / 239) := by
          rw [h2_239, h4_239]
      _ = Real.arctan (4078367999 / 194918686801) := by
          rw [Real.arctan_add (by norm_num)]; congr 1; norm_num
  rw [h12_18, h8_57, h5_239, sub_eq_iff_eq_add, ← Real.arctan_one]
  rw [Real.arctan_add (by norm_num), Real.arctan_add (by norm_num)]
  congr 1; norm_num

/-- At `δ = 0`, `machinPerturb 0` equals `Real.pi`. -/
theorem machinPerturb_zero : machinPerturb 0 = Real.pi := by
  unfold machinPerturb
  have h := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  norm_num at h ⊢
  linarith

/-- Pointwise derivative `16 / (1 + (1 / 5 + δ)^2)` of the perturbed Machin family. -/
theorem hasDerivAt_machinPerturb (δ : ℝ) :
    HasDerivAt machinPerturb (16 / (1 + (1 / 5 + δ) ^ 2)) δ := by
  unfold machinPerturb
  have h_in : HasDerivAt (fun t : ℝ => (1 / 5 : ℝ) + t) 1 δ := by
    simpa using (hasDerivAt_id δ).const_add (1 / 5 : ℝ)
  have h_at : HasDerivAt (fun t : ℝ => Real.arctan ((1 / 5 : ℝ) + t))
      (1 / (1 + (1 / 5 + δ) ^ 2) * 1) δ :=
    (Real.hasDerivAt_arctan (1 / 5 + δ)).comp δ h_in
  have h_mul : HasDerivAt (fun t : ℝ => 16 * Real.arctan ((1 / 5 : ℝ) + t))
      (16 * (1 / (1 + (1 / 5 + δ) ^ 2) * 1)) δ :=
    h_at.const_mul 16
  have h_sub := h_mul.sub_const (4 * Real.arctan (1 / 239))
  convert h_sub using 1
  ring

/-- Exact derivative `f'(0) = 200 / 13` of `machinPerturb` at `δ = 0`. -/
theorem hasDerivAt_machinPerturb_zero :
    HasDerivAt machinPerturb (200 / 13 : ℝ) 0 := by
  have h := hasDerivAt_machinPerturb 0
  convert h using 1
  norm_num

/-- `machinPerturb` is strictly increasing across `ℝ`. -/
theorem strictMono_machinPerturb : StrictMono machinPerturb := by
  intro x y hxy
  unfold machinPerturb
  have h1 : (1 / 5 : ℝ) + x < 1 / 5 + y := by linarith
  have h2 : Real.arctan (1 / 5 + x) < Real.arctan (1 / 5 + y) :=
    Real.arctan_strictMono h1
  linarith

/-- Smooth argument-perturbation surjectivity: for every `δ₀ ≥ 0`, `machinPerturb '' [-δ₀, δ₀]`
covers `[machinPerturb (-δ₀), machinPerturb δ₀]`. -/
theorem machinPerturb_surjOn_Icc {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) :
    Set.Icc (machinPerturb (-δ₀)) (machinPerturb δ₀) ⊆
      machinPerturb '' Set.Icc (-δ₀) δ₀ := by
  have hcont : Continuous machinPerturb := by
    unfold machinPerturb
    fun_prop
  exact intermediate_value_Icc (by linarith) hcont.continuousOn

/-! ## Section 2: Conditional `κ > 2 / s` Ahlfors-upper Cantor Borel–Cantelli linear-form theorem -/

/-- For `2 ≤ M < b`, `cantorRadixDim b M = log M / log b` lies strictly in `(0, 1)`. -/
theorem cantorRadixDim_pos_and_lt_one {b M : ℕ} (hM : 2 ≤ M) (hMb : M < b) :
    0 < cantorRadixDim b M ∧ cantorRadixDim b M < 1 := by
  unfold cantorRadixDim
  have hM1 : (1 : ℝ) < (M : ℝ) := by
    have : 1 < M := lt_of_lt_of_le (by decide : 1 < 2) hM
    exact_mod_cast this
  have hMbR : (M : ℝ) < (b : ℝ) := by exact_mod_cast hMb
  have hb1 : (1 : ℝ) < (b : ℝ) := lt_trans hM1 hMbR
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos hM1
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have hlt : Real.log (M : ℝ) < Real.log (b : ℝ) :=
    Real.log_lt_log (by linarith) hMbR
  exact ⟨div_pos hlogM hlogb, (div_lt_one hlogb).mpr hlt⟩

/-- Exact dimension `cantorRadixDim 16 2 = 1 / 4` of the `{0, F}` hexadecimal Cantor set. -/
theorem cantorRadixDim_sixteen_two : cantorRadixDim 16 2 = 1 / 4 := by
  unfold cantorRadixDim
  push_cast
  have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [h16, Real.log_pow]
  field_simp [hlog2]
  norm_num

/-- Exact sufficient shell-summability Borel–Cantelli threshold `2 / (1 / 4) = 8` at `(16, 2)`. -/
theorem sharpThreshold_sixteen_two : 2 / cantorRadixDim 16 2 = 8 := by
  rw [cantorRadixDim_sixteen_two]
  norm_num

/-- Certified rational bracket `43 / 21 < 2 / cantorRadixDim 16 15 < 256 / 125` for the sufficient
shell-summability Borel–Cantelli threshold at `(16, 15)`. -/
theorem sharpThreshold_sixteen_fifteen_mem_Ioo :
    2 / cantorRadixDim 16 15 ∈ Set.Ioo (43 / 21 : ℝ) (256 / 125) := by
  unfold cantorRadixDim
  push_cast
  have hlog15 : 0 < Real.log (15 : ℝ) := Real.log_pos (by norm_num)
  have hdiv : (2 : ℝ) / (Real.log (15 : ℝ) / Real.log (16 : ℝ)) =
      2 * Real.log (16 : ℝ) / Real.log (15 : ℝ) := by
    rw [div_div_eq_mul_div]
  rw [hdiv]
  simp only [Set.mem_Ioo]
  constructor
  · have hpow : (15 : ℝ) ^ (43 : ℕ) < (16 : ℝ) ^ (42 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    norm_num at hlog
    rw [lt_div_iff₀ hlog15]
    linarith
  · have hpow : (16 : ℝ) ^ (250 : ℕ) < (15 : ℝ) ^ (256 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    norm_num at hlog
    rw [div_lt_iff₀ hlog15]
    linarith

/-- Cylinder-intersection counting bound: on any interval `[u, u + L]` of length `L ≤ 1 / |a|`
(`a ≠ 0`), at most `5` integers `c` (`⌊-a * u - b'⌋ - 2 .. ⌊-a * u - b'⌋ + 2`) can satisfy
`|a * ξ + b' + c| ≤ 1` for some `ξ ∈ [u, u + L]`. -/
theorem resonant_c_mem_Icc_of_cylinder {a c : ℤ} {u L b' ξ : ℝ}
    (ha : a ≠ 0) (_hL0 : 0 ≤ L) (hL : L ≤ 1 / |(a : ℝ)|)
    (hξ : ξ ∈ Set.Icc u (u + L))
    (hform : |(a : ℝ) * ξ + b' + (c : ℝ)| ≤ 1) :
    c ∈ Finset.Icc (⌊-(a : ℝ) * u - b'⌋ - 2) (⌊-(a : ℝ) * u - b'⌋ + 2) := by
  have ha_pos : 0 < |(a : ℝ)| := abs_pos.mpr (by exact_mod_cast ha)
  have haL : |(a : ℝ)| * L ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hL (le_of_lt ha_pos)
    rwa [mul_one_div_cancel (ne_of_gt ha_pos)] at this
  have hsub_nonneg : 0 ≤ ξ - u := by linarith [hξ.1]
  have hsub_le : ξ - u ≤ L := by linarith [hξ.2]
  have hdiff : |(a : ℝ) * (ξ - u)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hsub_nonneg]
    exact le_trans (mul_le_mul_of_nonneg_left hsub_le (le_of_lt ha_pos)) haL
  set m : ℤ := ⌊-(a : ℝ) * u - b'⌋
  have hm_le : (m : ℝ) ≤ -(a : ℝ) * u - b' := Int.floor_le _
  have hm_lt : -(a : ℝ) * u - b' < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hf := abs_le.mp hform
  have hd := abs_le.mp hdiff
  have hc_lo_R : ((m - 2 : ℤ) : ℝ) ≤ (c : ℝ) := by
    push_cast
    linarith
  have hc_hi_R : (c : ℝ) < ((m + 3 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hc_lo : m - 2 ≤ c := by exact_mod_cast hc_lo_R
  have hc_lt : c < m + 3 := by exact_mod_cast hc_hi_R
  exact Finset.mem_Icc.mpr ⟨hc_lo, by omega⟩

/-- Ahlfors upper `s`-regularity (`s > 0`) on closed intervals automatically implies atomlessness
`μ {x} = 0` at every point `x : ℝ`. -/
theorem measure_singleton_eq_zero_of_ahlfors_upper {μ : MeasureTheory.Measure ℝ}
    {C₀ s : ℝ} (hs : 0 < s)
    (hreg : ∀ x y : ℝ, x ≤ y → μ (Set.Icc x y) ≤ ENNReal.ofReal (C₀ * (y - x) ^ s))
    (x : ℝ) : μ {x} = 0 := by
  have h := hreg x x (le_refl x)
  rw [Set.Icc_self, sub_self, Real.zero_rpow (ne_of_gt hs), mul_zero, ENNReal.ofReal_zero] at h
  exact nonpos_iff_eq_zero.mp h

private lemma exists_pow_sandwiched {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    ∃ k : ℕ, n ≤ b ^ k ∧ b ^ k < b * n := by
  classical
  have hex : ∃ k : ℕ, n ≤ b ^ k :=
    ⟨n, le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hb n)⟩
  let k : ℕ := Nat.find hex
  have hk : n ≤ b ^ k := Nat.find_spec hex
  refine ⟨k, hk, ?_⟩
  rcases eq_or_ne k 0 with hk0 | hk_pos
  · rw [hk0, pow_zero] at hk ⊢
    have hn1 : n = 1 := by omega
    rw [hn1]
    omega
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos
    have hmk : m < k := by omega
    have hlt : b ^ m < n := Nat.lt_of_not_le (Nat.find_min hex hmk)
    rw [hm, pow_succ']
    exact Nat.mul_lt_mul_of_pos_left hlt (by omega)

private lemma card_shell_pairs_le (n : ℕ) (hn : 1 ≤ n) :
    (((Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
      (fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs = n)).card) ≤ 12 * n := by
  set E : Finset ℤ := {-(n : ℤ), (n : ℤ)}
  set I : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hsub :
      (I ×ˢ I).filter (fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs = n) ⊆
        (E ×ˢ I) ∪ (I ×ˢ E) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨hpI, hmax⟩
    rw [Finset.mem_product] at hpI
    rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
    have hcases : p.1.natAbs = n ∨ p.2.natAbs = n := by omega
    rcases hcases with h1 | h2
    · left
      refine ⟨?_, hpI.2⟩
      simp only [E, Finset.mem_insert, Finset.mem_singleton]
      have := Int.natAbs_eq p.1
      omega
    · right
      refine ⟨hpI.1, ?_⟩
      simp only [E, Finset.mem_insert, Finset.mem_singleton]
      have := Int.natAbs_eq p.2
      omega
  have hE : E.card ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
  have hI : I.card ≤ 3 * n := by
    simp only [I, Int.card_Icc]
    omega
  calc (((I ×ˢ I).filter (fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs = n)).card)
      ≤ ((E ×ˢ I) ∪ (I ×ˢ E)).card := Finset.card_le_card hsub
    _ ≤ (E ×ˢ I).card + (I ×ˢ E).card := Finset.card_union_le _ _
    _ = E.card * I.card + I.card * E.card := by rw [Finset.card_product, Finset.card_product]
    _ ≤ 2 * (3 * n) + (3 * n) * 2 := by nlinarith
    _ = 12 * n := by ring

/-- **Conditional `κ > 2 / s` Cylinder-Covering Ahlfors-Upper Cantor Borel–Cantelli Linear-Form
Lower Bound:** Let `K ⊆ ℝ` be covered at each depth `k` by at most `M ^ k`
closed intervals of length `b ^ (-k)` (`2 ≤ M < b`, similarity dimension `s = cantorRadixDim b M ∈
(0, 1)`), and let `μ` be a Borel measure on `ℝ` satisfying `μ [x, y] ≤ C₀ * (y - x) ^ s` (`C₀ > 0`).
Then for each fixed real `β` and each fixed `κ > 2 / s` (the sufficient shell-summability
threshold), `μ`-almost every `ξ` (conditional on `ξ ∈ K`) admits `c_ξ > 0` such that
`c_ξ * (maxCoeffHeight a b_coeff c) ^ (-κ) ≤ |a * ξ + b_coeff * β + c|` for all
`(a, b_coeff, c) ∈ ℤ³` with `a ≠ 0`. -/
theorem ae_cantor_linear_form_lower_bound
    (μ : MeasureTheory.Measure ℝ) (K : Set ℝ) {b M : ℕ}
    (hM : 2 ≤ M) (hMb : M < b) {C₀ : ℝ} (hC₀ : 0 < C₀) (β : ℝ) {κ : ℝ}
    (hκ : 2 / cantorRadixDim b M < κ)
    (hcov : ∀ k : ℕ, ∃ S : Finset ℝ,
      S.card ≤ M ^ k ∧ K ⊆ ⋃ u ∈ S, Set.Icc u (u + ((b : ℝ) ^ k)⁻¹))
    (hreg : ∀ x y : ℝ, x ≤ y →
      μ (Set.Icc x y) ≤ ENNReal.ofReal (C₀ * (y - x) ^ cantorRadixDim b M)) :
    ∀ᵐ ξ ∂μ, ξ ∈ K → ∃ c_ξ > 0, ∀ a b_coeff c : ℤ, a ≠ 0 →
      c_ξ * (maxCoeffHeight a b_coeff c : ℝ) ^ (-κ) ≤
        |(a : ℝ) * ξ + (b_coeff : ℝ) * β + (c : ℝ)| := by
  set s : ℝ := cantorRadixDim b M
  have hs_bounds := cantorRadixDim_pos_and_lt_one hM hMb
  have hs_pos : 0 < s := hs_bounds.1
  have hκ_pos : 0 < κ := lt_trans (div_pos (by norm_num) hs_pos) hκ
  have hb2 : 2 ≤ b := le_of_lt (lt_of_le_of_lt hM hMb)
  have hbR_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hbs_eq_M : (b : ℝ) ^ s = (M : ℝ) := by
    have hb1 : (1 : ℝ) < (b : ℝ) := by
      have : 1 < b := lt_of_lt_of_le (by decide : 1 < 2) hb2
      exact_mod_cast this
    have hlogb : Real.log (b : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hb1)
    rw [Real.rpow_def_of_pos hbR_pos]
    have hmul : Real.log (b : ℝ) * s = Real.log (M : ℝ) := by
      dsimp [s, cantorRadixDim]
      exact mul_div_cancel₀ _ hlogb
    rw [hmul, Real.exp_log hMR_pos]
  -- Part 1: Countable hyperplane exclusion via automatic atomlessness (`μ {x} = 0`)
  have hsing : ∀ x : ℝ, μ {x} = 0 :=
    measure_singleton_eq_zero_of_ahlfors_upper hs_pos hreg
  have hae_nonzero : ∀ᵐ ξ ∂μ, ∀ a b_coeff c : ℤ, a ≠ 0 →
      (a : ℝ) * ξ + (b_coeff : ℝ) * β + (c : ℝ) ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    have hsub :
        {ξ : ℝ | ¬ ∀ a b_coeff c : ℤ, a ≠ 0 →
          (a : ℝ) * ξ + (b_coeff : ℝ) * β + (c : ℝ) ≠ 0} ⊆
        ⋃ (a : ℤ) (b_coeff : ℤ) (c : ℤ),
          if a = 0 then (∅ : Set ℝ)
          else {(-(b_coeff : ℝ) * β - (c : ℝ)) / (a : ℝ)} := by
      intro ξ hξ
      push Not at hξ
      rcases hξ with ⟨a, b_coeff, c, ha, hzero⟩
      refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b_coeff, Set.mem_iUnion.mpr ⟨c, ?_⟩⟩⟩
      split_ifs with ha0
      · exact False.elim (ha ha0)
      · rw [Set.mem_singleton_iff]
        have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
        apply mul_left_cancel₀ haR
        calc (a : ℝ) * ξ
            = -(b_coeff : ℝ) * β - (c : ℝ) := by linarith
          _ = (a : ℝ) * ((-(b_coeff : ℝ) * β - (c : ℝ)) / (a : ℝ)) := by
              field_simp [haR]
    refine MeasureTheory.measure_mono_null hsub ?_
    refine MeasureTheory.measure_iUnion_null (fun a => ?_)
    refine MeasureTheory.measure_iUnion_null (fun b_coeff => ?_)
    refine MeasureTheory.measure_iUnion_null (fun c => ?_)
    split_ifs with ha
    · exact MeasureTheory.measure_empty
    · exact hsing _
  -- Part 2: Shell Borel-Cantelli bound on `max(|a|, |b_coeff|) = n`
  let shellSet : ℕ → Set ℝ := fun n =>
    if n = 0 then ∅
    else {ξ ∈ K | ∃ a b_coeff c : ℤ, a ≠ 0 ∧ max a.natAbs b_coeff.natAbs = n ∧
      |(a : ℝ) * ξ + (b_coeff : ℝ) * β + (c : ℝ)| ≤ (n : ℝ) ^ (-κ)}
  let B_const : ℝ := 60 * C₀ * (M : ℝ) * (2 : ℝ) ^ s
  have hexp_lt : 1 - κ * s < -1 := by
    have hmul : 2 < κ * s := (div_lt_iff₀ hs_pos).mp hκ
    linarith
  have hshell_meas : ∀ n : ℕ,
      μ (shellSet n) ≤ ENNReal.ofReal (B_const * (n : ℝ) ^ (1 - κ * s)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [shellSet, ↓reduceIte, MeasureTheory.measure_empty, zero_le]
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hshell_eq : shellSet n =
        {ξ ∈ K | ∃ a b_coeff c : ℤ, a ≠ 0 ∧ max a.natAbs b_coeff.natAbs = n ∧
          |(a : ℝ) * ξ + (b_coeff : ℝ) * β + (c : ℝ)| ≤ (n : ℝ) ^ (-κ)} := by
      dsimp [shellSet]
      split_ifs with h0
      · exact False.elim (hn0 h0)
      · rfl
    rw [hshell_eq]
    set P : Finset (ℤ × ℤ) :=
      ((Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
        (fun p : ℤ × ℤ => p.1 ≠ 0 ∧ max p.1.natAbs p.2.natAbs = n))
    have hP_card : P.card ≤ 12 * n := by
      have hsubP : P ⊆ (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
          (fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs = n) := by
        intro p hp
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, hp.2.2⟩
      exact le_trans (Finset.card_le_card hsubP) (card_shell_pairs_le n hn1)
    let pairSet : ℤ × ℤ → Set ℝ := fun p =>
      {ξ ∈ K | ∃ c : ℤ, |(p.1 : ℝ) * ξ + (p.2 : ℝ) * β + (c : ℝ)| ≤ (n : ℝ) ^ (-κ)}
    have hcov_shell :
        {ξ ∈ K | ∃ a b_coeff c : ℤ, a ≠ 0 ∧ max a.natAbs b_coeff.natAbs = n ∧
          |(a : ℝ) * ξ + (b_coeff : ℝ) * β + (c : ℝ)| ≤ (n : ℝ) ^ (-κ)} ⊆
        ⋃ p ∈ P, pairSet p := by
      rintro ξ ⟨hξK, a, b_coeff, c, ha, hmax, hle⟩
      have hp_mem : (a, b_coeff) ∈ P := by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        have ha_eq := Int.natAbs_eq a
        have hb_eq := Int.natAbs_eq b_coeff
        exact ⟨⟨by omega, by omega⟩, ha, hmax⟩
      exact Set.mem_biUnion hp_mem ⟨hξK, c, hle⟩
    have hpair_bound : ∀ p ∈ P,
        μ (pairSet p) ≤ ENNReal.ofReal (5 * C₀ * (M : ℝ) * (2 : ℝ) ^ s * (n : ℝ) ^ (-(κ * s))) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have ha_ne : p.1 ≠ 0 := hp.2.1
      have ha_pos_N : 1 ≤ p.1.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha_ne)
      have haR_pos : 0 < |(p.1 : ℝ)| := abs_pos.mpr (by exact_mod_cast ha_ne)
      obtain ⟨k, hk_lo, hk_hi⟩ := exists_pow_sandwiched hb2 ha_pos_N
      obtain ⟨S, hS_card, hS_cov⟩ := hcov k
      have hL_pos : 0 ≤ ((b : ℝ) ^ k)⁻¹ := by positivity
      have hL_le : ((b : ℝ) ^ k)⁻¹ ≤ 1 / |(p.1 : ℝ)| := by
        have hkR : |(p.1 : ℝ)| ≤ (b : ℝ) ^ k := by
          have habs : |(p.1 : ℝ)| = (p.1.natAbs : ℝ) := by simp
          rw [habs]
          exact_mod_cast hk_lo
        rw [← one_div]
        exact one_div_le_one_div_of_le haR_pos hkR
      have hn_rpow_le_one : (n : ℝ) ^ (-κ) ≤ 1 := by
        apply Real.rpow_le_one_of_one_le_of_nonpos
        · exact_mod_cast hn1
        · linarith
      set r : ℝ := (n : ℝ) ^ (-κ) / |(p.1 : ℝ)|
      have hr_nonneg : 0 ≤ r := by positivity
      let resIcc : ℤ → Set ℝ := fun c =>
        Set.Icc ((-(p.2 : ℝ) * β - (c : ℝ)) / (p.1 : ℝ) - r)
          ((-(p.2 : ℝ) * β - (c : ℝ)) / (p.1 : ℝ) + r)
      let cylC : ℝ → Finset ℤ := fun u =>
        Finset.Icc (⌊-(p.1 : ℝ) * u - (p.2 : ℝ) * β⌋ - 2)
          (⌊-(p.1 : ℝ) * u - (p.2 : ℝ) * β⌋ + 2)
      have hpair_sub : pairSet p ⊆ ⋃ u ∈ S, ⋃ c ∈ cylC u, resIcc c := by
        rintro ξ ⟨hξK, c, hle⟩
        have hξS := hS_cov hξK
        rw [Set.mem_iUnion₂] at hξS
        rcases hξS with ⟨u, huS, hξu⟩
        have hc_mem : c ∈ cylC u :=
          resonant_c_mem_Icc_of_cylinder ha_ne hL_pos hL_le hξu (le_trans hle hn_rpow_le_one)
        refine Set.mem_biUnion huS (Set.mem_biUnion hc_mem ?_)
        dsimp [resIcc, r]
        rw [Set.mem_Icc]
        have hdist : |ξ - (-(p.2 : ℝ) * β - (c : ℝ)) / (p.1 : ℝ)| ≤
            (n : ℝ) ^ (-κ) / |(p.1 : ℝ)| := by
          have haR_ne : (p.1 : ℝ) ≠ 0 := by exact_mod_cast ha_ne
          have hrew : ξ - (-(p.2 : ℝ) * β - (c : ℝ)) / (p.1 : ℝ) =
              ((p.1 : ℝ) * ξ + (p.2 : ℝ) * β + (c : ℝ)) / (p.1 : ℝ) := by
            field_simp [haR_ne]
            ring
          rw [hrew, abs_div]
          exact div_le_div_of_nonneg_right hle (le_of_lt haR_pos)
        have hd := abs_le.mp hdist
        exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
      have hres_meas : ∀ c : ℤ,
          μ (resIcc c) ≤ ENNReal.ofReal (C₀ * (2 * r) ^ s) := by
        intro c
        dsimp [resIcc]
        set x₀ : ℝ := (-(p.2 : ℝ) * β - (c : ℝ)) / (p.1 : ℝ)
        have h1 := hreg (x₀ - r) (x₀ + r) (by linarith)
        have hlen : (x₀ + r) - (x₀ - r) = 2 * r := by ring
        rwa [hlen] at h1
      have hcyl_card : ∀ u : ℝ, (cylC u).card = 5 := by
        intro u
        dsimp [cylC]
        rw [Int.card_Icc]
        omega
      calc μ (pairSet p)
          ≤ μ (⋃ u ∈ S, ⋃ c ∈ cylC u, resIcc c) := MeasureTheory.measure_mono hpair_sub
        _ ≤ ∑ u ∈ S, μ (⋃ c ∈ cylC u, resIcc c) := MeasureTheory.measure_biUnion_finset_le S _
        _ ≤ ∑ u ∈ S, ∑ c ∈ cylC u, μ (resIcc c) :=
            Finset.sum_le_sum (fun u _ => MeasureTheory.measure_biUnion_finset_le (cylC u) _)
        _ ≤ ∑ u ∈ S, ∑ _c ∈ cylC u, ENNReal.ofReal (C₀ * (2 * r) ^ s) :=
            Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun c _ => hres_meas c))
        _ = ENNReal.ofReal ((S.card : ℝ) * 5 * (C₀ * (2 * r) ^ s)) := by
            simp only [Finset.sum_const, hcyl_card, nsmul_eq_mul]
            rw [show (S.card : ENNReal) = ENNReal.ofReal (S.card : ℝ) by simp,
              show ((5 : ℕ) : ENNReal) = ENNReal.ofReal 5 by norm_num,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring
        _ ≤ ENNReal.ofReal (5 * C₀ * (M : ℝ) * (2 : ℝ) ^ s * (n : ℝ) ^ (-(κ * s))) := by
            apply ENNReal.ofReal_le_ofReal
            have hScard_R : (S.card : ℝ) ≤ ((M : ℝ) ^ k) := by exact_mod_cast hS_card
            have hMk_le : (M : ℝ) ^ k ≤ (M : ℝ) * |(p.1 : ℝ)| ^ s := by
              have hbk_lt : (b : ℝ) ^ k ≤ (b : ℝ) * |(p.1 : ℝ)| := by
                have habs : |(p.1 : ℝ)| = (p.1.natAbs : ℝ) := by simp
                rw [habs]
                exact_mod_cast (le_of_lt hk_hi)
              calc (M : ℝ) ^ k
                  = ((b : ℝ) ^ s) ^ k := by rw [hbs_eq_M]
                _ = ((b : ℝ) ^ k) ^ s := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hbR_pos),
                      mul_comm, Real.rpow_mul (le_of_lt hbR_pos), Real.rpow_natCast]
                _ ≤ ((b : ℝ) * |(p.1 : ℝ)|) ^ s :=
                    Real.rpow_le_rpow (by positivity) hbk_lt (le_of_lt hs_pos)
                _ = (b : ℝ) ^ s * |(p.1 : ℝ)| ^ s :=
                    Real.mul_rpow (le_of_lt hbR_pos) (le_of_lt haR_pos)
                _ = (M : ℝ) * |(p.1 : ℝ)| ^ s := by rw [hbs_eq_M]
            have h2r : (2 * r) ^ s = (2 : ℝ) ^ s * (n : ℝ) ^ (-(κ * s)) / |(p.1 : ℝ)| ^ s := by
              dsimp [r]
              rw [show (2 : ℝ) * ((n : ℝ) ^ (-κ) / |(p.1 : ℝ)|) =
                    (2 * (n : ℝ) ^ (-κ)) / |(p.1 : ℝ)| by ring]
              rw [Real.div_rpow (by positivity) (le_of_lt haR_pos),
                Real.mul_rpow (by norm_num) (by positivity),
                ← Real.rpow_mul (by positivity)]
              ring_nf
            have ha_s_ne : |(p.1 : ℝ)| ^ s ≠ 0 :=
              ne_of_gt (Real.rpow_pos_of_pos haR_pos s)
            calc (S.card : ℝ) * 5 * (C₀ * (2 * r) ^ s)
                ≤ ((M : ℝ) * |(p.1 : ℝ)| ^ s) * 5 * (C₀ * (2 * r) ^ s) := by
                  have h1 : (S.card : ℝ) ≤ (M : ℝ) * |(p.1 : ℝ)| ^ s := le_trans hScard_R hMk_le
                  have h2 : 0 ≤ 5 * (C₀ * (2 * r) ^ s) := by positivity
                  nlinarith
              _ = 5 * C₀ * (M : ℝ) * (2 : ℝ) ^ s * (n : ℝ) ^ (-(κ * s)) := by
                  rw [h2r]
                  field_simp [ha_s_ne]
    calc μ {ξ ∈ K | ∃ a b_coeff c : ℤ, a ≠ 0 ∧ max a.natAbs b_coeff.natAbs = n ∧
            |(a : ℝ) * ξ + (b_coeff : ℝ) * β + (c : ℝ)| ≤ (n : ℝ) ^ (-κ)}
        ≤ μ (⋃ p ∈ P, pairSet p) := MeasureTheory.measure_mono hcov_shell
      _ ≤ ∑ p ∈ P, μ (pairSet p) := MeasureTheory.measure_biUnion_finset_le P _
      _ ≤ ∑ _p ∈ P, ENNReal.ofReal (5 * C₀ * (M : ℝ) * (2 : ℝ) ^ s * (n : ℝ) ^ (-(κ * s))) :=
          Finset.sum_le_sum hpair_bound
      _ ≤ ENNReal.ofReal (B_const * (n : ℝ) ^ (1 - κ * s)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          rw [show (P.card : ENNReal) * ENNReal.ofReal _ =
                ENNReal.ofReal ((P.card : ℝ) *
                  (5 * C₀ * (M : ℝ) * (2 : ℝ) ^ s * (n : ℝ) ^ (-(κ * s)))) by
                rw [show (P.card : ENNReal) = ENNReal.ofReal (P.card : ℝ) by simp,
                  ← ENNReal.ofReal_mul (by positivity)]]
          apply ENNReal.ofReal_le_ofReal
          have hP_R : (P.card : ℝ) ≤ 12 * (n : ℝ) := by exact_mod_cast hP_card
          have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
          have hpow_comb : (n : ℝ) * (n : ℝ) ^ (-(κ * s)) = (n : ℝ) ^ (1 - κ * s) := by
            calc (n : ℝ) * (n : ℝ) ^ (-(κ * s))
                = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(κ * s)) := by rw [Real.rpow_one]
              _ = (n : ℝ) ^ ((1 : ℝ) + -(κ * s)) := (Real.rpow_add hnR_pos 1 (-(κ * s))).symm
              _ = (n : ℝ) ^ (1 - κ * s) := by ring_nf
          calc (P.card : ℝ) * (5 * C₀ * (M : ℝ) * (2 : ℝ) ^ s * (n : ℝ) ^ (-(κ * s)))
              ≤ (12 * (n : ℝ)) * (5 * C₀ * (M : ℝ) * (2 : ℝ) ^ s * (n : ℝ) ^ (-(κ * s))) := by
                have hpos : 0 ≤ 5 * C₀ * (M : ℝ) * (2 : ℝ) ^ s * (n : ℝ) ^ (-(κ * s)) := by
                  positivity
                nlinarith
            _ = (60 * C₀ * (M : ℝ) * (2 : ℝ) ^ s) * ((n : ℝ) * (n : ℝ) ^ (-(κ * s))) := by ring
            _ = B_const * (n : ℝ) ^ (1 - κ * s) := by rw [hpow_comb]
  -- Summability for `1 - κ * s < -1` (`κ > 2 / s`)
  have hsum_real : Summable (fun n : ℕ => B_const * (n : ℝ) ^ (1 - κ * s)) :=
    (Real.summable_nat_rpow.mpr hexp_lt).mul_left B_const
  have htsum_ne_top : (∑' n : ℕ, μ (shellSet n)) ≠ ⊤ := by
    have hle : (∑' n : ℕ, μ (shellSet n)) ≤
        ∑' n : ℕ, ENNReal.ofReal (B_const * (n : ℝ) ^ (1 - κ * s)) :=
      tsum_le_tsum hshell_meas
    have hfin :
        (∑' n : ℕ, ENNReal.ofReal (B_const * (n : ℝ) ^ (1 - κ * s))) =
          ENNReal.ofReal (∑' n : ℕ, B_const * (n : ℝ) ^ (1 - κ * s)) := by
      symm
      exact ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_real
    refine ne_top_of_le_ne_top ?_ hle
    rw [hfin]
    exact ENNReal.ofReal_ne_top
  have hae_bc := MeasureTheory.ae_eventually_notMem htsum_ne_top
  -- Part 3: Combine Borel-Cantelli tail with finite small-shell minimum
  filter_upwards [hae_nonzero, hae_bc] with ξ hnonzero hev hξK
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N₀, hN₀⟩
  let N₁ : ℕ := max N₀ 1
  let R_ξ : ℕ := ⌊(N₁ : ℝ) * (|ξ| + |β|)⌋.toNat + 2
  let F_ξ : Finset ((ℤ × ℤ) × ℤ) :=
    (((Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ) ×ˢ Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ)) ×ˢ
      Finset.Icc (-(R_ξ : ℤ)) (R_ξ : ℤ)).filter (fun t => t.1.1 ≠ 0))
  let valFn : ((ℤ × ℤ) × ℤ) → ℝ := fun t =>
    |(t.1.1 : ℝ) * ξ + (t.1.2 : ℝ) * β + (t.2 : ℝ)| /
      (maxCoeffHeight t.1.1 t.1.2 t.2 : ℝ) ^ (-κ)
  let V : Finset ℝ := insert (1 : ℝ) (F_ξ.image valFn)
  let c_ξ : ℝ := V.min' (Finset.insert_nonempty _ _)
  have hc_pos : 0 < c_ξ := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rw [Finset.mem_insert] at hy
    rcases hy with rfl | hyF
    · norm_num
    · rw [Finset.mem_image] at hyF
      rcases hyF with ⟨t, htF, rfl⟩
      rw [Finset.mem_filter] at htF
      have hne := hnonzero t.1.1 t.1.2 t.2 htF.2
      have hH_pos : (0 : ℝ) < (maxCoeffHeight t.1.1 t.1.2 t.2 : ℝ) := by
        exact_mod_cast (maxCoeffHeight_pos_of_ne_zero t.1.2 t.2 htF.2)
      exact div_pos (abs_pos.mpr hne) (Real.rpow_pos_of_pos hH_pos _)
  have hc_le_one : c_ξ ≤ 1 := Finset.min'_le V 1 (Finset.mem_insert_self _ _)
  refine ⟨c_ξ, hc_pos, ?_⟩
  intro a b_coeff c ha
  have hH_pos_N : 1 ≤ maxCoeffHeight a b_coeff c := maxCoeffHeight_pos_of_ne_zero b_coeff c ha
  have hH_pos_R : (0 : ℝ) < (maxCoeffHeight a b_coeff c : ℝ) := by exact_mod_cast hH_pos_N
  have hH_rpow_pos : 0 < (maxCoeffHeight a b_coeff c : ℝ) ^ (-κ) :=
    Real.rpow_pos_of_pos hH_pos_R _
  set n : ℕ := max a.natAbs b_coeff.natAbs
  have hn_pos : 1 ≤ n :=
    le_trans (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha)) (le_max_left _ _)
  by_cases hnN : N₀ ≤ n
  · -- Tail shell `n ≥ N₀`: `ξ ∉ shellSet n`
    have hnot : ξ ∉ shellSet n := hN₀ n hnN
    have hn_ne : n ≠ 0 := by omega
    have hgt : (n : ℝ) ^ (-κ) < |(a : ℝ) * ξ + (b_coeff : ℝ) * β + (c : ℝ)| := by
      by_contra hle_neg
      push Not at hle_neg
      apply hnot
      dsimp [shellSet]
      split_ifs with h0
      · exact False.elim (hn_ne h0)
      · exact ⟨hξK, a, b_coeff, c, ha, rfl, hle_neg⟩
    have hn_le_H : (n : ℝ) ≤ (maxCoeffHeight a b_coeff c : ℝ) := by
      unfold maxCoeffHeight
      exact_mod_cast (le_max_left n c.natAbs)
    have hH_le_n : (maxCoeffHeight a b_coeff c : ℝ) ^ (-κ) ≤ (n : ℝ) ^ (-κ) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn_pos) hn_le_H (by linarith)
    calc c_ξ * (maxCoeffHeight a b_coeff c : ℝ) ^ (-κ)
        ≤ 1 * (maxCoeffHeight a b_coeff c : ℝ) ^ (-κ) :=
          mul_le_mul_of_nonneg_right hc_le_one (le_of_lt hH_rpow_pos)
      _ ≤ (n : ℝ) ^ (-κ) := by simpa using hH_le_n
      _ ≤ |(a : ℝ) * ξ + (b_coeff : ℝ) * β + (c : ℝ)| := le_of_lt hgt
  · -- Small shell `n < N₀ ≤ N₁`
    have hn_le_N₁ : n ≤ N₁ := le_trans (le_of_lt (Nat.lt_of_not_ge hnN)) (le_max_left _ _)
    by_cases hcR : c.natAbs ≤ R_ξ
    · -- Finite box `((a, b_coeff), c) ∈ F_ξ`
      have ht_mem : ((a, b_coeff), c) ∈ F_ξ := by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product,
          Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
        dsimp only
        have ha_le : a.natAbs ≤ N₁ := le_trans (le_max_left _ _) hn_le_N₁
        have hb_le : b_coeff.natAbs ≤ N₁ := le_trans (le_max_right _ _) hn_le_N₁
        have ha_eq := Int.natAbs_eq a
        have hb_eq := Int.natAbs_eq b_coeff
        have hc_eq := Int.natAbs_eq c
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, ha⟩
      have hv_mem : valFn ((a, b_coeff), c) ∈ V :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem valFn ht_mem)
      have hc_le_v : c_ξ ≤ valFn ((a, b_coeff), c) := Finset.min'_le V _ hv_mem
      exact (le_div_iff₀ hH_rpow_pos).mp hc_le_v
    · -- Large `|c| > R_ξ`: reverse triangle inequality forces `|a * ξ + b_coeff * β + c| ≥ 1`
      have hc_gt : R_ξ < c.natAbs := Nat.lt_of_not_ge hcR
      have hN1_nonneg : 0 ≤ (N₁ : ℝ) * (|ξ| + |β|) := by positivity
      have hfl_nonneg : (0 : ℤ) ≤ ⌊(N₁ : ℝ) * (|ξ| + |β|)⌋ :=
        Int.floor_nonneg.mpr hN1_nonneg
      have hR_ge : (N₁ : ℝ) * (|ξ| + |β|) + 1 ≤ (R_ξ : ℝ) := by
        dsimp [R_ξ]
        push_cast
        have htoNat : ((⌊(N₁ : ℝ) * (|ξ| + |β|)⌋.toNat : ℕ) : ℝ) =
            (⌊(N₁ : ℝ) * (|ξ| + |β|)⌋ : ℝ) := by
          have hZ : ((⌊(N₁ : ℝ) * (|ξ| + |β|)⌋.toNat : ℕ) : ℤ) =
              ⌊(N₁ : ℝ) * (|ξ| + |β|)⌋ := Int.toNat_of_nonneg hfl_nonneg
          exact_mod_cast hZ
        rw [htoNat]
        have hlt_fl := Int.lt_floor_add_one ((N₁ : ℝ) * (|ξ| + |β|))
        linarith
      have hab_bound : |(a : ℝ) * ξ + (b_coeff : ℝ) * β| ≤ (N₁ : ℝ) * (|ξ| + |β|) := by
        have ha_le : |(a : ℝ)| ≤ (N₁ : ℝ) := by
          have : a.natAbs ≤ N₁ := le_trans (le_max_left _ _) hn_le_N₁
          have habs : |(a : ℝ)| = (a.natAbs : ℝ) := by simp
          rw [habs]; exact_mod_cast this
        have hb_le : |(b_coeff : ℝ)| ≤ (N₁ : ℝ) := by
          have : b_coeff.natAbs ≤ N₁ := le_trans (le_max_right _ _) hn_le_N₁
          have habs : |(b_coeff : ℝ)| = (b_coeff.natAbs : ℝ) := by simp
          rw [habs]; exact_mod_cast this
        calc |(a : ℝ) * ξ + (b_coeff : ℝ) * β|
            ≤ |(a : ℝ) * ξ| + |(b_coeff : ℝ) * β| := abs_add_le _ _
          _ = |(a : ℝ)| * |ξ| + |(b_coeff : ℝ)| * |β| := by rw [abs_mul, abs_mul]
          _ ≤ (N₁ : ℝ) * |ξ| + (N₁ : ℝ) * |β| :=
              add_le_add (mul_le_mul_of_nonneg_right ha_le (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hb_le (abs_nonneg _))
          _ = (N₁ : ℝ) * (|ξ| + |β|) := by ring
      have hc_abs : (R_ξ : ℝ) < |(c : ℝ)| := by
        have habs : |(c : ℝ)| = (c.natAbs : ℝ) := by simp
        rw [habs]
        exact_mod_cast hc_gt
      have hge_one : (1 : ℝ) ≤ |(a : ℝ) * ξ + (b_coeff : ℝ) * β + (c : ℝ)| := by
        set s_ab : ℝ := (a : ℝ) * ξ + (b_coeff : ℝ) * β
        have htri := abs_sub_abs_le_abs_sub (c : ℝ) (-s_ab)
        rw [abs_neg, sub_neg_eq_add] at htri
        have hcomm : (c : ℝ) + s_ab = s_ab + (c : ℝ) := add_comm _ _
        rw [hcomm] at htri
        have hab_s : |s_ab| ≤ (N₁ : ℝ) * (|ξ| + |β|) := hab_bound
        linarith
      have hH_le_one : (maxCoeffHeight a b_coeff c : ℝ) ^ (-κ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hH_pos_N) (by linarith)
      calc c_ξ * (maxCoeffHeight a b_coeff c : ℝ) ^ (-κ)
          ≤ 1 * 1 := mul_le_mul hc_le_one hH_le_one (le_of_lt hH_rpow_pos) (by norm_num)
        _ ≤ |(a : ℝ) * ξ + (b_coeff : ℝ) * β + (c : ℝ)| := by simpa using hge_one

/-- Concrete `β = Real.log 2` specialization for `1`-missing hexadecimal digit Cantor sets
(`b = 16, M = 15`): every exponent `κ ≥ 256 / 125 = 2.048` holds `μ`-almost everywhere. -/
theorem ae_missing_hex_cantor_log_two_linear_form_lower_bound
    (μ : MeasureTheory.Measure ℝ) (K : Set ℝ) {C₀ : ℝ} (hC₀ : 0 < C₀) {κ : ℝ}
    (hκ : (256 / 125 : ℝ) ≤ κ)
    (hcov : ∀ k : ℕ, ∃ S : Finset ℝ,
      S.card ≤ 15 ^ k ∧ K ⊆ ⋃ u ∈ S, Set.Icc u (u + ((16 : ℝ) ^ k)⁻¹))
    (hreg : ∀ x y : ℝ, x ≤ y →
      μ (Set.Icc x y) ≤ ENNReal.ofReal (C₀ * (y - x) ^ cantorRadixDim 16 15)) :
    ∀ᵐ ξ ∂μ, ξ ∈ K → ∃ c_ξ > 0, ∀ a b_coeff c : ℤ, a ≠ 0 →
      c_ξ * (maxCoeffHeight a b_coeff c : ℝ) ^ (-κ) ≤
        |(a : ℝ) * ξ + (b_coeff : ℝ) * Real.log 2 + (c : ℝ)| := by
  have hsharp := sharpThreshold_sixteen_fifteen_mem_Ioo.2
  exact ae_cantor_linear_form_lower_bound μ K (by decide) (by decide) hC₀ (Real.log 2)
    (lt_of_lt_of_le hsharp hκ) hcov hreg

/-- Concrete `β = Real.log 2` specialization for `{0, F}` supercritical hexadecimal Cantor sets
(`b = 16, M = 2`): every exponent `κ > 8` holds `μ`-almost everywhere. -/
theorem ae_zerof_hex_cantor_log_two_linear_form_lower_bound
    (μ : MeasureTheory.Measure ℝ) (K : Set ℝ) {C₀ : ℝ} (hC₀ : 0 < C₀) {κ : ℝ}
    (hκ : (8 : ℝ) < κ)
    (hcov : ∀ k : ℕ, ∃ S : Finset ℝ,
      S.card ≤ 2 ^ k ∧ K ⊆ ⋃ u ∈ S, Set.Icc u (u + ((16 : ℝ) ^ k)⁻¹))
    (hreg : ∀ x y : ℝ, x ≤ y →
      μ (Set.Icc x y) ≤ ENNReal.ofReal (C₀ * (y - x) ^ cantorRadixDim 16 2)) :
    ∀ᵐ ξ ∂μ, ξ ∈ K → ∃ c_ξ > 0, ∀ a b_coeff c : ℤ, a ≠ 0 →
      c_ξ * (maxCoeffHeight a b_coeff c : ℝ) ^ (-κ) ≤
        |(a : ℝ) * ξ + (b_coeff : ℝ) * Real.log 2 + (c : ℝ)| := by
  rw [← sharpThreshold_sixteen_two] at hκ
  exact ae_cantor_linear_form_lower_bound μ K (by decide) (by decide) hC₀ (Real.log 2)
    hκ hcov hreg

end PiDisjunctivity
