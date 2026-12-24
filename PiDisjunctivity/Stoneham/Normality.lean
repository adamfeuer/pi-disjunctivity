/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.Definitions
public import Mathlib.Analysis.Fourier.AddCircle
import PiDisjunctivity.Digits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Equidistribution mod 1, Weyl's criterion, and base-`b` normality

This module provides the foundational definitions and theorems for equidistribution modulo `1`,
Weyl's equidistribution criterion via Fourier density on `AddCircle (1 : ℝ)`, and normality in an
arbitrary base `b ≥ 2`, including its equivalence with uniform digit-block frequencies and the
implication from normality to `PiDisjunctivity.IsDisjunctive`.
-/

public section

namespace PiDisjunctivity.Stoneham

open scoped ComplexConjugate Real

/-! ### Exponential character and Fourier bridge -/

/-- The additive character `t ↦ exp (2 π i t)` on `ℝ`. -/
@[expose] noncomputable def eCircle (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

/-- Evaluation of Mathlib's `fourier` character on `AddCircle (1 : ℝ)` as a complex exponential. -/
theorem fourier_coe_eq_exp (k : ℤ) (t : ℝ) :
    fourier (T := (1 : ℝ)) k (t : AddCircle (1 : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) := by
  rw [fourier_coe_apply]
  simp only [Complex.ofReal_one, div_one]

/-- Bridge between Mathlib's `fourier` on `AddCircle (1 : ℝ)` and `eCircle`. -/
theorem fourier_coe_eq_eCircle (k : ℤ) (t : ℝ) :
    fourier (T := (1 : ℝ)) k (t : AddCircle (1 : ℝ)) = eCircle ((k : ℝ) * t) := by
  rw [fourier_coe_eq_exp, eCircle, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc]

/-- Negating the real argument of `eCircle` conjugates its value. -/
theorem eCircle_neg (t : ℝ) : eCircle (-t) = conj (eCircle t) := by
  rw [eCircle, eCircle, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg]
  ring

/-- `eCircle 0 = 1`. -/
theorem eCircle_zero : eCircle 0 = 1 := by
  simp [eCircle]

/-- Additivity of the exponential character `eCircle`. -/
theorem eCircle_add (x y : ℝ) : eCircle (x + y) = eCircle x * eCircle y := by
  rw [eCircle, eCircle, eCircle, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Subtraction formula for `eCircle` in terms of complex conjugation. -/
theorem eCircle_sub (x y : ℝ) : eCircle (x - y) = eCircle x * conj (eCircle y) := by
  rw [sub_eq_add_neg, eCircle_add, eCircle_neg]

/-- Every value of `eCircle` lies on the unit circle. -/
theorem norm_eCircle (t : ℝ) : ‖eCircle t‖ = 1 := by
  rw [eCircle]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- `eCircle` evaluates to `1` at every integer. -/
theorem eCircle_int (k : ℤ) : eCircle (k : ℝ) = 1 := by
  rw [eCircle]
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

/-- Integer periodicity of `eCircle`. -/
theorem eCircle_add_int (t : ℝ) (k : ℤ) : eCircle (t + (k : ℝ)) = eCircle t := by
  rw [eCircle_add, eCircle_int, mul_one]

/-- Natural-number scaling of the argument of `eCircle` corresponds to taking powers. -/
theorem eCircle_mul_nat (θ : ℝ) (n : ℕ) : eCircle (θ * (n : ℝ)) = (eCircle θ) ^ n := by
  induction n with
  | zero => simp [eCircle_zero]
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, eCircle_add, ih, pow_succ]

private lemma norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
      mul_one, sub_zero, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.one_im]
    have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        4 * Real.sin (θ / 2) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h2 := Real.cos_two_mul' (θ / 2)
        have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
        have hhalf : 2 * (θ / 2) = θ := by ring
        rw [hhalf] at h2
        linarith
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      have h := sq_le_sq.mpr hsin
      simpa only [sq_abs] using h
    rw [sq_abs]
    nlinarith
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

/-- Lipschitz perturbation bound for `eCircle`: `‖eCircle x - eCircle y‖ ≤ 2 π |x - y|`. -/
theorem norm_eCircle_sub_le (x y : ℝ) :
    ‖eCircle x - eCircle y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfact : eCircle x - eCircle y = eCircle y * (eCircle (x - y) - 1) := by
    rw [mul_sub, mul_one, ← eCircle_add, add_sub_cancel]
  rw [hfact, norm_mul, norm_eCircle, one_mul, eCircle]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((x - y : ℝ) : ℂ) =
      ((2 * Real.pi * (x - y) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  calc
    ‖Complex.exp (((2 * Real.pi * (x - y) : ℝ) : ℂ) * Complex.I) - 1‖
      ≤ |2 * Real.pi * (x - y)| := norm_exp_I_mul_sub_one_le _
    _ = 2 * Real.pi * |x - y| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-- Additive perturbation bound for `eCircle`: `‖eCircle (x + y) - eCircle x‖ ≤ 2 π |y|`. -/
theorem norm_eCircle_add_sub_le (x y : ℝ) :
    ‖eCircle (x + y) - eCircle x‖ ≤ 2 * Real.pi * |y| := by
  simpa only [add_sub_cancel_left] using norm_eCircle_sub_le (x + y) x

/-! ### Equidistribution modulo 1 and normality in base `b` -/

/-- A sequence `u : ℕ → ℝ` is equidistributed modulo `1` if for every subinterval `[a, b) ⊆ [0, 1]`
the asymptotic frequency of `Int.fract (u n) ∈ Set.Ico a b` equals `b - a`. -/
@[expose] def IsEquidistributedModOne (u : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico a b)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (b - a))

/-- A real number `x` is normal in base `b` if the orbit `n ↦ b ^ n * x` is equidistributed
modulo `1`. -/
@[expose] def IsNormalInBase (b : ℕ) (x : ℝ) : Prop :=
  IsEquidistributedModOne (fun n : ℕ => (b : ℝ) ^ n * x)

/-! ### Weyl's equidistribution criterion -/

private lemma addCircle_coe_fract (r : ℝ) :
    ((Int.fract r : ℝ) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ)) := by
  have h : r = Int.fract r + (⌊r⌋ : ℝ) := (Int.fract_add_floor r).symm
  conv_rhs => rw [h]
  rw [QuotientAddGroup.mk_add]
  have hz : (((⌊r⌋ : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    have h1 : (((⌊r⌋ : ℤ) : ℝ) : AddCircle (1 : ℝ)) = ⌊r⌋ • ((1 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, mul_one]
    rw [h1, AddCircle.coe_period, smul_zero]
  rw [hz, add_zero]

private lemma integral_fourier_eq_ite (h : ℤ) :
    ∫ t : AddCircle (1 : ℝ), fourier (T := (1 : ℝ)) h t ∂AddCircle.haarAddCircle =
      if h = 0 then (1 : ℂ) else 0 := by
  split_ifs with hh
  · subst hh
    simp only [fourier_zero, MeasureTheory.integral_const, MeasureTheory.probReal_univ,
      one_smul]
  · exact MeasureTheory.integral_eq_zero_of_add_right_eq_neg
      (μ := AddCircle.haarAddCircle) (fourier_add_half_inv_index hh zero_lt_one)

private lemma continuous_integrable_haar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : C(AddCircle (1 : ℝ), E)) :
    MeasureTheory.Integrable f AddCircle.haarAddCircle :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Under Weyl's exponential-sum hypothesis, Cesàro averages of every continuous complex-valued
function on `AddCircle (1 : ℝ)` converge to its Haar integral. -/
theorem tendsto_cesaro_continuous_complex_of_weyl (u : ℕ → ℝ)
    (hu : ∀ h : ℤ, h ≠ 0 →
      Filter.Tendsto
        (fun N : ℕ =>
          (∑ n ∈ Finset.range N,
            Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (u n : ℂ))) / (N : ℂ))
        Filter.atTop (nhds 0))
    (f : C(AddCircle (1 : ℝ), ℂ)) :
    Filter.Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.range N, f (u n : AddCircle (1 : ℝ))) / (N : ℂ))
      Filter.atTop (nhds (∫ t : AddCircle (1 : ℝ), f t ∂AddCircle.haarAddCircle)) := by
  let μ : MeasureTheory.Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
  let avg (g : C(AddCircle (1 : ℝ), ℂ)) (N : ℕ) : ℂ :=
    (∑ n ∈ Finset.range N, g (u n : AddCircle (1 : ℝ))) / (N : ℂ)
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))),
      Filter.Tendsto (avg g) Filter.atTop (nhds (∫ t, g t ∂μ)) := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨h, rfl⟩
      rw [integral_fourier_eq_ite]
      by_cases hh : h = 0
      · subst hh
        simp only [↓reduceIte]
        have hev : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℂ) = avg (fourier (T := (1 : ℝ)) 0) N := by
          filter_upwards [Filter.eventually_ge_atTop 1] with N hN
          have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp only [avg, fourier_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_one, div_self hN0]
        exact tendsto_const_nhds.congr' hev
      · simp only [hh, ↓reduceIte]
        have heq : avg (fourier (T := (1 : ℝ)) h) =
            fun N : ℕ => (∑ n ∈ Finset.range N,
              Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (u n : ℂ))) / (N : ℂ) := by
          ext N
          simp only [avg, fourier_coe_eq_exp]
        rw [heq]
        exact hu h hh
    · simp only [avg, ContinuousMap.zero_apply, Finset.sum_const_zero, zero_div,
        MeasureTheory.integral_zero]
      exact tendsto_const_nhds
    · intro g₁ g₂ _ _ hg₁ hg₂
      have havg : avg (g₁ + g₂) = fun N => avg g₁ N + avg g₂ N := by
        ext N
        simp only [avg, ContinuousMap.add_apply, Finset.sum_add_distrib, add_div]
      rw [havg, show (∫ t, (g₁ + g₂) t ∂μ) = (∫ t, g₁ t ∂μ) + (∫ t, g₂ t ∂μ) from
        MeasureTheory.integral_add (continuous_integrable_haar g₁) (continuous_integrable_haar g₂)]
      exact hg₁.add hg₂
    · intro c g₁ _ hg₁
      have havg : avg (c • g₁) = fun N => c * avg g₁ N := by
        ext N
        simp only [avg, ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
      rw [havg, show (∫ t, (c • g₁) t ∂μ) = c * (∫ t, g₁ t ∂μ) from by
        simp only [ContinuousMap.smul_apply, smul_eq_mul]
        exact MeasureTheory.integral_const_mul c (fun t => g₁ t)]
      exact hg₁.const_mul c
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmem : f ∈ (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]
    trivial
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp hmem (ε / 3) (by linarith)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hspan g hg) (ε / 3) (by linarith)
  refine ⟨max N₁ 1, fun N hN => ?_⟩
  have hNge1 : 1 ≤ N := (le_max_right N₁ 1).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfg_bound : ‖f - g‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hdist
  have hpt : ∀ t : AddCircle (1 : ℝ), ‖f t - g t‖ ≤ ‖f - g‖ := fun t =>
    ContinuousMap.norm_coe_le_norm (f - g) t
  have havg_diff : ‖avg f N - avg g N‖ ≤ ‖f - g‖ := by
    have hsub : avg f N - avg g N =
        (∑ n ∈ Finset.range N, (f (u n : AddCircle (1 : ℝ)) - g (u n : AddCircle (1 : ℝ)))) /
          (N : ℂ) := by
      simp only [avg, ← sub_div, ← Finset.sum_sub_distrib]
    rw [hsub, norm_div, Complex.norm_natCast]
    calc
      ‖∑ n ∈ Finset.range N, (f (u n : AddCircle (1 : ℝ)) - g (u n : AddCircle (1 : ℝ)))‖ /
          (N : ℝ)
        ≤ (∑ n ∈ Finset.range N, ‖f (u n : AddCircle (1 : ℝ)) - g (u n : AddCircle (1 : ℝ))‖) /
            (N : ℝ) := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ (∑ _n ∈ Finset.range N, ‖f - g‖) / (N : ℝ) := by
          gcongr with n _
          exact hpt _
      _ = ‖f - g‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hNpos.ne']
  have hint_diff : ‖(∫ t, g t ∂μ) - (∫ t, f t ∂μ)‖ ≤ ‖f - g‖ := by
    rw [norm_sub_rev,
      ← MeasureTheory.integral_sub (continuous_integrable_haar f) (continuous_integrable_haar g)]
    calc
      ‖∫ t, (f t - g t) ∂μ‖ ≤ ∫ t, ‖f t - g t‖ ∂μ :=
        MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _t, ‖f - g‖ ∂μ := by
        refine MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall hpt)
      _ = ‖f - g‖ := by
        simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul]
  have hmid : ‖avg g N - ∫ t, g t ∂μ‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hN₁ N ((le_max_left N₁ 1).trans hN)
  rw [dist_eq_norm]
  calc
    ‖avg f N - ∫ t, f t ∂μ‖
      = ‖(avg f N - avg g N) + (avg g N - ∫ t, g t ∂μ) + ((∫ t, g t ∂μ) - ∫ t, f t ∂μ)‖ := by
        ring_nf
    _ ≤ ‖avg f N - avg g N‖ + ‖avg g N - ∫ t, g t ∂μ‖ + ‖(∫ t, g t ∂μ) - ∫ t, f t ∂μ‖ := by
        exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Under Weyl's exponential-sum hypothesis, Cesàro averages of every continuous real-valued
function on `AddCircle (1 : ℝ)` converge to its integral over `[0, 1]`. -/
theorem tendsto_cesaro_continuous_real_of_weyl (u : ℕ → ℝ)
    (hu : ∀ h : ℤ, h ≠ 0 →
      Filter.Tendsto
        (fun N : ℕ =>
          (∑ n ∈ Finset.range N,
            Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (u n : ℂ))) / (N : ℂ))
        Filter.atTop (nhds 0))
    (f : C(AddCircle (1 : ℝ), ℝ)) :
    Filter.Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.range N, f (u n : AddCircle (1 : ℝ))) / (N : ℝ))
      Filter.atTop (nhds (∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ)))) := by
  let fc : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun t => (f t : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hC := tendsto_cesaro_continuous_complex_of_weyl u hu fc
  have hRe := (Complex.continuous_re.tendsto _).comp hC
  have hfun : (Complex.re ∘ fun N : ℕ =>
      (∑ n ∈ Finset.range N, fc (u n : AddCircle (1 : ℝ))) / (N : ℂ)) =
      fun N : ℕ => (∑ n ∈ Finset.range N, f (u n : AddCircle (1 : ℝ))) / (N : ℝ) := by
    ext N
    simp only [Function.comp_apply, fc, ContinuousMap.coe_mk]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  have hlim : Complex.re (∫ t : AddCircle (1 : ℝ), fc t ∂AddCircle.haarAddCircle) =
      ∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ)) := by
    have h1 : (∫ t : AddCircle (1 : ℝ), fc t ∂AddCircle.haarAddCircle) =
        ((∫ t : AddCircle (1 : ℝ), f t ∂AddCircle.haarAddCircle : ℝ) : ℂ) := by
      exact integral_ofReal (μ := AddCircle.haarAddCircle) (f := fun t => f t)
    rw [h1, Complex.ofReal_re, AddCircle.integral_haarAddCircle, inv_one, one_smul]
    simpa only [zero_add] using (AddCircle.intervalIntegral_preimage (1 : ℝ) 0 (fun t => f t)).symm
  rwa [hfun, hlim] at hRe

/-- Piecewise-linear trapezoid supported on `[c - δ, d + δ]` and equal to `1` on `[c, d]`. -/
private noncomputable def trapFun (c d δ : ℝ) (x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x - (c - δ)) / δ) (((d + δ) - x) / δ)))

private lemma trapFun_continuous (c d δ : ℝ) : Continuous (trapFun c d δ) := by
  unfold trapFun
  fun_prop

private lemma trapFun_nonneg (c d δ x : ℝ) : 0 ≤ trapFun c d δ x :=
  le_max_left _ _

private lemma trapFun_le_one (c d δ x : ℝ) : trapFun c d δ x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma trapFun_eq_zero_of_le (c d δ x : ℝ) (hδ : 0 < δ) (hx : x ≤ c - δ) :
    trapFun c d δ x = 0 := by
  unfold trapFun
  apply max_eq_left
  refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

private lemma trapFun_eq_zero_of_ge (c d δ x : ℝ) (hδ : 0 < δ) (hx : d + δ ≤ x) :
    trapFun c d δ x = 0 := by
  unfold trapFun
  apply max_eq_left
  refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

private lemma trapFun_eq_one_of_mem (c d δ x : ℝ) (hδ : 0 < δ) (hlo : c ≤ x) (hhi : x ≤ d) :
    trapFun c d δ x = 1 := by
  unfold trapFun
  have h1 : 1 ≤ (x - (c - δ)) / δ := (one_le_div hδ).mpr (by linarith)
  have h2 : 1 ≤ ((d + δ) - x) / δ := (one_le_div hδ).mpr (by linarith)
  rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

private lemma eventually_sub_lt_freq_of_continuous_cesaro (u : ℕ → ℝ)
    (hcont : ∀ f : C(AddCircle (1 : ℝ), ℝ),
      Filter.Tendsto
        (fun N : ℕ => (∑ n ∈ Finset.range N, f (u n : AddCircle (1 : ℝ))) / (N : ℝ))
        Filter.atTop (nhds (∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ)))))
    (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (b - a) - ε <
        (((Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico a b)).card : ℝ) /
          (N : ℝ) := by
  by_cases hsmall : b - a < ε
  · exact Filter.Eventually.of_forall fun N =>
      lt_of_lt_of_le (by linarith) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · have hlt : a < b := by linarith
    let δ : ℝ := min ((b - a) / 4) (ε / 4)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ1 : 2 * δ ≤ (b - a) / 2 := by
      have : δ ≤ (b - a) / 4 := min_le_left _ _
      linarith
    have hδ2 : 2 * δ ≤ ε / 2 := by
      have : δ ≤ ε / 4 := min_le_right _ _
      linarith
    let g : ℝ → ℝ := trapFun (a + δ) (b - δ) δ
    have hg0 : g 0 = 0 := trapFun_eq_zero_of_le (a + δ) (b - δ) δ 0 hδ (by linarith)
    have hg1 : g 1 = 0 := trapFun_eq_zero_of_ge (a + δ) (b - δ) δ 1 hδ (by linarith)
    let G : C(AddCircle (1 : ℝ), ℝ) :=
      ⟨AddCircle.liftIco (1 : ℝ) 0 g,
        AddCircle.liftIco_zero_continuous (by rw [hg0, hg1])
          (trapFun_continuous (a + δ) (b - δ) δ).continuousOn⟩
    have hG_eval : ∀ n : ℕ, G (u n : AddCircle (1 : ℝ)) = g (Int.fract (u n)) := by
      intro n
      change AddCircle.liftIco (1 : ℝ) 0 g (u n : AddCircle (1 : ℝ)) = g (Int.fract (u n))
      rw [← addCircle_coe_fract (u n)]
      exact AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hG_le_ind : ∀ n : ℕ,
        G (u n : AddCircle (1 : ℝ)) ≤ if Int.fract (u n) ∈ Set.Ico a b then (1 : ℝ) else 0 := by
      intro n
      rw [hG_eval n]
      split_ifs with hmem
      · exact trapFun_le_one _ _ _ _
      · simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at hmem
        dsimp only [g]
        rcases hmem with hlo | hhi
        · rw [trapFun_eq_zero_of_le (a + δ) (b - δ) δ _ hδ (by linarith)]
        · rw [trapFun_eq_zero_of_ge (a + δ) (b - δ) δ _ hδ (by linarith)]
    have hG_int_ge : (b - a) - 2 * δ ≤ ∫ x in (0 : ℝ)..1, G (x : AddCircle (1 : ℝ)) := by
      have hcongr : ∫ x in (0 : ℝ)..1, G (x : AddCircle (1 : ℝ)) = ∫ x in (0 : ℝ)..1, g x := by
        apply intervalIntegral.integral_congr_ae
        refine MeasureTheory.ae_of_all _ fun x hx => ?_
        rw [Set.uIoc_of_le zero_le_one] at hx
        by_cases hx1 : x = 1
        · subst hx1
          change AddCircle.liftIco (1 : ℝ) 0 g ((1 : ℝ) : AddCircle (1 : ℝ)) = g 1
          rw [AddCircle.coe_period, ← QuotientAddGroup.mk_zero,
            AddCircle.liftIco_zero_coe_apply ⟨le_rfl, zero_lt_one⟩, hg0, hg1]
        · change AddCircle.liftIco (1 : ℝ) 0 g (x : AddCircle (1 : ℝ)) = g x
          exact AddCircle.liftIco_zero_coe_apply ⟨hx.1.le, lt_of_le_of_ne hx.2 hx1⟩
      rw [hcongr]
      have hcontg := trapFun_continuous (a + δ) (b - δ) δ
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hcontg.intervalIntegrable (μ := MeasureTheory.volume) 0 (a + δ))
        (hcontg.intervalIntegrable (μ := MeasureTheory.volume) (a + δ) 1)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hcontg.intervalIntegrable (μ := MeasureTheory.volume) (a + δ) (b - δ))
        (hcontg.intervalIntegrable (μ := MeasureTheory.volume) (b - δ) 1)
      have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..(a + δ), g x :=
        intervalIntegral.integral_nonneg (by linarith) (fun x _ => trapFun_nonneg _ _ _ x)
      have hnn2 : 0 ≤ ∫ x in (b - δ)..1, g x :=
        intervalIntegral.integral_nonneg (by linarith) (fun x _ => trapFun_nonneg _ _ _ x)
      have hmid : ∫ x in (a + δ)..(b - δ), g x = (b - δ) - (a + δ) := by
        have heq : ∫ x in (a + δ)..(b - δ), g x = ∫ _x in (a + δ)..(b - δ), (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [Set.uIcc_of_le (by linarith)] at hx
          exact trapFun_eq_one_of_mem (a + δ) (b - δ) δ x hδ hx.1 hx.2
        rw [heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      linarith
    have hlim_gt : (b - a) - ε < ∫ x in (0 : ℝ)..1, G (x : AddCircle (1 : ℝ)) := by linarith
    have hev := (hcont G).eventually (Ioi_mem_nhds hlim_gt)
    filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hN hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_le : (∑ n ∈ Finset.range N, G (u n : AddCircle (1 : ℝ))) ≤
        (((Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico a b)).card : ℝ) := by
      calc
        ∑ n ∈ Finset.range N, G (u n : AddCircle (1 : ℝ))
          ≤ ∑ n ∈ Finset.range N, if Int.fract (u n) ∈ Set.Ico a b then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun n _ => hG_le_ind n
        _ = (((Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico a b)).card : ℝ) := by
            rw [Finset.sum_boole]
    exact lt_of_lt_of_le hN (div_le_div_of_nonneg_right hsum_le hNpos.le)

/-- **Weyl's equidistribution criterion** (two-sided `h ∈ ℤ \ {0}` form): if all nonzero Fourier
exponential sums of `u` have vanishing Cesàro averages, then `u` is equidistributed modulo `1`. -/
theorem isEquidistributed_of_weyl_criterion (u : ℕ → ℝ)
    (hu : ∀ h : ℤ, h ≠ 0 →
      Filter.Tendsto
        (fun N : ℕ =>
          (∑ n ∈ Finset.range N,
            Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (u n : ℂ))) / (N : ℂ))
        Filter.atTop (nhds 0)) :
    IsEquidistributedModOne u := by
  have hcont := tendsto_cesaro_continuous_real_of_weyl u hu
  intro a b ha hab hb
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlo := eventually_sub_lt_freq_of_continuous_cesaro u hcont a b ha hb ε hε
  have hleft := eventually_sub_lt_freq_of_continuous_cesaro u hcont 0 a le_rfl
    (hab.le.trans hb) (ε / 2) (by linarith)
  have hright := eventually_sub_lt_freq_of_continuous_cesaro u hcont b 1 (ha.trans hab.le)
    le_rfl (ε / 2) (by linarith)
  have hall : ∀ᶠ N : ℕ in Filter.atTop,
      dist
        ((((Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico a b)).card : ℝ) / (N : ℝ))
        (b - a) < ε := by
    filter_upwards [hlo, hleft, hright, Filter.eventually_ge_atTop 1] with N h1 h2 h3 hN1
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcard_sum :
        ((Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico 0 a)).card +
        ((Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico a b)).card +
        ((Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico b 1)).card = N := by
      have hdisj1 : Disjoint
          ((Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico 0 a))
          ((Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico a b)) := by
        rw [Finset.disjoint_filter]
        intro n _ hna hnab
        exact absurd hnab.1 (not_le_of_gt hna.2)
      have hunion1 :
          ((Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico 0 a)) ∪
          ((Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico a b)) =
          (Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico 0 b) := by
        ext n
        simp only [Finset.mem_union, Finset.mem_filter, Set.mem_Ico]
        constructor
        · rintro (⟨hn, h0, hlt⟩ | ⟨hn, hge, hlt⟩)
          · exact ⟨hn, h0, hlt.trans hab⟩
          · exact ⟨hn, ha.trans hge, hlt⟩
        · rintro ⟨hn, h0, hlt⟩
          by_cases hna : Int.fract (u n) < a
          · exact Or.inl ⟨hn, h0, hna⟩
          · exact Or.inr ⟨hn, le_of_not_gt hna, hlt⟩
      have hdisj2 : Disjoint
          ((Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico 0 b))
          ((Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico b 1)) := by
        rw [Finset.disjoint_filter]
        intro n _ hnb hnb1
        exact absurd hnb1.1 (not_le_of_gt hnb.2)
      have hunion2 :
          ((Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico 0 b)) ∪
          ((Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico b 1)) =
          Finset.range N := by
        ext n
        simp only [Finset.mem_union, Finset.mem_filter, Set.mem_Ico]
        constructor
        · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
        · intro hn
          by_cases hnb : Int.fract (u n) < b
          · exact Or.inl ⟨hn, Int.fract_nonneg _, hnb⟩
          · exact Or.inr ⟨hn, le_of_not_gt hnb, Int.fract_lt_one _⟩
      rw [← Finset.card_union_of_disjoint hdisj1, hunion1,
        ← Finset.card_union_of_disjoint hdisj2, hunion2, Finset.card_range]
    have hfreq_sum :
        (((Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico 0 a)).card : ℝ) / (N : ℝ) +
        (((Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico a b)).card : ℝ) / (N : ℝ) +
        (((Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico b 1)).card : ℝ) / (N : ℝ) =
        1 := by
      rw [← add_div, ← add_div]
      have hcast :
          (((Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico 0 a)).card : ℝ) +
          (((Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico a b)).card : ℝ) +
          (((Finset.range N).filter (fun n => Int.fract (u n) ∈ Set.Ico b 1)).card : ℝ) =
          (N : ℝ) := by
        exact_mod_cast hcard_sum
      rw [hcast, div_self hN0]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact Filter.eventually_atTop.mp hall

/-- **Weyl's equidistribution criterion** (one-sided positive-frequency `h : ℕ, 0 < h` form):
negative frequencies follow immediately by complex conjugation. -/
theorem isEquidistributed_of_weyl_criterion_pos (u : ℕ → ℝ)
    (hu : ∀ h : ℕ, 0 < h →
      Filter.Tendsto
        (fun N : ℕ =>
          (∑ n ∈ Finset.range N,
            Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (u n : ℂ))) / (N : ℂ))
        Filter.atTop (nhds 0)) :
    IsEquidistributedModOne u := by
  apply isEquidistributed_of_weyl_criterion u
  intro h hh
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · have hkpos : 0 < h.natAbs := Int.natAbs_pos.mpr hh
    have hcast : (h : ℂ) = -((h.natAbs : ℕ) : ℂ) := by
      have : h = -(h.natAbs : ℤ) := by omega
      exact_mod_cast this
    have hconj := (Complex.continuous_conj.tendsto 0).comp (hu h.natAbs hkpos)
    simp only [map_zero] at hconj
    refine hconj.congr fun N => ?_
    simp only [Function.comp_apply, map_div₀, map_sum, Complex.conj_natCast, hcast]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.conj_natCast]
    ring
  · let k : ℕ := h.natAbs
    have hkpos : 0 < k := Int.natAbs_pos.mpr hh
    have hcast : (h : ℂ) = (k : ℂ) := by
      have hInt : h = (k : ℤ) := by omega
      rw [hInt, Int.cast_natCast]
    simpa only [hcast] using hu k hkpos

/-! ### General-base digit blocks and cylinders -/

/-- Big-endian positional value of a base-`b` word of length `k`. -/
@[expose] def blockValueBase (b : ℕ) : (k : ℕ) → (Fin k → Fin b) → ℕ
  | 0, _ => 0
  | k + 1, s => b * blockValueBase b k (fun i => s i.castSucc) + (s (Fin.last k)).val

/-- The recursive value of a base-`b` word equals its big-endian positional sum. -/
theorem blockValueBase_eq_sum (b k : ℕ) (s : Fin k → Fin b) :
    blockValueBase b k s = ∑ i : Fin k, (s i).val * b ^ (k - 1 - i.val) := by
  induction k with
  | zero => simp [blockValueBase]
  | succ k ih =>
    rw [blockValueBase, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, mul_one]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hi : k - i.val = k - 1 - i.val + 1 := by
      have := i.isLt
      omega
    rw [hi, pow_succ]
    ac_rfl

/-- Every length-`k` base-`b` word has positional value strictly below `b ^ k`. -/
theorem blockValueBase_lt (b k : ℕ) (s : Fin k → Fin b) :
    blockValueBase b k s < b ^ k := by
  induction k with
  | zero => simp [blockValueBase]
  | succ k ih =>
    have hp := ih (fun i => s i.castSucc)
    have hd := (s (Fin.last k)).isLt
    rw [blockValueBase, pow_succ]
    nlinarith

/-- Every natural number below `b ^ k` is the positional value of a length-`k` base-`b` word. -/
theorem exists_blockValueBase_eq (b : ℕ) (hb : 0 < b) (k m : ℕ) (hm : m < b ^ k) :
    ∃ s : Fin k → Fin b, blockValueBase b k s = m := by
  induction k generalizing m with
  | zero =>
    have hm0 : m = 0 := by simpa using hm
    exact ⟨Fin.elim0, hm0.symm⟩
  | succ k ih =>
    have hq : m / b < b ^ k := by
      apply (Nat.div_lt_iff_lt_mul hb).2
      simpa only [pow_succ] using hm
    obtain ⟨s, hs⟩ := ih (m / b) hq
    let d : Fin b := ⟨m % b, Nat.mod_lt _ hb⟩
    refine ⟨Fin.snoc s d, ?_⟩
    rw [blockValueBase]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hs]
    exact Nat.div_add_mod m b

/-- A base-`b` word of fixed length `k` is uniquely determined by its positional value. -/
theorem blockValueBase_injective (b k : ℕ) :
    Function.Injective (blockValueBase b k) := by
  induction k with
  | zero =>
    intro s t _
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    intro s t h
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (s (Fin.last k)).isLt
    change b * blockValueBase b k (fun i => s i.castSucc) + (s (Fin.last k)).val =
      b * blockValueBase b k (fun i => t i.castSucc) + (t (Fin.last k)).val at h
    have hlast : (s (Fin.last k)).val = (t (Fin.last k)).val := by
      have hmod := congrArg (fun m : ℕ => m % b) h
      simpa only [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (s (Fin.last k)).isLt,
        Nat.mod_eq_of_lt (t (Fin.last k)).isLt] using hmod
    have hp : blockValueBase b k (fun i => s i.castSucc) =
        blockValueBase b k (fun i => t i.castSucc) := by
      have hdiv := congrArg (fun m : ℕ => m / b) h
      simpa only [Nat.mul_add_div hb, Nat.add_zero,
        Nat.div_eq_of_lt (s (Fin.last k)).isLt,
        Nat.div_eq_of_lt (t (Fin.last k)).isLt] using hdiv
    have hprefix := ih hp
    funext i
    exact Fin.lastCases (Fin.ext hlast) (fun j => congrFun hprefix j) i

private theorem baseDigit_fract_base (b : ℕ) (hb : 2 ≤ b) (x : ℝ) (hx : 0 ≤ x) (i : ℕ) :
    baseDigit b (Int.fract x) i = baseDigit b x i := by
  have hsplit : Int.fract x + (Nat.floor x : ℝ) = x := by
    rw [natCast_floor_eq_intCast_floor hx, Int.fract_add_floor]
  have hscaled : (b : ℝ) ^ (i + 1) * x =
      (b : ℝ) ^ (i + 1) * Int.fract x + ((b ^ (i + 1) * Nat.floor x : ℕ) : ℝ) := by
    calc
      _ = (b : ℝ) ^ (i + 1) * (Int.fract x + (Nat.floor x : ℝ)) := by rw [hsplit]
      _ = _ := by push_cast; ring
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  simp only [baseDigit]
  rw [hscaled, Nat.floor_add_natCast (mul_nonneg (pow_nonneg hbpos.le _) (Int.fract_nonneg x))]
  simp [Nat.add_mod, Nat.mul_mod, pow_succ]

/-- Shifting the base-`b` radix point and discarding the integer part shifts the digit sequence. -/
theorem baseDigit_fract_pow_base (b : ℕ) (hb : 2 ≤ b) (x : ℝ) (hx : 0 ≤ x) (n i : ℕ) :
    baseDigit b (Int.fract ((b : ℝ) ^ n * x)) i = baseDigit b x (n + i) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  rw [baseDigit_fract_base b hb _ (mul_nonneg (pow_nonneg hbpos.le _) hx)]
  simp only [baseDigit]
  rw [← mul_assoc, ← pow_add, show i + 1 + n = n + i + 1 by omega]

/-- For arbitrary base `b ≥ 2` and `x ≥ 0`, a digit block `s` occurs at position `n` if and only if
the shifted fractional part `Int.fract (b ^ n * x)` falls in the corresponding `b`-adic cylinder. -/
theorem block_iff_mem_interval_base (b : ℕ) (hb : 2 ≤ b) (x : ℝ) (hx : 0 ≤ x)
    (n k : ℕ) (s : Fin k → Fin b) :
    (∀ i : Fin k, baseDigit b x (n + i.val) = (s i).val) ↔
      Int.fract ((b : ℝ) ^ n * x) ∈
        Set.Ico ((blockValueBase b k s : ℝ) / (b : ℝ) ^ k)
          (((blockValueBase b k s : ℝ) + 1) / (b : ℝ) ^ k) := by
  let y := Int.fract ((b : ℝ) ^ n * x)
  have hy0 : 0 ≤ y := Int.fract_nonneg _
  have hy1 : y < 1 := Int.fract_lt_one _
  let d : Fin k → Fin b := fun i => ⟨baseDigit b y i.val, baseDigit_lt b hb y i.val⟩
  have hd : blockValueBase b k d = Nat.floor ((b : ℝ) ^ k * y) := by
    simpa only [blockValueBase_eq_sum, Nat.floor_eq_zero.mpr hy1,
      mul_zero, zero_add] using (floor_pow_eq_digits b hb y hy0 k).symm
  have hdigits : (∀ i : Fin k, baseDigit b x (n + i.val) = (s i).val) ↔ d = s := by
    constructor
    · intro h
      funext i
      apply Fin.ext
      exact (baseDigit_fract_pow_base b hb x hx n i.val).trans (h i)
    · intro h i
      calc
        baseDigit b x (n + i.val) = baseDigit b y i.val :=
          (baseDigit_fract_pow_base b hb x hx n i.val).symm
        _ = (s i).val := congrArg Fin.val (congrFun h i)
  rw [hdigits, ← (blockValueBase_injective b k).eq_iff, hd]
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hp : (0 : ℝ) < (b : ℝ) ^ k := pow_pos hbpos k
  change Nat.floor ((b : ℝ) ^ k * y) = blockValueBase b k s ↔
    y ∈ Set.Ico ((blockValueBase b k s : ℝ) / (b : ℝ) ^ k)
      (((blockValueBase b k s : ℝ) + 1) / (b : ℝ) ^ k)
  rw [Nat.floor_eq_iff (mul_nonneg hp.le hy0), Set.mem_Ico,
    div_le_iff₀ hp, lt_div_iff₀ hp, mul_comm y]

/-! ### Digit-block frequency characterization of normality and disjunctivity -/

/-- A nonnegative real number `x` is normal in base `b ≥ 2` if and only if every finite base-`b`
word of length `k` occurs in its expansion with asymptotic frequency `1 / b ^ k`. -/
theorem isNormalInBase_iff_digitBlockFreq (b : ℕ) (hb : 2 ≤ b) (x : ℝ) (hx : 0 ≤ x) :
    IsNormalInBase b x ↔
      ∀ (k : ℕ) (s : Fin k → Fin b),
        Filter.Tendsto
          (fun N : ℕ =>
            (((Finset.range N).filter
              (fun n => ∀ i : Fin k, baseDigit b x (n + i.val) = (s i).val)).card : ℝ) /
              (N : ℝ))
          Filter.atTop (nhds (1 / (b : ℝ) ^ k)) := by
  have hb0 : 0 < b := by omega
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb0
  constructor
  · intro hnorm k s
    have hp : (0 : ℝ) < (b : ℝ) ^ k := pow_pos hbpos k
    let m := blockValueBase b k s
    have hm : m < b ^ k := blockValueBase_lt b k s
    have hlo : 0 ≤ (m : ℝ) / (b : ℝ) ^ k := div_nonneg (Nat.cast_nonneg _) hp.le
    have hlt : (m : ℝ) / (b : ℝ) ^ k < ((m : ℝ) + 1) / (b : ℝ) ^ k := by
      rw [div_lt_div_iff_of_pos_right hp]
      linarith
    have hhi : ((m : ℝ) + 1) / (b : ℝ) ^ k ≤ 1 := by
      rw [div_le_one hp]
      exact_mod_cast Nat.succ_le_of_lt hm
    have hsub : ((m : ℝ) + 1) / (b : ℝ) ^ k - (m : ℝ) / (b : ℝ) ^ k = 1 / (b : ℝ) ^ k := by
      ring
    have htend := hnorm _ _ hlo hlt hhi
    rw [hsub] at htend
    refine htend.congr fun N => ?_
    congr 3
    ext n
    simp only [Finset.mem_filter, block_iff_mem_interval_base b hb x hx n k s, m]
  · intro hfreq α β hα hαβ hβ
    have hcell : ∀ (k m : ℕ), m < b ^ k →
        Filter.Tendsto
          (fun N : ℕ =>
            (((Finset.range N).filter
              (fun n => Nat.floor ((b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * x)) = m)).card : ℝ) /
              (N : ℝ))
          Filter.atTop (nhds (1 / (b : ℝ) ^ k)) := by
      intro k m hm
      obtain ⟨s, hs⟩ := exists_blockValueBase_eq b hb0 k m hm
      have hp : (0 : ℝ) < (b : ℝ) ^ k := pow_pos hbpos k
      refine (hfreq k s).congr fun N => ?_
      congr 3
      ext n
      simp only [Finset.mem_filter, block_iff_mem_interval_base b hb x hx n k s, hs, Set.mem_Ico]
      have hscaled : 0 ≤ (b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * x) :=
        mul_nonneg hp.le (Int.fract_nonneg _)
      rw [div_le_iff₀ hp, lt_div_iff₀ hp, mul_comm (Int.fract _), ← Nat.floor_eq_iff hscaled]
    have hblock_range : ∀ (k p q : ℕ), q ≤ b ^ k →
        Filter.Tendsto
          (fun N : ℕ =>
            (((Finset.range N).filter
              (fun n => Nat.floor ((b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * x)) ∈
                Finset.Ico p q)).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds (((Finset.Ico p q).card : ℝ) / (b : ℝ) ^ k)) := by
      intro k p q hq
      have hsum : Filter.Tendsto
          (fun N : ℕ => ∑ m ∈ Finset.Ico p q,
            (((Finset.range N).filter
              (fun n => Nat.floor ((b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * x)) = m)).card : ℝ) /
              (N : ℝ))
          Filter.atTop (nhds (∑ _m ∈ Finset.Ico p q, (1 / (b : ℝ) ^ k))) := by
        have haux : ∀ (S : Finset ℕ), (∀ m ∈ S, m < b ^ k) →
            Filter.Tendsto
              (fun N : ℕ => ∑ m ∈ S,
                (((Finset.range N).filter
                  (fun n => Nat.floor ((b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * x)) = m)).card : ℝ) /
                  (N : ℝ))
              Filter.atTop (nhds (∑ _m ∈ S, (1 / (b : ℝ) ^ k))) := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            intro _
            simp only [Finset.sum_empty]
            exact tendsto_const_nhds
          | insert a s ha ih =>
            intro hS
            simp only [Finset.sum_insert ha]
            exact (hcell k a (hS a (Finset.mem_insert_self a s))).add
              (ih fun m hm => hS m (Finset.mem_insert_of_mem hm))
        exact haux (Finset.Ico p q) fun m hm => lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hq
      have hlim : (∑ _m ∈ Finset.Ico p q, (1 / (b : ℝ) ^ k)) =
          ((Finset.Ico p q).card : ℝ) / (b : ℝ) ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [hlim] at hsum
      refine hsum.congr fun N => ?_
      rw [← Finset.sum_div]
      congr 1
      have hcard :
          ((Finset.range N).filter
            (fun n => Nat.floor ((b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * x)) ∈
              Finset.Ico p q)).card =
          ∑ m ∈ Finset.Ico p q,
            ((Finset.range N).filter
              (fun n => Nat.floor ((b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * x)) = m)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext n
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · rintro ⟨hn, hm⟩
            exact ⟨_, hm, hn, rfl⟩
          · rintro ⟨m, hm, hn, rfl⟩
            exact ⟨hn, hm⟩
        · intro m₁ _ m₂ _ hne
          simp only [Function.onFun, Finset.disjoint_filter]
          intro n _ h1 h2
          exact hne (h1.symm.trans h2)
      exact_mod_cast hcard.symm
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 / (b : ℝ) ^ k < ε / 2 := by
      have ht : Filter.Tendsto (fun k : ℕ => 2 / (b : ℝ) ^ k) Filter.atTop (nhds 0) := by
        simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hb1)).const_mul 2
      exact (ht.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2))).exists
    have hbk : (0 : ℝ) < (b : ℝ) ^ k := pow_pos hbpos k
    let p_in : ℕ := Nat.ceil (α * (b : ℝ) ^ k)
    let q_in : ℕ := Nat.floor (β * (b : ℝ) ^ k)
    let p_out : ℕ := Nat.floor (α * (b : ℝ) ^ k)
    let q_out : ℕ := Nat.ceil (β * (b : ℝ) ^ k)
    have hqin_le : q_in ≤ b ^ k := by
      have : β * (b : ℝ) ^ k ≤ ((b ^ k : ℕ) : ℝ) := by
        push_cast
        nlinarith
      exact Nat.floor_le_of_le this
    have hqout_le : q_out ≤ b ^ k := by
      apply Nat.ceil_le.mpr
      push_cast
      nlinarith
    have hin_sub : ∀ N : ℕ,
        ((Finset.range N).filter
          (fun n => Nat.floor ((b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * x)) ∈
            Finset.Ico p_in q_in)).card ≤
        ((Finset.range N).filter (fun n => Int.fract ((b : ℝ) ^ n * x) ∈ Set.Ico α β)).card := by
      intro N
      apply Finset.card_le_card
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico, Set.mem_Ico] at hn ⊢
      refine ⟨hn.1, ?_, ?_⟩
      · have h1 : α * (b : ℝ) ^ k ≤ (p_in : ℝ) := Nat.le_ceil _
        have h2 : (p_in : ℝ) ≤ (Nat.floor ((b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * x)) : ℝ) := by
          exact_mod_cast hn.2.1
        have h3 : (Nat.floor ((b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * x)) : ℝ) ≤
            (b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * x) :=
          Nat.floor_le (mul_nonneg hbk.le (Int.fract_nonneg _))
        nlinarith
      · have h1 : (Nat.floor ((b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * x)) : ℝ) + 1 ≤ (q_in : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hn.2.2
        have h2 : (q_in : ℝ) ≤ β * (b : ℝ) ^ k := Nat.floor_le (mul_nonneg (hα.trans hαβ.le) hbk.le)
        have h3 : (b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * x) <
            (Nat.floor ((b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * x)) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        nlinarith
    have hout_sub : ∀ N : ℕ,
        ((Finset.range N).filter (fun n => Int.fract ((b : ℝ) ^ n * x) ∈ Set.Ico α β)).card ≤
        ((Finset.range N).filter
          (fun n => Nat.floor ((b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * x)) ∈
            Finset.Ico p_out q_out)).card := by
      intro N
      apply Finset.card_le_card
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico, Set.mem_Ico] at hn ⊢
      refine ⟨hn.1, ?_, ?_⟩
      · apply Nat.floor_mono
        nlinarith [hn.2.1]
      · by_contra hge
        push Not at hge
        have h1 : β * (b : ℝ) ^ k ≤ (q_out : ℝ) := Nat.le_ceil _
        have h2 : (q_out : ℝ) ≤ (Nat.floor ((b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * x)) : ℝ) := by
          exact_mod_cast hge
        have h3 : (Nat.floor ((b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * x)) : ℝ) ≤
            (b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * x) :=
          Nat.floor_le (mul_nonneg hbk.le (Int.fract_nonneg _))
        nlinarith [hn.2.2]
    have hcard_in_ge : (β - α) - ε / 2 < ((Finset.Ico p_in q_in).card : ℝ) / (b : ℝ) ^ k := by
      have hp_lt : (p_in : ℝ) < α * (b : ℝ) ^ k + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hα hbk.le)
      have hq_gt : β * (b : ℝ) ^ k - 1 < (q_in : ℝ) := by
        linarith [Nat.lt_floor_add_one (β * (b : ℝ) ^ k)]
      by_cases hle : p_in ≤ q_in
      · rw [Nat.card_Ico, Nat.cast_sub hle]
        have hdiff : (β - α) * (b : ℝ) ^ k - 2 < (q_in : ℝ) - (p_in : ℝ) := by linarith
        have hdiv : ((β - α) * (b : ℝ) ^ k - 2) / (b : ℝ) ^ k <
            ((q_in : ℝ) - (p_in : ℝ)) / (b : ℝ) ^ k :=
          div_lt_div_of_pos_right hdiff hbk
        have hsimp : ((β - α) * (b : ℝ) ^ k - 2) / (b : ℝ) ^ k = (β - α) - 2 / (b : ℝ) ^ k := by
          field_simp
        linarith
      · have hgt : (q_in : ℝ) < (p_in : ℝ) := by exact_mod_cast (lt_of_not_ge hle)
        have hba : β - α < 2 / (b : ℝ) ^ k := by
          rw [lt_div_iff₀ hbk]
          linarith
        have hnn : (0 : ℝ) ≤ ((Finset.Ico p_in q_in).card : ℝ) / (b : ℝ) ^ k :=
          div_nonneg (Nat.cast_nonneg _) hbk.le
        linarith
    have hcard_out_le : ((Finset.Ico p_out q_out).card : ℝ) / (b : ℝ) ^ k < (β - α) + ε / 2 := by
      have hle : p_out ≤ q_out := by
        have h1 : (p_out : ℝ) ≤ α * (b : ℝ) ^ k := Nat.floor_le (mul_nonneg hα hbk.le)
        have h2 : β * (b : ℝ) ^ k ≤ (q_out : ℝ) := Nat.le_ceil _
        have : (p_out : ℝ) ≤ (q_out : ℝ) := by nlinarith
        exact_mod_cast this
      rw [Nat.card_Ico, Nat.cast_sub hle]
      have hp_gt : α * (b : ℝ) ^ k - 1 < (p_out : ℝ) := by
        linarith [Nat.lt_floor_add_one (α * (b : ℝ) ^ k)]
      have hq_lt : (q_out : ℝ) < β * (b : ℝ) ^ k + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (hα.trans hαβ.le) hbk.le)
      have hdiff : (q_out : ℝ) - (p_out : ℝ) < (β - α) * (b : ℝ) ^ k + 2 := by linarith
      have hdiv : ((q_out : ℝ) - (p_out : ℝ)) / (b : ℝ) ^ k <
          ((β - α) * (b : ℝ) ^ k + 2) / (b : ℝ) ^ k :=
        div_lt_div_of_pos_right hdiff hbk
      have hsimp : ((β - α) * (b : ℝ) ^ k + 2) / (b : ℝ) ^ k = (β - α) + 2 / (b : ℝ) ^ k := by
        field_simp
      linarith
    have hev_in := (hblock_range k p_in q_in hqin_le).eventually
      (Ioi_mem_nhds (by linarith : (β - α) - ε < ((Finset.Ico p_in q_in).card : ℝ) / (b : ℝ) ^ k))
    have hev_out := (hblock_range k p_out q_out hqout_le).eventually
      (Iio_mem_nhds (by linarith : ((Finset.Ico p_out q_out).card : ℝ) / (b : ℝ) ^ k < (β - α) + ε))
    have hall : ∀ᶠ N : ℕ in Filter.atTop,
        dist
          ((((Finset.range N).filter
            (fun n => Int.fract ((b : ℝ) ^ n * x) ∈ Set.Ico α β)).card : ℝ) / (N : ℝ))
          (β - α) < ε := by
      filter_upwards [hev_in, hev_out] with N h1 h2
      have hle1 :
          (((Finset.range N).filter
            (fun n => Nat.floor ((b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * x)) ∈
              Finset.Ico p_in q_in)).card : ℝ) / (N : ℝ) ≤
          (((Finset.range N).filter
            (fun n => Int.fract ((b : ℝ) ^ n * x) ∈ Set.Ico α β)).card : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (hin_sub N)) (Nat.cast_nonneg N)
      have hle2 :
          (((Finset.range N).filter
            (fun n => Int.fract ((b : ℝ) ^ n * x) ∈ Set.Ico α β)).card : ℝ) / (N : ℝ) ≤
          (((Finset.range N).filter
            (fun n => Nat.floor ((b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * x)) ∈
              Finset.Ico p_out q_out)).card : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (hout_sub N)) (Nat.cast_nonneg N)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact Filter.eventually_atTop.mp hall

/-- Every normal real number `x ≥ 0` in base `b ≥ 2` is disjunctive in base `b`. -/
theorem isDisjunctive_of_isNormalInBase (b : ℕ) (hb : 2 ≤ b) (x : ℝ) (hx : 0 ≤ x)
    (h : IsNormalInBase b x) : IsDisjunctive b x := by
  intro k s
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hfreq := (isNormalInBase_iff_digitBlockFreq b hb x hx).mp h k s
  have hpos : (0 : ℝ) < 1 / (b : ℝ) ^ k := div_pos zero_lt_one (pow_pos hbpos k)
  obtain ⟨N, hN⟩ := (hfreq.eventually (Ioi_mem_nhds hpos)).exists
  have hcard_pos :
      0 < ((Finset.range N).filter
        (fun n => ∀ i : Fin k, baseDigit b x (n + i.val) = (s i).val)).card := by
    by_contra hzero
    have h0 : ((Finset.range N).filter
        (fun n => ∀ i : Fin k, baseDigit b x (n + i.val) = (s i).val)).card = 0 := by omega
    rw [h0, Nat.cast_zero, zero_div] at hN
    exact lt_irrefl 0 hN
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hcard_pos
  exact ⟨n, (Finset.mem_filter.mp hn).2⟩

end PiDisjunctivity.Stoneham
