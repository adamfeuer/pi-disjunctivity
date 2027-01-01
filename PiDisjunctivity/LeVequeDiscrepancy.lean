/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import PiDisjunctivity.Conjectures
public import PiDisjunctivity.FiniteWordDiscrepancy

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# LeVeque `L²` discrepancy inequality and hexadecimal word-occurrence consumers

This module formalizes LeVeque's `L²` circle discrepancy inequality in both its untruncated infinite
series form and its explicit finite-`H` harmonic-cutoff form, together with its specialization to
finite hexadecimal word occurrences and the sharpness of the leading constant `6 / π²`:

1. **Normalized Weyl exponential means and half-open interval counts:**
   `finsetWeylMean`, `prefixWeylMean`, `finsetFractIcoCount`, and `prefixFractIcoCount` package the
   finite-sample exponential averages `|s|⁻¹ ∑_{t ∈ s} exp(2 π i h x_t)` and half-open fractional
   interval counts `#{t ∈ s : fract(x_t) ∈ [u, v)}` for arbitrary finite index sets `s : Finset ι`
   and initial prefixes `Finset.range P`.

2. **Exact untruncated and finite-`H` LeVeque `L²` discrepancy bounds:**
   Pairing the left-continuous and right-continuous centered sawtooth profiles
   `R_left(w) = |s|⁻¹ ∑_{t ∈ s} (fract(fract(x_t) - w) - 1/2)` and
   `R_right(w) = |s|⁻¹ ∑_{t ∈ s} (1/2 - fract(w - fract(x_t)))` yields an exact pointwise algebraic
   representation of the half-open `[u, v)` discrepancy for all `0 ≤ u < v ≤ 1`, one-sided
   slope-`-1` bounds, the cubic `L²` lower bound `|R_left(v) - R_left(u)|³ ≤ 12 ∫₀¹ R_left(w)² dw`,
   and the `B₂` Bernoulli Fourier series identity
   `2 π² ∫₀¹ R_left(w)² dw = ∑_{k ≥ 0} ‖finsetWeylMean s x (k + 1)‖² / (k + 1)²`
   (`finset_leveque_discrepancy_cubed_le_tsum`, `prefix_leveque_discrepancy_cubed_le_tsum`).
   Telescoping the harmonic tail `h > H` against `(h - 1/2)⁻¹ - (h + 1/2)⁻¹` yields the explicit
   finite-`H` bound (`finset_leveque_discrepancy_cubed_le`, `prefix_leveque_discrepancy_cubed_le`).

3. **Hexadecimal word-occurrence consumers and `6 / π²` constant sharpness:**
   Specializing to `x(t) = 16^t x` connects directly to `word_occurs_before_of_discrepancy`
   (`hexadecimalPrefixIcoCount_leveque_discrepancy_cubed_le`,
   `word_occurs_before_of_leveque_discrepancy`, `pi_word_occurs_before_of_leveque_discrepancy`,
   `piHexadecimalDisjunctivity_of_leveque_discrepancy`). Evaluating on the single-point sample
   `P = 1, x(0) = 0` via `∑_{k ≥ 0} (k + 1)⁻² = π² / 6` establishes that `6 / π²` cannot be
   replaced by any smaller constant (`leveque_constant_six_div_pi_sq_sharp`,
   `leveque_truncated_constant_six_div_pi_sq_sharp`).

`PiHexadecimalDisjunctivity` and the finite-`H` exponential-sum premises for `Real.pi` remain open.
-/

public section

namespace PiDisjunctivity

/-! ## Section 1: Weyl exponential means and half-open fractional interval counts -/

/-- Normalized finite-sample Weyl exponential mean of `x : ι → ℝ` at harmonic `h : ℕ`
over a finite index set `s : Finset ι`. -/
@[expose] noncomputable def finsetWeylMean {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h : ℕ) : ℂ :=
  (1 / (s.card : ℂ)) *
    ∑ t ∈ s, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x t : ℂ))

/-- Normalized finite-window Weyl exponential mean of `x : ℕ → ℝ` at harmonic `h : ℕ`
over the initial prefix `Finset.range P`. -/
@[expose] noncomputable def prefixWeylMean (x : ℕ → ℝ) (P h : ℕ) : ℂ :=
  (1 / (P : ℂ)) *
    ∑ t ∈ Finset.range P, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x t : ℂ))

/-- Number of indices `t ∈ s` whose fractional part `Int.fract (x t)` lies in `[u, v)`. -/
@[expose] noncomputable def finsetFractIcoCount {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (u v : ℝ) : ℕ := by
  classical
  exact (s.filter (fun t : ι => Int.fract (x t) ∈ Set.Ico u v)).card

/-- Number of indices `t < P` whose fractional part `Int.fract (x t)` lies in `[u, v)`. -/
@[expose] noncomputable def prefixFractIcoCount (x : ℕ → ℝ) (P : ℕ) (u v : ℝ) : ℕ := by
  classical
  exact ((Finset.range P).filter (fun t : ℕ => Int.fract (x t) ∈ Set.Ico u v)).card

/-- `prefixWeylMean` agrees with `finsetWeylMean` on `Finset.range P`. -/
theorem prefixWeylMean_eq_finsetWeylMean (x : ℕ → ℝ) (P h : ℕ) :
    prefixWeylMean x P h = finsetWeylMean (Finset.range P) x h := by
  simp only [prefixWeylMean, finsetWeylMean, Finset.card_range]

/-- `prefixFractIcoCount` agrees with `finsetFractIcoCount` on `Finset.range P`. -/
theorem prefixFractIcoCount_eq_finsetFractIcoCount (x : ℕ → ℝ) (P : ℕ) (u v : ℝ) :
    prefixFractIcoCount x P u v = finsetFractIcoCount (Finset.range P) x u v := rfl

/-- `hexadecimalPrefixIcoCount` is `prefixFractIcoCount` along the base-`16` orbit `16^t * x`. -/
theorem hexadecimalPrefixIcoCount_eq_prefixFractIcoCount (x : ℝ) (P : ℕ) (u v : ℝ) :
    hexadecimalPrefixIcoCount x P u v =
      prefixFractIcoCount (fun t : ℕ => (16 : ℝ) ^ t * x) P u v := rfl

private lemma norm_exp_two_pi_I_mul (h : ℕ) (z : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (z : ℂ))‖ = 1 := by
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (z : ℂ) =
        ((2 * Real.pi * (h : ℝ) * z : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Every normalized finite-sample Weyl exponential mean has norm at most `1`. -/
theorem norm_finsetWeylMean_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h : ℕ) :
    ‖finsetWeylMean s x h‖ ≤ 1 := by
  unfold finsetWeylMean
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs]
    simp
  · rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    rw [inv_mul_le_iff₀ hcard_pos, mul_one]
    calc
      ‖∑ t ∈ s, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x t : ℂ))‖ ≤
          ∑ t ∈ s, ‖Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x t : ℂ))‖ :=
        norm_sum_le s _
      _ = ∑ _t ∈ s, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun t _ => norm_exp_two_pi_I_mul h (x t)
      _ = (s.card : ℝ) := by simp

/-- Every normalized prefix Weyl exponential mean has norm at most `1`. -/
theorem norm_prefixWeylMean_le (x : ℕ → ℝ) (P h : ℕ) :
    ‖prefixWeylMean x P h‖ ≤ 1 := by
  rw [prefixWeylMean_eq_finsetWeylMean]
  exact norm_finsetWeylMean_le (Finset.range P) x h

/-! ## Section 2: Centered left/right sawtooth profiles and cubic `L²` lower bound -/

private noncomputable def sawtoothLeft {ι : Type*} (s : Finset ι) (x : ι → ℝ) (w : ℝ) : ℝ :=
  (1 / (s.card : ℝ)) * ∑ t ∈ s, (Int.fract (Int.fract (x t) - w) - 1 / 2)

private noncomputable def sawtoothRight {ι : Type*} (s : Finset ι) (x : ι → ℝ) (w : ℝ) : ℝ :=
  (1 / (s.card : ℝ)) * ∑ t ∈ s, (1 / 2 - Int.fract (w - Int.fract (x t)))

private lemma fract_sub_of_mem_Icc {y w : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    Int.fract (y - w) = y - w + if y < w then 1 else 0 := by
  split_ifs with hyw
  · have hfl : ⌊y - w⌋ = -1 := by
      rw [Int.floor_eq_iff]
      norm_num
      constructor <;> linarith
    rw [Int.fract, hfl]
    norm_num
  · have hfl : ⌊y - w⌋ = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      constructor <;> linarith
    rw [Int.fract, hfl]
    norm_num

private lemma sawtoothLeft_sub_eq_discrepancy {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x : ι → ℝ) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    sawtoothLeft s x v - sawtoothLeft s x u =
      (finsetFractIcoCount s x u v : ℝ) / (s.card : ℝ) - (v - u) := by
  classical
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  unfold sawtoothLeft finsetFractIcoCount
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hterm :
      ∀ t ∈ s,
        (Int.fract (Int.fract (x t) - v) - 1 / 2) - (Int.fract (Int.fract (x t) - u) - 1 / 2) =
          (if Int.fract (x t) ∈ Set.Ico u v then (1 : ℝ) else 0) - (v - u) := by
    intro t _
    have hy0 : 0 ≤ Int.fract (x t) := Int.fract_nonneg (x t)
    have hy1 : Int.fract (x t) < 1 := Int.fract_lt_one (x t)
    rw [fract_sub_of_mem_Icc hy0 hy1 (hu.trans huv.le) hv,
      fract_sub_of_mem_Icc hy0 hy1 hu (huv.le.trans hv)]
    by_cases h1 : Int.fract (x t) < u
    · have h2 : Int.fract (x t) < v := h1.trans huv
      have hnot : Int.fract (x t) ∉ Set.Ico u v := fun hmem => not_le_of_gt h1 hmem.1
      simp only [h1, h2, hnot, ↓reduceIte]
      ring
    · push Not at h1
      by_cases h2 : Int.fract (x t) < v
      · have hmem : Int.fract (x t) ∈ Set.Ico u v := ⟨h1, h2⟩
        have h1' : ¬ Int.fract (x t) < u := not_lt.mpr h1
        simp only [h1', h2, hmem, ↓reduceIte]
        ring
      · have hnot : Int.fract (x t) ∉ Set.Ico u v := fun hmem => h2 hmem.2
        have h1' : ¬ Int.fract (x t) < u := not_lt.mpr h1
        simp only [h1', h2, hnot, ↓reduceIte]
        ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcount :
      (∑ t ∈ s, if Int.fract (x t) ∈ Set.Ico u v then (1 : ℝ) else 0) =
        ((s.filter (fun t : ι => Int.fract (x t) ∈ Set.Ico u v)).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  rw [hcount]
  field_simp [hcard]

private lemma fract_add_le (z : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    Int.fract (z + δ) ≤ Int.fract z + δ := by
  have hfl : (⌊z⌋ : ℝ) ≤ (⌊z + δ⌋ : ℝ) := by
    exact_mod_cast Int.floor_mono (le_add_of_nonneg_right hδ)
  unfold Int.fract
  linarith

private lemma sawtoothRight_add_ge {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x : ι → ℝ) (w : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    sawtoothRight s x w - δ ≤ sawtoothRight s x (w + δ) := by
  have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  unfold sawtoothRight
  have hsum :
      ∑ t ∈ s, ((1 / 2 - Int.fract (w - Int.fract (x t))) - δ) ≤
        ∑ t ∈ s, (1 / 2 - Int.fract ((w + δ) - Int.fract (x t))) := by
    refine Finset.sum_le_sum fun t _ => ?_
    have h1 : w + δ - Int.fract (x t) = (w - Int.fract (x t)) + δ := by ring
    rw [h1]
    linarith [fract_add_le (w - Int.fract (x t)) hδ]
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (s.card : ℝ))
  have hconst :
      (1 / (s.card : ℝ)) * ∑ t ∈ s, ((1 / 2 - Int.fract (w - Int.fract (x t))) - δ) =
        (1 / (s.card : ℝ)) * (∑ t ∈ s, (1 / 2 - Int.fract (w - Int.fract (x t)))) - δ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
    congr 1
    field_simp [hpos.ne']
  linarith

private lemma sawtoothLeft_sub_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x : ι → ℝ) (w : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    sawtoothLeft s x (w - δ) ≤ sawtoothLeft s x w + δ := by
  have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  unfold sawtoothLeft
  have hsum :
      ∑ t ∈ s, (Int.fract (Int.fract (x t) - (w - δ)) - 1 / 2) ≤
        ∑ t ∈ s, ((Int.fract (Int.fract (x t) - w) - 1 / 2) + δ) := by
    refine Finset.sum_le_sum fun t _ => ?_
    have h1 : Int.fract (x t) - (w - δ) = (Int.fract (x t) - w) + δ := by ring
    rw [h1]
    linarith [fract_add_le (Int.fract (x t) - w) hδ]
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (s.card : ℝ))
  have hconst :
      (1 / (s.card : ℝ)) * ∑ t ∈ s, ((Int.fract (Int.fract (x t) - w) - 1 / 2) + δ) =
        (1 / (s.card : ℝ)) * (∑ t ∈ s, (Int.fract (Int.fract (x t) - w) - 1 / 2)) + δ := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
    congr 1
    field_simp [hpos.ne']
  linarith

private lemma sawtoothLeft_le_sawtoothRight {ι : Type*} (s : Finset ι) (x : ι → ℝ) (w : ℝ) :
    sawtoothLeft s x w ≤ sawtoothRight s x w := by
  unfold sawtoothLeft sawtoothRight
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
  by_cases hz : Int.fract (w - Int.fract (x t)) = 0
  · have hneg : Int.fract (Int.fract (x t) - w) = 0 := by
      have heq : Int.fract (x t) - w = -(w - Int.fract (x t)) := by ring
      rw [heq, Int.fract_neg_eq_zero]
      exact hz
    linarith
  · have heq : Int.fract (x t) - w = -(w - Int.fract (x t)) := by ring
    rw [heq, Int.fract_neg hz]
    linarith

private lemma abs_sawtoothLeft_le_half {ι : Type*} (s : Finset ι) (x : ι → ℝ) (w : ℝ) :
    |sawtoothLeft s x w| ≤ 1 / 2 := by
  unfold sawtoothLeft
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs]
    norm_num
  · have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (s.card : ℝ)), one_div,
      inv_mul_le_iff₀ hpos]
    calc
      |∑ t ∈ s, (Int.fract (Int.fract (x t) - w) - 1 / 2)| ≤
          ∑ t ∈ s, |Int.fract (Int.fract (x t) - w) - 1 / 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ s, (1 / 2 : ℝ) := by
        refine Finset.sum_le_sum fun t _ => abs_le.mpr ?_
        constructor <;>
          linarith [Int.fract_nonneg (Int.fract (x t) - w), Int.fract_lt_one (Int.fract (x t) - w)]
      _ = (s.card : ℝ) * (1 / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma abs_sawtoothRight_le_half {ι : Type*} (s : Finset ι) (x : ι → ℝ) (w : ℝ) :
    |sawtoothRight s x w| ≤ 1 / 2 := by
  unfold sawtoothRight
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs]
    norm_num
  · have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (s.card : ℝ)), one_div,
      inv_mul_le_iff₀ hpos]
    calc
      |∑ t ∈ s, (1 / 2 - Int.fract (w - Int.fract (x t)))| ≤
          ∑ t ∈ s, |1 / 2 - Int.fract (w - Int.fract (x t))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ s, (1 / 2 : ℝ) := by
        refine Finset.sum_le_sum fun t _ => abs_le.mpr ?_
        constructor <;>
          linarith [Int.fract_nonneg (w - Int.fract (x t)), Int.fract_lt_one (w - Int.fract (x t))]
      _ = (s.card : ℝ) * (1 / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma periodic_sawtoothLeft {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    Function.Periodic (sawtoothLeft s x) 1 := by
  intro w
  unfold sawtoothLeft
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 : Int.fract (x t) - (w + 1) = (Int.fract (x t) - w) + ((-1 : ℤ) : ℝ) := by
    norm_num
    ring
  rw [h1, Int.fract_add_intCast]

private lemma sawtoothLeft_ae_eq_sawtoothRight {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    sawtoothLeft s x =ᵐ[MeasureTheory.volume] sawtoothRight s x := by
  let E : Set ℝ := ⋃ t ∈ (s : Set ι), Set.range (fun k : ℤ => Int.fract (x t) + (k : ℝ))
  have hE_count : E.Countable :=
    s.finite_toSet.countable.biUnion fun _ _ => Set.countable_range _
  have hE_null : MeasureTheory.volume E = 0 := hE_count.measure_zero MeasureTheory.volume
  filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr hE_null] with w hw
  unfold sawtoothLeft sawtoothRight
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hnz : Int.fract (w - Int.fract (x t)) ≠ 0 := by
    intro hz
    apply hw
    refine Set.mem_biUnion (Finset.mem_coe.mpr ht) ⟨⌊w - Int.fract (x t)⌋, ?_⟩
    dsimp
    rw [Int.fract] at hz
    linarith
  have heq : Int.fract (x t) - w = -(w - Int.fract (x t)) := by ring
  rw [heq, Int.fract_neg hnz]
  ring

private lemma measurable_sawtoothLeft {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    Measurable (sawtoothLeft s x) := by
  unfold sawtoothLeft
  refine measurable_const.mul (Finset.measurable_sum s fun t _ => ?_)
  exact (measurable_fract.comp (measurable_const.sub measurable_id)).sub measurable_const

private lemma measurable_sawtoothRight {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    Measurable (sawtoothRight s x) := by
  unfold sawtoothRight
  refine measurable_const.mul (Finset.measurable_sum s fun t _ => ?_)
  exact measurable_const.sub (measurable_fract.comp (measurable_id.sub measurable_const))

private lemma intervalIntegrable_of_measurable_bound {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ w : ℝ, |f w| ≤ C) (a b : ℝ) :
    IntervalIntegrable f MeasureTheory.volume a b :=
  intervalIntegrable_const.mono_fun' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by simpa only [Real.norm_eq_abs] using hC w)

private lemma intervalIntegrable_sawtoothLeft_sq {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (a b : ℝ) :
    IntervalIntegrable (fun w : ℝ => sawtoothLeft s x w ^ 2) MeasureTheory.volume a b := by
  refine intervalIntegrable_of_measurable_bound ((measurable_sawtoothLeft s x).pow_const 2)
    (C := 1 / 4) (fun w => ?_) a b
  rw [abs_of_nonneg (sq_nonneg _)]
  have h := abs_sawtoothLeft_le_half s x w
  calc
    sawtoothLeft s x w ^ 2 = |sawtoothLeft s x w| ^ 2 := (sq_abs _).symm
    _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = 1 / 4 := by norm_num

private lemma intervalIntegrable_sawtoothRight_sq {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (a b : ℝ) :
    IntervalIntegrable (fun w : ℝ => sawtoothRight s x w ^ 2) MeasureTheory.volume a b := by
  refine intervalIntegrable_of_measurable_bound ((measurable_sawtoothRight s x).pow_const 2)
    (C := 1 / 4) (fun w => ?_) a b
  rw [abs_of_nonneg (sq_nonneg _)]
  have h := abs_sawtoothRight_le_half s x w
  calc
    sawtoothRight s x w ^ 2 = |sawtoothRight s x w| ^ 2 := (sq_abs _).symm
    _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = 1 / 4 := by norm_num

private lemma integral_sawtoothLeft_sq_right_spike {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x : ι → ℝ) (w₀ a : ℝ) (ha : 0 ≤ a) (hw₀ : a ≤ sawtoothLeft s x w₀) :
    a ^ 3 / 3 ≤ ∫ w in w₀..(w₀ + a), sawtoothLeft s x w ^ 2 := by
  have hcongr :
      (∫ w in w₀..(w₀ + a), sawtoothLeft s x w ^ 2) =
        ∫ w in w₀..(w₀ + a), sawtoothRight s x w ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [sawtoothLeft_ae_eq_sawtoothRight s x] with w hw _
    rw [hw]
  rw [hcongr]
  have hright₀ : a ≤ sawtoothRight s x w₀ := hw₀.trans (sawtoothLeft_le_sawtoothRight s x w₀)
  have hmono :
      (∫ w in w₀..(w₀ + a), (a - (w - w₀)) ^ 2) ≤
        ∫ w in w₀..(w₀ + a), sawtoothRight s x w ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (( Continuous.intervalIntegrable (by continuity) _ _))
      (intervalIntegrable_sawtoothRight_sq s x _ _) fun w hw => ?_
    have hδ : 0 ≤ w - w₀ := by linarith [hw.1]
    have hlin : a - (w - w₀) ≤ sawtoothRight s x w := by
      have hstep := sawtoothRight_add_ge s hs x w₀ hδ
      have heq : w₀ + (w - w₀) = w := by ring
      rw [heq] at hstep
      linarith
    exact pow_le_pow_left₀ (by linarith [hw.2]) hlin 2
  have heval : (∫ w in w₀..(w₀ + a), (a - (w - w₀)) ^ 2) = a ^ 3 / 3 := by
    let F : ℝ → ℝ := fun w => -((a - (w - w₀)) ^ 3) / 3
    have hderiv : ∀ w ∈ Set.uIcc w₀ (w₀ + a), HasDerivAt F ((a - (w - w₀)) ^ 2) w := by
      intro w _
      have hid : HasDerivAt (fun z : ℝ => z) 1 w := hasDerivAt_id w
      have hg : HasDerivAt (fun z : ℝ => a - (z - w₀)) (0 - (1 - 0)) w :=
        (hasDerivAt_const w a).sub (hid.sub (hasDerivAt_const w w₀))
      have hp := (hg.pow 3).neg.div_const 3
      have hd : -(((3 : ℕ) : ℝ) * (a - (w - w₀)) ^ (3 - 1) * (0 - (1 - 0))) / 3 =
          (a - (w - w₀)) ^ 2 := by
        push_cast
        ring
      rw [hd] at hp
      exact hp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by continuity) _ _)]
    dsimp [F]
    ring
  linarith

private lemma integral_sawtoothLeft_sq_left_spike {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x : ι → ℝ) (w₁ b : ℝ) (hb : 0 ≤ b) (hw₁ : sawtoothLeft s x w₁ ≤ -b) :
    b ^ 3 / 3 ≤ ∫ w in (w₁ - b)..w₁, sawtoothLeft s x w ^ 2 := by
  have hmono :
      (∫ w in (w₁ - b)..w₁, (b - (w₁ - w)) ^ 2) ≤
        ∫ w in (w₁ - b)..w₁, sawtoothLeft s x w ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (Continuous.intervalIntegrable (by continuity) _ _)
      (intervalIntegrable_sawtoothLeft_sq s x _ _) fun w hw => ?_
    have hδ : 0 ≤ w₁ - w := by linarith [hw.2]
    have hlin : sawtoothLeft s x w ≤ -b + (w₁ - w) := by
      have hstep := sawtoothLeft_sub_le s hs x w₁ hδ
      have heq : w₁ - (w₁ - w) = w := by ring
      rw [heq] at hstep
      linarith
    have hneg : b - (w₁ - w) ≤ -sawtoothLeft s x w := by linarith
    calc
      (b - (w₁ - w)) ^ 2 ≤ (-sawtoothLeft s x w) ^ 2 :=
        pow_le_pow_left₀ (by linarith [hw.1]) hneg 2
      _ = sawtoothLeft s x w ^ 2 := by ring
  have heval : (∫ w in (w₁ - b)..w₁, (b - (w₁ - w)) ^ 2) = b ^ 3 / 3 := by
    let F : ℝ → ℝ := fun w => (b - (w₁ - w)) ^ 3 / 3
    have hderiv : ∀ w ∈ Set.uIcc (w₁ - b) w₁, HasDerivAt F ((b - (w₁ - w)) ^ 2) w := by
      intro w _
      have hid : HasDerivAt (fun z : ℝ => z) 1 w := hasDerivAt_id w
      have hg : HasDerivAt (fun z : ℝ => b - (w₁ - z)) (0 - (0 - 1)) w :=
        (hasDerivAt_const w b).sub ((hasDerivAt_const w w₁).sub hid)
      have hp := (hg.pow 3).div_const 3
      have hd : (((3 : ℕ) : ℝ) * (b - (w₁ - w)) ^ (3 - 1) * (0 - (0 - 1))) / 3 =
          (b - (w₁ - w)) ^ 2 := by
        push_cast
        ring
      rw [hd] at hp
      exact hp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by continuity) _ _)]
    dsimp [F]
    ring
  linarith

private lemma spike_separation_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x : ι → ℝ)
    {w₀ w₁ a b : ℝ} (hlt : w₀ < w₁) (hw₀ : a ≤ sawtoothLeft s x w₀)
    (hw₁ : sawtoothLeft s x w₁ ≤ -b) :
    w₀ + a ≤ w₁ - b := by
  have hintL : IntervalIntegrable (sawtoothLeft s x) MeasureTheory.volume w₀ w₁ :=
    intervalIntegrable_of_measurable_bound (measurable_sawtoothLeft s x)
      (abs_sawtoothLeft_le_half s x) w₀ w₁
  have hintR : IntervalIntegrable (sawtoothRight s x) MeasureTheory.volume w₀ w₁ :=
    intervalIntegrable_of_measurable_bound (measurable_sawtoothRight s x)
      (abs_sawtoothRight_le_half s x) w₀ w₁
  have hzero : (∫ w in w₀..w₁, (sawtoothRight s x w - sawtoothLeft s x w)) = 0 := by
    have hcongr :
        (∫ w in w₀..w₁, (sawtoothRight s x w - sawtoothLeft s x w)) =
          ∫ _w in w₀..w₁, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [sawtoothLeft_ae_eq_sawtoothRight s x] with w hw _
      rw [hw, sub_self]
    rw [hcongr, intervalIntegral.integral_zero]
  have hright₀ : a ≤ sawtoothRight s x w₀ := hw₀.trans (sawtoothLeft_le_sawtoothRight s x w₀)
  let K : ℝ := (w₀ + a) - (w₁ - b)
  have hconst_le :
      (∫ _w in w₀..w₁, K) ≤ ∫ w in w₀..w₁, (sawtoothRight s x w - sawtoothLeft s x w) := by
    refine intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const
      (hintR.sub hintL) fun w hw => ?_
    have hR := sawtoothRight_add_ge s hs x w₀ (sub_nonneg.mpr hw.1)
    have hL := sawtoothLeft_sub_le s hs x w₁ (sub_nonneg.mpr hw.2)
    have heqR : w₀ + (w - w₀) = w := by ring
    have heqL : w₁ - (w₁ - w) = w := by ring
    rw [heqR] at hR
    rw [heqL] at hL
    dsimp [K]
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul, hzero] at hconst_le
  have hK : K ≤ 0 := nonpos_of_mul_nonpos_right hconst_le (sub_pos.mpr hlt)
  dsimp [K] at hK
  linarith

private lemma discrepancy_cubed_le_twelve_mul_integral_sawtoothLeft_sq {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (x : ι → ℝ) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    |sawtoothLeft s x v - sawtoothLeft s x u| ^ 3 ≤
      12 * ∫ w in (0 : ℝ)..1, sawtoothLeft s x w ^ 2 := by
  let ru : ℝ := sawtoothLeft s x u
  let rv : ℝ := sawtoothLeft s x v
  let a : ℝ := max 0 (max ru rv)
  let b : ℝ := max 0 (max (-ru) (-rv))
  have ha0 : 0 ≤ a := le_max_left 0 _
  have hb0 : 0 ≤ b := le_max_left 0 _
  have ha_half : a ≤ 1 / 2 := by
    refine max_le (by norm_num) (max_le ?_ ?_)
    · exact (le_abs_self _).trans (abs_sawtoothLeft_le_half s x u)
    · exact (le_abs_self _).trans (abs_sawtoothLeft_le_half s x v)
  have hb_half : b ≤ 1 / 2 := by
    refine max_le (by norm_num) (max_le ?_ ?_)
    · exact (neg_le_abs _).trans (abs_sawtoothLeft_le_half s x u)
    · exact (neg_le_abs _).trans (abs_sawtoothLeft_le_half s x v)
  have habs : |rv - ru| ≤ a + b := by
    have hru_a : ru ≤ a := (le_max_left ru rv).trans (le_max_right 0 _)
    have hrv_a : rv ≤ a := (le_max_right ru rv).trans (le_max_right 0 _)
    have hnru_b : -ru ≤ b := (le_max_left (-ru) (-rv)).trans (le_max_right 0 _)
    have hnrv_b : -rv ≤ b := (le_max_right (-ru) (-rv)).trans (le_max_right 0 _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcubic : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
    have hdiff : 4 * (a ^ 3 + b ^ 3) - (a + b) ^ 3 = 3 * (a + b) * (a - b) ^ 2 := by ring
    have hnn : 0 ≤ 3 * (a + b) * (a - b) ^ 2 := by positivity
    linarith
  have hper_sq : Function.Periodic (fun w : ℝ => sawtoothLeft s x w ^ 2) 1 := fun w => by
    dsimp
    rw [periodic_sawtoothLeft s x w]
  have hint_nonneg : ∀ c d : ℝ, c ≤ d → 0 ≤ ∫ w in c..d, sawtoothLeft s x w ^ 2 := fun c d hcd =>
    intervalIntegral.integral_nonneg hcd fun w _ => sq_nonneg _
  suffices hint : (a ^ 3 + b ^ 3) / 3 ≤ ∫ w in (0 : ℝ)..1, sawtoothLeft s x w ^ 2 by
    have hpow : |rv - ru| ^ 3 ≤ (a + b) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) habs 3
    linarith
  rcases ha0.eq_or_lt with ha_zero | ha_pos
  · rcases hb0.eq_or_lt with hb_zero | hb_pos
    · rw [← ha_zero, ← hb_zero]
      norm_num
      exact hint_nonneg 0 1 zero_le_one
    · have hmax_b : max (-ru) (-rv) = b := by
        have h : 0 < max 0 (max (-ru) (-rv)) := hb_pos
        rcases le_total (max (-ru) (-rv)) 0 with hle | hge
        · exfalso
          linarith [max_eq_left hle]
        · exact (max_eq_right hge).symm
      have hw₁_exists : ∃ w₁ : ℝ, sawtoothLeft s x w₁ ≤ -b := by
        rcases max_choice (-ru) (-rv) with hch | hch
        · exact ⟨u, by dsimp [ru] at hch hmax_b; linarith⟩
        · exact ⟨v, by dsimp [rv] at hch hmax_b; linarith⟩
      obtain ⟨w₁, hw₁⟩ := hw₁_exists
      have hshift :
          (∫ w in (0 : ℝ)..1, sawtoothLeft s x w ^ 2) =
            ∫ w in (w₁ - 1)..w₁, sawtoothLeft s x w ^ 2 := by
        have h1 := hper_sq.intervalIntegral_add_eq (w₁ - 1) 0
        have he1 : w₁ - 1 + 1 = w₁ := by ring
        have he0 : (0 : ℝ) + 1 = 1 := by ring
        rw [he1, he0] at h1
        exact h1.symm
      rw [← ha_zero, hshift,
        ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_sawtoothLeft_sq s x (w₁ - 1) (w₁ - b))
          (intervalIntegrable_sawtoothLeft_sq s x (w₁ - b) w₁)]
      have hrem : 0 ≤ ∫ w in (w₁ - 1)..(w₁ - b), sawtoothLeft s x w ^ 2 :=
        hint_nonneg (w₁ - 1) (w₁ - b) (by linarith)
      have hspike := integral_sawtoothLeft_sq_left_spike s hs x w₁ b hb0 hw₁
      linarith
  · rcases hb0.eq_or_lt with hb_zero | hb_pos
    · have hmax_a : max ru rv = a := by
        have h : 0 < max 0 (max ru rv) := ha_pos
        rcases le_total (max ru rv) 0 with hle | hge
        · exfalso
          linarith [max_eq_left hle]
        · exact (max_eq_right hge).symm
      have hw₀_exists : ∃ w₀ : ℝ, a ≤ sawtoothLeft s x w₀ := by
        rcases max_choice ru rv with hch | hch
        · exact ⟨u, by dsimp [ru] at hch hmax_a; linarith⟩
        · exact ⟨v, by dsimp [rv] at hch hmax_a; linarith⟩
      obtain ⟨w₀, hw₀⟩ := hw₀_exists
      have hshift :
          (∫ w in (0 : ℝ)..1, sawtoothLeft s x w ^ 2) =
            ∫ w in w₀..(w₀ + 1), sawtoothLeft s x w ^ 2 := by
        have h1 := hper_sq.intervalIntegral_add_eq w₀ 0
        have he0 : (0 : ℝ) + 1 = 1 := by ring
        rw [he0] at h1
        exact h1.symm
      rw [← hb_zero, hshift,
        ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_sawtoothLeft_sq s x w₀ (w₀ + a))
          (intervalIntegrable_sawtoothLeft_sq s x (w₀ + a) (w₀ + 1))]
      have hrem : 0 ≤ ∫ w in (w₀ + a)..(w₀ + 1), sawtoothLeft s x w ^ 2 :=
        hint_nonneg (w₀ + a) (w₀ + 1) (by linarith)
      have hspike := integral_sawtoothLeft_sq_right_spike s hs x w₀ a ha0 hw₀
      linarith
    · have hmax_a : max ru rv = a := by
        rcases le_total (max ru rv) 0 with hle | hge
        · exfalso
          linarith [max_eq_left hle]
        · exact (max_eq_right hge).symm
      have hmax_b : max (-ru) (-rv) = b := by
        rcases le_total (max (-ru) (-rv)) 0 with hle | hge
        · exfalso
          linarith [max_eq_left hle]
        · exact (max_eq_right hge).symm
      have hpair :
          ∃ w₀ w₁ : ℝ, w₀ < w₁ ∧ w₁ ≤ w₀ + 1 ∧
            a ≤ sawtoothLeft s x w₀ ∧ sawtoothLeft s x w₁ ≤ -b := by
        rcases max_choice ru rv with hch_a | hch_a
        · have hru_eq : ru = a := by linarith
          have hrv_eq : -rv = b := by
            rcases max_choice (-ru) (-rv) with hch_b | hch_b
            · exfalso
              linarith
            · linarith
          exact ⟨u, v, huv, by linarith, by dsimp [ru] at hru_eq; linarith,
            by dsimp [rv] at hrv_eq; linarith⟩
        · have hrv_eq : rv = a := by linarith
          have hru_eq : -ru = b := by
            rcases max_choice (-ru) (-rv) with hch_b | hch_b
            · linarith
            · exfalso
              linarith
          have hvu1 : v < u + 1 := by
            by_contra hge
            have heq_vu : v = u + 1 := by linarith
            have hper_uv : rv = ru := by
              dsimp [rv, ru]
              rw [heq_vu, periodic_sawtoothLeft s x u]
            linarith
          refine ⟨v, u + 1, hvu1, by linarith,
            by dsimp [rv] at hrv_eq; linarith, ?_⟩
          rw [periodic_sawtoothLeft s x u]
          dsimp [ru] at hru_eq
          linarith
      obtain ⟨w₀, w₁, hw₀₁, hw₁_top, hw₀, hw₁⟩ := hpair
      have hsep : w₀ + a ≤ w₁ - b := spike_separation_le s hs x hw₀₁ hw₀ hw₁
      have hshift :
          (∫ w in (0 : ℝ)..1, sawtoothLeft s x w ^ 2) =
            ∫ w in w₀..(w₀ + 1), sawtoothLeft s x w ^ 2 := by
        have h1 := hper_sq.intervalIntegral_add_eq w₀ 0
        have he0 : (0 : ℝ) + 1 = 1 := by ring
        rw [he0] at h1
        exact h1.symm
      rw [hshift,
        ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_sawtoothLeft_sq s x w₀ (w₀ + a))
          (intervalIntegrable_sawtoothLeft_sq s x (w₀ + a) (w₀ + 1)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_sawtoothLeft_sq s x (w₀ + a) (w₁ - b))
          (intervalIntegrable_sawtoothLeft_sq s x (w₁ - b) (w₀ + 1)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_sawtoothLeft_sq s x (w₁ - b) w₁)
          (intervalIntegrable_sawtoothLeft_sq s x w₁ (w₀ + 1))]
      have hspikeR := integral_sawtoothLeft_sq_right_spike s hs x w₀ a ha0 hw₀
      have hmid : 0 ≤ ∫ w in (w₀ + a)..(w₁ - b), sawtoothLeft s x w ^ 2 :=
        hint_nonneg (w₀ + a) (w₁ - b) hsep
      have hspikeL := integral_sawtoothLeft_sq_left_spike s hs x w₁ b hb0 hw₁
      have htail : 0 ≤ ∫ w in w₁..(w₀ + 1), sawtoothLeft s x w ^ 2 :=
        hint_nonneg w₁ (w₀ + 1) hw₁_top
      linarith

/-! ## Section 3: Pairwise sawtooth kernel integral and `B₂` Bernoulli Fourier identity -/

private lemma integral_linear_pair (c₁ c₂ p q : ℝ) :
    (∫ w in p..q, (c₁ - w) * (c₂ - w)) =
      (c₁ * c₂ * q - (c₁ + c₂) * q ^ 2 / 2 + q ^ 3 / 3) -
        (c₁ * c₂ * p - (c₁ + c₂) * p ^ 2 / 2 + p ^ 3 / 3) := by
  let F : ℝ → ℝ := fun w => c₁ * c₂ * w - (c₁ + c₂) * w ^ 2 / 2 + w ^ 3 / 3
  have hderiv : ∀ w ∈ Set.uIcc p q, HasDerivAt F ((c₁ - w) * (c₂ - w)) w := by
    intro w _
    have hid : HasDerivAt (fun z : ℝ => z) 1 w := hasDerivAt_id w
    have h1 := hid.const_mul (c₁ * c₂)
    have h2 := ((hid.pow 2).const_mul (c₁ + c₂)).div_const 2
    have h3 := (hid.pow 3).div_const 3
    have hp := (h1.sub h2).add h3
    have hd :
        c₁ * c₂ * 1 - (c₁ + c₂) * (((2 : ℕ) : ℝ) * w ^ (2 - 1) * 1) / 2 +
            (((3 : ℕ) : ℝ) * w ^ (3 - 1) * 1) / 3 =
          (c₁ - w) * (c₂ - w) := by
      push_cast
      ring
    rw [hd] at hp
    exact hp
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by continuity) _ _)

private lemma intervalIntegrable_sawtooth_pair (u v a b : ℝ) :
    IntervalIntegrable
      (fun w : ℝ => (Int.fract (u - w) - 1 / 2) * (Int.fract (v - w) - 1 / 2))
      MeasureTheory.volume a b := by
  have hm :
      Measurable (fun w : ℝ => (Int.fract (u - w) - 1 / 2) * (Int.fract (v - w) - 1 / 2)) :=
    ((measurable_fract.comp (measurable_const.sub measurable_id)).sub measurable_const).mul
      ((measurable_fract.comp (measurable_const.sub measurable_id)).sub measurable_const)
  refine intervalIntegrable_of_measurable_bound hm (C := 1) (fun w => ?_) a b
  rw [abs_mul]
  have h1 : |Int.fract (u - w) - 1 / 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.fract_nonneg (u - w), Int.fract_lt_one (u - w)]
  have h2 : |Int.fract (v - w) - 1 / 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.fract_nonneg (v - w), Int.fract_lt_one (v - w)]
  nlinarith [abs_nonneg (Int.fract (u - w) - 1 / 2), abs_nonneg (Int.fract (v - w) - 1 / 2)]

private lemma integral_sawtooth_pair_of_le {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v < 1) :
    (∫ w in (0 : ℝ)..1, (Int.fract (u - w) - 1 / 2) * (Int.fract (v - w) - 1 / 2)) =
      ((Int.fract (u - v) - 1 / 2) ^ 2 - 1 / 12) / 2 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sawtooth_pair u v 0 u)
      (intervalIntegrable_sawtooth_pair u v u 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sawtooth_pair u v u v)
      (intervalIntegrable_sawtooth_pair u v v 1)]
  have hI1 :
      (∫ w in (0 : ℝ)..u, (Int.fract (u - w) - 1 / 2) * (Int.fract (v - w) - 1 / 2)) =
        ∫ w in (0 : ℝ)..u, ((u - 1 / 2) - w) * ((v - 1 / 2) - w) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hu0 fun w hw => ?_
    rw [fract_sub_of_mem_Icc hu0 (huv.trans_lt hv1) hw.1.le (hw.2.le.trans (huv.trans hv1.le)),
      fract_sub_of_mem_Icc (hu0.trans huv) hv1 hw.1.le (hw.2.le.trans (huv.trans hv1.le))]
    have hnu : ¬ u < w := not_lt.mpr hw.2.le
    have hnv : ¬ v < w := not_lt.mpr (hw.2.le.trans huv)
    simp only [hnu, hnv, ↓reduceIte]
    ring
  have hI2 :
      (∫ w in u..v, (Int.fract (u - w) - 1 / 2) * (Int.fract (v - w) - 1 / 2)) =
        ∫ w in u..v, ((u + 1 / 2) - w) * ((v - 1 / 2) - w) := by
    refine intervalIntegral.integral_congr_Ioo_of_le huv fun w hw => ?_
    rw [fract_sub_of_mem_Icc hu0 (huv.trans_lt hv1) (hu0.trans hw.1.le) (hw.2.le.trans hv1.le),
      fract_sub_of_mem_Icc (hu0.trans huv) hv1 (hu0.trans hw.1.le) (hw.2.le.trans hv1.le)]
    have hnv : ¬ v < w := not_lt.mpr hw.2.le
    simp only [hw.1, hnv, ↓reduceIte]
    ring
  have hI3 :
      (∫ w in v..1, (Int.fract (u - w) - 1 / 2) * (Int.fract (v - w) - 1 / 2)) =
        ∫ w in v..1, ((u + 1 / 2) - w) * ((v + 1 / 2) - w) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hv1.le fun w hw => ?_
    rw [fract_sub_of_mem_Icc hu0 (huv.trans_lt hv1) ((hu0.trans huv).trans hw.1.le) hw.2.le,
      fract_sub_of_mem_Icc (hu0.trans huv) hv1 ((hu0.trans huv).trans hw.1.le) hw.2.le]
    have huw : u < w := huv.trans_lt hw.1
    simp only [huw, hw.1, ↓reduceIte]
    ring
  rw [hI1, hI2, hI3, integral_linear_pair, integral_linear_pair, integral_linear_pair]
  have hfract_sq : (Int.fract (u - v) - 1 / 2) ^ 2 = (v - u - 1 / 2) ^ 2 := by
    rw [fract_sub_of_mem_Icc hu0 (huv.trans_lt hv1) (hu0.trans huv) hv1.le]
    rcases huv.eq_or_lt with rfl | hlt
    · simp only [lt_irrefl, ↓reduceIte]
      ring
    · simp only [hlt, ↓reduceIte]
      ring
  rw [hfract_sq]
  ring

private lemma integral_sawtooth_pair {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hv0 : 0 ≤ v) (hv1 : v < 1) :
    (∫ w in (0 : ℝ)..1, (Int.fract (u - w) - 1 / 2) * (Int.fract (v - w) - 1 / 2)) =
      ((Int.fract (u - v) - 1 / 2) ^ 2 - 1 / 12) / 2 := by
  rcases le_total u v with huv | hvu
  · exact integral_sawtooth_pair_of_le hu0 huv hv1
  · have hcomm :
        (∫ w in (0 : ℝ)..1, (Int.fract (u - w) - 1 / 2) * (Int.fract (v - w) - 1 / 2)) =
          ∫ w in (0 : ℝ)..1, (Int.fract (v - w) - 1 / 2) * (Int.fract (u - w) - 1 / 2) := by
      refine intervalIntegral.integral_congr fun w _ => mul_comm _ _
    rw [hcomm, integral_sawtooth_pair_of_le hv0 hvu hu1]
    rcases hvu.eq_or_lt with rfl | hlt
    · rfl
    · have hnz : Int.fract (u - v) ≠ 0 := by
        have hfl : ⌊u - v⌋ = 0 := by
          rw [Int.floor_eq_iff]
          norm_num
          constructor <;> linarith
        unfold Int.fract
        rw [hfl]
        norm_num
        linarith
      have heq : v - u = -(u - v) := by ring
      rw [heq, Int.fract_neg hnz]
      ring

private lemma integral_finset_sum_apply {α : Type*} (t : Finset α) (f : α → ℝ → ℝ)
    {p q : ℝ} (hf : ∀ a ∈ t, IntervalIntegrable (f a) MeasureTheory.volume p q) :
    (∫ w in p..q, ∑ a ∈ t, f a w) = ∑ a ∈ t, ∫ w in p..q, f a w := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t' hat ih =>
    have hint_a : IntervalIntegrable (f a) MeasureTheory.volume p q :=
      hf a (Finset.mem_insert_self a t')
    have hint_rest :
        IntervalIntegrable (fun w : ℝ => ∑ b ∈ t', f b w) MeasureTheory.volume p q := by
      have hsum := IntervalIntegrable.sum t' (μ := MeasureTheory.volume) (a := p) (b := q)
        fun b hb => hf b (Finset.mem_insert_of_mem hb)
      convert hsum using 1
      ext w
      simp
    simp_rw [Finset.sum_insert hat]
    rw [intervalIntegral.integral_add hint_a hint_rest,
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

private lemma integral_sawtoothLeft_sq_eq {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    (∫ w in (0 : ℝ)..1, sawtoothLeft s x w ^ 2) =
      (1 / (2 * (s.card : ℝ) ^ 2)) *
        ∑ a ∈ s, ∑ b ∈ s, ((Int.fract (x a - x b) - 1 / 2) ^ 2 - 1 / 12) := by
  have hexpand :
      (fun w : ℝ => sawtoothLeft s x w ^ 2) =
        fun w : ℝ =>
          (1 / (s.card : ℝ)) ^ 2 *
            ∑ a ∈ s, ∑ b ∈ s,
              (Int.fract (Int.fract (x a) - w) - 1 / 2) *
                (Int.fract (Int.fract (x b) - w) - 1 / 2) := by
    ext w
    unfold sawtoothLeft
    rw [mul_pow, sq (∑ t ∈ s, _), Finset.sum_mul_sum]
  have hint_outer :
      ∀ a ∈ s,
        IntervalIntegrable
          (fun w : ℝ =>
            ∑ b ∈ s,
              (Int.fract (Int.fract (x a) - w) - 1 / 2) *
                (Int.fract (Int.fract (x b) - w) - 1 / 2))
          MeasureTheory.volume 0 1 := by
    intro a _
    have hsum := IntervalIntegrable.sum s (μ := MeasureTheory.volume) (a := 0) (b := 1) fun b _ =>
      intervalIntegrable_sawtooth_pair (Int.fract (x a)) (Int.fract (x b)) 0 1
    convert hsum using 1
    ext w
    simp
  rw [hexpand, intervalIntegral.integral_const_mul, integral_finset_sum_apply s _ hint_outer]
  have hinner :
      ∀ a ∈ s,
        (∫ w in (0 : ℝ)..1,
          ∑ b ∈ s,
            (Int.fract (Int.fract (x a) - w) - 1 / 2) *
              (Int.fract (Int.fract (x b) - w) - 1 / 2)) =
          ∑ b ∈ s, ((Int.fract (x a - x b) - 1 / 2) ^ 2 - 1 / 12) / 2 := by
    intro a _
    rw [integral_finset_sum_apply s _ fun b _ =>
      intervalIntegrable_sawtooth_pair (Int.fract (x a)) (Int.fract (x b)) 0 1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_sawtooth_pair (Int.fract_nonneg _) (Int.fract_lt_one _)
      (Int.fract_nonneg _) (Int.fract_lt_one _)]
    have hdiff :
        x a - x b = (Int.fract (x a) - Int.fract (x b)) + ((⌊x a⌋ - ⌊x b⌋ : ℤ) : ℝ) := by
      have ha := Int.fract_add_floor (x a)
      have hb := Int.fract_add_floor (x b)
      push_cast
      linarith
    rw [hdiff, Int.fract_add_intCast]
  rw [Finset.sum_congr rfl hinner]
  have hpull :
      (∑ a ∈ s, ∑ b ∈ s, ((Int.fract (x a - x b) - 1 / 2) ^ 2 - 1 / 12) / 2) =
        (1 / 2) * ∑ a ∈ s, ∑ b ∈ s, ((Int.fract (x a - x b) - 1 / 2) ^ 2 - 1 / 12) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hpull]
  ring

private lemma hasSum_cos_div_sq_fract (z : ℝ) :
    HasSum
      (fun k : ℕ =>
        Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * z) / ((k + 1 : ℕ) : ℝ) ^ 2)
      (Real.pi ^ 2 * ((Int.fract z - 1 / 2) ^ 2 - 1 / 12)) := by
  have hf_mem : Int.fract z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg z, (Int.fract_lt_one z).le⟩
  have hraw := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hf_mem
  have hshift := (hasSum_nat_add_iff' 1).mpr hraw
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, zero_mul, sub_zero] at hshift
  have hval :
      (-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / (2 * 1).factorial *
          (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval (Int.fract z) =
        Real.pi ^ 2 * ((Int.fract z - 1 / 2) ^ 2 - 1 / 12) := by
    have hb :
        (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval (Int.fract z) =
          bernoulliFun 2 (Int.fract z) := rfl
    simp only [Nat.reduceMul, hb, bernoulliFun_two, Nat.factorial]
    ring
  rw [hval] at hshift
  refine hshift.congr_fun fun k => ?_
  have hper :
      Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * z) =
        Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Int.fract z) := by
    have hz : z = Int.fract z + (⌊z⌋ : ℝ) := (Int.fract_add_floor z).symm
    have harg :
        2 * Real.pi * ((k + 1 : ℕ) : ℝ) * z =
          2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Int.fract z +
            ((((k + 1 : ℕ) : ℤ) * ⌊z⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
      conv_lhs => rw [hz]
      push_cast
      ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  rw [hper]
  ring

private lemma norm_finsetWeylMean_sq_eq {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h : ℕ) :
    ‖finsetWeylMean s x h‖ ^ 2 =
      (1 / (s.card : ℝ) ^ 2) *
        ∑ a ∈ s, ∑ b ∈ s, Real.cos (2 * Real.pi * (h : ℝ) * (x a - x b)) := by
  unfold finsetWeylMean
  rw [norm_mul, mul_pow, one_div, norm_inv, Complex.norm_natCast]
  have hcard : ((s.card : ℝ)⁻¹) ^ 2 = 1 / (s.card : ℝ) ^ 2 := by ring
  rw [hcard]
  congr 1
  have hexp :
      ∀ t : ι,
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x t : ℂ)) =
          Complex.cos ((2 * Real.pi * (h : ℝ) * x t : ℝ) : ℂ) +
            Complex.sin ((2 * Real.pi * (h : ℝ) * x t : ℝ) : ℂ) * Complex.I := by
    intro t
    have harg :
        2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (x t : ℂ) =
          ((2 * Real.pi * (h : ℝ) * x t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I]
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre :
      (∑ t ∈ s, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x t : ℂ))).re =
        ∑ t ∈ s, Real.cos (2 * Real.pi * (h : ℝ) * x t) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hexp t]
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
  have him :
      (∑ t ∈ s, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x t : ℂ))).im =
        ∑ t ∈ s, Real.sin (2 * Real.pi * (h : ℝ) * x t) := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hexp t]
    simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
      Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add]
  rw [hre, him, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hcos := (Real.cos_sub (2 * Real.pi * (h : ℝ) * x a) (2 * Real.pi * (h : ℝ) * x b)).symm
  have hsub :
      2 * Real.pi * (h : ℝ) * x a - 2 * Real.pi * (h : ℝ) * x b =
        2 * Real.pi * (h : ℝ) * (x a - x b) := by ring
  rw [hsub] at hcos
  exact hcos

private lemma hasSum_finset_sum {α : Type*} (t : Finset α)
    {g : α → ℕ → ℝ} {c : α → ℝ} (hg : ∀ a ∈ t, HasSum (g a) (c a)) :
    HasSum (fun k : ℕ => ∑ a ∈ t, g a k) (∑ a ∈ t, c a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t' hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hg a (Finset.mem_insert_self a t')).add
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private lemma hasSum_norm_finsetWeylMean_sq_div_sq {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    HasSum
      (fun k : ℕ => ‖finsetWeylMean s x (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2)
      (2 * Real.pi ^ 2 * ∫ w in (0 : ℝ)..1, sawtoothLeft s x w ^ 2) := by
  have hdouble :
      HasSum
        (fun k : ℕ =>
          ∑ a ∈ s, ∑ b ∈ s,
            Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (x a - x b)) /
              ((k + 1 : ℕ) : ℝ) ^ 2)
        (∑ a ∈ s, ∑ b ∈ s,
          Real.pi ^ 2 * ((Int.fract (x a - x b) - 1 / 2) ^ 2 - 1 / 12)) :=
    hasSum_finset_sum s fun a _ =>
      hasSum_finset_sum s fun b _ => hasSum_cos_div_sq_fract (x a - x b)
  have hscaled := hdouble.mul_left (1 / (s.card : ℝ) ^ 2)
  have hfun :
      (fun k : ℕ =>
          (1 / (s.card : ℝ) ^ 2) *
            ∑ a ∈ s, ∑ b ∈ s,
              Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (x a - x b)) /
                ((k + 1 : ℕ) : ℝ) ^ 2) =
        fun k : ℕ => ‖finsetWeylMean s x (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    ext k
    rw [norm_finsetWeylMean_sq_eq, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun a _ => (Finset.sum_div s _ _).symm
  have htarget :
      (1 / (s.card : ℝ) ^ 2) *
          (∑ a ∈ s, ∑ b ∈ s,
            Real.pi ^ 2 * ((Int.fract (x a - x b) - 1 / 2) ^ 2 - 1 / 12)) =
        2 * Real.pi ^ 2 * ∫ w in (0 : ℝ)..1, sawtoothLeft s x w ^ 2 := by
    rw [integral_sawtoothLeft_sq_eq]
    have hfactor :
        (∑ a ∈ s, ∑ b ∈ s,
            Real.pi ^ 2 * ((Int.fract (x a - x b) - 1 / 2) ^ 2 - 1 / 12)) =
          Real.pi ^ 2 *
            ∑ a ∈ s, ∑ b ∈ s, ((Int.fract (x a - x b) - 1 / 2) ^ 2 - 1 / 12) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum s _ _).symm
    rw [hfactor]
    ring
  rw [hfun, htarget] at hscaled
  exact hscaled

private lemma tsum_weyl_tail_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (H : ℕ) :
    (∑' m : ℕ, ‖finsetWeylMean s x (m + H + 1)‖ ^ 2 / ((m + H + 1 : ℕ) : ℝ) ^ 2) ≤
      1 / ((H : ℝ) + 1 / 2) := by
  refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) fun N => ?_
  let f : ℕ → ℝ := fun m => 1 / (((m + H : ℕ) : ℝ) + 1 / 2)
  calc
    (∑ m ∈ Finset.range N,
        ‖finsetWeylMean s x (m + H + 1)‖ ^ 2 / ((m + H + 1 : ℕ) : ℝ) ^ 2) ≤
        ∑ m ∈ Finset.range N, (f m - f (m + 1)) := by
      refine Finset.sum_le_sum fun m _ => ?_
      have hnorm_sq : ‖finsetWeylMean s x (m + H + 1)‖ ^ 2 ≤ 1 := by
        calc
          ‖finsetWeylMean s x (m + H + 1)‖ ^ 2 ≤ (1 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_finsetWeylMean_le s x (m + H + 1)) 2
          _ = 1 := one_pow 2
      have hstep1 :
          ‖finsetWeylMean s x (m + H + 1)‖ ^ 2 / ((m + H + 1 : ℕ) : ℝ) ^ 2 ≤
            1 / ((m + H + 1 : ℕ) : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hnorm_sq (sq_nonneg _)
      refine hstep1.trans ?_
      dsimp [f]
      let u : ℝ := ((m + H : ℕ) : ℝ) + 1 / 2
      have hu : 0 < u := by dsimp [u]; positivity
      have hu1 : 0 < u + 1 := by positivity
      have hu_half : 0 < u + 1 / 2 := by positivity
      have hc1 : ((m + H + 1 : ℕ) : ℝ) = u + 1 / 2 := by dsimp [u]; push_cast; ring
      have hc2 : ((m + 1 + H : ℕ) : ℝ) + 1 / 2 = u + 1 := by dsimp [u]; push_cast; ring
      rw [hc1, hc2]
      have hdiff :
          (1 / u - 1 / (u + 1)) - 1 / (u + 1 / 2) ^ 2 =
            (1 / 4 : ℝ) / (u * (u + 1) * (u + 1 / 2) ^ 2) := by
        field_simp [hu.ne', hu1.ne', hu_half.ne']
        ring
      have hnn : 0 ≤ (1 / 4 : ℝ) / (u * (u + 1) * (u + 1 / 2) ^ 2) := by positivity
      linarith
    _ = f 0 - f N := Finset.sum_range_sub' f N
    _ ≤ f 0 := sub_le_self _ (by dsimp [f]; positivity)
    _ = 1 / ((H : ℝ) + 1 / 2) := by dsimp [f]; simp

/-! ## Section 4: General `Finset` and sequence-prefix LeVeque `L²` discrepancy bounds -/

/-- Untruncated LeVeque `L²` discrepancy inequality over an arbitrary nonempty `Finset`. -/
theorem finset_leveque_discrepancy_cubed_le_tsum {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x : ι → ℝ) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    |(finsetFractIcoCount s x u v : ℝ) / (s.card : ℝ) - (v - u)| ^ 3 ≤
      (6 / Real.pi ^ 2) *
        ∑' k : ℕ, ‖finsetWeylMean s x (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
  rw [← sawtoothLeft_sub_eq_discrepancy s hs x hu huv hv,
    (hasSum_norm_finsetWeylMean_sq_div_sq s x).tsum_eq]
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have h12 :
      (6 / Real.pi ^ 2) * (2 * Real.pi ^ 2 * ∫ w in (0 : ℝ)..1, sawtoothLeft s x w ^ 2) =
        12 * ∫ w in (0 : ℝ)..1, sawtoothLeft s x w ^ 2 := by
    field_simp [hpi]
    ring
  rw [h12]
  exact discrepancy_cubed_le_twelve_mul_integral_sawtoothLeft_sq s hs x hu huv hv

/-- Explicit finite-`H` truncated LeVeque `L²` discrepancy inequality over an arbitrary nonempty
`Finset`. -/
theorem finset_leveque_discrepancy_cubed_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x : ι → ℝ) (H : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    |(finsetFractIcoCount s x u v : ℝ) / (s.card : ℝ) - (v - u)| ^ 3 ≤
      (6 / Real.pi ^ 2) *
        (∑ h ∈ Finset.Icc 1 H, ‖finsetWeylMean s x h‖ ^ 2 / (h : ℝ) ^ 2) +
      6 / (Real.pi ^ 2 * ((H : ℝ) + 1 / 2)) := by
  have hfull := hasSum_norm_finsetWeylMean_sq_div_sq s x
  have hsplit := (hasSum_nat_add_iff' H).mpr hfull
  have htsum_split :
      (∑' k : ℕ, ‖finsetWeylMean s x (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) =
        (∑ k ∈ Finset.range H,
            ‖finsetWeylMean s x (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) +
          ∑' m : ℕ, ‖finsetWeylMean s x (m + H + 1)‖ ^ 2 / ((m + H + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 := hfull.tsum_eq
    have h2 := hsplit.tsum_eq
    linarith
  have hreindex :
      (∑ k ∈ Finset.range H,
          ‖finsetWeylMean s x (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) =
        ∑ h ∈ Finset.Icc 1 H, ‖finsetWeylMean s x h‖ ^ 2 / (h : ℝ) ^ 2 := by
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro k₁ _ k₂ _ heq
      omega
    · intro h hh
      rw [Finset.mem_Icc] at hh
      exact ⟨h - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      rfl
  calc
    |(finsetFractIcoCount s x u v : ℝ) / (s.card : ℝ) - (v - u)| ^ 3 ≤
        (6 / Real.pi ^ 2) *
          ∑' k : ℕ, ‖finsetWeylMean s x (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
      finset_leveque_discrepancy_cubed_le_tsum s hs x hu huv hv
    _ = (6 / Real.pi ^ 2) *
          (∑ h ∈ Finset.Icc 1 H, ‖finsetWeylMean s x h‖ ^ 2 / (h : ℝ) ^ 2) +
        (6 / Real.pi ^ 2) *
          ∑' m : ℕ, ‖finsetWeylMean s x (m + H + 1)‖ ^ 2 / ((m + H + 1 : ℕ) : ℝ) ^ 2 := by
      rw [htsum_split, hreindex, mul_add]
    _ ≤ (6 / Real.pi ^ 2) *
          (∑ h ∈ Finset.Icc 1 H, ‖finsetWeylMean s x h‖ ^ 2 / (h : ℝ) ^ 2) +
        (6 / Real.pi ^ 2) * (1 / ((H : ℝ) + 1 / 2)) := by
      gcongr
      exact tsum_weyl_tail_le s x H
    _ = (6 / Real.pi ^ 2) *
          (∑ h ∈ Finset.Icc 1 H, ‖finsetWeylMean s x h‖ ^ 2 / (h : ℝ) ^ 2) +
        6 / (Real.pi ^ 2 * ((H : ℝ) + 1 / 2)) := by
      rw [mul_one_div, div_div]

/-- Untruncated LeVeque `L²` discrepancy inequality for the initial prefix `Finset.range P`
of any sequence `x : ℕ → ℝ`. -/
theorem prefix_leveque_discrepancy_cubed_le_tsum (x : ℕ → ℝ) (P : ℕ) (hP : 0 < P)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    |(prefixFractIcoCount x P u v : ℝ) / (P : ℝ) - (v - u)| ^ 3 ≤
      (6 / Real.pi ^ 2) *
        ∑' k : ℕ, ‖prefixWeylMean x P (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
  have hs : (Finset.range P).Nonempty := Finset.nonempty_range_iff.mpr hP.ne'
  simpa only [prefixFractIcoCount_eq_finsetFractIcoCount, prefixWeylMean_eq_finsetWeylMean,
    Finset.card_range] using
    finset_leveque_discrepancy_cubed_le_tsum (Finset.range P) hs x hu huv hv

/-- **Core Theorem 1 (Finite-`H` Truncated LeVeque `L²` Discrepancy Inequality):**
For every real sequence `x : ℕ → ℝ`, positive sample size `0 < P`, harmonic cutoff `H : ℕ`,
and half-open subinterval `[u, v) ⊆ [0, 1)`, the cubed normalized interval discrepancy is bounded
by `(6 / π²) ∑_{1 ≤ h ≤ H} ‖S(h)‖² / h² + 6 / (π² (H + 1/2))`. -/
theorem prefix_leveque_discrepancy_cubed_le (x : ℕ → ℝ) (P : ℕ) (hP : 0 < P) (H : ℕ)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    |(prefixFractIcoCount x P u v : ℝ) / (P : ℝ) - (v - u)| ^ 3 ≤
      (6 / Real.pi ^ 2) *
        (∑ h ∈ Finset.Icc 1 H, ‖prefixWeylMean x P h‖ ^ 2 / (h : ℝ) ^ 2) +
      6 / (Real.pi ^ 2 * ((H : ℝ) + 1 / 2)) := by
  have hs : (Finset.range P).Nonempty := Finset.nonempty_range_iff.mpr hP.ne'
  simpa only [prefixFractIcoCount_eq_finsetFractIcoCount, prefixWeylMean_eq_finsetWeylMean,
    Finset.card_range] using
    finset_leveque_discrepancy_cubed_le (Finset.range P) hs x H hu huv hv

/-- Unfolded Mathlib-vocabulary form of `prefix_leveque_discrepancy_cubed_le` stated directly in
terms of `(Finset.range P).filter` and `Complex.exp`. -/
theorem leveque_discrepancy_cubed_le (x : ℕ → ℝ) (P : ℕ) (hP : 0 < P) (H : ℕ)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    |(((Finset.range P).filter
          (fun t : ℕ => Int.fract (x t) ∈ Set.Ico u v)).card : ℝ) / (P : ℝ) -
        (v - u)| ^ 3 ≤
      (6 / Real.pi ^ 2) *
        (∑ h ∈ Finset.Icc 1 H,
          ‖(1 / (P : ℂ)) *
            ∑ t ∈ Finset.range P,
              Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x t : ℂ))‖ ^ 2 / (h : ℝ) ^ 2) +
      6 / (Real.pi ^ 2 * ((H : ℝ) + 1 / 2)) := by
  have hcard :
      ((Finset.range P).filter (fun t : ℕ => Int.fract (x t) ∈ Set.Ico u v)).card =
        prefixFractIcoCount x P u v := by
    unfold prefixFractIcoCount
    congr 1
  rw [hcard]
  exact prefix_leveque_discrepancy_cubed_le x P hP H hu huv hv

/-! ## Section 5: Hexadecimal word-occurrence consumers and conditional `Real.pi` reductions -/

/-- Finite-`H` LeVeque `L²` discrepancy bound specialized to the hexadecimal shift orbit
`t ↦ 16^t * x` and `hexadecimalPrefixIcoCount`. -/
theorem hexadecimalPrefixIcoCount_leveque_discrepancy_cubed_le
    (x : ℝ) (P : ℕ) (hP : 0 < P) (H : ℕ)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    |(hexadecimalPrefixIcoCount x P u v : ℝ) / (P : ℝ) - (v - u)| ^ 3 ≤
      (6 / Real.pi ^ 2) *
        (∑ h ∈ Finset.Icc 1 H,
          ‖prefixWeylMean (fun t : ℕ => (16 : ℝ) ^ t * x) P h‖ ^ 2 / (h : ℝ) ^ 2) +
      6 / (Real.pi ^ 2 * ((H : ℝ) + 1 / 2)) := by
  rw [hexadecimalPrefixIcoCount_eq_prefixFractIcoCount]
  exact prefix_leveque_discrepancy_cubed_le (fun t : ℕ => (16 : ℝ) ^ t * x) P hP H hu huv hv

/-- **Core Theorem 2 (Hexadecimal Word-Occurrence Consumer via LeVeque Discrepancy):**
If `0 ≤ x`, `0 < P`, and the finite-`H` LeVeque `L²` upper bound along `t ↦ 16^t * x` is strictly
smaller than `(1 / 16^w)³`, then every hexadecimal word `s : Fin w → Fin 16` occurs in `x` before
shift `P`. -/
theorem word_occurs_before_of_leveque_discrepancy (x : ℝ) (hx : 0 ≤ x)
    (P : ℕ) (hP : 0 < P) (H w : ℕ)
    (hbound :
      (6 / Real.pi ^ 2) *
        (∑ h ∈ Finset.Icc 1 H,
          ‖prefixWeylMean (fun t : ℕ => (16 : ℝ) ^ t * x) P h‖ ^ 2 / (h : ℝ) ^ 2) +
      6 / (Real.pi ^ 2 * ((H : ℝ) + 1 / 2)) < (1 / (16 : ℝ) ^ w) ^ 3)
    (s : Fin w → Fin 16) :
    ∃ t < P, ∀ i : Fin w, baseDigit 16 x (t + i.val) = (s i).val := by
  let B : ℝ :=
    (6 / Real.pi ^ 2) *
      (∑ h ∈ Finset.Icc 1 H,
        ‖prefixWeylMean (fun t : ℕ => (16 : ℝ) ^ t * x) P h‖ ^ 2 / (h : ℝ) ^ 2) +
    6 / (Real.pi ^ 2 * ((H : ℝ) + 1 / 2))
  let c : ℝ := 1 / (16 : ℝ) ^ w
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hδ_pos : 0 < c ^ 3 - B := sub_pos.mpr hbound
  let η : ℝ := min (c / 2) ((c ^ 3 - B) / (3 * c ^ 2))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_half : η ≤ c / 2 := min_le_left _ _
  have hη_bound : η ≤ (c ^ 3 - B) / (3 * c ^ 2) := min_le_right _ _
  let epsilon : ℝ := c - η
  have heps_lt : epsilon < c := by dsimp [epsilon]; linarith
  have heps_pos : 0 < epsilon := by dsimp [epsilon]; linarith
  have hB_le_eps : B ≤ epsilon ^ 3 := by
    have hpoly : c ^ 3 - epsilon ^ 3 = 3 * c ^ 2 * η - η ^ 2 * (3 * c - η) := by
      dsimp [epsilon]
      ring
    have hquad_nonneg : 0 ≤ η ^ 2 * (3 * c - η) := by
      refine mul_nonneg (sq_nonneg η) ?_
      linarith
    have h3c : 3 * c ^ 2 * η ≤ c ^ 3 - B := by
      have h3pos : 0 < 3 * c ^ 2 := by positivity
      exact (le_div_iff₀' h3pos).mp hη_bound
    linarith
  refine word_occurs_before_of_discrepancy x hx P hP w epsilon heps_lt (fun u v hu huv hv => ?_) s
  have hcubed :
      |(hexadecimalPrefixIcoCount x P u v : ℝ) / (P : ℝ) - (v - u)| ^ 3 ≤ epsilon ^ 3 :=
    (hexadecimalPrefixIcoCount_leveque_discrepancy_cubed_le x P hP H hu huv hv).trans hB_le_eps
  by_contra hgt
  push Not at hgt
  have hstrict :
      epsilon ^ 3 < |(hexadecimalPrefixIcoCount x P u v : ℝ) / (P : ℝ) - (v - u)| ^ 3 :=
    pow_lt_pow_left₀ hgt heps_pos.le (by decide)
  linarith

/-- Conditional finite-window hexadecimal word-occurrence criterion for `Real.pi`, retaining the
explicit finite-`H` LeVeque exponential-sum premise. -/
theorem pi_word_occurs_before_of_leveque_discrepancy
    (P : ℕ) (hP : 0 < P) (H w : ℕ)
    (hbound :
      (6 / Real.pi ^ 2) *
        (∑ h ∈ Finset.Icc 1 H,
          ‖prefixWeylMean (fun t : ℕ => (16 : ℝ) ^ t * Real.pi) P h‖ ^ 2 / (h : ℝ) ^ 2) +
      6 / (Real.pi ^ 2 * ((H : ℝ) + 1 / 2)) < (1 / (16 : ℝ) ^ w) ^ 3)
    (s : Fin w → Fin 16) :
    ∃ t < P, ∀ i : Fin w, baseDigit 16 Real.pi (t + i.val) = (s i).val :=
  word_occurs_before_of_leveque_discrepancy Real.pi Real.pi_pos.le P hP H w hbound s

/-- Conditional all-length reduction of `PiHexadecimalDisjunctivity` to finite-`H` LeVeque
exponential-sum bounds below `(1 / 16^w)³` for every word length `w`. -/
theorem piHexadecimalDisjunctivity_of_leveque_discrepancy
    (hbound : ∀ w : ℕ, ∃ P H : ℕ, 0 < P ∧
      (6 / Real.pi ^ 2) *
        (∑ h ∈ Finset.Icc 1 H,
          ‖prefixWeylMean (fun t : ℕ => (16 : ℝ) ^ t * Real.pi) P h‖ ^ 2 / (h : ℝ) ^ 2) +
      6 / (Real.pi ^ 2 * ((H : ℝ) + 1 / 2)) < (1 / (16 : ℝ) ^ w) ^ 3) :
    PiHexadecimalDisjunctivity := by
  intro w s
  obtain ⟨P, H, hP, hPH⟩ := hbound w
  obtain ⟨t, _, ht⟩ := pi_word_occurs_before_of_leveque_discrepancy P hP H w hPH s
  exact ⟨t, ht⟩

/-! ## Section 6: `P = 1, x(0) = 0` Basel witness and sharpness of the constant `6 / π²` -/

/-- On the single-point zero sequence `P = 1, x(0) = 0`, every Weyl exponential mean equals `1`. -/
theorem prefixWeylMean_zero_one (h : ℕ) :
    prefixWeylMean (fun _ : ℕ => (0 : ℝ)) 1 h = 1 := by
  simp [prefixWeylMean]

/-- On `P = 1, x(0) = 0`, the untruncated LeVeque harmonic series evaluates to `π² / 6`. -/
theorem tsum_norm_sq_prefixWeylMean_zero_one :
    (∑' k : ℕ,
        ‖prefixWeylMean (fun _ : ℕ => (0 : ℝ)) 1 (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) =
      Real.pi ^ 2 / 6 := by
  have hzeta := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, sub_zero] at hzeta
  have hfun :
      (fun k : ℕ =>
          ‖prefixWeylMean (fun _ : ℕ => (0 : ℝ)) 1 (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) =
        fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    ext k
    rw [prefixWeylMean_zero_one, norm_one, one_pow]
  rw [hfun]
  exact hzeta.tsum_eq

/-- Multiplying the `P = 1, x(0) = 0` harmonic series `π² / 6` by LeVeque's constant `6 / π²`
yields `1`, matching the supremum `sup_{0 < u < 1} (1 - u)³ = 1` of the cubed interval
discrepancy on `[u, 1)`. -/
theorem six_div_pi_sq_mul_tsum_zero_one :
    (6 / Real.pi ^ 2) *
        (∑' k : ℕ,
          ‖prefixWeylMean (fun _ : ℕ => (0 : ℝ)) 1 (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) =
      1 := by
  rw [tsum_norm_sq_prefixWeylMean_zero_one]
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp [hpi]

private lemma prefixFractIcoCount_zero_one_pos_eq_zero {u v : ℝ} (hu : 0 < u) :
    prefixFractIcoCount (fun _ : ℕ => (0 : ℝ)) 1 u v = 0 := by
  classical
  unfold prefixFractIcoCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _ hmem
  rw [Int.fract_zero] at hmem
  linarith [hmem.1]

/-- **Sharpness of `6 / π²` (untruncated LeVeque inequality):**
No constant `C < 6 / π²` can replace `6 / π²` in `prefix_leveque_discrepancy_cubed_le_tsum`,
even on the single-point sample `P = 1, x(0) = 0`. -/
theorem leveque_constant_six_div_pi_sq_sharp (C : ℝ)
    (hC : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      |(prefixFractIcoCount (fun _ : ℕ => (0 : ℝ)) 1 u v : ℝ) / (1 : ℝ) - (v - u)| ^ 3 ≤
        C * ∑' k : ℕ,
          ‖prefixWeylMean (fun _ : ℕ => (0 : ℝ)) 1 (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) :
    6 / Real.pi ^ 2 ≤ C := by
  have hpi_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  by_contra hlt
  push Not at hlt
  let q : ℝ := C * (Real.pi ^ 2 / 6)
  have hq_lt : q < 1 := by
    dsimp [q]
    have h1 : C * (Real.pi ^ 2 / 6) < (6 / Real.pi ^ 2) * (Real.pi ^ 2 / 6) :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    have h2 : (6 / Real.pi ^ 2) * (Real.pi ^ 2 / 6) = 1 := by
      field_simp [hpi_pos.ne']
    linarith
  by_cases hq_nonpos : q ≤ 0
  · have hinst := hC (1 / 2) 1 (by norm_num) (by norm_num) le_rfl
    rw [prefixFractIcoCount_zero_one_pos_eq_zero (by norm_num : (0 : ℝ) < 1 / 2),
      tsum_norm_sq_prefixWeylMean_zero_one] at hinst
    norm_num at hinst
    dsimp [q] at hq_nonpos
    linarith
  · push Not at hq_nonpos
    let u : ℝ := min (1 / 2) ((1 - q) / 4)
    have hu_pos : 0 < u := lt_min (by norm_num) (by linarith)
    have hu_half : u ≤ 1 / 2 := min_le_left _ _
    have hu_q : u ≤ (1 - q) / 4 := min_le_right _ _
    have hinst := hC u 1 hu_pos.le (by linarith) le_rfl
    rw [prefixFractIcoCount_zero_one_pos_eq_zero hu_pos,
      tsum_norm_sq_prefixWeylMean_zero_one] at hinst
    have habs : |(0 : ℝ) / 1 - (1 - u)| = 1 - u := by
      have h1 : (0 : ℝ) / 1 - (1 - u) = -(1 - u) := by ring
      rw [h1, abs_neg, abs_of_pos (by linarith)]
    rw [Nat.cast_zero, habs] at hinst
    have hpoly : 1 - (1 - u) ^ 3 = 3 * u - u ^ 2 * (3 - u) := by ring
    have hquad_pos : 0 < u ^ 2 * (3 - u) := mul_pos (sq_pos_of_pos hu_pos) (by linarith)
    dsimp [q] at hu_q hq_lt
    linarith

/-- **Sharpness of `6 / π²` (finite-`H` truncated LeVeque inequality):**
No constant `C < 6 / π²` can replace the leading harmonic-sum factor `6 / π²` in
`prefix_leveque_discrepancy_cubed_le`, even on `P = 1, x(0) = 0`. -/
theorem leveque_truncated_constant_six_div_pi_sq_sharp (C : ℝ)
    (hC : ∀ (H : ℕ) (u v : ℝ), 0 ≤ u → u < v → v ≤ 1 →
      |(prefixFractIcoCount (fun _ : ℕ => (0 : ℝ)) 1 u v : ℝ) / (1 : ℝ) - (v - u)| ^ 3 ≤
        C * (∑ h ∈ Finset.Icc 1 H,
          ‖prefixWeylMean (fun _ : ℕ => (0 : ℝ)) 1 h‖ ^ 2 / (h : ℝ) ^ 2) +
        6 / (Real.pi ^ 2 * ((H : ℝ) + 1 / 2))) :
    6 / Real.pi ^ 2 ≤ C := by
  have hpi_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hC_pos : 0 ≤ C := by
    obtain ⟨H₀, hH₀⟩ := exists_nat_gt (48 / Real.pi ^ 2)
    let H : ℕ := H₀ + 1
    have hH : 48 / Real.pi ^ 2 < (H : ℝ) := by
      dsimp [H]
      push_cast
      linarith
    have hinst := hC H (1 / 2) 1 (by norm_num) (by norm_num) le_rfl
    rw [prefixFractIcoCount_zero_one_pos_eq_zero (by norm_num : (0 : ℝ) < 1 / 2)] at hinst
    have htail : 6 / (Real.pi ^ 2 * ((H : ℝ) + 1 / 2)) < 1 / 8 := by
      have hdenom : 0 < Real.pi ^ 2 * ((H : ℝ) + 1 / 2) := by positivity
      rw [div_lt_div_iff₀ hdenom (by norm_num : (0 : ℝ) < 8)]
      have hmul : 48 < Real.pi ^ 2 * (H : ℝ) := (div_lt_iff₀' hpi_pos).mp hH
      nlinarith
    have hsum_pos :
        0 < ∑ h ∈ Finset.Icc 1 H,
          ‖prefixWeylMean (fun _ : ℕ => (0 : ℝ)) 1 h‖ ^ 2 / (h : ℝ) ^ 2 := by
      have hH1 : 1 ≤ H := by omega
      have hmem : (1 : ℕ) ∈ Finset.Icc 1 H := Finset.mem_Icc.mpr ⟨le_rfl, hH1⟩
      have h1 :
          ‖prefixWeylMean (fun _ : ℕ => (0 : ℝ)) 1 1‖ ^ 2 / ((1 : ℕ) : ℝ) ^ 2 ≤
            ∑ h ∈ Finset.Icc 1 H,
              ‖prefixWeylMean (fun _ : ℕ => (0 : ℝ)) 1 h‖ ^ 2 / (h : ℝ) ^ 2 :=
        Finset.single_le_sum
          (f := fun h : ℕ => ‖prefixWeylMean (fun _ : ℕ => (0 : ℝ)) 1 h‖ ^ 2 / (h : ℝ) ^ 2)
          (fun _ _ => by positivity) hmem
      rw [prefixWeylMean_zero_one, norm_one] at h1
      norm_num at h1
      linarith
    have habs : |((0 : ℕ) : ℝ) / 1 - (1 - 1 / 2)| ^ 3 = (1 / 8 : ℝ) := by norm_num
    rw [habs] at hinst
    by_contra hneg
    push Not at hneg
    have hprod_neg :
        C * (∑ h ∈ Finset.Icc 1 H,
          ‖prefixWeylMean (fun _ : ℕ => (0 : ℝ)) 1 h‖ ^ 2 / (h : ℝ) ^ 2) < 0 :=
      mul_neg_of_neg_of_pos hneg hsum_pos
    linarith
  refine leveque_constant_six_div_pi_sq_sharp C fun u v hu huv hv => ?_
  have hzeta1 := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, sub_zero] at hzeta1
  have hpartial_le :
      ∀ H : ℕ,
        (∑ h ∈ Finset.Icc 1 H,
            ‖prefixWeylMean (fun _ : ℕ => (0 : ℝ)) 1 h‖ ^ 2 / (h : ℝ) ^ 2) ≤
          Real.pi ^ 2 / 6 := by
    intro H
    have hsplit := (hasSum_nat_add_iff' H).mpr hzeta1
    have htail_nn : 0 ≤ ∑' m : ℕ, (1 : ℝ) / ((m + H + 1 : ℕ) : ℝ) ^ 2 :=
      tsum_nonneg fun _ => by positivity
    have htsum_eq := hsplit.tsum_eq
    have hreindex :
        (∑ h ∈ Finset.Icc 1 H,
            ‖prefixWeylMean (fun _ : ℕ => (0 : ℝ)) 1 h‖ ^ 2 / (h : ℝ) ^ 2) =
          ∑ k ∈ Finset.range H, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
      symm
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega
      · intro k₁ _ k₂ _ heq
        omega
      · intro h hh
        rw [Finset.mem_Icc] at hh
        exact ⟨h - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        rw [prefixWeylMean_zero_one, norm_one, one_pow]
    linarith
  rw [tsum_norm_sq_prefixWeylMean_zero_one]
  by_contra hgt
  push Not at hgt
  let δ : ℝ := |(prefixFractIcoCount (fun _ : ℕ => (0 : ℝ)) 1 u v : ℝ) / 1 - (v - u)| ^ 3 -
    C * (Real.pi ^ 2 / 6)
  have hδ_pos : 0 < δ := sub_pos.mpr hgt
  obtain ⟨H, hH⟩ := exists_nat_gt (6 / (Real.pi ^ 2 * δ))
  have htail_lt : 6 / (Real.pi ^ 2 * ((H : ℝ) + 1 / 2)) < δ := by
    have hdenom : 0 < Real.pi ^ 2 * ((H : ℝ) + 1 / 2) := by positivity
    rw [div_lt_iff₀ hdenom]
    have h1 : 6 < (Real.pi ^ 2 * δ) * (H : ℝ) := (div_lt_iff₀' (by positivity)).mp hH
    have h2 : (Real.pi ^ 2 * δ) * (H : ℝ) < δ * (Real.pi ^ 2 * ((H : ℝ) + 1 / 2)) := by
      nlinarith [mul_pos hpi_pos hδ_pos]
    linarith
  have hinst := hC H u v hu huv hv
  have hCmul :
      C * (∑ h ∈ Finset.Icc 1 H,
          ‖prefixWeylMean (fun _ : ℕ => (0 : ℝ)) 1 h‖ ^ 2 / (h : ℝ) ^ 2) ≤
        C * (Real.pi ^ 2 / 6) :=
    mul_le_mul_of_nonneg_left (hpartial_le H) hC_pos
  dsimp [δ] at htail_lt
  linarith

end PiDisjunctivity
