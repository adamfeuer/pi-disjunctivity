/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.Stoneham.MultiPrimeExpSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-!
# Unconditional base-`b` normality of multi-prime Stoneham sums

This module proves unconditional base-`b` normality (and hence disjunctivity) for every finite
additive sum of Stoneham constants `∑ r : Fin s, α_{b, c r}` where `c : Fin s → ℕ` is a
nonempty family of pairwise multiplicatively independent integers `c r ≥ 2` coprime to `b ≥ 2`:

1. `stonehamConst`, `PairwiseMultIndep`, `multiStonehamSum`, and
   `pairwiseMultIndep_of_pairwise_coprime`.
2. Ultrametric rational-sum denominator lemmas and `strict_slope_dominance_no_cancellation`,
   giving an explicit power lower bound `c_low * n₀ ^ γ ≤ M` on reduced prefix denominators.
3. Kick-set plateau decomposition, series tail approximation, and Weyl-sum convergence via
   `incomplete_geom_expSum_power_saving`.
4. `isNormalInBase_multiStonehamSum`, `isDisjunctive_multiStonehamSum`, and the single-term
   and two-term corollaries (`isNormalInBase_stonehamConst`, `isNormalInBase_stoneham_add`).
-/

public section

namespace PiDisjunctivity.Stoneham

open scoped Real

/-! ### Core definitions and basic properties -/

/-- The Stoneham constant `α_{b, c} = ∑_{k ≥ 1} 1 / (c ^ k * b ^ (c ^ k))`. -/
@[expose] noncomputable def stonehamConst (b c : ℕ) : ℝ :=
  ∑' k : ℕ, (1 : ℝ) / (((c ^ (k + 1) : ℕ) : ℝ) * (b : ℝ) ^ (c ^ (k + 1)))

/-- A finite family `c : Fin s → ℕ` is pairwise multiplicatively independent if no two distinct
members share a nontrivial common power `c r₁ ^ u = c r₂ ^ v` (`u, v ≥ 1`). -/
@[expose] def PairwiseMultIndep {s : ℕ} (c : Fin s → ℕ) : Prop :=
  ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → ∀ u v : ℕ, 1 ≤ u → 1 ≤ v →
    (c r₁) ^ u ≠ (c r₂) ^ v

/-- Finite additive multi-prime Stoneham sum `∑_{r : Fin s} α_{b, c r}`. -/
@[expose] noncomputable def multiStonehamSum (b : ℕ) {s : ℕ} (c : Fin s → ℕ) : ℝ :=
  ∑ r : Fin s, stonehamConst b (c r)

/-- The Stoneham series is summable for `b ≥ 2` and `c ≥ 2`. -/
theorem summable_stonehamConst (b c : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    Summable (fun k : ℕ =>
      (1 : ℝ) / (((c ^ (k + 1) : ℕ) : ℝ) * (b : ℝ) ^ (c ^ (k + 1)))) := by
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hinv_lt1 : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb_gt1
  have hgeom : Summable (fun k : ℕ => ((b : ℝ)⁻¹) ^ k) :=
    summable_geometric_of_lt_one (by positivity) hinv_lt1
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeom
  have hck_ge : k ≤ c ^ (k + 1) := by
    have h1 : k + 1 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le
    have h2 : 2 ^ (k + 1) ≤ c ^ (k + 1) := Nat.pow_le_pow_left hc (k + 1)
    omega
  have hck_ge1 : (1 : ℝ) ≤ ((c ^ (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow (k + 1) c (by omega)
  have hpow_le : (b : ℝ) ^ k ≤ (b : ℝ) ^ (c ^ (k + 1)) :=
    pow_le_pow_right₀ hb_gt1.le hck_ge
  have hdenom_le : (b : ℝ) ^ k ≤ ((c ^ (k + 1) : ℕ) : ℝ) * (b : ℝ) ^ (c ^ (k + 1)) := by
    calc
      (b : ℝ) ^ k = 1 * (b : ℝ) ^ k := (one_mul _).symm
      _ ≤ ((c ^ (k + 1) : ℕ) : ℝ) * (b : ℝ) ^ (c ^ (k + 1)) :=
          mul_le_mul hck_ge1 hpow_le (by positivity) (by positivity)
  rw [one_div, inv_pow]
  exact inv_anti₀ (by positivity) hdenom_le

/-- Every Stoneham constant is nonnegative. -/
theorem stonehamConst_nonneg (b c : ℕ) : 0 ≤ stonehamConst b c :=
  tsum_nonneg fun _ => by positivity

/-- Every multi-prime Stoneham sum is nonnegative. -/
theorem multiStonehamSum_nonneg (b : ℕ) {s : ℕ} (c : Fin s → ℕ) :
    0 ≤ multiStonehamSum b c :=
  Finset.sum_nonneg fun r _ => stonehamConst_nonneg b (c r)

/-- Any family of pairwise coprime integers `c r ≥ 2` is pairwise multiplicatively independent. -/
theorem pairwiseMultIndep_of_pairwise_coprime {s : ℕ} (c : Fin s → ℕ)
    (hc : ∀ r, 2 ≤ c r)
    (hcop : ∀ r₁ r₂, r₁ ≠ r₂ → Nat.Coprime (c r₁) (c r₂)) :
    PairwiseMultIndep c := by
  intro r₁ r₂ hne u v hu _ heq
  have hpow_cop : Nat.Coprime ((c r₁) ^ u) ((c r₂) ^ v) :=
    ((hcop r₁ r₂ hne).pow_left u).pow_right v
  rw [heq] at hpow_cop
  have h1 : (c r₂) ^ v = 1 := by
    rw [← Nat.gcd_self ((c r₂) ^ v)]
    exact hpow_cop.gcd_eq_one
  have h2 : 2 ≤ (c r₁) ^ u := by
    calc
      2 ≤ c r₁ := hc r₁
      _ = (c r₁) ^ 1 := (pow_one _).symm
      _ ≤ (c r₁) ^ u := Nat.pow_le_pow_right (by have := hc r₁; omega) hu
  omega

/-! ### Elementary `eCircle` properties and Lipschitz perturbation bound -/

private lemma eCircle_add_aux (x y : ℝ) : eCircle (x + y) = eCircle x * eCircle y := by
  rw [eCircle, eCircle, eCircle, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma norm_eCircle_aux (t : ℝ) : ‖eCircle t‖ = 1 := by
  rw [eCircle]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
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

private lemma norm_eCircle_sub_le (x y : ℝ) :
    ‖eCircle x - eCircle y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfact : eCircle x - eCircle y = eCircle y * (eCircle (x - y) - 1) := by
    rw [mul_sub, mul_one, ← eCircle_add_aux, add_sub_cancel]
  rw [hfact, norm_mul, norm_eCircle_aux, one_mul, eCircle]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((x - y : ℝ) : ℂ) =
      ((2 * Real.pi * (x - y) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  calc
    ‖Complex.exp (((2 * Real.pi * (x - y) : ℝ) : ℂ) * Complex.I) - 1‖
      ≤ |2 * Real.pi * (x - y)| := norm_exp_ofReal_mul_I_sub_one_le _
    _ = 2 * Real.pi * |x - y| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-! ### Partitioning `Finset.Ico` along sorted interior kicks -/

private def intervalBlocks : ℕ → List ℕ → ℕ → List (ℕ × ℕ)
  | lo, [], hi => [(lo, hi)]
  | lo, x :: xs, hi => (lo, x) :: intervalBlocks x xs hi

private lemma intervalBlocks_length (lo : ℕ) (L : List ℕ) (hi : ℕ) :
    (intervalBlocks lo L hi).length = L.length + 1 := by
  induction L generalizing lo with
  | nil => rfl
  | cons x xs ih => simp [intervalBlocks, ih]

private lemma intervalBlocks_mem_spec (lo : ℕ) (L : List ℕ) (hi : ℕ)
    (hlo_hi : lo ≤ hi) (hsorted : L.Pairwise (· < ·))
    (hbounds : ∀ x ∈ L, lo < x ∧ x < hi) :
    ∀ p ∈ intervalBlocks lo L hi,
      lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ hi ∧ ∀ x ∈ L, ¬(p.1 < x ∧ x < p.2) := by
  induction L generalizing lo with
  | nil =>
    intro p hp
    simp only [intervalBlocks, List.mem_singleton] at hp
    subst hp
    refine ⟨le_rfl, hlo_hi, le_rfl, fun _ hx => by cases hx⟩
  | cons x xs ih =>
    intro p hp
    have hx_bounds := hbounds x (List.mem_cons_self ..)
    have hxs_sorted : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hsorted).2
    have hxs_gt : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hsorted).1
    have hxs_bounds : ∀ y ∈ xs, x < y ∧ y < hi := fun y hy =>
      ⟨hxs_gt y hy, (hbounds y (List.mem_cons_of_mem x hy)).2⟩
    simp only [intervalBlocks, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · refine ⟨le_rfl, hx_bounds.1.le, hx_bounds.2.le, fun y hy => ?_⟩
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · omega
      · have := hxs_gt y hy'
        omega
    · obtain ⟨h1, h2, h3, h4⟩ := ih x hx_bounds.2.le hxs_sorted hxs_bounds p hp'
      refine ⟨hx_bounds.1.le.trans h1, h2, h3, fun y hy => ?_⟩
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · omega
      · exact h4 y hy'

private lemma intervalBlocks_sum_lengths (lo : ℕ) (L : List ℕ) (hi : ℕ)
    (hlo_hi : lo ≤ hi) (hsorted : L.Pairwise (· < ·))
    (hbounds : ∀ x ∈ L, lo < x ∧ x < hi) :
    ((intervalBlocks lo L hi).map (fun p => p.2 - p.1)).sum = hi - lo := by
  induction L generalizing lo with
  | nil => simp [intervalBlocks]
  | cons x xs ih =>
    have hx_bounds := hbounds x (List.mem_cons_self ..)
    have hxs_sorted : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hsorted).2
    have hxs_gt : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hsorted).1
    have hxs_bounds : ∀ y ∈ xs, x < y ∧ y < hi := fun y hy =>
      ⟨hxs_gt y hy, (hbounds y (List.mem_cons_of_mem x hy)).2⟩
    simp only [intervalBlocks, List.map_cons, List.sum_cons]
    rw [ih x hx_bounds.2.le hxs_sorted hxs_bounds]
    omega

private lemma intervalBlocks_sum_Ico {α : Type*} [AddCommMonoid α] (f : ℕ → α)
    (lo : ℕ) (L : List ℕ) (hi : ℕ)
    (hlo_hi : lo ≤ hi) (hsorted : L.Pairwise (· < ·))
    (hbounds : ∀ x ∈ L, lo < x ∧ x < hi) :
    ∑ n ∈ Finset.Ico lo hi, f n =
      ((intervalBlocks lo L hi).map (fun p => ∑ n ∈ Finset.Ico p.1 p.2, f n)).sum := by
  induction L generalizing lo with
  | nil => simp [intervalBlocks]
  | cons x xs ih =>
    have hx_bounds := hbounds x (List.mem_cons_self ..)
    have hxs_sorted : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hsorted).2
    have hxs_gt : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hsorted).1
    have hxs_bounds : ∀ y ∈ xs, x < y ∧ y < hi := fun y hy =>
      ⟨hxs_gt y hy, (hbounds y (List.mem_cons_of_mem x hy)).2⟩
    simp only [intervalBlocks, List.map_cons, List.sum_cons]
    rw [← ih x hx_bounds.2.le hxs_sorted hxs_bounds,
      Finset.sum_Ico_consecutive f hx_bounds.1.le hx_bounds.2.le]

private lemma norm_list_sum_le {E : Type*} [SeminormedAddCommGroup E] (L : List E) :
    ‖L.sum‖ ≤ (L.map (fun x => ‖x‖)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le x xs.sum).trans (add_le_add le_rfl ih)

private lemma list_sum_le_of_forall {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-! ### Ultrametric rational-sum denominator lemmas -/

private lemma rat_num_mul_den_eq {q : ℚ} {a : ℤ} {d : ℕ} (hd : d ≠ 0)
    (h : q = (a : ℚ) / (d : ℚ)) :
    q.num * (d : ℤ) = a * (q.den : ℤ) := by
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hqden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (d : ℚ) :=
    (Rat.num_div_den q).trans h
  have h2 : (q.num : ℚ) * (d : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    rwa [div_eq_div_iff hqden hdq] at h1
  exact_mod_cast h2

private lemma rat_den_dvd_of_eq_div {q : ℚ} {a : ℤ} {d : ℕ} (hd : d ≠ 0)
    (h : q = (a : ℚ) / (d : ℚ)) : q.den ∣ d := by
  have heq := congrArg Int.natAbs (rat_num_mul_den_eq hd h)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at heq
  have hdvd : q.den ∣ q.num.natAbs * d := ⟨a.natAbs, by linarith⟩
  exact q.reduced.symm.dvd_of_dvd_mul_left hdvd

private lemma rat_den_factorization_eq_of_eq_div {q : ℚ} {a : ℤ} {d : ℕ} {p : ℕ}
    (hd : d ≠ 0) (ha : ¬ (p ∣ a.natAbs)) (h : q = (a : ℚ) / (d : ℚ)) :
    q.den.factorization p = d.factorization p := by
  have hdvd : q.den ∣ d := rat_den_dvd_of_eq_div hd h
  have hle : q.den.factorization p ≤ d.factorization p :=
    (Nat.factorization_le_iff_dvd q.den_nz hd).mpr hdvd p
  have ha_ne : a.natAbs ≠ 0 := by
    intro h0
    exact ha (h0 ▸ dvd_zero p)
  have heq := congrArg Int.natAbs (rat_num_mul_den_eq hd h)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at heq
  have hqnum_ne : q.num.natAbs ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at heq
    have := mul_ne_zero ha_ne q.den_nz
    exact this heq.symm
  have hfac := congrArg (fun n : ℕ => n.factorization p) heq
  rw [Nat.factorization_mul hqnum_ne hd, Nat.factorization_mul ha_ne q.den_nz,
    Finsupp.add_apply, Finsupp.add_apply] at hfac
  have ha_fac : a.natAbs.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd ha
  omega

private lemma rat_add_eq_div_common (q₁ q₂ : ℚ) {D : ℕ}
    (h₁ : q₁.den ∣ D) (h₂ : q₂.den ∣ D) (hD : D ≠ 0) :
    q₁ + q₂ =
      ((q₁.num * ((D / q₁.den : ℕ) : ℤ) +
          q₂.num * ((D / q₂.den : ℕ) : ℤ) : ℤ) : ℚ) /
        (D : ℚ) := by
  have hD_q : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have h1q : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
  have h2q : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
  have hmul1 : ((D / q₁.den : ℕ) : ℚ) * (q₁.den : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel h₁
  have hmul2 : ((D / q₂.den : ℕ) : ℚ) * (q₂.den : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel h₂
  have hq1 : q₁ = (q₁.num : ℚ) / (q₁.den : ℚ) := (Rat.num_div_den q₁).symm
  have hq2 : q₂ = (q₂.num : ℚ) / (q₂.den : ℚ) := (Rat.num_div_den q₂).symm
  rw [eq_div_iff hD_q, add_mul]
  conv_lhs => rw [hq1, hq2]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have ht1 : (q₁.num : ℚ) / (q₁.den : ℚ) * (D : ℚ) =
      (q₁.num : ℚ) * ((D / q₁.den : ℕ) : ℚ) := by
    rw [← hmul1]
    field_simp [h1q]
  have ht2 : (q₂.num : ℚ) / (q₂.den : ℚ) * (D : ℚ) =
      (q₂.num : ℚ) * ((D / q₂.den : ℕ) : ℚ) := by
    rw [← hmul2]
    field_simp [h2q]
  rw [ht1, ht2]

private lemma rat_add_den_dvd {q₁ q₂ : ℚ} {D : ℕ} (hD : D ≠ 0)
    (h₁ : q₁.den ∣ D) (h₂ : q₂.den ∣ D) : (q₁ + q₂).den ∣ D :=
  rat_den_dvd_of_eq_div hD (rat_add_eq_div_common q₁ q₂ h₁ h₂ hD)

private lemma rat_sum_den_dvd {ι : Type*} (T : Finset ι) (f : ι → ℚ) {D : ℕ} (hD : D ≠ 0)
    (hf : ∀ i ∈ T, (f i).den ∣ D) : (∑ i ∈ T, f i).den ∣ D := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact rat_add_den_dvd hD (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma rat_add_den_factorization_le (q₁ q₂ : ℚ) (p : ℕ) :
    (q₁ + q₂).den.factorization p ≤
      max (q₁.den.factorization p) (q₂.den.factorization p) := by
  let D : ℕ := Nat.lcm q₁.den q₂.den
  have hD : D ≠ 0 := Nat.lcm_ne_zero q₁.den_nz q₂.den_nz
  have hdvd : (q₁ + q₂).den ∣ D :=
    rat_add_den_dvd hD (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
  have hle : (q₁ + q₂).den.factorization p ≤ D.factorization p :=
    (Nat.factorization_le_iff_dvd (q₁ + q₂).den_nz hD).mpr hdvd p
  have hlcm : D.factorization p = max (q₁.den.factorization p) (q₂.den.factorization p) := by
    change (Nat.lcm q₁.den q₂.den).factorization p = _
    rw [Nat.factorization_lcm q₁.den_nz q₂.den_nz, Finsupp.sup_apply]
  omega

private lemma rat_sum_den_factorization_lt {ι : Type*} (T : Finset ι) (f : ι → ℚ)
    (p E : ℕ) (hE : 0 < E) (hf : ∀ i ∈ T, (f i).den.factorization p < E) :
    (∑ i ∈ T, f i).den.factorization p < E := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [hE]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact lt_of_le_of_lt (rat_add_den_factorization_le _ _ p) (max_lt h1 h2)

private lemma rat_add_den_factorization_eq_of_lt {q₁ q₂ : ℚ} {p : ℕ} (hp : p.Prime)
    (hlt : q₂.den.factorization p < q₁.den.factorization p) :
    (q₁ + q₂).den.factorization p = q₁.den.factorization p := by
  let D : ℕ := Nat.lcm q₁.den q₂.den
  have hD : D ≠ 0 := Nat.lcm_ne_zero q₁.den_nz q₂.den_nz
  have h1 : q₁.den ∣ D := Nat.dvd_lcm_left _ _
  have h2 : q₂.den ∣ D := Nat.dvd_lcm_right _ _
  have hD_fac : D.factorization p = q₁.den.factorization p := by
    have hlcm : D.factorization p = max (q₁.den.factorization p) (q₂.den.factorization p) := by
      change (Nat.lcm q₁.den q₂.den).factorization p = _
      rw [Nat.factorization_lcm q₁.den_nz q₂.den_nz, Finsupp.sup_apply]
    omega
  set m₁ : ℕ := D / q₁.den
  set m₂ : ℕ := D / q₂.den
  have hD_pos : 0 < D := Nat.pos_of_ne_zero hD
  have hm₁_ne : m₁ ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hD_pos h1) q₁.pos).ne'
  have hm₂_ne : m₂ ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hD_pos h2) q₂.pos).ne'
  have hm₁_fac : m₁.factorization p = 0 := by
    have h := congrArg (fun n : ℕ => n.factorization p) (Nat.div_mul_cancel h1)
    rw [Nat.factorization_mul hm₁_ne q₁.den_nz, Finsupp.add_apply] at h
    omega
  have hm₂_fac : 1 ≤ m₂.factorization p := by
    have h := congrArg (fun n : ℕ => n.factorization p) (Nat.div_mul_cancel h2)
    rw [Nat.factorization_mul hm₂_ne q₂.den_nz, Finsupp.add_apply] at h
    omega
  have hp_not_m₁ : ¬ (p ∣ m₁) := by
    intro hd
    have hpos : 0 < m₁.factorization p := hp.factorization_pos_of_dvd hm₁_ne hd
    omega
  have hp_dvd_m₂ : p ∣ m₂ := Nat.dvd_of_factorization_pos (by omega)
  have hp_dvd_q₁den : p ∣ q₁.den := Nat.dvd_of_factorization_pos (by omega)
  have hp_not_q₁num : ¬ (p ∣ q₁.num.natAbs) := by
    intro hd
    exact hp.not_dvd_one (q₁.reduced.gcd_eq_one ▸ Nat.dvd_gcd hd hp_dvd_q₁den)
  set A : ℤ := q₁.num * (m₁ : ℤ) + q₂.num * (m₂ : ℤ)
  have hp_not_A : ¬ (p ∣ A.natAbs) := by
    intro hd
    have hZ : (p : ℤ) ∣ A := Int.natCast_dvd.mpr hd
    have hZ2 : (p : ℤ) ∣ q₂.num * (m₂ : ℤ) :=
      dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_dvd_m₂) _
    have hZ1 : (p : ℤ) ∣ q₁.num * (m₁ : ℤ) := by
      have : q₁.num * (m₁ : ℤ) = A - q₂.num * (m₂ : ℤ) := by simp only [A]; ring
      rw [this]
      exact dvd_sub hZ hZ2
    have hnat1 : p ∣ q₁.num.natAbs * m₁ := by
      have := Int.natCast_dvd.mp hZ1
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
    rcases hp.dvd_mul.mp hnat1 with hna | hnm
    · exact hp_not_q₁num hna
    · exact hp_not_m₁ hnm
  have hsum := rat_add_eq_div_common q₁ q₂ h1 h2 hD
  exact (rat_den_factorization_eq_of_eq_div hD hp_not_A hsum).trans hD_fac

private lemma rat_mul_nat_den_dvd (h : ℕ) (q : ℚ) : ((h : ℚ) * q).den ∣ q.den := by
  have heq : (h : ℚ) * q = (((h : ℤ) * q.num : ℤ) : ℚ) / (q.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    push_cast
    ring
  exact rat_den_dvd_of_eq_div q.den_nz heq

private lemma rat_mul_nat_den_factorization_ge {h : ℕ} (hh : 0 < h) (q : ℚ) {p : ℕ}
    (hp : p.Prime) :
    q.den.factorization p - h.factorization p ≤ ((h : ℚ) * q).den.factorization p := by
  by_cases h0 : q.den.factorization p = 0
  · simp [h0]
  · set q' : ℚ := (h : ℚ) * q
    have heq_q : q' = (((h : ℤ) * q.num : ℤ) : ℚ) / (q.den : ℚ) := by
      simp only [q']
      conv_lhs => rw [← Rat.num_div_den q]
      push_cast
      ring
    have heq := congrArg Int.natAbs (rat_num_mul_den_eq q.den_nz heq_q)
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at heq
    have hp_dvd_qden : p ∣ q.den := Nat.dvd_of_factorization_pos h0
    have hp_not_qnum : ¬ (p ∣ q.num.natAbs) := by
      intro hd
      exact hp.not_dvd_one (q.reduced.gcd_eq_one ▸ Nat.dvd_gcd hd hp_dvd_qden)
    have hqnum_ne : q.num.natAbs ≠ 0 := by
      intro hzero
      exact hp_not_qnum (hzero ▸ dvd_zero p)
    have hq'num_ne : q'.num.natAbs ≠ 0 := by
      intro hzero
      rw [hzero, zero_mul] at heq
      have hne : h * q.num.natAbs * q'.den ≠ 0 :=
        mul_ne_zero (mul_ne_zero hh.ne' hqnum_ne) q'.den_nz
      exact hne heq.symm
    have hfac := congrArg (fun n : ℕ => n.factorization p) heq
    rw [Nat.factorization_mul hq'num_ne q.den_nz,
      Nat.factorization_mul (mul_ne_zero hh.ne' hqnum_ne) q'.den_nz,
      Nat.factorization_mul hh.ne' hqnum_ne,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply] at hfac
    have hqnum_fac : q.num.natAbs.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hp_not_qnum
    omega

private lemma rat_pow_div_pow_den {b c : ℕ} (hc : 1 ≤ c) (hcop : Nat.Coprime c b) (m k : ℕ) :
    (((b : ℚ) ^ m) / (((c ^ k : ℕ) : ℚ))).den = c ^ k := by
  set q : ℚ := ((b : ℚ) ^ m) / (((c ^ k : ℕ) : ℚ))
  have hck_ne : c ^ k ≠ 0 := pow_ne_zero k (by omega)
  have hq_eq : q = ((b ^ m : ℕ) : ℤ) / ((c ^ k : ℕ) : ℚ) := by
    simp only [q]
    push_cast
    rfl
  have hdvd1 : q.den ∣ c ^ k := rat_den_dvd_of_eq_div hck_ne hq_eq
  have heq := congrArg Int.natAbs (rat_num_mul_den_eq hck_ne hq_eq)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at heq
  have hcop_pow : Nat.Coprime (c ^ k) (b ^ m) := (hcop.pow_left k).pow_right m
  have hdvd2 : c ^ k ∣ q.den := by
    have h : c ^ k ∣ b ^ m * q.den := ⟨q.num.natAbs, by linarith⟩
    exact hcop_pow.dvd_of_dvd_mul_left h
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-! ### Prime support, prefix rational sum, and strict slope-dominance non-cancellation -/

private def primeSupport {s : ℕ} (c : Fin s → ℕ) : Finset ℕ :=
  Finset.univ.biUnion (fun r : Fin s => (c r).primeFactors)

private lemma primeSupport_nonempty {s : ℕ} (hs : 1 ≤ s) (c : Fin s → ℕ)
    (hc : ∀ r, 2 ≤ c r) : (primeSupport c).Nonempty := by
  let r₀ : Fin s := ⟨0, hs⟩
  have hne : (c r₀).primeFactors.Nonempty :=
    Nat.nonempty_primeFactors.mpr (by have := hc r₀; omega)
  obtain ⟨p, hp⟩ := hne
  exact ⟨p, Finset.mem_biUnion.mpr ⟨r₀, Finset.mem_univ _, hp⟩⟩

private lemma primeSupport_spec (b : ℕ) {s : ℕ} (c : Fin s → ℕ)
    (hc : ∀ r, 2 ≤ c r ∧ Nat.Coprime (c r) b) :
    ∀ p ∈ primeSupport c, p.Prime ∧ p.Coprime b := by
  intro p hp
  obtain ⟨r, _, hpr⟩ := Finset.mem_biUnion.mp hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpr
  have hdvd : p ∣ c r := Nat.dvd_of_mem_primeFactors hpr
  exact ⟨hprime, (hc r).2.coprime_dvd_left hdvd⟩

private def prefixRat (b : ℕ) {s : ℕ} (c : Fin s → ℕ) (n₀ : ℕ) : ℚ :=
  ∑ r : Fin s, ∑ k ∈ Finset.Icc 1 (Nat.log (c r) n₀),
    ((b : ℚ) ^ (n₀ - (c r) ^ k)) / (((c r) ^ k : ℕ) : ℚ)

private lemma prefixRat_den_dvd_prod (b : ℕ) {s : ℕ} (c : Fin s → ℕ)
    (hc : ∀ r, 2 ≤ c r ∧ Nat.Coprime (c r) b) (n₀ : ℕ) :
    (prefixRat b c n₀).den ∣ ∏ r : Fin s, (c r) ^ (Nat.log (c r) n₀) := by
  set D : ℕ := ∏ r : Fin s, (c r) ^ (Nat.log (c r) n₀)
  have hD_ne : D ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro r _
    exact pow_ne_zero _ (by have := (hc r).1; omega)
  refine rat_sum_den_dvd Finset.univ _ hD_ne fun r _ => ?_
  refine rat_sum_den_dvd (Finset.Icc 1 (Nat.log (c r) n₀)) _ hD_ne fun k hk => ?_
  rw [rat_pow_div_pow_den (by have := (hc r).1; omega) (hc r).2]
  have hk_le : k ≤ Nat.log (c r) n₀ := (Finset.mem_Icc.mp hk).2
  exact dvd_trans (Nat.pow_dvd_pow (c r) hk_le) (Finset.dvd_prod_of_mem _ (Finset.mem_univ r))

private lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime)
    (T : Finset ι) (g : ι → ℕ) (hdvd : p ∣ ∏ i ∈ T, g i) :
    ∃ i ∈ T, p ∣ g i := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hdi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hdi⟩

private lemma prod_log_pow_smooth {s : ℕ} (c : Fin s → ℕ) (n₀ : ℕ) :
    ∀ p : ℕ, p.Prime → p ∣ (∏ r : Fin s, (c r) ^ (Nat.log (c r) n₀)) →
      p ∈ primeSupport c := by
  intro p hp hdvd
  obtain ⟨r, _, hpr⟩ := prime_dvd_finset_prod hp Finset.univ _ hdvd
  have hpc : p ∣ c r := hp.dvd_of_dvd_pow hpr
  have hcr_ne : c r ≠ 0 := by
    intro h0
    rw [h0, Nat.log_zero_left, pow_zero] at hpr
    exact hp.not_dvd_one hpr
  have hmem : p ∈ (c r).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpc, hcr_ne⟩
  exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hmem⟩

private lemma prod_log_pow_le {s : ℕ} (c : Fin s → ℕ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    (∏ r : Fin s, (c r) ^ (Nat.log (c r) n₀)) ≤ n₀ ^ s := by
  calc
    (∏ r : Fin s, (c r) ^ (Nat.log (c r) n₀))
      ≤ ∏ _r : Fin s, n₀ :=
        Finset.prod_le_prod fun r _ => Nat.pow_log_le_self (c r) (by omega)
    _ = n₀ ^ s := by simp

private lemma strict_slope_dominance_no_cancellation (b : ℕ) {s : ℕ} (hs : 1 ≤ s)
    (c : Fin s → ℕ) (hc : ∀ r, 2 ≤ c r ∧ Nat.Coprime (c r) b)
    (hindep : PairwiseMultIndep c) (h : ℕ) (hh : 0 < h) :
    ∃ (N_dom : ℕ) (γ c_low : ℝ), 1 ≤ N_dom ∧ 0 < γ ∧ 0 < c_low ∧
      ∀ n₀ : ℕ, N_dom ≤ n₀ →
        let qh : ℚ := (h : ℚ) * prefixRat b c n₀
        1 ≤ qh.den ∧
        Nat.Coprime qh.num.natAbs qh.den ∧
        (∀ p, p.Prime → p ∣ qh.den → p ∈ primeSupport c) ∧
        qh.den ≤ n₀ ^ s ∧
        c_low * (n₀ : ℝ) ^ γ ≤ (qh.den : ℝ) := by
  obtain ⟨p, hpS⟩ := primeSupport_nonempty hs c (fun r => (hc r).1)
  have hp : p.Prime := (primeSupport_spec b c hc p hpS).1
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hcr_pos : ∀ r : Fin s, (0 : ℝ) < (c r : ℝ) := fun r => by
    exact_mod_cast (show 0 < c r by have := (hc r).1; omega)
  let slope : Fin s → ℝ := fun r => ((c r).factorization p : ℝ) / Real.log (c r : ℝ)
  have hlogc_pos : ∀ r : Fin s, 0 < Real.log (c r : ℝ) := fun r =>
    Real.log_pos (by exact_mod_cast (show 1 < c r by have := (hc r).1; omega))
  have hslope_ne : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → p ∣ c r₁ → p ∣ c r₂ →
      slope r₁ ≠ slope r₂ := by
    intro r₁ r₂ hne hd₁ hd₂ heq
    set v₁ : ℕ := (c r₁).factorization p
    set v₂ : ℕ := (c r₂).factorization p
    have hv₁ : 1 ≤ v₁ := hp.factorization_pos_of_dvd (by have := (hc r₁).1; omega) hd₁
    have hv₂ : 1 ≤ v₂ := hp.factorization_pos_of_dvd (by have := (hc r₂).1; omega) hd₂
    have hcross : (v₁ : ℝ) * Real.log (c r₂ : ℝ) =
        (v₂ : ℝ) * Real.log (c r₁ : ℝ) := by
      have h1 := (div_eq_div_iff (hlogc_pos r₁).ne' (hlogc_pos r₂).ne').mp heq
      simpa only [v₁, v₂] using h1
    have hlog_eq : Real.log ((c r₂ : ℝ) ^ v₁) = Real.log ((c r₁ : ℝ) ^ v₂) := by
      rw [Real.log_pow, Real.log_pow]
      exact hcross
    have hpos₁ : (0 : ℝ) < (c r₂ : ℝ) ^ v₁ := pow_pos (hcr_pos r₂) v₁
    have hpos₂ : (0 : ℝ) < (c r₁ : ℝ) ^ v₂ := pow_pos (hcr_pos r₁) v₂
    have hpowR : (c r₂ : ℝ) ^ v₁ = (c r₁ : ℝ) ^ v₂ :=
      Real.log_injOn_pos hpos₁ hpos₂ hlog_eq
    have hpowN : (c r₂) ^ v₁ = (c r₁) ^ v₂ := by exact_mod_cast hpowR
    exact hindep r₂ r₁ hne.symm v₁ v₂ hv₁ hv₂ hpowN
  have huniv_ne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  obtain ⟨rStar, _, hrStar_max⟩ := Finset.exists_max_image Finset.univ slope huniv_ne
  obtain ⟨r₀, _, hpr₀⟩ := Finset.mem_biUnion.mp hpS
  have hslope_r₀_pos : 0 < slope r₀ := by
    have hd₀ : p ∣ c r₀ := Nat.dvd_of_mem_primeFactors hpr₀
    have hv₀ : 0 < (c r₀).factorization p :=
      hp.factorization_pos_of_dvd (by have := (hc r₀).1; omega) hd₀
    exact div_pos (Nat.cast_pos.mpr hv₀) (hlogc_pos r₀)
  have hslope_max_pos : 0 < slope rStar :=
    lt_of_lt_of_le hslope_r₀_pos (hrStar_max r₀ (Finset.mem_univ _))
  set vStar : ℕ := (c rStar).factorization p
  have hvStar_pos : 1 ≤ vStar := by
    by_contra h0
    have hv0 : vStar = 0 := by omega
    have : slope rStar = 0 := by simp [slope, vStar, hv0]
    linarith
  have hp_dvd_rStar : p ∣ c rStar := Nat.dvd_of_factorization_pos (by omega)
  have hslope_lt : ∀ r : Fin s, r ≠ rStar → slope r < slope rStar := by
    intro r hne
    by_cases hd : p ∣ c r
    · exact lt_of_le_of_ne (hrStar_max r (Finset.mem_univ _))
        (hslope_ne r rStar hne hd hp_dvd_rStar)
    · have hv0 : (c r).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hd
      have hs0 : slope r = 0 := by simp [slope, hv0]
      linarith
  let μ' : ℝ :=
    if hne : (Finset.univ.erase rStar).Nonempty then
      ((Finset.univ.erase rStar).image slope).max' (hne.image _)
    else 0
  have hμ'_lt : μ' < slope rStar := by
    simp only [μ']
    split_ifs with hne
    · rw [Finset.max'_lt_iff]
      intro y hy
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
      exact hslope_lt r (Finset.ne_of_mem_erase hr)
    · exact hslope_max_pos
  have hslope_le_μ' : ∀ r : Fin s, r ≠ rStar → slope r ≤ μ' := by
    intro r hne
    have hmem : r ∈ Finset.univ.erase rStar := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    have hne' : (Finset.univ.erase rStar).Nonempty := ⟨r, hmem⟩
    simp only [μ', hne', ↓reduceDIte]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem slope hmem)
  let gap : ℝ := slope rStar - μ'
  have hgap_pos : 0 < gap := by linarith
  let N_dom : ℕ := max (c rStar) (Nat.ceil (Real.exp (((vStar : ℝ) + 1) / gap)) + 1)
  have hN_dom_ge1 : 1 ≤ N_dom := by
    have := (hc rStar).1
    exact le_trans (by omega) (le_max_left _ _)
  let γ : ℝ := slope rStar * Real.log (p : ℝ)
  have hγ_pos : 0 < γ := mul_pos hslope_max_pos hlogp_pos
  let c_low : ℝ := ((p : ℝ) ^ (vStar + h.factorization p))⁻¹
  have hc_low_pos : 0 < c_low := by positivity
  refine ⟨N_dom, γ, c_low, hN_dom_ge1, hγ_pos, hc_low_pos, fun n₀ hn₀ => ?_⟩
  have hn₀_ge1 : 1 ≤ n₀ := le_trans hN_dom_ge1 hn₀
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀_ge1
  set kStar : ℕ := Nat.log (c rStar) n₀
  have hkStar_ge1 : 1 ≤ kStar := by
    have hcr_le : c rStar ≤ n₀ := le_trans (le_max_left _ _) hn₀
    exact Nat.le_log_of_pow_le (by have := (hc rStar).1; omega) (by simpa using hcr_le)
  have hlog_n₀_gt : ((vStar : ℝ) + 1) / gap < Real.log (n₀ : ℝ) := by
    have hceil : Real.exp (((vStar : ℝ) + 1) / gap) < (n₀ : ℝ) := by
      have h1 : Real.exp (((vStar : ℝ) + 1) / gap) ≤
          (Nat.ceil (Real.exp (((vStar : ℝ) + 1) / gap)) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (Real.exp (((vStar : ℝ) + 1) / gap)) + 1 ≤ n₀ :=
        le_trans (le_max_right _ _) hn₀
      have h2R : (Nat.ceil (Real.exp (((vStar : ℝ) + 1) / gap)) : ℝ) + 1 ≤ (n₀ : ℝ) := by
        exact_mod_cast h2
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hceil
    rwa [Real.log_exp] at hlog
  have hgap_log : (vStar : ℝ) < gap * Real.log (n₀ : ℝ) := by
    have := (div_lt_iff₀ hgap_pos).mp hlog_n₀_gt
    linarith
  have hkStar_log_gt : Real.log (n₀ : ℝ) < ((kStar : ℝ) + 1) * Real.log (c rStar : ℝ) := by
    have hlt_nat : n₀ < (c rStar) ^ (kStar + 1) :=
      Nat.lt_pow_succ_log_self (by have := (hc rStar).1; omega) n₀
    have hlt_R : (n₀ : ℝ) < (c rStar : ℝ) ^ (kStar + 1) := by exact_mod_cast hlt_nat
    have hlog := Real.log_lt_log hn₀_pos hlt_R
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
    exact hlog
  have hkStar_v_gt :
      slope rStar * Real.log (n₀ : ℝ) - (vStar : ℝ) < (kStar : ℝ) * (vStar : ℝ) := by
    have h1 : Real.log (n₀ : ℝ) / Real.log (c rStar : ℝ) < (kStar : ℝ) + 1 :=
      (div_lt_iff₀ (hlogc_pos rStar)).mpr hkStar_log_gt
    have hv_posR : (0 : ℝ) < (vStar : ℝ) := Nat.cast_pos.mpr hvStar_pos
    have h2 : (vStar : ℝ) * (Real.log (n₀ : ℝ) / Real.log (c rStar : ℝ)) <
        (vStar : ℝ) * ((kStar : ℝ) + 1) := mul_lt_mul_of_pos_left h1 hv_posR
    have h3 : (vStar : ℝ) * (Real.log (n₀ : ℝ) / Real.log (c rStar : ℝ)) =
        slope rStar * Real.log (n₀ : ℝ) := by
      simp only [slope, vStar]
      ring
    linarith
  let term : Fin s → ℕ → ℚ := fun r k =>
    ((b : ℚ) ^ (n₀ - (c r) ^ k)) / (((c r) ^ k : ℕ) : ℚ)
  have hterm_fac : ∀ r : Fin s, ∀ k : ℕ,
      (term r k).den.factorization p = k * (c r).factorization p := by
    intro r k
    simp only [term]
    rw [rat_pow_div_pow_den (by have := (hc r).1; omega) (hc r).2,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hmain_fac : (term rStar kStar).den.factorization p = kStar * vStar :=
    hterm_fac rStar kStar
  have hE_pos : 0 < kStar * vStar := Nat.mul_pos hkStar_ge1 hvStar_pos
  have hother_r : ∀ r : Fin s, r ≠ rStar →
      (∑ k ∈ Finset.Icc 1 (Nat.log (c r) n₀), term r k).den.factorization p <
        kStar * vStar := by
    intro r hne
    refine rat_sum_den_factorization_lt _ _ p (kStar * vStar) hE_pos fun k hk => ?_
    rw [hterm_fac r k]
    have hk_le : k ≤ Nat.log (c r) n₀ := (Finset.mem_Icc.mp hk).2
    have hpow_le : (c r) ^ k ≤ n₀ :=
      (Nat.pow_le_pow_right (by have := (hc r).1; omega) hk_le).trans
        (Nat.pow_log_le_self (c r) (by omega))
    have hpow_leR : (c r : ℝ) ^ k ≤ (n₀ : ℝ) := by exact_mod_cast hpow_le
    have hlog_le : (k : ℝ) * Real.log (c r : ℝ) ≤ Real.log (n₀ : ℝ) := by
      have h := Real.log_le_log (pow_pos (hcr_pos r) k) hpow_leR
      rwa [Real.log_pow] at h
    have hk_div : (k : ℝ) ≤ Real.log (n₀ : ℝ) / Real.log (c r : ℝ) :=
      (le_div_iff₀ (hlogc_pos r)).mpr hlog_le
    have hkv_le : (k : ℝ) * ((c r).factorization p : ℝ) ≤ μ' * Real.log (n₀ : ℝ) := by
      calc
        (k : ℝ) * ((c r).factorization p : ℝ)
          ≤ (Real.log (n₀ : ℝ) / Real.log (c r : ℝ)) * ((c r).factorization p : ℝ) :=
            mul_le_mul_of_nonneg_right hk_div (Nat.cast_nonneg _)
        _ = slope r * Real.log (n₀ : ℝ) := by simp only [slope]; ring
        _ ≤ μ' * Real.log (n₀ : ℝ) :=
            mul_le_mul_of_nonneg_right (hslope_le_μ' r hne)
              (Real.log_nonneg (by exact_mod_cast hn₀_ge1))
    have hlt_R : ((k * (c r).factorization p : ℕ) : ℝ) < ((kStar * vStar : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hlt_R
  have hsame_r :
      (∑ k ∈ (Finset.Icc 1 kStar).erase kStar, term rStar k).den.factorization p <
        kStar * vStar := by
    refine rat_sum_den_factorization_lt _ _ p (kStar * vStar) hE_pos fun k hk => ?_
    rw [hterm_fac rStar k]
    have hne : k ≠ kStar := Finset.ne_of_mem_erase hk
    have hle : k ≤ kStar := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk)).2
    have hlt : k < kStar := lt_of_le_of_ne hle hne
    exact Nat.mul_lt_mul_of_pos_right hlt hvStar_pos
  set rest : ℚ :=
    (∑ k ∈ (Finset.Icc 1 kStar).erase kStar, term rStar k) +
      ∑ r ∈ Finset.univ.erase rStar, ∑ k ∈ Finset.Icc 1 (Nat.log (c r) n₀), term r k
  have hprefix_split : prefixRat b c n₀ = term rStar kStar + rest := by
    unfold prefixRat
    change ∑ r : Fin s, ∑ k ∈ Finset.Icc 1 (Nat.log (c r) n₀), term r k = _
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rStar)]
    have hk_mem : kStar ∈ Finset.Icc 1 kStar := Finset.mem_Icc.mpr ⟨hkStar_ge1, le_rfl⟩
    rw [← Finset.add_sum_erase (Finset.Icc 1 kStar) (term rStar) hk_mem]
    simp only [rest]
    ring
  have hrest_lt : rest.den.factorization p < kStar * vStar := by
    have hsum_other :
        (∑ r ∈ Finset.univ.erase rStar,
          ∑ k ∈ Finset.Icc 1 (Nat.log (c r) n₀), term r k).den.factorization p <
          kStar * vStar :=
      rat_sum_den_factorization_lt _ _ p (kStar * vStar) hE_pos fun r hr =>
        hother_r r (Finset.ne_of_mem_erase hr)
    exact lt_of_le_of_lt (rat_add_den_factorization_le _ _ p) (max_lt hsame_r hsum_other)
  have hprefix_fac : (prefixRat b c n₀).den.factorization p = kStar * vStar := by
    rw [hprefix_split]
    have hlt : rest.den.factorization p < (term rStar kStar).den.factorization p := by
      rw [hmain_fac]
      exact hrest_lt
    exact (rat_add_den_factorization_eq_of_lt hp hlt).trans hmain_fac
  set qh : ℚ := (h : ℚ) * prefixRat b c n₀
  have hqh_dvd_prod : qh.den ∣ ∏ r : Fin s, (c r) ^ (Nat.log (c r) n₀) :=
    dvd_trans (rat_mul_nat_den_dvd h (prefixRat b c n₀)) (prefixRat_den_dvd_prod b c hc n₀)
  have hprod_pos : 0 < ∏ r : Fin s, (c r) ^ (Nat.log (c r) n₀) := by
    refine Finset.prod_pos fun r _ => pow_pos (by have := (hc r).1; omega) _
  refine ⟨qh.pos, qh.reduced, fun q hq hdvd =>
      prod_log_pow_smooth c n₀ q hq (dvd_trans hdvd hqh_dvd_prod),
    (Nat.le_of_dvd hprod_pos hqh_dvd_prod).trans (prod_log_pow_le c hn₀_ge1), ?_⟩
  have hqh_fac : kStar * vStar - h.factorization p ≤ qh.den.factorization p := by
    rw [← hprefix_fac]
    exact rat_mul_nat_den_factorization_ge hh (prefixRat b c n₀) hp
  have hp_pow_le_den : p ^ (kStar * vStar - h.factorization p) ≤ qh.den := by
    have h1 : p ^ (kStar * vStar - h.factorization p) ≤ p ^ (qh.den.factorization p) :=
      Nat.pow_le_pow_right hp.pos hqh_fac
    have h2 : p ^ (qh.den.factorization p) ≤ qh.den :=
      Nat.le_of_dvd qh.pos (Nat.ordProj_dvd qh.den p)
    exact h1.trans h2
  have hn₀_rpow_le : (n₀ : ℝ) ^ γ ≤ (p : ℝ) ^ (kStar * vStar + vStar) := by
    rw [Real.rpow_def_of_pos hn₀_pos]
    have hexp_lt :
        Real.log (n₀ : ℝ) * γ <
          ((kStar * vStar + vStar : ℕ) : ℝ) * Real.log (p : ℝ) := by
      have h1 :
          slope rStar * Real.log (n₀ : ℝ) < (kStar : ℝ) * (vStar : ℝ) + (vStar : ℝ) := by
        linarith
      have h2 := mul_lt_mul_of_pos_right h1 hlogp_pos
      have h3 :
          Real.log (n₀ : ℝ) * γ =
            slope rStar * Real.log (n₀ : ℝ) * Real.log (p : ℝ) := by
        simp only [γ]
        ring
      rw [h3]
      push_cast
      linarith
    calc
      Real.exp (Real.log (n₀ : ℝ) * γ)
        ≤ Real.exp (((kStar * vStar + vStar : ℕ) : ℝ) * Real.log (p : ℝ)) :=
          Real.exp_le_exp.mpr hexp_lt.le
      _ = (p : ℝ) ^ (kStar * vStar + vStar) := by
          rw [← Real.log_pow, Real.exp_log (pow_pos (by positivity) _)]
  have hp_split : (p : ℝ) ^ (kStar * vStar + vStar) ≤
      (qh.den : ℝ) * (p : ℝ) ^ (vStar + h.factorization p) := by
    have h2 : (p : ℝ) ^ (kStar * vStar - h.factorization p) ≤ (qh.den : ℝ) := by
      exact_mod_cast hp_pow_le_den
    calc
      (p : ℝ) ^ (kStar * vStar + vStar)
        ≤ (p : ℝ) ^ ((kStar * vStar - h.factorization p) + (vStar + h.factorization p)) :=
          pow_le_pow_right₀ hp_gt1.le (by omega)
      _ = (p : ℝ) ^ (kStar * vStar - h.factorization p) *
            (p : ℝ) ^ (vStar + h.factorization p) := pow_add _ _ _
      _ ≤ (qh.den : ℝ) * (p : ℝ) ^ (vStar + h.factorization p) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
  have hmul : (n₀ : ℝ) ^ γ ≤ (qh.den : ℝ) * (p : ℝ) ^ (vStar + h.factorization p) :=
    hn₀_rpow_le.trans hp_split
  simp only [c_low]
  rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

/-! ### Series split and tail approximation on kick-free plateaus -/

private lemma stonehamConst_split_bound {b c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c)
    {n₀ n₁ n : ℕ} (hn₀ : 1 ≤ n₀) (hlo : n₀ ≤ n) (hhi : n < n₁)
    (hkick : ∀ k : ℕ, 1 ≤ k → ¬ (n₀ < c ^ k ∧ c ^ k < n₁)) :
    let pref : ℝ := ∑ k ∈ Finset.Icc 1 (Nat.log c n₀),
      ((b : ℝ) ^ (n₀ - c ^ k)) / (((c ^ k : ℕ) : ℝ))
    0 ≤ (b : ℝ) ^ n * stonehamConst b c - (b : ℝ) ^ (n - n₀) * pref ∧
    (b : ℝ) ^ n * stonehamConst b c - (b : ℝ) ^ (n - n₀) * pref ≤
      2 * ((b : ℝ)⁻¹) ^ (n₁ - n) := by
  dsimp only
  set K : ℕ := Nat.log c n₀
  let f : ℕ → ℝ := fun m => (1 : ℝ) / (((c ^ m : ℕ) : ℝ) * (b : ℝ) ^ (c ^ m))
  have hsum : Summable (fun k : ℕ => f (k + 1)) := summable_stonehamConst b c hb hc
  have hsplit : stonehamConst b c =
      (∑ k ∈ Finset.range K, f (k + 1)) + ∑' j : ℕ, f (j + K + 1) := by
    simpa only [stonehamConst, f, add_assoc] using (hsum.sum_add_tsum_nat_add K).symm
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hpref_eq : (b : ℝ) ^ n * (∑ k ∈ Finset.range K, f (k + 1)) =
      (b : ℝ) ^ (n - n₀) *
        ∑ k ∈ Finset.Icc 1 K, ((b : ℝ) ^ (n₀ - c ^ k)) / (((c ^ k : ℕ) : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ _ k₂ _ heq
      dsimp only at heq
      omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm
      refine ⟨m - 1, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_range]
      omega
    · intro k hk
      have hk_le : k + 1 ≤ K := by
        have := Finset.mem_range.mp hk
        omega
      have hck_le : c ^ (k + 1) ≤ n₀ :=
        (Nat.pow_le_pow_right (by omega) hk_le).trans (Nat.pow_log_le_self c (by omega))
      have hexp : n = (n - n₀) + (n₀ - c ^ (k + 1)) + c ^ (k + 1) := by omega
      simp only [f]
      have hpow_ne : (b : ℝ) ^ (c ^ (k + 1)) ≠ 0 := pow_ne_zero _ hb_pos.ne'
      have hnum : (b : ℝ) ^ n =
          (b : ℝ) ^ (n - n₀) * (b : ℝ) ^ (n₀ - c ^ (k + 1)) *
            (b : ℝ) ^ (c ^ (k + 1)) := by
        conv_lhs => rw [hexp, pow_add, pow_add]
      rw [hnum]
      field_simp [hpow_ne]
  have hdiff_eq :
      (b : ℝ) ^ n * stonehamConst b c -
        (b : ℝ) ^ (n - n₀) *
          ∑ k ∈ Finset.Icc 1 K, ((b : ℝ) ^ (n₀ - c ^ k)) / (((c ^ k : ℕ) : ℝ)) =
        (b : ℝ) ^ n * ∑' j : ℕ, f (j + K + 1) := by
    rw [hsplit, mul_add, hpref_eq]
    ring
  rw [hdiff_eq]
  constructor
  · exact mul_nonneg (pow_nonneg hb_pos.le n) (tsum_nonneg fun _ => by simp only [f]; positivity)
  · have hfirst : n₁ ≤ c ^ (K + 1) := by
      have hgt : n₀ < c ^ (K + 1) := Nat.lt_pow_succ_log_self (by omega) n₀
      by_contra hlt
      exact hkick (K + 1) (by omega) ⟨hgt, Nat.lt_of_not_ge hlt⟩
    have hgrow : ∀ j : ℕ, n₁ + j ≤ c ^ (j + K + 1) := by
      intro j
      induction j with
      | zero => simpa using hfirst
      | succ j ih =>
        have hpos : 1 ≤ c ^ (j + K + 1) := Nat.one_le_pow _ _ (by omega)
        have hstep : c ^ (j + 1 + K + 1) = c ^ (j + K + 1) * c := by
          rw [show j + 1 + K + 1 = (j + K + 1) + 1 by omega, pow_succ]
        rw [hstep]
        nlinarith
    have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
    have hinv_lt1 : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb_gt1
    have hgeom : Summable (fun j : ℕ => ((b : ℝ)⁻¹) ^ (n₁ - n) * ((b : ℝ)⁻¹) ^ j) :=
      (summable_geometric_of_lt_one (by positivity) hinv_lt1).mul_left _
    have htail_sum : Summable (fun j : ℕ => (b : ℝ) ^ n * f (j + K + 1)) :=
      ((summable_nat_add_iff K).mpr hsum).mul_left _
    rw [← tsum_mul_left]
    have hterm_le : ∀ j : ℕ,
        (b : ℝ) ^ n * f (j + K + 1) ≤ ((b : ℝ)⁻¹) ^ (n₁ - n) * ((b : ℝ)⁻¹) ^ j := by
      intro j
      have hj : n₁ + j ≤ c ^ (j + K + 1) := hgrow j
      have hc_ge1 : (1 : ℝ) ≤ ((c ^ (j + K + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_pow (j + K + 1) c (by omega)
      have hpow_ge : (b : ℝ) ^ (n₁ + j) ≤ (b : ℝ) ^ (c ^ (j + K + 1)) :=
        pow_le_pow_right₀ hb_gt1.le hj
      have hden_ge : (b : ℝ) ^ (n₁ + j) ≤
          ((c ^ (j + K + 1) : ℕ) : ℝ) * (b : ℝ) ^ (c ^ (j + K + 1)) := by
        calc
          (b : ℝ) ^ (n₁ + j) = 1 * (b : ℝ) ^ (n₁ + j) := (one_mul _).symm
          _ ≤ ((c ^ (j + K + 1) : ℕ) : ℝ) * (b : ℝ) ^ (c ^ (j + K + 1)) :=
              mul_le_mul hc_ge1 hpow_ge (by positivity) (by positivity)
      have hfrac : (b : ℝ) ^ n * f (j + K + 1) ≤ (b : ℝ) ^ n / (b : ℝ) ^ (n₁ + j) := by
        simp only [f]
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (pow_nonneg hb_pos.le n) (by positivity) hden_ge
      have heq_rhs : (b : ℝ) ^ n / (b : ℝ) ^ (n₁ + j) =
          ((b : ℝ)⁻¹) ^ (n₁ - n) * ((b : ℝ)⁻¹) ^ j := by
        have hadd : n₁ + j = n + ((n₁ - n) + j) := by omega
        rw [hadd, pow_add, pow_add, inv_pow, inv_pow]
        field_simp [hb_pos.ne']
      exact hfrac.trans_eq heq_rhs
    have htsum_le := htail_sum.tsum_le_tsum hterm_le hgeom
    conv_rhs at htsum_le =>
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hinv_lt1]
    have hinv_le_half : (b : ℝ)⁻¹ ≤ (1 : ℝ) / 2 := by
      have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hb2
    have hgeo_le2 : (1 - (b : ℝ)⁻¹)⁻¹ ≤ 2 := by
      have hpos : (1 : ℝ) / 2 ≤ 1 - (b : ℝ)⁻¹ := by linarith
      calc
        (1 - (b : ℝ)⁻¹)⁻¹ ≤ ((1 : ℝ) / 2)⁻¹ := inv_anti₀ (by norm_num) hpos
        _ = 2 := by norm_num
    calc
      ∑' j : ℕ, (b : ℝ) ^ n * f (j + K + 1)
        ≤ ((b : ℝ)⁻¹) ^ (n₁ - n) * (1 - (b : ℝ)⁻¹)⁻¹ := htsum_le
      _ ≤ ((b : ℝ)⁻¹) ^ (n₁ - n) * 2 :=
          mul_le_mul_of_nonneg_left hgeo_le2 (by positivity)
      _ = 2 * ((b : ℝ)⁻¹) ^ (n₁ - n) := mul_comm _ _

private lemma multiStonehamSum_split_bound {b : ℕ} (hb : 2 ≤ b) {s : ℕ} (c : Fin s → ℕ)
    (hc : ∀ r, 2 ≤ c r) {n₀ n₁ n : ℕ} (hn₀ : 1 ≤ n₀)
    (hlo : n₀ ≤ n) (hhi : n < n₁)
    (hkick : ∀ r : Fin s, ∀ k : ℕ, 1 ≤ k → ¬ (n₀ < (c r) ^ k ∧ (c r) ^ k < n₁)) :
    |(b : ℝ) ^ n * multiStonehamSum b c -
      (b : ℝ) ^ (n - n₀) * (prefixRat b c n₀ : ℝ)| ≤
      2 * (s : ℝ) * ((b : ℝ)⁻¹) ^ (n₁ - n) := by
  have hpref_cast : (prefixRat b c n₀ : ℝ) =
      ∑ r : Fin s, ∑ k ∈ Finset.Icc 1 (Nat.log (c r) n₀),
        ((b : ℝ) ^ (n₀ - (c r) ^ k)) / (((c r) ^ k : ℕ) : ℝ) := by
    simp only [prefixRat]
    push_cast
    rfl
  have hdiff :
      (b : ℝ) ^ n * multiStonehamSum b c - (b : ℝ) ^ (n - n₀) * (prefixRat b c n₀ : ℝ) =
        ∑ r : Fin s, ((b : ℝ) ^ n * stonehamConst b (c r) -
          (b : ℝ) ^ (n - n₀) *
            ∑ k ∈ Finset.Icc 1 (Nat.log (c r) n₀),
              ((b : ℝ) ^ (n₀ - (c r) ^ k)) / (((c r) ^ k : ℕ) : ℝ)) := by
    rw [multiStonehamSum, hpref_cast, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hdiff]
  have hnn : 0 ≤ ∑ r : Fin s, ((b : ℝ) ^ n * stonehamConst b (c r) -
      (b : ℝ) ^ (n - n₀) *
        ∑ k ∈ Finset.Icc 1 (Nat.log (c r) n₀),
          ((b : ℝ) ^ (n₀ - (c r) ^ k)) / (((c r) ^ k : ℕ) : ℝ)) :=
    Finset.sum_nonneg fun r _ =>
      (stonehamConst_split_bound hb (hc r) hn₀ hlo hhi (hkick r)).1
  rw [abs_of_nonneg hnn]
  calc
    ∑ r : Fin s, ((b : ℝ) ^ n * stonehamConst b (c r) -
        (b : ℝ) ^ (n - n₀) *
          ∑ k ∈ Finset.Icc 1 (Nat.log (c r) n₀),
            ((b : ℝ) ^ (n₀ - (c r) ^ k)) / (((c r) ^ k : ℕ) : ℝ))
      ≤ ∑ _r : Fin s, (2 * ((b : ℝ)⁻¹) ^ (n₁ - n)) :=
        Finset.sum_le_sum fun r _ =>
          (stonehamConst_split_bound hb (hc r) hn₀ hlo hhi (hkick r)).2
    _ = 2 * (s : ℝ) * ((b : ℝ)⁻¹) ^ (n₁ - n) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### Asymptotic helpers for `Nat.log` and `Real.rpow` -/

private lemma nat_log_le_div_log {a N : ℕ} (ha : 2 ≤ a) (hN : 1 ≤ N) :
    (Nat.log a N : ℝ) ≤ Real.log (N : ℝ) / Real.log (a : ℝ) := by
  have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos ha_gt1
  rw [le_div_iff₀ hloga]
  have hpow : (a : ℝ) ^ (Nat.log a N) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self a (by omega)
  have h := Real.log_le_log (pow_pos (by positivity) _) hpow
  rwa [Real.log_pow] at h

private lemma eventually_log_le_rpow (α : ℝ) (hα : 0 < α) :
    ∀ᶠ N : ℕ in Filter.atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ α := by
  have ht : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ α) Filter.atTop (nhds 0) := by
    have ho := isLittleO_log_rpow_atTop hα
    exact ho.tendsto_div_nhds_zero
  have htN : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ) ^ α)
      Filter.atTop (nhds 0) := ht.comp tendsto_natCast_atTop_atTop
  have hev := htN.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < (N : ℝ) ^ α := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN1) α
  exact ((div_lt_one hNpos).mp hN).le

private lemma tendsto_nat_rpow_neg_zero {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-α)) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun x : ℝ => x ^ (-α)) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop hα
  exact h.comp tendsto_natCast_atTop_atTop

/-! ### Weyl-sum convergence and main normality theorems -/

private theorem tendsto_weyl_multiStonehamSum (b : ℕ) (hb : 2 ≤ b) {s : ℕ} (hs : 1 ≤ s)
    (c : Fin s → ℕ) (hc : ∀ r, 2 ≤ c r ∧ Nat.Coprime (c r) b)
    (hindep : PairwiseMultIndep c) (h : ℕ) (hh : 0 < h) :
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ n ∈ Finset.range N,
          eCircle ((h : ℝ) * ((b : ℝ) ^ n * multiStonehamSum b c))) / (N : ℂ))
      Filter.atTop (nhds 0) := by
  let S : Finset ℕ := primeSupport c
  have hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b := primeSupport_spec b c hc
  obtain ⟨N_dom, γ, c_low, hN_dom_ge1, hγ_pos, hc_low_pos, hDom⟩ :=
    strict_slope_dominance_no_cancellation b hs c hc hindep h hh
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  let δ : ℝ := (1 : ℝ) / (2 * (s : ℝ))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨σ, hσ_pos, C, hC_pos, hPS⟩ :=
    incomplete_geom_expSum_power_saving b hb S hS δ hδ_pos
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  let c_low' : ℝ := c_low * ((1 : ℝ) / 2) ^ γ
  have hc_low'_pos : 0 < c_low' := by positivity
  let K_err : ℝ := 4 * Real.pi * (h : ℝ) * (s : ℝ)
  let K_main : ℝ := C * c_low' ^ (-σ)
  let A_log : ℝ := (s : ℝ) / Real.log 2 + 1
  let B_log : ℝ := 2 / Real.log (b : ℝ) + 4
  have hA_pos : 0 < A_log := by positivity
  have hB_pos : 0 < B_log := by positivity
  let upper : ℕ → ℝ := fun N =>
    (N : ℝ) ^ (-(1 : ℝ) / 2) +
      (A_log * B_log) * (N : ℝ) ^ (-(3 : ℝ) / 16) +
      K_err * (N : ℝ) ^ (-(2 : ℝ)) +
      K_main * (N : ℝ) ^ (-(γ * σ / 2))
  have hupper_tendsto : Filter.Tendsto upper Filter.atTop (nhds 0) := by
    have ht1 :
        Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2)) Filter.atTop (nhds 0) := by
      simpa only [neg_div] using tendsto_nat_rpow_neg_zero (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
    have ht2 : Filter.Tendsto (fun N : ℕ => (A_log * B_log) * (N : ℝ) ^ (-(3 : ℝ) / 16))
        Filter.atTop (nhds 0) := by
      have h0 := tendsto_nat_rpow_neg_zero (by norm_num : (0 : ℝ) < (3 : ℝ) / 16)
      simpa only [neg_div, mul_zero] using h0.const_mul (A_log * B_log)
    have ht3 : Filter.Tendsto (fun N : ℕ => K_err * (N : ℝ) ^ (-(2 : ℝ)))
        Filter.atTop (nhds 0) := by
      have h0 := tendsto_nat_rpow_neg_zero (by norm_num : (0 : ℝ) < 2)
      simpa only [mul_zero] using h0.const_mul K_err
    have ht4 : Filter.Tendsto (fun N : ℕ => K_main * (N : ℝ) ^ (-(γ * σ / 2)))
        Filter.atTop (nhds 0) := by
      have h0 := tendsto_nat_rpow_neg_zero (by positivity : (0 : ℝ) < γ * σ / 2)
      simpa only [mul_zero] using h0.const_mul K_main
    have hsum := ((ht1.add ht2).add ht3).add ht4
    simpa only [upper, add_zero] using hsum
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hupper_tendsto
  have hev_log :
      ∀ᶠ N : ℕ in Filter.atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 16) :=
    eventually_log_le_rpow ((1 : ℝ) / 16) (by norm_num)
  have hev_N0 :
      ∀ᶠ N : ℕ in Filter.atTop, (N_dom : ℝ) + 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)).comp
        tendsto_natCast_atTop_atTop
    exact ht.eventually (Filter.eventually_ge_atTop ((N_dom : ℝ) + 1))
  have hev_gap : ∀ᶠ N : ℕ in Filter.atTop,
      (2 / Real.log (b : ℝ) + 3) * (N : ℝ) ^ ((1 : ℝ) / 2) ≤
        (N : ℝ) ^ ((3 : ℝ) / 4) := by
    have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 4))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)).comp
        tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (Filter.eventually_ge_atTop (2 / Real.log (b : ℝ) + 3)),
      Filter.eventually_ge_atTop 1] with N hN hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hmul : (2 / Real.log (b : ℝ) + 3) * (N : ℝ) ^ ((1 : ℝ) / 2) ≤
        (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    rw [← Real.rpow_add hNpos] at hmul
    convert hmul using 2
    norm_num
  filter_upwards [hev_log, hev_N0, hev_gap, Filter.eventually_ge_atTop 4]
    with N hlogN hN_dom_ev hgap_ev hN4
  have hN1 : 1 ≤ N := by omega
  have hNge1_R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  let N₀ : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 2))
  let L_min : ℕ := Nat.ceil ((N : ℝ) ^ ((3 : ℝ) / 4))
  let Δ : ℕ := 2 * Nat.log b N + 2
  have hN0_le_rpow : (N₀ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Nat.floor_le (by positivity)
  have hN0_le_N : N₀ ≤ N := by
    have h1 : (N₀ : ℝ) ≤ (N : ℝ) := by
      calc
        (N₀ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := hN0_le_rpow
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNge1_R (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast h1
  have hN0_ge_dom : N_dom ≤ N₀ := by
    have hlt : (N : ℝ) ^ ((1 : ℝ) / 2) < (N₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have : (N_dom : ℝ) ≤ (N₀ : ℝ) := by linarith
    exact_mod_cast this
  have hN0_ge_half : ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N₀ : ℝ) := by
    have h4 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have hN4_R : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      have hsqrt : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      calc
        (2 : ℝ) = (4 : ℝ) ^ ((1 : ℝ) / 2) := hsqrt.symm
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (by norm_num) hN4_R (by norm_num)
    have hlt : (N : ℝ) ^ ((1 : ℝ) / 2) < (N₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hΔ_le : (Δ : ℝ) ≤ (2 / Real.log (b : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 16) + 2 := by
    have hlogb_le := nat_log_le_div_log hb hN1
    have h1 : (Nat.log b N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 16) / Real.log (b : ℝ) :=
      hlogb_le.trans (div_le_div_of_nonneg_right hlogN hlogb_pos.le)
    have hrew : 2 * ((N : ℝ) ^ ((1 : ℝ) / 16) / Real.log (b : ℝ)) =
        (2 / Real.log (b : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 16) := by ring
    simp only [Δ]
    push_cast
    linarith
  have hLmin_le : (L_min : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hΔ_plus_half_le_Lmin : (Δ : ℝ) + (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (L_min : ℝ) := by
    have h16_le_half : (N : ℝ) ^ ((1 : ℝ) / 16) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hNge1_R (by norm_num)
    have h1_le_half : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow hNge1_R (by norm_num)
    have hle1 : (Δ : ℝ) + (N : ℝ) ^ ((1 : ℝ) / 2) ≤
        (2 / Real.log (b : ℝ) + 3) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have hmul : (2 / Real.log (b : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 16) ≤
          (2 / Real.log (b : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left h16_le_half (by positivity)
      linarith
    exact (hle1.trans hgap_ev).trans (Nat.le_ceil _)
  have hb_inv_Δ : ((b : ℝ)⁻¹) ^ Δ ≤ (N : ℝ) ^ (-(2 : ℝ)) := by
    have hlt : N < b ^ (Nat.log b N + 1) := Nat.lt_pow_succ_log_self (by omega) N
    have hsq : N ^ 2 ≤ b ^ Δ := by
      have h1 : N ^ 2 ≤ (b ^ (Nat.log b N + 1)) ^ 2 := Nat.pow_le_pow_left hlt.le 2
      rw [← pow_mul] at h1
      simpa only [Δ, mul_comm 2, add_mul, one_mul] using h1
    have hsqR : (N : ℝ) ^ 2 ≤ (b : ℝ) ^ Δ := by exact_mod_cast hsq
    rw [inv_pow, Real.rpow_neg hNpos.le, Real.rpow_two]
    exact inv_anti₀ (by positivity) hsqR
  let kicks : Finset ℕ := Finset.univ.biUnion
    (fun r : Fin s => (Finset.Icc 1 (Nat.log (c r) N)).image (fun k => (c r) ^ k))
  have hkicks_card : kicks.card ≤ s * Nat.log 2 N := by
    calc
      kicks.card
        ≤ ∑ r : Fin s, ((Finset.Icc 1 (Nat.log (c r) N)).image (fun k => (c r) ^ k)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ r : Fin s, (Finset.Icc 1 (Nat.log (c r) N)).card :=
          Finset.sum_le_sum fun r _ => Finset.card_image_le
      _ ≤ ∑ _r : Fin s, Nat.log 2 N := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [Nat.card_Icc]
          have hlog_le : Nat.log (c r) N ≤ Nat.log 2 N := by
            refine Nat.le_log_of_pow_le (by norm_num) ?_
            exact (Nat.pow_le_pow_left (hc r).1 _).trans (Nat.pow_log_le_self (c r) (by omega))
          omega
      _ = s * Nat.log 2 N := by simp
  let L_kicks : List ℕ := (kicks.filter (fun m => N₀ < m ∧ m < N)).sort (· ≤ ·)
  have hL_sorted : L_kicks.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort (kicks.filter (fun m => N₀ < m ∧ m < N)) (· ≤ ·)
    have hnd := Finset.sort_nodup (kicks.filter (fun m => N₀ < m ∧ m < N)) (· ≤ ·)
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    have hne_fin : (⟨i, hi⟩ : Fin L_kicks.length) ≠ ⟨j, hj⟩ := by
      intro heq
      exact hij.ne (Fin.mk.inj heq)
    exact lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
      ((List.nodup_iff_injective_getElem.mp hnd).ne hne_fin)
  have hL_bounds : ∀ x ∈ L_kicks, N₀ < x ∧ x < N := by
    intro x hx
    exact (Finset.mem_filter.mp ((Finset.mem_sort _).mp hx)).2
  have hL_len : L_kicks.length ≤ s * Nat.log 2 N := by
    have h1 : L_kicks.length = (kicks.filter (fun m => N₀ < m ∧ m < N)).card :=
      Finset.length_sort _
    rw [h1]
    exact (Finset.card_filter_le _ _).trans hkicks_card
  let blocks : List (ℕ × ℕ) := intervalBlocks N₀ L_kicks N
  let f : ℕ → ℂ := fun n => eCircle ((h : ℝ) * ((b : ℝ) ^ n * multiStonehamSum b c))
  let E_N : ℝ := K_err * (N : ℝ) ^ (-(2 : ℝ)) + K_main * (N : ℝ) ^ (-(γ * σ / 2))
  have hE_nonneg : 0 ≤ E_N := by positivity
  have hblock_bound : ∀ p ∈ blocks,
      ‖∑ n ∈ Finset.Ico p.1 p.2, f n‖ ≤
        (L_min : ℝ) + (Δ : ℝ) + ((p.2 - p.1 : ℕ) : ℝ) * E_N := by
    intro p hp
    obtain ⟨hn₀_ge, hp_le, hn₁_le, hno_kick_L⟩ :=
      intervalBlocks_mem_spec N₀ L_kicks N hN0_le_N hL_sorted hL_bounds p hp
    set n₀ : ℕ := p.1
    set n₁ : ℕ := p.2
    by_cases hshort : n₁ - n₀ < L_min
    · calc
        ‖∑ n ∈ Finset.Ico n₀ n₁, f n‖
          ≤ ∑ n ∈ Finset.Ico n₀ n₁, ‖f n‖ := norm_sum_le _ _
        _ = ((n₁ - n₀ : ℕ) : ℝ) := by simp [f, norm_eCircle_aux]
        _ ≤ (L_min : ℝ) := by exact_mod_cast hshort.le
        _ ≤ (L_min : ℝ) + (Δ : ℝ) + ((n₁ - n₀ : ℕ) : ℝ) * E_N := by
            have h1 : 0 ≤ (Δ : ℝ) := Nat.cast_nonneg _
            have h2 : 0 ≤ ((n₁ - n₀ : ℕ) : ℝ) * E_N :=
              mul_nonneg (Nat.cast_nonneg _) hE_nonneg
            linarith
    · have hlong : L_min ≤ n₁ - n₀ := Nat.le_of_not_lt hshort
      have hΔ_le_Lmin : Δ ≤ L_min := by
        have : (Δ : ℝ) ≤ (L_min : ℝ) := by
          have : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by positivity
          linarith
        exact_mod_cast this
      have hsplit_pt_lo : n₀ ≤ n₁ - Δ := by omega
      have hsplit_pt_hi : n₁ - Δ ≤ n₁ := by omega
      rw [← Finset.sum_Ico_consecutive f hsplit_pt_lo hsplit_pt_hi]
      have htail_norm : ‖∑ n ∈ Finset.Ico (n₁ - Δ) n₁, f n‖ ≤ (Δ : ℝ) := by
        calc
          ‖∑ n ∈ Finset.Ico (n₁ - Δ) n₁, f n‖
            ≤ ∑ n ∈ Finset.Ico (n₁ - Δ) n₁, ‖f n‖ := norm_sum_le _ _
          _ = ((n₁ - (n₁ - Δ) : ℕ) : ℝ) := by simp [f, norm_eCircle_aux]
          _ ≤ (Δ : ℝ) := by exact_mod_cast (show n₁ - (n₁ - Δ) ≤ Δ by omega)
      have hn₀_dom : N_dom ≤ n₀ := hN0_ge_dom.trans hn₀_ge
      have hn₀_ge1 : 1 ≤ n₀ := hN_dom_ge1.trans hn₀_dom
      obtain ⟨hM_ge1, hM_cop, hM_smooth, hM_le_n₀s, hM_ge_low⟩ := hDom n₀ hn₀_dom
      set qh : ℚ := (h : ℚ) * prefixRat b c n₀
      set a : ℤ := qh.num
      set M : ℕ := qh.den
      set L : ℕ := (n₁ - Δ) - n₀
      have hL_le_len : L ≤ n₁ - n₀ := by omega
      have hL_ge_half : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (L : ℝ) := by
        have h1 : (L_min : ℝ) - (Δ : ℝ) ≤ (L : ℝ) := by
          have hnat : L_min - Δ ≤ L := by omega
          have hR : ((L_min - Δ : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hnat
          rwa [Nat.cast_sub hΔ_le_Lmin] at hR
        linarith
      have hM_le_Ns : (M : ℝ) ≤ (N : ℝ) ^ s := by
        have h1 : M ≤ N ^ s :=
          hM_le_n₀s.trans (Nat.pow_le_pow_left (hp_le.trans hn₁_le) s)
        exact_mod_cast h1
      have hM_δ_le_L : (M : ℝ) ^ δ ≤ (L : ℝ) := by
        calc
          (M : ℝ) ^ δ ≤ ((N : ℝ) ^ s) ^ δ :=
            Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_Ns hδ_pos.le
          _ = (N : ℝ) ^ ((s : ℝ) * δ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
          _ = (N : ℝ) ^ ((1 : ℝ) / 2) := by
            congr 1
            simp only [δ]
            field_simp [hs_pos.ne']
          _ ≤ (L : ℝ) := hL_ge_half
      have hM_low_N : c_low' * (N : ℝ) ^ (γ / 2) ≤ (M : ℝ) := by
        have hn₀_half : ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (n₀ : ℝ) :=
          hN0_ge_half.trans (by exact_mod_cast hn₀_ge)
        calc
          c_low' * (N : ℝ) ^ (γ / 2)
            = c_low * (((1 : ℝ) / 2) ^ γ * ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ γ) := by
              rw [← Real.rpow_mul hNpos.le]
              simp only [c_low']
              ring_nf
          _ = c_low * (((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2)) ^ γ := by
              rw [Real.mul_rpow (by norm_num) (by positivity)]
          _ ≤ c_low * (n₀ : ℝ) ^ γ :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) hn₀_half hγ_pos.le) hc_low_pos.le
          _ ≤ (M : ℝ) := hM_ge_low
      have hM_neg_σ : (M : ℝ) ^ (-σ) ≤ c_low' ^ (-σ) * (N : ℝ) ^ (-(γ * σ / 2)) := by
        have h1 : (M : ℝ) ^ (-σ) ≤ (c_low' * (N : ℝ) ^ (γ / 2)) ^ (-σ) := by
          rw [Real.rpow_neg (Nat.cast_nonneg M), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity)
            (Real.rpow_le_rpow (by positivity) hM_low_N hσ_pos.le)
        rw [Real.mul_rpow hc_low'_pos.le (by positivity), ← Real.rpow_mul hNpos.le] at h1
        have hexp : γ / 2 * -σ = -(γ * σ / 2) := by ring
        rwa [hexp] at h1
      have hkick_free : ∀ r : Fin s, ∀ k : ℕ, 1 ≤ k →
          ¬ (n₀ < (c r) ^ k ∧ (c r) ^ k < n₁) := by
        intro r k hk ⟨hgt, hlt⟩
        have hlt_N : (c r) ^ k ≤ N := (hlt.le.trans hn₁_le)
        have hk_le : k ≤ Nat.log (c r) N :=
          Nat.le_log_of_pow_le (by have := (hc r).1; omega) hlt_N
        have hmem_kicks : (c r) ^ k ∈ kicks :=
          Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hk_le⟩, rfl⟩⟩
        have hmem_L : (c r) ^ k ∈ L_kicks := by
          rw [Finset.mem_sort]
          exact Finset.mem_filter.mpr
            ⟨hmem_kicks, lt_of_le_of_lt hn₀_ge hgt, lt_of_lt_of_le hlt hn₁_le⟩
        exact hno_kick_L ((c r) ^ k) hmem_L ⟨hgt, hlt⟩
      let g : ℕ → ℂ := fun n => eCircle ((a : ℝ) * (b : ℝ) ^ (n - n₀) / (M : ℝ))
      let sf : ℂ := ∑ n ∈ Finset.Ico n₀ (n₁ - Δ), f n
      let sg : ℂ := ∑ n ∈ Finset.Ico n₀ (n₁ - Δ), g n
      have hdiff_sum : ‖sf - sg‖ ≤ (L : ℝ) * (K_err * (N : ℝ) ^ (-(2 : ℝ))) := by
        simp only [sf, sg]
        rw [← Finset.sum_sub_distrib]
        calc
          ‖∑ n ∈ Finset.Ico n₀ (n₁ - Δ), (f n - g n)‖
            ≤ ∑ n ∈ Finset.Ico n₀ (n₁ - Δ), ‖f n - g n‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Ico n₀ (n₁ - Δ), (K_err * (N : ℝ) ^ (-(2 : ℝ))) := by
              refine Finset.sum_le_sum fun n hn => ?_
              obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn
              have hn_lt_n₁ : n < n₁ := lt_of_lt_of_le hn_hi hsplit_pt_hi
              have harg_g : (a : ℝ) * (b : ℝ) ^ (n - n₀) / (M : ℝ) =
                  (h : ℝ) * ((b : ℝ) ^ (n - n₀) * (prefixRat b c n₀ : ℝ)) := by
                have hcast : (qh : ℝ) = (a : ℝ) / (M : ℝ) := Rat.cast_def qh
                have hmul : (qh : ℝ) = (h : ℝ) * (prefixRat b c n₀ : ℝ) := by
                  simp only [qh, Rat.cast_mul, Rat.cast_natCast]
                rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ← hcast, hmul]
                ring
              have hsub_le :
                  |(h : ℝ) * ((b : ℝ) ^ n * multiStonehamSum b c) -
                    (a : ℝ) * (b : ℝ) ^ (n - n₀) / (M : ℝ)| ≤
                    (h : ℝ) * (2 * (s : ℝ) * ((b : ℝ)⁻¹) ^ Δ) := by
                rw [harg_g, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg h)]
                have hsp := multiStonehamSum_split_bound hb c (fun r => (hc r).1)
                  hn₀_ge1 hn_lo hn_lt_n₁ hkick_free
                have hΔ_le_gap : Δ ≤ n₁ - n := by omega
                have hpow_le : ((b : ℝ)⁻¹) ^ (n₁ - n) ≤ ((b : ℝ)⁻¹) ^ Δ :=
                  pow_le_pow_of_le_one (by positivity)
                    (inv_le_one_of_one_le₀ hb_gt1.le) hΔ_le_gap
                exact mul_le_mul_of_nonneg_left
                  (hsp.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity)))
                  (Nat.cast_nonneg h)
              calc
                ‖f n - g n‖
                  ≤ 2 * Real.pi *
                      |(h : ℝ) * ((b : ℝ) ^ n * multiStonehamSum b c) -
                        (a : ℝ) * (b : ℝ) ^ (n - n₀) / (M : ℝ)| :=
                    norm_eCircle_sub_le _ _
                _ ≤ 2 * Real.pi * ((h : ℝ) * (2 * (s : ℝ) * ((b : ℝ)⁻¹) ^ Δ)) :=
                    mul_le_mul_of_nonneg_left hsub_le (by positivity)
                _ = K_err * ((b : ℝ)⁻¹) ^ Δ := by simp only [K_err]; ring
                _ ≤ K_err * (N : ℝ) ^ (-(2 : ℝ)) :=
                    mul_le_mul_of_nonneg_left hb_inv_Δ (by positivity)
          _ = (L : ℝ) * (K_err * (N : ℝ) ^ (-(2 : ℝ))) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hg_sum : ‖sg‖ ≤ (L : ℝ) * (K_main * (N : ℝ) ^ (-(γ * σ / 2))) := by
        simp only [sg]
        rw [Finset.sum_Ico_eq_sum_range]
        have hreindex :
            ∑ j ∈ Finset.range L, g (n₀ + j) =
              ∑ j ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ j / (M : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [g, Nat.add_sub_cancel_left]
        rw [hreindex]
        calc
          ‖∑ j ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ j / (M : ℝ))‖
            ≤ C * (L : ℝ) * (M : ℝ) ^ (-σ) :=
              hPS M hM_ge1 hM_smooth a hM_cop L hM_δ_le_L
          _ ≤ C * (L : ℝ) * (c_low' ^ (-σ) * (N : ℝ) ^ (-(γ * σ / 2))) :=
              mul_le_mul_of_nonneg_left hM_neg_σ (by positivity)
          _ = (L : ℝ) * (K_main * (N : ℝ) ^ (-(γ * σ / 2))) := by
              simp only [K_main]; ring
      have hmain_norm : ‖sf‖ ≤ ((n₁ - n₀ : ℕ) : ℝ) * E_N := by
        have htri : ‖sf‖ ≤ ‖sf - sg‖ + ‖sg‖ := by
          simpa only [sub_add_cancel] using norm_add_le (sf - sg) sg
        have hL_R : (L : ℝ) ≤ ((n₁ - n₀ : ℕ) : ℝ) := by exact_mod_cast hL_le_len
        calc
          ‖sf‖
            ≤ (L : ℝ) * (K_err * (N : ℝ) ^ (-(2 : ℝ))) +
                (L : ℝ) * (K_main * (N : ℝ) ^ (-(γ * σ / 2))) :=
              htri.trans (add_le_add hdiff_sum hg_sum)
          _ = (L : ℝ) * E_N := by simp only [E_N]; ring
          _ ≤ ((n₁ - n₀ : ℕ) : ℝ) * E_N := mul_le_mul_of_nonneg_right hL_R hE_nonneg
      calc
        ‖sf + ∑ n ∈ Finset.Ico (n₁ - Δ) n₁, f n‖
          ≤ ‖sf‖ + ‖∑ n ∈ Finset.Ico (n₁ - Δ) n₁, f n‖ := norm_add_le _ _
        _ ≤ ((n₁ - n₀ : ℕ) : ℝ) * E_N + (Δ : ℝ) := add_le_add hmain_norm htail_norm
        _ ≤ (L_min : ℝ) + (Δ : ℝ) + ((n₁ - n₀ : ℕ) : ℝ) * E_N := by
            have : (0 : ℝ) ≤ (L_min : ℝ) := Nat.cast_nonneg _
            linarith
  have hrange_split : ∑ n ∈ Finset.range N, f n =
      (∑ n ∈ Finset.range N₀, f n) + ∑ n ∈ Finset.Ico N₀ N, f n := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      Finset.sum_Ico_consecutive f (Nat.zero_le N₀) hN0_le_N]
  have hprefix_norm : ‖∑ n ∈ Finset.range N₀, f n‖ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    calc
      ‖∑ n ∈ Finset.range N₀, f n‖
        ≤ ∑ n ∈ Finset.range N₀, ‖f n‖ := norm_sum_le _ _
      _ = (N₀ : ℝ) := by simp [f, norm_eCircle_aux]
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := hN0_le_rpow
  have hblocks_norm :
      ‖∑ n ∈ Finset.Ico N₀ N, f n‖ ≤
        (blocks.length : ℝ) * ((L_min : ℝ) + (Δ : ℝ)) + (N : ℝ) * E_N := by
    rw [intervalBlocks_sum_Ico f N₀ L_kicks N hN0_le_N hL_sorted hL_bounds]
    have h1 := norm_list_sum_le (blocks.map (fun p => ∑ n ∈ Finset.Ico p.1 p.2, f n))
    rw [List.map_map] at h1
    let g_blk : ℕ × ℕ → ℝ :=
      fun p => (L_min : ℝ) + (Δ : ℝ) + ((p.2 - p.1 : ℕ) : ℝ) * E_N
    have h2 : (blocks.map (fun p => ‖∑ n ∈ Finset.Ico p.1 p.2, f n‖)).sum ≤
        (blocks.map g_blk).sum :=
      list_sum_le_of_forall blocks _ _ hblock_bound
    have h3 : (blocks.map g_blk).sum =
        (blocks.length : ℝ) * ((L_min : ℝ) + (Δ : ℝ)) +
          (((blocks.map (fun p => p.2 - p.1)).sum : ℕ) : ℝ) * E_N := by
      clear h1 h2 hblock_bound
      induction blocks with
      | nil => simp
      | cons p ps ih =>
        simp only [g_blk, List.map_cons, List.sum_cons, List.length_cons,
          Nat.cast_add, Nat.cast_one]
        rw [ih]
        ring
    have hsum_len : (blocks.map (fun p => p.2 - p.1)).sum = N - N₀ :=
      intervalBlocks_sum_lengths N₀ L_kicks N hN0_le_N hL_sorted hL_bounds
    have hlen_le_N : (((blocks.map (fun p => p.2 - p.1)).sum : ℕ) : ℝ) ≤ (N : ℝ) := by
      rw [hsum_len]
      exact_mod_cast Nat.sub_le N N₀
    calc
      ‖(blocks.map (fun p => ∑ n ∈ Finset.Ico p.1 p.2, f n)).sum‖
        ≤ (blocks.map (fun p => ‖∑ n ∈ Finset.Ico p.1 p.2, f n‖)).sum := h1
      _ ≤ (blocks.map g_blk).sum := h2
      _ = (blocks.length : ℝ) * ((L_min : ℝ) + (Δ : ℝ)) +
            (((blocks.map (fun p => p.2 - p.1)).sum : ℕ) : ℝ) * E_N := h3
      _ ≤ (blocks.length : ℝ) * ((L_min : ℝ) + (Δ : ℝ)) + (N : ℝ) * E_N :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hlen_le_N hE_nonneg)
  have hblocks_len_le : (blocks.length : ℝ) ≤ A_log * (N : ℝ) ^ ((1 : ℝ) / 16) := by
    have hbl : blocks.length ≤ s * Nat.log 2 N + 1 := by
      rw [intervalBlocks_length]
      omega
    have hblR : (blocks.length : ℝ) ≤ (s : ℝ) * (Nat.log 2 N : ℝ) + 1 := by
      exact_mod_cast hbl
    have hlog2_le : (Nat.log 2 N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 16) / Real.log 2 :=
      (nat_log_le_div_log (le_refl 2) hN1).trans (div_le_div_of_nonneg_right hlogN hlog2_pos.le)
    have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 16) :=
      Real.one_le_rpow hNge1_R (by norm_num)
    calc
      (blocks.length : ℝ)
        ≤ (s : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 16) / Real.log 2) + 1 := by
          linarith [mul_le_mul_of_nonneg_left hlog2_le hs_pos.le]
      _ ≤ ((s : ℝ) / Real.log 2) * (N : ℝ) ^ ((1 : ℝ) / 16) +
            1 * (N : ℝ) ^ ((1 : ℝ) / 16) := by
          have : (s : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 16) / Real.log 2) =
              ((s : ℝ) / Real.log 2) * (N : ℝ) ^ ((1 : ℝ) / 16) := by ring
          linarith
      _ = A_log * (N : ℝ) ^ ((1 : ℝ) / 16) := by simp only [A_log]; ring
  have hLmin_Δ_le : (L_min : ℝ) + (Δ : ℝ) ≤ B_log * (N : ℝ) ^ ((3 : ℝ) / 4) := by
    have h16_le : (N : ℝ) ^ ((1 : ℝ) / 16) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hNge1_R (by norm_num)
    have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow hNge1_R (by norm_num)
    have hmul : (2 / Real.log (b : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 16) ≤
        (2 / Real.log (b : ℝ)) * (N : ℝ) ^ ((3 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left h16_le (by positivity)
    calc
      (L_min : ℝ) + (Δ : ℝ)
        ≤ (N : ℝ) ^ ((3 : ℝ) / 4) + 1 +
            ((2 / Real.log (b : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 16) + 2) :=
          add_le_add hLmin_le hΔ_le
      _ ≤ (N : ℝ) ^ ((3 : ℝ) / 4) + (2 / Real.log (b : ℝ)) * (N : ℝ) ^ ((3 : ℝ) / 4) +
            3 * (N : ℝ) ^ ((3 : ℝ) / 4) := by linarith
      _ = B_log * (N : ℝ) ^ ((3 : ℝ) / 4) := by simp only [B_log]; ring
  have hmid_prod : (blocks.length : ℝ) * ((L_min : ℝ) + (Δ : ℝ)) ≤
      (A_log * B_log) * (N : ℝ) ^ ((13 : ℝ) / 16) := by
    calc
      (blocks.length : ℝ) * ((L_min : ℝ) + (Δ : ℝ))
        ≤ (A_log * (N : ℝ) ^ ((1 : ℝ) / 16)) * (B_log * (N : ℝ) ^ ((3 : ℝ) / 4)) :=
          mul_le_mul hblocks_len_le hLmin_Δ_le (by positivity) (by positivity)
      _ = (A_log * B_log) * ((N : ℝ) ^ ((1 : ℝ) / 16) * (N : ℝ) ^ ((3 : ℝ) / 4)) := by ring
      _ = (A_log * B_log) * (N : ℝ) ^ ((13 : ℝ) / 16) := by
          rw [← Real.rpow_add hNpos]
          congr 2
          norm_num
  have htotal : ‖∑ n ∈ Finset.range N, f n‖ ≤
      (N : ℝ) ^ ((1 : ℝ) / 2) + (A_log * B_log) * (N : ℝ) ^ ((13 : ℝ) / 16) +
        (N : ℝ) * E_N := by
    rw [hrange_split]
    calc
      ‖(∑ n ∈ Finset.range N₀, f n) + ∑ n ∈ Finset.Ico N₀ N, f n‖
        ≤ ‖∑ n ∈ Finset.range N₀, f n‖ + ‖∑ n ∈ Finset.Ico N₀ N, f n‖ :=
          norm_add_le _ _
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) +
            ((blocks.length : ℝ) * ((L_min : ℝ) + (Δ : ℝ)) + (N : ℝ) * E_N) :=
          add_le_add hprefix_norm hblocks_norm
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) + (A_log * B_log) * (N : ℝ) ^ ((13 : ℝ) / 16) +
            (N : ℝ) * E_N := by linarith
  rw [norm_div, Complex.norm_natCast]
  calc
    ‖∑ n ∈ Finset.range N, f n‖ / (N : ℝ)
      ≤ ((N : ℝ) ^ ((1 : ℝ) / 2) + (A_log * B_log) * (N : ℝ) ^ ((13 : ℝ) / 16) +
          (N : ℝ) * E_N) / (N : ℝ) :=
        div_le_div_of_nonneg_right htotal hNpos.le
    _ = (N : ℝ) ^ ((1 : ℝ) / 2) / (N : ℝ) +
          (A_log * B_log) * ((N : ℝ) ^ ((13 : ℝ) / 16) / (N : ℝ)) + E_N := by
        field_simp [hNpos.ne']
    _ = upper N := by
        have hd1 : (N : ℝ) ^ ((1 : ℝ) / 2) / (N : ℝ) = (N : ℝ) ^ (-(1 : ℝ) / 2) := by
          calc
            (N : ℝ) ^ ((1 : ℝ) / 2) / (N : ℝ)
              = (N : ℝ) ^ ((1 : ℝ) / 2) / (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (N : ℝ) ^ (((1 : ℝ) / 2) - 1) := (Real.rpow_sub hNpos _ _).symm
            _ = (N : ℝ) ^ (-(1 : ℝ) / 2) := by congr 1; norm_num
        have hd2 : (N : ℝ) ^ ((13 : ℝ) / 16) / (N : ℝ) = (N : ℝ) ^ (-(3 : ℝ) / 16) := by
          calc
            (N : ℝ) ^ ((13 : ℝ) / 16) / (N : ℝ)
              = (N : ℝ) ^ ((13 : ℝ) / 16) / (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (N : ℝ) ^ (((13 : ℝ) / 16) - 1) := (Real.rpow_sub hNpos _ _).symm
            _ = (N : ℝ) ^ (-(3 : ℝ) / 16) := by congr 1; norm_num
        rw [hd1, hd2]
        simp only [upper, E_N]
        ring

/-- **Unconditional base-`b` normality of multi-prime Stoneham sums**:
For every base `b ≥ 2` and every nonempty finite family `c : Fin s → ℕ` of pairwise
multiplicatively independent integers `c r ≥ 2` coprime to `b`, the additive Stoneham sum
`multiStonehamSum b c = ∑ r : Fin s, α_{b, c r}` is normal in base `b`. -/
theorem isNormalInBase_multiStonehamSum (b : ℕ) (hb : 2 ≤ b) {s : ℕ} (hs : 1 ≤ s)
    (c : Fin s → ℕ) (hc : ∀ r, 2 ≤ c r ∧ Nat.Coprime (c r) b)
    (hindep : PairwiseMultIndep c) :
    IsNormalInBase b (multiStonehamSum b c) := by
  apply isEquidistributed_of_weyl_criterion_pos
  intro h hh
  refine (tendsto_weyl_multiStonehamSum b hb hs c hc hindep h hh).congr fun N => ?_
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [eCircle, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

/-- Every multi-prime Stoneham sum with pairwise multiplicatively independent `c r ≥ 2` coprime
to `b ≥ 2` is disjunctive in base `b`. -/
theorem isDisjunctive_multiStonehamSum (b : ℕ) (hb : 2 ≤ b) {s : ℕ} (hs : 1 ≤ s)
    (c : Fin s → ℕ) (hc : ∀ r, 2 ≤ c r ∧ Nat.Coprime (c r) b)
    (hindep : PairwiseMultIndep c) :
    IsDisjunctive b (multiStonehamSum b c) :=
  isDisjunctive_of_isNormalInBase b hb _ (multiStonehamSum_nonneg b c)
    (isNormalInBase_multiStonehamSum b hb hs c hc hindep)

/-- Single-term Stoneham normality: `α_{b, c}` is normal in base `b` whenever `b ≥ 2`, `c ≥ 2`,
and `Nat.Coprime c b`. -/
theorem isNormalInBase_stonehamConst (b c : ℕ) (hb : 2 ≤ b)
    (hc : 2 ≤ c ∧ Nat.Coprime c b) :
    IsNormalInBase b (stonehamConst b c) := by
  have h := isNormalInBase_multiStonehamSum b hb (le_refl 1) (fun _ : Fin 1 => c)
    (fun _ => hc) (fun r₁ r₂ hne => absurd (Subsingleton.elim r₁ r₂) hne)
  simpa only [multiStonehamSum, Fin.sum_univ_one] using h

/-- Single-term Stoneham disjunctivity: `α_{b, c}` is disjunctive in base `b` whenever `b ≥ 2`,
`c ≥ 2`, and `Nat.Coprime c b`. -/
theorem isDisjunctive_stonehamConst (b c : ℕ) (hb : 2 ≤ b)
    (hc : 2 ≤ c ∧ Nat.Coprime c b) :
    IsDisjunctive b (stonehamConst b c) :=
  isDisjunctive_of_isNormalInBase b hb _ (stonehamConst_nonneg b c)
    (isNormalInBase_stonehamConst b c hb hc)

/-- Two-term additive Stoneham normality: `α_{b, c₁} + α_{b, c₂}` is normal in base `b`
whenever `b ≥ 2`, `c₁, c₂ ≥ 2` are coprime to `b`, and `c₁, c₂` are multiplicatively
independent. -/
theorem isNormalInBase_stoneham_add (b c₁ c₂ : ℕ) (hb : 2 ≤ b)
    (hc₁ : 2 ≤ c₁ ∧ Nat.Coprime c₁ b) (hc₂ : 2 ≤ c₂ ∧ Nat.Coprime c₂ b)
    (hindep : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → c₁ ^ u ≠ c₂ ^ v) :
    IsNormalInBase b (stonehamConst b c₁ + stonehamConst b c₂) := by
  let c : Fin 2 → ℕ := ![c₁, c₂]
  have hc : ∀ r : Fin 2, 2 ≤ c r ∧ Nat.Coprime (c r) b := by
    intro r
    fin_cases r <;> simpa [c]
  have hi : PairwiseMultIndep c := by
    intro r₁ r₂ hne u v hu hv
    fin_cases r₁ <;> fin_cases r₂
    · exact absurd rfl hne
    · exact hindep u v hu hv
    · exact (hindep v u hv hu).symm
    · exact absurd rfl hne
  have h := isNormalInBase_multiStonehamSum b hb (by norm_num : 1 ≤ 2) c hc hi
  simpa only [multiStonehamSum, Fin.sum_univ_two, c, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons] using h

/-- Two-term additive Stoneham disjunctivity: `α_{b, c₁} + α_{b, c₂}` is disjunctive in
base `b` whenever `b ≥ 2`, `c₁, c₂ ≥ 2` are coprime to `b`, and `c₁, c₂` are
multiplicatively independent. -/
theorem isDisjunctive_stoneham_add (b c₁ c₂ : ℕ) (hb : 2 ≤ b)
    (hc₁ : 2 ≤ c₁ ∧ Nat.Coprime c₁ b) (hc₂ : 2 ≤ c₂ ∧ Nat.Coprime c₂ b)
    (hindep : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → c₁ ^ u ≠ c₂ ^ v) :
    IsDisjunctive b (stonehamConst b c₁ + stonehamConst b c₂) :=
  isDisjunctive_of_isNormalInBase b hb _
    (add_nonneg (stonehamConst_nonneg b c₁) (stonehamConst_nonneg b c₂))
    (isNormalInBase_stoneham_add b c₁ c₂ hb hc₁ hc₂ hindep)

end PiDisjunctivity.Stoneham
