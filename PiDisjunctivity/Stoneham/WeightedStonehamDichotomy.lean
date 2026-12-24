/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.Stoneham.MultiStonehamNormal
import PiDisjunctivity.Stoneham.PlateauHelpers
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Sharp dichotomy for positive-weighted multi-prime Stoneham sums

This module establishes both halves of the sharp dichotomy for positive integer linear combinations
`weightedMultiStonehamSum b w c = ∑ r : Fin s, (w r : ℝ) * stonehamConst b (c r)`:

1. **Positive half (`PairwiseMultIndep` and arbitrary prime-power dependent bases):**
   - `isNormalInBase_weighted_multiStonehamSum` & `isDisjunctive_weighted_multiStonehamSum`:
     unconditional base-`b` normality and disjunctivity for arbitrary positive integer weights
     `w r ≥ 1` and pairwise multiplicatively independent bases `c r ≥ 2` coprime to `b ≥ 2`.
   - `isNormalInBase_weighted_primePower_stonehamSum` &
     `isDisjunctive_weighted_primePower_stonehamSum`: unconditional base-`b` normality and
     disjunctivity for arbitrary positive integer weights `w r ≥ 1` and prime-power bases
     `c r = (p r) ^ (a r)` with `(p r).Prime`, `1 ≤ a r`, `Nat.Coprime (p r) b`—with **no**
     `PairwiseMultIndep` hypothesis.
2. **Negative half (explicit composite-base counterexample at `b = 2, g = 247 = 13 * 19`):**
   - `counterexample247`: explicit 4-term positive-weighted sum of base-`2` Stoneham constants with
     bases `247, 247^2, 247^3, 247^6` whose rational prefix sums at `247 ^ (6 * m)` collapse to
     exact integers for every `m ≥ 1`.
   - `baseDigit_counterexample247_eq_zero`: every binary digit of `counterexample247` in
     `[247 ^ (6 * m), 247 ^ (6 * m + 1))` is `0`.
   - `not_isNormalInBase_counterexample247` and
     `exists_pos_weighted_multiStoneham_not_isNormalInBase`:
     disproof of base-`2` normality, showing that `PairwiseMultIndep` is sharp between prime-power
     and composite bases.
-/

public section

namespace PiDisjunctivity.Stoneham

open scoped Real

/-! ### Core definition and basic properties -/

/-- Positive-integer-weighted multi-prime Stoneham sum
`∑ r : Fin s, (w r : ℝ) * stonehamConst b (c r)`. -/
@[expose] noncomputable def weightedMultiStonehamSum (b : ℕ) {s : ℕ}
    (w c : Fin s → ℕ) : ℝ :=
  ∑ r : Fin s, (w r : ℝ) * stonehamConst b (c r)

/-- Every nonnegative-weighted multi-prime Stoneham sum is nonnegative. -/
theorem weightedMultiStonehamSum_nonneg (b : ℕ) {s : ℕ} (w c : Fin s → ℕ) :
    0 ≤ weightedMultiStonehamSum b w c :=
  Finset.sum_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg _) (stonehamConst_nonneg b (c r))

/-! ### Shared weighted prefix rational sum, tail bounds, and Weyl-sum convergence engine -/

private def weightedPrimeSupport {s : ℕ} (c : Fin s → ℕ) : Finset ℕ :=
  Finset.univ.biUnion (fun r : Fin s => (c r).primeFactors)

private lemma weightedPrimeSupport_nonempty {s : ℕ} (hs : 1 ≤ s) (c : Fin s → ℕ)
    (hc : ∀ r, 2 ≤ c r) : (weightedPrimeSupport c).Nonempty := by
  let r₀ : Fin s := ⟨0, hs⟩
  have hne : (c r₀).primeFactors.Nonempty :=
    Nat.nonempty_primeFactors.mpr (by have := hc r₀; omega)
  obtain ⟨p, hp⟩ := hne
  exact ⟨p, Finset.mem_biUnion.mpr ⟨r₀, Finset.mem_univ _, hp⟩⟩

private lemma weightedPrimeSupport_spec (b : ℕ) {s : ℕ} (c : Fin s → ℕ)
    (hcop : ∀ r, Nat.Coprime (c r) b) :
    ∀ p ∈ weightedPrimeSupport c, p.Prime ∧ p.Coprime b := by
  intro p hp
  obtain ⟨r, _, hpr⟩ := Finset.mem_biUnion.mp hp
  exact ⟨Nat.prime_of_mem_primeFactors hpr,
    (hcop r).coprime_dvd_left (Nat.dvd_of_mem_primeFactors hpr)⟩

private def weightedPrefixRat (b : ℕ) {s : ℕ} (w c : Fin s → ℕ) (n₀ : ℕ) : ℚ :=
  ∑ r : Fin s, (w r : ℚ) * ∑ k ∈ Finset.Icc 1 (Nat.log (c r) n₀),
    ((b : ℚ) ^ (n₀ - (c r) ^ k)) / (((c r) ^ k : ℕ) : ℚ)

private lemma weightedPrefixRat_den_dvd_prod (b : ℕ) {s : ℕ} (w c : Fin s → ℕ)
    (hc : ∀ r, 2 ≤ c r) (hcop : ∀ r, Nat.Coprime (c r) b) (n₀ : ℕ) :
    (weightedPrefixRat b w c n₀).den ∣ ∏ r : Fin s, (c r) ^ (Nat.log (c r) n₀) := by
  set D : ℕ := ∏ r : Fin s, (c r) ^ (Nat.log (c r) n₀)
  refine rat_sum_den_dvd Finset.univ _ D fun r _ => ?_
  refine dvd_trans (rat_mul_nat_den_dvd (w r) _) ?_
  refine rat_sum_den_dvd (Finset.Icc 1 (Nat.log (c r) n₀)) _ D fun k hk => ?_
  rw [rat_pow_div_pow_den (by have := hc r; omega) (hcop r)]
  have hk_le : k ≤ Nat.log (c r) n₀ := (Finset.mem_Icc.mp hk).2
  exact dvd_trans (Nat.pow_dvd_pow (c r) hk_le) (Finset.dvd_prod_of_mem _ (Finset.mem_univ r))

private lemma weighted_prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime)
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

private lemma weighted_prod_log_pow_smooth {s : ℕ} (c : Fin s → ℕ) (n₀ : ℕ) :
    ∀ p : ℕ, p.Prime → p ∣ (∏ r : Fin s, (c r) ^ (Nat.log (c r) n₀)) →
      p ∈ weightedPrimeSupport c := by
  intro p hp hdvd
  obtain ⟨r, _, hpr⟩ := weighted_prime_dvd_finset_prod hp Finset.univ _ hdvd
  have hpc : p ∣ c r := hp.dvd_of_dvd_pow hpr
  have hcr_ne : c r ≠ 0 := by
    intro h0
    rw [h0, Nat.log_zero_left, pow_zero] at hpr
    exact hp.not_dvd_one hpr
  exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Nat.mem_primeFactors.mpr ⟨hp, hpc, hcr_ne⟩⟩

private lemma weighted_prod_log_pow_le {s : ℕ} (c : Fin s → ℕ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    (∏ r : Fin s, (c r) ^ (Nat.log (c r) n₀)) ≤ n₀ ^ s := by
  calc
    (∏ r : Fin s, (c r) ^ (Nat.log (c r) n₀))
      ≤ ∏ _r : Fin s, n₀ :=
        Finset.prod_le_prod fun r _ => Nat.pow_log_le_self (c r) (by omega)
    _ = n₀ ^ s := by simp

/-- Refined tail bound for a single Stoneham constant on a kick-free interval `[n₀, n₁)`,
retaining the `1 / c ^ (Nat.log c n₀ + 1)` denominator factor. -/
private lemma stonehamConst_split_bound_sharp {b c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c)
    {n₀ n₁ n : ℕ} (hn₀ : 1 ≤ n₀) (hlo : n₀ ≤ n) (hhi : n < n₁)
    (hkick : ∀ k : ℕ, 1 ≤ k → ¬ (n₀ < c ^ k ∧ c ^ k < n₁)) :
    let pref : ℝ := ∑ k ∈ Finset.Icc 1 (Nat.log c n₀),
      ((b : ℝ) ^ (n₀ - c ^ k)) / (((c ^ k : ℕ) : ℝ))
    0 ≤ (b : ℝ) ^ n * stonehamConst b c - (b : ℝ) ^ (n - n₀) * pref ∧
    (b : ℝ) ^ n * stonehamConst b c - (b : ℝ) ^ (n - n₀) * pref ≤
      (2 / (((c ^ (Nat.log c n₀ + 1) : ℕ) : ℝ))) * ((b : ℝ)⁻¹) ^ (n₁ - n) := by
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
    set D : ℝ := ((c ^ (K + 1) : ℕ) : ℝ)
    have hD_pos : 0 < D := by
      change (0 : ℝ) < ((c ^ (K + 1) : ℕ) : ℝ)
      exact_mod_cast pow_pos (show 0 < c by omega) (K + 1)
    have hgeom : Summable (fun j : ℕ => (D⁻¹ * ((b : ℝ)⁻¹) ^ (n₁ - n)) * ((b : ℝ)⁻¹) ^ j) :=
      (summable_geometric_of_lt_one (by positivity) hinv_lt1).mul_left _
    have htail_sum : Summable (fun j : ℕ => (b : ℝ) ^ n * f (j + K + 1)) :=
      ((summable_nat_add_iff K).mpr hsum).mul_left _
    rw [← tsum_mul_left]
    have hterm_le : ∀ j : ℕ,
        (b : ℝ) ^ n * f (j + K + 1) ≤ (D⁻¹ * ((b : ℝ)⁻¹) ^ (n₁ - n)) * ((b : ℝ)⁻¹) ^ j := by
      intro j
      have hj : n₁ + j ≤ c ^ (j + K + 1) := hgrow j
      have hc_ge : D ≤ ((c ^ (j + K + 1) : ℕ) : ℝ) := by
        change ((c ^ (K + 1) : ℕ) : ℝ) ≤ ((c ^ (j + K + 1) : ℕ) : ℝ)
        exact_mod_cast Nat.pow_le_pow_right (show 0 < c by omega) (by omega : K + 1 ≤ j + K + 1)
      have hpow_ge : (b : ℝ) ^ (n₁ + j) ≤ (b : ℝ) ^ (c ^ (j + K + 1)) :=
        pow_le_pow_right₀ hb_gt1.le hj
      have hden_ge : D * (b : ℝ) ^ (n₁ + j) ≤
          ((c ^ (j + K + 1) : ℕ) : ℝ) * (b : ℝ) ^ (c ^ (j + K + 1)) :=
        mul_le_mul hc_ge hpow_ge (by positivity) (by positivity)
      have hfrac : (b : ℝ) ^ n * f (j + K + 1) ≤ (b : ℝ) ^ n / (D * (b : ℝ) ^ (n₁ + j)) := by
        simp only [f]
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (pow_nonneg hb_pos.le n) (by positivity) hden_ge
      have heq_rhs : (b : ℝ) ^ n / (D * (b : ℝ) ^ (n₁ + j)) =
          (D⁻¹ * ((b : ℝ)⁻¹) ^ (n₁ - n)) * ((b : ℝ)⁻¹) ^ j := by
        have hadd : n₁ + j = n + ((n₁ - n) + j) := by omega
        rw [hadd, pow_add, pow_add, inv_pow, inv_pow]
        field_simp [hb_pos.ne', hD_pos.ne']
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
        ≤ (D⁻¹ * ((b : ℝ)⁻¹) ^ (n₁ - n)) * (1 - (b : ℝ)⁻¹)⁻¹ := htsum_le
      _ ≤ (D⁻¹ * ((b : ℝ)⁻¹) ^ (n₁ - n)) * 2 :=
          mul_le_mul_of_nonneg_left hgeo_le2 (by positivity)
      _ = (2 / D) * ((b : ℝ)⁻¹) ^ (n₁ - n) := by ring

private lemma weightedMultiStonehamSum_split_bound {b : ℕ} (hb : 2 ≤ b) {s : ℕ}
    (w c : Fin s → ℕ) (hc : ∀ r, 2 ≤ c r) {n₀ n₁ n : ℕ} (hn₀ : 1 ≤ n₀)
    (hlo : n₀ ≤ n) (hhi : n < n₁)
    (hkick : ∀ r : Fin s, ∀ k : ℕ, 1 ≤ k → ¬ (n₀ < (c r) ^ k ∧ (c r) ^ k < n₁)) :
    |(b : ℝ) ^ n * weightedMultiStonehamSum b w c -
      (b : ℝ) ^ (n - n₀) * (weightedPrefixRat b w c n₀ : ℝ)| ≤
      2 * ((∑ r : Fin s, w r : ℕ) : ℝ) * ((b : ℝ)⁻¹) ^ (n₁ - n) := by
  have hpref_cast : (weightedPrefixRat b w c n₀ : ℝ) =
      ∑ r : Fin s, (w r : ℝ) * ∑ k ∈ Finset.Icc 1 (Nat.log (c r) n₀),
        ((b : ℝ) ^ (n₀ - (c r) ^ k)) / (((c r) ^ k : ℕ) : ℝ) := by
    simp only [weightedPrefixRat]
    push_cast
    rfl
  have hdiff :
      (b : ℝ) ^ n * weightedMultiStonehamSum b w c -
        (b : ℝ) ^ (n - n₀) * (weightedPrefixRat b w c n₀ : ℝ) =
        ∑ r : Fin s, (w r : ℝ) * ((b : ℝ) ^ n * stonehamConst b (c r) -
          (b : ℝ) ^ (n - n₀) *
            ∑ k ∈ Finset.Icc 1 (Nat.log (c r) n₀),
              ((b : ℝ) ^ (n₀ - (c r) ^ k)) / (((c r) ^ k : ℕ) : ℝ)) := by
    rw [weightedMultiStonehamSum, hpref_cast, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [hdiff]
  have hnn : 0 ≤ ∑ r : Fin s, (w r : ℝ) * ((b : ℝ) ^ n * stonehamConst b (c r) -
      (b : ℝ) ^ (n - n₀) *
        ∑ k ∈ Finset.Icc 1 (Nat.log (c r) n₀),
          ((b : ℝ) ^ (n₀ - (c r) ^ k)) / (((c r) ^ k : ℕ) : ℝ)) :=
    Finset.sum_nonneg fun r _ =>
      mul_nonneg (Nat.cast_nonneg _)
        (stonehamConst_split_bound_sharp hb (hc r) hn₀ hlo hhi (hkick r)).1
  rw [abs_of_nonneg hnn]
  calc
    ∑ r : Fin s, (w r : ℝ) * ((b : ℝ) ^ n * stonehamConst b (c r) -
        (b : ℝ) ^ (n - n₀) *
          ∑ k ∈ Finset.Icc 1 (Nat.log (c r) n₀),
            ((b : ℝ) ^ (n₀ - (c r) ^ k)) / (((c r) ^ k : ℕ) : ℝ))
      ≤ ∑ r : Fin s, (w r : ℝ) * (2 * ((b : ℝ)⁻¹) ^ (n₁ - n)) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hsp := (stonehamConst_split_bound_sharp hb (hc r) hn₀ hlo hhi (hkick r)).2
        have hD_ge1 : (1 : ℝ) ≤ (((c r) ^ (Nat.log (c r) n₀ + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_pow _ _ (by have := hc r; omega)
        have h2div : 2 / (((c r) ^ (Nat.log (c r) n₀ + 1) : ℕ) : ℝ) ≤ 2 :=
          div_le_self (by norm_num) hD_ge1
        exact mul_le_mul_of_nonneg_left
          (hsp.trans (mul_le_mul_of_nonneg_right h2div (by positivity)))
          (Nat.cast_nonneg _)
    _ = 2 * ((∑ r : Fin s, w r : ℕ) : ℝ) * ((b : ℝ)⁻¹) ^ (n₁ - n) := by
        rw [← Finset.sum_mul]
        push_cast
        ring

private lemma w_nat_log_le_div_log {a N : ℕ} (ha : 2 ≤ a) (hN : 1 ≤ N) :
    (Nat.log a N : ℝ) ≤ Real.log (N : ℝ) / Real.log (a : ℝ) := by
  have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos ha_gt1
  rw [le_div_iff₀ hloga]
  have hpow : (a : ℝ) ^ (Nat.log a N) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self a (by omega)
  have h := Real.log_le_log (pow_pos (by positivity) _) hpow
  rwa [Real.log_pow] at h

private lemma w_eventually_log_le_rpow (α : ℝ) (hα : 0 < α) :
    ∀ᶠ N : ℕ in Filter.atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ α := by
  have ht : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ α) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
  have htN : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ) ^ α)
      Filter.atTop (nhds 0) := ht.comp tendsto_natCast_atTop_atTop
  have hev := htN.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < (N : ℝ) ^ α := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN1) α
  exact ((div_lt_one hNpos).mp hN).le

private lemma w_tendsto_nat_rpow_neg_zero {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-α)) Filter.atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop

/-- Shared Weyl-sum convergence engine for weighted Stoneham sums given a power lower bound
on the reduced prefix denominators `(h * weightedPrefixRat b w c n₀).den`. -/
private theorem tendsto_weyl_weightedMultiStonehamSum_of_den_growth
    (b : ℕ) (hb : 2 ≤ b) {s : ℕ} (hs : 1 ≤ s) (w c : Fin s → ℕ)
    (hc : ∀ r, 2 ≤ c r) (hcop : ∀ r, Nat.Coprime (c r) b) (h : ℕ) (hh : 0 < h)
    (hden_growth : ∃ (N_dom : ℕ) (γ c_low : ℝ), 1 ≤ N_dom ∧ 0 < γ ∧ 0 < c_low ∧
      ∀ n₀ : ℕ, N_dom ≤ n₀ →
        let qh : ℚ := (h : ℚ) * weightedPrefixRat b w c n₀
        1 ≤ qh.den ∧
        Nat.Coprime qh.num.natAbs qh.den ∧
        (∀ p, p.Prime → p ∣ qh.den → p ∈ weightedPrimeSupport c) ∧
        qh.den ≤ n₀ ^ s ∧
        c_low * (n₀ : ℝ) ^ γ ≤ (qh.den : ℝ)) :
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ n ∈ Finset.range N,
          eCircle ((h : ℝ) * ((b : ℝ) ^ n * weightedMultiStonehamSum b w c))) / (N : ℂ))
      Filter.atTop (nhds 0) := by
  let S : Finset ℕ := weightedPrimeSupport c
  have hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b := weightedPrimeSupport_spec b c hcop
  obtain ⟨N_dom, γ, c_low, hN_dom_ge1, hγ_pos, hc_low_pos, hDom⟩ := hden_growth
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
  let W_tot : ℕ := ∑ r : Fin s, w r
  let K_err : ℝ := 4 * Real.pi * (h : ℝ) * (W_tot : ℝ)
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
      simpa only [neg_div] using w_tendsto_nat_rpow_neg_zero (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
    have ht2 : Filter.Tendsto (fun N : ℕ => (A_log * B_log) * (N : ℝ) ^ (-(3 : ℝ) / 16))
        Filter.atTop (nhds 0) := by
      have h0 := w_tendsto_nat_rpow_neg_zero (by norm_num : (0 : ℝ) < (3 : ℝ) / 16)
      simpa only [neg_div, mul_zero] using h0.const_mul (A_log * B_log)
    have ht3 : Filter.Tendsto (fun N : ℕ => K_err * (N : ℝ) ^ (-(2 : ℝ)))
        Filter.atTop (nhds 0) := by
      have h0 := w_tendsto_nat_rpow_neg_zero (by norm_num : (0 : ℝ) < 2)
      simpa only [mul_zero] using h0.const_mul K_err
    have ht4 : Filter.Tendsto (fun N : ℕ => K_main * (N : ℝ) ^ (-(γ * σ / 2)))
        Filter.atTop (nhds 0) := by
      have h0 := w_tendsto_nat_rpow_neg_zero (by positivity : (0 : ℝ) < γ * σ / 2)
      simpa only [mul_zero] using h0.const_mul K_main
    have hsum := ((ht1.add ht2).add ht3).add ht4
    simpa only [upper, add_zero] using hsum
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hupper_tendsto
  have hev_log :
      ∀ᶠ N : ℕ in Filter.atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 16) :=
    w_eventually_log_le_rpow ((1 : ℝ) / 16) (by norm_num)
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
    have hlogb_le := w_nat_log_le_div_log hb hN1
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
            exact (Nat.pow_le_pow_left (hc r) _).trans (Nat.pow_log_le_self (c r) (by omega))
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
  have hL_bounds : ∀ x ∈ L_kicks, N₀ < x ∧ x < N := fun x hx =>
    (Finset.mem_filter.mp ((Finset.mem_sort _).mp hx)).2
  have hL_len : L_kicks.length ≤ s * Nat.log 2 N := by
    rw [Finset.length_sort]
    exact (Finset.card_filter_le _ _).trans hkicks_card
  let blocks : List (ℕ × ℕ) := splitIntervals N₀ L_kicks N
  let f : ℕ → ℂ := fun n => eCircle ((h : ℝ) * ((b : ℝ) ^ n * weightedMultiStonehamSum b w c))
  let E_N : ℝ := K_err * (N : ℝ) ^ (-(2 : ℝ)) + K_main * (N : ℝ) ^ (-(γ * σ / 2))
  have hE_nonneg : 0 ≤ E_N := by positivity
  have hblock_bound : ∀ p ∈ blocks,
      ‖∑ n ∈ Finset.Ico p.1 p.2, f n‖ ≤
        (L_min : ℝ) + (Δ : ℝ) + ((p.2 - p.1 : ℕ) : ℝ) * E_N := by
    intro p hp
    obtain ⟨hn₀_ge, hp_le, hn₁_le, hno_kick_L⟩ :=
      splitIntervals_mem_props hN0_le_N L_kicks hL_sorted hL_bounds hp
    set n₀ : ℕ := p.1
    set n₁ : ℕ := p.2
    by_cases hshort : n₁ - n₀ < L_min
    · calc
        ‖∑ n ∈ Finset.Ico n₀ n₁, f n‖
          ≤ ∑ n ∈ Finset.Ico n₀ n₁, ‖f n‖ := norm_sum_le _ _
        _ = ((n₁ - n₀ : ℕ) : ℝ) := by simp [f, norm_eCircle]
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
          _ = ((n₁ - (n₁ - Δ) : ℕ) : ℝ) := by simp [f, norm_eCircle]
          _ ≤ (Δ : ℝ) := by exact_mod_cast (show n₁ - (n₁ - Δ) ≤ Δ by omega)
      have hn₀_dom : N_dom ≤ n₀ := hN0_ge_dom.trans hn₀_ge
      have hn₀_ge1 : 1 ≤ n₀ := hN_dom_ge1.trans hn₀_dom
      obtain ⟨hM_ge1, hM_cop, hM_smooth, hM_le_n₀s, hM_ge_low⟩ := hDom n₀ hn₀_dom
      set qh : ℚ := (h : ℚ) * weightedPrefixRat b w c n₀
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
        have hlt_N : (c r) ^ k ≤ N := hlt.le.trans hn₁_le
        have hk_le : k ≤ Nat.log (c r) N :=
          Nat.le_log_of_pow_le (by have := hc r; omega) hlt_N
        have hmem_kicks : (c r) ^ k ∈ kicks :=
          Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hk_le⟩, rfl⟩⟩
        have hmem_L : (c r) ^ k ∈ L_kicks := by
          rw [Finset.mem_sort]
          exact Finset.mem_filter.mpr
            ⟨hmem_kicks, lt_of_le_of_lt hn₀_ge hgt, lt_of_lt_of_le hlt hn₁_le⟩
        exact hno_kick_L ((c r) ^ k) hgt hlt hmem_L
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
                  (h : ℝ) * ((b : ℝ) ^ (n - n₀) * (weightedPrefixRat b w c n₀ : ℝ)) := by
                have hcast : (qh : ℝ) = (a : ℝ) / (M : ℝ) := Rat.cast_def qh
                have hmul : (qh : ℝ) = (h : ℝ) * (weightedPrefixRat b w c n₀ : ℝ) := by
                  simp only [qh, Rat.cast_mul, Rat.cast_natCast]
                rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ← hcast, hmul]
                ring
              have hsub_le :
                  |(h : ℝ) * ((b : ℝ) ^ n * weightedMultiStonehamSum b w c) -
                    (a : ℝ) * (b : ℝ) ^ (n - n₀) / (M : ℝ)| ≤
                    (h : ℝ) * (2 * (W_tot : ℝ) * ((b : ℝ)⁻¹) ^ Δ) := by
                rw [harg_g, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg h)]
                have hsp := weightedMultiStonehamSum_split_bound hb w c hc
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
                      |(h : ℝ) * ((b : ℝ) ^ n * weightedMultiStonehamSum b w c) -
                        (a : ℝ) * (b : ℝ) ^ (n - n₀) / (M : ℝ)| :=
                    norm_eCircle_sub_le _ _
                _ ≤ 2 * Real.pi * ((h : ℝ) * (2 * (W_tot : ℝ) * ((b : ℝ)⁻¹) ^ Δ)) :=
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
      _ = (N₀ : ℝ) := by simp [f, norm_eCircle]
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := hN0_le_rpow
  have hblocks_norm :
      ‖∑ n ∈ Finset.Ico N₀ N, f n‖ ≤
        (blocks.length : ℝ) * ((L_min : ℝ) + (Δ : ℝ)) + (N : ℝ) * E_N := by
    rw [sum_Ico_partition_by_list f hN0_le_N L_kicks hL_sorted hL_bounds]
    have h1 := norm_list_sum_le (blocks.map (fun p => ∑ n ∈ Finset.Ico p.1 p.2, f n))
    rw [List.map_map] at h1
    let g_blk : ℕ × ℕ → ℝ :=
      fun p => (L_min : ℝ) + (Δ : ℝ) + ((p.2 - p.1 : ℕ) : ℝ) * E_N
    have h2 : (blocks.map (fun p => ‖∑ n ∈ Finset.Ico p.1 p.2, f n‖)).sum ≤
        (blocks.map g_blk).sum :=
      list_sum_map_le blocks _ _ hblock_bound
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
      splitIntervals_sum_len_nat hN0_le_N L_kicks hL_sorted hL_bounds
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
      rw [splitIntervals_length]
      omega
    have hblR : (blocks.length : ℝ) ≤ (s : ℝ) * (Nat.log 2 N : ℝ) + 1 := by
      exact_mod_cast hbl
    have hlog2_le : (Nat.log 2 N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 16) / Real.log 2 :=
      (w_nat_log_le_div_log (le_refl 2) hN1).trans (div_le_div_of_nonneg_right hlogN hlog2_pos.le)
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

private theorem isNormalInBase_weightedMultiStonehamSum_of_den_growth
    (b : ℕ) (hb : 2 ≤ b) {s : ℕ} (hs : 1 ≤ s) (w c : Fin s → ℕ)
    (hc : ∀ r, 2 ≤ c r) (hcop : ∀ r, Nat.Coprime (c r) b)
    (hden : ∀ h : ℕ, 0 < h →
      ∃ (N_dom : ℕ) (γ c_low : ℝ), 1 ≤ N_dom ∧ 0 < γ ∧ 0 < c_low ∧
        ∀ n₀ : ℕ, N_dom ≤ n₀ →
          let qh : ℚ := (h : ℚ) * weightedPrefixRat b w c n₀
          1 ≤ qh.den ∧
          Nat.Coprime qh.num.natAbs qh.den ∧
          (∀ p, p.Prime → p ∣ qh.den → p ∈ weightedPrimeSupport c) ∧
          qh.den ≤ n₀ ^ s ∧
          c_low * (n₀ : ℝ) ^ γ ≤ (qh.den : ℝ)) :
    IsNormalInBase b (weightedMultiStonehamSum b w c) := by
  apply isEquidistributed_of_weyl_criterion_pos
  intro h hh
  refine (tendsto_weyl_weightedMultiStonehamSum_of_den_growth
    b hb hs w c hc hcop h hh (hden h hh)).congr fun N => ?_
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [eCircle, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

/-! ### Part 1A: Positive-weighted Stoneham normality under `PairwiseMultIndep` -/

private lemma weighted_strict_slope_dominance (b : ℕ) {s : ℕ} (hs : 1 ≤ s)
    (w c : Fin s → ℕ) (hw : ∀ r, 1 ≤ w r) (hc : ∀ r, 2 ≤ c r)
    (hcop : ∀ r, Nat.Coprime (c r) b) (hindep : PairwiseMultIndep c)
    (h : ℕ) (hh : 0 < h) :
    ∃ (N_dom : ℕ) (γ c_low : ℝ), 1 ≤ N_dom ∧ 0 < γ ∧ 0 < c_low ∧
      ∀ n₀ : ℕ, N_dom ≤ n₀ →
        let qh : ℚ := (h : ℚ) * weightedPrefixRat b w c n₀
        1 ≤ qh.den ∧
        Nat.Coprime qh.num.natAbs qh.den ∧
        (∀ p, p.Prime → p ∣ qh.den → p ∈ weightedPrimeSupport c) ∧
        qh.den ≤ n₀ ^ s ∧
        c_low * (n₀ : ℝ) ^ γ ≤ (qh.den : ℝ) := by
  obtain ⟨p, hpS⟩ := weightedPrimeSupport_nonempty hs c hc
  have hp : p.Prime := (weightedPrimeSupport_spec b c hcop p hpS).1
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hcr_pos : ∀ r : Fin s, (0 : ℝ) < (c r : ℝ) := fun r => by
    exact_mod_cast (show 0 < c r by have := hc r; omega)
  let slope : Fin s → ℝ := fun r => ((c r).factorization p : ℝ) / Real.log (c r : ℝ)
  have hlogc_pos : ∀ r : Fin s, 0 < Real.log (c r : ℝ) := fun r =>
    Real.log_pos (by exact_mod_cast (show 1 < c r by have := hc r; omega))
  have hslope_ne : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → p ∣ c r₁ → p ∣ c r₂ →
      slope r₁ ≠ slope r₂ := by
    intro r₁ r₂ hne hd₁ hd₂ heq
    set v₁ : ℕ := (c r₁).factorization p
    set v₂ : ℕ := (c r₂).factorization p
    have hv₁ : 1 ≤ v₁ := hp.factorization_pos_of_dvd (by have := hc r₁; omega) hd₁
    have hv₂ : 1 ≤ v₂ := hp.factorization_pos_of_dvd (by have := hc r₂; omega) hd₂
    have hcross : (v₁ : ℝ) * Real.log (c r₂ : ℝ) = (v₂ : ℝ) * Real.log (c r₁ : ℝ) := by
      have h1 := (div_eq_div_iff (hlogc_pos r₁).ne' (hlogc_pos r₂).ne').mp heq
      simpa only [v₁, v₂] using h1
    have hlog_eq : Real.log ((c r₂ : ℝ) ^ v₁) = Real.log ((c r₁ : ℝ) ^ v₂) := by
      rw [Real.log_pow, Real.log_pow]
      exact hcross
    have hpowR : (c r₂ : ℝ) ^ v₁ = (c r₁ : ℝ) ^ v₂ :=
      Real.log_injOn_pos (pow_pos (hcr_pos r₂) v₁) (pow_pos (hcr_pos r₁) v₂) hlog_eq
    have hpowN : (c r₂) ^ v₁ = (c r₁) ^ v₂ := by exact_mod_cast hpowR
    exact hindep r₂ r₁ hne.symm v₁ v₂ hv₁ hv₂ hpowN
  have huniv_ne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  obtain ⟨rStar, _, hrStar_max⟩ := Finset.exists_max_image Finset.univ slope huniv_ne
  obtain ⟨r₀, _, hpr₀⟩ := Finset.mem_biUnion.mp hpS
  have hslope_r₀_pos : 0 < slope r₀ := by
    have hv₀ : 0 < (c r₀).factorization p :=
      hp.factorization_pos_of_dvd (by have := hc r₀; omega) (Nat.dvd_of_mem_primeFactors hpr₀)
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
  have hμ'_nonneg : 0 ≤ μ' := by
    simp only [μ']
    split_ifs with hne
    · obtain ⟨r, hr⟩ := hne
      have h0 : 0 ≤ slope r := div_nonneg (Nat.cast_nonneg _) (hlogc_pos r).le
      exact h0.trans (Finset.le_max' _ _ (Finset.mem_image_of_mem slope hr))
    · exact le_rfl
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
  set vw : ℕ := (w rStar).factorization p
  let N_dom : ℕ :=
    max (c rStar) (Nat.ceil (Real.exp (((vStar : ℝ) + (vw : ℝ) + 1) / gap)) + 1)
  have hN_dom_ge1 : 1 ≤ N_dom := by
    have := hc rStar
    exact le_trans (by omega) (le_max_left _ _)
  let γ : ℝ := slope rStar * Real.log (p : ℝ)
  have hγ_pos : 0 < γ := mul_pos hslope_max_pos hlogp_pos
  let c_low : ℝ := ((p : ℝ) ^ (vStar + vw + h.factorization p))⁻¹
  have hc_low_pos : 0 < c_low := by positivity
  refine ⟨N_dom, γ, c_low, hN_dom_ge1, hγ_pos, hc_low_pos, fun n₀ hn₀ => ?_⟩
  have hn₀_ge1 : 1 ≤ n₀ := le_trans hN_dom_ge1 hn₀
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀_ge1
  set kStar : ℕ := Nat.log (c rStar) n₀
  have hkStar_ge1 : 1 ≤ kStar :=
    Nat.le_log_of_pow_le (by have := hc rStar; omega)
      (by simpa using le_trans (le_max_left _ _) hn₀)
  have hlog_n₀_gt : ((vStar : ℝ) + (vw : ℝ) + 1) / gap < Real.log (n₀ : ℝ) := by
    have hceil : Real.exp (((vStar : ℝ) + (vw : ℝ) + 1) / gap) < (n₀ : ℝ) := by
      have h1 : Real.exp (((vStar : ℝ) + (vw : ℝ) + 1) / gap) ≤
          (Nat.ceil (Real.exp (((vStar : ℝ) + (vw : ℝ) + 1) / gap)) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (Real.exp (((vStar : ℝ) + (vw : ℝ) + 1) / gap)) + 1 ≤ n₀ :=
        le_trans (le_max_right _ _) hn₀
      have h2R : (Nat.ceil (Real.exp (((vStar : ℝ) + (vw : ℝ) + 1) / gap)) : ℝ) + 1 ≤ (n₀ : ℝ) := by
        exact_mod_cast h2
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hceil
    rwa [Real.log_exp] at hlog
  have hgap_log : (vStar : ℝ) + (vw : ℝ) + 1 < gap * Real.log (n₀ : ℝ) := by
    have h1 := (div_lt_iff₀ hgap_pos).mp hlog_n₀_gt
    linarith
  have hkStar_log_gt : Real.log (n₀ : ℝ) < ((kStar : ℝ) + 1) * Real.log (c rStar : ℝ) := by
    have hlt_nat : n₀ < (c rStar) ^ (kStar + 1) :=
      Nat.lt_pow_succ_log_self (by have := hc rStar; omega) n₀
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
  have hlogn₀_nonneg : 0 ≤ Real.log (n₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hn₀_ge1)
  have hμ'_log_lt : μ' * Real.log (n₀ : ℝ) + (vw : ℝ) < (kStar : ℝ) * (vStar : ℝ) := by
    simp only [gap] at hgap_log
    linarith
  have hvw_lt_E : vw < kStar * vStar := by
    have h1 : 0 ≤ μ' * Real.log (n₀ : ℝ) := mul_nonneg hμ'_nonneg hlogn₀_nonneg
    have hR : (vw : ℝ) < ((kStar * vStar : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hR
  let term : Fin s → ℕ → ℚ := fun r k =>
    ((b : ℚ) ^ (n₀ - (c r) ^ k)) / (((c r) ^ k : ℕ) : ℚ)
  let blockSum : Fin s → ℚ := fun r => ∑ k ∈ Finset.Icc 1 (Nat.log (c r) n₀), term r k
  have hterm_fac : ∀ r : Fin s, ∀ k : ℕ,
      (term r k).den.factorization p = k * (c r).factorization p := by
    intro r k
    simp only [term]
    rw [rat_pow_div_pow_den (by have := hc r; omega) (hcop r),
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hE_pos : 0 < kStar * vStar := Nat.mul_pos hkStar_ge1 hvStar_pos
  have hsame_r :
      (∑ k ∈ (Finset.Icc 1 kStar).erase kStar, term rStar k).den.factorization p <
        kStar * vStar := by
    refine rat_sum_den_factorization_lt _ _ p (kStar * vStar) hE_pos fun k hk => ?_
    rw [hterm_fac rStar k]
    have hlt : k < kStar :=
      lt_of_le_of_ne (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk)).2 (Finset.ne_of_mem_erase hk)
    exact Nat.mul_lt_mul_of_pos_right hlt hvStar_pos
  have hrStar_unweighted : (blockSum rStar).den.factorization p = kStar * vStar := by
    have hk_mem : kStar ∈ Finset.Icc 1 kStar := Finset.mem_Icc.mpr ⟨hkStar_ge1, le_rfl⟩
    have hsp : blockSum rStar =
        term rStar kStar + ∑ k ∈ (Finset.Icc 1 kStar).erase kStar, term rStar k := by
      simp only [blockSum]
      exact (Finset.add_sum_erase (Finset.Icc 1 kStar) (term rStar) hk_mem).symm
    rw [hsp]
    have hmain : (term rStar kStar).den.factorization p = kStar * vStar := hterm_fac rStar kStar
    have hlt : (∑ k ∈ (Finset.Icc 1 kStar).erase kStar, term rStar k).den.factorization p <
        (term rStar kStar).den.factorization p := by
      rw [hmain]
      exact hsame_r
    exact (rat_add_den_factorization_eq_of_lt hlt).trans hmain
  have hrStar_weighted :
      kStar * vStar - vw ≤ ((w rStar : ℚ) * blockSum rStar).den.factorization p := by
    rw [← hrStar_unweighted]
    exact rat_mul_nat_den_factorization_ge (by have := hw rStar; omega) (blockSum rStar) p
  have hsub_pos : 0 < kStar * vStar - vw := by omega
  have hother_r : ∀ r : Fin s, r ≠ rStar →
      ((w r : ℚ) * blockSum r).den.factorization p < kStar * vStar - vw := by
    intro r hne
    have hle_unw :
        ((w r : ℚ) * blockSum r).den.factorization p ≤ (blockSum r).den.factorization p :=
      (Nat.factorization_le_iff_dvd ((w r : ℚ) * blockSum r).den_nz (blockSum r).den_nz).mpr
        (rat_mul_nat_den_dvd (w r) (blockSum r)) p
    refine lt_of_le_of_lt hle_unw ?_
    refine rat_sum_den_factorization_lt _ _ p (kStar * vStar - vw) hsub_pos fun k hk => ?_
    rw [hterm_fac r k]
    have hk_le : k ≤ Nat.log (c r) n₀ := (Finset.mem_Icc.mp hk).2
    have hpow_le : (c r) ^ k ≤ n₀ :=
      (Nat.pow_le_pow_right (by have := hc r; omega) hk_le).trans
        (Nat.pow_log_le_self (c r) (by omega))
    have hpow_leR : (c r : ℝ) ^ k ≤ (n₀ : ℝ) := by exact_mod_cast hpow_le
    have hlog_le : (k : ℝ) * Real.log (c r : ℝ) ≤ Real.log (n₀ : ℝ) := by
      have h1 := Real.log_le_log (pow_pos (hcr_pos r) k) hpow_leR
      rwa [Real.log_pow] at h1
    have hk_div : (k : ℝ) ≤ Real.log (n₀ : ℝ) / Real.log (c r : ℝ) :=
      (le_div_iff₀ (hlogc_pos r)).mpr hlog_le
    have hkv_le : (k : ℝ) * ((c r).factorization p : ℝ) ≤ μ' * Real.log (n₀ : ℝ) := by
      calc
        (k : ℝ) * ((c r).factorization p : ℝ)
          ≤ (Real.log (n₀ : ℝ) / Real.log (c r : ℝ)) * ((c r).factorization p : ℝ) :=
            mul_le_mul_of_nonneg_right hk_div (Nat.cast_nonneg _)
        _ = slope r * Real.log (n₀ : ℝ) := by simp only [slope]; ring
        _ ≤ μ' * Real.log (n₀ : ℝ) :=
            mul_le_mul_of_nonneg_right (hslope_le_μ' r hne) hlogn₀_nonneg
    have hlt_R : ((k * (c r).factorization p + vw : ℕ) : ℝ) < ((kStar * vStar : ℕ) : ℝ) := by
      push_cast
      linarith
    have hlt_N : k * (c r).factorization p + vw < kStar * vStar := by exact_mod_cast hlt_R
    omega
  have hrest_lt :
      (∑ r ∈ Finset.univ.erase rStar, (w r : ℚ) * blockSum r).den.factorization p <
        ((w rStar : ℚ) * blockSum rStar).den.factorization p := by
    have h1 := rat_sum_den_factorization_lt (Finset.univ.erase rStar)
      (fun r => (w r : ℚ) * blockSum r) p (kStar * vStar - vw) hsub_pos
      (fun r hr => hother_r r (Finset.ne_of_mem_erase hr))
    omega
  have hprefix_ge : kStar * vStar - vw ≤ (weightedPrefixRat b w c n₀).den.factorization p := by
    have hsp : weightedPrefixRat b w c n₀ =
        (w rStar : ℚ) * blockSum rStar +
          ∑ r ∈ Finset.univ.erase rStar, (w r : ℚ) * blockSum r := by
      unfold weightedPrefixRat
      exact (Finset.add_sum_erase Finset.univ (fun r => (w r : ℚ) * blockSum r)
        (Finset.mem_univ rStar)).symm
    rw [hsp, rat_add_den_factorization_eq_of_lt hrest_lt]
    exact hrStar_weighted
  set qh : ℚ := (h : ℚ) * weightedPrefixRat b w c n₀
  have hqh_dvd_prod : qh.den ∣ ∏ r : Fin s, (c r) ^ (Nat.log (c r) n₀) :=
    dvd_trans (rat_mul_nat_den_dvd h _) (weightedPrefixRat_den_dvd_prod b w c hc hcop n₀)
  have hprod_pos : 0 < ∏ r : Fin s, (c r) ^ (Nat.log (c r) n₀) :=
    Finset.prod_pos fun r _ => pow_pos (by have := hc r; omega) _
  refine ⟨qh.pos, qh.reduced, fun q hq hdvd =>
      weighted_prod_log_pow_smooth c n₀ q hq (dvd_trans hdvd hqh_dvd_prod),
    (Nat.le_of_dvd hprod_pos hqh_dvd_prod).trans (weighted_prod_log_pow_le c hn₀_ge1), ?_⟩
  have hqh_fac : kStar * vStar - vw - h.factorization p ≤ qh.den.factorization p := by
    have h1 : (weightedPrefixRat b w c n₀).den.factorization p - h.factorization p ≤
        qh.den.factorization p :=
      rat_mul_nat_den_factorization_ge hh (weightedPrefixRat b w c n₀) p
    omega
  have hp_pow_le_den : p ^ (kStar * vStar - vw - h.factorization p) ≤ qh.den :=
    (Nat.pow_le_pow_right hp.pos hqh_fac).trans (Nat.le_of_dvd qh.pos (Nat.ordProj_dvd qh.den p))
  have hn₀_rpow_le : (n₀ : ℝ) ^ γ ≤ (p : ℝ) ^ (kStar * vStar + vStar) := by
    rw [Real.rpow_def_of_pos hn₀_pos]
    have hexp_lt :
        Real.log (n₀ : ℝ) * γ < ((kStar * vStar + vStar : ℕ) : ℝ) * Real.log (p : ℝ) := by
      have h1 : slope rStar * Real.log (n₀ : ℝ) < (kStar : ℝ) * (vStar : ℝ) + (vStar : ℝ) := by
        linarith
      have h2 := mul_lt_mul_of_pos_right h1 hlogp_pos
      have h3 : Real.log (n₀ : ℝ) * γ =
          slope rStar * Real.log (n₀ : ℝ) * Real.log (p : ℝ) := by
        simp only [γ]; ring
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
      (qh.den : ℝ) * (p : ℝ) ^ (vStar + vw + h.factorization p) := by
    have h2 : (p : ℝ) ^ (kStar * vStar - vw - h.factorization p) ≤ (qh.den : ℝ) := by
      exact_mod_cast hp_pow_le_den
    calc
      (p : ℝ) ^ (kStar * vStar + vStar)
        ≤ (p : ℝ) ^ ((kStar * vStar - vw - h.factorization p) +
            (vStar + vw + h.factorization p)) :=
          pow_le_pow_right₀ hp_gt1.le (by omega)
      _ = (p : ℝ) ^ (kStar * vStar - vw - h.factorization p) *
            (p : ℝ) ^ (vStar + vw + h.factorization p) := pow_add _ _ _
      _ ≤ (qh.den : ℝ) * (p : ℝ) ^ (vStar + vw + h.factorization p) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
  have hmul : (n₀ : ℝ) ^ γ ≤ (qh.den : ℝ) * (p : ℝ) ^ (vStar + vw + h.factorization p) :=
    hn₀_rpow_le.trans hp_split
  simp only [c_low]
  rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

/-- **Unconditional base-`b` normality of positive-weighted multi-prime Stoneham sums** under
`PairwiseMultIndep`: for every `b ≥ 2`, `1 ≤ s`, positive weights `w r ≥ 1`, and pairwise
multiplicatively independent `c r ≥ 2` coprime to `b`, `weightedMultiStonehamSum b w c` is normal
in base `b`. -/
theorem isNormalInBase_weighted_multiStonehamSum (b : ℕ) (hb : 2 ≤ b) {s : ℕ} (hs : 1 ≤ s)
    (w c : Fin s → ℕ) (hw : ∀ r, 1 ≤ w r) (hc : ∀ r, 2 ≤ c r)
    (hcop : ∀ r, Nat.Coprime (c r) b) (hindep : PairwiseMultIndep c) :
    IsNormalInBase b (weightedMultiStonehamSum b w c) :=
  isNormalInBase_weightedMultiStonehamSum_of_den_growth b hb hs w c hc hcop
    (fun h hh => weighted_strict_slope_dominance b hs w c hw hc hcop hindep h hh)

/-- Every positive-weighted multi-prime Stoneham sum with pairwise multiplicatively independent
bases `c r ≥ 2` coprime to `b ≥ 2` is disjunctive in base `b`. -/
theorem isDisjunctive_weighted_multiStonehamSum (b : ℕ) (hb : 2 ≤ b) {s : ℕ} (hs : 1 ≤ s)
    (w c : Fin s → ℕ) (hw : ∀ r, 1 ≤ w r) (hc : ∀ r, 2 ≤ c r)
    (hcop : ∀ r, Nat.Coprime (c r) b) (hindep : PairwiseMultIndep c) :
    IsDisjunctive b (weightedMultiStonehamSum b w c) :=
  isDisjunctive_of_isNormalInBase b hb _ (weightedMultiStonehamSum_nonneg b w c)
    (isNormalInBase_weighted_multiStonehamSum b hb hs w c hw hc hcop hindep)

/-! ### Part 1B: Elementary lifting lemmas and prime-power dependent Stoneham normality -/

/-- Universal modular lifting step (works for ALL `p ≥ 1`, including `p = 2`, and ALL `k ≥ 1`):
if `x ≡ 1 [MOD p ^ k]`, then `x ^ p ≡ 1 [MOD p ^ (k + 1)]`. -/
private lemma modEq_one_pow_succ {p k x : ℕ} (hk : 1 ≤ k) (hx : x ≡ 1 [MOD p ^ k]) :
    x ^ p ≡ 1 [MOD p ^ (k + 1)] := by
  by_cases hx0 : x = 0
  · subst hx0
    have hdvd : p ^ k ∣ 1 := (Nat.modEq_zero_iff_dvd).mp hx.symm
    have hpk1 : p ^ k = 1 := Nat.eq_one_of_dvd_one hdvd
    have hp1 : p = 1 := by
      rcases eq_or_ne p 0 with rfl | hp0
      · rw [zero_pow (by omega)] at hpk1; omega
      · by_contra hne
        have hp2 : 2 ≤ p := by omega
        have : 2 ≤ p ^ k := by
          calc 2 ≤ p := hp2
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
        omega
    subst hp1
    simp [Nat.ModEq]
  · have h1le : 1 ≤ x := by omega
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' h1le).mp hx.symm
    have hx_eq : x = p ^ k * t + 1 := by omega
    rw [hx_eq, add_pow]
    have hdiv : p ^ (k + 1) ∣ ∑ j ∈ Finset.Ico 1 (p + 1),
        (p ^ k * t) ^ j * 1 ^ (p - j) * p.choose j := by
      refine Finset.dvd_sum fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      rcases eq_or_lt_of_le hj1 with rfl | hj2
      · simp only [pow_one, one_pow, mul_one, Nat.choose_one_right]
        refine ⟨t, ?_⟩
        rw [pow_succ]
        ring
      · have hkj : k + 1 ≤ k * j := by nlinarith
        have hdvd1 : p ^ (k + 1) ∣ p ^ (k * j) := Nat.pow_dvd_pow p hkj
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd1 _) _) _
    have hsplit : ∑ j ∈ Finset.range (p + 1),
        (p ^ k * t) ^ j * 1 ^ (p - j) * p.choose j =
        1 + ∑ j ∈ Finset.Ico 1 (p + 1),
          (p ^ k * t) ^ j * 1 ^ (p - j) * p.choose j := by
      have h0 : Finset.range (p + 1) = insert 0 (Finset.Ico 1 (p + 1)) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [h0, Finset.sum_insert (by simp)]
      simp
    simp only [Nat.cast_id]
    rw [hsplit]
    obtain ⟨q, hq⟩ := hdiv
    rw [hq, Nat.ModEq, Nat.add_mul_mod_self_left]

/-- Iterated universal lifting: if `x ≡ 1 [MOD p]`, then `x ^ (p ^ E) ≡ 1 [MOD p ^ (E + 1)]`
for every `E : ℕ`. -/
private lemma modEq_one_pow_prime_pow {p x : ℕ} (hx : x ≡ 1 [MOD p]) (E : ℕ) :
    x ^ (p ^ E) ≡ 1 [MOD p ^ (E + 1)] := by
  induction E with
  | zero => simpa only [pow_zero, pow_one, zero_add] using hx
  | succ E ih =>
    rw [pow_succ p E, pow_mul]
    exact modEq_one_pow_succ (by omega : 1 ≤ E + 1) ih

/-- Fermat's Little Theorem in `ℕ` (`Nat.ModEq` form) for every prime `p` (including `p = 2`)
and every `b` coprime to `p`. -/
private lemma pow_prime_sub_one_modEq_one {p b : ℕ} (hp : p.Prime) (hcop : p.Coprime b) :
    b ^ (p - 1) ≡ 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have hb_ne : (b : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp h0
    have hd1 : p ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl p) hdvd
      rwa [hcop.gcd_eq_one] at this
    exact hp.not_dvd_one hd1
  have hpow : (b : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hb_ne
  have hcast : ((b ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    simpa only [Nat.cast_pow, Nat.cast_one] using hpow
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast

/-- For every prime `p`, every `b` coprime to `p`, and every `E ≤ E₀`:
`b ^ (p ^ E₀ - p ^ E) ≡ 1 [MOD p ^ (E + 1)]` (uniformly covering both odd `p` and `p = 2`). -/
private lemma pow_prime_pow_sub_modEq_one {p b E E₀ : ℕ} (hp : p.Prime) (hcop : p.Coprime b)
    (hE : E ≤ E₀) :
    b ^ (p ^ E₀ - p ^ E) ≡ 1 [MOD p ^ (E + 1)] := by
  have hsub : p ^ E₀ - p ^ E = p ^ E * (p ^ (E₀ - E) - 1) := by
    have hpow : p ^ E₀ = p ^ E * p ^ (E₀ - E) := by rw [← pow_add, Nat.add_sub_of_le hE]
    rw [hpow, Nat.mul_sub_one]
  have hp1_dvd : (p - 1) ∣ (p ^ (E₀ - E) - 1) := by
    have hmod : p ≡ 1 [MOD p - 1] := by
      have hp2 : 2 ≤ p := hp.two_le
      rw [Nat.ModEq]
      conv_lhs => arg 1; rw [show p = (p - 1) + 1 by omega]
      rw [Nat.add_mod_left]
    have hpow : p ^ (E₀ - E) ≡ 1 [MOD p - 1] := by
      simpa only [one_pow] using hmod.pow (E₀ - E)
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).mp hpow.symm
  obtain ⟨m, hm⟩ := hp1_dvd
  have hexp : p ^ E₀ - p ^ E = (p - 1) * p ^ E * m := by
    rw [hsub, hm]
    ring
  rw [hexp, pow_mul, pow_mul]
  have h1 : (b ^ (p - 1)) ^ (p ^ E) ≡ 1 [MOD p ^ (E + 1)] :=
    modEq_one_pow_prime_pow (pow_prime_sub_one_modEq_one hp hcop) E
  simpa only [one_pow] using h1.pow m

/-- Exact `ℕ` geometric-sum identity for `p ^ (E₀ - a * k)`:
`(p ^ a - 1) * (∑ k ∈ Icc 1 (E₀ / a), p ^ (E₀ - a * k)) + p ^ (E₀ % a) = p ^ E₀`. -/
private lemma prime_pow_geom_sum_identity {p a : ℕ} (hp : 2 ≤ p) (E₀ : ℕ) :
    (p ^ a - 1) * (∑ k ∈ Finset.Icc 1 (E₀ / a), p ^ (E₀ - a * k)) + p ^ (E₀ % a) = p ^ E₀ := by
  set K : ℕ := E₀ / a
  set rem : ℕ := E₀ % a
  have hE₀ : E₀ = a * K + rem := (Nat.div_add_mod E₀ a).symm
  have haux : ∀ k : ℕ,
      (p ^ a - 1) * (∑ i ∈ Finset.Icc 1 k, p ^ (a * k + rem - a * i)) + p ^ rem =
        p ^ (a * k + rem) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert 1 ((Finset.Icc 1 k).image (· + 1)) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro ⟨hi1, hik⟩
          rcases eq_or_lt_of_le hi1 with rfl | hi2
          · exact Or.inl rfl
          · exact Or.inr ⟨i - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨j, ⟨hj1, hjk⟩, rfl⟩) <;> omega
      have hnotmem : (1 : ℕ) ∉ (Finset.Icc 1 k).image (· + 1) := by
        simp only [Finset.mem_image, Finset.mem_Icc]
        rintro ⟨j, ⟨hj1, _⟩, hj2⟩
        omega
      rw [hIcc, Finset.sum_insert hnotmem,
        Finset.sum_image (fun x _ y _ h => Nat.add_right_cancel h)]
      have hterm1 : a * (k + 1) + rem - a * 1 = a * k + rem := by
        rw [mul_add, mul_one]; omega
      have hshift : ∑ i ∈ Finset.Icc 1 k, p ^ (a * (k + 1) + rem - a * (i + 1)) =
          ∑ i ∈ Finset.Icc 1 k, p ^ (a * k + rem - a * i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [mul_add, mul_add, mul_one]
        omega
      rw [hterm1, hshift, mul_add, add_assoc, ih]
      have hpa_ge1 : 1 ≤ p ^ a := Nat.one_le_pow a p (by omega)
      have hmul : (p ^ a - 1) * p ^ (a * k + rem) + p ^ (a * k + rem) =
          p ^ a * p ^ (a * k + rem) := by
        have h1 := Nat.sub_mul (p ^ a) 1 (p ^ (a * k + rem))
        rw [one_mul] at h1
        have hle : p ^ (a * k + rem) ≤ p ^ a * p ^ (a * k + rem) :=
          Nat.le_mul_of_pos_left _ hpa_ge1
        omega
      rw [hmul, ← pow_add]
      congr 1
      ring
  have h := haux K
  rwa [← hE₀] at h

/-- Exact logarithm identity `Nat.log (p ^ a) n₀ = Nat.log p n₀ / a` for `p ≥ 2, a ≥ 1, n₀ ≥ 1`. -/
private lemma nat_log_pow_eq_div {p a n₀ : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) (hn₀ : 1 ≤ n₀) :
    Nat.log (p ^ a) n₀ = Nat.log p n₀ / a := by
  have hpa : 1 < p ^ a := one_lt_pow₀ (by omega) (by omega)
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
    rw [Nat.le_log_iff_pow_le (by omega) (by omega)]
    rw [pow_mul]
    exact Nat.pow_log_le_self (p ^ a) (by omega)
  · rw [Nat.le_log_iff_pow_le hpa (by omega), ← pow_mul]
    have hmul : a * (Nat.log p n₀ / a) ≤ Nat.log p n₀ := Nat.mul_div_le (Nat.log p n₀) a
    exact (Nat.pow_le_pow_right (by omega) hmul).trans (Nat.pow_log_le_self p (by omega))

private lemma nat_modEq_sum {ι : Type*} {m : ℕ} (T : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ T, f i ≡ g i [MOD m]) :
    (∑ i ∈ T, f i) ≡ (∑ i ∈ T, g i) [MOD m] := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma int_modEq_sum {ι : Type*} {m : ℤ} (T : Finset ι) (f g : ι → ℤ)
    (h : ∀ i ∈ T, f i ≡ g i [ZMOD m]) :
    (∑ i ∈ T, f i) ≡ (∑ i ∈ T, g i) [ZMOD m] := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Linear reduced-denominator lower bound for arbitrary positive-weighted prime-power Stoneham
sums `c r = (p r) ^ (a r)` (with NO `PairwiseMultIndep` hypothesis). -/
private lemma primePower_linear_den_growth (b : ℕ) {s : ℕ} (hs : 1 ≤ s)
    (w p a : Fin s → ℕ) (hw : ∀ r, 1 ≤ w r) (hp : ∀ r, (p r).Prime)
    (ha : ∀ r, 1 ≤ a r) (hcop : ∀ r, Nat.Coprime (p r) b) (h : ℕ) (hh : 0 < h) :
    let c : Fin s → ℕ := fun r => (p r) ^ (a r)
    ∃ (N_dom : ℕ) (γ c_low : ℝ), 1 ≤ N_dom ∧ 0 < γ ∧ 0 < c_low ∧
      ∀ n₀ : ℕ, N_dom ≤ n₀ →
        let qh : ℚ := (h : ℚ) * weightedPrefixRat b w c n₀
        1 ≤ qh.den ∧
        Nat.Coprime qh.num.natAbs qh.den ∧
        (∀ q, q.Prime → q ∣ qh.den → q ∈ weightedPrimeSupport c) ∧
        qh.den ≤ n₀ ^ s ∧
        c_low * (n₀ : ℝ) ^ γ ≤ (qh.den : ℝ) := by
  let c : Fin s → ℕ := fun r => (p r) ^ (a r)
  have hc : ∀ r, 2 ≤ c r := fun r => by
    calc 2 ≤ p r := (hp r).two_le
      _ = (p r) ^ 1 := (pow_one _).symm
      _ ≤ (p r) ^ (a r) := Nat.pow_le_pow_right (hp r).pos (ha r)
  have hcop_c : ∀ r, Nat.Coprime (c r) b := fun r => (hcop r).pow_left (a r)
  let r₀ : Fin s := ⟨0, hs⟩
  set p₁ : ℕ := p r₀
  have hp₁ : p₁.Prime := hp r₀
  have hcop₁ : p₁.Coprime b := hcop r₀
  let I : Finset (Fin s) := Finset.univ.filter (fun r : Fin s => p r = p₁)
  have hr₀_mem : r₀ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  let D : ℕ := ∏ r ∈ I, (p₁ ^ (a r) - 1)
  let Dr : Fin s → ℕ := fun r => ∏ r' ∈ I.erase r, (p₁ ^ (a r') - 1)
  have hDr_pos : ∀ r ∈ I, 1 ≤ Dr r := fun r _ =>
    Finset.one_le_prod fun r' _ => by
      have : 2 ≤ p₁ ^ (a r') := by
        calc 2 ≤ p₁ := hp₁.two_le
          _ = p₁ ^ 1 := (pow_one _).symm
          _ ≤ p₁ ^ (a r') := Nat.pow_le_pow_right hp₁.pos (ha r')
      omega
  have hDr_mul : ∀ r ∈ I, Dr r * (p₁ ^ (a r) - 1) = D := fun r hr => by
    simp only [Dr, D]
    rw [mul_comm, Finset.mul_prod_erase I (fun r' => p₁ ^ (a r') - 1) hr]
  let R_max : ℕ := ∑ r ∈ I, w r * Dr r * p₁ ^ (a r)
  let B : ℕ := Nat.log p₁ R_max + 1
  have hR_max_lt : R_max < p₁ ^ B := Nat.lt_pow_succ_log_self hp₁.one_lt R_max
  let N_dom : ℕ := p₁ ^ (B + 1)
  have hN_dom_ge1 : 1 ≤ N_dom := Nat.one_le_pow _ _ hp₁.pos
  let c_low : ℝ := ((p₁ : ℝ) ^ (B + h.factorization p₁ + 1))⁻¹
  have hc_low_pos : 0 < c_low := by
    have : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp₁.pos
    positivity
  refine ⟨N_dom, 1, c_low, hN_dom_ge1, zero_lt_one, hc_low_pos, fun n₀ hn₀ => ?_⟩
  have hn₀_ge1 : 1 ≤ n₀ := hN_dom_ge1.trans hn₀
  set E₀ : ℕ := Nat.log p₁ n₀
  have hE₀_ge : B + 1 ≤ E₀ := Nat.le_log_of_pow_le hp₁.one_lt hn₀
  let block : Fin s → ℚ := fun r =>
    (w r : ℚ) * ∑ k ∈ Finset.Icc 1 (Nat.log (c r) n₀),
      ((b : ℚ) ^ (n₀ - (c r) ^ k)) / (((c r) ^ k : ℕ) : ℚ)
  let q₁ : ℚ := ∑ r ∈ I, block r
  let q₂ : ℚ := ∑ r ∈ Finset.univ.filter (fun r : Fin s => p r ≠ p₁), block r
  have hsplit_pref : weightedPrefixRat b w c n₀ = q₁ + q₂ := by
    unfold weightedPrefixRat
    change ∑ r : Fin s, block r = _
    simpa only [q₁, q₂, I] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin s => p r = p₁) block).symm
  -- Step 1: q₂ has denominator coprime to p₁, so v_{p₁}(q₂.den) = 0
  have hq₂_fac : q₂.den.factorization p₁ = 0 := by
    set D₂ : ℕ := ∏ r ∈ Finset.univ.filter (fun r : Fin s => p r ≠ p₁),
      (c r) ^ (Nat.log (c r) n₀)
    have hq₂_dvd : q₂.den ∣ D₂ := by
      refine rat_sum_den_dvd _ _ D₂ fun r hr => ?_
      refine dvd_trans (rat_mul_nat_den_dvd (w r) _) ?_
      refine rat_sum_den_dvd _ _ D₂ fun k hk => ?_
      rw [rat_pow_div_pow_den (by have := hc r; omega) (hcop_c r)]
      exact dvd_trans (Nat.pow_dvd_pow (c r) (Finset.mem_Icc.mp hk).2)
        (Finset.dvd_prod_of_mem _ hr)
    have hD₂_cop : Nat.Coprime p₁ D₂ := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hne : p₁ ≠ p r := (Finset.mem_filter.mp hr).2.symm
      exact (((Nat.coprime_primes hp₁ (hp r)).mpr hne).pow_right (a r)).pow_right _
    have hnotdvd : ¬ p₁ ∣ q₂.den := fun hd => by
      have hd1 : p₁ ∣ 1 := by
        have := Nat.dvd_gcd (dvd_refl p₁) (dvd_trans hd hq₂_dvd)
        rwa [hD₂_cop.gcd_eq_one] at this
      exact hp₁.not_dvd_one hd1
    exact Nat.factorization_eq_zero_of_not_dvd hnotdvd
  -- Step 2: Express q₁ * p₁ ^ E₀ as an explicit natural number N₁
  let N₁ : ℕ := ∑ r ∈ I, w r * ∑ k ∈ Finset.Icc 1 (E₀ / a r),
    b ^ (n₀ - p₁ ^ (a r * k)) * p₁ ^ (E₀ - a r * k)
  have hq₁_mul : q₁ * ((p₁ ^ E₀ : ℕ) : ℚ) = (N₁ : ℚ) := by
    simp only [q₁, N₁, Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hpr : p r = p₁ := (Finset.mem_filter.mp hr).2
    have hcr_eq : c r = p₁ ^ (a r) := by simp only [c, hpr]
    have hlog_eq : Nat.log (c r) n₀ = E₀ / a r := by
      rw [hcr_eq]
      exact nat_log_pow_eq_div hp₁.two_le (ha r) hn₀_ge1
    simp only [block]
    rw [hlog_eq, hcr_eq]
    rw [Nat.cast_mul, Nat.cast_sum, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ E₀ / a r := (Finset.mem_Icc.mp hk).2
    have hark_le : a r * k ≤ E₀ := by
      have h1 := Nat.mul_le_mul_left (a r) hk_le
      exact h1.trans (Nat.mul_div_le E₀ (a r))
    have hp₁Q : (p₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp₁.ne_zero
    have hpow_eq : ((p₁ ^ a r) ^ k : ℕ) = p₁ ^ (a r * k) := (pow_mul p₁ (a r) k).symm
    have hsplit_p : p₁ ^ E₀ = p₁ ^ (E₀ - a r * k) * p₁ ^ (a r * k) := by
      rw [← pow_add, Nat.sub_add_cancel hark_le]
    rw [hpow_eq, hsplit_p]
    push_cast
    field_simp [hp₁Q]
  -- Step 3: Congruence N₁ ≡ b ^ (n₀ - p₁ ^ E₀) * M₁ [MOD p₁ ^ (E₀ + 1)]
  let M₁ : ℕ := ∑ r ∈ I, w r * ∑ k ∈ Finset.Icc 1 (E₀ / a r), p₁ ^ (E₀ - a r * k)
  have hN₁_mod : N₁ ≡ b ^ (n₀ - p₁ ^ E₀) * M₁ [MOD p₁ ^ (E₀ + 1)] := by
    dsimp only [N₁, M₁]
    rw [Finset.mul_sum]
    refine nat_modEq_sum I _ _ fun r _ => ?_
    rw [mul_left_comm]
    refine Nat.ModEq.mul_left (w r) ?_
    rw [Finset.mul_sum]
    refine nat_modEq_sum (Finset.Icc 1 (E₀ / a r)) _ _ fun k hk => ?_
    have hk_le : k ≤ E₀ / a r := (Finset.mem_Icc.mp hk).2
    have hark_le : a r * k ≤ E₀ := (Nat.mul_le_mul_left (a r) hk_le).trans (Nat.mul_div_le E₀ (a r))
    have hpE₀_le : p₁ ^ E₀ ≤ n₀ := Nat.pow_log_le_self p₁ (by omega)
    have hpow_le : p₁ ^ (a r * k) ≤ p₁ ^ E₀ := Nat.pow_le_pow_right hp₁.pos hark_le
    have hexp : n₀ - p₁ ^ (a r * k) = (n₀ - p₁ ^ E₀) + (p₁ ^ E₀ - p₁ ^ (a r * k)) := by omega
    rw [hexp, pow_add b, mul_assoc]
    refine Nat.ModEq.mul_left (b ^ (n₀ - p₁ ^ E₀)) ?_
    have h1 : b ^ (p₁ ^ E₀ - p₁ ^ (a r * k)) ≡ 1 [MOD p₁ ^ (a r * k + 1)] :=
      pow_prime_pow_sub_modEq_one hp₁ hcop₁ hark_le
    have h2 := h1.mul_right' (p₁ ^ (E₀ - a r * k))
    have hmod_eq : p₁ ^ (a r * k + 1) * p₁ ^ (E₀ - a r * k) = p₁ ^ (E₀ + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rwa [one_mul, hmod_eq] at h2
  -- Step 4: Exact algebraic identity D * M₁ + R = C_top * p₁ ^ E₀
  let C_top : ℕ := ∑ r ∈ I, w r * Dr r
  let R : ℕ := ∑ r ∈ I, w r * Dr r * p₁ ^ (E₀ % a r)
  have hDM_eq : D * M₁ + R = C_top * p₁ ^ E₀ := by
    dsimp only [M₁, R, C_top]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hgeom := prime_pow_geom_sum_identity (a := a r) hp₁.two_le E₀
    have hDr := hDr_mul r hr
    calc
      D * (w r * ∑ k ∈ Finset.Icc 1 (E₀ / a r), p₁ ^ (E₀ - a r * k)) +
          w r * Dr r * p₁ ^ (E₀ % a r)
        = w r * Dr r * ((p₁ ^ (a r) - 1) *
            (∑ k ∈ Finset.Icc 1 (E₀ / a r), p₁ ^ (E₀ - a r * k)) + p₁ ^ (E₀ % a r)) := by
          rw [← hDr]; ring
      _ = w r * Dr r * p₁ ^ E₀ := by rw [hgeom]
  have hR_pos : 1 ≤ R := by
    have hterm : 1 ≤ w r₀ * Dr r₀ * p₁ ^ (E₀ % a r₀) :=
      Nat.mul_pos (Nat.mul_pos (hw r₀) (hDr_pos r₀ hr₀_mem)) (pow_pos hp₁.pos _)
    exact hterm.trans (Finset.single_le_sum (f := fun r => w r * Dr r * p₁ ^ (E₀ % a r))
      (fun _ _ => Nat.zero_le _) hr₀_mem)
  have hR_le : R ≤ R_max := by
    refine Finset.sum_le_sum fun r _ => ?_
    exact Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hp₁.pos (Nat.mod_lt E₀ (ha r)).le)
  have hnotdvd_M₁ : ¬ p₁ ^ B ∣ M₁ := by
    intro hdvd
    have h1 : p₁ ^ B ∣ D * M₁ := dvd_mul_of_dvd_right hdvd D
    have h2 : p₁ ^ B ∣ C_top * p₁ ^ E₀ :=
      dvd_mul_of_dvd_right (Nat.pow_dvd_pow p₁ (by omega : B ≤ E₀)) C_top
    have h3 : p₁ ^ B ∣ R := (Nat.dvd_add_right h1).mp (hDM_eq.symm ▸ h2)
    have h4 : p₁ ^ B ≤ R := Nat.le_of_dvd (by omega) h3
    omega
  have hnotdvd_N₁ : ¬ p₁ ^ B ∣ N₁ := by
    intro hdvd
    have hB_le : B ≤ E₀ + 1 := by omega
    have hmodB : N₁ ≡ b ^ (n₀ - p₁ ^ E₀) * M₁ [MOD p₁ ^ B] :=
      hN₁_mod.of_dvd (Nat.pow_dvd_pow p₁ hB_le)
    have hdvd_rhs : p₁ ^ B ∣ b ^ (n₀ - p₁ ^ E₀) * M₁ :=
      (Nat.modEq_zero_iff_dvd.mp (hmodB.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd)))
    have hcop_pow : Nat.Coprime (p₁ ^ B) (b ^ (n₀ - p₁ ^ E₀)) :=
      (hcop₁.pow_left B).pow_right _
    exact hnotdvd_M₁ (hcop_pow.dvd_of_dvd_mul_left hdvd_rhs)
  have hN₁_ne : N₁ ≠ 0 := by
    intro h0
    exact hnotdvd_N₁ (h0 ▸ dvd_zero _)
  have hN₁_fac_lt : N₁.factorization p₁ < B := by
    by_contra hge
    have hle : B ≤ N₁.factorization p₁ := Nat.le_of_not_lt hge
    exact hnotdvd_N₁ (dvd_trans (Nat.pow_dvd_pow p₁ hle) (Nat.ordProj_dvd N₁ p₁))
  -- Step 5: Deduce E₀ - B ≤ q₁.den.factorization p₁
  have hq₁_fac_ge : E₀ - B ≤ q₁.den.factorization p₁ := by
    have hden_ne : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
    have hcrossQ : (q₁.num : ℚ) * ((p₁ ^ E₀ : ℕ) : ℚ) = (N₁ : ℚ) * (q₁.den : ℚ) := by
      have h := hq₁_mul
      rw [← Rat.num_div_den q₁] at h
      field_simp [hden_ne] at h
      linarith
    have hcrossZ : q₁.num * ((p₁ ^ E₀ : ℕ) : ℤ) = (N₁ : ℤ) * (q₁.den : ℤ) := by
      exact_mod_cast hcrossQ
    have hcrossN : q₁.num.natAbs * p₁ ^ E₀ = N₁ * q₁.den := by
      have h1 := congrArg Int.natAbs hcrossZ
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h1
    have hnum_ne : q₁.num.natAbs ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hcrossN
      exact mul_ne_zero hN₁_ne q₁.den_nz hcrossN.symm
    have hfac := congrArg (fun m : ℕ => m.factorization p₁) hcrossN
    rw [Nat.factorization_mul hnum_ne (pow_ne_zero E₀ hp₁.ne_zero),
      Nat.factorization_mul hN₁_ne q₁.den_nz, Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, hp₁.factorization_self, smul_eq_mul, mul_one]
      at hfac
    omega
  have hpref_fac_ge : E₀ - B ≤ (weightedPrefixRat b w c n₀).den.factorization p₁ := by
    rw [hsplit_pref]
    have hlt : q₂.den.factorization p₁ < q₁.den.factorization p₁ := by
      rw [hq₂_fac]
      omega
    rw [rat_add_den_factorization_eq_of_lt hlt]
    exact hq₁_fac_ge
  -- Step 6: Package all five bounds for qh = h * weightedPrefixRat b w c n₀
  set qh : ℚ := (h : ℚ) * weightedPrefixRat b w c n₀
  have hqh_dvd_prod : qh.den ∣ ∏ r : Fin s, (c r) ^ (Nat.log (c r) n₀) :=
    dvd_trans (rat_mul_nat_den_dvd h _) (weightedPrefixRat_den_dvd_prod b w c hc hcop_c n₀)
  have hprod_pos : 0 < ∏ r : Fin s, (c r) ^ (Nat.log (c r) n₀) :=
    Finset.prod_pos fun r _ => pow_pos (by have := hc r; omega) _
  refine ⟨qh.pos, qh.reduced, fun q hq hdvd =>
      weighted_prod_log_pow_smooth c n₀ q hq (dvd_trans hdvd hqh_dvd_prod),
    (Nat.le_of_dvd hprod_pos hqh_dvd_prod).trans (weighted_prod_log_pow_le c hn₀_ge1), ?_⟩
  have hqh_fac : E₀ - B - h.factorization p₁ ≤ qh.den.factorization p₁ := by
    have h1 : (weightedPrefixRat b w c n₀).den.factorization p₁ - h.factorization p₁ ≤
        qh.den.factorization p₁ :=
      rat_mul_nat_den_factorization_ge hh (weightedPrefixRat b w c n₀) p₁
    omega
  have hp_pow_le_den : p₁ ^ (E₀ - B - h.factorization p₁) ≤ qh.den :=
    (Nat.pow_le_pow_right hp₁.pos hqh_fac).trans (Nat.le_of_dvd qh.pos (Nat.ordProj_dvd qh.den p₁))
  have hn₀_le_pow : n₀ ≤ p₁ ^ (E₀ + 1) := (Nat.lt_pow_succ_log_self hp₁.one_lt n₀).le
  have hp_gt1 : (1 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp₁.one_lt
  have hmul : (n₀ : ℝ) ≤ (qh.den : ℝ) * (p₁ : ℝ) ^ (B + h.factorization p₁ + 1) := by
    have h1 : (n₀ : ℝ) ≤ (p₁ : ℝ) ^ (E₀ + 1) := by exact_mod_cast hn₀_le_pow
    have h2 : (p₁ : ℝ) ^ (E₀ - B - h.factorization p₁) ≤ (qh.den : ℝ) := by
      exact_mod_cast hp_pow_le_den
    calc
      (n₀ : ℝ) ≤ (p₁ : ℝ) ^ (E₀ + 1) := h1
      _ ≤ (p₁ : ℝ) ^ ((E₀ - B - h.factorization p₁) + (B + h.factorization p₁ + 1)) :=
          pow_le_pow_right₀ hp_gt1.le (by omega)
      _ = (p₁ : ℝ) ^ (E₀ - B - h.factorization p₁) *
            (p₁ : ℝ) ^ (B + h.factorization p₁ + 1) := pow_add _ _ _
      _ ≤ (qh.den : ℝ) * (p₁ : ℝ) ^ (B + h.factorization p₁ + 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
  rw [Real.rpow_one]
  simp only [c_low]
  rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

/-- **Unconditional base-`b` normality of arbitrary positive-weighted prime-power Stoneham sums**
(with NO `PairwiseMultIndep` hypothesis): for every `b ≥ 2`, `1 ≤ s`, positive weights `w r ≥ 1`,
primes `p r` coprime to `b`, and exponents `a r ≥ 1`, the weighted sum
`∑ r, w r * α_{b, (p r) ^ (a r)}` is normal in base `b`. -/
theorem isNormalInBase_weighted_primePower_stonehamSum (b : ℕ) (hb : 2 ≤ b) {s : ℕ} (hs : 1 ≤ s)
    (w p a : Fin s → ℕ) (hw : ∀ r, 1 ≤ w r) (hp : ∀ r, (p r).Prime)
    (ha : ∀ r, 1 ≤ a r) (hcop : ∀ r, Nat.Coprime (p r) b) :
    IsNormalInBase b (weightedMultiStonehamSum b w (fun r => (p r) ^ (a r))) := by
  have hc : ∀ r, 2 ≤ (p r) ^ (a r) := fun r => by
    calc 2 ≤ p r := (hp r).two_le
      _ = (p r) ^ 1 := (pow_one _).symm
      _ ≤ (p r) ^ (a r) := Nat.pow_le_pow_right (hp r).pos (ha r)
  have hcop_c : ∀ r, Nat.Coprime ((p r) ^ (a r)) b := fun r => (hcop r).pow_left (a r)
  exact isNormalInBase_weightedMultiStonehamSum_of_den_growth b hb hs w (fun r => (p r) ^ (a r))
    hc hcop_c (fun h hh => primePower_linear_den_growth b hs w p a hw hp ha hcop h hh)

/-- Every positive-weighted sum of prime-power Stoneham constants `α_{b, (p r) ^ (a r)}`
(coprime to `b ≥ 2`, without `PairwiseMultIndep`) is disjunctive in base `b`. -/
theorem isDisjunctive_weighted_primePower_stonehamSum (b : ℕ) (hb : 2 ≤ b) {s : ℕ} (hs : 1 ≤ s)
    (w p a : Fin s → ℕ) (hw : ∀ r, 1 ≤ w r) (hp : ∀ r, (p r).Prime)
    (ha : ∀ r, 1 ≤ a r) (hcop : ∀ r, Nat.Coprime (p r) b) :
    IsDisjunctive b (weightedMultiStonehamSum b w (fun r => (p r) ^ (a r))) :=
  isDisjunctive_of_isNormalInBase b hb _ (weightedMultiStonehamSum_nonneg b w _)
    (isNormalInBase_weighted_primePower_stonehamSum b hb hs w p a hw hp ha hcop)

/-! ### Part 2: Explicit non-normal counterexample at `b = 2, g = 247 = 13 * 19` -/

/-- Positive weights `(W₁, W₂, W₃, W₆)` for the base-`2`, `g = 247` non-normal Stoneham sum. -/
@[expose] def counterexample247Weights : Fin 4 → ℕ :=
  ![122018, 30016922, 3722159091, 56088202915006248]

/-- Dependent composite bases `(247, 247^2, 247^3, 247^6)` for the base-`2` counterexample. -/
@[expose] def counterexample247Bases : Fin 4 → ℕ :=
  ![247, 247 ^ 2, 247 ^ 3, 247 ^ 6]

/-- Explicit 4-term positive-weighted sum of base-`2` normal Stoneham constants at
`g = 247 = 13 * 19` whose rational prefix sums at `247 ^ (6 * m)` collapse to exact integers. -/
@[expose] noncomputable def counterexample247 : ℝ :=
  weightedMultiStonehamSum 2 counterexample247Weights counterexample247Bases

/-- Odd-prime lifting for `x ≡ -1 [ZMOD p ^ k]`: if `p` is odd, `k ≥ 1`, and
`x ≡ -1 [ZMOD p ^ k]`, then `x ^ p ≡ -1 [ZMOD p ^ (k + 1)]`. -/
private lemma int_modEq_neg_one_pow_succ {p k : ℕ} {x : ℤ} (hp : Odd p) (hk : 1 ≤ k)
    (hx : x ≡ -1 [ZMOD (p ^ k : ℤ)]) :
    x ^ p ≡ -1 [ZMOD (p ^ (k + 1) : ℤ)] := by
  obtain ⟨t, ht⟩ : ((p ^ k : ℕ) : ℤ) ∣ (x - (-1)) :=
    Int.modEq_iff_dvd.mp hx.symm
  have hx_eq : x = ((p ^ k : ℕ) : ℤ) * t + (-1) := by linarith
  rw [hx_eq, add_pow]
  have hsplit : ∑ j ∈ Finset.range (p + 1),
      (((p ^ k : ℕ) : ℤ) * t) ^ j * (-1 : ℤ) ^ (p - j) * (p.choose j : ℤ) =
      (-1 : ℤ) + ∑ j ∈ Finset.Ico 1 (p + 1),
        (((p ^ k : ℕ) : ℤ) * t) ^ j * (-1 : ℤ) ^ (p - j) * (p.choose j : ℤ) := by
    have h0 : Finset.range (p + 1) = insert 0 (Finset.Ico 1 (p + 1)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [h0, Finset.sum_insert (by simp)]
    simp [hp.neg_one_pow]
  rw [hsplit]
  have hdvd : ((p ^ (k + 1) : ℕ) : ℤ) ∣ ∑ j ∈ Finset.Ico 1 (p + 1),
      (((p ^ k : ℕ) : ℤ) * t) ^ j * (-1 : ℤ) ^ (p - j) * (p.choose j : ℤ) := by
    refine Finset.dvd_sum fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · simp only [pow_one, Nat.choose_one_right]
      refine ⟨t * (-1 : ℤ) ^ (p - 1), ?_⟩
      push_cast [pow_succ]
      ring
    · have hkj : k + 1 ≤ k * j := by nlinarith
      have hdvd1 : ((p ^ (k + 1) : ℕ) : ℤ) ∣ ((p ^ (k * j) : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hkj)
      rw [mul_pow]
      have hpow : (((p ^ k : ℕ) : ℤ)) ^ j = ((p ^ (k * j) : ℕ) : ℤ) := by
        push_cast; rw [← pow_mul]
      rw [hpow]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd1 _) _) _
  rw [Int.modEq_iff_dvd]
  have hdvd' : ((p : ℤ) ^ (k + 1)) ∣ ∑ j ∈ Finset.Ico 1 (p + 1),
      (((p ^ k : ℕ) : ℤ) * t) ^ j * (-1 : ℤ) ^ (p - j) * (p.choose j : ℤ) := by
    simpa only [Nat.cast_pow] using hdvd
  simpa only [sub_add_cancel_left, dvd_neg] using hdvd'

private lemma int_modEq_neg_one_pow_prime_pow {p : ℕ} {x : ℤ} (hp : Odd p)
    (hx : x ≡ -1 [ZMOD (p : ℤ)]) (E : ℕ) :
    x ^ (p ^ E) ≡ -1 [ZMOD (p ^ (E + 1) : ℤ)] := by
  induction E with
  | zero => simpa only [pow_zero, pow_one, zero_add] using hx
  | succ E ih =>
    rw [pow_succ p E, pow_mul]
    exact int_modEq_neg_one_pow_succ hp (by omega) ih

/-- At `p = 13`, `2 ^ (247 ^ (E + 1) - 247 ^ E) ≡ -1 [ZMOD 13 ^ (E + 1)]` for all `E`. -/
private lemma two_pow_step247_mod13 (E : ℕ) :
    ((2 ^ (247 ^ (E + 1) - 247 ^ E) : ℕ) : ℤ) ≡ -1 [ZMOD (13 ^ (E + 1) : ℤ)] := by
  have hexp : 247 ^ (E + 1) - 247 ^ E = 6 * 13 ^ E * (41 * 19 ^ E) := by
    have h1 : 247 ^ (E + 1) - 247 ^ E = 247 ^ E * 246 := by
      rw [pow_succ]; omega
    rw [h1, show (247 : ℕ) = 13 * 19 by norm_num, mul_pow]
    ring
  have hbase : ((2 ^ 6 : ℕ) : ℤ) ≡ -1 [ZMOD (13 : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    norm_num
  have hlift : (((2 ^ 6 : ℕ) : ℤ)) ^ (13 ^ E) ≡ -1 [ZMOD (13 ^ (E + 1) : ℤ)] :=
    int_modEq_neg_one_pow_prime_pow (by decide : Odd 13) hbase E
  have hodd : Odd (41 * 19 ^ E) :=
    Odd.mul (by decide : Odd 41) ((by decide : Odd 19).pow)
  have hpow := hlift.pow (41 * 19 ^ E)
  rw [hodd.neg_one_pow] at hpow
  have hcast : ((2 ^ (247 ^ (E + 1) - 247 ^ E) : ℕ) : ℤ) =
      ((((2 ^ 6 : ℕ) : ℤ)) ^ (13 ^ E)) ^ (41 * 19 ^ E) := by
    rw [hexp, pow_mul 2 (6 * 13 ^ E), pow_mul 2 6]
    push_cast
    rfl
  rwa [hcast]

/-- At `p = 13`, `2 ^ (247 ^ (E + d) - 247 ^ E) ≡ (-1) ^ d [ZMOD 13 ^ (E + 1)]` for all `E, d`. -/
private lemma two_pow_diff247_mod13 (E d : ℕ) :
    ((2 ^ (247 ^ (E + d) - 247 ^ E) : ℕ) : ℤ) ≡ (-1 : ℤ) ^ d [ZMOD (13 ^ (E + 1) : ℤ)] := by
  induction d with
  | zero => simp [Int.ModEq]
  | succ d ih =>
    have hle1 : 247 ^ E ≤ 247 ^ (E + d) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle2 : 247 ^ (E + d) ≤ 247 ^ (E + d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hadd : 247 ^ (E + (d + 1)) - 247 ^ E =
        (247 ^ (E + d) - 247 ^ E) + (247 ^ (E + d + 1) - 247 ^ (E + d)) := by
      rw [show E + (d + 1) = E + d + 1 by omega]
      omega
    rw [hadd, pow_add 2, Nat.cast_mul, pow_succ (-1 : ℤ)]
    have hstep : ((2 ^ (247 ^ (E + d + 1) - 247 ^ (E + d)) : ℕ) : ℤ) ≡
        -1 [ZMOD (13 ^ (E + 1) : ℤ)] := by
      have h0 := two_pow_step247_mod13 (E + d)
      exact h0.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 13 (by omega)))
    exact ih.mul hstep

/-- Step quantity `u_E = 2 ^ (247 ^ (E + 1) - 247 ^ E)` at `p = 19`. -/
private def u247 (E : ℕ) : ℕ := 2 ^ (247 ^ (E + 1) - 247 ^ E)

private lemma two_pow_18_mod19 : 2 ^ 18 ≡ 1 [MOD 19] := by decide

/-- At `p = 19`, `u247 (E + 1) ≡ u247 E [MOD 19 ^ (E + 1)]`. -/
private lemma u247_succ_mod19 (E : ℕ) : u247 (E + 1) ≡ u247 E [MOD 19 ^ (E + 1)] := by
  have h1 : 247 ^ (E + 1) - 247 ^ E = 247 ^ E * 246 := by rw [pow_succ]; omega
  have h2 : 247 ^ (E + 2) - 247 ^ (E + 1) = 247 ^ (E + 1) * 246 := by rw [pow_succ]; omega
  have hdiff : 247 ^ (E + 2) - 247 ^ (E + 1) =
      (247 ^ (E + 1) - 247 ^ E) + 18 * 19 ^ E * (3362 * 13 ^ E) := by
    rw [h1, h2, pow_succ (247 : ℕ) E, show (247 : ℕ) = 13 * 19 by norm_num, mul_pow]
    ring
  simp only [u247]
  rw [hdiff, pow_add 2]
  have hlift : (2 ^ 18) ^ (19 ^ E) ≡ 1 [MOD 19 ^ (E + 1)] :=
    modEq_one_pow_prime_pow two_pow_18_mod19 E
  have hfac : 2 ^ (18 * 19 ^ E * (3362 * 13 ^ E)) ≡ 1 [MOD 19 ^ (E + 1)] := by
    rw [pow_mul 2 (18 * 19 ^ E), pow_mul 2 18]
    simpa only [one_pow] using hlift.pow (3362 * 13 ^ E)
  simpa only [mul_one] using hfac.mul_left (2 ^ (247 ^ (E + 1) - 247 ^ E))

/-- At `p = 19`, `u247 (E + k) ≡ u247 E [MOD 19 ^ (E + 1)]` for all `k`. -/
private lemma u247_add_mod19 (E k : ℕ) : u247 (E + k) ≡ u247 E [MOD 19 ^ (E + 1)] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    have hstep : u247 (E + k + 1) ≡ u247 (E + k) [MOD 19 ^ (E + 1)] :=
      (u247_succ_mod19 (E + k)).of_dvd (Nat.pow_dvd_pow 19 (by omega))
    exact hstep.trans ih

/-- At `p = 19`, `2 ^ (247 ^ (E + d) - 247 ^ E) ≡ (u247 (E + d)) ^ d [MOD 19 ^ (E + 1)]`. -/
private lemma two_pow_diff247_mod19 (E d : ℕ) :
    2 ^ (247 ^ (E + d) - 247 ^ E) ≡ (u247 (E + d)) ^ d [MOD 19 ^ (E + 1)] := by
  have haux : ∀ k : ℕ, 2 ^ (247 ^ (E + k) - 247 ^ E) ≡ (u247 E) ^ k [MOD 19 ^ (E + 1)] := by
    intro k
    induction k with
    | zero => simp [Nat.ModEq]
    | succ k ih =>
      have hle1 : 247 ^ E ≤ 247 ^ (E + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hle2 : 247 ^ (E + k) ≤ 247 ^ (E + k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hadd : 247 ^ (E + (k + 1)) - 247 ^ E =
          (247 ^ (E + k) - 247 ^ E) + (247 ^ (E + k + 1) - 247 ^ (E + k)) := by
        rw [show E + (k + 1) = E + k + 1 by omega]
        omega
      rw [hadd, pow_add 2, pow_succ (u247 E)]
      exact ih.mul (u247_add_mod19 E k)
  exact (haux d).trans ((u247_add_mod19 E d).symm.pow d)

/-- At `p = 19`, `u247 E ^ 3 ≡ 1 [MOD 19 ^ (E + 1)]` and
`19 ^ (E + 1) ∣ u247 E ^ 2 + u247 E + 1`. -/
private lemma u247_cube_and_cyclo_mod19 (E : ℕ) :
    (u247 E) ^ 3 ≡ 1 [MOD 19 ^ (E + 1)] ∧
    19 ^ (E + 1) ∣ (u247 E) ^ 2 + u247 E + 1 := by
  have hcube : (u247 E) ^ 3 ≡ 1 [MOD 19 ^ (E + 1)] := by
    simp only [u247, ← pow_mul]
    have hexp : (247 ^ (E + 1) - 247 ^ E) * 3 = 18 * 19 ^ E * (41 * 13 ^ E) := by
      have h1 : 247 ^ (E + 1) - 247 ^ E = 247 ^ E * 246 := by rw [pow_succ]; omega
      rw [h1, show (247 : ℕ) = 13 * 19 by norm_num, mul_pow]
      ring
    rw [hexp, pow_mul 2 (18 * 19 ^ E), pow_mul 2 18]
    have hlift : (2 ^ 18) ^ (19 ^ E) ≡ 1 [MOD 19 ^ (E + 1)] :=
      modEq_one_pow_prime_pow two_pow_18_mod19 E
    simpa only [one_pow] using hlift.pow (41 * 13 ^ E)
  refine ⟨hcube, ?_⟩
  have hu_ge1 : 1 ≤ u247 E := Nat.one_le_pow _ _ (by norm_num)
  have hdvd_cube : 19 ^ (E + 1) ∣ (u247 E) ^ 3 - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp hcube.symm
  have hfact : (u247 E) ^ 3 - 1 = (u247 E - 1) * ((u247 E) ^ 2 + u247 E + 1) := by
    zify [hu_ge1, Nat.one_le_pow 3 (u247 E) (by omega)]
    ring
  rw [hfact] at hdvd_cube
  -- Show u247 E ≡ 11 [MOD 19], so 19 ∤ (u247 E - 1)
  have hu_mod19 : u247 E ≡ 11 [MOD 19] := by
    have h0 : u247 E ≡ u247 0 [MOD 19] := by
      have h := u247_add_mod19 0 E
      simpa only [zero_add, pow_one] using h
    refine h0.trans ?_
    have hu0 : u247 0 = (2 ^ 18) ^ 13 * 2 ^ 12 := by
      simp only [u247, pow_zero]
      rw [← pow_mul, ← pow_add]
      norm_num
    rw [hu0]
    have h1 : (2 ^ 18) ^ 13 ≡ 1 [MOD 19] := by
      simpa only [one_pow] using two_pow_18_mod19.pow 13
    have h2 : 2 ^ 12 ≡ 11 [MOD 19] := by decide
    simpa only [one_mul] using h1.mul h2
  have h19_ndvd : ¬ 19 ∣ (u247 E - 1) := by
    intro hd
    have hmod1 : u247 E ≡ 1 [MOD 19] := (Nat.modEq_iff_dvd' hu_ge1).mpr hd |>.symm
    have h11_1 : 11 ≡ 1 [MOD 19] := hu_mod19.symm.trans hmod1
    revert h11_1
    decide
  have hcop : Nat.Coprime (19 ^ (E + 1)) (u247 E - 1) :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 19)).mpr h19_ndvd).pow_left (E + 1)
  exact hcop.dvd_of_dvd_mul_left hdvd_cube

/-- Combined weight `W247 j` at exponent `E ≡ j + 1 (mod 6)` (`j : Fin 6`). -/
private def W247 : Fin 6 → ℕ
  | ⟨0, _⟩ => 122018
  | ⟨1, _⟩ => 122018 + 30016922
  | ⟨2, _⟩ => 122018 + 3722159091
  | ⟨3, _⟩ => 122018 + 30016922
  | ⟨4, _⟩ => 122018
  | ⟨5, _⟩ => 122018 + 30016922 + 3722159091 + 56088202915006248

/-- Shifted block coefficient `X247 j = 247 ^ (5 - j) * W247 j` (`j : Fin 6`). -/
private def X247 (j : Fin 6) : ℕ := 247 ^ (5 - j.val) * W247 j

private lemma X247_mod13_balance :
    X247 0 + X247 2 + X247 4 = X247 1 + X247 3 + X247 5 := by
  norm_num [X247, W247]

private lemma X247_mod19_balance₁ :
    X247 0 + X247 3 = X247 1 + X247 4 := by
  norm_num [X247, W247]

private lemma X247_mod19_balance₂ :
    X247 1 + X247 4 = X247 2 + X247 5 := by
  norm_num [X247, W247]

/-- Exact blockwise divisibility: for every `r : ℕ`,
`247 ^ (6 * r + 6) ∣ ∑ j : Fin 6, X247 j * 2 ^ (247 ^ (6 * r + 6) - 247 ^ (6 * r + j.val + 1))`. -/
private lemma block247_dvd (r : ℕ) :
    247 ^ (6 * r + 6) ∣
      ∑ j : Fin 6, X247 j * 2 ^ (247 ^ (6 * r + 6) - 247 ^ (6 * r + j.val + 1)) := by
  set t : ℕ := 6 * r + 1
  have ht5 : 6 * r + 6 = t + 5 := by omega
  have htj : ∀ j : Fin 6, 6 * r + j.val + 1 = t + j.val := fun j => by omega
  simp_rw [ht5, htj]
  set M : ℕ := ∑ j : Fin 6, X247 j * 2 ^ (247 ^ (t + 5) - 247 ^ (t + j.val))
  have h13 : 13 ^ (t + 5) ∣ M := by
    rw [← Int.natCast_dvd_natCast]
    have hsum_mod : (M : ℤ) ≡
        ∑ j : Fin 6, (X247 j : ℤ) * (-1 : ℤ) ^ (5 - j.val) [ZMOD ((13 ^ (t + 5) : ℕ) : ℤ)] := by
      simp only [M, Nat.cast_sum]
      refine int_modEq_sum Finset.univ _ _ fun j _ => ?_
      have hj5 : j.val ≤ 5 := by omega
      have hsub : t + j.val + (5 - j.val) = t + 5 := by omega
      have hpow_mod :
          ((2 ^ (247 ^ (t + 5) - 247 ^ (t + j.val)) : ℕ) : ℤ) ≡
            (-1 : ℤ) ^ (5 - j.val) [ZMOD ((13 ^ (t + j.val) : ℕ) : ℤ)] := by
        have h0 := two_pow_diff247_mod13 (t + j.val) (5 - j.val)
        rw [hsub] at h0
        have hdvd_p : ((13 ^ (t + j.val) : ℕ) : ℤ) ∣ ((13 ^ (t + j.val + 1) : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 13 (by omega))
        exact h0.of_dvd hdvd_p
      have hX_dvd : ((13 ^ (5 - j.val) : ℕ) : ℤ) ∣ (X247 j : ℤ) := by
        refine Int.natCast_dvd_natCast.mpr ?_
        simp only [X247, show (247 : ℕ) = 13 * 19 by norm_num, mul_pow]
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      obtain ⟨q, hq⟩ := hX_dvd
      have hmul := hpow_mod.mul_left q
      have hmod_eq : ((13 ^ (5 - j.val) : ℕ) : ℤ) * ((13 ^ (t + j.val) : ℕ) : ℤ) =
          ((13 ^ (t + 5) : ℕ) : ℤ) := by
        push_cast
        rw [← pow_add]
        congr 1; omega
      rw [Nat.cast_mul, hq]
      obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp hmul
      rw [Int.modEq_iff_dvd, ← hmod_eq]
      exact ⟨u, by linear_combination ((13 ^ (5 - j.val) : ℕ) : ℤ) * hu⟩
    have hrhs_zero : (∑ j : Fin 6, (X247 j : ℤ) * (-1 : ℤ) ^ (5 - j.val)) = 0 := by
      rw [Fin.sum_univ_six]
      have hbal : (X247 0 : ℤ) + (X247 2 : ℤ) + (X247 4 : ℤ) =
          (X247 1 : ℤ) + (X247 3 : ℤ) + (X247 5 : ℤ) := by
        exact_mod_cast X247_mod13_balance
      norm_num
      linarith
    rw [hrhs_zero] at hsum_mod
    exact Int.dvd_of_emod_eq_zero hsum_mod
  have h19 : 19 ^ (t + 5) ∣ M := by
    set U : ℕ := u247 (t + 5)
    have hsum_mod : M ≡
        ∑ j : Fin 6, X247 j * U ^ (5 - j.val) [MOD 19 ^ (t + 5)] := by
      simp only [M]
      refine nat_modEq_sum Finset.univ _ _ fun j _ => ?_
      have hj5 : j.val ≤ 5 := by omega
      have hsub : t + j.val + (5 - j.val) = t + 5 := by omega
      have hpow_mod :
          2 ^ (247 ^ (t + 5) - 247 ^ (t + j.val)) ≡
            U ^ (5 - j.val) [MOD 19 ^ (t + j.val)] := by
        have h0 := two_pow_diff247_mod19 (t + j.val) (5 - j.val)
        rw [hsub] at h0
        exact h0.of_dvd (Nat.pow_dvd_pow 19 (by omega))
      have hX_dvd : 19 ^ (5 - j.val) ∣ X247 j := by
        simp only [X247, show (247 : ℕ) = 13 * 19 by norm_num, mul_pow]
        exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      obtain ⟨q, hq⟩ := hX_dvd
      rw [hq, mul_assoc, mul_assoc]
      have h1 := (hpow_mod.mul_left q).mul_left' (19 ^ (5 - j.val))
      have hmod_eq : 19 ^ (5 - j.val) * 19 ^ (t + j.val) = 19 ^ (t + 5) := by
        rw [← pow_add]; congr 1; omega
      rwa [hmod_eq] at h1
    have hU3 : U ^ 3 ≡ 1 [MOD 19 ^ (t + 5)] :=
      (u247_cube_and_cyclo_mod19 (t + 5)).1.of_dvd (Nat.pow_dvd_pow 19 (by omega))
    have hU_cyclo : 19 ^ (t + 5) ∣ U ^ 2 + U + 1 :=
      dvd_trans (Nat.pow_dvd_pow 19 (by omega)) (u247_cube_and_cyclo_mod19 (t + 5)).2
    have hU4 : U ^ 4 ≡ U [MOD 19 ^ (t + 5)] := by
      have := hU3.mul_right U
      simpa only [one_mul, ← pow_succ] using this
    have hU5 : U ^ 5 ≡ U ^ 2 [MOD 19 ^ (t + 5)] := by
      have := hU3.mul_right (U ^ 2)
      simpa only [one_mul, ← pow_add] using this
    have hred : ∑ j : Fin 6, X247 j * U ^ (5 - j.val) ≡
        (X247 2 + X247 5) * (U ^ 2 + U + 1) [MOD 19 ^ (t + 5)] := by
      have hexpand : ∑ j : Fin 6, X247 j * U ^ (5 - j.val) =
          X247 0 * U ^ 5 + X247 1 * U ^ 4 + X247 2 * U ^ 3 +
          X247 3 * U ^ 2 + X247 4 * U + X247 5 * 1 := by
        rw [Fin.sum_univ_six]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
          show (5 : Fin 6).val = 5 from rfl, Nat.reduceSub, pow_one, pow_zero]
      rw [hexpand]
      have h0 : X247 0 * U ^ 5 ≡ X247 0 * U ^ 2 [MOD 19 ^ (t + 5)] := hU5.mul_left (X247 0)
      have h1 : X247 1 * U ^ 4 ≡ X247 1 * U [MOD 19 ^ (t + 5)] := hU4.mul_left (X247 1)
      have h2 : X247 2 * U ^ 3 ≡ X247 2 * 1 [MOD 19 ^ (t + 5)] := hU3.mul_left (X247 2)
      have h3 : X247 3 * U ^ 2 ≡ X247 3 * U ^ 2 [MOD 19 ^ (t + 5)] := Nat.ModEq.refl _
      have h4 : X247 4 * U ≡ X247 4 * U [MOD 19 ^ (t + 5)] := Nat.ModEq.refl _
      have h5 : X247 5 * 1 ≡ X247 5 * 1 [MOD 19 ^ (t + 5)] := Nat.ModEq.refl _
      have hcomb := ((((h0.add h1).add h2).add h3).add h4).add h5
      have halg : X247 0 * U ^ 2 + X247 1 * U + X247 2 * 1 + X247 3 * U ^ 2 +
          X247 4 * U + X247 5 * 1 = (X247 2 + X247 5) * (U ^ 2 + U + 1) := by
        have hb1 := X247_mod19_balance₁
        have hb2 := X247_mod19_balance₂
        calc
          X247 0 * U ^ 2 + X247 1 * U + X247 2 * 1 + X247 3 * U ^ 2 +
              X247 4 * U + X247 5 * 1
            = (X247 0 + X247 3) * U ^ 2 + (X247 1 + X247 4) * U + (X247 2 + X247 5) := by ring
          _ = (X247 2 + X247 5) * U ^ 2 + (X247 2 + X247 5) * U + (X247 2 + X247 5) := by
              rw [hb1, hb2]
          _ = (X247 2 + X247 5) * (U ^ 2 + U + 1) := by ring
      rwa [halg] at hcomb
    have hzero : (X247 2 + X247 5) * (U ^ 2 + U + 1) ≡ 0 [MOD 19 ^ (t + 5)] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hU_cyclo _)
    exact Nat.modEq_zero_iff_dvd.mp ((hsum_mod.trans hred).trans hzero)
  have hcop : Nat.Coprime (13 ^ (t + 5)) (19 ^ (t + 5)) :=
    ((by decide : Nat.Coprime 13 19).pow_left (t + 5)).pow_right (t + 5)
  have hprod : 13 ^ (t + 5) * 19 ^ (t + 5) = 247 ^ (t + 5) := by
    rw [← mul_pow]
    norm_num
  rw [← hprod]
  exact hcop.mul_dvd_of_dvd_of_dvd h13 h19

private lemma counterexample247Weights_0 : counterexample247Weights 0 = 122018 := rfl
private lemma counterexample247Weights_1 : counterexample247Weights 1 = 30016922 := rfl
private lemma counterexample247Weights_2 : counterexample247Weights 2 = 3722159091 := rfl
private lemma counterexample247Weights_3 : counterexample247Weights 3 = 56088202915006248 := rfl

private lemma counterexample247Bases_0 : counterexample247Bases 0 = 247 := rfl
private lemma counterexample247Bases_1 : counterexample247Bases 1 = 247 ^ 2 := rfl
private lemma counterexample247Bases_2 : counterexample247Bases 2 = 247 ^ 3 := rfl
private lemma counterexample247Bases_3 : counterexample247Bases 3 = 247 ^ 6 := rfl

private lemma sum_Icc_blocks6 (f : ℕ → ℚ) (m d : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6) :
    ∑ k ∈ Finset.Icc 1 ((6 / d) * m), f (d * k) =
      ∑ r ∈ Finset.range m, ∑ i ∈ Finset.range (6 / d), f (6 * r + d * (i + 1)) := by
  induction m with
  | zero => simp
  | succ m' ih =>
    set q : ℕ := 6 / d
    have hmul : q * (m' + 1) = q * m' + q := by ring
    have h6d : d * q = 6 := by rcases hd with rfl | rfl | rfl | rfl <;> norm_num [q]
    have hsplit : Finset.Icc 1 (q * (m' + 1)) =
        Finset.Icc 1 (q * m') ∪
          (Finset.range q).image (fun i => q * m' + (i + 1)) := by
      rw [hmul]
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨hk1, hk2⟩
        by_cases hle : k ≤ q * m'
        · exact Or.inl ⟨hk1, hle⟩
        · exact Or.inr ⟨k - q * m' - 1, by omega, by omega⟩
      · rintro (⟨h1, h2⟩ | ⟨i, hi, rfl⟩)
        · exact ⟨h1, h2.trans (Nat.le_add_right _ _)⟩
        · exact ⟨by omega, Nat.add_le_add_left hi _⟩
    have hdisj : Disjoint (Finset.Icc 1 (q * m'))
        ((Finset.range q).image (fun i => q * m' + (i + 1))) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1
      simp only [Finset.mem_image, Finset.mem_range] at hk2
      obtain ⟨i, _, rfl⟩ := hk2
      omega
    rw [hsplit, Finset.sum_union hdisj, ih, Finset.sum_range_succ,
      Finset.sum_image (fun x _ y _ h => by omega)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    calc
      d * (q * m' + (i + 1)) = (d * q) * m' + d * (i + 1) := by ring
      _ = 6 * m' + d * (i + 1) := by rw [h6d]

/-- Exact integer collapse: for every `m ≥ 1`, `weightedPrefixRat 2 counterexample247Weights
counterexample247Bases (247 ^ (6 * m))` is an exact natural number! -/
private lemma counterexample247_prefixRat_is_nat (m : ℕ) :
    ∃ K : ℕ,
      weightedPrefixRat 2 counterexample247Weights counterexample247Bases (247 ^ (6 * m)) =
        (K : ℚ) := by
  set n₀ : ℕ := 247 ^ (6 * m)
  have hn₀_ge1 : 1 ≤ n₀ := Nat.one_le_pow _ _ (by norm_num)
  have hlog247 : Nat.log 247 n₀ = 6 * m := Nat.log_pow (by norm_num) (6 * m)
  have hlog2 : Nat.log (247 ^ 2) n₀ = 3 * m := by
    rw [nat_log_pow_eq_div (by norm_num) (by norm_num) hn₀_ge1, hlog247]; omega
  have hlog3 : Nat.log (247 ^ 3) n₀ = 2 * m := by
    rw [nat_log_pow_eq_div (by norm_num) (by norm_num) hn₀_ge1, hlog247]; omega
  have hlog6 : Nat.log (247 ^ 6) n₀ = m := by
    rw [nat_log_pow_eq_div (by norm_num) (by norm_num) hn₀_ge1, hlog247]; omega
  let f : ℕ → ℚ := fun E => ((2 : ℚ) ^ (n₀ - 247 ^ E)) / ((247 ^ E : ℕ) : ℚ)
  have hpref_expand :
      weightedPrefixRat 2 counterexample247Weights counterexample247Bases n₀ =
        (122018 : ℚ) * (∑ k ∈ Finset.Icc 1 (6 * m), f k) +
        (30016922 : ℚ) * (∑ k ∈ Finset.Icc 1 (3 * m), f (2 * k)) +
        (3722159091 : ℚ) * (∑ k ∈ Finset.Icc 1 (2 * m), f (3 * k)) +
        (56088202915006248 : ℚ) * (∑ k ∈ Finset.Icc 1 m, f (6 * k)) := by
    unfold weightedPrefixRat
    rw [Fin.sum_univ_four]
    rw [counterexample247Weights_0, counterexample247Weights_1, counterexample247Weights_2,
      counterexample247Weights_3, counterexample247Bases_0, counterexample247Bases_1,
      counterexample247Bases_2, counterexample247Bases_3, hlog247, hlog2, hlog3, hlog6]
    simp only [f, ← pow_mul]
    push_cast
    rfl
  have h1 := sum_Icc_blocks6 f m 1 (Or.inl rfl)
  have h2 := sum_Icc_blocks6 f m 2 (Or.inr (Or.inl rfl))
  have h3 := sum_Icc_blocks6 f m 3 (Or.inr (Or.inr (Or.inl rfl)))
  have h6 := sum_Icc_blocks6 f m 6 (Or.inr (Or.inr (Or.inr rfl)))
  norm_num at h1 h2 h3 h6
  have hpref_blocks :
      weightedPrefixRat 2 counterexample247Weights counterexample247Bases n₀ =
        ∑ r ∈ Finset.range m, ∑ j : Fin 6, (W247 j : ℚ) * f (6 * r + j.val + 1) := by
    rw [hpref_expand, h1, h2, h3, h6, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fin.sum_univ_six]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, W247,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    ring
  -- Show each block `r < m` is an exact natural number!
  have hblock_nat : ∀ r ∈ Finset.range m,
      ∃ K : ℕ, (∑ j : Fin 6, (W247 j : ℚ) * f (6 * r + j.val + 1)) = (K : ℚ) := by
    intro r hr
    have hr_lt : r < m := Finset.mem_range.mp hr
    obtain ⟨q, hq⟩ := block247_dvd r
    refine ⟨2 ^ (n₀ - 247 ^ (6 * r + 6)) * q, ?_⟩
    have hden_ne : ((247 ^ (6 * r + 6) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (by norm_num))
    apply (mul_right_cancel₀ hden_ne)
    rw [Finset.sum_mul]
    have hlhs : ∑ j : Fin 6, (W247 j : ℚ) * f (6 * r + j.val + 1) *
        ((247 ^ (6 * r + 6) : ℕ) : ℚ) =
        ((2 ^ (n₀ - 247 ^ (6 * r + 6)) : ℕ) : ℚ) *
          ((∑ j : Fin 6,
            X247 j * 2 ^ (247 ^ (6 * r + 6) - 247 ^ (6 * r + j.val + 1)) : ℕ) : ℚ) := by
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj5 : j.val ≤ 5 := by omega
      have hle1 : 6 * r + j.val + 1 ≤ 6 * r + 6 := by omega
      have hle2 : 6 * r + 6 ≤ 6 * m := by omega
      have hpow1 : 247 ^ (6 * r + j.val + 1) ≤ 247 ^ (6 * r + 6) :=
        Nat.pow_le_pow_right (by norm_num) hle1
      have hpow2 : 247 ^ (6 * r + 6) ≤ n₀ := Nat.pow_le_pow_right (by norm_num) hle2
      have hexp2 : n₀ - 247 ^ (6 * r + j.val + 1) =
          (n₀ - 247 ^ (6 * r + 6)) + (247 ^ (6 * r + 6) - 247 ^ (6 * r + j.val + 1)) := by omega
      have hpow247 : 247 ^ (6 * r + 6) = 247 ^ (5 - j.val) * 247 ^ (6 * r + j.val + 1) := by
        rw [← pow_add]; congr 1; omega
      have hne_j : ((247 ^ (6 * r + j.val + 1) : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (pow_ne_zero _ (by norm_num))
      dsimp only [f, X247]
      rw [hexp2, pow_add (2 : ℚ)]
      have hdiv : ((247 ^ (6 * r + 6) : ℕ) : ℚ) / ((247 ^ (6 * r + j.val + 1) : ℕ) : ℚ) =
          ((247 ^ (5 - j.val) : ℕ) : ℚ) := by
        rw [hpow247]
        push_cast
        field_simp [hne_j]
      calc
        (W247 j : ℚ) *
            ((2 : ℚ) ^ (n₀ - 247 ^ (6 * r + 6)) *
              (2 : ℚ) ^ (247 ^ (6 * r + 6) - 247 ^ (6 * r + j.val + 1)) /
              ((247 ^ (6 * r + j.val + 1) : ℕ) : ℚ)) *
            ((247 ^ (6 * r + 6) : ℕ) : ℚ)
          = (W247 j : ℚ) * (2 : ℚ) ^ (n₀ - 247 ^ (6 * r + 6)) *
              (2 : ℚ) ^ (247 ^ (6 * r + 6) - 247 ^ (6 * r + j.val + 1)) *
              (((247 ^ (6 * r + 6) : ℕ) : ℚ) / ((247 ^ (6 * r + j.val + 1) : ℕ) : ℚ)) := by
            ring
        _ = (W247 j : ℚ) * (2 : ℚ) ^ (n₀ - 247 ^ (6 * r + 6)) *
              (2 : ℚ) ^ (247 ^ (6 * r + 6) - 247 ^ (6 * r + j.val + 1)) *
              ((247 ^ (5 - j.val) : ℕ) : ℚ) := by rw [hdiv]
        _ = ((2 ^ (n₀ - 247 ^ (6 * r + 6)) : ℕ) : ℚ) *
              ((247 ^ (5 - j.val) * W247 j *
                2 ^ (247 ^ (6 * r + 6) - 247 ^ (6 * r + j.val + 1)) : ℕ) : ℚ) := by
            push_cast
            ring
    rw [hlhs, hq]
    push_cast
    ring
  classical
  choose g hg using hblock_nat
  refine ⟨∑ r ∈ (Finset.range m).attach, g r.val r.property, ?_⟩
  rw [hpref_blocks, ← Finset.sum_attach (Finset.range m)]
  push_cast
  exact Finset.sum_congr rfl fun r _ => hg r.val r.property

/-- For every `m ≥ 1` and every `n ∈ [247 ^ (6 * m), 247 ^ (6 * m + 1))`, the shifted fractional
part `Int.fract (2 ^ n * counterexample247)` lies in `[0, 1 / 2)`. -/
private lemma fract_counterexample247_lt_half (m : ℕ) (hm : 1 ≤ m) (n : ℕ)
    (hlo : 247 ^ (6 * m) ≤ n) (hhi : n < 247 ^ (6 * m + 1)) :
    Int.fract ((2 : ℝ) ^ n * counterexample247) ∈ Set.Ico (0 : ℝ) (1 / 2) := by
  set n₀ : ℕ := 247 ^ (6 * m)
  have hn₀_ge1 : 1 ≤ n₀ := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨K, hK⟩ := counterexample247_prefixRat_is_nat m
  let tail : ℝ := (2 : ℝ) ^ n * counterexample247 -
    (2 : ℝ) ^ (n - n₀) *
      (weightedPrefixRat 2 counterexample247Weights counterexample247Bases n₀ : ℝ)
  have hlog247 : Nat.log 247 n₀ = 6 * m := Nat.log_pow (by norm_num) (6 * m)
  have hlog2 : Nat.log (247 ^ 2) n₀ = 3 * m := by
    rw [nat_log_pow_eq_div (by norm_num) (by norm_num) hn₀_ge1, hlog247]; omega
  have hlog3 : Nat.log (247 ^ 3) n₀ = 2 * m := by
    rw [nat_log_pow_eq_div (by norm_num) (by norm_num) hn₀_ge1, hlog247]; omega
  have hlog6 : Nat.log (247 ^ 6) n₀ = m := by
    rw [nat_log_pow_eq_div (by norm_num) (by norm_num) hn₀_ge1, hlog247]; omega
  -- Kick-free check for every base `247 ^ a` on `(247 ^ (6 * m), 247 ^ (6 * m + 1))`
  have hkick : ∀ r : Fin 4, ∀ k : ℕ, 1 ≤ k →
      ¬ (n₀ < (counterexample247Bases r) ^ k ∧
          (counterexample247Bases r) ^ k < 247 ^ (6 * m + 1)) := by
    intro r k _ ⟨h1, h2⟩
    have hpow_form : ∃ e : ℕ, (counterexample247Bases r) ^ k = 247 ^ e := by
      fin_cases r
      · exact ⟨k, by rw [show counterexample247Bases ⟨0, _⟩ = 247 from rfl]⟩
      · exact ⟨2 * k, by rw [show counterexample247Bases ⟨1, _⟩ = 247 ^ 2 from rfl, ← pow_mul]⟩
      · exact ⟨3 * k, by rw [show counterexample247Bases ⟨2, _⟩ = 247 ^ 3 from rfl, ← pow_mul]⟩
      · exact ⟨6 * k, by rw [show counterexample247Bases ⟨3, _⟩ = 247 ^ 6 from rfl, ← pow_mul]⟩
    obtain ⟨e, he⟩ := hpow_form
    rw [he] at h1 h2
    have he1 : 6 * m < e := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 247)).mp h1
    have he2 : e < 6 * m + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 247)).mp h2
    omega
  have hpref_cast :
      (weightedPrefixRat 2 counterexample247Weights counterexample247Bases n₀ : ℝ) =
        ∑ r : Fin 4, (counterexample247Weights r : ℝ) *
          ∑ k ∈ Finset.Icc 1 (Nat.log (counterexample247Bases r) n₀),
            ((2 : ℝ) ^ (n₀ - (counterexample247Bases r) ^ k)) /
              (((counterexample247Bases r) ^ k : ℕ) : ℝ) := by
    simp only [weightedPrefixRat]
    push_cast
    rfl
  have htail_eq : tail = ∑ r : Fin 4, (counterexample247Weights r : ℝ) *
      ((2 : ℝ) ^ n * stonehamConst 2 (counterexample247Bases r) -
        (2 : ℝ) ^ (n - n₀) *
          ∑ k ∈ Finset.Icc 1 (Nat.log (counterexample247Bases r) n₀),
            ((2 : ℝ) ^ (n₀ - (counterexample247Bases r) ^ k)) /
              (((counterexample247Bases r) ^ k : ℕ) : ℝ)) := by
    dsimp only [tail]
    rw [counterexample247, weightedMultiStonehamSum, hpref_cast, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hc_ge2 : ∀ r : Fin 4, 2 ≤ counterexample247Bases r := by
    intro r
    fin_cases r <;> norm_num [counterexample247Bases]
  have htail_nonneg : 0 ≤ tail := by
    rw [htail_eq]
    refine Finset.sum_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg _) ?_
    exact (stonehamConst_split_bound_sharp (le_refl 2) (hc_ge2 r) hn₀_ge1 hlo hhi (hkick r)).1
  have htail_lt_half : tail < (1 : ℝ) / 2 := by
    have hinv_le : ((2 : ℝ)⁻¹) ^ (247 ^ (6 * m + 1) - n) ≤ (1 : ℝ) / 2 := by
      have h1 : 1 ≤ 247 ^ (6 * m + 1) - n := by omega
      calc
        ((2 : ℝ)⁻¹) ^ (247 ^ (6 * m + 1) - n) ≤ ((2 : ℝ)⁻¹) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
        _ = (1 : ℝ) / 2 := by norm_num
    have hterm_bound : ∀ r : Fin 4,
        (counterexample247Weights r : ℝ) *
          ((2 : ℝ) ^ n * stonehamConst 2 (counterexample247Bases r) -
            (2 : ℝ) ^ (n - n₀) *
              ∑ k ∈ Finset.Icc 1 (Nat.log (counterexample247Bases r) n₀),
                ((2 : ℝ) ^ (n₀ - (counterexample247Bases r) ^ k)) /
                  (((counterexample247Bases r) ^ k : ℕ) : ℝ)) ≤
          (counterexample247Weights r : ℝ) /
            (((counterexample247Bases r) ^
              (Nat.log (counterexample247Bases r) n₀ + 1) : ℕ) : ℝ) := by
      intro r
      have hsp :=
        (stonehamConst_split_bound_sharp (le_refl 2) (hc_ge2 r) hn₀_ge1 hlo hhi (hkick r)).2
      calc
        _ ≤ (counterexample247Weights r : ℝ) *
              ((2 / (((counterexample247Bases r) ^
                  (Nat.log (counterexample247Bases r) n₀ + 1) : ℕ) : ℝ)) *
                ((2 : ℝ)⁻¹) ^ (247 ^ (6 * m + 1) - n)) :=
            mul_le_mul_of_nonneg_left hsp (Nat.cast_nonneg _)
        _ ≤ (counterexample247Weights r : ℝ) *
              ((2 / (((counterexample247Bases r) ^
                  (Nat.log (counterexample247Bases r) n₀ + 1) : ℕ) : ℝ)) *
                ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hinv_le (by positivity)) (Nat.cast_nonneg _)
        _ = (counterexample247Weights r : ℝ) /
              (((counterexample247Bases r) ^
                (Nat.log (counterexample247Bases r) n₀ + 1) : ℕ) : ℝ) := by
            ring
    have hsum_le : tail ≤
        ∑ r : Fin 4, (counterexample247Weights r : ℝ) /
          (((counterexample247Bases r) ^ (Nat.log (counterexample247Bases r) n₀ + 1) : ℕ) : ℝ) := by
      rw [htail_eq]
      exact Finset.sum_le_sum fun r _ => hterm_bound r
    have h7 : (247 : ℝ) ^ 7 ≤ (247 : ℝ) ^ (6 * m + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h8 : (247 : ℝ) ^ 8 ≤ ((247 : ℝ) ^ 2) ^ (3 * m + 1) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h9 : (247 : ℝ) ^ 9 ≤ ((247 : ℝ) ^ 3) ^ (2 * m + 1) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h12 : (247 : ℝ) ^ 12 ≤ ((247 : ℝ) ^ 6) ^ (m + 1) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [Fin.sum_univ_four] at hsum_le
    rw [counterexample247Weights_0, counterexample247Weights_1, counterexample247Weights_2,
      counterexample247Weights_3, counterexample247Bases_0, counterexample247Bases_1,
      counterexample247Bases_2, counterexample247Bases_3, hlog247, hlog2, hlog3, hlog6] at hsum_le
    push_cast at hsum_le
    have hb0 : (122018 : ℝ) / (247 : ℝ) ^ (6 * m + 1) ≤ (122018 : ℝ) / (247 : ℝ) ^ 7 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) h7
    have hb1 : (30016922 : ℝ) / ((247 : ℝ) ^ 2) ^ (3 * m + 1) ≤
        (30016922 : ℝ) / (247 : ℝ) ^ 8 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) h8
    have hb2 : (3722159091 : ℝ) / ((247 : ℝ) ^ 3) ^ (2 * m + 1) ≤
        (3722159091 : ℝ) / (247 : ℝ) ^ 9 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) h9
    have hb3 : (56088202915006248 : ℝ) / ((247 : ℝ) ^ 6) ^ (m + 1) ≤
        (56088202915006248 : ℝ) / (247 : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) h12
    have hnum : (122018 : ℝ) / (247 : ℝ) ^ 7 + (30016922 : ℝ) / (247 : ℝ) ^ 8 +
        (3722159091 : ℝ) / (247 : ℝ) ^ 9 + (56088202915006248 : ℝ) / (247 : ℝ) ^ 12 <
        (1 : ℝ) / 2 := by
      norm_num
    linarith
  have hshift_eq : (2 : ℝ) ^ n * counterexample247 =
      tail + (((2 ^ (n - n₀) * K : ℕ) : ℤ) : ℝ) := by
    have hK_real :
        (weightedPrefixRat 2 counterexample247Weights counterexample247Bases n₀ : ℝ) = (K : ℝ) := by
      exact_mod_cast hK
    simp only [tail, hK_real]
    push_cast
    ring
  rw [hshift_eq, Int.fract_add_intCast,
    Int.fract_eq_self.mpr ⟨htail_nonneg, htail_lt_half.trans (by norm_num : (1 : ℝ) / 2 < 1)⟩]
  exact ⟨htail_nonneg, htail_lt_half⟩

/-- Every binary digit of `counterexample247` in `[247 ^ (6 * m), 247 ^ (6 * m + 1))` (`m ≥ 1`)
equals `0`. -/
theorem baseDigit_counterexample247_eq_zero (m : ℕ) (hm : 1 ≤ m) (n : ℕ)
    (hlo : 247 ^ (6 * m) ≤ n) (hhi : n < 247 ^ (6 * m + 1)) :
    baseDigit 2 counterexample247 n = 0 := by
  have hmem := fract_counterexample247_lt_half m hm n hlo hhi
  have hiff := block_iff_mem_interval_base 2 (le_refl 2) counterexample247
    (weightedMultiStonehamSum_nonneg 2 counterexample247Weights counterexample247Bases)
    n 1 (fun _ => (0 : Fin 2))
  have hblock : blockValueBase 2 1 (fun _ => (0 : Fin 2)) = 0 := rfl
  simp only [hblock, Nat.cast_zero, zero_div, zero_add, pow_one] at hiff
  have h0 := hiff.mpr hmem ⟨0, by omega⟩
  simpa only [add_zero, Fin.val_zero] using h0

/-- **Explicit non-normal counterexample**: the 4-term positive-weighted Stoneham sum
`counterexample247` at `b = 2, g = 247 = 13 * 19` is NOT normal in base `2` (the fraction of
indices with `Int.fract (2 ^ n * counterexample247) ∈ [0, 1/2)` is at least `246 / 247` along
`N = 247 ^ (6 * m + 1)`). -/
theorem not_isNormalInBase_counterexample247 :
    ¬ IsNormalInBase 2 counterexample247 := by
  intro hnorm
  have htend := hnorm 0 ((1 : ℝ) / 2) le_rfl (by norm_num) (by norm_num)
  rw [sub_zero] at htend
  have hev := htend.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) / 2 < 3 / 4))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let m : ℕ := max 1 N₀
  have hm : 1 ≤ m := le_max_left 1 N₀
  set N : ℕ := 247 ^ (6 * m + 1)
  have hN_ge : N₀ ≤ N := by
    have h1 : N₀ ≤ m := le_max_right 1 N₀
    have h2 : m ≤ 6 * m + 1 := by omega
    have h3 : 6 * m + 1 ≤ 2 ^ (6 * m + 1) := Nat.lt_two_pow_self.le
    have h4 : 2 ^ (6 * m + 1) ≤ 247 ^ (6 * m + 1) := Nat.pow_le_pow_left (by norm_num) _
    omega
  have hlt := hN₀ N hN_ge
  have hsub : Finset.Ico (247 ^ (6 * m)) N ⊆
      (Finset.range N).filter
        (fun n => Int.fract ((2 : ℝ) ^ n * counterexample247) ∈ Set.Ico (0 : ℝ) (1 / 2)) := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hhi,
      fract_counterexample247_lt_half m hm n hlo hhi⟩
  have hcard_ge : 246 * 247 ^ (6 * m) ≤
      ((Finset.range N).filter
        (fun n => Int.fract ((2 : ℝ) ^ n * counterexample247) ∈ Set.Ico (0 : ℝ) (1 / 2))).card := by
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Ico] at h1
    have h2 : N - 247 ^ (6 * m) = 246 * 247 ^ (6 * m) := by
      simp only [N, pow_succ]
      omega
    rwa [h2] at h1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast pow_pos (by norm_num : 0 < 247) (6 * m + 1)
  have hfreq_ge : (246 : ℝ) / 247 ≤
      (((Finset.range N).filter
        (fun n => Int.fract ((2 : ℝ) ^ n * counterexample247) ∈
          Set.Ico (0 : ℝ) (1 / 2))).card : ℝ) / (N : ℝ) := by
    have hcardR : (246 : ℝ) * (247 : ℝ) ^ (6 * m) ≤
        (((Finset.range N).filter
          (fun n => Int.fract ((2 : ℝ) ^ n * counterexample247) ∈
            Set.Ico (0 : ℝ) (1 / 2))).card : ℝ) := by
      exact_mod_cast hcard_ge
    have hNR : (N : ℝ) = 247 * (247 : ℝ) ^ (6 * m) := by
      simp only [N, pow_succ]
      push_cast
      ring
    rw [div_le_div_iff₀ (by norm_num) hN_pos, hNR]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 247) (6 * m)]
  linarith

/-- **Sharpness witness**: there exists a nonempty finite positive-weighted sum of base-`2`
normal Stoneham constants (`c r ≥ 2`, `Nat.Coprime (c r) 2`, `w r ≥ 1`) that is NOT normal in
base `2`—demonstrating that `PairwiseMultIndep` is essential for composite bases. -/
theorem exists_pos_weighted_multiStoneham_not_isNormalInBase :
    ∃ (s : ℕ) (w c : Fin s → ℕ),
      1 ≤ s ∧ (∀ r, 1 ≤ w r) ∧ (∀ r, 2 ≤ c r) ∧ (∀ r, Nat.Coprime (c r) 2) ∧
      ¬ IsNormalInBase 2 (weightedMultiStonehamSum 2 w c) := by
  refine ⟨4, counterexample247Weights, counterexample247Bases, by norm_num, ?_, ?_, ?_,
    not_isNormalInBase_counterexample247⟩
  · intro r
    fin_cases r <;> norm_num [counterexample247Weights]
  · intro r
    fin_cases r <;> norm_num [counterexample247Bases]
  · intro r
    fin_cases r <;> decide

end PiDisjunctivity.Stoneham
