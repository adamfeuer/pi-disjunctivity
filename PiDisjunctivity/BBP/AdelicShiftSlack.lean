/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Rat.Lemmas

import Mathlib.Tactic

/-!
# Adelic product-formula identity and shift-slack conservation law

This module formalizes the global product-formula identity on `ℚˣ` separating the archimedean
place, the `2`-adic place, and the odd rational part, together with its parameter-free
**Adelic Shift-Slack Conservation Law** governing any sequence of rational approximations to a
real target `ξ : ℝ`:

1. **Exact `2`-adic / odd factorization of rationals (`ratOddDen`, `ratOddNum`, `ratTwoVal`,
   `ratTwoAdicAbs`):**
   Every `q : ℚ` has positive odd denominator part `ratOddDen q = ordCompl[2] q.den` (`Odd`),
   odd numerator part `ratOddNum q = ordCompl[2] q.num.natAbs`, `2`-adic valuation
   `ratTwoVal q : ℤ`, and `2`-adic absolute value `ratTwoAdicAbs q : ℝ`, satisfying the exact
   three-factor Ostrowski product identity (`rat_arch_twoAdic_odd_product_eq_one`) for all `q ≠ 0`:
   `|(q : ℝ)| * ratTwoAdicAbs q * ((ratOddDen q : ℝ) / (ratOddNum q : ℝ)) = 1`.
2. **Odd-denominator LCM divisibility and explosion (`ratOddDen_sub_dvd_lcm`,
   `ratOddDen_lcm_ge_inv_arch_twoAdic`, `ratOddDen_mul_ge_inv_arch_twoAdic`):**
   For any distinct rationals `r₁ ≠ r₂`, `ratOddDen (r₂ - r₁)` divides
   `(ratOddDen r₁).lcm (ratOddDen r₂)`, forcing
   `1 / (|((r₂ - r₁ : ℚ) : ℝ)| * ratTwoAdicAbs (r₂ - r₁))`
   `≤ ((ratOddDen r₁).lcm (ratOddDen r₂) : ℝ)`.
3. **Parameter-free Adelic Shift-Slack Conservation Law (`adelic_shift_slack_conservation`):**
   For any `ξ : ℝ` and distinct `r₁ ≠ r₂ : ℚ` with `ε₁ = |ξ - r₁| > 0` and `ε₂ = |ξ - r₂| > 0`,
   the product of base-`16` odd-denominator shift slacks satisfies unconditionally:
   `8 * min ε₁ ε₂ / ratTwoAdicAbs (r₂ - r₁)`
   `≤ 16 * ε₁ * ε₂ / ((ε₁ + ε₂) * ratTwoAdicAbs (r₂ - r₁))`
   `≤ (4 * (ratOddDen r₁ : ℝ) * ε₁) * (4 * (ratOddDen r₂ : ℝ) * ε₂)`.
4. **Feasible-shift exclusion, nested odd denominators, pure-dyadic divergence, and `Real.pi`
   instantiation (`max_adelic_shift_slack_ge_one`, `exists_neighbor_no_strict_shift`,
   `nested_adelic_shift_slack_ge`, `pure_dyadic_ratTwoAdicAbs_ge`,
   `pi_adelic_shift_slack_conservation`, `pi_exists_neighbor_no_strict_shift`):**
   Whenever `ratTwoAdicAbs (r₂ - r₁) ≤ 8 * min |ξ - r₁| |ξ - r₂|`, at least one neighbor
   `j ∈ {1, 2}` has `1 ≤ 4 * (ratOddDen r_j : ℝ) * |ξ - r_j|`, ruling out every strict feasible
   shift `4 * (ratOddDen r_j : ℝ) * |ξ - r_j| * (b : ℝ) ^ m < 1` (`1 ≤ b`, `m : ℕ`). Purely dyadic
   approximants (`ratOddDen r₁ = ratOddDen r₂ = 1`) must conversely satisfy
   `1 / (|ξ - r₁| + |ξ - r₂|) ≤ ratTwoAdicAbs (r₂ - r₁)`.

Universal base-`16` visitation `V`, `H(Real.pi)`, M4, and `PiHexadecimalDisjunctivity` remain open.
-/

public section

namespace PiDisjunctivity

/-- The odd part `ordCompl[2] q.den` of the reduced denominator of `q : ℚ`. -/
@[expose] def ratOddDen (q : ℚ) : ℕ :=
  ordCompl[2] q.den

/-- The odd part `ordCompl[2] q.num.natAbs` of the absolute reduced numerator of `q : ℚ`. -/
@[expose] def ratOddNum (q : ℚ) : ℕ :=
  ordCompl[2] q.num.natAbs

/-- The `2`-adic valuation `v₂(q) : ℤ` for `q ≠ 0` (defined as `0` at `q = 0`). -/
@[expose] def ratTwoVal (q : ℚ) : ℤ :=
  if q = 0 then 0 else (q.num.natAbs.factorization 2 : ℤ) - (q.den.factorization 2 : ℤ)

/-- The `2`-adic absolute value `|q|₂ = 2 ^ (-v₂(q)) : ℝ` (with `|0|₂ = 0`). -/
@[expose] noncomputable def ratTwoAdicAbs (q : ℚ) : ℝ :=
  if q = 0 then 0 else (2 : ℝ) ^ (-ratTwoVal q)

/-- `ratOddDen q` is strictly positive for every `q : ℚ`. -/
theorem ratOddDen_pos (q : ℚ) : 0 < ratOddDen q :=
  Nat.ordCompl_pos 2 q.den_nz

/-- `ratOddDen q` is odd for every `q : ℚ`. -/
theorem odd_ratOddDen (q : ℚ) : Odd (ratOddDen q) :=
  Nat.odd_iff.mpr <| Nat.two_dvd_ne_zero.mp <| Nat.not_dvd_ordCompl Nat.prime_two q.den_nz

/-- `ratOddNum q` is strictly positive whenever `q ≠ 0`. -/
theorem ratOddNum_pos {q : ℚ} (hq : q ≠ 0) : 0 < ratOddNum q :=
  Nat.ordCompl_pos 2 (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq))

/-- `ratOddNum q` is odd whenever `q ≠ 0`. -/
theorem odd_ratOddNum {q : ℚ} (hq : q ≠ 0) : Odd (ratOddNum q) :=
  Nat.odd_iff.mpr <| Nat.two_dvd_ne_zero.mp <|
    Nat.not_dvd_ordCompl Nat.prime_two (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq))

/-- `ratTwoAdicAbs q` is strictly positive whenever `q ≠ 0`. -/
theorem ratTwoAdicAbs_pos {q : ℚ} (hq : q ≠ 0) : 0 < ratTwoAdicAbs q := by
  unfold ratTwoAdicAbs
  simp only [hq, ↓reduceIte]
  positivity

/-- Exact three-factor Ostrowski product identity separating the archimedean absolute value,
the `2`-adic absolute value, and the odd rational part on `ℚˣ`. -/
theorem rat_arch_twoAdic_odd_product_eq_one {q : ℚ} (hq : q ≠ 0) :
    |(q : ℝ)| * ratTwoAdicAbs q * ((ratOddDen q : ℝ) / (ratOddNum q : ℝ)) = 1 := by
  have hnum_nz : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
  have hoddDen_pos : (0 : ℝ) < (ratOddDen q : ℝ) := Nat.cast_pos.mpr (ratOddDen_pos q)
  have hoddNum_pos : (0 : ℝ) < (ratOddNum q : ℝ) := Nat.cast_pos.mpr (ratOddNum_pos hq)
  have hnum_fact :
      (q.num.natAbs : ℝ) = (2 : ℝ) ^ (q.num.natAbs.factorization 2) * (ratOddNum q : ℝ) := by
    have hnat := Nat.ordProj_mul_ordCompl_eq_self q.num.natAbs 2
    exact_mod_cast hnat.symm
  have hden_fact :
      (q.den : ℝ) = (2 : ℝ) ^ (q.den.factorization 2) * (ratOddDen q : ℝ) := by
    have hnat := Nat.ordProj_mul_ordCompl_eq_self q.den 2
    exact_mod_cast hnat.symm
  have habs_num : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have habs_q : |(q : ℝ)| = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, abs_div, habs_num, abs_of_pos hden_pos]
  have htwo :
      ratTwoAdicAbs q =
        (2 : ℝ) ^ (q.den.factorization 2) / (2 : ℝ) ^ (q.num.natAbs.factorization 2) := by
    unfold ratTwoAdicAbs ratTwoVal
    simp only [hq, ↓reduceIte, neg_sub]
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
  have h2a_ne : (2 : ℝ) ^ (q.num.natAbs.factorization 2) ≠ 0 := by positivity
  have h2b_ne : (2 : ℝ) ^ (q.den.factorization 2) ≠ 0 := by positivity
  rw [habs_q, htwo, hnum_fact, hden_fact]
  field_simp [hoddDen_pos.ne', hoddNum_pos.ne', h2a_ne, h2b_ne]

/-- Lower bound on `ratOddDen q` from the three-factor product identity (`ratOddNum q ≥ 1`). -/
theorem inv_arch_twoAdic_le_ratOddDen {q : ℚ} (hq : q ≠ 0) :
    1 / (|(q : ℝ)| * ratTwoAdicAbs q) ≤ (ratOddDen q : ℝ) := by
  have habs_pos : 0 < |(q : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hq)
  have htwo_pos : 0 < ratTwoAdicAbs q := ratTwoAdicAbs_pos hq
  have hprod_pos : 0 < |(q : ℝ)| * ratTwoAdicAbs q := mul_pos habs_pos htwo_pos
  have hnum_ge_one : (1 : ℝ) ≤ (ratOddNum q : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (ratOddNum_pos hq)
  have hnum_pos : (0 : ℝ) < (ratOddNum q : ℝ) := Nat.cast_pos.mpr (ratOddNum_pos hq)
  have hid := rat_arch_twoAdic_odd_product_eq_one hq
  rw [div_le_iff₀ hprod_pos]
  have hmul : |(q : ℝ)| * ratTwoAdicAbs q * (ratOddDen q : ℝ) = (ratOddNum q : ℝ) := by
    have hmul0 := congrArg (· * (ratOddNum q : ℝ)) hid
    have hsimp :
        |(q : ℝ)| * ratTwoAdicAbs q * ((ratOddDen q : ℝ) / (ratOddNum q : ℝ)) *
          (ratOddNum q : ℝ) =
        |(q : ℝ)| * ratTwoAdicAbs q * (ratOddDen q : ℝ) := by
      field_simp [hnum_pos.ne']
    linarith
  linarith

/-- The odd denominator of `r₂ - r₁` divides the LCM of the odd denominators of `r₁` and `r₂`. -/
theorem ratOddDen_sub_dvd_lcm (r₁ r₂ : ℚ) :
    ratOddDen (r₂ - r₁) ∣ (ratOddDen r₁).lcm (ratOddDen r₂) := by
  let a₁ := r₁.den.factorization 2
  let a₂ := r₂.den.factorization 2
  let L := (ratOddDen r₁).lcm (ratOddDen r₂)
  have hd1 : r₁.den ∣ 2 ^ max a₁ a₂ * L := by
    rw [← Nat.ordProj_mul_ordCompl_eq_self r₁.den 2]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (le_max_left a₁ a₂)) (Nat.dvd_lcm_left _ _)
  have hd2 : r₂.den ∣ 2 ^ max a₁ a₂ * L := by
    rw [← Nat.ordProj_mul_ordCompl_eq_self r₂.den 2]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (le_max_right a₁ a₂)) (Nat.dvd_lcm_right _ _)
  have hlcm : r₂.den.lcm r₁.den ∣ 2 ^ max a₁ a₂ * L := Nat.lcm_dvd hd2 hd1
  have hsub_den : (r₂ - r₁).den ∣ 2 ^ max a₁ a₂ * L :=
    (Rat.sub_den_dvd_lcm r₂ r₁).trans hlcm
  have hodd_dvd : ratOddDen (r₂ - r₁) ∣ 2 ^ max a₁ a₂ * L :=
    (Nat.ordCompl_dvd (r₂ - r₁).den 2).trans hsub_den
  have hcop : Nat.Coprime (ratOddDen (r₂ - r₁)) (2 ^ max a₁ a₂) :=
    (Nat.coprime_ordCompl Nat.prime_two (r₂ - r₁).den_nz).symm.pow_right (max a₁ a₂)
  exact hcop.dvd_of_dvd_mul_left hodd_dvd

/-- Unconditional product-formula lower bound on `(ratOddDen r₁).lcm (ratOddDen r₂)`. -/
theorem ratOddDen_lcm_ge_inv_arch_twoAdic {r₁ r₂ : ℚ} (hne : r₁ ≠ r₂) :
    1 / (|((r₂ - r₁ : ℚ) : ℝ)| * ratTwoAdicAbs (r₂ - r₁)) ≤
      ((ratOddDen r₁).lcm (ratOddDen r₂) : ℝ) := by
  have hsub : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hlcm_pos : 0 < (ratOddDen r₁).lcm (ratOddDen r₂) :=
    Nat.lcm_pos (ratOddDen_pos r₁) (ratOddDen_pos r₂)
  have hdvd_le : ratOddDen (r₂ - r₁) ≤ (ratOddDen r₁).lcm (ratOddDen r₂) :=
    Nat.le_of_dvd hlcm_pos (ratOddDen_sub_dvd_lcm r₁ r₂)
  exact (inv_arch_twoAdic_le_ratOddDen hsub).trans (by exact_mod_cast hdvd_le)

/-- Unconditional product-formula lower bound on `ratOddDen r₁ * ratOddDen r₂`. -/
theorem ratOddDen_mul_ge_inv_arch_twoAdic {r₁ r₂ : ℚ} (hne : r₁ ≠ r₂) :
    1 / (|((r₂ - r₁ : ℚ) : ℝ)| * ratTwoAdicAbs (r₂ - r₁)) ≤
      (ratOddDen r₁ : ℝ) * (ratOddDen r₂ : ℝ) := by
  have hmul_pos : 0 < ratOddDen r₁ * ratOddDen r₂ :=
    Nat.mul_pos (ratOddDen_pos r₁) (ratOddDen_pos r₂)
  have hlcm_le : (ratOddDen r₁).lcm (ratOddDen r₂) ≤ ratOddDen r₁ * ratOddDen r₂ :=
    Nat.le_of_dvd hmul_pos (Nat.lcm_dvd_mul _ _)
  have hcast :
      ((ratOddDen r₁).lcm (ratOddDen r₂) : ℝ) ≤ (ratOddDen r₁ : ℝ) * (ratOddDen r₂ : ℝ) := by
    exact_mod_cast hlcm_le
  exact (ratOddDen_lcm_ge_inv_arch_twoAdic hne).trans hcast

/-- **Parameter-Free Adelic Shift-Slack Conservation Law:**
for any real target `ξ` and any two distinct rational approximations `r₁ ≠ r₂` with positive
archimedean errors `|ξ - r₁| > 0` and `|ξ - r₂| > 0`, the product of base-`16` odd-denominator
shift slacks `(4 * ratOddDen r₁ * |ξ - r₁|) * (4 * ratOddDen r₂ * |ξ - r₂|)` is bounded below
unconditionally by `16 * |ξ - r₁| * |ξ - r₂| / ((|ξ - r₁| + |ξ - r₂|) * ratTwoAdicAbs (r₂ - r₁))`
and hence by `8 * min |ξ - r₁| |ξ - r₂| / ratTwoAdicAbs (r₂ - r₁)`. -/
theorem adelic_shift_slack_conservation (ξ : ℝ) {r₁ r₂ : ℚ} (hne : r₁ ≠ r₂)
    (hε₁ : 0 < |ξ - (r₁ : ℝ)|) (hε₂ : 0 < |ξ - (r₂ : ℝ)|) :
    8 * min |ξ - (r₁ : ℝ)| |ξ - (r₂ : ℝ)| / ratTwoAdicAbs (r₂ - r₁) ≤
      16 * |ξ - (r₁ : ℝ)| * |ξ - (r₂ : ℝ)| /
        ((|ξ - (r₁ : ℝ)| + |ξ - (r₂ : ℝ)|) * ratTwoAdicAbs (r₂ - r₁)) ∧
    16 * |ξ - (r₁ : ℝ)| * |ξ - (r₂ : ℝ)| /
        ((|ξ - (r₁ : ℝ)| + |ξ - (r₂ : ℝ)|) * ratTwoAdicAbs (r₂ - r₁)) ≤
      (4 * (ratOddDen r₁ : ℝ) * |ξ - (r₁ : ℝ)|) *
        (4 * (ratOddDen r₂ : ℝ) * |ξ - (r₂ : ℝ)|) := by
  let ε₁ : ℝ := |ξ - (r₁ : ℝ)|
  let ε₂ : ℝ := |ξ - (r₂ : ℝ)|
  have hsub : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have htwo_pos : 0 < ratTwoAdicAbs (r₂ - r₁) := ratTwoAdicAbs_pos hsub
  have habs_sub_pos : 0 < |((r₂ - r₁ : ℚ) : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hsub)
  have htri : |((r₂ - r₁ : ℚ) : ℝ)| ≤ ε₁ + ε₂ := by
    have hrew : ((r₂ - r₁ : ℚ) : ℝ) = (ξ - (r₁ : ℝ)) - (ξ - (r₂ : ℝ)) := by
      push_cast
      ring
    rw [hrew]
    exact (abs_sub _ _).trans (by dsimp [ε₁, ε₂]; linarith)
  refine ⟨?_, ?_⟩
  · have hsum_pos : 0 < (ε₁ + ε₂) * ratTwoAdicAbs (r₂ - r₁) := by positivity
    rw [div_le_div_iff₀ htwo_pos hsum_pos]
    have hmin_cases : min ε₁ ε₂ * (ε₁ + ε₂) ≤ 2 * ε₁ * ε₂ := by
      rcases le_total ε₁ ε₂ with hle | hle
      · rw [min_eq_left hle]
        nlinarith
      · rw [min_eq_right hle]
        nlinarith
    nlinarith
  · have hden_le :
        1 / ((ε₁ + ε₂) * ratTwoAdicAbs (r₂ - r₁)) ≤
          1 / (|((r₂ - r₁ : ℚ) : ℝ)| * ratTwoAdicAbs (r₂ - r₁)) := by
      apply one_div_le_one_div_of_le (mul_pos habs_sub_pos htwo_pos)
      exact mul_le_mul_of_nonneg_right htri htwo_pos.le
    have hmul_ge :
        1 / ((ε₁ + ε₂) * ratTwoAdicAbs (r₂ - r₁)) ≤
          (ratOddDen r₁ : ℝ) * (ratOddDen r₂ : ℝ) :=
      hden_le.trans (ratOddDen_mul_ge_inv_arch_twoAdic hne)
    have h16_pos : 0 ≤ 16 * ε₁ * ε₂ := by positivity
    have hscaled := mul_le_mul_of_nonneg_left hmul_ge h16_pos
    calc
      16 * ε₁ * ε₂ / ((ε₁ + ε₂) * ratTwoAdicAbs (r₂ - r₁))
          = (16 * ε₁ * ε₂) * (1 / ((ε₁ + ε₂) * ratTwoAdicAbs (r₂ - r₁))) := by ring
      _ ≤ (16 * ε₁ * ε₂) * ((ratOddDen r₁ : ℝ) * (ratOddDen r₂ : ℝ)) := hscaled
      _ = (4 * (ratOddDen r₁ : ℝ) * ε₁) * (4 * (ratOddDen r₂ : ℝ) * ε₂) := by ring

/-- Whenever `ratTwoAdicAbs (r₂ - r₁) ≤ 8 * min |ξ - r₁| |ξ - r₂|`, at least one of the two
neighbors has base-`16` odd-denominator shift slack `≥ 1`. -/
theorem max_adelic_shift_slack_ge_one (ξ : ℝ) {r₁ r₂ : ℚ} (hne : r₁ ≠ r₂)
    (hε₁ : 0 < |ξ - (r₁ : ℝ)|) (hε₂ : 0 < |ξ - (r₂ : ℝ)|)
    (htwo : ratTwoAdicAbs (r₂ - r₁) ≤ 8 * min |ξ - (r₁ : ℝ)| |ξ - (r₂ : ℝ)|) :
    1 ≤ max (4 * (ratOddDen r₁ : ℝ) * |ξ - (r₁ : ℝ)|)
            (4 * (ratOddDen r₂ : ℝ) * |ξ - (r₂ : ℝ)|) := by
  let s₁ : ℝ := 4 * (ratOddDen r₁ : ℝ) * |ξ - (r₁ : ℝ)|
  let s₂ : ℝ := 4 * (ratOddDen r₂ : ℝ) * |ξ - (r₂ : ℝ)|
  have hs₁_pos : 0 < s₁ := by
    have : (0 : ℝ) < (ratOddDen r₁ : ℝ) := Nat.cast_pos.mpr (ratOddDen_pos r₁)
    positivity
  have hs₂_pos : 0 < s₂ := by
    have : (0 : ℝ) < (ratOddDen r₂ : ℝ) := Nat.cast_pos.mpr (ratOddDen_pos r₂)
    positivity
  have hcons := adelic_shift_slack_conservation ξ hne hε₁ hε₂
  have htwo_pos : 0 < ratTwoAdicAbs (r₂ - r₁) := ratTwoAdicAbs_pos (sub_ne_zero.mpr hne.symm)
  have hone_le_prod : 1 ≤ s₁ * s₂ := by
    have h1 : 1 ≤ 8 * min |ξ - (r₁ : ℝ)| |ξ - (r₂ : ℝ)| / ratTwoAdicAbs (r₂ - r₁) :=
      (one_le_div htwo_pos).mpr htwo
    exact h1.trans (hcons.1.trans hcons.2)
  by_contra hlt
  push Not at hlt
  have hlt1 : s₁ < 1 := lt_of_le_of_lt (le_max_left s₁ s₂) hlt
  have hlt2 : s₂ < 1 := lt_of_le_of_lt (le_max_right s₁ s₂) hlt
  have hprod_lt : s₁ * s₂ < 1 := by nlinarith
  linarith

/-- Whenever `ratTwoAdicAbs (r₂ - r₁) ≤ 8 * min |ξ - r₁| |ξ - r₂|`, for every integer base `1 ≤ b`
and shift `m : ℕ`, at least one neighbor `r ∈ {r₁, r₂}` violates the strict feasible-shift
condition `4 * ratOddDen r * |ξ - r| * b ^ m < 1`. -/
theorem exists_neighbor_no_strict_shift (ξ : ℝ) {r₁ r₂ : ℚ} (hne : r₁ ≠ r₂)
    (hε₁ : 0 < |ξ - (r₁ : ℝ)|) (hε₂ : 0 < |ξ - (r₂ : ℝ)|)
    (htwo : ratTwoAdicAbs (r₂ - r₁) ≤ 8 * min |ξ - (r₁ : ℝ)| |ξ - (r₂ : ℝ)|)
    (b m : ℕ) (hb : 1 ≤ b) :
    ¬ (4 * (ratOddDen r₁ : ℝ) * |ξ - (r₁ : ℝ)| * (b : ℝ) ^ m < 1) ∨
      ¬ (4 * (ratOddDen r₂ : ℝ) * |ξ - (r₂ : ℝ)| * (b : ℝ) ^ m < 1) := by
  have hmax := max_adelic_shift_slack_ge_one ξ hne hε₁ hε₂ htwo
  have hbm : (1 : ℝ) ≤ (b : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hb)
  rcases le_max_iff.mp hmax with h1 | h2
  · left
    have hmul : 1 ≤ 4 * (ratOddDen r₁ : ℝ) * |ξ - (r₁ : ℝ)| * (b : ℝ) ^ m := by nlinarith
    linarith
  · right
    have hmul : 1 ≤ 4 * (ratOddDen r₂ : ℝ) * |ξ - (r₂ : ℝ)| * (b : ℝ) ^ m := by nlinarith
    linarith

/-- Square-root-free shift-slack lower bound for nested odd denominators
(`ratOddDen r₁ ∣ ratOddDen r₂`, e.g. `ℤ[1/3]` or LCM-accumulating rational series). -/
theorem nested_adelic_shift_slack_ge (ξ : ℝ) {r₁ r₂ : ℚ} (hne : r₁ ≠ r₂)
    (hdvd : ratOddDen r₁ ∣ ratOddDen r₂) :
    4 * |ξ - (r₂ : ℝ)| /
        ((|ξ - (r₁ : ℝ)| + |ξ - (r₂ : ℝ)|) * ratTwoAdicAbs (r₂ - r₁)) ≤
      4 * (ratOddDen r₂ : ℝ) * |ξ - (r₂ : ℝ)| := by
  have hsub : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have htwo_pos : 0 < ratTwoAdicAbs (r₂ - r₁) := ratTwoAdicAbs_pos hsub
  have habs_sub_pos : 0 < |((r₂ - r₁ : ℚ) : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hsub)
  have hlcm_eq : (ratOddDen r₁).lcm (ratOddDen r₂) = ratOddDen r₂ := Nat.lcm_eq_right hdvd
  have htri : |((r₂ - r₁ : ℚ) : ℝ)| ≤ |ξ - (r₁ : ℝ)| + |ξ - (r₂ : ℝ)| := by
    have hrew : ((r₂ - r₁ : ℚ) : ℝ) = (ξ - (r₁ : ℝ)) - (ξ - (r₂ : ℝ)) := by
      push_cast
      ring
    rw [hrew]
    exact abs_sub _ _
  have hden_le :
      1 / ((|ξ - (r₁ : ℝ)| + |ξ - (r₂ : ℝ)|) * ratTwoAdicAbs (r₂ - r₁)) ≤
        1 / (|((r₂ - r₁ : ℚ) : ℝ)| * ratTwoAdicAbs (r₂ - r₁)) := by
    apply one_div_le_one_div_of_le (mul_pos habs_sub_pos htwo_pos)
    exact mul_le_mul_of_nonneg_right htri htwo_pos.le
  have hodd2_ge :
      1 / ((|ξ - (r₁ : ℝ)| + |ξ - (r₂ : ℝ)|) * ratTwoAdicAbs (r₂ - r₁)) ≤
        (ratOddDen r₂ : ℝ) := by
    have hlcm_ge := ratOddDen_lcm_ge_inv_arch_twoAdic hne
    rw [hlcm_eq] at hlcm_ge
    exact hden_le.trans hlcm_ge
  have h4pos : 0 ≤ 4 * |ξ - (r₂ : ℝ)| := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hodd2_ge h4pos
  calc
    4 * |ξ - (r₂ : ℝ)| /
        ((|ξ - (r₁ : ℝ)| + |ξ - (r₂ : ℝ)|) * ratTwoAdicAbs (r₂ - r₁))
        = (4 * |ξ - (r₂ : ℝ)|) *
            (1 / ((|ξ - (r₁ : ℝ)| + |ξ - (r₂ : ℝ)|) * ratTwoAdicAbs (r₂ - r₁))) := by ring
    _ ≤ (4 * |ξ - (r₂ : ℝ)|) * (ratOddDen r₂ : ℝ) := hscaled
    _ = 4 * (ratOddDen r₂ : ℝ) * |ξ - (r₂ : ℝ)| := by ring

/-- Dual pure-dyadic `2`-adic divergence law: if `r₁ ≠ r₂` both have trivial odd denominator part
(`ratOddDen r₁ = 1` and `ratOddDen r₂ = 1`), then `ratTwoAdicAbs (r₂ - r₁)` is bounded below by
`1 / (|ξ - r₁| + |ξ - r₂|)`. -/
theorem pure_dyadic_ratTwoAdicAbs_ge (ξ : ℝ) {r₁ r₂ : ℚ} (hne : r₁ ≠ r₂)
    (ho₁ : ratOddDen r₁ = 1) (ho₂ : ratOddDen r₂ = 1) :
    1 / (|ξ - (r₁ : ℝ)| + |ξ - (r₂ : ℝ)|) ≤ ratTwoAdicAbs (r₂ - r₁) := by
  have hsub : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have htwo_pos : 0 < ratTwoAdicAbs (r₂ - r₁) := ratTwoAdicAbs_pos hsub
  have habs_pos : 0 < |((r₂ - r₁ : ℚ) : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hsub)
  have htri : |((r₂ - r₁ : ℚ) : ℝ)| ≤ |ξ - (r₁ : ℝ)| + |ξ - (r₂ : ℝ)| := by
    have hrew : ((r₂ - r₁ : ℚ) : ℝ) = (ξ - (r₁ : ℝ)) - (ξ - (r₂ : ℝ)) := by
      push_cast
      ring
    rw [hrew]
    exact abs_sub _ _
  have hsum_pos : 0 < |ξ - (r₁ : ℝ)| + |ξ - (r₂ : ℝ)| := lt_of_lt_of_le habs_pos htri
  have hmul := ratOddDen_mul_ge_inv_arch_twoAdic hne
  have hmul' : 1 / (|((r₂ - r₁ : ℚ) : ℝ)| * ratTwoAdicAbs (r₂ - r₁)) ≤ 1 := by
    simpa [ho₁, ho₂] using hmul
  have h1 : 1 ≤ |((r₂ - r₁ : ℚ) : ℝ)| * ratTwoAdicAbs (r₂ - r₁) :=
    (div_le_one (mul_pos habs_pos htwo_pos)).mp hmul'
  have h2 : 1 ≤ (|ξ - (r₁ : ℝ)| + |ξ - (r₂ : ℝ)|) * ratTwoAdicAbs (r₂ - r₁) :=
    h1.trans (mul_le_mul_of_nonneg_right htri htwo_pos.le)
  exact (div_le_iff₀ hsum_pos).mpr (by linarith)

/-- Unconditional instantiation of the Adelic Shift-Slack Conservation Law on `Real.pi`
(via `irrational_pi`). -/
theorem pi_adelic_shift_slack_conservation {r₁ r₂ : ℚ} (hne : r₁ ≠ r₂) :
    8 * min |Real.pi - (r₁ : ℝ)| |Real.pi - (r₂ : ℝ)| / ratTwoAdicAbs (r₂ - r₁) ≤
      16 * |Real.pi - (r₁ : ℝ)| * |Real.pi - (r₂ : ℝ)| /
        ((|Real.pi - (r₁ : ℝ)| + |Real.pi - (r₂ : ℝ)|) * ratTwoAdicAbs (r₂ - r₁)) ∧
    16 * |Real.pi - (r₁ : ℝ)| * |Real.pi - (r₂ : ℝ)| /
        ((|Real.pi - (r₁ : ℝ)| + |Real.pi - (r₂ : ℝ)|) * ratTwoAdicAbs (r₂ - r₁)) ≤
      (4 * (ratOddDen r₁ : ℝ) * |Real.pi - (r₁ : ℝ)|) *
        (4 * (ratOddDen r₂ : ℝ) * |Real.pi - (r₂ : ℝ)|) := by
  have h₁ : 0 < |Real.pi - (r₁ : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (irrational_pi.ne_rat r₁))
  have h₂ : 0 < |Real.pi - (r₂ : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (irrational_pi.ne_rat r₂))
  exact adelic_shift_slack_conservation Real.pi hne h₁ h₂

/-- Unconditional instantiation of strict feasible-shift exclusion on `Real.pi`:
for any distinct `r₁ ≠ r₂ : ℚ` with
`ratTwoAdicAbs (r₂ - r₁) ≤ 8 * min |Real.pi - r₁| |Real.pi - r₂|`, at least one neighbor has no
strict feasible base-`b` shift (`1 ≤ b`, `m : ℕ`). -/
theorem pi_exists_neighbor_no_strict_shift {r₁ r₂ : ℚ} (hne : r₁ ≠ r₂)
    (htwo : ratTwoAdicAbs (r₂ - r₁) ≤ 8 * min |Real.pi - (r₁ : ℝ)| |Real.pi - (r₂ : ℝ)|)
    (b m : ℕ) (hb : 1 ≤ b) :
    ¬ (4 * (ratOddDen r₁ : ℝ) * |Real.pi - (r₁ : ℝ)| * (b : ℝ) ^ m < 1) ∨
      ¬ (4 * (ratOddDen r₂ : ℝ) * |Real.pi - (r₂ : ℝ)| * (b : ℝ) ^ m < 1) := by
  have h₁ : 0 < |Real.pi - (r₁ : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (irrational_pi.ne_rat r₁))
  have h₂ : 0 < |Real.pi - (r₂ : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (irrational_pi.ne_rat r₂))
  exact exists_neighbor_no_strict_shift Real.pi hne h₁ h₂ htwo b m hb

end PiDisjunctivity
