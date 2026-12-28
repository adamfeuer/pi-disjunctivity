/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.BBP.CollisionVisitationBridge
public import PiDisjunctivity.Stoneham.Normality

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

/-!
# Uniform `O_I(1)` Fourier exceptional-direction lists, projective `5`-adic arithmetic direction
# lifts, and Pochhammer Euler–Beta steps

This module formalizes uniform `5`-adic exceptional-direction bounds and projective lifts:

1. **Uniformly bounded `5`-adic Fourier exceptional-direction lists (zero `WeylDifferencing`
   modules in its `14`-module transitive project import closure):** For `q = 5^(2r)` (`r ≥ 1`),
   `L ≥ 1`, any nonzero frequency `h ≠ 0`, and **any** real residual `Y : ℝ`, modulo-`5^(2r)`
   character orthogonality restricts the mean square to congruent index pairs, unit-modulus
   bounding removes `Y`-dependence from the estimate, and `5`-adic lifting-the-exponent proves
   `∑_{c < 5^(2r)} ‖fiveAdicWindowExpSum r L h Y c‖ ^ 2 ≤ 5^(2r) / L + 5 * gcd(|h|, 5^(2r-1))`
   (`sum_norm_sq_fiveAdicWindowExpSum_le`). Combining this with a Jordan-inequality Fejér witness
   proves that for every open subinterval `(a, b) ⊆ [0, 1]` and every `m > 2 / (b - a)^2`, at most
   `4 * (m - 1)^2 * (5^(2r) / L + 5 * (m - 1))` directions `c < 5^(2r)` miss `Set.Ioo a b` across
   `0 ≤ i < L` (`card_fiveAdicExceptionalDirections_le`), giving an explicit `(r, Y)`-independent
   constant `C` across all anchors `r ≥ 2` at `L_r = ((5^(2r) - 1) / 8) / 5`
   (`exists_uniform_bound_fiveAdicExceptionalDirections`).
2. **Projective `5`-adic cutoff prefix and compatible arithmetic direction tower:** Defining
   `bbpCutoffPrefixRat r` by truncating the BBP prefix at denominator `d ≤ 5^(2r)` (keeping
   `8 N_r + 6 = 5^(2r) + 5` in the residual), `not_five_dvd_mul_bbpCutoffPrefixRat_den` and
   `five_pow_dvd_bbpCutoffPrefixRat_step_num` prove via `25`-decimation (`d' = 25 * d`) and
   `5`-adic LTE that `5^(2r) * T_r` is `5`-integral and
   `5^(2r + 1) ∣ (5^(2(r+1)) * T_{r+1} - 5^(2r) * T_r).num` for all `r : ℕ`. Consequently the
   arithmetic primary directions `bbpPrimaryDir r < 5^(2r)` (`bbpPrimaryDir 1 = 9`) form a
   projectively compatible `5`-adic integer tower `bbpPrimaryDir (r + 1) % 5^(2r) = bbpPrimaryDir r`
   (`bbpPrimaryDir_succ_mod`) with `bbpPrimaryDir r % 5 = 4` for `r ≥ 1` (`bbpPrimaryDir_mod_five`)
   and `5`-integral remainder `T_r - a_r / 5^(2r)` (`not_five_dvd_sub_bbpPrimaryDir_den`).
3. **Exceptional-direction avoidance-to-`V` bridge and Pochhammer Euler–Beta rational step:**
   `bbpRecurrence_visit_of_bbpPrimaryDir_nonExceptional` and
   `bbpRecurrence_hitsOpenIntervals_late_of_cofinal_nonExceptional` prove that universal late
   visitation `V` follows under the stated cofinal non-membership hypothesis of
   `bbpPrimaryDir r` in the `O_I(1)`-bounded exceptional list of `Y_r = R_{N_r, k_r} - a_r / 5^(2r)`
   (because translation `Y'_r = R_{N_r, k_r} - d_r / 5^(2r)` satisfies
   `d_r ∉ E_r(Y'_r, I) ↔ ∃ i < L_r, Int.fract (16^i * R_{N_r, k_r}) ∈ I` for every `d_r < 5^(2r)`,
   the transfer uses only `bbpPrimaryDir_lt r`, so list cardinality and projective compatibility
   alone do not exclude eventual exceptional membership); and
   `bbpAccelShadowRat_succ_sub_eq_pochhammer` establishes the exact `ℚ` Pochhammer closed form for
   `bbpAccelShadowRat N (k + 1) - bbpAccelShadowRat N k` (`k < N`).

`V`, `H(Real.pi)`, and `PiHexadecimalDisjunctivity` remain open: excluding `bbpPrimaryDir r` from
the `O_I(1)`-bounded exceptional list of `Y_r` for cofinally many `r` remains an unproved arithmetic
selection obligation.
-/

public section

namespace PiDisjunctivity

open scoped ComplexConjugate

/-! ## Part 1: Uniform `O_I(1)` Fourier exceptional-direction lists -/

/-- Normalized length-`L` base-`16` exponential sum at integer frequency `h : ℤ` and `5`-adic
direction `c : ℕ` (`c / 5^(2r)`) over an arbitrary real residual `Y : ℝ`. -/
@[expose] noncomputable def fiveAdicWindowExpSum (r L : ℕ) (h : ℤ) (Y : ℝ) (c : ℕ) : ℂ :=
  (∑ i ∈ Finset.range L,
    Stoneham.eCircle ((h : ℝ) * (16 : ℝ) ^ i * (Y + (c : ℝ) / (5 : ℝ) ^ (2 * r)))) / (L : ℂ)

private lemma geom_sum_mul_complex (ζ : ℂ) (q : ℕ) :
    (∑ c ∈ Finset.range q, ζ ^ c) * (ζ - 1) = ζ ^ q - 1 := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

private lemma sum_eCircle_div_eq_ite (q : ℕ) (hq : 1 ≤ q) (m : ℤ) :
    (∑ c ∈ Finset.range q, Stoneham.eCircle ((m : ℝ) * (c : ℝ) / (q : ℝ))) =
      if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := Stoneham.eCircle ((m : ℝ) / (q : ℝ))
  have hterm (c : ℕ) : Stoneham.eCircle ((m : ℝ) * (c : ℝ) / (q : ℝ)) = ζ ^ c := by
    dsimp only [ζ]
    rw [show (m : ℝ) * (c : ℝ) / (q : ℝ) = ((m : ℝ) / (q : ℝ)) * (c : ℝ) by ring,
      Stoneham.eCircle_mul_nat]
  simp_rw [hterm]
  split_ifs with hdvd
  · obtain ⟨z, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      push_cast
      rw [mul_div_cancel_left₀ (z : ℝ) hq_ne, Stoneham.eCircle_int]
    simp [hζ1]
  · have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      dsimp only [ζ, Stoneham.eCircle] at h1
      obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.mp h1
      have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have harg_eq : (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) = (z : ℂ) := by
        apply mul_left_cancel₀ hpi_ne
        calc
          (2 * (Real.pi : ℂ) * Complex.I) * (((m : ℝ) / (q : ℝ) : ℝ) : ℂ)
            = 2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) := rfl
          _ = (z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hz
          _ = (2 * (Real.pi : ℂ) * Complex.I) * (z : ℂ) := mul_comm _ _
      have hreal_eq : (m : ℝ) / (q : ℝ) = (z : ℝ) := by
        have hre := congrArg Complex.re harg_eq
        simpa using hre
      have hmul_real : (m : ℝ) = (q : ℝ) * (z : ℝ) := by
        calc
          (m : ℝ) = ((m : ℝ) / (q : ℝ)) * (q : ℝ) := (div_mul_cancel₀ _ hq_ne).symm
          _ = (z : ℝ) * (q : ℝ) := by rw [hreal_eq]
          _ = (q : ℝ) * (z : ℝ) := mul_comm _ _
      have hint_eq : m = (q : ℤ) * z := by exact_mod_cast hmul_real
      exact hdvd ⟨z, hint_eq⟩
    have hζq : ζ ^ q = 1 := by
      dsimp only [ζ]
      rw [← Stoneham.eCircle_mul_nat, div_mul_cancel₀ _ hq_ne, Stoneham.eCircle_int]
    have hprod : (∑ c ∈ Finset.range q, ζ ^ c) * (ζ - 1) = 0 := by
      rw [geom_sum_mul_complex, hζq, sub_self]
    exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hζ_ne1)

private lemma multiplicity_five_sixteen_pow_sub_one {d : ℕ} (hd : d ≠ 0) :
    multiplicity 5 (16 ^ d - 1) = 1 + multiplicity 5 d := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hlte := Nat.multiplicity_pow_sub_pow (p := 5) (x := 16) (y := 1)
    (by decide) (by norm_num) (by norm_num) (by norm_num) hd
  have hm5_self : multiplicity 5 5 = 1 := by
    simpa only [pow_one] using (Nat.multiplicity_prime_pow (p := 5) 1)
  have hm15 : multiplicity 5 (16 - 1) = 1 := by
    have h15 : (16 - 1 : ℕ) = 3 * 5 := by norm_num
    rw [h15, Nat.multiplicity_mul (by norm_num) (by norm_num),
      multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 3), zero_add, hm5_self]
  simpa only [one_pow, hm15] using hlte

private lemma period_step_dvd_sub_of_five_pow_dvd (r : ℕ) (hr : 1 ≤ r)
    {h : ℤ} (hh : h ≠ 0) {i j : ℕ}
    (hdvd : ((5 ^ (2 * r) : ℕ) : ℤ) ∣ h * ((16 : ℤ) ^ i - (16 : ℤ) ^ j)) :
    let e := min (multiplicity 5 h.natAbs) (2 * r - 1)
    i % 5 ^ (2 * r - 1 - e) = j % 5 ^ (2 * r - 1 - e) := by
  intro e
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  wlog hij : j ≤ i generalizing i j
  · have hneg : ((5 ^ (2 * r) : ℕ) : ℤ) ∣ h * ((16 : ℤ) ^ j - (16 : ℤ) ^ i) := by
      have heq : h * ((16 : ℤ) ^ j - (16 : ℤ) ^ i) = -(h * ((16 : ℤ) ^ i - (16 : ℤ) ^ j)) := by
        ring
      rw [heq]
      exact dvd_neg.mpr hdvd
    exact (this hneg (le_of_not_ge hij)).symm
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rfl
  · let d := i - j
    have hd_pos : 0 < d := by omega
    have hpow_le : 16 ^ j ≤ 16 ^ i := Nat.pow_le_pow_right (by norm_num) (le_of_lt hlt)
    have h1_le : 1 ≤ 16 ^ d := Nat.one_le_pow d 16 (by norm_num)
    have hnat_dvd : 5 ^ (2 * r) ∣ h.natAbs * (16 ^ j * (16 ^ d - 1)) := by
      have habs_dvd : (5 ^ (2 * r) : ℕ) ∣ (h * ((16 : ℤ) ^ i - (16 : ℤ) ^ j)).natAbs :=
        Int.natCast_dvd.mp hdvd
      rw [Int.natAbs_mul] at habs_dvd
      have hsub_abs : ((16 : ℤ) ^ i - (16 : ℤ) ^ j).natAbs = 16 ^ j * (16 ^ d - 1) := by
        have hcast : ((16 : ℤ) ^ i - (16 : ℤ) ^ j) = ((16 ^ i - 16 ^ j : ℕ) : ℤ) := by
          rw [Nat.cast_sub hpow_le]
          push_cast
          rfl
        rw [hcast, Int.natAbs_natCast]
        have hfact : 16 ^ i - 16 ^ j = 16 ^ j * (16 ^ d - 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, show j + d = i by omega]
        exact hfact
      rwa [hsub_abs] at habs_dvd
    have hcop16 : Nat.Coprime (5 ^ (2 * r)) (16 ^ j) :=
      ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by norm_num : ¬ 5 ∣ 16)).pow
        (2 * r) j
    have hdvd_prod : 5 ^ (2 * r) ∣ h.natAbs * (16 ^ d - 1) := by
      have harrange : 5 ^ (2 * r) ∣ 16 ^ j * (h.natAbs * (16 ^ d - 1)) := by
        simpa only [mul_left_comm] using hnat_dvd
      exact hcop16.dvd_of_dvd_mul_left harrange
    have hh_ne : h.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hh
    have hd_sub_pos : 0 < 16 ^ d - 1 := by
      have : 1 < 16 ^ d := Nat.one_lt_pow (by omega) (by norm_num)
      omega
    have hm_ge : 2 * r ≤ multiplicity 5 (h.natAbs * (16 ^ d - 1)) :=
      (multiplicity_dvd_iff_le (mul_ne_zero hh_ne (Nat.ne_of_gt hd_sub_pos))).mp hdvd_prod
    rw [Nat.multiplicity_mul hh_ne (Nat.ne_of_gt hd_sub_pos),
      multiplicity_five_sixteen_pow_sub_one (by omega)] at hm_ge
    have hm_d : 2 * r - 1 - e ≤ multiplicity 5 d := by
      dsimp only [e]
      omega
    have hdvd_d : 5 ^ (2 * r - 1 - e) ∣ d :=
      (multiplicity_dvd_iff_le (Nat.ne_of_gt hd_pos)).mpr hm_d
    obtain ⟨k, hk⟩ := hdvd_d
    have hi_eq : i = j + 5 ^ (2 * r - 1 - e) * k := by omega
    rw [hi_eq, Nat.add_mul_mod_self_left]

private lemma card_mod_congruent_pairs_le (L T : ℕ) (hT : 1 ≤ T) :
    (((Finset.range L ×ˢ Finset.range L).filter (fun p => p.1 % T = p.2 % T)).card : ℝ) ≤
      (L : ℝ) ^ 2 / (T : ℝ) + (L : ℝ) := by
  let fiber (u : ℕ) : Finset ℕ := (Finset.range L).filter (fun i => i % T = u)
  have hmaps_L : ∀ i ∈ Finset.range L, i % T ∈ Finset.range T := fun i _ =>
    Finset.mem_range.mpr (Nat.mod_lt i (by omega))
  have hsum_fibers : (∑ u ∈ Finset.range T, (fiber u).card) = L := by
    have h := Finset.card_eq_sum_card_fiberwise hmaps_L
    simpa only [Finset.card_range, fiber] using h.symm
  have hpair_eq :
      ((Finset.range L ×ˢ Finset.range L).filter (fun p => p.1 % T = p.2 % T)).card =
        ∑ u ∈ Finset.range T, (fiber u).card ^ 2 := by
    have hmaps_P :
        ∀ p ∈ (Finset.range L ×ˢ Finset.range L).filter (fun p => p.1 % T = p.2 % T),
          p.1 % T ∈ Finset.range T := fun p _ =>
      Finset.mem_range.mpr (Nat.mod_lt p.1 (by omega))
    rw [Finset.card_eq_sum_card_fiberwise hmaps_P]
    apply Finset.sum_congr rfl
    intro u _
    have hfib_prod :
        (((Finset.range L ×ˢ Finset.range L).filter (fun p => p.1 % T = p.2 % T)).filter
          (fun p => p.1 % T = u)) = fiber u ×ˢ fiber u := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, fiber]
      constructor
      · rintro ⟨⟨⟨hi, hj⟩, hij⟩, hiu⟩
        exact ⟨⟨hi, hiu⟩, hj, by omega⟩
      · rintro ⟨⟨hi, hiu⟩, hj, hju⟩
        exact ⟨⟨⟨hi, hj⟩, by omega⟩, hiu⟩
    rw [hfib_prod, Finset.card_product, sq]
  have hfiber_bound (u : ℕ) : ((fiber u).card : ℝ) ≤ (L : ℝ) / (T : ℝ) + 1 := by
    by_cases h0 : (fiber u).card = 0
    · rw [h0, Nat.cast_zero]
      positivity
    · have hge1 : 1 ≤ (fiber u).card := Nat.pos_of_ne_zero h0
      have hmul_lt : T * ((fiber u).card - 1) < L := by
        by_contra hnot
        have hle : L ≤ T * ((fiber u).card - 1) := Nat.not_lt.mp hnot
        have hcard_le : (fiber u).card ≤ (Finset.range ((fiber u).card - 1)).card := by
          refine Finset.card_le_card_of_injOn (fun i => i / T) ?_ ?_
          · intro i hi
            rw [Finset.mem_coe] at hi
            have hiL : i < L := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
            rw [Finset.mem_coe, Finset.mem_range]
            exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hiL hle)
          · intro i₁ hi₁ i₂ hi₂ hq
            dsimp only at hq
            rw [Finset.mem_coe] at hi₁ hi₂
            have hm₁ : i₁ % T = u := (Finset.mem_filter.mp hi₁).2
            have hm₂ : i₂ % T = u := (Finset.mem_filter.mp hi₂).2
            have h1 := Nat.div_add_mod i₁ T
            have h2 := Nat.div_add_mod i₂ T
            rw [hq, hm₁] at h1
            rw [hm₂] at h2
            omega
        rw [Finset.card_range] at hcard_le
        omega
      have hreal_le : (T : ℝ) * (((fiber u).card : ℝ) - 1) ≤ (L : ℝ) := by
        have hnat_le : T * ((fiber u).card - 1) ≤ L := le_of_lt hmul_lt
        have hcast : ((T * ((fiber u).card - 1) : ℕ) : ℝ) ≤ (L : ℝ) :=
          by exact_mod_cast hnat_le
        rwa [Nat.cast_mul, Nat.cast_sub hge1, Nat.cast_one] at hcast
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
      have hdiv : ((fiber u).card : ℝ) - 1 ≤ (L : ℝ) / (T : ℝ) :=
        (le_div_iff₀ hT_pos).mpr (by linarith)
      linarith
  rw [hpair_eq, Nat.cast_sum]
  calc
    (∑ u ∈ Finset.range T, (((fiber u).card ^ 2 : ℕ) : ℝ))
      = ∑ u ∈ Finset.range T, ((fiber u).card : ℝ) * ((fiber u).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro u _
          push_cast
          ring
    _ ≤ ∑ u ∈ Finset.range T, ((fiber u).card : ℝ) * ((L : ℝ) / (T : ℝ) + 1) := by
          apply Finset.sum_le_sum
          intro u _
          exact mul_le_mul_of_nonneg_left (hfiber_bound u) (Nat.cast_nonneg _)
    _ = (∑ u ∈ Finset.range T, ((fiber u).card : ℝ)) * ((L : ℝ) / (T : ℝ) + 1) :=
          (Finset.sum_mul _ _ _).symm
    _ = (L : ℝ) * ((L : ℝ) / (T : ℝ) + 1) := by
          rw [← Nat.cast_sum, hsum_fibers]
    _ = (L : ℝ) ^ 2 / (T : ℝ) + (L : ℝ) := by ring

/-- **Modulo-`5^(2r)` character-orthogonality mean-square bound:** for `r ≥ 1`, `L ≥ 1`, any
nonzero frequency `h ≠ 0`, and **every** real residual `Y : ℝ`, summing
`‖fiveAdicWindowExpSum r L h Y c‖ ^ 2` over all `c < 5^(2r)` is bounded by
`5^(2r) / L + 5 * gcd(|h|, 5^(2r-1))`. -/
theorem sum_norm_sq_fiveAdicWindowExpSum_le (r L : ℕ) (hr : 1 ≤ r) (hL : 1 ≤ L)
    (h : ℤ) (hh : h ≠ 0) (Y : ℝ) :
    (∑ c ∈ Finset.range (5 ^ (2 * r)), ‖fiveAdicWindowExpSum r L h Y c‖ ^ 2) ≤
      ((5 ^ (2 * r) : ℕ) : ℝ) / (L : ℝ) +
        5 * ((Nat.gcd h.natAbs (5 ^ (2 * r - 1)) : ℕ) : ℝ) := by
  let q : ℕ := 5 ^ (2 * r)
  have hq_pos : 1 ≤ q := Nat.one_le_pow (2 * r) 5 (by norm_num)
  have hq_real : (q : ℝ) = (5 : ℝ) ^ (2 * r) := by dsimp only [q]; push_cast; rfl
  let S (c : ℕ) : ℂ :=
    ∑ i ∈ Finset.range L,
      Stoneham.eCircle ((h : ℝ) * (16 : ℝ) ^ i * (Y + (c : ℝ) / (5 : ℝ) ^ (2 * r)))
  have hnorm_div (c : ℕ) :
      ‖fiveAdicWindowExpSum r L h Y c‖ ^ 2 = ‖S c‖ ^ 2 / (L : ℝ) ^ 2 := by
    unfold fiveAdicWindowExpSum
    change ‖S c / (L : ℂ)‖ ^ 2 = ‖S c‖ ^ 2 / (L : ℝ) ^ 2
    rw [norm_div, Complex.norm_natCast, div_pow]
  simp_rw [hnorm_div, ← Finset.sum_div]
  let m (i j : ℕ) : ℤ := h * ((16 : ℤ) ^ i - (16 : ℤ) ^ j)
  have hcomplex_orth :
      ((∑ c ∈ Finset.range q, ‖S c‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ Finset.range L ×ˢ Finset.range L,
          if (q : ℤ) ∣ m p.1 p.2 then
            Stoneham.eCircle (((m p.1 p.2 : ℤ) : ℝ) * Y) * (q : ℂ)
          else 0 := by
    have hSc_sq (c : ℕ) :
        ((‖S c‖ ^ 2 : ℝ) : ℂ) =
          ∑ p ∈ Finset.range L ×ˢ Finset.range L,
            Stoneham.eCircle (((m p.1 p.2 : ℤ) : ℝ) * Y) *
              Stoneham.eCircle (((m p.1 p.2 : ℤ) : ℝ) * (c : ℝ) / (q : ℝ)) := by
      have hnc : ((‖S c‖ ^ 2 : ℝ) : ℂ) = S c * conj (S c) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      rw [hnc]
      dsimp only [S]
      rw [map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      apply Finset.sum_congr rfl
      intro ⟨i, j⟩ _
      rw [← Stoneham.eCircle_sub]
      have harg :
          (h : ℝ) * (16 : ℝ) ^ i * (Y + (c : ℝ) / (5 : ℝ) ^ (2 * r)) -
            (h : ℝ) * (16 : ℝ) ^ j * (Y + (c : ℝ) / (5 : ℝ) ^ (2 * r)) =
          ((m i j : ℤ) : ℝ) * Y + ((m i j : ℤ) : ℝ) * (c : ℝ) / (q : ℝ) := by
        rw [← hq_real]
        dsimp only [m]
        push_cast
        ring
      rw [harg, Stoneham.eCircle_add]
    rw [Complex.ofReal_sum]
    simp_rw [hSc_sq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ⟨i, j⟩ _
    rw [← Finset.mul_sum, sum_eCircle_div_eq_ite q hq_pos (m i j)]
    split_ifs <;> ring
  have hsum_nonneg : 0 ≤ ∑ c ∈ Finset.range q, ‖S c‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsum_le_card :
      (∑ c ∈ Finset.range q, ‖S c‖ ^ 2) ≤
        (q : ℝ) *
          (((Finset.range L ×ˢ Finset.range L).filter
            (fun p => (q : ℤ) ∣ m p.1 p.2)).card : ℝ) := by
    have hnorm := congrArg norm hcomplex_orth
    rw [Complex.norm_real, Real.norm_of_nonneg hsum_nonneg] at hnorm
    rw [hnorm]
    calc
      ‖∑ p ∈ Finset.range L ×ˢ Finset.range L,
          if (q : ℤ) ∣ m p.1 p.2 then
            Stoneham.eCircle (((m p.1 p.2 : ℤ) : ℝ) * Y) * (q : ℂ)
          else 0‖
        ≤ ∑ p ∈ Finset.range L ×ˢ Finset.range L,
            ‖if (q : ℤ) ∣ m p.1 p.2 then
              Stoneham.eCircle (((m p.1 p.2 : ℤ) : ℝ) * Y) * (q : ℂ)
            else 0‖ := norm_sum_le _ _
      _ = ∑ p ∈ Finset.range L ×ˢ Finset.range L,
            if (q : ℤ) ∣ m p.1 p.2 then (q : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro p _
            split_ifs
            · rw [norm_mul, Stoneham.norm_eCircle, one_mul, Complex.norm_natCast]
            · exact norm_zero
      _ = (q : ℝ) *
            (((Finset.range L ×ˢ Finset.range L).filter
              (fun p => (q : ℤ) ∣ m p.1 p.2)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  let e : ℕ := min (multiplicity 5 h.natAbs) (2 * r - 1)
  let T : ℕ := 5 ^ (2 * r - 1 - e)
  have hT_pos : 1 ≤ T := Nat.one_le_pow _ 5 (by norm_num)
  have hsub_filter :
      ((Finset.range L ×ˢ Finset.range L).filter (fun p => (q : ℤ) ∣ m p.1 p.2)).card ≤
        ((Finset.range L ×ˢ Finset.range L).filter (fun p => p.1 % T = p.2 % T)).card := by
    apply Finset.card_le_card
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_mem, hdvd⟩
    exact Finset.mem_filter.mpr
      ⟨hp_mem, period_step_dvd_sub_of_five_pow_dvd r hr hh hdvd⟩
  have h5e_le_gcd : 5 ^ e ≤ Nat.gcd h.natAbs (5 ^ (2 * r - 1)) := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have hd1 : 5 ^ e ∣ h.natAbs :=
      dvd_trans (pow_dvd_pow 5 (min_le_left _ _)) (pow_multiplicity_dvd 5 h.natAbs)
    have hd2 : 5 ^ e ∣ 5 ^ (2 * r - 1) := pow_dvd_pow 5 (min_le_right _ _)
    have hgcd_pos : 0 < Nat.gcd h.natAbs (5 ^ (2 * r - 1)) :=
      Nat.gcd_pos_of_pos_right _ (by positivity)
    exact Nat.le_of_dvd hgcd_pos (Nat.dvd_gcd hd1 hd2)
  have hq_div_T : (q : ℝ) / (T : ℝ) = 5 * ((5 ^ e : ℕ) : ℝ) := by
    have hq_eq : q = 5 * (T * 5 ^ e) := by
      dsimp only [q, T, e]
      rw [← pow_add, ← pow_succ']
      congr 1
      omega
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (q : ℝ) = 5 * (T : ℝ) * ((5 ^ e : ℕ) : ℝ) by
      have hcast : (q : ℝ) = ((5 * (T * 5 ^ e) : ℕ) : ℝ) := by rw [hq_eq]
      rw [hcast]; push_cast; ring]
    field_simp [hT_ne]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    (∑ c ∈ Finset.range q, ‖S c‖ ^ 2) / (L : ℝ) ^ 2
      ≤ ((q : ℝ) *
          (((Finset.range L ×ˢ Finset.range L).filter
            (fun p => p.1 % T = p.2 % T)).card : ℝ)) / (L : ℝ) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          exact le_trans hsum_le_card
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hsub_filter) (Nat.cast_nonneg q))
    _ ≤ ((q : ℝ) * ((L : ℝ) ^ 2 / (T : ℝ) + (L : ℝ))) / (L : ℝ) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left (card_mod_congruent_pairs_le L T hT_pos)
            (Nat.cast_nonneg q)
    _ = (q : ℝ) / (L : ℝ) + (q : ℝ) / (T : ℝ) := by
          field_simp [hL_ne, hT_ne]
          ring
    _ = ((5 ^ (2 * r) : ℕ) : ℝ) / (L : ℝ) + 5 * ((5 ^ e : ℕ) : ℝ) := by
          rw [hq_div_T]
    _ ≤ ((5 ^ (2 * r) : ℕ) : ℝ) / (L : ℝ) +
          5 * ((Nat.gcd h.natAbs (5 ^ (2 * r - 1)) : ℕ) : ℝ) := by
          gcongr

private lemma fract_sub_midpoint_bounds {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hmiss : Int.fract t ∉ Set.Ioo a b) :
    (b - a) / 2 ≤ Int.fract (t - (a + b) / 2) ∧
      Int.fract (t - (a + b) / 2) ≤ 1 - (b - a) / 2 := by
  set f := Int.fract t
  set x₀ := (a + b) / 2
  set η := (b - a) / 2
  have hf0 : 0 ≤ f := Int.fract_nonneg t
  have hf1 : f < 1 := Int.fract_lt_one t
  have hrew : t - x₀ = (f - x₀) + (⌊t⌋ : ℝ) := by
    dsimp only [f]
    linarith [Int.floor_add_fract t]
  rw [hrew, Int.fract_add_intCast]
  have hcases : f ≤ a ∨ b ≤ f := by
    by_contra hboth
    push Not at hboth
    exact hmiss ⟨hboth.1, hboth.2⟩
  rcases hcases with hfa | hbf
  · have hlo : 0 ≤ f - x₀ + 1 := by dsimp only [x₀]; linarith
    have hhi : f - x₀ + 1 < 1 := by dsimp only [x₀]; linarith
    have hfr_shift : Int.fract (f - x₀) = f - x₀ + 1 := by
      have h1 : f - x₀ = (f - x₀ + 1) + ((-1 : ℤ) : ℝ) := by push_cast; ring
      conv_lhs => rw [h1]
      rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hlo, hhi⟩]
    rw [hfr_shift]
    dsimp only [x₀, η]
    constructor <;> linarith
  · have hlo : 0 ≤ f - x₀ := by dsimp only [x₀]; linarith
    have hhi : f - x₀ < 1 := by dsimp only [x₀]; linarith
    rw [Int.fract_eq_self.mpr ⟨hlo, hhi⟩]
    dsimp only [x₀, η]
    constructor <;> linarith

private lemma two_mul_sub_le_norm_eCircle_sub_one {a b t : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hmiss : Int.fract t ∉ Set.Ioo a b) :
    2 * (b - a) ≤ ‖Stoneham.eCircle (t - (a + b) / 2) - 1‖ := by
  set x₀ := (a + b) / 2
  set δ := Int.fract (t - x₀)
  obtain ⟨hδ_lo, hδ_hi⟩ := fract_sub_midpoint_bounds ha hab hb hmiss
  have heq_e : Stoneham.eCircle (t - x₀) = Stoneham.eCircle δ := by
    have hsplit : t - x₀ = δ + (⌊t - x₀⌋ : ℝ) := (Int.fract_add_floor (t - x₀)).symm
    conv_lhs => rw [hsplit]
    exact Stoneham.eCircle_add_int δ ⌊t - x₀⌋
  rw [heq_e]
  have hnorm_sq : ‖Stoneham.eCircle δ - 1‖ ^ 2 = 4 * Real.sin (Real.pi * δ) ^ 2 := by
    have hexp : Stoneham.eCircle δ = Complex.exp (((2 * Real.pi * δ : ℝ) : ℂ) * Complex.I) := by
      unfold Stoneham.eCircle
      congr 1
      push_cast
      ring
    rw [hexp, Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
      mul_one, sub_zero, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.one_im]
    set θ := 2 * Real.pi * δ
    have hsc := Real.sin_sq_add_cos_sq θ
    have hcos : Real.cos θ = 1 - 2 * Real.sin (Real.pi * δ) ^ 2 := by
      have h2 := Real.cos_two_mul' (Real.pi * δ)
      have hsc2 := Real.sin_sq_add_cos_sq (Real.pi * δ)
      have htwo : 2 * (Real.pi * δ) = θ := by dsimp only [θ]; ring
      rw [htwo] at h2
      linarith
    nlinarith
  have hsin_ge : b - a ≤ Real.sin (Real.pi * δ) := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    by_cases hhalf : δ ≤ 1 / 2
    · have hu0 : 0 ≤ Real.pi * δ := mul_nonneg (le_of_lt hpi_pos) (by linarith)
      have hu1 : Real.pi * δ ≤ Real.pi / 2 := by nlinarith
      have hj := Real.mul_le_sin hu0 hu1
      have hcancel : 2 / Real.pi * (Real.pi * δ) = 2 * δ := by
        field_simp [ne_of_gt hpi_pos]
      rw [hcancel] at hj
      linarith
    · have hu0 : 0 ≤ Real.pi * (1 - δ) := mul_nonneg (le_of_lt hpi_pos) (by linarith)
      have hu1 : Real.pi * (1 - δ) ≤ Real.pi / 2 := by nlinarith
      have hj := Real.mul_le_sin hu0 hu1
      have hcancel : 2 / Real.pi * (Real.pi * (1 - δ)) = 2 * (1 - δ) := by
        field_simp [ne_of_gt hpi_pos]
      rw [hcancel] at hj
      have hsym : Real.sin (Real.pi * (1 - δ)) = Real.sin (Real.pi * δ) := by
        rw [show Real.pi * (1 - δ) = Real.pi - Real.pi * δ by ring, Real.sin_pi_sub]
      rw [hsym] at hj
      linarith
  have hsq_ge : (2 * (b - a)) ^ 2 ≤ ‖Stoneham.eCircle δ - 1‖ ^ 2 := by
    rw [hnorm_sq]
    nlinarith [hsin_ge, hab]
  nlinarith [norm_nonneg (Stoneham.eCircle δ - 1), hab, hsq_ge]

private lemma dirichlet_sum_norm_sq_div_le_of_miss {a b t : ℝ} (m : ℕ) (hm : 1 ≤ m)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hmiss : Int.fract t ∉ Set.Ioo a b) :
    ‖∑ u ∈ Finset.range m, Stoneham.eCircle ((u : ℝ) * (t - (a + b) / 2))‖ ^ 2 / (m : ℝ) ≤
      1 / ((m : ℝ) * (b - a) ^ 2) := by
  set x₀ := (a + b) / 2
  let ζ : ℂ := Stoneham.eCircle (t - x₀)
  have hrew :
      (∑ u ∈ Finset.range m, Stoneham.eCircle ((u : ℝ) * (t - x₀))) =
        ∑ u ∈ Finset.range m, ζ ^ u := by
    apply Finset.sum_congr rfl
    intro u _
    dsimp only [ζ]
    rw [mul_comm, Stoneham.eCircle_mul_nat]
  rw [hrew]
  have hprod := congrArg norm (geom_sum_mul_complex ζ m)
  rw [norm_mul] at hprod
  have hup : ‖ζ ^ m - 1‖ ≤ 2 := by
    calc
      ‖ζ ^ m - 1‖ ≤ ‖ζ ^ m‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖ζ‖ ^ m + 1 := by rw [norm_pow, norm_one]
      _ = 1 ^ m + 1 := by dsimp only [ζ]; rw [Stoneham.norm_eCircle]
      _ = 2 := by norm_num
  have hlo : 2 * (b - a) ≤ ‖ζ - 1‖ := two_mul_sub_le_norm_eCircle_sub_one ha hab hb hmiss
  have hba_pos : 0 < b - a := by linarith
  have hsum_le : ‖∑ u ∈ Finset.range m, ζ ^ u‖ ≤ 1 / (b - a) := by
    rw [le_div_iff₀ hba_pos]
    have hmul : ‖∑ u ∈ Finset.range m, ζ ^ u‖ * (2 * (b - a)) ≤ 2 := by
      calc
        ‖∑ u ∈ Finset.range m, ζ ^ u‖ * (2 * (b - a))
          ≤ ‖∑ u ∈ Finset.range m, ζ ^ u‖ * ‖ζ - 1‖ :=
            mul_le_mul_of_nonneg_left hlo (norm_nonneg _)
        _ = ‖ζ ^ m - 1‖ := hprod
        _ ≤ 2 := hup
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsq_le : ‖∑ u ∈ Finset.range m, ζ ^ u‖ ^ 2 ≤ 1 / (b - a) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
    simpa [div_pow] using h1
  calc
    ‖∑ u ∈ Finset.range m, ζ ^ u‖ ^ 2 / (m : ℝ)
      ≤ (1 / (b - a) ^ 2) / (m : ℝ) := div_le_div_of_nonneg_right hsq_le (le_of_lt hm_pos)
    _ = 1 / ((m : ℝ) * (b - a) ^ 2) := by rw [div_div, mul_comm]

/-- **Fixed-hole Fourier exceptional-direction bound:** for every open subinterval
`(a, b) ⊆ [0, 1]`, `r ≥ 1`, `L ≥ 1`, `m : ℕ` with `2 / (b - a)^2 < m`, and **every** real residual
`Y : ℝ`, the number of `5`-adic directions `c < 5^(2r)` whose base-`16` window
`0 ≤ i < L` misses `Set.Ioo a b` is at most
`4 * (m - 1)^2 * (5^(2r) / L + 5 * (m - 1))`. -/
theorem card_fiveAdicExceptionalDirections_le (r L m : ℕ) (hr : 1 ≤ r) (hL : 1 ≤ L)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hm : 2 / (b - a) ^ 2 < (m : ℝ)) (Y : ℝ) :
    (((Finset.range (5 ^ (2 * r))).filter
      (fun c : ℕ => ∀ i < L,
        Int.fract ((16 : ℝ) ^ i * (Y + (c : ℝ) / (5 : ℝ) ^ (2 * r))) ∉ Set.Ioo a b)).card : ℝ) ≤
      4 * ((m : ℝ) - 1) ^ 2 * (((5 ^ (2 * r) : ℕ) : ℝ) / (L : ℝ) + 5 * ((m : ℝ) - 1)) := by
  have hba_pos : 0 < b - a := by linarith
  have hba_le1 : b - a ≤ 1 := by linarith
  have hba_sq_le1 : (b - a) ^ 2 ≤ 1 := by nlinarith
  have h2_le_div : (2 : ℝ) ≤ 2 / (b - a) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hba_pos)]
    nlinarith
  have hm_gt2 : (2 : ℝ) < (m : ℝ) := lt_of_le_of_lt h2_le_div hm
  have hm_ge3 : 3 ≤ m := by
    have : 2 < m := by exact_mod_cast hm_gt2
    omega
  have hm_ge1 : 1 ≤ m := by omega
  let q : ℕ := 5 ^ (2 * r)
  let x₀ : ℝ := (a + b) / 2
  let offDiag : Finset (ℕ × ℕ) :=
    (Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 ≠ p.2)
  have hnot_filter :
      (Finset.range m ×ˢ Finset.range m).filter (fun p : ℕ × ℕ => ¬ p.1 ≠ p.2) =
        (Finset.range m ×ˢ Finset.range m).filter (fun p : ℕ × ℕ => p.1 = p.2) :=
    Finset.filter_congr (fun _ _ => not_not)
  have hdiag :
      ((Finset.range m ×ˢ Finset.range m).filter (fun p : ℕ × ℕ => p.1 = p.2)).card = m := by
    have hbij :
        ((Finset.range m ×ˢ Finset.range m).filter (fun p : ℕ × ℕ => p.1 = p.2)).card =
          (Finset.range m).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro p₁ hp₁ p₂ hp₂ h1
        have he1 := (Finset.mem_filter.mp hp₁).2
        have he2 := (Finset.mem_filter.mp hp₂).2
        ext
        · exact h1
        · omega
      · intro u hu
        exact ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hcard_off : offDiag.card = m * (m - 1) := by
    have hpart :
        (Finset.range m ×ˢ Finset.range m).card =
          offDiag.card +
            ((Finset.range m ×ˢ Finset.range m).filter (fun p : ℕ × ℕ => p.1 = p.2)).card := by
      rw [← hnot_filter]
      exact (Finset.card_filter_add_card_filter_not (fun p : ℕ × ℕ => p.1 ≠ p.2)).symm
    rw [Finset.card_product, Finset.card_range, hdiag] at hpart
    zify [hm_ge1] at hpart ⊢
    linarith
  let Eset : Finset ℕ :=
    (Finset.range q).filter
      (fun c : ℕ => ∀ i < L,
        Int.fract ((16 : ℝ) ^ i * (Y + (c : ℝ) / (5 : ℝ) ^ (2 * r))) ∉ Set.Ioo a b)
  have hpointwise_cs (c : ℕ) (hc : c ∈ Eset) :
      (m : ℝ) ^ 2 / 4 ≤
        ((m * (m - 1) : ℕ) : ℝ) *
          ∑ p ∈ offDiag, ‖fiveAdicWindowExpSum r L ((p.1 : ℤ) - (p.2 : ℤ)) Y c‖ ^ 2 := by
    have hmiss_all :
        ∀ i < L, Int.fract ((16 : ℝ) ^ i * (Y + (c : ℝ) / (5 : ℝ) ^ (2 * r))) ∉ Set.Ioo a b :=
      (Finset.mem_filter.mp hc).2
    let t (i : ℕ) : ℝ := (16 : ℝ) ^ i * (Y + (c : ℝ) / (5 : ℝ) ^ (2 * r))
    let Dm (i : ℕ) : ℂ := ∑ u ∈ Finset.range m, Stoneham.eCircle ((u : ℝ) * (t i - x₀))
    have hfejer_id :
        (((∑ i ∈ Finset.range L, ‖Dm i‖ ^ 2 / (m : ℝ)) / (L : ℝ) : ℝ) : ℂ) =
          1 + (1 / (m : ℂ)) *
            ∑ p ∈ offDiag,
              Stoneham.eCircle (-(((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x₀) *
                fiveAdicWindowExpSum r L ((p.1 : ℤ) - (p.2 : ℤ)) Y c := by
      have hDm_sq (i : ℕ) :
          ((‖Dm i‖ ^ 2 : ℝ) : ℂ) =
            (m : ℂ) +
              ∑ p ∈ offDiag,
                Stoneham.eCircle (-(((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x₀) *
                  Stoneham.eCircle ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t i) := by
        have hnc : ((‖Dm i‖ ^ 2 : ℝ) : ℂ) = Dm i * conj (Dm i) := by
          rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
        rw [hnc]
        dsimp only [Dm]
        rw [map_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        have hsplit := (Finset.sum_filter_add_sum_filter_not
          (s := Finset.range m ×ˢ Finset.range m) (p := fun p : ℕ × ℕ => p.1 ≠ p.2)
          (f := fun p => Stoneham.eCircle ((p.1 : ℝ) * (t i - x₀)) *
            conj (Stoneham.eCircle ((p.2 : ℝ) * (t i - x₀))))).symm
        rw [hsplit, add_comm]
        congr 1
        · have hdiag_one :
              (∑ p ∈ (Finset.range m ×ˢ Finset.range m).filter (fun p => ¬ p.1 ≠ p.2),
                Stoneham.eCircle ((p.1 : ℝ) * (t i - x₀)) *
                  conj (Stoneham.eCircle ((p.2 : ℝ) * (t i - x₀)))) =
              ∑ _p ∈ (Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 = p.2), (1 : ℂ) := by
            refine Finset.sum_congr hnot_filter ?_
            intro p hp
            have heq_p : p.1 = p.2 := (Finset.mem_filter.mp hp).2
            rw [heq_p, ← Stoneham.eCircle_sub, sub_self, Stoneham.eCircle_zero]
          rw [hdiag_one, Finset.sum_const, hdiag, nsmul_eq_mul, mul_one]
        · apply Finset.sum_congr rfl
          intro p _
          rw [← Stoneham.eCircle_sub, ← Stoneham.eCircle_add]
          congr 1
          push_cast
          ring
      have hm_ne_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hL_ne_c : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
      simp_rw [Complex.ofReal_div, Complex.ofReal_natCast, hDm_sq, add_div]
      rw [Finset.sum_add_distrib]
      have hfirst :
          (∑ _i ∈ Finset.range L, (m : ℂ) / (m : ℂ)) / (L : ℂ) = 1 := by
        rw [div_self hm_ne_c, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          div_self hL_ne_c]
      have hadd_div :
          ((∑ _i ∈ Finset.range L, (m : ℂ) / (m : ℂ)) +
            ∑ x ∈ Finset.range L,
              (∑ p ∈ offDiag,
                Stoneham.eCircle (-(((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x₀) *
                  Stoneham.eCircle ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t x)) / (m : ℂ)) /
            (L : ℂ) =
          (∑ _i ∈ Finset.range L, (m : ℂ) / (m : ℂ)) / (L : ℂ) +
            (1 / (m : ℂ)) *
              ((∑ x ∈ Finset.range L,
                ∑ p ∈ offDiag,
                  Stoneham.eCircle (-(((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x₀) *
                    Stoneham.eCircle ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t x)) / (L : ℂ)) := by
        rw [add_div]
        congr 1
        rw [← Finset.sum_div]
        ring
      rw [hadd_div, hfirst]
      congr 2
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.mul_sum, mul_div_assoc]
      congr 1
      unfold fiveAdicWindowExpSum
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [t]
      congr 1
      ring
    have havg_le_half :
        (∑ i ∈ Finset.range L, ‖Dm i‖ ^ 2 / (m : ℝ)) / (L : ℝ) ≤ 1 / 2 := by
      have hinv_lt : 1 / ((m : ℝ) * (b - a) ^ 2) < 1 / 2 := by
        rw [div_lt_div_iff₀ (mul_pos (by exact_mod_cast hm_ge1) (sq_pos_of_pos hba_pos))
          (by norm_num)]
        have h2lt : 2 < (m : ℝ) * (b - a) ^ 2 :=
          (div_lt_iff₀ (sq_pos_of_pos hba_pos)).mp hm
        linarith
      have hterm_le (i : ℕ) (hi : i ∈ Finset.range L) :
          ‖Dm i‖ ^ 2 / (m : ℝ) ≤ 1 / 2 := by
        have h1 := dirichlet_sum_norm_sq_div_le_of_miss m hm_ge1 ha hab hb
          (hmiss_all i (Finset.mem_range.mp hi))
        exact le_trans h1 (le_of_lt hinv_lt)
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
      calc
        (∑ i ∈ Finset.range L, ‖Dm i‖ ^ 2 / (m : ℝ)) / (L : ℝ)
          ≤ (∑ _i ∈ Finset.range L, (1 / 2 : ℝ)) / (L : ℝ) := by
              apply div_le_div_of_nonneg_right (Finset.sum_le_sum hterm_le) (le_of_lt hL_pos)
        _ = 1 / 2 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                mul_div_cancel_left₀ _ (ne_of_gt hL_pos)]
    have havg_nonneg : 0 ≤ (∑ i ∈ Finset.range L, ‖Dm i‖ ^ 2 / (m : ℝ)) / (L : ℝ) :=
      div_nonneg (Finset.sum_nonneg (fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg m)))
        (Nat.cast_nonneg L)
    have h1_le :
        (1 : ℝ) ≤ 1 / 2 + (1 / (m : ℝ)) *
          ∑ p ∈ offDiag, ‖fiveAdicWindowExpSum r L ((p.1 : ℤ) - (p.2 : ℤ)) Y c‖ := by
      have hone_eq :
          (1 : ℂ) = (((∑ i ∈ Finset.range L, ‖Dm i‖ ^ 2 / (m : ℝ)) / (L : ℝ) : ℝ) : ℂ) -
            (1 / (m : ℂ)) *
              ∑ p ∈ offDiag,
                Stoneham.eCircle (-(((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x₀) *
                  fiveAdicWindowExpSum r L ((p.1 : ℤ) - (p.2 : ℤ)) Y c := by
        rw [hfejer_id]
        ring
      have hnorm1 := congrArg norm hone_eq
      rw [norm_one] at hnorm1
      calc
        (1 : ℝ)
          ≤ ‖(((∑ i ∈ Finset.range L, ‖Dm i‖ ^ 2 / (m : ℝ)) / (L : ℝ) : ℝ) : ℂ)‖ +
              ‖(1 / (m : ℂ)) *
                ∑ p ∈ offDiag,
                  Stoneham.eCircle (-(((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x₀) *
                    fiveAdicWindowExpSum r L ((p.1 : ℤ) - (p.2 : ℤ)) Y c‖ := by
              conv_lhs => rw [hnorm1]
              exact norm_sub_le _ _
        _ ≤ 1 / 2 + (1 / (m : ℝ)) *
              ∑ p ∈ offDiag, ‖fiveAdicWindowExpSum r L ((p.1 : ℤ) - (p.2 : ℤ)) Y c‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg havg_nonneg, norm_mul, one_div,
                norm_inv, Complex.norm_natCast, ← one_div]
              gcongr
              calc
                ‖∑ p ∈ offDiag,
                    Stoneham.eCircle (-(((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x₀) *
                      fiveAdicWindowExpSum r L ((p.1 : ℤ) - (p.2 : ℤ)) Y c‖
                  ≤ ∑ p ∈ offDiag,
                      ‖Stoneham.eCircle (-(((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x₀) *
                        fiveAdicWindowExpSum r L ((p.1 : ℤ) - (p.2 : ℤ)) Y c‖ := norm_sum_le _ _
                _ = ∑ p ∈ offDiag,
                      ‖fiveAdicWindowExpSum r L ((p.1 : ℤ) - (p.2 : ℤ)) Y c‖ := by
                      apply Finset.sum_congr rfl
                      intro p _
                      rw [norm_mul, Stoneham.norm_eCircle, one_mul]
    have hm_half_le :
        (m : ℝ) / 2 ≤
          ∑ p ∈ offDiag, ‖fiveAdicWindowExpSum r L ((p.1 : ℤ) - (p.2 : ℤ)) Y c‖ := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
      have hhalf_le :
          (1 / 2 : ℝ) ≤ (1 / (m : ℝ)) *
            ∑ p ∈ offDiag, ‖fiveAdicWindowExpSum r L ((p.1 : ℤ) - (p.2 : ℤ)) Y c‖ := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hhalf_le (le_of_lt hm_pos)
      rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hm_pos), one_mul] at hmul
      linarith
    have hcs := sq_sum_le_card_mul_sum_sq
      (s := offDiag) (f := fun p => ‖fiveAdicWindowExpSum r L ((p.1 : ℤ) - (p.2 : ℤ)) Y c‖)
    rw [hcard_off] at hcs
    have hsq_lo :
        ((m : ℝ) / 2) ^ 2 ≤
          (∑ p ∈ offDiag, ‖fiveAdicWindowExpSum r L ((p.1 : ℤ) - (p.2 : ℤ)) Y c‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hm_half_le 2
    calc
      (m : ℝ) ^ 2 / 4 = ((m : ℝ) / 2) ^ 2 := by ring
      _ ≤ ((m * (m - 1) : ℕ) : ℝ) *
            ∑ p ∈ offDiag, ‖fiveAdicWindowExpSum r L ((p.1 : ℤ) - (p.2 : ℤ)) Y c‖ ^ 2 :=
          le_trans hsq_lo hcs
  have hsum_E :
      (Eset.card : ℝ) * ((m : ℝ) ^ 2 / 4) ≤
        ((m * (m - 1) : ℕ) : ℝ) *
          ∑ p ∈ offDiag,
            ∑ c ∈ Finset.range q,
              ‖fiveAdicWindowExpSum r L ((p.1 : ℤ) - (p.2 : ℤ)) Y c‖ ^ 2 := by
    calc
      (Eset.card : ℝ) * ((m : ℝ) ^ 2 / 4)
        = ∑ _c ∈ Eset, (m : ℝ) ^ 2 / 4 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ Eset,
            ((m * (m - 1) : ℕ) : ℝ) *
              ∑ p ∈ offDiag, ‖fiveAdicWindowExpSum r L ((p.1 : ℤ) - (p.2 : ℤ)) Y c‖ ^ 2 :=
            Finset.sum_le_sum hpointwise_cs
      _ = ((m * (m - 1) : ℕ) : ℝ) *
            ∑ p ∈ offDiag,
              ∑ c ∈ Eset, ‖fiveAdicWindowExpSum r L ((p.1 : ℤ) - (p.2 : ℤ)) Y c‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ ((m * (m - 1) : ℕ) : ℝ) *
            ∑ p ∈ offDiag,
              ∑ c ∈ Finset.range q,
                ‖fiveAdicWindowExpSum r L ((p.1 : ℤ) - (p.2 : ℤ)) Y c‖ ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            apply Finset.sum_le_sum
            intro p _
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => sq_nonneg _)
  have hoff_term_le (p : ℕ × ℕ) (hp : p ∈ offDiag) :
      (∑ c ∈ Finset.range q, ‖fiveAdicWindowExpSum r L ((p.1 : ℤ) - (p.2 : ℤ)) Y c‖ ^ 2) ≤
        ((5 ^ (2 * r) : ℕ) : ℝ) / (L : ℝ) + 5 * ((m : ℝ) - 1) := by
    rcases Finset.mem_filter.mp hp with ⟨hp_prod, hp_ne⟩
    rcases Finset.mem_product.mp hp_prod with ⟨hp1, hp2⟩
    have hlt1 : p.1 < m := Finset.mem_range.mp hp1
    have hlt2 : p.2 < m := Finset.mem_range.mp hp2
    have hh_ne : ((p.1 : ℤ) - (p.2 : ℤ)) ≠ 0 := by omega
    have horth := sum_norm_sq_fiveAdicWindowExpSum_le r L hr hL ((p.1 : ℤ) - (p.2 : ℤ)) hh_ne Y
    have hgcd_le :
        Nat.gcd ((p.1 : ℤ) - (p.2 : ℤ)).natAbs (5 ^ (2 * r - 1)) ≤ m - 1 := by
      have habs_le : ((p.1 : ℤ) - (p.2 : ℤ)).natAbs ≤ m - 1 := by omega
      exact le_trans (Nat.gcd_le_left _ (by positivity)) habs_le
    have hgcd_real :
        ((Nat.gcd ((p.1 : ℤ) - (p.2 : ℤ)).natAbs (5 ^ (2 * r - 1)) : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
      have hcast :
          ((Nat.gcd ((p.1 : ℤ) - (p.2 : ℤ)).natAbs (5 ^ (2 * r - 1)) : ℕ) : ℝ) ≤
            ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hgcd_le
      rwa [Nat.cast_sub hm_ge1, Nat.cast_one] at hcast
    dsimp only [q]
    linarith [horth, hgcd_real]
  have htotal :
      (Eset.card : ℝ) * ((m : ℝ) ^ 2 / 4) ≤
        ((m : ℝ) ^ 2 / 4) *
          (4 * ((m : ℝ) - 1) ^ 2 *
            (((5 ^ (2 * r) : ℕ) : ℝ) / (L : ℝ) + 5 * ((m : ℝ) - 1))) := by
    have h1 := le_trans hsum_E
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hoff_term_le) (Nat.cast_nonneg _))
    rw [Finset.sum_const, hcard_off, nsmul_eq_mul] at h1
    have hcast_mm : ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hm_ge1, Nat.cast_one]
    rw [hcast_mm] at h1
    linarith
  have hm_sq4_pos : 0 < (m : ℝ) ^ 2 / 4 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
    positivity
  exact le_of_mul_le_mul_right (by simpa only [mul_comm ((m : ℝ) ^ 2 / 4)] using htotal)
    hm_sq4_pos

/-- **Explicit `(r, Y)`-uniform exceptional-direction list bound across all anchors `r ≥ 2`:**
for every open subinterval `(a, b) ⊆ [0, 1]`, there exists an explicit natural constant `C` such
that for every anchor `r ≥ 2` (`L_r = ((5^(2r) - 1) / 8) / 5`) and **every** real residual `Y : ℝ`,
at most `C` directions `c < 5^(2r)` miss `Set.Ioo a b` across `0 ≤ i < L_r`. -/
theorem exists_uniform_bound_fiveAdicExceptionalDirections {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ C : ℕ, ∀ r ≥ 2, ∀ Y : ℝ,
      let L := ((5 ^ (2 * r) - 1) / 8) / 5
      ((Finset.range (5 ^ (2 * r))).filter
        (fun c : ℕ => ∀ i < L,
          Int.fract ((16 : ℝ) ^ i * (Y + (c : ℝ) / (5 : ℝ) ^ (2 * r))) ∉ Set.Ioo a b)).card ≤
        C := by
  let m : ℕ := ⌊2 / (b - a) ^ 2⌋₊ + 1
  have hm_gt : 2 / (b - a) ^ 2 < (m : ℝ) := by
    dsimp only [m]
    push_cast
    exact Nat.lt_floor_add_one _
  have hm_ge1 : 1 ≤ m := by dsimp only [m]; omega
  refine ⟨4 * (m - 1) ^ 2 * (43 + 5 * (m - 1)), ?_⟩
  intro r hr Y L
  have h5_ge : 625 ≤ 5 ^ (2 * r) := by
    calc
      625 = 5 ^ (2 * 2) := by norm_num
      _ ≤ 5 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL_ge15 : 15 ≤ L := by dsimp only [L]; omega
  have hL_ge1 : 1 ≤ L := by omega
  have hratio_nat : 5 ^ (2 * r) ≤ 43 * L := by dsimp only [L]; omega
  have hratio_real : ((5 ^ (2 * r) : ℕ) : ℝ) / (L : ℝ) ≤ 43 := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_ge1
    rw [div_le_iff₀ hL_pos]
    have hcast : ((5 ^ (2 * r) : ℕ) : ℝ) ≤ ((43 * L : ℕ) : ℝ) := by exact_mod_cast hratio_nat
    rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
    linarith
  have hcard_real := card_fiveAdicExceptionalDirections_le r L m (by omega) hL_ge1
    ha hab hb hm_gt Y
  have hC_real :
      4 * ((m : ℝ) - 1) ^ 2 * (((5 ^ (2 * r) : ℕ) : ℝ) / (L : ℝ) + 5 * ((m : ℝ) - 1)) ≤
        ((4 * (m - 1) ^ 2 * (43 + 5 * (m - 1)) : ℕ) : ℝ) := by
    have hcast_rhs :
        ((4 * (m - 1) ^ 2 * (43 + 5 * (m - 1)) : ℕ) : ℝ) =
          4 * ((m : ℝ) - 1) ^ 2 * (43 + 5 * ((m : ℝ) - 1)) := by
      push_cast
      rw [Nat.cast_sub hm_ge1, Nat.cast_one]
    rw [hcast_rhs]
    have hnonneg : 0 ≤ 4 * ((m : ℝ) - 1) ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hnonneg
  exact_mod_cast le_trans hcard_real hC_real

/-! ## Part 2: Projective `5`-adic cutoff prefix and compatible arithmetic direction tower -/

/-- Denominator-cutoff BBP rational prefix `T_r` at `q_r = 5^(2r), N_r = (q_r - 1) / 8`,
retaining all partial-fraction subterms with denominator `d = 8m + ℓ ≤ 5^(2r)`. -/
@[expose] def bbpCutoffPrefixRat (r : ℕ) : ℚ :=
  let N := (5 ^ (2 * r) - 1) / 8
  (∑ m ∈ Finset.range N, (16 : ℚ) ^ (N - m) * bbpCoeffRat m) +
    4 / (5 : ℚ) ^ (2 * r)

private lemma eight_mul_anchor5_add_one (r : ℕ) :
    8 * ((5 ^ (2 * r) - 1) / 8) + 1 = 5 ^ (2 * r) := by
  have h25 : 5 ^ (2 * r) % 8 = 1 := by
    induction r with
    | zero => norm_num
    | succ r ih =>
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add, Nat.mul_mod, ih]
      norm_num
  have hpos : 1 ≤ 5 ^ (2 * r) := Nat.one_le_pow _ 5 (by norm_num)
  omega

/-- Exact identity relating the ordinary BBP prefix `S_{N_r}` and the denominator-cutoff prefix
`T_r` across all `r : ℕ`: only the three `d > 5^(2r)` subterms at `m = N_r` remain in
`S_{N_r} - T_r` (including `-1 / (8 N_r + 6) = -1 / (5^(2r) + 5)` of `5`-adic valuation `-1` for
`r ≥ 1`). -/
theorem bbpPartialSumRat_sub_bbpCutoffPrefixRat (r : ℕ) :
    let N := (5 ^ (2 * r) - 1) / 8
    bbpPartialSumRat N - bbpCutoffPrefixRat r =
      -2 / (8 * (N : ℚ) + 4) - 1 / (8 * (N : ℚ) + 5) - 1 / (8 * (N : ℚ) + 6) := by
  intro N
  unfold bbpPartialSumRat bbpCutoffPrefixRat
  change (∑ j ∈ Finset.range (N + 1), (16 : ℚ) ^ (N - j) * bbpCoeffRat j) -
      ((∑ m ∈ Finset.range N, (16 : ℚ) ^ (N - m) * bbpCoeffRat m) + 4 / (5 : ℚ) ^ (2 * r)) = _
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
  unfold bbpCoeffRat
  have hN : (8 * (N : ℚ) + 1) = (5 : ℚ) ^ (2 * r) := by
    have h := eight_mul_anchor5_add_one r
    exact_mod_cast h
  rw [hN]
  ring

private def bbpDenWeight (d : ℕ) : ℤ :=
  if d % 8 = 1 then 4
  else if d % 8 = 4 then -2
  else if d % 8 = 5 then -1
  else if d % 8 = 6 then -1
  else 0

private lemma bbpDenWeight_twentyfive_mul (d : ℕ) :
    bbpDenWeight (25 * d) = bbpDenWeight d := by
  unfold bbpDenWeight
  have hmod : (25 * d) % 8 = d % 8 := by omega
  rw [hmod]

private lemma bbpCutoffPrefixRat_eq_den_sum (r : ℕ) :
    let q := 5 ^ (2 * r)
    let N := (q - 1) / 8
    bbpCutoffPrefixRat r =
      ∑ d ∈ Finset.Icc 1 q,
        ((bbpDenWeight d : ℚ) * (16 : ℚ) ^ (N - d / 8)) / (d : ℚ) := by
  intro q N
  have hq_eq : 8 * N + 1 = q := eight_mul_anchor5_add_one r
  have hblock (m : ℕ) :
      (∑ d ∈ Finset.Icc (8 * m + 1) (8 * m + 8),
        ((bbpDenWeight d : ℚ) * (16 : ℚ) ^ (N - d / 8)) / (d : ℚ)) =
      (16 : ℚ) ^ (N - m) * bbpCoeffRat m := by
    have hbij :
        Finset.Icc (8 * m + 1) (8 * m + 8) =
          (Finset.range 8).image (fun u => 8 * m + 1 + u) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hd
        exact ⟨d - (8 * m + 1), by omega, by omega⟩
      · rintro ⟨u, hu, rfl⟩
        omega
    rw [hbij, Finset.sum_image (by intro u₁ _ u₂ _ h; dsimp only at h; omega)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hd0 : (8 * m + 1) / 8 = m ∧ (8 * m + 1) % 8 = 1 := by omega
    have hd1 : (8 * m + 1 + 1) % 8 = 2 := by omega
    have hd2 : (8 * m + 1 + 2) % 8 = 3 := by omega
    have hd3 : (8 * m + 1 + 3) / 8 = m ∧ (8 * m + 1 + 3) % 8 = 4 := by omega
    have hd4 : (8 * m + 1 + 4) / 8 = m ∧ (8 * m + 1 + 4) % 8 = 5 := by omega
    have hd5 : (8 * m + 1 + 5) / 8 = m ∧ (8 * m + 1 + 5) % 8 = 6 := by omega
    have hd6 : (8 * m + 1 + 6) % 8 = 7 := by omega
    have hd7 : (8 * m + 1 + 7) % 8 = 0 := by omega
    unfold bbpDenWeight bbpCoeffRat
    rw [hd0.1, hd0.2, hd1, hd2, hd3.1, hd3.2, hd4.1, hd4.2, hd5.1, hd5.2, hd6, hd7]
    simp only [↓reduceIte]
    push_cast
    ring
  have hprefix_sum (K : ℕ) :
      (∑ d ∈ Finset.Icc 1 (8 * K),
        ((bbpDenWeight d : ℚ) * (16 : ℚ) ^ (N - d / 8)) / (d : ℚ)) =
      ∑ m ∈ Finset.range K, (16 : ℚ) ^ (N - m) * bbpCoeffRat m := by
    induction K with
    | zero =>
      simp
    | succ K ih =>
      have hunion :
          Finset.Icc 1 (8 * (K + 1)) =
            Finset.Icc 1 (8 * K) ∪ Finset.Icc (8 * K + 1) (8 * K + 8) := by
        ext d
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj :
          Disjoint (Finset.Icc 1 (8 * K)) (Finset.Icc (8 * K + 1) (8 * K + 8)) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        simp only [Finset.mem_Icc] at hd1 hd2
        omega
      rw [hunion, Finset.sum_union hdisj, ih, hblock K, Finset.sum_range_succ]
  have hlast_split :
      Finset.Icc 1 q = insert q (Finset.Icc 1 (8 * N)) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot_mem : q ∉ Finset.Icc 1 (8 * N) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hlast_split, Finset.sum_insert hnot_mem, hprefix_sum N, add_comm]
  unfold bbpCutoffPrefixRat
  change (∑ m ∈ Finset.range N, (16 : ℚ) ^ (N - m) * bbpCoeffRat m) +
      4 / (5 : ℚ) ^ (2 * r) = _
  congr 1
  have hq_div : q / 8 = N := by omega
  have hq_mod : q % 8 = 1 := by omega
  unfold bbpDenWeight
  rw [hq_div, hq_mod, Nat.sub_self, pow_zero]
  simp only [↓reduceIte]
  dsimp only [q]
  push_cast
  ring

private def FiveDivAt (s : ℕ) (x : ℚ) : Prop :=
  ¬ 5 ∣ x.den ∧ ((5 : ℤ) ^ s) ∣ x.num

private lemma fiveDivAt_zero (s : ℕ) : FiveDivAt s 0 :=
  ⟨by norm_num, dvd_zero _⟩

private lemma fiveDivAt_add {s : ℕ} {x y : ℚ} (hx : FiveDivAt s x) (hy : FiveDivAt s y) :
    FiveDivAt s (x + y) := by
  have hp : Nat.Prime 5 := by norm_num
  have hden : ¬ 5 ∣ (x + y).den :=
    fun h => (hp.dvd_mul.mp (dvd_trans h (Rat.add_den_dvd x y))).elim hx.1 hy.1
  refine ⟨hden, ?_⟩
  have hclear :
      (x + y).num * ((x.den * y.den : ℕ) : ℤ) =
        (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)) * ((x + y).den : ℤ) := by
    have hx_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
    have hy_ne : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.pos.ne'
    have hxy_ne : ((x + y).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x + y).pos.ne'
    have hrat :
        (((x + y).num : ℚ) / ((x + y).den : ℚ)) =
          ((x.num : ℚ) / (x.den : ℚ)) + ((y.num : ℚ) / (y.den : ℚ)) := by
      simp only [Rat.num_div_den]
    have hmul_q :
        ((x + y).num : ℚ) * ((x.den : ℚ) * (y.den : ℚ)) =
          ((x.num : ℚ) * (y.den : ℚ) + (y.num : ℚ) * (x.den : ℚ)) * ((x + y).den : ℚ) := by
      field_simp [hx_ne, hy_ne, hxy_ne] at hrat
      linarith
    exact_mod_cast hmul_q
  have hdvd_rhs :
      ((5 : ℤ) ^ s) ∣ (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)) * ((x + y).den : ℤ) :=
    dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left hx.2 _) (dvd_mul_of_dvd_left hy.2 _)) _
  rw [← hclear] at hdvd_rhs
  have hnd_prod : ¬ 5 ∣ x.den * y.den :=
    fun h => (hp.dvd_mul.mp h).elim hx.1 hy.1
  have hcop : IsCoprime ((5 : ℤ) ^ s) ((x.den * y.den : ℕ) : ℤ) := by
    exact_mod_cast ((hp.coprime_iff_not_dvd.mpr hnd_prod).pow_left s)
  exact hcop.dvd_of_dvd_mul_right hdvd_rhs

private lemma fiveDivAt_sum {ι : Type*} (s : ℕ) (S : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ S, FiveDivAt s (f i)) : FiveDivAt s (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using fiveDivAt_zero s
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact fiveDivAt_add (hf a (Finset.mem_insert_self a S))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma fiveDivAt_int_div_nat (s : ℕ) (a : ℤ) (d : ℕ) (hd : 0 < d)
    (hdvd : ((5 : ℤ) ^ (multiplicity 5 d + s)) ∣ a) :
    FiveDivAt s ((a : ℚ) / (d : ℚ)) := by
  have hp : Nat.Prime 5 := by norm_num
  let e := multiplicity 5 d
  have hfin : FiniteMultiplicity (5 : ℕ) d :=
    Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, hd⟩
  obtain ⟨u, hu_eq, hu_ndvd⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  change d = 5 ^ e * u at hu_eq
  obtain ⟨z, hz⟩ := hdvd
  have ha_eq : a = (5 : ℤ) ^ e * ((5 : ℤ) ^ s * z) := by
    rw [hz, pow_add, mul_assoc]
  have h5e_ne : ((5 : ℚ) ^ e) ≠ 0 := by positivity
  have hfrac_eq : ((a : ℚ) / (d : ℚ)) = ((((5 : ℤ) ^ s * z : ℤ) : ℚ) / (u : ℚ)) := by
    rw [ha_eq, hu_eq]
    push_cast
    exact mul_div_mul_left _ _ h5e_ne
  rw [hfrac_eq]
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hu_eq
    omega
  have hden_dvd_u : (((((5 : ℤ) ^ s * z : ℤ) : ℚ) / (u : ℚ))).den ∣ u := by
    have hdiv :
        ((((5 : ℤ) ^ s * z : ℤ) : ℚ) / (u : ℚ)) = Rat.divInt ((5 : ℤ) ^ s * z) (u : ℤ) := by
      rw [Rat.divInt_eq_div]
      push_cast
      rfl
    rw [hdiv, Rat.den_divInt]
    have hu_ne : (u : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hu0
    simp only [hu_ne, ↓reduceIte]
    have hna : (u : ℤ).natAbs = u := rfl
    rw [hna]
    have hgcd_dvd : ((((u : ℤ).gcd ((5 : ℤ) ^ s * z) : ℕ) : ℤ)) ∣ (u : ℤ) :=
      Int.gcd_dvd_left (u : ℤ) ((5 : ℤ) ^ s * z)
    exact Nat.div_dvd_of_dvd (Int.natCast_dvd_natCast.mp hgcd_dvd)
  have hnd_den : ¬ 5 ∣ (((((5 : ℤ) ^ s * z : ℤ) : ℚ) / (u : ℚ))).den :=
    fun h => hu_ndvd (dvd_trans h hden_dvd_u)
  refine ⟨hnd_den, ?_⟩
  set w : ℚ := ((((5 : ℤ) ^ s * z : ℤ) : ℚ) / (u : ℚ))
  have hclear : w.num * (u : ℤ) = ((5 : ℤ) ^ s * z) * (w.den : ℤ) := by
    have hu_q : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu0
    have hw_q : (w.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w.pos.ne'
    have hrat : (w.num : ℚ) / (w.den : ℚ) = ((((5 : ℤ) ^ s * z : ℤ) : ℚ) / (u : ℚ)) :=
      Rat.num_div_den w
    have hmul_q : (w.num : ℚ) * (u : ℚ) = (((5 : ℤ) ^ s * z : ℤ) : ℚ) * (w.den : ℚ) := by
      field_simp [hu_q, hw_q] at hrat
      linarith
    exact_mod_cast hmul_q
  have hdvd_prod : ((5 : ℤ) ^ s) ∣ w.num * (u : ℤ) := by
    rw [hclear]
    exact ⟨z * (w.den : ℤ), by ring⟩
  have hcop : IsCoprime ((5 : ℤ) ^ s) (u : ℤ) := by
    exact_mod_cast ((hp.coprime_iff_not_dvd.mpr hu_ndvd).pow_left s)
  exact hcop.dvd_of_dvd_mul_right hdvd_prod

/-- The scaled denominator-cutoff BBP prefix `5^(2r) * T_r` is `5`-integral for every `r : ℕ`. -/
theorem not_five_dvd_mul_bbpCutoffPrefixRat_den (r : ℕ) :
    ¬ 5 ∣ (((5 : ℚ) ^ (2 * r)) * bbpCutoffPrefixRat r).den := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  suffices h : FiveDivAt 0 (((5 : ℚ) ^ (2 * r)) * bbpCutoffPrefixRat r) from h.1
  rw [bbpCutoffPrefixRat_eq_den_sum r, Finset.mul_sum]
  apply fiveDivAt_sum
  intro d hd
  rcases Finset.mem_Icc.mp hd with ⟨hd1, hdq⟩
  have hm_le : multiplicity 5 d ≤ 2 * r := by
    have hdvd_d : 5 ^ multiplicity 5 d ∣ d := pow_multiplicity_dvd 5 d
    have hpow_le : 5 ^ multiplicity 5 d ≤ 5 ^ (2 * r) :=
      le_trans (Nat.le_of_dvd hd1 hdvd_d) hdq
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hpow_le
  have hrew :
      ((5 : ℚ) ^ (2 * r)) *
        (((bbpDenWeight d : ℚ) * (16 : ℚ) ^ (((5 ^ (2 * r) - 1) / 8) - d / 8)) / (d : ℚ)) =
      (((5 : ℤ) ^ (2 * r) * bbpDenWeight d *
        (16 : ℤ) ^ (((5 ^ (2 * r) - 1) / 8) - d / 8) : ℤ) : ℚ) / (d : ℚ) := by
    push_cast
    ring
  rw [hrew]
  apply fiveDivAt_int_div_nat 0 _ d hd1
  rw [add_zero]
  exact dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (pow_dvd_pow (5 : ℤ) hm_le) _) _

/-- **Projective `5`-adic step divisibility across anchors:** for every `r : ℕ`,
`5^(2r + 1)` divides the numerator of `5^(2(r+1)) * T_{r+1} - 5^(2r) * T_r`. -/
theorem five_pow_dvd_bbpCutoffPrefixRat_step_num (r : ℕ) :
    ((5 : ℤ) ^ (2 * r + 1)) ∣
      (((5 : ℚ) ^ (2 * (r + 1))) * bbpCutoffPrefixRat (r + 1) -
        ((5 : ℚ) ^ (2 * r)) * bbpCutoffPrefixRat r).num := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  suffices h :
      FiveDivAt (2 * r + 1)
        (((5 : ℚ) ^ (2 * (r + 1))) * bbpCutoffPrefixRat (r + 1) -
          ((5 : ℚ) ^ (2 * r)) * bbpCutoffPrefixRat r) from h.2
  let q := 5 ^ (2 * r)
  let N := (q - 1) / 8
  have hq_eq : 8 * N + 1 = q := eight_mul_anchor5_add_one r
  have hq1 : 5 ^ (2 * (r + 1)) = 25 * q := by
    dsimp only [q]
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add, mul_comm]
    norm_num
  let N1 := (25 * q - 1) / 8
  have hN1_eq : N1 = 25 * N + 3 := by
    dsimp only [N1]
    omega
  rw [bbpCutoffPrefixRat_eq_den_sum (r + 1), bbpCutoffPrefixRat_eq_den_sum r]
  change FiveDivAt (2 * r + 1)
    (((5 : ℚ) ^ (2 * (r + 1))) *
      (∑ d' ∈ Finset.Icc 1 (5 ^ (2 * (r + 1))),
        ((bbpDenWeight d' : ℚ) * (16 : ℚ) ^ (((5 ^ (2 * (r + 1)) - 1) / 8) - d' / 8)) /
          (d' : ℚ)) -
    ((5 : ℚ) ^ (2 * r)) *
      (∑ d ∈ Finset.Icc 1 q,
        ((bbpDenWeight d : ℚ) * (16 : ℚ) ^ (N - d / 8)) / (d : ℚ)))
  have hq1_cast : ((5 : ℚ) ^ (2 * (r + 1))) = (25 : ℚ) * (q : ℚ) := by
    have : ((5 ^ (2 * (r + 1)) : ℕ) : ℚ) = ((25 * q : ℕ) : ℚ) := by rw [hq1]
    push_cast at this
    exact this
  have hq_cast : ((5 : ℚ) ^ (2 * r)) = (q : ℚ) := by
    dsimp only [q]
    push_cast
    rfl
  rw [hq1_cast, hq_cast]
  simp_rw [hq1]
  change FiveDivAt (2 * r + 1)
    ((25 : ℚ) * (q : ℚ) *
      (∑ d' ∈ Finset.Icc 1 (25 * q),
        ((bbpDenWeight d' : ℚ) * (16 : ℚ) ^ (N1 - d' / 8)) / (d' : ℚ)) -
    (q : ℚ) *
      (∑ d ∈ Finset.Icc 1 q,
        ((bbpDenWeight d : ℚ) * (16 : ℚ) ^ (N - d / 8)) / (d : ℚ)))
  rw [Finset.mul_sum, Finset.mul_sum]
  have hsplit_25 := (Finset.sum_filter_add_sum_filter_not
    (s := Finset.Icc 1 (25 * q)) (p := fun d' : ℕ => 25 ∣ d')
    (f := fun d' => (25 : ℚ) * (q : ℚ) *
      (((bbpDenWeight d' : ℚ) * (16 : ℚ) ^ (N1 - d' / 8)) / (d' : ℚ)))).symm
  rw [hsplit_25, add_sub_right_comm]
  apply fiveDivAt_add
  · have hbij25 :
        (Finset.Icc 1 (25 * q)).filter (fun d' => 25 ∣ d') =
          (Finset.Icc 1 q).image (fun d => 25 * d) := by
      ext d'
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hd1, hdhi⟩, ⟨d, rfl⟩⟩
        exact ⟨d, ⟨by omega, by omega⟩, rfl⟩
      · rintro ⟨d, ⟨hd1, hdhi⟩, rfl⟩
        exact ⟨⟨by omega, by omega⟩, ⟨d, rfl⟩⟩
    rw [hbij25, Finset.sum_image (by intro d₁ _ d₂ _ h; dsimp only at h; omega),
      ← Finset.sum_sub_distrib]
    apply fiveDivAt_sum
    intro d hd
    rcases Finset.mem_Icc.mp hd with ⟨hd1, hdq⟩
    by_cases hw0 : bbpDenWeight d = 0
    · rw [bbpDenWeight_twentyfive_mul, hw0]
      simp [fiveDivAt_zero]
    · have hmod_ne0 : d % 8 ≠ 0 := by
        intro h0
        apply hw0
        unfold bbpDenWeight
        rw [h0]
        decide
      have hexp_shift : N1 - (25 * d) / 8 = (N - d / 8) + 3 * (q - d) := by
        rw [hN1_eq]
        have hdm : 8 * (d / 8) + d % 8 = d := Nat.div_add_mod d 8
        have hmod_lt : d % 8 < 8 := Nat.mod_lt d (by norm_num)
        have h25_div : (25 * d) / 8 = 25 * (d / 8) + 3 * (d % 8) := by omega
        have hd_div_le : d / 8 ≤ N := by omega
        rw [h25_div]
        omega
      rw [bbpDenWeight_twentyfive_mul, hexp_shift]
      have hdiff_term :
          (25 : ℚ) * (q : ℚ) *
            (((bbpDenWeight d : ℚ) * (16 : ℚ) ^ ((N - d / 8) + 3 * (q - d))) /
              ((25 * d : ℕ) : ℚ)) -
          (q : ℚ) * (((bbpDenWeight d : ℚ) * (16 : ℚ) ^ (N - d / 8)) / (d : ℚ)) =
          (((5 : ℤ) ^ (2 * r) * bbpDenWeight d * (16 : ℤ) ^ (N - d / 8) *
            ((16 : ℤ) ^ (3 * (q - d)) - 1) : ℤ) : ℚ) / (d : ℚ) := by
        have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only [q]
        push_cast
        rw [pow_add (16 : ℚ) (N - d / 8) (3 * (5 ^ (2 * r) - d))]
        field_simp [hd_ne]
      rw [hdiff_term]
      apply fiveDivAt_int_div_nat (2 * r + 1) _ d hd1
      rcases eq_or_lt_of_le hdq with h_eq | hlt_q
      · rw [h_eq]
        have hzero_sub : 3 * (q - q) = 0 := by omega
        dsimp only [q] at hzero_sub ⊢
        rw [hzero_sub]
        simp only [pow_zero, sub_self, mul_zero, dvd_zero]
      · let e := multiplicity 5 d
        have hdvd_d : 5 ^ e ∣ d := pow_multiplicity_dvd 5 d
        have he_le : e ≤ 2 * r := by
          have hpow_le : 5 ^ e ≤ 5 ^ (2 * r) := le_trans (Nat.le_of_dvd hd1 hdvd_d) (le_of_lt hlt_q)
          exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hpow_le
        have hdvd_sub : 5 ^ e ∣ 3 * (q - d) :=
          dvd_mul_of_dvd_right (Nat.dvd_sub (pow_dvd_pow 5 he_le) hdvd_d) 3
        have h3pos : 0 < 3 * (q - d) := by omega
        have hm_3 : e ≤ multiplicity 5 (3 * (q - d)) :=
          (multiplicity_dvd_iff_le (Nat.ne_of_gt h3pos)).mp hdvd_sub
        have hm_16 : e + 1 ≤ multiplicity 5 (16 ^ (3 * (q - d)) - 1) := by
          rw [multiplicity_five_sixteen_pow_sub_one (by omega)]
          omega
        have h16_pos : 0 < 16 ^ (3 * (q - d)) - 1 := by
          have : 1 < 16 ^ (3 * (q - d)) := Nat.one_lt_pow (by omega) (by norm_num)
          omega
        have hdvd_16_nat : 5 ^ (e + 1) ∣ 16 ^ (3 * (q - d)) - 1 :=
          (multiplicity_dvd_iff_le (Nat.ne_of_gt h16_pos)).mpr hm_16
        have hdvd_16_int : ((5 : ℤ) ^ (e + 1)) ∣ ((16 : ℤ) ^ (3 * (q - d)) - 1) := by
          have h1 : 1 ≤ 16 ^ (3 * (q - d)) := Nat.one_le_pow _ 16 (by norm_num)
          have hcast :
              ((16 : ℤ) ^ (3 * (q - d)) - 1) = ((16 ^ (3 * (q - d)) - 1 : ℕ) : ℤ) := by
            rw [Nat.cast_sub h1]
            push_cast
            rfl
          rw [hcast]
          exact_mod_cast hdvd_16_nat
        rw [show e + (2 * r + 1) = 2 * r + (e + 1) by omega, pow_add]
        exact mul_dvd_mul
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _)
          hdvd_16_int
  · apply fiveDivAt_sum
    intro d' hd'
    rcases Finset.mem_filter.mp hd' with ⟨hd'_Icc, hnot25⟩
    rcases Finset.mem_Icc.mp hd'_Icc with ⟨hd'1, _⟩
    have hm_le1 : multiplicity 5 d' ≤ 1 := by
      by_contra hgt1
      have hge2 : 2 ≤ multiplicity 5 d' := by omega
      have hdvd25 : 5 ^ 2 ∣ d' :=
        dvd_trans (pow_dvd_pow 5 hge2) (pow_multiplicity_dvd 5 d')
      exact hnot25 (by simpa using hdvd25)
    have hrew :
        (25 : ℚ) * (q : ℚ) *
          (((bbpDenWeight d' : ℚ) * (16 : ℚ) ^ (N1 - d' / 8)) / (d' : ℚ)) =
        (((5 : ℤ) ^ (2 * r + 2) * bbpDenWeight d' *
          (16 : ℤ) ^ (N1 - d' / 8) : ℤ) : ℚ) / (d' : ℚ) := by
      dsimp only [q]
      rw [pow_add (5 : ℤ) (2 * r) 2]
      push_cast
      ring
    rw [hrew]
    apply fiveDivAt_int_div_nat (2 * r + 1) _ d' hd'1
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (pow_dvd_pow (5 : ℤ) (by omega)) _) _

/-- Arithmetic `5`-adic primary direction `a_r ∈ {0, ..., 5^(2r) - 1}` reducing the `5`-integral
cutoff prefix `5^(2r) * T_r` modulo `5^(2r)`. -/
@[expose] def bbpPrimaryDir (r : ℕ) : ℕ :=
  let q := ((5 : ℚ) ^ (2 * r)) * bbpCutoffPrefixRat r
  ((q.num : ZMod (5 ^ (2 * r))) * ((q.den : ZMod (5 ^ (2 * r))))⁻¹).val

/-- Every arithmetic primary direction lies strictly below `5^(2r)`. -/
theorem bbpPrimaryDir_lt (r : ℕ) : bbpPrimaryDir r < 5 ^ (2 * r) := by
  have : NeZero (5 ^ (2 * r)) := ⟨by positivity⟩
  unfold bbpPrimaryDir
  exact ZMod.val_lt _

private lemma bbpPrimaryDir_mul_den_mod (r : ℕ) :
    let q := ((5 : ℚ) ^ (2 * r)) * bbpCutoffPrefixRat r
    ((bbpPrimaryDir r : ZMod (5 ^ (2 * r)))) * (q.den : ZMod (5 ^ (2 * r))) =
      (q.num : ZMod (5 ^ (2 * r))) := by
  intro q
  have : NeZero (5 ^ (2 * r)) := ⟨by positivity⟩
  have hp : Nat.Prime 5 := by norm_num
  have hnd : ¬ 5 ∣ q.den := not_five_dvd_mul_bbpCutoffPrefixRat_den r
  have hcop : Nat.Coprime q.den (5 ^ (2 * r)) :=
    ((hp.coprime_iff_not_dvd.mpr hnd).pow_left (2 * r)).symm
  have hunit : IsUnit (q.den : ZMod (5 ^ (2 * r))) :=
    (ZMod.isUnit_iff_coprime q.den (5 ^ (2 * r))).mpr hcop
  unfold bbpPrimaryDir
  change (((((q.num : ZMod (5 ^ (2 * r))) * ((q.den : ZMod (5 ^ (2 * r))))⁻¹).val : ℕ) :
      ZMod (5 ^ (2 * r)))) * (q.den : ZMod (5 ^ (2 * r))) = _
  rw [ZMod.natCast_zmod_val, mul_assoc, ZMod.inv_mul_of_unit _ hunit, mul_one]

/-- At level `r = 0` (`5^0 = 1`), `bbpPrimaryDir 0 = 0`. -/
theorem bbpPrimaryDir_zero : bbpPrimaryDir 0 = 0 := by
  have h := bbpPrimaryDir_lt 0
  omega

/-- At level `r = 1` (`5^2 = 25`), `bbpPrimaryDir 1 = 9`. -/
theorem bbpPrimaryDir_one : bbpPrimaryDir 1 = 9 := by
  have hmod := bbpPrimaryDir_mul_den_mod 1
  let q := ((5 : ℚ) ^ (2 * 1)) * bbpCutoffPrefixRat 1
  change ((bbpPrimaryDir 1 : ZMod 25)) * (q.den : ZMod 25) = (q.num : ZMod 25) at hmod
  have hq_val : q = (49269710452 : ℚ) / 153153 := by
    dsimp only [q]
    unfold bbpCutoffPrefixRat bbpCoeffRat
    norm_num [Finset.sum_range_succ]
  have hq_num : q.num = 49269710452 := by rw [hq_val]; norm_num
  have hq_den : q.den = 153153 := by rw [hq_val]; norm_num
  rw [hq_num, hq_den] at hmod
  have h9 : (9 : ZMod 25) * ((153153 : ℕ) : ZMod 25) = ((49269710452 : ℤ) : ZMod 25) := by decide
  have hunit : IsUnit ((153153 : ℕ) : ZMod 25) :=
    (ZMod.isUnit_iff_coprime 153153 25).mpr (by decide)
  have hdiff : (((bbpPrimaryDir 1 : ZMod 25) - (9 : ZMod 25))) * ((153153 : ℕ) : ZMod 25) = 0 := by
    rw [sub_mul, hmod, h9, sub_self]
  have hz_eq : (bbpPrimaryDir 1 : ZMod 25) = (9 : ZMod 25) :=
    sub_eq_zero.mp (hunit.mul_left_eq_zero.mp hdiff)
  have hval := congrArg ZMod.val hz_eq
  have hlt : bbpPrimaryDir 1 < 25 := by simpa using bbpPrimaryDir_lt 1
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval
  exact hval

/-- Subtracting `bbpPrimaryDir r / 5^(2r)` removes the entire `5`-adic fractional part of
`bbpCutoffPrefixRat r`: `T_r - a_r / 5^(2r)` is `5`-integral for every `r : ℕ`. -/
theorem not_five_dvd_sub_bbpPrimaryDir_den (r : ℕ) :
    ¬ 5 ∣ (bbpCutoffPrefixRat r - (bbpPrimaryDir r : ℚ) / (5 : ℚ) ^ (2 * r)).den := by
  have : NeZero (5 ^ (2 * r)) := ⟨by positivity⟩
  let q := ((5 : ℚ) ^ (2 * r)) * bbpCutoffPrefixRat r
  have hmod := bbpPrimaryDir_mul_den_mod r
  change ((bbpPrimaryDir r : ZMod (5 ^ (2 * r)))) * (q.den : ZMod (5 ^ (2 * r))) =
    (q.num : ZMod (5 ^ (2 * r))) at hmod
  have hzmod_zero :
      (((q.num - (bbpPrimaryDir r : ℤ) * (q.den : ℤ) : ℤ) : ZMod (5 ^ (2 * r)))) = 0 := by
    push_cast
    rw [hmod, sub_self]
  have hdvd_num :
      ((5 : ℤ) ^ (2 * r)) ∣ (q.num - (bbpPrimaryDir r : ℤ) * (q.den : ℤ)) := by
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (5 ^ (2 * r))).mp hzmod_zero
    simpa using hd
  obtain ⟨z, hz⟩ := hdvd_num
  have hrew :
      bbpCutoffPrefixRat r - (bbpPrimaryDir r : ℚ) / (5 : ℚ) ^ (2 * r) =
        (z : ℚ) / (q.den : ℚ) := by
    have h5_ne : ((5 : ℚ) ^ (2 * r)) ≠ 0 := by positivity
    have hq_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hq_rat : ((5 : ℚ) ^ (2 * r)) * bbpCutoffPrefixRat r = (q.num : ℚ) / (q.den : ℚ) :=
      (Rat.num_div_den q).symm
    have hTr : bbpCutoffPrefixRat r = (q.num : ℚ) / (((5 : ℚ) ^ (2 * r)) * (q.den : ℚ)) := by
      field_simp [h5_ne, hq_ne] at hq_rat ⊢
      linarith
    rw [hTr]
    have hz_q : (q.num : ℚ) - (bbpPrimaryDir r : ℚ) * (q.den : ℚ) =
        ((5 : ℚ) ^ (2 * r)) * (z : ℚ) := by
      exact_mod_cast hz
    field_simp [h5_ne, hq_ne]
    linarith
  rw [hrew]
  suffices h5 : FiveDivAt 0 ((z : ℚ) / (q.den : ℚ)) from h5.1
  apply fiveDivAt_int_div_nat 0 z q.den q.pos
  have hm0 : multiplicity 5 q.den = 0 :=
    multiplicity_eq_zero_of_not_dvd (not_five_dvd_mul_bbpCutoffPrefixRat_den r)
  rw [hm0, zero_add, pow_zero]
  exact one_dvd z

/-- **Projective `5`-adic direction compatibility:** `a_{r+1} ≡ a_r (mod 5^(2r))` for all
`r : ℕ`. -/
theorem bbpPrimaryDir_succ_mod (r : ℕ) :
    bbpPrimaryDir (r + 1) % 5 ^ (2 * r) = bbpPrimaryDir r := by
  have : NeZero (5 ^ (2 * r)) := ⟨by positivity⟩
  have : NeZero (5 ^ (2 * (r + 1))) := ⟨by positivity⟩
  have hp : Nat.Prime 5 := by norm_num
  let q₀ := ((5 : ℚ) ^ (2 * r)) * bbpCutoffPrefixRat r
  let q₁ := ((5 : ℚ) ^ (2 * (r + 1))) * bbpCutoffPrefixRat (r + 1)
  let d := q₁ - q₀
  have hdvd_d : ((5 : ℤ) ^ (2 * r)) ∣ d.num :=
    dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : 2 * r ≤ 2 * r + 1))
      (five_pow_dvd_bbpCutoffPrefixRat_step_num r)
  have hclear :
      (q₁.num * (q₀.den : ℤ) - q₀.num * (q₁.den : ℤ)) * (d.den : ℤ) =
        d.num * ((q₁.den * q₀.den : ℕ) : ℤ) := by
    have h1_ne : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.pos.ne'
    have h0_ne : (q₀.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₀.pos.ne'
    have hd_ne : (d.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.pos.ne'
    have hrat : (d.num : ℚ) / (d.den : ℚ) =
        (q₁.num : ℚ) / (q₁.den : ℚ) - (q₀.num : ℚ) / (q₀.den : ℚ) := by
      simp only [Rat.num_div_den, d]
    have hmul_q :
        ((q₁.num : ℚ) * (q₀.den : ℚ) - (q₀.num : ℚ) * (q₁.den : ℚ)) * (d.den : ℚ) =
          (d.num : ℚ) * ((q₁.den : ℚ) * (q₀.den : ℚ)) := by
      field_simp [h1_ne, h0_ne, hd_ne] at hrat
      linarith
    exact_mod_cast hmul_q
  have hnd_d : ¬ 5 ∣ d.den := by
    intro h5
    rcases hp.dvd_mul.mp (dvd_trans h5 (Rat.sub_den_dvd q₁ q₀)) with h1 | h0
    · exact not_five_dvd_mul_bbpCutoffPrefixRat_den (r + 1) h1
    · exact not_five_dvd_mul_bbpCutoffPrefixRat_den r h0
  have hcop_d : IsCoprime ((5 : ℤ) ^ (2 * r)) (d.den : ℤ) := by
    exact_mod_cast ((hp.coprime_iff_not_dvd.mpr hnd_d).pow_left (2 * r))
  have hdvd_cross :
      ((5 : ℤ) ^ (2 * r)) ∣ (q₁.num * (q₀.den : ℤ) - q₀.num * (q₁.den : ℤ)) := by
    have hd_prod :
        ((5 : ℤ) ^ (2 * r)) ∣ (q₁.num * (q₀.den : ℤ) - q₀.num * (q₁.den : ℤ)) * (d.den : ℤ) := by
      rw [hclear]
      exact dvd_mul_of_dvd_left hdvd_d _
    exact hcop_d.dvd_of_dvd_mul_right hd_prod
  have hzmod_cross :
      (q₁.num : ZMod (5 ^ (2 * r))) * (q₀.den : ZMod (5 ^ (2 * r))) =
        (q₀.num : ZMod (5 ^ (2 * r))) * (q₁.den : ZMod (5 ^ (2 * r))) := by
    have hz0 :
        (((q₁.num * (q₀.den : ℤ) - q₀.num * (q₁.den : ℤ) : ℤ) : ZMod (5 ^ (2 * r)))) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (5 ^ (2 * r))).mpr (by simpa using hdvd_cross)
    push_cast at hz0
    exact sub_eq_zero.mp hz0
  have hmod1_big := bbpPrimaryDir_mul_den_mod (r + 1)
  change ((bbpPrimaryDir (r + 1) : ZMod (5 ^ (2 * (r + 1))))) *
    (q₁.den : ZMod (5 ^ (2 * (r + 1)))) = (q₁.num : ZMod (5 ^ (2 * (r + 1)))) at hmod1_big
  have hdvd_mod : 5 ^ (2 * r) ∣ 5 ^ (2 * (r + 1)) := pow_dvd_pow 5 (by omega)
  have hmod1_cast := congrArg (ZMod.castHom hdvd_mod (ZMod (5 ^ (2 * r)))) hmod1_big
  simp only [map_mul, map_natCast, map_intCast] at hmod1_cast
  have hmod0 := bbpPrimaryDir_mul_den_mod r
  change ((bbpPrimaryDir r : ZMod (5 ^ (2 * r)))) * (q₀.den : ZMod (5 ^ (2 * r))) =
    (q₀.num : ZMod (5 ^ (2 * r))) at hmod0
  have hprod_eq :
      ((bbpPrimaryDir (r + 1) : ZMod (5 ^ (2 * r))) - (bbpPrimaryDir r : ZMod (5 ^ (2 * r)))) *
        ((q₁.den : ZMod (5 ^ (2 * r))) * (q₀.den : ZMod (5 ^ (2 * r)))) = 0 := by
    calc
      ((bbpPrimaryDir (r + 1) : ZMod (5 ^ (2 * r))) - (bbpPrimaryDir r : ZMod (5 ^ (2 * r)))) *
          ((q₁.den : ZMod (5 ^ (2 * r))) * (q₀.den : ZMod (5 ^ (2 * r))))
        = ((bbpPrimaryDir (r + 1) : ZMod (5 ^ (2 * r))) * (q₁.den : ZMod (5 ^ (2 * r)))) *
            (q₀.den : ZMod (5 ^ (2 * r))) -
          ((bbpPrimaryDir r : ZMod (5 ^ (2 * r))) * (q₀.den : ZMod (5 ^ (2 * r)))) *
            (q₁.den : ZMod (5 ^ (2 * r))) := by ring
      _ = (q₁.num : ZMod (5 ^ (2 * r))) * (q₀.den : ZMod (5 ^ (2 * r))) -
            (q₀.num : ZMod (5 ^ (2 * r))) * (q₁.den : ZMod (5 ^ (2 * r))) := by
            rw [hmod1_cast, hmod0]
      _ = 0 := sub_eq_zero.mpr hzmod_cross
  have hnd_prod : ¬ 5 ∣ q₁.den * q₀.den :=
    fun h => (hp.dvd_mul.mp h).elim (not_five_dvd_mul_bbpCutoffPrefixRat_den (r + 1))
      (not_five_dvd_mul_bbpCutoffPrefixRat_den r)
  have hunit_prod : IsUnit (((q₁.den * q₀.den : ℕ) : ZMod (5 ^ (2 * r)))) :=
    (ZMod.isUnit_iff_coprime (q₁.den * q₀.den) (5 ^ (2 * r))).mpr
      (((hp.coprime_iff_not_dvd.mpr hnd_prod).pow_left (2 * r)).symm)
  rw [← Nat.cast_mul] at hprod_eq
  have hsub0 :
      (bbpPrimaryDir (r + 1) : ZMod (5 ^ (2 * r))) -
        (bbpPrimaryDir r : ZMod (5 ^ (2 * r))) = 0 :=
    hunit_prod.mul_left_eq_zero.mp hprod_eq
  have hz_eq :
      (bbpPrimaryDir (r + 1) : ZMod (5 ^ (2 * r))) =
        (bbpPrimaryDir r : ZMod (5 ^ (2 * r))) := sub_eq_zero.mp hsub0
  have hval_eq := congrArg ZMod.val hz_eq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (bbpPrimaryDir_lt r)] at hval_eq
  exact hval_eq

/-- Every primary direction at level `r ≥ 1` satisfies `bbpPrimaryDir r % 5 = 4`. -/
theorem bbpPrimaryDir_mod_five (r : ℕ) (hr : 1 ≤ r) : bbpPrimaryDir r % 5 = 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction m with
  | zero =>
    rw [Nat.add_zero, bbpPrimaryDir_one]
  | succ m ih =>
    have hdvd : 5 ∣ 5 ^ (2 * (1 + m)) := dvd_pow_self 5 (by omega)
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, ← Nat.mod_mod_of_dvd _ hdvd,
      bbpPrimaryDir_succ_mod (1 + m), ih]

/-! ## Part 3: Exceptional-direction avoidance-to-`V` bridge and Pochhammer Euler–Beta step -/

private lemma twentyfive_pow_ge_anchor (r : ℕ) : 1 + 24 * r ≤ 5 ^ (2 * r) := by
  have haux : 1 + 24 * r ≤ 25 ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ]
      have h1 : 1 ≤ 25 ^ r := Nat.one_le_pow r 25 (by norm_num)
      omega
  have h25 : 5 ^ (2 * r) = 25 ^ r := by rw [pow_mul]; norm_num
  rw [h25]
  exact haux

/-- **Pointwise non-exceptional direction-to-visitation transfer:** at anchor `r`, if
`bbpPrimaryDir r` does not belong to the `(a + η, b - η)`-exceptional direction list of
`Y_r = R_{N_r, k_r} - a_r / 5^(2r)` and the shadow-plus-tail perturbation is at most `η`, then
`bbpRecurrence (n + 1)` visits `Set.Ioo a b` for some `n ∈ [N_r, N_r + L_r)`. -/
theorem bbpRecurrence_visit_of_bbpPrimaryDir_nonExceptional (r : ℕ)
    {a b η : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (herr :
      (16 : ℝ) ^ (((5 ^ (2 * r) - 1) / 8) / 5) *
          (4 / 15 : ℝ) ^ (((5 ^ (2 * r) - 1) / 8) / 2 + 1) +
        8 / (15 * (8 * (((5 ^ (2 * r) - 1) / 8 : ℕ) : ℝ) + 9)) ≤ η)
    (hnonexc :
      let N := (5 ^ (2 * r) - 1) / 8
      let k := N / 2
      let L := N / 5
      let Y := (bbpAccelShadowRat N k : ℝ) - (bbpPrimaryDir r : ℝ) / (5 : ℝ) ^ (2 * r)
      bbpPrimaryDir r ∉
        (Finset.range (5 ^ (2 * r))).filter
          (fun c : ℕ => ∀ i < L,
            Int.fract ((16 : ℝ) ^ i * (Y + (c : ℝ) / (5 : ℝ) ^ (2 * r))) ∉
              Set.Ioo (a + η) (b - η))) :
    let N := (5 ^ (2 * r) - 1) / 8
    let L := N / 5
    ∃ n, N ≤ n ∧ n < N + L ∧ bbpRecurrence (n + 1) ∈ Set.Ioo a b := by
  intro N L
  let k := N / 2
  let Y : ℝ := (bbpAccelShadowRat N k : ℝ) - (bbpPrimaryDir r : ℝ) / (5 : ℝ) ^ (2 * r)
  have herr' : (16 : ℝ) ^ L * (4 / 15 : ℝ) ^ (k + 1) + 8 / (15 * (8 * (N : ℝ) + 9)) ≤ η := herr
  have hmem_range : bbpPrimaryDir r ∈ Finset.range (5 ^ (2 * r)) :=
    Finset.mem_range.mpr (bbpPrimaryDir_lt r)
  have hnot_all :
      ¬ ∀ i < L,
          Int.fract ((16 : ℝ) ^ i * (Y + (bbpPrimaryDir r : ℝ) / (5 : ℝ) ^ (2 * r))) ∉
            Set.Ioo (a + η) (b - η) := by
    intro hall
    exact hnonexc (Finset.mem_filter.mpr ⟨hmem_range, hall⟩)
  push Not at hnot_all
  obtain ⟨i, hi_lt, hi_mem⟩ := hnot_all
  have hY_add : Y + (bbpPrimaryDir r : ℝ) / (5 : ℝ) ^ (2 * r) = (bbpAccelShadowRat N k : ℝ) :=
    sub_add_cancel _ _
  rw [hY_add] at hi_mem
  let n := N + i
  refine ⟨n, by omega, by omega, ?_⟩
  set y : ℝ := (16 : ℝ) ^ i * (bbpAccelShadowRat N k : ℝ)
  have hsh_err : |(16 : ℝ) ^ n * Real.pi - y| ≤ (16 : ℝ) ^ L * (4 / 15 : ℝ) ^ (k + 1) := by
    have h1 := abs_shifted_pi_sub_bbpAccelShadow_le N k i (by dsimp only [k]; omega)
    have hpow_le : (16 : ℝ) ^ i ≤ (16 : ℝ) ^ L :=
      pow_le_pow_right₀ (by norm_num) (le_of_lt hi_lt)
    exact le_trans h1 (mul_le_mul_of_nonneg_right hpow_le (by positivity))
  have htail_err :
      |(16 : ℝ) ^ n * Real.pi - bbpPartialSum n| ≤ 8 / (15 * (8 * (N : ℝ) + 9)) := by
    have hsplit : (16 : ℝ) ^ n * Real.pi - bbpPartialSum n = bbpTail n := by
      linarith [pow_mul_pi_eq_bbpPartialSum_add_bbpTail n]
    rw [hsplit]
    have htb := abs_bbpTail_le n
    have hN_le_n : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : N ≤ n)
    exact le_trans htb (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
  set δ : ℝ := bbpPartialSum n - y
  have hδ_le : |δ| ≤ η := by
    have htri :
        |δ| ≤ |(16 : ℝ) ^ n * Real.pi - y| + |(16 : ℝ) ^ n * Real.pi - bbpPartialSum n| := by
      have hrew : δ = ((16 : ℝ) ^ n * Real.pi - y) - ((16 : ℝ) ^ n * Real.pi - bbpPartialSum n) :=
        by dsimp only [δ]; ring
      rw [hrew]
      exact abs_sub _ _
    linarith [htri, hsh_err, htail_err, herr']
  have hδ_bounds := abs_le.mp hδ_le
  rcases hi_mem with ⟨hfy_lo, hfy_hi⟩
  have hdecomp : bbpPartialSum n = (Int.fract y + δ) + ((⌊y⌋ : ℤ) : ℝ) := by
    dsimp only [δ]
    linarith [Int.floor_add_fract y]
  rw [bbpRecurrence_succ_eq_fract_bbpPartialSum n, hdecomp, Int.fract_add_intCast,
    Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  exact ⟨by linarith, by linarith⟩

/-- **Cofinal non-exceptional direction sufficiency for universal visitation (`V`):**
if for every open subinterval `(a', b') ⊆ [0, 1]` and every threshold `r₀ : ℕ` there exists
`r ≥ r₀` such that `bbpPrimaryDir r` lies outside the `O_{(a', b')}(1)`-bounded exceptional
direction set of `Y_r = R_{N_r, k_r} - a_r / 5^(2r)`, then universal late
open-interval visitation (`V`) follows under that cofinal non-membership hypothesis. -/
theorem bbpRecurrence_hitsOpenIntervals_late_of_cofinal_nonExceptional
    (hnonexc : ∀ a' b' : ℝ, 0 ≤ a' → a' < b' → b' ≤ 1 → ∀ r₀ : ℕ, ∃ r ≥ r₀,
      let N := (5 ^ (2 * r) - 1) / 8
      let k := N / 2
      let L := N / 5
      let Y := (bbpAccelShadowRat N k : ℝ) - (bbpPrimaryDir r : ℝ) / (5 : ℝ) ^ (2 * r)
      bbpPrimaryDir r ∉
        (Finset.range (5 ^ (2 * r))).filter
          (fun c : ℕ => ∀ i < L,
            Int.fract ((16 : ℝ) ^ i * (Y + (c : ℝ) / (5 : ℝ) ^ (2 * r))) ∉
              Set.Ioo a' b')) :
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N₀ : ℕ, ∃ n ≥ N₀, bbpRecurrence (n + 1) ∈ Set.Ioo a b := by
  intro a b ha hab hb N₀
  let η : ℝ := (b - a) / 4
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt (32 / η)
  let N_min : ℕ := max N₀ (10 * (m₁ + 1))
  obtain ⟨r, hr_ge, hr_nonexc⟩ :=
    hnonexc (a + η) (b - η) (by dsimp only [η]; linarith) (by dsimp only [η]; linarith)
      (by dsimp only [η]; linarith) (N_min + 1)
  let N := (5 ^ (2 * r) - 1) / 8
  let k := N / 2
  let L := N / 5
  have h25_ge : 1 + 24 * r ≤ 5 ^ (2 * r) := twentyfive_pow_ge_anchor r
  have hr_le_N : r ≤ N := by dsimp only [N]; omega
  have hN_ge_min : N_min ≤ N := le_trans (by omega : N_min ≤ r) hr_le_N
  have hN_ge_N0 : N₀ ≤ N := le_trans (le_max_left _ _) hN_ge_min
  have hN_ge_10m : 10 * (m₁ + 1) ≤ N := le_trans (le_max_right _ _) hN_ge_min
  have hm1_gt : 32 / η < ((m₁ + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h32 : 32 < ((m₁ + 1 : ℕ) : ℝ) * η := (div_lt_iff₀ hη_pos).mp hm1_gt
  have hsh_half : (16 : ℝ) ^ L * (4 / 15 : ℝ) ^ (k + 1) ≤ η / 2 := by
    let q : ℕ := N / 10
    have hq_ge : m₁ + 1 ≤ q := by dsimp only [q]; omega
    have hL_le : L ≤ 2 * q + 1 := by dsimp only [L, q]; omega
    have hk_ge : 5 * q ≤ k := by dsimp only [k, q]; omega
    have hpow16 : (16 : ℝ) ^ L ≤ 16 * ((16 : ℝ) ^ 2) ^ q := by
      calc
        (16 : ℝ) ^ L ≤ (16 : ℝ) ^ (2 * q + 1) := pow_le_pow_right₀ (by norm_num) hL_le
        _ = 16 * ((16 : ℝ) ^ 2) ^ q := by rw [pow_succ', pow_mul]
    have hpow415 : (4 / 15 : ℝ) ^ (k + 1) ≤ ((4 / 15 : ℝ) ^ 5) ^ q := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hratio_half : (16 : ℝ) ^ 2 * (4 / 15 : ℝ) ^ 5 ≤ 1 / 2 := by norm_num
    have htwo_pow : ((m₁ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ q := by
      have hnat_lt : q < 2 ^ q := by
        induction q with
        | zero => norm_num
        | succ q ih => rw [pow_succ]; omega
      have hnat_le : m₁ + 1 ≤ 2 ^ q := le_trans hq_ge (le_of_lt hnat_lt)
      exact_mod_cast hnat_le
    have hinv_pow : (1 / 2 : ℝ) ^ q ≤ 1 / ((m₁ + 1 : ℕ) : ℝ) := by
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) htwo_pow
    calc
      (16 : ℝ) ^ L * (4 / 15 : ℝ) ^ (k + 1)
        ≤ (16 * ((16 : ℝ) ^ 2) ^ q) * (((4 / 15 : ℝ) ^ 5) ^ q) :=
          mul_le_mul hpow16 hpow415 (by positivity) (by positivity)
      _ = 16 * ((16 : ℝ) ^ 2 * (4 / 15 : ℝ) ^ 5) ^ q := by rw [mul_assoc, ← mul_pow]
      _ ≤ 16 * (1 / 2 : ℝ) ^ q :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio_half q) (by norm_num)
      _ ≤ 16 * (1 / ((m₁ + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_pow (by norm_num)
      _ ≤ η / 2 := by
          have hm_pos : (0 : ℝ) < ((m₁ + 1 : ℕ) : ℝ) := by positivity
          rw [mul_one_div, div_le_div_iff₀ hm_pos (by norm_num)]
          linarith
  have htail_half : 8 / (15 * (8 * (N : ℝ) + 9)) ≤ η / 2 := by
    have hN_ge_m : ((m₁ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      have : m₁ + 1 ≤ N := by omega
      exact_mod_cast this
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have herr_sum : (16 : ℝ) ^ L * (4 / 15 : ℝ) ^ (k + 1) + 8 / (15 * (8 * (N : ℝ) + 9)) ≤ η := by
    linarith [hsh_half, htail_half]
  obtain ⟨n, hn_ge, _, hn_mem⟩ :=
    bbpRecurrence_visit_of_bbpPrimaryDir_nonExceptional r ha hb herr_sum hr_nonexc
  exact ⟨n, le_trans hN_ge_N0 hn_ge, hn_mem⟩

/-- Rising-denominator Pochhammer product `∏_{j=0}^k (8 * (N - k + j) + ℓ)` appearing in the exact
order-`k` Euler–Beta step of `bbpAccelShadowRat`. -/
@[expose] def bbpPochhammerDen (N k ℓ : ℕ) : ℕ :=
  ∏ j ∈ Finset.range (k + 1), (8 * (N - k + j) + ℓ)

private lemma integral_pow_mul_one_sub_pow_eight (m k : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ m * (1 - x ^ 8) ^ k) =
      ((8 : ℝ) ^ k * (Nat.factorial k : ℝ)) /
        (∏ j ∈ Finset.range (k + 1), ((m + 1 + 8 * j : ℕ) : ℝ)) := by
  induction k generalizing m with
  | zero =>
    rw [show (0 + 1 : ℕ) = 1 from rfl, Finset.range_one, Finset.prod_singleton]
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, mul_zero, add_zero]
    have hmp : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    let F : ℝ → ℝ := fun x => x ^ (m + 1) / ((m + 1 : ℕ) : ℝ)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (x ^ m) x := by
      intro x _
      dsimp only [F]
      have hd := (hasDerivAt_pow (m + 1) x).div_const ((m + 1 : ℕ) : ℝ)
      have hsimp : ((m + 1 : ℕ) : ℝ) * x ^ m / ((m + 1 : ℕ) : ℝ) = x ^ m :=
        mul_div_cancel_left₀ _ hmp
      rwa [Nat.add_sub_cancel, hsimp] at hd
    have hint : IntervalIntegrable (fun x : ℝ => x ^ m) MeasureTheory.volume 0 1 :=
      (continuous_pow m).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    rw [one_pow, zero_pow (by omega : m + 1 ≠ 0), zero_div, sub_zero]
  | succ k ih =>
    have hmp : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    let F : ℝ → ℝ := fun x => (x ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * (1 - x ^ 8) ^ (k + 1)
    let c : ℝ := (8 * ((k + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ)
    let f1 : ℝ → ℝ := fun x => x ^ m * (1 - x ^ 8) ^ (k + 1)
    let f2 : ℝ → ℝ := fun x => x ^ (m + 8) * (1 - x ^ 8) ^ k
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f1 x - c * f2 x) x := by
      intro x _
      have hd1 : HasDerivAt (fun x : ℝ => x ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (x ^ m) x := by
        have hd := (hasDerivAt_pow (m + 1) x).div_const ((m + 1 : ℕ) : ℝ)
        have hsimp : ((m + 1 : ℕ) : ℝ) * x ^ m / ((m + 1 : ℕ) : ℝ) = x ^ m :=
          mul_div_cancel_left₀ _ hmp
        rwa [Nat.add_sub_cancel, hsimp] at hd
      have hd_pow8 : HasDerivAt (fun x : ℝ => x ^ 8) (8 * x ^ 7) x := by
        have h := hasDerivAt_pow 8 x
        norm_num at h
        exact h
      have hd_inner : HasDerivAt (fun x : ℝ => (1 : ℝ) - x ^ 8) (0 - 8 * x ^ 7) x :=
        HasDerivAt.sub (hasDerivAt_const x (1 : ℝ)) hd_pow8
      have hd2 := HasDerivAt.pow (n := k + 1) hd_inner
      have hdm := hd1.mul hd2
      change HasDerivAt F _ x at hdm
      convert hdm using 1
      dsimp only [f1, f2, c]
      simp only [Pi.pow_apply, Nat.add_sub_cancel]
      rw [show x ^ (m + 8) = x ^ (m + 1) * x ^ 7 by rw [← pow_add]]
      push_cast
      ring
    have hf1_int : IntervalIntegrable f1 MeasureTheory.volume 0 1 :=
      ((continuous_pow m).mul
        ((continuous_const.sub (continuous_pow 8)).pow (k + 1))).intervalIntegrable 0 1
    have hf2_int : IntervalIntegrable f2 MeasureTheory.volume 0 1 :=
      ((continuous_pow (m + 8)).mul
        ((continuous_const.sub (continuous_pow 8)).pow k)).intervalIntegrable 0 1
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf1_int.sub (hf2_int.const_mul c))
    have hF1 : F 1 = 0 := by
      dsimp only [F]
      rw [one_pow, one_pow, sub_self, zero_pow (by omega : k + 1 ≠ 0), mul_zero]
    have hF0 : F 0 = 0 := by
      dsimp only [F]
      rw [zero_pow (by omega : m + 1 ≠ 0), zero_div, zero_mul]
    rw [hF1, hF0, sub_self, intervalIntegral.integral_sub hf1_int (hf2_int.const_mul c),
      intervalIntegral.integral_const_mul] at hftc
    have heq_int : (∫ x in (0 : ℝ)..1, f1 x) = c * (∫ x in (0 : ℝ)..1, f2 x) :=
      sub_eq_zero.mp hftc
    change (∫ x in (0 : ℝ)..1, f1 x) = _
    rw [heq_int, ih (m + 8)]
    have hprod_shift :
        (∏ j ∈ Finset.range (k + 1 + 1), ((m + 1 + 8 * j : ℕ) : ℝ)) =
          ((m + 1 : ℕ) : ℝ) *
            (∏ j ∈ Finset.range (k + 1), ((m + 8 + 1 + 8 * j : ℕ) : ℝ)) := by
      rw [Finset.prod_range_succ', mul_comm]
      simp only [mul_zero, add_zero]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      congr 1
      omega
    have hprod_ne :
        (∏ j ∈ Finset.range (k + 1), ((m + 8 + 1 + 8 * j : ℕ) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => by positivity)
    rw [hprod_shift, Nat.factorial_succ, pow_succ (8 : ℝ) k]
    dsimp only [c]
    push_cast at hmp hprod_ne ⊢
    field_simp [hmp, hprod_ne]

/-- **Closed-form rational Euler–Beta Pochhammer step identity (`k < N`):** subtracting adjacent
accelerated BBP shadows `bbpAccelShadowRat N (k + 1) - bbpAccelShadowRat N k` evaluates in `ℚ` to a
four-term rising-denominator Pochhammer expression supported exclusively on `[N - k, N]`. -/
theorem bbpAccelShadowRat_succ_sub_eq_pochhammer (N k : ℕ) (hk : k < N) :
    bbpAccelShadowRat N (k + 1) - bbpAccelShadowRat N k =
      (-1 : ℚ) ^ k *
        (((16 : ℚ) ^ k * (8 : ℚ) ^ k * (Nat.factorial k : ℚ)) / (15 : ℚ) ^ (k + 1)) *
        (4 / (bbpPochhammerDen N k 1 : ℚ) -
          2 / (bbpPochhammerDen N k 4 : ℚ) -
          1 / (bbpPochhammerDen N k 5 : ℚ) -
          1 / (bbpPochhammerDen N k 6 : ℚ)) := by
  apply Rat.cast_injective (α := ℝ)
  push_cast
  rw [bbpAccelShadow_succ_sub_eq_integral N k hk]
  have hint_m (m : ℕ) :
      IntervalIntegrable (fun x : ℝ => x ^ m * (1 - x ^ 8) ^ k) MeasureTheory.volume 0 1 :=
    ((continuous_pow m).mul ((continuous_const.sub (continuous_pow 8)).pow k)).intervalIntegrable
      0 1
  have hexpand :
      (∫ x in (0 : ℝ)..1,
        x ^ (8 * (N - k)) * (1 - x ^ 8) ^ k * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5)) =
      4 * (∫ x in (0 : ℝ)..1, x ^ (8 * (N - k)) * (1 - x ^ 8) ^ k) -
        2 * (∫ x in (0 : ℝ)..1, x ^ (8 * (N - k) + 3) * (1 - x ^ 8) ^ k) -
        (∫ x in (0 : ℝ)..1, x ^ (8 * (N - k) + 4) * (1 - x ^ 8) ^ k) -
        (∫ x in (0 : ℝ)..1, x ^ (8 * (N - k) + 5) * (1 - x ^ 8) ^ k) := by
    have hpt :
        (fun x : ℝ => x ^ (8 * (N - k)) * (1 - x ^ 8) ^ k * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5)) =
        fun x : ℝ =>
          ((4 * (x ^ (8 * (N - k)) * (1 - x ^ 8) ^ k) -
              2 * (x ^ (8 * (N - k) + 3) * (1 - x ^ 8) ^ k)) -
            (x ^ (8 * (N - k) + 4) * (1 - x ^ 8) ^ k)) -
          (x ^ (8 * (N - k) + 5) * (1 - x ^ 8) ^ k) := by
      ext x
      simp only [pow_add]
      ring
    rw [hpt,
      intervalIntegral.integral_sub
        (((hint_m (8 * (N - k))).const_mul 4).sub ((hint_m (8 * (N - k) + 3)).const_mul 2) |>.sub
          (hint_m (8 * (N - k) + 4)))
        (hint_m (8 * (N - k) + 5)),
      intervalIntegral.integral_sub
        (((hint_m (8 * (N - k))).const_mul 4).sub ((hint_m (8 * (N - k) + 3)).const_mul 2))
        (hint_m (8 * (N - k) + 4)),
      intervalIntegral.integral_sub
        ((hint_m (8 * (N - k))).const_mul 4)
        ((hint_m (8 * (N - k) + 3)).const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hexpand,
    integral_pow_mul_one_sub_pow_eight (8 * (N - k)) k,
    integral_pow_mul_one_sub_pow_eight (8 * (N - k) + 3) k,
    integral_pow_mul_one_sub_pow_eight (8 * (N - k) + 4) k,
    integral_pow_mul_one_sub_pow_eight (8 * (N - k) + 5) k]
  have hp1 :
      ((bbpPochhammerDen N k 1 : ℕ) : ℝ) =
        ∏ j ∈ Finset.range (k + 1), ((8 * (N - k) + 1 + 8 * j : ℕ) : ℝ) := by
    unfold bbpPochhammerDen
    push_cast
    apply Finset.prod_congr rfl
    intro j _
    ring
  have hp4 :
      ((bbpPochhammerDen N k 4 : ℕ) : ℝ) =
        ∏ j ∈ Finset.range (k + 1), ((8 * (N - k) + 3 + 1 + 8 * j : ℕ) : ℝ) := by
    unfold bbpPochhammerDen
    push_cast
    apply Finset.prod_congr rfl
    intro j _
    ring
  have hp5 :
      ((bbpPochhammerDen N k 5 : ℕ) : ℝ) =
        ∏ j ∈ Finset.range (k + 1), ((8 * (N - k) + 4 + 1 + 8 * j : ℕ) : ℝ) := by
    unfold bbpPochhammerDen
    push_cast
    apply Finset.prod_congr rfl
    intro j _
    ring
  have hp6 :
      ((bbpPochhammerDen N k 6 : ℕ) : ℝ) =
        ∏ j ∈ Finset.range (k + 1), ((8 * (N - k) + 5 + 1 + 8 * j : ℕ) : ℝ) := by
    unfold bbpPochhammerDen
    push_cast
    apply Finset.prod_congr rfl
    intro j _
    ring
  change _ =
    (-1 : ℝ) ^ k * (((16 : ℝ) ^ k * (8 : ℝ) ^ k * (Nat.factorial k : ℝ)) / (15 : ℝ) ^ (k + 1)) *
      (4 / ((bbpPochhammerDen N k 1 : ℕ) : ℝ) -
        2 / ((bbpPochhammerDen N k 4 : ℕ) : ℝ) -
        1 / ((bbpPochhammerDen N k 5 : ℕ) : ℝ) -
        1 / ((bbpPochhammerDen N k 6 : ℕ) : ℝ))
  rw [hp1, hp4, hp5, hp6]
  ring

end PiDisjunctivity
