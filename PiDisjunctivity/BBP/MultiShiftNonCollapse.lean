/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import Mathlib.NumberTheory.Real.Irrational
public import PiDisjunctivity.BBP.Tail
public import PiDisjunctivity.BBP.WallCAvoidingModels

import Mathlib.Analysis.Real.Pi.Irrational
import PiDisjunctivity.AffineOrbit
import PiDisjunctivity.OrbitCriteria
import Mathlib.Tactic

/-!
# Multi-shift BBP prefix operators, `1 / 17` non-collapse, and Wall-C separation

For any finite integer weight vector `u : Fin d → ℤ` with base-16 polynomial evaluation
`M_u = ∑ j, u j * 16 ^ j`:

1. `bbpMultiShift_hitsOpenIntervals_late_iff` proves that whenever `M_u ≠ 0`, universal late
   open-interval visitation of `Int.fract (∑ j, u j * bbpPartialSum (n + j))` is unconditionally
   equivalent (`↔`) to the Step 5 visitation target `V` (`bbpRecurrence (n + 1) ∈ Set.Ioo a b`).
2. `irrational_cofinal_fract_mem_Ioo` proves a sufficient base-16 irrationality non-collapse
   bound: for every irrational `β` and every `δ < 1 / 17`, `Int.fract (16 ^ n * β)` visits
   `Set.Ioo δ (1 - δ)` arbitrarily late, while `rat_one_div_seventeen_fract_not_mem_Ioo` shows
   that `1 / 17` is the sharp uniform boundary across never-eventually-integral real orbits
   (witnessed by the rational two-cycle `β = 1 / 17`).
3. Importing `Mathlib.Analysis.Real.Pi.Irrational` (`irrational_pi`),
   `bbpMultiShiftPrefix_cofinal_mem_Ioo`, `pi_orbit_cofinal_mem_Ioo`, and
   `bbpRecurrence_cofinal_mem_Ioo` prove unconditional cofinal visits of `bbpRecurrence (n + 1)`
   and every `M_u ≠ 0` multi-shift BBP prefix combination to `Set.Ioo δ (1 - δ)` for all
   `δ < 1 / 17`, whereas `nullBBPFour_shift1_not_mem_Ioo` (`u = (-1, 1)`, `M_u = 15`) and
   `wallCF_shift3_not_mem_Ioo` (`u = (-1, 0, 0, 1)`, `M_u = 4095`) annihilate Null-BBP `4 C(n)`
   and monotone Wall-C `F(n)` outside `Set.Ioo (1 / 18) (17 / 18)`.

This module makes no claim of universal visitation `V` on arbitrary subintervals of `[0, 1]`.
-/

public section

namespace PiDisjunctivity

/-- Base-16 polynomial multiplier `M_u = ∑ j : Fin d, u j * 16 ^ j.val` of a multi-shift weight
vector `u : Fin d → ℤ`. -/
@[expose] def bbpMultiShiftMultiplier (d : ℕ) (u : Fin d → ℤ) : ℤ :=
  ∑ j : Fin d, u j * (16 : ℤ) ^ j.val

/-- Multi-shift linear combination `∑ j : Fin d, u j * bbpPartialSum (n + j.val)` of inclusive
BBP prefixes. -/
@[expose] noncomputable def bbpMultiShiftPrefix (d : ℕ) (u : Fin d → ℤ) (n : ℕ) : ℝ :=
  ∑ j : Fin d, (u j : ℝ) * bbpPartialSum (n + j.val)

/-- Corresponding multi-shift BBP tail `∑ j : Fin d, u j * bbpTail (n + j.val)`. -/
@[expose] noncomputable def bbpMultiShiftTail (d : ℕ) (u : Fin d → ℤ) (n : ℕ) : ℝ :=
  ∑ j : Fin d, (u j : ℝ) * bbpTail (n + j.val)

/-- Exact BBP prefix-plus-tail decomposition of `16 ^ n * (M_u * Real.pi)`. -/
theorem bbpMultiShift_split (d : ℕ) (u : Fin d → ℤ) (n : ℕ) :
    (16 : ℝ) ^ n * ((bbpMultiShiftMultiplier d u : ℝ) * Real.pi) =
      bbpMultiShiftPrefix d u n + bbpMultiShiftTail d u n := by
  unfold bbpMultiShiftMultiplier bbpMultiShiftPrefix bbpMultiShiftTail
  push_cast
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hpi := pow_mul_pi_eq_bbpPartialSum_add_bbpTail (n + j.val)
  calc
    (16 : ℝ) ^ n * ((u j : ℝ) * (16 : ℝ) ^ j.val * Real.pi) =
        (u j : ℝ) * ((16 : ℝ) ^ (n + j.val) * Real.pi) := by
      rw [pow_add]
      ring
    _ = (u j : ℝ) * bbpPartialSum (n + j.val) + (u j : ℝ) * bbpTail (n + j.val) := by
      rw [hpi]
      ring

/-- Every finite multi-shift BBP tail tends to `0` as `n → ∞`. -/
theorem tendsto_bbpMultiShiftTail (d : ℕ) (u : Fin d → ℤ) :
    Filter.Tendsto (bbpMultiShiftTail d u) Filter.atTop (nhds 0) := by
  unfold bbpMultiShiftTail
  have hsum : ∀ s : Finset (Fin d),
      Filter.Tendsto (fun n : ℕ => ∑ j ∈ s, (u j : ℝ) * bbpTail (n + j.val))
        Filter.atTop (nhds 0) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s _ ih =>
      simp_rw [Finset.sum_cons]
      have hshift : Filter.Tendsto (fun n : ℕ => bbpTail (n + j.val)) Filter.atTop (nhds 0) :=
        tendsto_bbpTail.comp (Filter.tendsto_add_atTop_nat j.val)
      simpa only [mul_zero, add_zero] using (hshift.const_mul (u j : ℝ)).add ih
  exact hsum Finset.univ

/-- Whenever `bbpMultiShiftMultiplier d u ≠ 0`, universal late open-interval visitation of
`Int.fract (bbpMultiShiftPrefix d u n)` is unconditionally equivalent (`↔`) to `V`. -/
theorem bbpMultiShift_hitsOpenIntervals_late_iff (d : ℕ) (u : Fin d → ℤ)
    (hM : bbpMultiShiftMultiplier d u ≠ 0) :
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, Int.fract (bbpMultiShiftPrefix d u n) ∈ Set.Ioo a b) ↔
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, bbpRecurrence (n + 1) ∈ Set.Ioo a b) := by
  have h1 := (hitsOpenIntervals_late_fract_add_iff_of_tendsto_zero
    (bbpMultiShiftPrefix d u) (bbpMultiShiftTail d u) (tendsto_bbpMultiShiftTail d u)).symm
  simp_rw [← bbpMultiShift_split d u] at h1
  have hM_rat : ((bbpMultiShiftMultiplier d u : ℚ)) ≠ 0 := by exact_mod_cast hM
  have h2 := AffineOrbit.hitsOpenIntervals_late_rat_affine_iff Real.pi
    (bbpMultiShiftMultiplier d u : ℚ) 0 hM_rat
  simp only [Rat.cast_intCast, Rat.cast_zero, add_zero] at h2
  have h3 := hitsOpenIntervals_late_fract_add_iff_of_tendsto_zero
    bbpPartialSum bbpTail tendsto_bbpTail
  simp_rw [← pow_mul_pi_eq_bbpPartialSum_add_bbpTail] at h3
  have hrec : (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, Int.fract (bbpPartialSum n) ∈ Set.Ioo a b) ↔
      (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        ∀ N : ℕ, ∃ n ≥ N, bbpRecurrence (n + 1) ∈ Set.Ioo a b) := by
    simp_rw [bbpRecurrence_succ_eq_fract_bbpPartialSum]
  exact h1.trans (h2.trans (h3.trans hrec))

/-- Sufficient base-16 irrationality non-collapse bound: for every irrational `β` and every
`δ < 1 / 17`, `Int.fract (16 ^ n * β)` visits `Set.Ioo δ (1 - δ)` arbitrarily late. -/
theorem irrational_cofinal_fract_mem_Ioo (β : ℝ) (hβ : Irrational β)
    (δ : ℝ) (hδ : δ < 1 / 17) (N : ℕ) :
    ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * β) ∈ Set.Ioo δ (1 - δ) := by
  let η : ℝ := max δ 0
  have hη_nonneg : 0 ≤ η := le_max_right δ 0
  have hη_lt : η < 1 / 17 := max_lt hδ (by norm_num)
  have hsub_Ioo : Set.Ioo η (1 - η) ⊆ Set.Ioo δ (1 - δ) := by
    intro y hy
    have hle : δ ≤ η := le_max_left δ 0
    exact ⟨lt_of_le_of_lt hle hy.1, lt_of_lt_of_le hy.2 (by linarith)⟩
  by_contra hnot
  have hall : ∀ k : ℕ, Int.fract ((16 : ℝ) ^ (N + k) * β) ∉ Set.Ioo η (1 - η) := by
    intro k hk
    exact hnot ⟨N + k, Nat.le_add_right N k, hsub_Ioo hk⟩
  have h0_out := hall 0
  rw [Nat.add_zero] at h0_out
  let x0 : ℝ := (16 : ℝ) ^ N * β
  have hx0_cases : Int.fract x0 ≤ η ∨ 1 - η ≤ Int.fract x0 := by
    by_contra hneither
    push Not at hneither
    exact h0_out ⟨hneither.1, hneither.2⟩
  obtain ⟨z0, e0, hx0_eq, he0_le⟩ :
      ∃ (z0 : ℤ) (e0 : ℝ), x0 = (z0 : ℝ) + e0 ∧ |e0| ≤ η := by
    rcases hx0_cases with hlo | hhi
    · refine ⟨⌊x0⌋, Int.fract x0, (Int.floor_add_fract x0).symm, ?_⟩
      rw [abs_of_nonneg (Int.fract_nonneg x0)]
      exact hlo
    · refine ⟨⌊x0⌋ + 1, Int.fract x0 - 1, ?_, ?_⟩
      · have hf := Int.floor_add_fract x0
        push_cast
        linarith
      · have hlt1 := Int.fract_lt_one x0
        rw [abs_of_neg (by linarith)]
        linarith
  have he0_ne : e0 ≠ 0 := by
    intro he0
    rw [he0, add_zero] at hx0_eq
    apply hβ
    refine ⟨(z0 : ℚ) / (16 : ℚ) ^ N, ?_⟩
    have h16N : ((16 : ℝ) ^ N) ≠ 0 := by positivity
    push_cast
    apply (div_eq_iff h16N).mpr
    dsimp [x0] at hx0_eq
    linarith
  have he0_pos : 0 < |e0| := abs_pos.mpr he0_ne
  have hex_k : ∃ k : ℕ, η < (16 : ℝ) ^ k * |e0| := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (η / |e0|) (by norm_num : (1 : ℝ) < 16)
    exact ⟨k, (div_lt_iff₀ he0_pos).mp hk⟩
  classical
  let k := Nat.find hex_k
  have hk_gt : η < (16 : ℝ) ^ k * |e0| := Nat.find_spec hex_k
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    rw [hk0, pow_zero, one_mul] at hk_gt
    linarith
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne0
  change k = m + 1 at hm_eq
  rw [hm_eq] at hk_gt
  have hm_le : (16 : ℝ) ^ m * |e0| ≤ η := by
    by_contra hgt
    push Not at hgt
    exact Nat.find_min hex_k (by dsimp [k] at hm_eq; omega) hgt
  have h16e_upper : (16 : ℝ) ^ (m + 1) * |e0| < 1 - η := by
    rw [pow_succ']
    linarith
  have hscaled : (16 : ℝ) ^ (N + (m + 1)) * β =
      (((16 : ℤ) ^ (m + 1) * z0 : ℤ) : ℝ) + (16 : ℝ) ^ (m + 1) * e0 := by
    have hsplit : (16 : ℝ) ^ (N + (m + 1)) * β = (16 : ℝ) ^ (m + 1) * x0 := by
      dsimp [x0]
      rw [pow_add]
      ring
    rw [hsplit, hx0_eq]
    push_cast
    ring
  apply hall (m + 1)
  rcases lt_or_gt_of_ne he0_ne with hneg | hpos
  · have habs : |e0| = -e0 := abs_of_neg hneg
    rw [habs] at hk_gt h16e_upper
    have hfr : Int.fract ((16 : ℝ) ^ (N + (m + 1)) * β) =
        1 + (16 : ℝ) ^ (m + 1) * e0 := by
      rw [hscaled]
      apply Int.fract_eq_iff.mpr
      refine ⟨by linarith, by linarith, (16 : ℤ) ^ (m + 1) * z0 - 1, ?_⟩
      push_cast
      ring
    rw [hfr]
    exact ⟨by linarith, by linarith⟩
  · have habs : |e0| = e0 := abs_of_pos hpos
    rw [habs] at hk_gt h16e_upper
    have hfr : Int.fract ((16 : ℝ) ^ (N + (m + 1)) * β) = (16 : ℝ) ^ (m + 1) * e0 := by
      rw [hscaled]
      apply Int.fract_eq_iff.mpr
      refine ⟨by linarith, by linarith, (16 : ℤ) ^ (m + 1) * z0, ?_⟩
      push_cast
      ring
    rw [hfr]
    exact ⟨hk_gt, h16e_upper⟩

/-- Rational two-cycle endpoint witness for `1 / 17` across never-eventually-integral real orbits:
`1 / 17` never enters `Set.Ioo (1 / 17) (16 / 17)`. -/
theorem rat_one_div_seventeen_fract_not_mem_Ioo (n : ℕ) :
    Int.fract ((16 : ℝ) ^ n * (1 / 17 : ℝ)) ∉ Set.Ioo (1 / 17 : ℝ) (16 / 17) := by
  have hcases : Int.fract ((16 : ℝ) ^ n * (1 / 17 : ℝ)) = 1 / 17 ∨
      Int.fract ((16 : ℝ) ^ n * (1 / 17 : ℝ)) = 16 / 17 := by
    induction n with
    | zero =>
      left
      rw [pow_zero, one_mul]
      exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    | succ n ih =>
      have hstep : Int.fract ((16 : ℝ) ^ (n + 1) * (1 / 17 : ℝ)) =
          Int.fract (16 * Int.fract ((16 : ℝ) ^ n * (1 / 17 : ℝ))) := by
        let y := (16 : ℝ) ^ n * (1 / 17 : ℝ)
        have hy : (16 : ℝ) ^ (n + 1) * (1 / 17 : ℝ) =
            16 * Int.fract y + (((16 : ℤ) * ⌊y⌋ : ℤ) : ℝ) := by
          have hf := Int.floor_add_fract y
          dsimp [y] at hf ⊢
          rw [pow_succ']
          push_cast
          linarith
        rw [hy, Int.fract_add_intCast]
      rw [hstep]
      rcases ih with h1 | h16
      · right
        rw [h1]
        have hval : (16 : ℝ) * (1 / 17) = 16 / 17 := by norm_num
        rw [hval]
        exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
      · left
        rw [h16]
        have h256 : (16 : ℝ) * (16 / 17) = (1 / 17 : ℝ) + ((15 : ℤ) : ℝ) := by norm_num
        rw [h256, Int.fract_add_intCast]
        exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  rcases hcases with h1 | h16 <;> intro hmem <;> linarith [hmem.1, hmem.2]

/-- Every nonzero multi-shift BBP prefix combination visits `Set.Ioo δ (1 - δ)` arbitrarily late
for every `δ < 1 / 17`. -/
theorem bbpMultiShiftPrefix_cofinal_mem_Ioo (d : ℕ) (u : Fin d → ℤ)
    (hM : bbpMultiShiftMultiplier d u ≠ 0) (δ : ℝ) (hδ : δ < 1 / 17) (N : ℕ) :
    ∃ n ≥ N, Int.fract (bbpMultiShiftPrefix d u n) ∈ Set.Ioo δ (1 - δ) := by
  let δ' : ℝ := max δ 0
  have hδ'_nonneg : 0 ≤ δ' := le_max_right δ 0
  have hδ'_lt : δ' < 1 / 17 := max_lt hδ (by norm_num)
  have hδ_le : δ ≤ δ' := le_max_left δ 0
  let ε : ℝ := (1 / 17 - δ') / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hδε_lt : δ' + ε < 1 / 17 := by dsimp [ε]; linarith
  have hirr : Irrational ((bbpMultiShiftMultiplier d u : ℝ) * Real.pi) := by
    have hq : ((bbpMultiShiftMultiplier d u : ℚ)) ≠ 0 := by exact_mod_cast hM
    simpa only [Rat.cast_intCast] using irrational_pi.ratCast_mul hq
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_bbpMultiShiftTail d u) ε hε_pos
  obtain ⟨n, hn_ge, hmem⟩ := irrational_cofinal_fract_mem_Ioo
    ((bbpMultiShiftMultiplier d u : ℝ) * Real.pi) hirr (δ' + ε) hδε_lt (max N N₁)
  have htail_lt : |bbpMultiShiftTail d u n| < ε := by
    simpa only [Real.dist_eq, sub_zero] using hN₁ n ((le_max_right N N₁).trans hn_ge)
  have htail_bounds := abs_lt.mp htail_lt
  let x := (16 : ℝ) ^ n * ((bbpMultiShiftMultiplier d u : ℝ) * Real.pi)
  have hf_lo : δ' + ε < Int.fract x := hmem.1
  have hf_hi : Int.fract x < 1 - (δ' + ε) := hmem.2
  have hsum_lo : δ' < Int.fract x - bbpMultiShiftTail d u n := by linarith [htail_bounds.2]
  have hsum_hi : Int.fract x - bbpMultiShiftTail d u n < 1 - δ' := by linarith [htail_bounds.1]
  have hfr_eq : Int.fract (bbpMultiShiftPrefix d u n) =
      Int.fract x - bbpMultiShiftTail d u n := by
    have hpref : bbpMultiShiftPrefix d u n =
        (⌊x⌋ : ℝ) + (Int.fract x - bbpMultiShiftTail d u n) := by
      have hsp := bbpMultiShift_split d u n
      have hfl := Int.floor_add_fract x
      dsimp [x] at hfl ⊢
      linarith
    rw [hpref]
    apply Int.fract_eq_iff.mpr
    refine ⟨by linarith, by linarith, ⌊x⌋, ?_⟩
    ring
  refine ⟨n, (le_max_left N N₁).trans hn_ge, ?_⟩
  rw [hfr_eq]
  exact ⟨lt_of_le_of_lt hδ_le hsum_lo, lt_of_lt_of_le hsum_hi (by linarith)⟩

/-- Unconditional cofinal visits of `Real.pi`'s hexadecimal orbit to `Set.Ioo δ (1 - δ)` for
every `δ < 1 / 17`. -/
theorem pi_orbit_cofinal_mem_Ioo (δ : ℝ) (hδ : δ < 1 / 17) (N : ℕ) :
    ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo δ (1 - δ) :=
  irrational_cofinal_fract_mem_Ioo Real.pi irrational_pi δ hδ N

/-- Unconditional cofinal visits of the fixed BBP recurrence `bbpRecurrence (n + 1)` to
`Set.Ioo δ (1 - δ)` for every `δ < 1 / 17`. -/
theorem bbpRecurrence_cofinal_mem_Ioo (δ : ℝ) (hδ : δ < 1 / 17) (N : ℕ) :
    ∃ n ≥ N, bbpRecurrence (n + 1) ∈ Set.Ioo δ (1 - δ) := by
  let u : Fin 1 → ℤ := fun _ => 1
  have hM : bbpMultiShiftMultiplier 1 u ≠ 0 := by
    unfold bbpMultiShiftMultiplier
    simp [u]
  obtain ⟨n, hn, hmem⟩ := bbpMultiShiftPrefix_cofinal_mem_Ioo 1 u hM δ hδ N
  have hpref : bbpMultiShiftPrefix 1 u n = bbpPartialSum n := by
    unfold bbpMultiShiftPrefix
    simp [u]
  rw [hpref, ← bbpRecurrence_succ_eq_fract_bbpPartialSum] at hmem
  exact ⟨n, hn, hmem⟩

private theorem fract_intCast_add_not_mem_Ioo (z : ℤ) (r : ℝ) (hr : |r| ≤ 1 / 18) :
    Int.fract ((z : ℝ) + r) ∉ Set.Ioo (1 / 18 : ℝ) (17 / 18) := by
  have hr' := abs_le.mp hr
  rcases le_or_gt 0 r with hnonneg | hneg
  · have hfr : Int.fract ((z : ℝ) + r) = r := by
      rw [add_comm, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨hnonneg, by linarith⟩
    rw [hfr]
    intro hmem
    linarith [hmem.1]
  · have hfr : Int.fract ((z : ℝ) + r) = 1 + r := by
      have heq : (z : ℝ) + r = (1 + r) + (((z - 1 : ℤ) : ℝ)) := by push_cast; ring
      rw [heq, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfr]
    intro hmem
    linarith [hmem.2]

/-- Null-BBP shift-1 annihilation (`u = (-1, 1)`, `M_u = 15 ≠ 0`): `S_{n+1}^(4C) - S_n^(4C)` never
visits `Set.Ioo (1 / 18) (17 / 18)` for any `n ≥ 1`. -/
theorem nullBBPFour_shift1_not_mem_Ioo (n : ℕ) (hn : 1 ≤ n) :
    Int.fract ((nullBBPFourPartialSumRat (n + 1) : ℝ) - (nullBBPFourPartialSumRat n : ℝ)) ∉
      Set.Ioo (1 / 18 : ℝ) (17 / 18) := by
  have h1 := nullBBPFourPartialSum_pos_and_lt n
  have h2 := nullBBPFourPartialSum_pos_and_lt (n + 1)
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hub1 : (nullBBPFourPartialSumRat n : ℝ) < 1 / 18 := by
    apply h1.2.trans
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hub2 : (nullBBPFourPartialSumRat (n + 1) : ℝ) < 1 / 18 := by
    apply h2.2.trans
    have hn1R : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have habs :
      |(nullBBPFourPartialSumRat (n + 1) : ℝ) - (nullBBPFourPartialSumRat n : ℝ)| ≤ 1 / 18 :=
    abs_le.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1.1, h2.1]⟩
  simpa only [Int.cast_zero, zero_add] using
    fract_intCast_add_not_mem_Ioo 0
      ((nullBBPFourPartialSumRat (n + 1) : ℝ) - (nullBBPFourPartialSumRat n : ℝ)) habs

private theorem wallCF_error_abs_le (m : ℕ) (hm : 15 ≤ m) :
    |(wallCBaseTRat (m + 1) : ℝ) / 2 - (nullBBPFourRat (m + 1) : ℝ) / 8 -
      (15 / 8 : ℝ) * (nullBBPFourPartialSumRat m : ℝ)| ≤ 1 / 36 := by
  have hmR : (15 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1R : (16 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 16 ≤ m + 1)
  have ht_pos : 0 < (wallCBaseTRat (m + 1) : ℝ) / 2 := by
    unfold wallCBaseTRat
    push_cast
    positivity
  have ht_le : (wallCBaseTRat (m + 1) : ℝ) / 2 ≤ 1 / 1000 := by
    unfold wallCBaseTRat
    push_cast
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hterm_le (c r : ℝ) (hc : 0 ≤ c) (hr : 1 ≤ r) :
      |c / (8 * ((m : ℝ) + 1) + r)| ≤ c / 129 := by
    have hd : (129 : ℝ) ≤ 8 * ((m : ℝ) + 1) + r := by linarith
    rw [abs_of_nonneg (div_nonneg hc (by linarith))]
    exact div_le_div_of_nonneg_left hc (by norm_num) hd
  have h4c_le : |(nullBBPFourRat (m + 1) : ℝ)| ≤ 33 / (2 * 129) := by
    unfold nullBBPFourRat
    push_cast
    have b1 := hterm_le 4 1 (by norm_num) (by norm_num)
    have b2 := hterm_le 4 2 (by norm_num) (by norm_num)
    have b3 := hterm_le 2 3 (by norm_num) (by norm_num)
    have b4 := hterm_le 4 4 (by norm_num) (by norm_num)
    have b5 := hterm_le 1 5 (by norm_num) (by norm_num)
    have b6 := hterm_le 1 6 (by norm_num) (by norm_num)
    have b7 : |1 / (2 * (8 * ((m : ℝ) + 1) + 7))| ≤ (1 / 2) / 129 := by
      have hd : (2 * 129 : ℝ) ≤ 2 * (8 * ((m : ℝ) + 1) + 7) := by linarith
      rw [abs_of_nonneg (div_nonneg (by norm_num) (by linarith))]
      have hhalf : (1 / 2 : ℝ) / 129 = 1 / (2 * 129) := by norm_num
      rw [hhalf]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd
    have b1' := abs_le.mp b1
    have b2' := abs_le.mp b2
    have b3' := abs_le.mp b3
    have b4' := abs_le.mp b4
    have b5' := abs_le.mp b5
    have b6' := abs_le.mp b6
    have b7' := abs_le.mp b7
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hS_bounds := nullBBPFourPartialSum_pos_and_lt m
  have hS_le : (nullBBPFourPartialSumRat m : ℝ) ≤ 1 / (2 * 129) := by
    apply hS_bounds.2.le.trans
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h4c_bounds := abs_le.mp h4c_le
  exact abs_le.mpr ⟨by linarith [hS_bounds.1], by linarith [hS_bounds.1]⟩

/-- Monotone Wall-C shift-3 annihilation (`u = (-1, 0, 0, 1)`, `M_u = 4095 ≠ 0`):
`S_{n+3}^(F) - S_n^(F)` never visits `Set.Ioo (1 / 18) (17 / 18)` for any `n ≥ 15`. -/
theorem wallCF_shift3_not_mem_Ioo (n : ℕ) (hn : 15 ≤ n) :
    Int.fract ((wallCFPartialSumRat (n + 3) : ℝ) - (wallCFPartialSumRat n : ℝ)) ∉
      Set.Ioo (1 / 18 : ℝ) (17 / 18) := by
  let E (m : ℕ) : ℝ := (wallCBaseTRat (m + 1) : ℝ) / 2 -
    (nullBBPFourRat (m + 1) : ℝ) / 8 - (15 / 8 : ℝ) * (nullBBPFourPartialSumRat m : ℝ)
  have hform (m : ℕ) :
      (wallCFPartialSumRat m : ℝ) = (16 : ℝ) ^ (m + 1) * (2 / 21) - E m := by
    have h2 := congrArg (Rat.cast (K := ℝ)) (two_mul_wallCFPartialSumRat m)
    push_cast at h2
    dsimp [E]
    linarith
  have hdiff : (wallCFPartialSumRat (n + 3) : ℝ) - (wallCFPartialSumRat n : ℝ) =
      (((16 : ℤ) ^ (n + 1) * 390 : ℤ) : ℝ) + (E n - E (n + 3)) := by
    rw [hform (n + 3), hform n]
    have hpow : (16 : ℝ) ^ (n + 3 + 1) = (16 : ℝ) ^ (n + 1) * 4096 := by
      rw [show n + 3 + 1 = (n + 1) + 3 by omega, pow_add]
      norm_num
    rw [hpow]
    push_cast
    ring
  have hEn := abs_le.mp (wallCF_error_abs_le n hn)
  have hEn3 := abs_le.mp (wallCF_error_abs_le (n + 3) (by omega))
  have herr : |E n - E (n + 3)| ≤ 1 / 18 := by
    dsimp only [E]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hdiff]
  exact fract_intCast_add_not_mem_Ioo ((16 : ℤ) ^ (n + 1) * 390) (E n - E (n + 3)) herr

end PiDisjunctivity
