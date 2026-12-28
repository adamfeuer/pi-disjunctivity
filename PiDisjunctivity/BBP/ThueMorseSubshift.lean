/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.BBP.ThueMorseThreshold

import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-!
# Minimal Thue–Morse subshift dynamics, one-sided thresholds, and depth-one supercritical criteria

This module formalizes the minimal Thue–Morse subshift, one-sided thresholds, and depth-`k = 1`
supercritical `271 / 4352` rational BBP-prefix criteria, explicitly distinct from universal
visitation `V` and with zero `WeylDifferencing` or `Stoneham` dependencies) continuation of
`PiDisjunctivity/BBP/ThueMorseThreshold.lean`:

1. **Minimal Thue–Morse subshift `Ω_TM` (`isInTMSubshift`, `tmHexVal`):**
   Every binary word `w` whose finite factors all occur in `thueMorseBit` is strictly aperiodic
   (via a finite `9 P`-factor non-periodicity bound on `thueMorseBit`), maps injectively under
   `tmHexVal w = ∑' j, (15 * w_j) / 16 ^ (j + 1)` to an irrational real `tmHexVal w`
   (`irrational_tmHexVal_of_isInTMSubshift`), and has hexadecimal orbit permanently avoiding
   `Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)` (`tmHexVal_orbit_not_mem_Ioo`).
2. **Balanced `{0, F}` pair-alternation, `≤ 2` run bound, lacunary separation, and necessary
   `Ω_TM` `ω`-limit consequences (`irrational_critical_avoidance_pair_alternation_and_occupancy`,
   `lacunaryHexZeroFConst_avoid_one_sixteenth_and_visit_thueMorse`,
   `irrational_critical_avoidance_omega_limit_tmSubshift`):**
   Eventual critical avoidance by an irrational `x` forces aligned `{0, F}` opposite-half pairs,
   run lengths at most `2` (every `3` consecutive late steps visit both `(0, τ_TM]` and
   `[1 - τ_TM, 1)`), exact `L` / `L` occupancy across `[M₁, M₁ + 2 L)`, eventual membership of all
   finite `< 1 / 16` threshold blocks in the Thue–Morse factor language, and cofinal clustering at
   `tmHexVal w` for every `w ∈ Ω_TM`. In contrast, `lacunaryHexZeroFConst`
   (`15 ∑_{r ≥ 1} 16 ^ (-r ^ 2)`) permanently avoids `Set.Ioo (1 / 16) (15 / 16)` while visiting
   `Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)` cofinally.
3. **Sharp one-sided asymmetric thresholds (`irrational_cofinal_fract_mem_Ioo_left_thueMorse`,
   `irrational_cofinal_fract_mem_Ioo_right_thueMorse`,
   `pi_orbit_and_bbpRecurrence_cofinal_asymmetric_thueMorse`):**
   Neither endpoint of `(τ_TM, 1 - τ_TM)` can be relaxed unilaterally: every irrational `β` visits
   `Set.Ioo a (1 - τ_TM)` cofinally for all `a < τ_TM` and `Set.Ioo τ_TM b` cofinally for all
   `b > 1 - τ_TM`, transferring unconditionally to `Real.pi` on both sides and (via `0 ≤ bbpTail n`)
   to `bbpRecurrence (n + 1)` on `Set.Ioo a (1 - τ_TM)`.
4. **Supercritical `271 / 4352` depth-one circle-norm dichotomy & parity-free zero-`ε` BBP
   criteria (`bbpPartialSumRat_succ_add_self`,
   `irrational_avoid_supercritical_seventeen_norm_dichotomy`,
   `irrational_critical_avoidance_parity_norm_split`,
   `bbp_supercritical_mem_Ioo_of_two_parity_ge_15_div_256`,
   `bbp_supercritical_mem_Ioo_of_parity_free_gap_or_upper_wall`):**
   For every irrational `x` and every `τ' < 271 / 4352` (covering `τ_TM` and supercritical
   `τ' ∈ (τ_TM, 271 / 4352)`), eventual avoidance of `Set.Ioo τ' (1 - τ')` excludes
   `realCircleNorm (17 * 16 ^ s * x)` from the macroscopic forbidden gap
   `(17 * τ' - 1, 17 * (1 - 16 * τ')) ⊃ [15 / 256, 1 / 16]` and bounds it above by
   `17 * τ' / 16 < 271 / 4096`. Consequently, either zero-`ε` two-parity exceedance `≥ 15 / 256`
   or **parity-free** cofinal hits of
   `ratCircleNorm (17 * bbpPartialSumRat s + bbpCoeffRat (s + 1))`
   in `[15 / 256, 1 / 16]` or `[271 / 4096, 1 / 2]` upgrades both `Real.pi` and
   `bbpRecurrence (n + 1)` to cofinal visits in `Set.Ioo δ (1 - δ)` for **every** `δ < 271 / 4352`.

`V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain open.
-/

public section

namespace PiDisjunctivity

/-! ## Internal word combinatorics and `{0, F}` valuation helpers -/

private def wordShift (k : ℕ) (w : ℕ → ℕ) : ℕ → ℕ :=
  fun j => w (k + j)

private def wordComp (w : ℕ → ℕ) : ℕ → ℕ :=
  fun j => 1 - w j

private def wordMu (w : ℕ → ℕ) : ℕ → ℕ :=
  fun j => if j % 2 = 0 then w (j / 2) else 1 - w (j / 2)

private def IsBinWord (w : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, w j ≤ 1

private def IsAperiodicWord (w : ℕ → ℕ) : Prop :=
  ¬ ∃ K P : ℕ, 0 < P ∧ ∀ j ≥ K, w (j + P) = w j

private def wordLexLe (u v : ℕ → ℕ) : Prop :=
  (∀ j : ℕ, u j = v j) ∨ ∃ m : ℕ, (∀ j < m, u j = v j) ∧ u m < v m

private def SatisfiesTMLexBound (w : ℕ → ℕ) : Prop :=
  ∀ k : ℕ,
    (w k = 0 → wordLexLe (wordShift k w) thueMorseBit) ∧
      (w k = 1 → wordLexLe (wordComp (wordShift k w)) thueMorseBit)

private noncomputable def wordHexTerm (w : ℕ → ℕ) (j : ℕ) : ℝ :=
  (15 * (w j : ℝ)) / (16 : ℝ) ^ (j + 1)

/-- Predicate `w ∈ Ω_TM` defining the minimal Thue–Morse subshift: `w` is a `{0, 1}`-valued word
whose every finite factor occurs in `thueMorseBit`. -/
@[expose] def isInTMSubshift (w : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, w n ≤ 1) ∧ ∀ L : ℕ, ∃ p : ℕ, ∀ i < L, w i = thueMorseBit (p + i)

/-- Hexadecimal `{0, F}` valuation `H(w) = ∑' j, (15 * w_j) / 16 ^ (j + 1)` of a word `w`. -/
@[expose] noncomputable def tmHexVal (w : ℕ → ℕ) : ℝ :=
  ∑' j : ℕ, (15 * (w j : ℝ)) / (16 : ℝ) ^ (j + 1)

/-- Lacunary `{0, F}` hexadecimal constant `15 ∑_{r ≥ 1} 16 ^ (-r ^ 2)` whose post-radix hex digits
are `F` at positive squares `1, 4, 9, ...` and `0` elsewhere. -/
@[expose] noncomputable def lacunaryHexZeroFConst : ℝ :=
  ∑' r : ℕ, (15 : ℝ) / (16 : ℝ) ^ ((r + 1) ^ 2)

private lemma tmHexVal_eq_tsum_wordHexTerm (w : ℕ → ℕ) :
    tmHexVal w = ∑' j : ℕ, wordHexTerm w j := rfl

private lemma isBinWord_thueMorseBit : IsBinWord thueMorseBit :=
  thueMorseBit_le_one

private lemma isBinWord_shift {w : ℕ → ℕ} (hw : IsBinWord w) (k : ℕ) :
    IsBinWord (wordShift k w) :=
  fun j => hw (k + j)

private lemma isBinWord_comp (w : ℕ → ℕ) : IsBinWord (wordComp w) := by
  intro j
  unfold wordComp
  omega

private lemma wordShift_comp (a b : ℕ) (w : ℕ → ℕ) :
    wordShift b (wordShift a w) = wordShift (a + b) w := by
  funext j
  unfold wordShift
  congr 1
  omega

private lemma hasSum_fifteen_div_sixteen_pow :
    HasSum (fun j : ℕ => (15 : ℝ) / (16 : ℝ) ^ (j + 1)) 1 := by
  have hgeom := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (by norm_num : (1 : ℝ) / 16 < 1)
  have hmul := hgeom.mul_left ((15 : ℝ) / 16)
  have hfun : (fun n : ℕ => (15 : ℝ) / 16 * ((1 : ℝ) / 16) ^ n) =
      (fun j : ℕ => (15 : ℝ) / (16 : ℝ) ^ (j + 1)) := by
    funext j
    rw [one_div_pow, pow_succ]
    ring
  have hval : (15 : ℝ) / 16 * (1 - (1 : ℝ) / 16)⁻¹ = 1 := by norm_num
  rwa [hfun, hval] at hmul

private lemma summable_fifteen_div_sixteen_pow :
    Summable (fun j : ℕ => (15 : ℝ) / (16 : ℝ) ^ (j + 1)) :=
  hasSum_fifteen_div_sixteen_pow.summable

private lemma tsum_fifteen_div_sixteen_pow :
    (∑' j : ℕ, (15 : ℝ) / (16 : ℝ) ^ (j + 1)) = 1 :=
  hasSum_fifteen_div_sixteen_pow.tsum_eq

private lemma wordHexTerm_nonneg (w : ℕ → ℕ) (j : ℕ) : 0 ≤ wordHexTerm w j := by
  unfold wordHexTerm
  positivity

private lemma wordHexTerm_le {w : ℕ → ℕ} (hw : IsBinWord w) (j : ℕ) :
    wordHexTerm w j ≤ (15 : ℝ) / (16 : ℝ) ^ (j + 1) := by
  unfold wordHexTerm
  have hwj : (w j : ℝ) ≤ 1 := by exact_mod_cast hw j
  have hden : (0 : ℝ) < (16 : ℝ) ^ (j + 1) := by positivity
  apply div_le_div_of_nonneg_right _ hden.le
  linarith

private lemma summable_wordHexTerm {w : ℕ → ℕ} (hw : IsBinWord w) :
    Summable (wordHexTerm w) :=
  Summable.of_nonneg_of_le (wordHexTerm_nonneg w) (wordHexTerm_le hw)
    summable_fifteen_div_sixteen_pow

private lemma tmHexVal_nonneg (w : ℕ → ℕ) : 0 ≤ tmHexVal w :=
  tsum_nonneg (wordHexTerm_nonneg w)

private lemma tmHexVal_le_one {w : ℕ → ℕ} (hw : IsBinWord w) : tmHexVal w ≤ 1 := by
  rw [tmHexVal_eq_tsum_wordHexTerm, ← tsum_fifteen_div_sixteen_pow]
  exact (summable_wordHexTerm hw).tsum_le_tsum (wordHexTerm_le hw)
    summable_fifteen_div_sixteen_pow

private lemma tmHexVal_comp {w : ℕ → ℕ} (hw : IsBinWord w) :
    tmHexVal (wordComp w) = 1 - tmHexVal w := by
  have hpoint : ∀ j : ℕ,
      wordHexTerm w j + wordHexTerm (wordComp w) j = (15 : ℝ) / (16 : ℝ) ^ (j + 1) := by
    intro j
    have hwj := hw j
    have hcast : ((1 - w j : ℕ) : ℝ) = 1 - (w j : ℝ) := by
      rcases (show w j = 0 ∨ w j = 1 by omega) with h0 | h1
      · simp [h0]
      · simp [h1]
    unfold wordHexTerm wordComp
    rw [hcast]
    ring
  have hsum : (∑' j : ℕ, wordHexTerm w j) + (∑' j : ℕ, wordHexTerm (wordComp w) j) = 1 := by
    rw [← (summable_wordHexTerm hw).tsum_add (summable_wordHexTerm (isBinWord_comp w))]
    simp_rw [hpoint]
    exact tsum_fifteen_div_sixteen_pow
  rw [tmHexVal_eq_tsum_wordHexTerm, tmHexVal_eq_tsum_wordHexTerm]
  linarith

private lemma tmHexVal_split {w : ℕ → ℕ} (hw : IsBinWord w) (m : ℕ) :
    tmHexVal w = (∑ j ∈ Finset.range m, wordHexTerm w j) +
      tmHexVal (wordShift m w) / (16 : ℝ) ^ m := by
  rw [tmHexVal_eq_tsum_wordHexTerm, ← (summable_wordHexTerm hw).sum_add_tsum_nat_add m]
  congr 1
  have hterm : (fun j : ℕ => wordHexTerm w (j + m)) =
      (fun j : ℕ => wordHexTerm (wordShift m w) j / (16 : ℝ) ^ m) := by
    funext j
    unfold wordHexTerm wordShift
    rw [Nat.add_comm j m, Nat.add_assoc, pow_add]
    ring
  rw [hterm, tsum_div_const, ← tmHexVal_eq_tsum_wordHexTerm]

private lemma abs_tmHexVal_sub_le_of_prefix_eq {u v : ℕ → ℕ}
    (hu : IsBinWord u) (hv : IsBinWord v) (L : ℕ) (hpre : ∀ i < L, u i = v i) :
    |tmHexVal u - tmHexVal v| ≤ 1 / (16 : ℝ) ^ L := by
  rw [tmHexVal_split hu L, tmHexVal_split hv L]
  have hsum_eq : (∑ i ∈ Finset.range L, wordHexTerm u i) =
      ∑ i ∈ Finset.range L, wordHexTerm v i := by
    apply Finset.sum_congr rfl
    intro i hi
    unfold wordHexTerm
    rw [hpre i (Finset.mem_range.mp hi)]
  rw [hsum_eq]
  have hu_nn : 0 ≤ tmHexVal (wordShift L u) / (16 : ℝ) ^ L :=
    div_nonneg (tmHexVal_nonneg _) (by positivity)
  have hu_le : tmHexVal (wordShift L u) / (16 : ℝ) ^ L ≤ 1 / (16 : ℝ) ^ L :=
    div_le_div_of_nonneg_right (tmHexVal_le_one (isBinWord_shift hu L)) (by positivity)
  have hv_nn : 0 ≤ tmHexVal (wordShift L v) / (16 : ℝ) ^ L :=
    div_nonneg (tmHexVal_nonneg _) (by positivity)
  have hv_le : tmHexVal (wordShift L v) / (16 : ℝ) ^ L ≤ 1 / (16 : ℝ) ^ L :=
    div_le_div_of_nonneg_right (tmHexVal_le_one (isBinWord_shift hv L)) (by positivity)
  rw [abs_le]
  constructor <;> linarith

private lemma tmHexVal_lt_of_prefix_lt {u v : ℕ → ℕ} (hu : IsBinWord u) (hv : IsBinWord v)
    (m : ℕ) (hpre : ∀ j < m, u j = v j) (hlt : u m < v m) :
    tmHexVal u < tmHexVal v := by
  have hum : u m = 0 := by have := hv m; omega
  have hvm : v m = 1 := by have := hv m; omega
  rw [tmHexVal_split hu (m + 1), tmHexVal_split hv (m + 1),
    Finset.sum_range_succ, Finset.sum_range_succ]
  have hsum_eq : (∑ j ∈ Finset.range m, wordHexTerm u j) =
      ∑ j ∈ Finset.range m, wordHexTerm v j := by
    apply Finset.sum_congr rfl
    intro j hj
    unfold wordHexTerm
    rw [hpre j (Finset.mem_range.mp hj)]
  rw [hsum_eq]
  have htu : wordHexTerm u m = 0 := by simp [wordHexTerm, hum]
  have htv : wordHexTerm v m = (15 : ℝ) / (16 : ℝ) ^ (m + 1) := by simp [wordHexTerm, hvm]
  have htail_u : tmHexVal (wordShift (m + 1) u) / (16 : ℝ) ^ (m + 1) ≤
      1 / (16 : ℝ) ^ (m + 1) :=
    div_le_div_of_nonneg_right (tmHexVal_le_one (isBinWord_shift hu (m + 1))) (by positivity)
  have htail_v : 0 ≤ tmHexVal (wordShift (m + 1) v) / (16 : ℝ) ^ (m + 1) :=
    div_nonneg (tmHexVal_nonneg _) (by positivity)
  have hgap : (1 : ℝ) / (16 : ℝ) ^ (m + 1) < (15 : ℝ) / (16 : ℝ) ^ (m + 1) := by
    apply div_lt_div_of_pos_right (by norm_num) (by positivity)
  linarith

private lemma tmHexVal_le_iff_wordLexLe {u v : ℕ → ℕ} (hu : IsBinWord u) (hv : IsBinWord v) :
    tmHexVal u ≤ tmHexVal v ↔ wordLexLe u v := by
  constructor
  · intro hle
    by_cases hall : ∀ j : ℕ, u j = v j
    · exact Or.inl hall
    · right
      push Not at hall
      let m := Nat.find hall
      have hm_ne : u m ≠ v m := Nat.find_spec hall
      have hpre : ∀ j < m, u j = v j := by
        intro j hj
        by_contra hne
        exact Nat.find_min hall hj hne
      rcases lt_trichotomy (u m) (v m) with hlt | heq | hgt
      · exact ⟨m, hpre, hlt⟩
      · exact absurd heq hm_ne
      · exfalso
        have hval_lt := tmHexVal_lt_of_prefix_lt hv hu m (fun j hj => (hpre j hj).symm) hgt
        linarith
  · rintro (hall | ⟨m, hpre, hlt⟩)
    · rw [show u = v from funext hall]
    · exact (tmHexVal_lt_of_prefix_lt hu hv m hpre hlt).le

private lemma tmHexVal_inj {u v : ℕ → ℕ} (hu : IsBinWord u) (hv : IsBinWord v)
    (heq : tmHexVal u = tmHexVal v) : u = v := by
  funext j
  by_contra hne
  have hex : ∃ k : ℕ, u k ≠ v k := ⟨j, hne⟩
  let m := Nat.find hex
  have hm_ne : u m ≠ v m := Nat.find_spec hex
  have hpre : ∀ k < m, u k = v k := by
    intro k hk
    by_contra hne'
    exact Nat.find_min hex hk hne'
  rcases lt_trichotomy (u m) (v m) with hlt | hsame | hgt
  · exact absurd heq (ne_of_lt (tmHexVal_lt_of_prefix_lt hu hv m hpre hlt))
  · exact hm_ne hsame
  · exact absurd heq
      (ne_of_gt (tmHexVal_lt_of_prefix_lt hv hu m (fun k hk => (hpre k hk).symm) hgt))

private lemma tmHexVal_lt_one_of_exists_zero {w : ℕ → ℕ} (hw : IsBinWord w)
    (hz : ∃ m : ℕ, w m = 0) : tmHexVal w < 1 := by
  obtain ⟨m, hm⟩ := hz
  have hstrict : wordHexTerm w m < (15 : ℝ) / (16 : ℝ) ^ (m + 1) := by
    unfold wordHexTerm
    rw [hm]
    simp only [CharP.cast_eq_zero, mul_zero, zero_div]
    positivity
  rw [tmHexVal_eq_tsum_wordHexTerm, ← tsum_fifteen_div_sixteen_pow]
  have hsplit1 := (summable_wordHexTerm hw).sum_add_tsum_nat_add (m + 1)
  have hsplit2 := summable_fifteen_div_sixteen_pow.sum_add_tsum_nat_add (m + 1)
  rw [← hsplit1, ← hsplit2]
  have htail : (∑' j : ℕ, wordHexTerm w (j + (m + 1))) ≤
      ∑' j : ℕ, (15 : ℝ) / (16 : ℝ) ^ (j + (m + 1) + 1) := by
    refine ((summable_wordHexTerm hw).comp_injective (add_left_injective (m + 1))).tsum_le_tsum
      (fun j => wordHexTerm_le hw (j + (m + 1)))
      (summable_fifteen_div_sixteen_pow.comp_injective (add_left_injective (m + 1)))
  have hhead : (∑ j ∈ Finset.range (m + 1), wordHexTerm w j) <
      ∑ j ∈ Finset.range (m + 1), (15 : ℝ) / (16 : ℝ) ^ (j + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hpre : (∑ j ∈ Finset.range m, wordHexTerm w j) ≤
        ∑ j ∈ Finset.range m, (15 : ℝ) / (16 : ℝ) ^ (j + 1) :=
      Finset.sum_le_sum (fun j _ => wordHexTerm_le hw j)
    linarith
  linarith

private lemma pow_mul_tmHexVal_eq_nat_add {w : ℕ → ℕ} (hw : IsBinWord w) (n : ℕ) :
    ∃ M : ℕ, (16 : ℝ) ^ n * tmHexVal w = (M : ℝ) + tmHexVal (wordShift n w) := by
  rw [tmHexVal_split hw n]
  have hpow_ne : ((16 : ℝ) ^ n) ≠ 0 := by positivity
  rw [mul_add, mul_div_cancel₀ _ hpow_ne]
  refine ⟨∑ j ∈ Finset.range n, 15 * w j * 16 ^ (n - 1 - j), ?_⟩
  congr 1
  rw [Finset.mul_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj_lt : j < n := Finset.mem_range.mp hj
  unfold wordHexTerm
  push_cast
  have hexp : (16 : ℝ) ^ n = (16 : ℝ) ^ (n - 1 - j) * (16 : ℝ) ^ (j + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hden_ne : ((16 : ℝ) ^ (j + 1)) ≠ 0 := by positivity
  rw [hexp]
  field_simp

private lemma fract_pow_mul_tmHexVal_eq {w : ℕ → ℕ} (hw : IsBinWord w) (n : ℕ)
    (hz : ∃ m : ℕ, (wordShift n w) m = 0) :
    Int.fract ((16 : ℝ) ^ n * tmHexVal w) = tmHexVal (wordShift n w) := by
  obtain ⟨M, hM⟩ := pow_mul_tmHexVal_eq_nat_add hw n
  have hadd : (16 : ℝ) ^ n * tmHexVal w = tmHexVal (wordShift n w) + ((M : ℤ) : ℝ) := by
    rw [hM, Int.cast_natCast, add_comm]
  rw [hadd, Int.fract_add_intCast]
  exact Int.fract_eq_self.mpr ⟨tmHexVal_nonneg _,
    tmHexVal_lt_one_of_exists_zero (isBinWord_shift hw n) hz⟩

/-! ## Section 1: Minimal Thue–Morse subshift `Ω_TM` -/

/-- `thueMorseBit` belongs to `Ω_TM`. -/
theorem isInTMSubshift_thueMorseBit : isInTMSubshift thueMorseBit :=
  ⟨thueMorseBit_le_one, fun L => ⟨0, fun i _ => by simp⟩⟩

/-- `tmHexVal` agrees with `thueMorseHexConst` on `thueMorseBit`. -/
theorem tmHexVal_thueMorseBit : tmHexVal thueMorseBit = thueMorseHexConst := rfl

/-- `Ω_TM` is invariant under forward shifts `n ↦ w (k + n)`. -/
theorem isInTMSubshift_shift {w : ℕ → ℕ} (hw : isInTMSubshift w) (k : ℕ) :
    isInTMSubshift (fun n => w (k + n)) := by
  refine ⟨fun n => hw.1 (k + n), fun L => ?_⟩
  obtain ⟨p, hp⟩ := hw.2 (k + L)
  exact ⟨p + k, fun i hi => by
    have h := hp (k + i) (by omega)
    rwa [show p + (k + i) = p + k + i by omega] at h⟩

/-- `Ω_TM` is invariant under binary complementation `n ↦ 1 - w n`. -/
theorem isInTMSubshift_comp {w : ℕ → ℕ} (hw : isInTMSubshift w) :
    isInTMSubshift (fun n => 1 - w n) := by
  have htwo_pow_comp : ∀ m : ℕ, ∀ j < 2 ^ m,
      thueMorseBit (2 ^ m + j) = 1 - thueMorseBit j := by
    intro m
    induction m with
    | zero =>
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      decide
    | succ m ih =>
      intro j hj
      rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
      · have hq : q < 2 ^ m := by rw [pow_succ] at hj; omega
        rw [show 2 ^ (m + 1) + 2 * q = 2 * (2 ^ m + q) by ring,
          thueMorseBit_two_mul, thueMorseBit_two_mul]
        exact ih q hq
      · have hq : q < 2 ^ m := by rw [pow_succ] at hj; omega
        rw [show 2 ^ (m + 1) + (2 * q + 1) = 2 * (2 ^ m + q) + 1 by ring,
          thueMorseBit_two_mul_add_one, thueMorseBit_two_mul_add_one, ih q hq]
  refine ⟨fun n => Nat.sub_le 1 (w n), fun L => ?_⟩
  obtain ⟨p, hp⟩ := hw.2 L
  let m : ℕ := p + L
  have hm_gt : p + L ≤ 2 ^ m := by
    dsimp [m]
    exact Nat.le_of_lt Nat.lt_two_pow_self
  refine ⟨2 ^ m + p, fun i hi => ?_⟩
  dsimp only
  rw [hp i hi, show 2 ^ m + p + i = 2 ^ m + (p + i) by omega,
    htwo_pow_comp m (p + i) (by omega)]

private lemma thueMorseBit_no_period_eight_mul :
    ∀ P : ℕ, 0 < P → ∀ p : ℕ, ∃ j < 8 * P, thueMorseBit (p + j + P) ≠ thueMorseBit (p + j) := by
  intro P
  induction P using Nat.strong_induction_on with
  | ind P ih =>
    intro hP0 p
    rcases Nat.even_or_odd' P with ⟨P', rfl | rfl⟩
    · have hP'0 : 0 < P' := by omega
      let q : ℕ := (p + 1) / 2
      obtain ⟨j', hj'_lt, hj'_ne⟩ := ih P' (by omega) hP'0 q
      refine ⟨(2 * q - p) + 2 * j', by dsimp [q]; omega, ?_⟩
      have hqp : p + ((2 * q - p) + 2 * j') = 2 * (q + j') := by dsimp [q]; omega
      rw [hqp, show 2 * (q + j') + 2 * P' = 2 * (q + j' + P') by ring,
        thueMorseBit_two_mul, thueMorseBit_two_mul]
      exact hj'_ne
    · let n : ℕ := (p + 2) / 4
      have hn_lo : p ≤ 4 * n + 1 := by dsimp [n]; omega
      have hn_hi : 4 * n + 2 < p + 8 * (2 * P' + 1) := by dsimp [n]; omega
      have hsame : thueMorseBit (4 * n + 1) = thueMorseBit (4 * n + 2) := by
        rw [show 4 * n + 1 = 2 * (2 * n) + 1 by omega,
          show 4 * n + 2 = 2 * (2 * n + 1) by omega,
          thueMorseBit_two_mul_add_one, thueMorseBit_two_mul,
          thueMorseBit_two_mul, thueMorseBit_two_mul_add_one]
      let r : ℕ := 2 * n + P' + 1
      have hdiff : thueMorseBit ((4 * n + 1) + (2 * P' + 1)) ≠
          thueMorseBit ((4 * n + 2) + (2 * P' + 1)) := by
        rw [show (4 * n + 1) + (2 * P' + 1) = 2 * r by dsimp [r]; omega,
          show (4 * n + 2) + (2 * P' + 1) = 2 * r + 1 by dsimp [r]; omega,
          thueMorseBit_two_mul, thueMorseBit_two_mul_add_one]
        have := thueMorseBit_le_one r
        omega
      by_cases h1 : thueMorseBit ((4 * n + 1) + (2 * P' + 1)) ≠ thueMorseBit (4 * n + 1)
      · refine ⟨(4 * n + 1) - p, by omega, ?_⟩
        simpa [show p + ((4 * n + 1) - p) = 4 * n + 1 by omega] using h1
      · push Not at h1
        refine ⟨(4 * n + 2) - p, by omega, ?_⟩
        have h2 : thueMorseBit ((4 * n + 2) + (2 * P' + 1)) ≠ thueMorseBit (4 * n + 2) := by
          intro heq2
          exact hdiff (by rw [h1, hsame, heq2])
        simpa [show p + ((4 * n + 2) - p) = 4 * n + 2 by omega] using h2

private lemma isAperiodicWord_of_isInTMSubshift {w : ℕ → ℕ} (hw : isInTMSubshift w) :
    IsAperiodicWord w := by
  rintro ⟨K, P, hP0, hper⟩
  obtain ⟨p, hp⟩ := hw.2 (K + 9 * P)
  obtain ⟨j, hj_lt, hj_ne⟩ := thueMorseBit_no_period_eight_mul P hP0 (p + K)
  apply hj_ne
  have h1 := hp (K + j + P) (by omega)
  have h2 := hp (K + j) (by omega)
  have h3 := hper (K + j) (Nat.le_add_right K j)
  rw [show p + K + j + P = p + (K + j + P) by omega,
    show p + K + j = p + (K + j) by omega, ← h1, ← h2]
  exact h3

private lemma exists_zero_of_aperiodic_bin {w : ℕ → ℕ} (hw : IsBinWord w)
    (hap : IsAperiodicWord w) (N : ℕ) : ∃ m ≥ N, w m = 0 := by
  by_contra hnone
  push Not at hnone
  refine hap ⟨N, 1, by decide, ?_⟩
  intro j hj
  have h1 := hw j
  have h2 := hw (j + 1)
  have h3 := hnone j hj
  have h4 := hnone (j + 1) (by omega)
  omega

private lemma exists_one_of_aperiodic_bin {w : ℕ → ℕ} (hw : IsBinWord w)
    (hap : IsAperiodicWord w) (N : ℕ) : ∃ m ≥ N, w m = 1 := by
  by_contra hnone
  push Not at hnone
  refine hap ⟨N, 1, by decide, ?_⟩
  intro j hj
  have h1 := hw j
  have h2 := hw (j + 1)
  have h3 := hnone j hj
  have h4 := hnone (j + 1) (by omega)
  omega

/-- Every word `w ∈ Ω_TM` maps to an irrational real `tmHexVal w`. -/
theorem irrational_tmHexVal_of_isInTMSubshift {w : ℕ → ℕ} (hw : isInTMSubshift w) :
    Irrational (tmHexVal w) := by
  intro ⟨q, hq⟩
  have hap := isAperiodicWord_of_isInTMSubshift hw
  obtain ⟨m₁, _, hm₁⟩ := exists_one_of_aperiodic_bin hw.1 hap 0
  have hpos_real : 0 < tmHexVal w := by
    have hterm_pos : 0 < wordHexTerm w m₁ := by
      unfold wordHexTerm
      rw [hm₁]
      positivity
    rw [tmHexVal_eq_tsum_wordHexTerm]
    exact lt_of_lt_of_le hterm_pos
      ((summable_wordHexTerm hw.1).le_tsum m₁ (fun j _ => wordHexTerm_nonneg w j))
  have hq_pos : 0 < q := by
    rw [← hq] at hpos_real
    exact_mod_cast hpos_real
  let b : ℕ := q.den
  have hb_pos : 0 < b := q.pos
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  let a : ℕ := q.num.toNat
  have ha_cast : (a : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos.le
  have hq_eq : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def, ← ha_cast]
    push_cast
    rfl
  let f : Fin (b + 1) → Fin b := fun m => ⟨(16 ^ m.val * a) % b, Nat.mod_lt _ hb_pos⟩
  obtain ⟨n₁, n₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hex_lt : ∃ i j : ℕ, i < j ∧ (16 ^ i * a) % b = (16 ^ j * a) % b := by
    rcases lt_trichotomy n₁.val n₂.val with hlt | heq | hgt
    · exact ⟨n₁.val, n₂.val, hlt, congrArg Fin.val hfeq⟩
    · exact absurd (Fin.ext heq) hne
    · exact ⟨n₂.val, n₁.val, hgt, (congrArg Fin.val hfeq).symm⟩
  obtain ⟨i, j, hij, hmod_eq⟩ := hex_lt
  have hfract_rat : ∀ n : ℕ,
      Int.fract ((16 : ℝ) ^ n * tmHexVal w) = (((16 ^ n * a) % b : ℕ) : ℝ) / (b : ℝ) := by
    intro n
    rw [← hq, hq_eq]
    have hdiv := (Nat.div_add_mod (16 ^ n * a) b).symm
    have hsplit : (16 : ℝ) ^ n * ((a : ℝ) / (b : ℝ)) =
        (((16 ^ n * a) % b : ℕ) : ℝ) / (b : ℝ) + ((((16 ^ n * a) / b : ℕ) : ℤ) : ℝ) := by
      have hcast : ((16 ^ n * a : ℕ) : ℝ) =
          ((b * ((16 ^ n * a) / b) + (16 ^ n * a) % b : ℕ) : ℝ) := by rw [← hdiv]
      push_cast at hcast ⊢
      have hb_ne : (b : ℝ) ≠ 0 := by positivity
      calc
        (16 : ℝ) ^ n * ((a : ℝ) / (b : ℝ)) = ((16 : ℝ) ^ n * (a : ℝ)) / (b : ℝ) := by ring
        _ = ((b : ℝ) * (((16 ^ n * a) / b : ℕ) : ℝ) + (((16 ^ n * a) % b : ℕ) : ℝ)) / (b : ℝ) := by
          rw [hcast]
        _ = (((16 ^ n * a) % b : ℕ) : ℝ) / (b : ℝ) + (((16 ^ n * a) / b : ℕ) : ℝ) := by
          field_simp; ring
    rw [hsplit, Int.fract_add_intCast]
    apply Int.fract_eq_self.mpr
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    exact_mod_cast Nat.mod_lt _ hb_pos
  have hzi : ∃ m : ℕ, (wordShift i w) m = 0 := by
    obtain ⟨m, _, hm⟩ := exists_zero_of_aperiodic_bin (isBinWord_shift hw.1 i)
      (isAperiodicWord_of_isInTMSubshift (isInTMSubshift_shift hw i)) 0
    exact ⟨m, hm⟩
  have hzj : ∃ m : ℕ, (wordShift j w) m = 0 := by
    obtain ⟨m, _, hm⟩ := exists_zero_of_aperiodic_bin (isBinWord_shift hw.1 j)
      (isAperiodicWord_of_isInTMSubshift (isInTMSubshift_shift hw j)) 0
    exact ⟨m, hm⟩
  have hval_eq : tmHexVal (wordShift i w) = tmHexVal (wordShift j w) := by
    have hfi := fract_pow_mul_tmHexVal_eq hw.1 i hzi
    have hfj := fract_pow_mul_tmHexVal_eq hw.1 j hzj
    rw [← hfi, ← hfj, hfract_rat i, hfract_rat j, hmod_eq]
  have hshift_eq := tmHexVal_inj (isBinWord_shift hw.1 i) (isBinWord_shift hw.1 j) hval_eq
  refine hap ⟨i, j - i, by omega, ?_⟩
  intro m hm
  have hpt := (congrFun hshift_eq (m - i)).symm
  unfold wordShift at hpt
  rwa [show i + (m - i) = m by omega, show j + (m - i) = m + (j - i) by omega] at hpt

/-- Every word `w ∈ Ω_TM` yields a permanent critical avoider: its hexadecimal orbit never enters
`Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)`. -/
theorem tmHexVal_orbit_not_mem_Ioo {w : ℕ → ℕ} (hw : isInTMSubshift w) (n : ℕ) :
    Int.fract ((16 : ℝ) ^ n * tmHexVal w) ∉
      Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) := by
  have hw_sh : isInTMSubshift (wordShift n w) := isInTMSubshift_shift hw n
  obtain ⟨m₀, _, hm₀⟩ := exists_zero_of_aperiodic_bin hw_sh.1
    (isAperiodicWord_of_isInTMSubshift hw_sh) 0
  rw [fract_pow_mul_tmHexVal_eq hw.1 n ⟨m₀, hm₀⟩]
  intro ⟨hgt, hlt⟩
  have hgap : 0 < min (tmHexVal (wordShift n w) - thueMorseHexConst)
      (1 - thueMorseHexConst - tmHexVal (wordShift n w)) := lt_min (by linarith) (by linarith)
  obtain ⟨L, hL_pow⟩ := pow_unbounded_of_one_lt
    (1 / min (tmHexVal (wordShift n w) - thueMorseHexConst)
      (1 - thueMorseHexConst - tmHexVal (wordShift n w))) (by norm_num : (1 : ℝ) < 16)
  have hinv_lt : 1 / (16 : ℝ) ^ L < min (tmHexVal (wordShift n w) - thueMorseHexConst)
      (1 - thueMorseHexConst - tmHexVal (wordShift n w)) := by
    have hp : 0 < (16 : ℝ) ^ L := by positivity
    exact (div_lt_iff₀ hp).mpr (by have := (div_lt_iff₀ hgap).mp hL_pow; linarith)
  obtain ⟨p, hp⟩ := hw_sh.2 (L + 1)
  have htm_sh : isInTMSubshift (wordShift p thueMorseBit) :=
    isInTMSubshift_shift isInTMSubshift_thueMorseBit p
  obtain ⟨m₁, _, hm₁⟩ := exists_zero_of_aperiodic_bin htm_sh.1
    (isAperiodicWord_of_isInTMSubshift htm_sh) 0
  have hfr_tm : Int.fract ((16 : ℝ) ^ p * thueMorseHexConst) =
      tmHexVal (wordShift p thueMorseBit) := by
    rw [← tmHexVal_thueMorseBit]
    exact fract_pow_mul_tmHexVal_eq isBinWord_thueMorseBit p ⟨m₁, hm₁⟩
  have hclose : |tmHexVal (wordShift n w) - tmHexVal (wordShift p thueMorseBit)| ≤
      1 / (16 : ℝ) ^ (L + 1) :=
    abs_tmHexVal_sub_le_of_prefix_eq hw_sh.1 htm_sh.1 (L + 1)
      (fun i hi => hp i hi)
  have hstep_le : 1 / (16 : ℝ) ^ (L + 1) ≤ 1 / (16 : ℝ) ^ L := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ L)
  have hout := thueMorseHexConst_orbit_not_mem_Ioo p
  rw [hfr_tm] at hout
  apply hout
  have habs := abs_le.mp hclose
  have hmin1 : 1 / (16 : ℝ) ^ L < tmHexVal (wordShift n w) - thueMorseHexConst :=
    lt_of_lt_of_le hinv_lt (min_le_left _ _)
  have hmin2 : 1 / (16 : ℝ) ^ L < 1 - thueMorseHexConst - tmHexVal (wordShift n w) :=
    lt_of_lt_of_le hinv_lt (min_le_right _ _)
  exact ⟨by linarith, by linarith⟩

/-- `tmHexVal` is injective on `Ω_TM`. -/
theorem tmHexVal_injOn_tmSubshift {w₁ w₂ : ℕ → ℕ}
    (hw₁ : isInTMSubshift w₁) (hw₂ : isInTMSubshift w₂)
    (heq : tmHexVal w₁ = tmHexVal w₂) : w₁ = w₂ :=
  tmHexVal_inj hw₁.1 hw₂.1 heq

/-! ## Section 2: Desubstitution dynamics, `{0, F}` pair-alternation, and `Ω_TM` `ω`-limit -/

private lemma wordMu_two_mul (w : ℕ → ℕ) (j : ℕ) : wordMu w (2 * j) = w j := by
  unfold wordMu
  have hmod : (2 * j) % 2 = 0 := by omega
  have hdiv : (2 * j) / 2 = j := by omega
  simp [hmod, hdiv]

private lemma wordMu_two_mul_add_one (w : ℕ → ℕ) (j : ℕ) :
    wordMu w (2 * j + 1) = 1 - w j := by
  unfold wordMu
  have hmod : (2 * j + 1) % 2 = 1 := by omega
  have hdiv : (2 * j + 1) / 2 = j := by omega
  simp [hmod, hdiv]

private lemma wordMu_thueMorseBit : wordMu thueMorseBit = thueMorseBit := by
  funext j
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · rw [wordMu_two_mul, thueMorseBit_two_mul]
  · rw [wordMu_two_mul_add_one, thueMorseBit_two_mul_add_one]

private lemma wordComp_wordMu (w : ℕ → ℕ) :
    wordComp (wordMu w) = wordMu (wordComp w) := by
  funext j
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · simp [wordComp, wordMu_two_mul]
  · simp only [wordComp, wordMu_two_mul_add_one]

private lemma wordShift_two_mul_wordMu (k : ℕ) (w : ℕ → ℕ) :
    wordShift (2 * k) (wordMu w) = wordMu (wordShift k w) := by
  funext j
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · unfold wordShift
    rw [show 2 * k + 2 * m = 2 * (k + m) by omega, wordMu_two_mul, wordMu_two_mul]
  · unfold wordShift
    rw [show 2 * k + (2 * m + 1) = 2 * (k + m) + 1 by omega,
      wordMu_two_mul_add_one, wordMu_two_mul_add_one]

private lemma wordLexLe_wordMu_iff {u v : ℕ → ℕ} :
    wordLexLe (wordMu u) (wordMu v) ↔ wordLexLe u v := by
  constructor
  · rintro (hall | ⟨m, hpre, hlt⟩)
    · left
      intro j
      simpa only [wordMu_two_mul] using hall (2 * j)
    · right
      rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
      · refine ⟨q, fun j hj => ?_, by simpa only [wordMu_two_mul] using hlt⟩
        simpa only [wordMu_two_mul] using hpre (2 * j) (by omega)
      · have heq_even := hpre (2 * q) (by omega)
        rw [wordMu_two_mul, wordMu_two_mul] at heq_even
        rw [wordMu_two_mul_add_one, wordMu_two_mul_add_one, heq_even] at hlt
        exact absurd hlt (Nat.lt_irrefl _)
  · rintro (hall | ⟨m, hpre, hlt⟩)
    · left
      intro j
      rw [show u = v from funext hall]
    · right
      refine ⟨2 * m, ?_, by simpa only [wordMu_two_mul] using hlt⟩
      intro j hj
      rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
      · rw [wordMu_two_mul, wordMu_two_mul, hpre q (by omega)]
      · rw [wordMu_two_mul_add_one, wordMu_two_mul_add_one, hpre q (by omega)]

private lemma wordLexLe_not_gt_prefix {u v : ℕ → ℕ} (hle : wordLexLe u v) (m : ℕ)
    (hpre : ∀ j < m, u j = v j) : u m ≤ v m := by
  rcases hle with hall | ⟨q, hq_pre, hq_lt⟩
  · rw [hall m]
  · rcases lt_trichotomy q m with hqm | rfl | hmq
    · exact absurd (hpre q hqm) (Nat.ne_of_lt hq_lt)
    · exact hq_lt.le
    · rw [hq_pre m hmq]

private lemma not_zero_one_one_one_of_lexLe {w : ℕ → ℕ} (hw : IsBinWord w)
    (hlex : wordLexLe w thueMorseBit) (h0 : w 0 = 0) (h1 : w 1 = 1) (h2 : w 2 = 1) :
    w 3 = 0 := by
  have ht0 : thueMorseBit 0 = 0 := by decide
  have ht1 : thueMorseBit 1 = 1 := by decide
  have ht2 : thueMorseBit 2 = 1 := by decide
  have ht3 : thueMorseBit 3 = 0 := by decide
  have hpre : ∀ j < 3, w j = thueMorseBit j := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> simp [*]
  have hle := wordLexLe_not_gt_prefix hlex 3 hpre
  have hw3 := hw 3
  omega

private lemma doublet_one_continuation_of_lexLe {w : ℕ → ℕ} (hw : IsBinWord w)
    (hlex : wordLexLe w thueMorseBit) (h0 : w 0 = 0) (h1 : w 1 = 1) (h2 : w 2 = 1)
    (h3 : w 3 = 0) (h4 : w 4 = 1) : w 5 = 0 ∧ w 6 = 0 := by
  have ht0 : thueMorseBit 0 = 0 := by decide
  have ht1 : thueMorseBit 1 = 1 := by decide
  have ht2 : thueMorseBit 2 = 1 := by decide
  have ht3 : thueMorseBit 3 = 0 := by decide
  have ht4 : thueMorseBit 4 = 1 := by decide
  have ht5 : thueMorseBit 5 = 0 := by decide
  have ht6 : thueMorseBit 6 = 0 := by decide
  have hpre5 : ∀ j < 5, w j = thueMorseBit j := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> simp [*]
  have h5_le := wordLexLe_not_gt_prefix hlex 5 hpre5
  have hw5 : w 5 = 0 := by have := hw 5; omega
  have hpre6 : ∀ j < 6, w j = thueMorseBit j := by
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt5 | rfl
    · exact hpre5 j hlt5
    · simp [hw5, ht5]
  have h6_le := wordLexLe_not_gt_prefix hlex 6 hpre6
  have hw6 : w 6 = 0 := by have := hw 6; omega
  exact ⟨hw5, hw6⟩

private lemma satisfiesTMLexBound_comp {w : ℕ → ℕ} (hw : IsBinWord w)
    (hlex : SatisfiesTMLexBound w) : SatisfiesTMLexBound (wordComp w) := by
  intro k
  obtain ⟨hk0, hk1⟩ := hlex k
  have hwk := hw k
  have hcomp_comp : wordComp (wordComp (wordShift k w)) = wordShift k w := by
    funext j
    have := hw (k + j)
    unfold wordComp wordShift
    omega
  have hshift_comp : wordShift k (wordComp w) = wordComp (wordShift k w) := rfl
  constructor
  · intro hc0
    have hw1 : w k = 1 := by unfold wordComp at hc0; omega
    rw [hshift_comp]
    exact hk1 hw1
  · intro hc1
    have hw0 : w k = 0 := by unfold wordComp at hc1; omega
    rw [hshift_comp, hcomp_comp]
    exact hk0 hw0

private lemma no_triple_of_no_four_alt {w : ℕ → ℕ} (hw : IsBinWord w)
    (hno0111 : ∀ q : ℕ, w q = 0 → w (q + 1) = 1 → w (q + 2) = 1 → w (q + 3) = 0)
    (hno1000 : ∀ q : ℕ, w q = 1 → w (q + 1) = 0 → w (q + 2) = 0 → w (q + 3) = 1)
    (m₀ : ℕ) (htrans : w (m₀ + 1) ≠ w m₀) :
    ∀ d : ℕ, ¬ (w (m₀ + 1 + d) = w (m₀ + 1 + d + 1) ∧
      w (m₀ + 1 + d + 1) = w (m₀ + 1 + d + 2)) := by
  intro d
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    rintro ⟨heq1, heq2⟩
    have hwm0 := hw m₀
    have hwm1 := hw (m₀ + 1)
    rcases (show w m₀ = 0 ∨ w m₀ = 1 by omega) with h0 | h1
    · have hw1 : w (m₀ + 1) = 1 := by omega
      have h3 := hno0111 m₀ h0 hw1 (by rw [← heq1]; exact hw1)
      rw [show m₀ + 3 = m₀ + 1 + 2 by omega] at h3
      omega
    · have hw0 : w (m₀ + 1) = 0 := by omega
      have h3 := hno1000 m₀ h1 hw0 (by rw [← heq1]; exact hw0)
      rw [show m₀ + 3 = m₀ + 1 + 2 by omega] at h3
      omega
  | succ d ih =>
    rintro ⟨heq1, heq2⟩
    let q : ℕ := m₀ + 1 + d
    have hprev_ne : w q ≠ w (q + 1) := by
      intro hsame
      exact ih ⟨hsame, by simpa [q, Nat.add_assoc] using heq1⟩
    have hwq := hw q
    have hwq1 := hw (q + 1)
    have hq1_eq : w (q + 1) = w (q + 2) := by
      simpa [q, show m₀ + 1 + (d + 1) = m₀ + 1 + d + 1 by omega,
        show m₀ + 1 + d + 1 + 1 = m₀ + 1 + d + 2 by omega] using heq1
    have hq2_eq : w (q + 2) = w (q + 3) := by
      simpa [q, show m₀ + 1 + (d + 1) + 1 = m₀ + 1 + d + 2 by omega,
        show m₀ + 1 + (d + 1) + 2 = m₀ + 1 + d + 3 by omega] using heq2
    rcases (show w q = 0 ∨ w q = 1 by omega) with h0 | h1
    · have hw1 : w (q + 1) = 1 := by omega
      have h3 := hno0111 q h0 hw1 (by rw [← hq1_eq]; exact hw1)
      omega
    · have hw0 : w (q + 1) = 0 := by omega
      have h3 := hno1000 q h1 hw0 (by rw [← hq1_eq]; exact hw0)
      omega

private lemma no_triple_after_transition {w : ℕ → ℕ} (hw : IsBinWord w)
    (hlex : SatisfiesTMLexBound w) (m₀ : ℕ) (htrans : w (m₀ + 1) ≠ w m₀) :
    ∀ d : ℕ, ¬ (w (m₀ + 1 + d) = w (m₀ + 1 + d + 1) ∧
      w (m₀ + 1 + d + 1) = w (m₀ + 1 + d + 2)) := by
  refine no_triple_of_no_four_alt hw (fun q h0 h1 h2 => ?_) (fun q h0 h1 h2 => ?_) m₀ htrans
  · have h3 := not_zero_one_one_one_of_lexLe (isBinWord_shift hw q) ((hlex q).1 h0)
      (by simpa [wordShift] using h0)
      (by simpa [wordShift] using h1)
      (by simpa [wordShift] using h2)
    simpa [wordShift] using h3
  · have hc := satisfiesTMLexBound_comp hw hlex q
    have hc0 : wordComp w q = 0 := by unfold wordComp; omega
    have h3 := not_zero_one_one_one_of_lexLe (isBinWord_shift (isBinWord_comp w) q) (hc.1 hc0)
      (by simpa [wordShift] using hc0)
      (by simp [wordShift, wordComp, h1])
      (by simp [wordShift, wordComp, h2])
    unfold wordShift wordComp at h3
    have := hw (q + 3)
    omega

private lemma doublet_step_dichotomy {w : ℕ → ℕ} (hw : IsBinWord w)
    (hlex : SatisfiesTMLexBound w) (m₀ : ℕ) (htrans : w (m₀ + 1) ≠ w m₀)
    (p : ℕ) (hp : m₀ + 1 ≤ p) (hdoub : w p = w (p + 1)) :
    w (p + 1) ≠ w (p + 2) ∧
      (w (p + 2) = w (p + 3) ∨
        (w (p + 3) ≠ w (p + 4) ∧ w (p + 4) = w (p + 5))) := by
  have hnot3 : ¬ (w p = w (p + 1) ∧ w (p + 1) = w (p + 2)) := by
    have hp_eq : p = m₀ + 1 + (p - (m₀ + 1)) := by omega
    have h := no_triple_after_transition hw hlex m₀ htrans (p - (m₀ + 1))
    rwa [← hp_eq] at h
  have hne12 : w (p + 1) ≠ w (p + 2) := fun h => hnot3 ⟨hdoub, h⟩
  have hprev_ne : w (p - 1) ≠ w p := by
    rcases eq_or_lt_of_le hp with hpeq | hplt
    · rw [← hpeq]; exact htrans.symm
    · intro hsame
      have hpred : p - 1 = m₀ + 1 + (p - 1 - (m₀ + 1)) := by omega
      have h := no_triple_after_transition hw hlex m₀ htrans (p - 1 - (m₀ + 1))
      rw [← hpred] at h
      exact h ⟨by simpa [show p - 1 + 1 = p by omega] using hsame,
        by simpa [show p - 1 + 1 = p by omega, show p - 1 + 2 = p + 1 by omega] using hdoub⟩
  refine ⟨hne12, ?_⟩
  by_cases h23 : w (p + 2) = w (p + 3)
  · exact Or.inl h23
  · right
    have hwp := hw p
    have hwp_prev := hw (p - 1)
    have hwp2 := hw (p + 2)
    have hwp3 := hw (p + 3)
    have idx1 : p - 1 + 1 = p := by omega
    have idx2 : p - 1 + 2 = p + 1 := by omega
    have idx3 : p - 1 + 3 = p + 2 := by omega
    have idx4 : p - 1 + 4 = p + 3 := by omega
    have idx5 : p - 1 + 5 = p + 4 := by omega
    have idx6 : p - 1 + 6 = p + 5 := by omega
    rcases (show w p = 1 ∨ w p = 0 by omega) with hp_one | hp_zero
    · have h0 : w (p - 1) = 0 := by omega
      have h1_p1 : w (p + 1) = 1 := by omega
      have h2 : w (p + 2) = 0 := by omega
      have h3 : w (p + 3) = 1 := by omega
      obtain ⟨h5, h6⟩ := doublet_one_continuation_of_lexLe (isBinWord_shift hw (p - 1))
        ((hlex (p - 1)).1 h0)
        (by simpa [wordShift] using h0)
        (by unfold wordShift; rw [idx1]; exact hp_one)
        (by unfold wordShift; rw [idx2]; exact h1_p1)
        (by unfold wordShift; rw [idx3]; exact h2)
        (by unfold wordShift; rw [idx4]; exact h3)
      unfold wordShift at h5 h6
      rw [idx5] at h5
      rw [idx6] at h6
      exact ⟨by omega, by omega⟩
    · have hc := satisfiesTMLexBound_comp hw hlex (p - 1)
      have hc0 : wordComp w (p - 1) = 0 := by unfold wordComp; omega
      have h0_p1 : w (p + 1) = 0 := by omega
      have h2 : w (p + 2) = 1 := by omega
      have h3 : w (p + 3) = 0 := by omega
      obtain ⟨h5, h6⟩ := doublet_one_continuation_of_lexLe
        (isBinWord_shift (isBinWord_comp w) (p - 1))
        (hc.1 hc0)
        (by simpa [wordShift] using hc0)
        (by unfold wordShift wordComp; rw [idx1, hp_zero])
        (by unfold wordShift wordComp; rw [idx2, h0_p1])
        (by unfold wordShift wordComp; rw [idx3, h2])
        (by unfold wordShift wordComp; rw [idx4, h3])
      unfold wordShift wordComp at h5 h6
      rw [idx5] at h5
      rw [idx6] at h6
      have hwp4 := hw (p + 4)
      have hwp5 := hw (p + 5)
      exact ⟨by omega, by omega⟩

private lemma aligned_pairs_opposite_after_doublet {w : ℕ → ℕ} (hw : IsBinWord w)
    (hlex : SatisfiesTMLexBound w) (m₀ : ℕ) (htrans : w (m₀ + 1) ≠ w m₀) :
    ∀ j p : ℕ, m₀ + 1 ≤ p → w p = w (p + 1) →
      w (p + 1 + 2 * j) ≠ w (p + 1 + 2 * j + 1) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro p hp hdoub
    obtain ⟨hne12, hstep⟩ := doublet_step_dichotomy hw hlex m₀ htrans p hp hdoub
    rcases j with _ | j₁
    · simpa using hne12
    · rcases hstep with hdoub2 | ⟨hne34, hdoub4⟩
      · have h := ih j₁ (Nat.lt_succ_self j₁) (p + 2) (by omega) hdoub2
        convert h using 2 <;> omega
      · rcases j₁ with _ | j₂
        · simpa [show p + 1 + 2 * 1 = p + 3 by omega,
            show p + 1 + 2 * 1 + 1 = p + 4 by omega] using hne34
        · have h := ih j₂ (by omega) (p + 4) (by omega) hdoub4
          convert h using 2 <;> omega

private lemma desubst_once_of_aperiodic_tmLex {w : ℕ → ℕ} (hw : IsBinWord w)
    (hap : IsAperiodicWord w) (hlex : SatisfiesTMLexBound w) :
    ∃ (S : ℕ) (v : ℕ → ℕ),
      IsBinWord v ∧ wordShift S w = wordMu v ∧ IsAperiodicWord v ∧ SatisfiesTMLexBound v := by
  have hex_trans : ∃ m₀ : ℕ, w (m₀ + 1) ≠ w m₀ := by
    by_contra hconst
    push Not at hconst
    exact hap ⟨0, 1, by decide, fun j _ => hconst j⟩
  obtain ⟨m₀, htrans⟩ := hex_trans
  have hex_doub : ∃ p : ℕ, m₀ + 1 ≤ p ∧ w p = w (p + 1) := by
    by_contra hnodoub
    push Not at hnodoub
    refine hap ⟨m₀ + 1, 2, by decide, ?_⟩
    intro j hj
    have h1 := hnodoub j hj
    have h2 := hnodoub (j + 1) (by omega)
    rw [show j + 1 + 1 = j + 2 by omega] at h2
    have hwj := hw j
    have hwj1 := hw (j + 1)
    have hwj2 := hw (j + 2)
    omega
  obtain ⟨p₀, hp₀, hdoub₀⟩ := hex_doub
  let S : ℕ := p₀ + 1
  let v : ℕ → ℕ := fun j => w (S + 2 * j)
  have hv_bin : IsBinWord v := fun j => hw (S + 2 * j)
  have hmu : wordShift S w = wordMu v := by
    funext m
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [wordMu_two_mul]; rfl
    · rw [wordMu_two_mul_add_one]
      have hopp := aligned_pairs_opposite_after_doublet hw hlex m₀ htrans j p₀ hp₀ hdoub₀
      have h1 := hw (S + 2 * j)
      have h2 := hw (S + (2 * j + 1))
      dsimp [wordShift, v, S] at h1 h2 ⊢
      rw [show p₀ + 1 + (2 * j + 1) = p₀ + 1 + 2 * j + 1 by omega] at h2 ⊢
      omega
  have hv_ap : IsAperiodicWord v := by
    rintro ⟨K, P, hP0, hv_per⟩
    refine hap ⟨S + 2 * K, 2 * P, by omega, ?_⟩
    intro m hm
    have h1 : m = S + (m - S) := by omega
    have h2 : m + 2 * P = S + ((m - S) + 2 * P) := by omega
    have heq_mu : wordShift S w ((m - S) + 2 * P) = wordShift S w (m - S) := by
      rw [hmu]
      rcases Nat.even_or_odd' (m - S) with ⟨q, hq | hq⟩
      · rw [hq, show 2 * q + 2 * P = 2 * (q + P) by omega, wordMu_two_mul, wordMu_two_mul]
        exact hv_per q (by omega)
      · rw [hq, show 2 * q + 1 + 2 * P = 2 * (q + P) + 1 by omega,
          wordMu_two_mul_add_one, wordMu_two_mul_add_one, hv_per q (by omega)]
    unfold wordShift at heq_mu
    rwa [← h1, ← h2] at heq_mu
  have hv_lex : SatisfiesTMLexBound v := by
    intro k
    have hsh_k : wordMu (wordShift k v) = wordShift (S + 2 * k) w := by
      rw [← wordShift_two_mul_wordMu k v, ← hmu]
      funext j
      unfold wordShift
      congr 1
      omega
    obtain ⟨hk0, hk1⟩ := hlex (S + 2 * k)
    constructor
    · intro hvk0
      have hle_mu := hk0 hvk0
      rw [← hsh_k, ← wordMu_thueMorseBit] at hle_mu
      exact wordLexLe_wordMu_iff.mp hle_mu
    · intro hvk1
      have hle_mu := hk1 hvk1
      rw [← hsh_k, wordComp_wordMu, ← wordMu_thueMorseBit] at hle_mu
      exact wordLexLe_wordMu_iff.mp hle_mu
  exact ⟨S, v, hv_bin, hmu, hv_ap, hv_lex⟩

private lemma wordShift_pow_two_wordMu_iter :
    ∀ (k j : ℕ) (v : ℕ → ℕ),
      wordShift (j * 2 ^ k) (wordMu^[k] v) = wordMu^[k] (wordShift j v)
  | 0, j, v => by simp
  | k + 1, j, v => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show j * 2 ^ (k + 1) = 2 * (j * 2 ^ k) by ring,
      wordShift_two_mul_wordMu, wordShift_pow_two_wordMu_iter k j v]

private lemma desubst_iter_of_aperiodic_tmLex {u : ℕ → ℕ} (hu : IsBinWord u)
    (hap : IsAperiodicWord u) (hlex : SatisfiesTMLexBound u) :
    ∀ k : ℕ, ∃ (S : ℕ) (v : ℕ → ℕ),
      IsBinWord v ∧ wordShift S u = wordMu^[k] v ∧ IsAperiodicWord v ∧ SatisfiesTMLexBound v
  | 0 => ⟨0, u, hu, by funext j; simp [wordShift], hap, hlex⟩
  | k + 1 => by
    obtain ⟨S_k, v_k, hv_bin, hv_eq, hv_ap, hv_lex⟩ :=
      desubst_iter_of_aperiodic_tmLex hu hap hlex k
    obtain ⟨S₁, v', hv'_bin, hv'_eq, hv'_ap, hv'_lex⟩ :=
      desubst_once_of_aperiodic_tmLex hv_bin hv_ap hv_lex
    refine ⟨S_k + S₁ * 2 ^ k, v', hv'_bin, ?_, hv'_ap, hv'_lex⟩
    rw [← wordShift_comp, hv_eq, wordShift_pow_two_wordMu_iter k S₁ v_k, hv'_eq,
      Function.iterate_succ_apply]

private lemma wordMu_iter_thueMorseBit : ∀ k : ℕ, wordMu^[k] thueMorseBit = thueMorseBit
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', wordMu_iter_thueMorseBit k, wordMu_thueMorseBit]

private lemma wordMu_iter_prefix_eq_of_zero :
    ∀ (k : ℕ) (u v : ℕ → ℕ), u 0 = v 0 →
      ∀ i < 2 ^ k, (wordMu^[k] u) i = (wordMu^[k] v) i
  | 0, u, v, h0, i, hi => by
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    exact h0
  | k + 1, u, v, h0, i, hi => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hprev := wordMu_iter_prefix_eq_of_zero k u v h0
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · rw [wordMu_two_mul, wordMu_two_mul]
      exact hprev m (by rw [pow_succ] at hi; omega)
    · rw [wordMu_two_mul_add_one, wordMu_two_mul_add_one,
        hprev m (by rw [pow_succ] at hi; omega)]

private lemma wordMu_iter_two_block_eq :
    ∀ (k : ℕ) (u v : ℕ → ℕ), u 0 = v 0 → u 1 = v 1 →
      ∀ i < 2 * 2 ^ k, (wordMu^[k] u) i = (wordMu^[k] v) i
  | 0, u, v, h0, h1, i, hi => by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact h0
    · exact h1
  | k + 1, u, v, h0, h1, i, hi => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hprev := wordMu_iter_two_block_eq k u v h0 h1
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · rw [wordMu_two_mul, wordMu_two_mul]
      exact hprev m (by rw [pow_succ] at hi; omega)
    · rw [wordMu_two_mul_add_one, wordMu_two_mul_add_one,
        hprev m (by rw [pow_succ] at hi; omega)]

private lemma fract_sixteen_mul_fract (y : ℝ) :
    Int.fract (16 * y) = Int.fract (16 * Int.fract y) := by
  have hy : 16 * y = 16 * Int.fract y + (((16 : ℤ) * ⌊y⌋ : ℤ) : ℝ) := by
    have hf := Int.floor_add_fract y
    push_cast
    linarith
  rw [hy, Int.fract_add_intCast]

private lemma fract_pow_succ_mul (x : ℝ) (n : ℕ) :
    Int.fract ((16 : ℝ) ^ (n + 1) * x) = Int.fract (16 * Int.fract ((16 : ℝ) ^ n * x)) := by
  rw [pow_succ', mul_assoc, fract_sixteen_mul_fract]

private lemma irrational_word_of_avoid_lt_sixteenth (x : ℝ) (hx : Irrational x)
    (τ' : ℝ) (hτ'_lt : τ' < 1 / 16) (N₀ : ℕ)
    (havoid : ∀ k : ℕ, Int.fract ((16 : ℝ) ^ (N₀ + k) * x) ∉ Set.Ioo τ' (1 - τ')) :
    ∃ u : ℕ → ℕ, IsBinWord u ∧ IsAperiodicWord u ∧
      (∀ k : ℕ, Int.fract ((16 : ℝ) ^ (N₀ + k) * x) = tmHexVal (wordShift k u)) ∧
      (∀ k : ℕ, (u k = 0 → Int.fract ((16 : ℝ) ^ (N₀ + k) * x) ∈ Set.Ioc 0 τ') ∧
        (u k = 1 → Int.fract ((16 : ℝ) ^ (N₀ + k) * x) ∈ Set.Ico (1 - τ') 1)) := by
  let y : ℕ → ℝ := fun k => Int.fract ((16 : ℝ) ^ (N₀ + k) * x)
  have hy_step : ∀ k : ℕ, y (k + 1) = Int.fract (16 * y k) := by
    intro k
    dsimp [y]
    rw [show N₀ + (k + 1) = (N₀ + k) + 1 by omega, fract_pow_succ_mul]
  have hy_not_int_16 : ∀ k : ℕ, ∀ z : ℤ, 16 * y k ≠ (z : ℝ) := by
    intro k z hz
    have hpow_ne : ((16 : ℝ) ^ (N₀ + k + 1)) ≠ 0 := by positivity
    apply hx
    refine ⟨((16 * ⌊(16 : ℝ) ^ (N₀ + k) * x⌋ + z : ℤ) : ℚ) / (16 : ℚ) ^ (N₀ + k + 1), ?_⟩
    push_cast
    apply (div_eq_iff hpow_ne).mpr
    have hfl := Int.floor_add_fract ((16 : ℝ) ^ (N₀ + k) * x)
    dsimp [y] at hz
    rw [pow_succ']
    linarith
  have hy_dichot : ∀ k : ℕ, (0 < y k ∧ y k ≤ τ') ∨ (1 - τ' ≤ y k ∧ y k < 1) := by
    intro k
    have hout := havoid k
    dsimp [y] at hout ⊢
    have h0 : 0 < Int.fract ((16 : ℝ) ^ (N₀ + k) * x) := by
      rcases eq_or_lt_of_le (Int.fract_nonneg ((16 : ℝ) ^ (N₀ + k) * x)) with heq | hlt
      · exfalso
        apply hy_not_int_16 k 0
        dsimp [y]
        rw [← heq]
        norm_num
      · exact hlt
    have h1 := Int.fract_lt_one ((16 : ℝ) ^ (N₀ + k) * x)
    by_cases hlo : Int.fract ((16 : ℝ) ^ (N₀ + k) * x) ≤ τ'
    · exact Or.inl ⟨h0, hlo⟩
    · right
      refine ⟨?_, h1⟩
      by_contra hlt_hi
      push Not at hlo hlt_hi
      exact hout ⟨hlo, hlt_hi⟩
  let u : ℕ → ℕ := fun k => if y k < 1 / 16 then 0 else 1
  have hu_bin : IsBinWord u := by
    intro k
    dsimp [u]
    split_ifs <;> omega
  have hu_sides : ∀ k : ℕ,
      (u k = 0 → y k ∈ Set.Ioc 0 τ') ∧ (u k = 1 → y k ∈ Set.Ico (1 - τ') 1) := by
    intro k
    rcases hy_dichot k with ⟨hpos, hlo⟩ | ⟨hhi, hlt1⟩
    · have hlt16 : y k < 1 / 16 := lt_of_le_of_lt hlo hτ'_lt
      have huk : u k = 0 := by simp [u]; linarith
      exact ⟨fun _ => ⟨hpos, hlo⟩, fun h1 => by omega⟩
    · have hgt16 : ¬ y k < 1 / 16 := by linarith
      have huk : u k = 1 := by simp [u]; linarith
      exact ⟨fun h0 => by omega, fun _ => ⟨hhi, hlt1⟩⟩
  have hy_rec : ∀ k : ℕ, y k = wordHexTerm u k * (16 : ℝ) ^ k + y (k + 1) / 16 := by
    intro k
    rcases hy_dichot k with ⟨hpos, hlo⟩ | ⟨hhi, hlt1⟩
    · have hlt16 : y k < 1 / 16 := lt_of_le_of_lt hlo hτ'_lt
      have huk : u k = 0 := by simp [u]; linarith
      have h16y : y (k + 1) = 16 * y k := by
        rw [hy_step k]
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      unfold wordHexTerm
      rw [huk, h16y]
      simp
    · have hgt16 : ¬ y k < 1 / 16 := by linarith
      have huk : u k = 1 := by simp [u]; linarith
      have h15 : (15 : ℝ) / 16 < y k := by linarith
      have h16y : y (k + 1) = 16 * y k - 15 := by
        rw [hy_step k]
        apply Int.fract_eq_iff.mpr
        refine ⟨by linarith, by linarith, 15, ?_⟩
        push_cast
        ring
      unfold wordHexTerm
      rw [huk, h16y]
      have hpow : (16 : ℝ) ^ (k + 1) = (16 : ℝ) ^ k * 16 := by rw [pow_succ]
      have h16k : ((16 : ℝ) ^ k) ≠ 0 := by positivity
      rw [hpow]
      field_simp
      ring
  have hy_finite : ∀ k m : ℕ,
      y k = (∑ j ∈ Finset.range m, wordHexTerm (wordShift k u) j) +
        y (k + m) / (16 : ℝ) ^ m := by
    intro k m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ih, Finset.sum_range_succ]
      have hrec := hy_rec (k + m)
      have hterm : wordHexTerm (wordShift k u) m =
          wordHexTerm u (k + m) * (16 : ℝ) ^ k := by
        unfold wordHexTerm wordShift
        have hpow : (16 : ℝ) ^ (k + m + 1) = (16 : ℝ) ^ k * (16 : ℝ) ^ (m + 1) := by
          rw [← pow_add, Nat.add_assoc]
        have h16k : ((16 : ℝ) ^ k) ≠ 0 := by positivity
        rw [hpow]
        field_simp
      have hstep : y (k + m) / (16 : ℝ) ^ m =
          wordHexTerm (wordShift k u) m + y (k + (m + 1)) / (16 : ℝ) ^ (m + 1) := by
        rw [hterm, show k + (m + 1) = k + m + 1 by omega, hrec, pow_succ]
        have h16m : ((16 : ℝ) ^ m) ≠ 0 := by positivity
        unfold wordHexTerm
        have hpow2 : (16 : ℝ) ^ (k + m + 1) = (16 : ℝ) ^ k * (16 : ℝ) ^ m * 16 := by
          rw [← pow_add, pow_succ]
        have h16k : ((16 : ℝ) ^ k) ≠ 0 := by positivity
        rw [hpow2]
        field_simp
        ring
      linarith
  have hy_eq_val : ∀ k : ℕ, y k = tmHexVal (wordShift k u) := by
    intro k
    by_contra hne
    have hpos : 0 < |y k - tmHexVal (wordShift k u)| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt
      (1 / |y k - tmHexVal (wordShift k u)|) (by norm_num : (1 : ℝ) < 16)
    have hlt_pow : 1 / (16 : ℝ) ^ m < |y k - tmHexVal (wordShift k u)| := by
      have hp : 0 < (16 : ℝ) ^ m := by positivity
      exact (div_lt_iff₀ hp).mpr (by have := (div_lt_iff₀ hpos).mp hm; linarith)
    have hdiff_le : |y k - tmHexVal (wordShift k u)| ≤ 1 / (16 : ℝ) ^ m := by
      have hf := hy_finite k m
      have hs := tmHexVal_split (isBinWord_shift hu_bin k) m
      have hy_nn : 0 ≤ y (k + m) / (16 : ℝ) ^ m :=
        div_nonneg (Int.fract_nonneg _) (by positivity)
      have hy_le : y (k + m) / (16 : ℝ) ^ m ≤ 1 / (16 : ℝ) ^ m :=
        div_le_div_of_nonneg_right (Int.fract_lt_one _).le (by positivity)
      have hw_nn : 0 ≤ tmHexVal (wordShift m (wordShift k u)) / (16 : ℝ) ^ m :=
        div_nonneg (tmHexVal_nonneg _) (by positivity)
      have hw_le : tmHexVal (wordShift m (wordShift k u)) / (16 : ℝ) ^ m ≤ 1 / (16 : ℝ) ^ m :=
        div_le_div_of_nonneg_right
          (tmHexVal_le_one (isBinWord_shift (isBinWord_shift hu_bin k) m)) (by positivity)
      rw [abs_le]
      constructor <;> linarith
    linarith
  have hu_ap : IsAperiodicWord u := by
    rintro ⟨K, P, hP0, hper⟩
    have hshift_eq : wordShift (K + P) u = wordShift K u := by
      funext j
      unfold wordShift
      rw [show K + P + j = (K + j) + P by omega]
      exact hper (K + j) (Nat.le_add_right K j)
    have hy_same : y (K + P) = y K := by
      rw [hy_eq_val (K + P), hy_eq_val K, hshift_eq]
    dsimp [y] at hy_same
    have hfl1 := Int.floor_add_fract ((16 : ℝ) ^ (N₀ + (K + P)) * x)
    have hfl2 := Int.floor_add_fract ((16 : ℝ) ^ (N₀ + K) * x)
    have hpow_lt : (16 : ℝ) ^ (N₀ + K) < (16 : ℝ) ^ (N₀ + (K + P)) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    have hdiff_ne : ((16 : ℝ) ^ (N₀ + (K + P)) - (16 : ℝ) ^ (N₀ + K)) ≠ 0 := by linarith
    apply hx
    refine ⟨((⌊(16 : ℝ) ^ (N₀ + (K + P)) * x⌋ - ⌊(16 : ℝ) ^ (N₀ + K) * x⌋ : ℤ) : ℚ) /
        ((16 : ℚ) ^ (N₀ + (K + P)) - (16 : ℚ) ^ (N₀ + K)), ?_⟩
    push_cast
    apply (div_eq_iff hdiff_ne).mpr
    linarith
  exact ⟨u, hu_bin, hu_ap, hy_eq_val, hu_sides⟩

private lemma irrational_word_of_avoid_thueMorse (x : ℝ) (hx : Irrational x) (N₀ : ℕ)
    (havoid : ∀ k : ℕ,
      Int.fract ((16 : ℝ) ^ (N₀ + k) * x) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)) :
    ∃ u : ℕ → ℕ, IsBinWord u ∧ IsAperiodicWord u ∧ SatisfiesTMLexBound u ∧
      (∀ k : ℕ, Int.fract ((16 : ℝ) ^ (N₀ + k) * x) = tmHexVal (wordShift k u)) ∧
      (∀ k : ℕ, (u k = 0 → Int.fract ((16 : ℝ) ^ (N₀ + k) * x) ∈ Set.Ioc 0 thueMorseHexConst) ∧
        (u k = 1 → Int.fract ((16 : ℝ) ^ (N₀ + k) * x) ∈ Set.Ico (1 - thueMorseHexConst) 1)) := by
  have htm_lt : thueMorseHexConst < 1 / 16 := by
    have hb := thueMorseHexConst_rational_brackets
    linarith
  obtain ⟨u, hu_bin, hu_ap, hy_eq, hu_sides⟩ :=
    irrational_word_of_avoid_lt_sixteenth x hx thueMorseHexConst htm_lt N₀ havoid
  refine ⟨u, hu_bin, hu_ap, ?_, hy_eq, hu_sides⟩
  intro k
  constructor
  · intro h0
    rw [← tmHexVal_le_iff_wordLexLe (isBinWord_shift hu_bin k) isBinWord_thueMorseBit,
      tmHexVal_thueMorseBit, ← hy_eq k]
    exact ((hu_sides k).1 h0).2
  · intro h1
    rw [← tmHexVal_le_iff_wordLexLe (isBinWord_comp _) isBinWord_thueMorseBit,
      tmHexVal_thueMorseBit, tmHexVal_comp (isBinWord_shift hu_bin k), ← hy_eq k]
    have hhi := ((hu_sides k).2 h1).1
    linarith

/-- Balanced `{0, F}` pair-alternation, `≤ 2` run-length bound, and exact `L` / `L` occupancy
across every `[M₁, M₁ + 2 L)` window for any irrational `x` eventually avoiding
`Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)`. -/
theorem irrational_critical_avoidance_pair_alternation_and_occupancy
    (x : ℝ) (hx : Irrational x)
    (havoid : ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Int.fract ((16 : ℝ) ^ n * x) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)) :
    ∃ M₁ : ℕ,
      (∀ j : ℕ,
        (Int.fract ((16 : ℝ) ^ (M₁ + 2 * j) * x) ∈ Set.Ioc 0 thueMorseHexConst ∧
          Int.fract ((16 : ℝ) ^ (M₁ + 2 * j + 1) * x) ∈ Set.Ico (1 - thueMorseHexConst) 1) ∨
        (Int.fract ((16 : ℝ) ^ (M₁ + 2 * j) * x) ∈ Set.Ico (1 - thueMorseHexConst) 1 ∧
          Int.fract ((16 : ℝ) ^ (M₁ + 2 * j + 1) * x) ∈ Set.Ioc 0 thueMorseHexConst)) ∧
      (∀ n ≥ M₁,
        (∃ i < 3, Int.fract ((16 : ℝ) ^ (n + i) * x) ∈ Set.Ioc 0 thueMorseHexConst) ∧
        (∃ i < 3, Int.fract ((16 : ℝ) ^ (n + i) * x) ∈ Set.Ico (1 - thueMorseHexConst) 1)) ∧
      (∀ L : ℕ,
        ((Finset.range (2 * L)).filter
          (fun i => Int.fract ((16 : ℝ) ^ (M₁ + i) * x) ≤ thueMorseHexConst)).card = L ∧
        ((Finset.range (2 * L)).filter
          (fun i => 1 - thueMorseHexConst ≤ Int.fract ((16 : ℝ) ^ (M₁ + i) * x))).card = L) := by
  obtain ⟨N₀, hN₀⟩ := havoid
  obtain ⟨u, hu_bin, hu_ap, hu_lex, _, hu_sides⟩ :=
    irrational_word_of_avoid_thueMorse x hx N₀ (fun k => hN₀ (N₀ + k) (Nat.le_add_right N₀ k))
  obtain ⟨S₁, v₁, hv₁_bin, hv₁_eq, _, _⟩ :=
    desubst_once_of_aperiodic_tmLex hu_bin hu_ap hu_lex
  have htm_bounds := thueMorseHexConst_rational_brackets
  let M₁ : ℕ := N₀ + S₁
  have hpair : ∀ j : ℕ,
      (Int.fract ((16 : ℝ) ^ (M₁ + 2 * j) * x) ∈ Set.Ioc 0 thueMorseHexConst ∧
        Int.fract ((16 : ℝ) ^ (M₁ + 2 * j + 1) * x) ∈ Set.Ico (1 - thueMorseHexConst) 1) ∨
      (Int.fract ((16 : ℝ) ^ (M₁ + 2 * j) * x) ∈ Set.Ico (1 - thueMorseHexConst) 1 ∧
        Int.fract ((16 : ℝ) ^ (M₁ + 2 * j + 1) * x) ∈ Set.Ioc 0 thueMorseHexConst) := by
    intro j
    have hev : u (S₁ + 2 * j) = v₁ j := by
      have h := congrFun hv₁_eq (2 * j)
      simpa only [wordShift, wordMu_two_mul] using h
    have hodd : u (S₁ + (2 * j + 1)) = 1 - v₁ j := by
      have h := congrFun hv₁_eq (2 * j + 1)
      simpa only [wordShift, wordMu_two_mul_add_one] using h
    have hvj := hv₁_bin j
    rcases (show v₁ j = 0 ∨ v₁ j = 1 by omega) with h0 | h1
    · left
      have hu0 : u (S₁ + 2 * j) = 0 := by omega
      have hu1 : u (S₁ + (2 * j + 1)) = 1 := by omega
      have hs0 := (hu_sides (S₁ + 2 * j)).1 hu0
      have hs1 := (hu_sides (S₁ + (2 * j + 1))).2 hu1
      simpa only [M₁, show N₀ + (S₁ + 2 * j) = N₀ + S₁ + 2 * j by omega,
        show N₀ + (S₁ + (2 * j + 1)) = N₀ + S₁ + 2 * j + 1 by omega] using And.intro hs0 hs1
    · right
      have hu0 : u (S₁ + 2 * j) = 1 := by omega
      have hu1 : u (S₁ + (2 * j + 1)) = 0 := by omega
      have hs0 := (hu_sides (S₁ + 2 * j)).2 hu0
      have hs1 := (hu_sides (S₁ + (2 * j + 1))).1 hu1
      simpa only [M₁, show N₀ + (S₁ + 2 * j) = N₀ + S₁ + 2 * j by omega,
        show N₀ + (S₁ + (2 * j + 1)) = N₀ + S₁ + 2 * j + 1 by omega] using And.intro hs0 hs1
  refine ⟨M₁, hpair, ?_, ?_⟩
  · intro n hn
    rcases Nat.even_or_odd' (n - M₁) with ⟨j, hj | hj⟩
    · have hn_eq : n = M₁ + 2 * j := by omega
      rcases hpair j with ⟨hlo, hhi⟩ | ⟨hhi, hlo⟩
      · exact ⟨⟨0, by decide, by simpa [hn_eq] using hlo⟩,
          ⟨1, by decide, by simpa [hn_eq, Nat.add_assoc] using hhi⟩⟩
      · exact ⟨⟨1, by decide, by simpa [hn_eq, Nat.add_assoc] using hlo⟩,
          ⟨0, by decide, by simpa [hn_eq] using hhi⟩⟩
    · have hn1_eq : n + 1 = M₁ + 2 * (j + 1) := by omega
      have hn2_eq : n + 2 = M₁ + 2 * (j + 1) + 1 := by omega
      rcases hpair (j + 1) with ⟨hlo, hhi⟩ | ⟨hhi, hlo⟩
      · exact ⟨⟨1, by decide, by rwa [hn1_eq]⟩, ⟨2, by decide, by rwa [hn2_eq]⟩⟩
      · exact ⟨⟨2, by decide, by rwa [hn2_eq]⟩, ⟨1, by decide, by rwa [hn1_eq]⟩⟩
  · intro L
    induction L with
    | zero => simp
    | succ L ih =>
      have hsplit_range : Finset.range (2 * (L + 1)) =
          insert (2 * L + 1) (insert (2 * L) (Finset.range (2 * L))) := by
        rw [show 2 * (L + 1) = (2 * L + 1) + 1 by omega, Finset.range_add_one,
          Finset.range_add_one]
      have hnot1 : (2 * L) ∉ (Finset.range (2 * L)).filter
          (fun j => Int.fract ((16 : ℝ) ^ (M₁ + j) * x) ≤ thueMorseHexConst) := by simp
      have hnot1_hi : (2 * L) ∉ (Finset.range (2 * L)).filter
          (fun j => 1 - thueMorseHexConst ≤ Int.fract ((16 : ℝ) ^ (M₁ + j) * x)) := by simp
      have hnot2 : (2 * L + 1) ∉ (Finset.range (2 * L)).filter
          (fun j => Int.fract ((16 : ℝ) ^ (M₁ + j) * x) ≤ thueMorseHexConst) := by
        intro hm; have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1; omega
      have hnot2_hi : (2 * L + 1) ∉ (Finset.range (2 * L)).filter
          (fun j => 1 - thueMorseHexConst ≤ Int.fract ((16 : ℝ) ^ (M₁ + j) * x)) := by
        intro hm; have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1; omega
      rw [hsplit_range]
      rcases hpair L with ⟨hlo, hhi⟩ | ⟨hhi, hlo⟩
      · have hp0_lo : Int.fract ((16 : ℝ) ^ (M₁ + 2 * L) * x) ≤ thueMorseHexConst := hlo.2
        have hp1_nlo : ¬ Int.fract ((16 : ℝ) ^ (M₁ + (2 * L + 1)) * x) ≤ thueMorseHexConst := by
          have := hhi.1
          rw [show M₁ + (2 * L + 1) = M₁ + 2 * L + 1 by omega]
          linarith
        have hp0_nhi : ¬ 1 - thueMorseHexConst ≤ Int.fract ((16 : ℝ) ^ (M₁ + 2 * L) * x) := by
          have := hlo.2
          linarith
        have hp1_hi : 1 - thueMorseHexConst ≤ Int.fract ((16 : ℝ) ^ (M₁ + (2 * L + 1)) * x) := by
          rw [show M₁ + (2 * L + 1) = M₁ + 2 * L + 1 by omega]
          exact hhi.1
        constructor
        · simp only [Finset.filter_insert, hp1_nlo, ↓reduceIte, hp0_lo]
          rw [Finset.card_insert_of_notMem hnot1, ih.1]
        · simp only [Finset.filter_insert, hp1_hi, ↓reduceIte, hp0_nhi]
          rw [Finset.card_insert_of_notMem hnot2_hi, ih.2]
      · have hp0_nlo : ¬ Int.fract ((16 : ℝ) ^ (M₁ + 2 * L) * x) ≤ thueMorseHexConst := by
          have := hhi.1; linarith
        have hp1_lo : Int.fract ((16 : ℝ) ^ (M₁ + (2 * L + 1)) * x) ≤ thueMorseHexConst := by
          rw [show M₁ + (2 * L + 1) = M₁ + 2 * L + 1 by omega]; exact hlo.2
        have hp0_hi : 1 - thueMorseHexConst ≤ Int.fract ((16 : ℝ) ^ (M₁ + 2 * L) * x) := hhi.1
        have hp1_nhi :
            ¬ 1 - thueMorseHexConst ≤ Int.fract ((16 : ℝ) ^ (M₁ + (2 * L + 1)) * x) := by
          have := hlo.2
          rw [show M₁ + (2 * L + 1) = M₁ + 2 * L + 1 by omega]
          linarith
        constructor
        · simp only [Finset.filter_insert, hp1_lo, ↓reduceIte, hp0_nlo]
          rw [Finset.card_insert_of_notMem hnot2, ih.1]
        · simp only [Finset.filter_insert, hp1_nhi, ↓reduceIte, hp0_hi]
          rw [Finset.card_insert_of_notMem hnot1_hi, ih.2]

/-- `lacunaryHexZeroFConst` (`15 ∑_{r ≥ 1} 16 ^ (-r ^ 2)`) permanently avoids
`Set.Ioo (1 / 16) (15 / 16)` across all `n : ℕ`, yet visits the critical Thue–Morse interval
`Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)` cofinally. -/
theorem lacunaryHexZeroFConst_avoid_one_sixteenth_and_visit_thueMorse :
    (∀ n : ℕ, Int.fract ((16 : ℝ) ^ n * lacunaryHexZeroFConst) ∉
      Set.Ioo (1 / 16 : ℝ) (15 / 16)) ∧
    (∀ N : ℕ, ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * lacunaryHexZeroFConst) ∈
      Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)) := by
  let g : ℕ → ℝ := fun r => (15 : ℝ) / (16 : ℝ) ^ ((r + 1) ^ 2)
  have hg_nn : ∀ r : ℕ, 0 ≤ g r := fun r => by dsimp [g]; positivity
  have hsq_ge : ∀ r : ℕ, r + 1 ≤ (r + 1) ^ 2 := fun r => Nat.le_self_pow (by decide) (r + 1)
  have hg_le : ∀ r : ℕ, g r ≤ (15 : ℝ) / (16 : ℝ) ^ (r + 1) := by
    intro r
    dsimp [g]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (hsq_ge r)
  have hg_sum : Summable g :=
    Summable.of_nonneg_of_le hg_nn hg_le summable_fifteen_div_sixteen_pow
  have htail_bound : ∀ (n m : ℕ), n < (m + 1) ^ 2 →
      0 < ∑' j : ℕ, (16 : ℝ) ^ n * g (j + m) ∧
      (∑' j : ℕ, (16 : ℝ) ^ n * g (j + m)) ≤
        (16 : ℝ) ^ n / (16 : ℝ) ^ ((m + 1) ^ 2 - 1) := by
    intro n m hnm
    let f_sh : ℕ → ℝ := fun j => (16 : ℝ) ^ n * g (j + m)
    have hf_sum : Summable f_sh :=
      (hg_sum.comp_injective (add_left_injective m)).mul_left ((16 : ℝ) ^ n)
    have hf0_pos : 0 < f_sh 0 := by dsimp [f_sh, g]; positivity
    have hpos : 0 < ∑' j : ℕ, f_sh j :=
      lt_of_lt_of_le hf0_pos (hf_sum.le_tsum 0 (fun j _ => mul_nonneg (by positivity) (hg_nn _)))
    let maj : ℕ → ℝ := fun k => ((16 : ℝ) ^ n / (16 : ℝ) ^ ((m + 1) ^ 2 - 1)) *
      ((15 : ℝ) / (16 : ℝ) ^ (k + 1))
    have hmaj_hasSum : HasSum maj ((16 : ℝ) ^ n / (16 : ℝ) ^ ((m + 1) ^ 2 - 1)) := by
      simpa only [maj, mul_one] using
        hasSum_fifteen_div_sixteen_pow.mul_left ((16 : ℝ) ^ n / (16 : ℝ) ^ ((m + 1) ^ 2 - 1))
    have hsq_mono : ∀ j : ℕ, (m + 1) ^ 2 + j ≤ (j + m + 1) ^ 2 := by
      intro j
      have hexp : (j + m + 1) ^ 2 = (m + 1) ^ 2 + j * (j + 2 * m + 2) := by ring
      have hmul : j * 1 ≤ j * (j + 2 * m + 2) := Nat.mul_le_mul_left j (by omega)
      omega
    have hle_maj : ∀ j : ℕ, f_sh j ≤ maj j := by
      intro j
      dsimp [f_sh, g, maj]
      have hexp1 : ((m + 1) ^ 2 - 1) + (j + 1) = (m + 1) ^ 2 + j := by
        have := hsq_ge m; omega
      have hrew : ((16 : ℝ) ^ n / (16 : ℝ) ^ ((m + 1) ^ 2 - 1)) *
          ((15 : ℝ) / (16 : ℝ) ^ (j + 1)) =
          (16 : ℝ) ^ n * ((15 : ℝ) / (16 : ℝ) ^ ((m + 1) ^ 2 + j)) := by
        rw [div_mul_div_comm, ← pow_add, hexp1]
        ring
      rw [hrew]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (hsq_mono j)
    exact ⟨hpos, le_trans (hf_sum.tsum_le_tsum hle_maj hmaj_hasSum.summable)
      (le_of_eq hmaj_hasSum.tsum_eq)⟩
  have hfract_decomp : ∀ (n m : ℕ), (∀ r < m, (r + 1) ^ 2 ≤ n) → n < (m + 1) ^ 2 →
      (∑' j : ℕ, (16 : ℝ) ^ n * g (j + m)) < 1 →
      Int.fract ((16 : ℝ) ^ n * lacunaryHexZeroFConst) =
        ∑' j : ℕ, (16 : ℝ) ^ n * g (j + m) := by
    intro n m hpre hpost hlt1
    have hsplit : lacunaryHexZeroFConst = (∑ r ∈ Finset.range m, g r) + ∑' j : ℕ, g (j + m) := by
      unfold lacunaryHexZeroFConst
      exact (hg_sum.sum_add_tsum_nat_add m).symm
    have hint : ∃ M : ℕ, (16 : ℝ) ^ n * (∑ r ∈ Finset.range m, g r) = (M : ℝ) := by
      refine ⟨∑ r ∈ Finset.range m, 15 * 16 ^ (n - (r + 1) ^ 2), ?_⟩
      rw [Finset.mul_sum, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hle_n := hpre r (Finset.mem_range.mp hr)
      dsimp [g]
      push_cast
      have hpow : (16 : ℝ) ^ n = (16 : ℝ) ^ (n - (r + 1) ^ 2) * (16 : ℝ) ^ ((r + 1) ^ 2) := by
        rw [← pow_add, Nat.sub_add_cancel hle_n]
      have hden : ((16 : ℝ) ^ ((r + 1) ^ 2)) ≠ 0 := by positivity
      rw [hpow]
      field_simp
    obtain ⟨M, hM⟩ := hint
    have hmul_tsum : (16 : ℝ) ^ n * (∑' j : ℕ, g (j + m)) = ∑' j : ℕ, (16 : ℝ) ^ n * g (j + m) :=
      tsum_mul_left.symm
    have htot : (16 : ℝ) ^ n * lacunaryHexZeroFConst =
        (∑' j : ℕ, (16 : ℝ) ^ n * g (j + m)) + ((M : ℤ) : ℝ) := by
      rw [hsplit, mul_add, hM, hmul_tsum, Int.cast_natCast, add_comm]
    rw [htot, Int.fract_add_intCast]
    exact Int.fract_eq_self.mpr ⟨(htail_bound n m hpost).1.le, hlt1⟩
  have hsq_hit : ∀ m : ℕ,
      (15 / 16 : ℝ) < Int.fract ((16 : ℝ) ^ ((m + 1) ^ 2 - 1) * lacunaryHexZeroFConst) ∧
      (1 ≤ m → Int.fract ((16 : ℝ) ^ ((m + 1) ^ 2 - 1) * lacunaryHexZeroFConst) ≤
        61441 / 65536) := by
    intro m
    let n : ℕ := (m + 1) ^ 2 - 1
    have hn_lt : n < (m + 1) ^ 2 := by dsimp [n]; have := hsq_ge m; omega
    have hpre : ∀ r < m, (r + 1) ^ 2 ≤ n := by
      intro r hr
      dsimp [n]
      have hstrict : (r + 1) ^ 2 < (m + 1) ^ 2 := by nlinarith
      omega
    have hsplit_one : (∑' j : ℕ, (16 : ℝ) ^ n * g (j + m)) =
        (15 : ℝ) / 16 + ∑' j : ℕ, (16 : ℝ) ^ n * g (j + (m + 1)) := by
      have hsum_sh : Summable (fun j : ℕ => (16 : ℝ) ^ n * g (j + m)) :=
        (hg_sum.comp_injective (add_left_injective m)).mul_left ((16 : ℝ) ^ n)
      rw [← hsum_sh.sum_add_tsum_nat_add 1, Finset.sum_range_one]
      have h0 : (16 : ℝ) ^ n * g (0 + m) = (15 : ℝ) / 16 := by
        dsimp [g, n]
        rw [Nat.zero_add]
        have h1 : (m + 1) ^ 2 = ((m + 1) ^ 2 - 1) + 1 := by have := hsq_ge m; omega
        conv_rhs =>
          rw [← mul_div_mul_left (15 : ℝ) 16
            (by positivity : (16 : ℝ) ^ ((m + 1) ^ 2 - 1) ≠ 0)]
        rw [← pow_succ, ← h1]
        ring
      rw [h0]
      congr 1
      exact tsum_congr (fun j => by congr 2; omega)
    have hsq_step : (m + 2) ^ 2 = (m + 1) ^ 2 + 2 * m + 3 := by ring
    have hn_lt_next : n < (m + 2) ^ 2 := by dsimp [n]; have := hsq_ge m; omega
    obtain ⟨hrem_pos, hrem_le⟩ := htail_bound n (m + 1) hn_lt_next
    have hrem_4096 : (16 : ℝ) ^ n / (16 : ℝ) ^ ((m + 2) ^ 2 - 1) ≤ 1 / 4096 := by
      have hexp_gap : n + 3 ≤ (m + 2) ^ 2 - 1 := by dsimp [n]; have := hsq_ge m; omega
      have hpow_le : (16 : ℝ) ^ (n + 3) ≤ (16 : ℝ) ^ ((m + 2) ^ 2 - 1) :=
        pow_le_pow_right₀ (by norm_num) hexp_gap
      have h1 : (16 : ℝ) ^ n / (16 : ℝ) ^ ((m + 2) ^ 2 - 1) ≤
          (16 : ℝ) ^ n / (16 : ℝ) ^ (n + 3) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
      have h2 : (16 : ℝ) ^ n / (16 : ℝ) ^ (n + 3) = 1 / 4096 := by
        rw [pow_add]
        have hne : ((16 : ℝ) ^ n) ≠ 0 := by positivity
        field_simp
        norm_num
      linarith
    have hlt1 : (∑' j : ℕ, (16 : ℝ) ^ n * g (j + m)) < 1 := by linarith
    rw [hfract_decomp n m hpre hn_lt hlt1]
    refine ⟨by linarith, fun hm1 => ?_⟩
    have hexp_gap4 : n + 4 ≤ (m + 2) ^ 2 - 1 := by dsimp [n]; have := hsq_ge m; omega
    have hpow_le4 : (16 : ℝ) ^ (n + 4) ≤ (16 : ℝ) ^ ((m + 2) ^ 2 - 1) :=
      pow_le_pow_right₀ (by norm_num) hexp_gap4
    have h1 : (16 : ℝ) ^ n / (16 : ℝ) ^ ((m + 2) ^ 2 - 1) ≤
        (16 : ℝ) ^ n / (16 : ℝ) ^ (n + 4) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le4
    have h2 : (16 : ℝ) ^ n / (16 : ℝ) ^ (n + 4) = 1 / 65536 := by
      rw [pow_add]
      have hne : ((16 : ℝ) ^ n) ≠ 0 := by positivity
      field_simp
      norm_num
    linarith
  refine ⟨?_, ?_⟩
  · intro n
    have hex_gt : ∃ m : ℕ, n < (m + 1) ^ 2 := ⟨n, by nlinarith⟩
    let m := Nat.find hex_gt
    have hm_gt : n < (m + 1) ^ 2 := Nat.find_spec hex_gt
    have hpre : ∀ r < m, (r + 1) ^ 2 ≤ n := by
      intro r hr
      by_contra hnot
      push Not at hnot
      exact Nat.find_min hex_gt hr hnot
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_gt) with heq_sq | hlt_sq
    · have hn_eq : n = (m + 1) ^ 2 - 1 := by omega
      rw [hn_eq]
      have hmem := hsq_hit m
      intro hbad
      linarith [hmem.1, hbad.2]
    · have hn_plus2 : n + 2 ≤ (m + 1) ^ 2 := hlt_sq
      have hsplit_one : (∑' j : ℕ, (16 : ℝ) ^ n * g (j + m)) =
          (16 : ℝ) ^ n * g m + ∑' j : ℕ, (16 : ℝ) ^ n * g (j + (m + 1)) := by
        have hsum_sh : Summable (fun j : ℕ => (16 : ℝ) ^ n * g (j + m)) :=
          (hg_sum.comp_injective (add_left_injective m)).mul_left ((16 : ℝ) ^ n)
        rw [← hsum_sh.sum_add_tsum_nat_add 1, Finset.sum_range_one, Nat.zero_add]
        congr 1
        exact tsum_congr (fun j => by congr 2; omega)
      have hfirst_le : (16 : ℝ) ^ n * g m ≤ (15 : ℝ) / 256 := by
        dsimp [g]
        have hpow_le : (16 : ℝ) ^ (n + 2) ≤ (16 : ℝ) ^ ((m + 1) ^ 2) :=
          pow_le_pow_right₀ (by norm_num) hn_plus2
        have h1 : (16 : ℝ) ^ n * ((15 : ℝ) / (16 : ℝ) ^ ((m + 1) ^ 2)) ≤
            (16 : ℝ) ^ n * ((15 : ℝ) / (16 : ℝ) ^ (n + 2)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_le) (by positivity)
        have h2 : (16 : ℝ) ^ n * ((15 : ℝ) / (16 : ℝ) ^ (n + 2)) = (15 : ℝ) / 256 := by
          rw [pow_add]
          have hne : ((16 : ℝ) ^ n) ≠ 0 := by positivity
          field_simp
          norm_num
        linarith
      have hsq_step : (m + 2) ^ 2 = (m + 1) ^ 2 + 2 * m + 3 := by ring
      have hn_lt_next : n < (m + 2) ^ 2 := by omega
      obtain ⟨_, hrem_le⟩ := htail_bound n (m + 1) hn_lt_next
      have hrem_4096 : (16 : ℝ) ^ n / (16 : ℝ) ^ ((m + 2) ^ 2 - 1) ≤ 1 / 4096 := by
        have hexp_gap : n + 3 ≤ (m + 2) ^ 2 - 1 := by omega
        have hpow_le : (16 : ℝ) ^ (n + 3) ≤ (16 : ℝ) ^ ((m + 2) ^ 2 - 1) :=
          pow_le_pow_right₀ (by norm_num) hexp_gap
        have h1 : (16 : ℝ) ^ n / (16 : ℝ) ^ ((m + 2) ^ 2 - 1) ≤
            (16 : ℝ) ^ n / (16 : ℝ) ^ (n + 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
        have h2 : (16 : ℝ) ^ n / (16 : ℝ) ^ (n + 3) = 1 / 4096 := by
          rw [pow_add]
          have hne : ((16 : ℝ) ^ n) ≠ 0 := by positivity
          field_simp
          norm_num
        linarith
      have htot_lt16 : (∑' j : ℕ, (16 : ℝ) ^ n * g (j + m)) < 1 / 16 := by linarith
      rw [hfract_decomp n m hpre hm_gt (by linarith)]
      intro hbad
      linarith [hbad.1]
  · intro N
    have hN_sq : (N + 2) ^ 2 = N * N + 4 * N + 4 := by ring
    refine ⟨(N + 2) ^ 2 - 1, by omega, ?_⟩
    have hmem := hsq_hit (N + 1)
    have hmem_hi := hmem.2 (by omega)
    have htm := thueMorseHexConst_rational_brackets
    exact ⟨by linarith [htm.2.2.2.1, hmem.1], by linarith [htm.2.2.2.1, hmem_hi]⟩

/-- Necessary `Ω_TM` `ω`-limit consequences of irrational critical avoidance: every finite
`< 1 / 16` threshold orbit factor eventually belongs to the Thue–Morse factor language, and for
every `w ∈ Ω_TM`, `tmHexVal w` is a cofinal cluster point of `Int.fract (16 ^ n * x)`. -/
theorem irrational_critical_avoidance_omega_limit_tmSubshift
    (x : ℝ) (hx : Irrational x)
    (havoid : ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Int.fract ((16 : ℝ) ^ n * x) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)) :
    (∀ L : ℕ, ∃ M : ℕ, ∀ n ≥ M, ∃ p : ℕ, ∀ i < L,
      (Int.fract ((16 : ℝ) ^ (n + i) * x) < 1 / 16 ↔ thueMorseBit (p + i) = 0)) ∧
    (∀ w : ℕ → ℕ, isInTMSubshift w → ∀ ε > 0, ∀ N : ℕ,
      ∃ n ≥ N, |Int.fract ((16 : ℝ) ^ n * x) - tmHexVal w| < ε) := by
  obtain ⟨N₀, hN₀⟩ := havoid
  have htm_lt16 : thueMorseHexConst < 1 / 16 := by
    have hb := thueMorseHexConst_rational_brackets
    linarith
  obtain ⟨u, hu_bin, hu_ap, hu_lex, hy_eq, hu_sides⟩ :=
    irrational_word_of_avoid_thueMorse x hx N₀ (fun k => hN₀ (N₀ + k) (Nat.le_add_right N₀ k))
  have hu_iff : ∀ k : ℕ, Int.fract ((16 : ℝ) ^ (N₀ + k) * x) < 1 / 16 ↔ u k = 0 := by
    intro k
    have huk := hu_bin k
    rcases (show u k = 0 ∨ u k = 1 by omega) with h0 | h1
    · exact ⟨fun _ => h0, fun _ => lt_of_le_of_lt ((hu_sides k).1 h0).2 htm_lt16⟩
    · refine ⟨fun hlt => ?_, fun h0 => by omega⟩
      have hge := ((hu_sides k).2 h1).1
      linarith
  refine ⟨?_, ?_⟩
  · intro L
    obtain ⟨S_L, v_L, hv_bin, hv_eq, _, _⟩ :=
      desubst_iter_of_aperiodic_tmLex hu_bin hu_ap hu_lex L
    refine ⟨N₀ + S_L, ?_⟩
    intro n hn
    let q : ℕ := (n - (N₀ + S_L)) / 2 ^ L
    let r : ℕ := (n - (N₀ + S_L)) % 2 ^ L
    have hr_lt : r < 2 ^ L := Nat.mod_lt _ (by positivity)
    have hdiv_eq : n - (N₀ + S_L) = q * 2 ^ L + r := by
      dsimp [q, r]
      have h := (Nat.div_add_mod (n - (N₀ + S_L)) (2 ^ L)).symm
      linarith [mul_comm (2 ^ L) ((n - (N₀ + S_L)) / 2 ^ L)]
    have hpair_tm : ∃ m₀ : ℕ,
        thueMorseBit m₀ = v_L q ∧ thueMorseBit (m₀ + 1) = v_L (q + 1) := by
      have hv0 := hv_bin q
      have hv1 := hv_bin (q + 1)
      rcases (show v_L q = 0 ∨ v_L q = 1 by omega) with h0 | h1 <;>
        rcases (show v_L (q + 1) = 0 ∨ v_L (q + 1) = 1 by omega) with h0' | h1'
      · exact ⟨5, by rw [h0]; decide, by rw [h0']; decide⟩
      · exact ⟨0, by rw [h0]; decide, by rw [h1']; decide⟩
      · exact ⟨2, by rw [h1]; decide, by rw [h0']; decide⟩
      · exact ⟨1, by rw [h1]; decide, by rw [h1']; decide⟩
    obtain ⟨m₀, hm0, hm1⟩ := hpair_tm
    refine ⟨m₀ * 2 ^ L + r, ?_⟩
    intro i hi
    have hL_pow : L < 2 ^ L := Nat.lt_two_pow_self
    have hri_lt : r + i < 2 * 2 ^ L := by omega
    have hidx : n + i = N₀ + (S_L + (q * 2 ^ L + (r + i))) := by omega
    rw [hidx, hu_iff]
    have hu_val : u (S_L + (q * 2 ^ L + (r + i))) = thueMorseBit (m₀ * 2 ^ L + r + i) := by
      have h1 : u (S_L + (q * 2 ^ L + (r + i))) =
          (wordShift (q * 2 ^ L) (wordShift S_L u)) (r + i) := rfl
      rw [h1, hv_eq, wordShift_pow_two_wordMu_iter L q v_L]
      have h2 := wordMu_iter_two_block_eq L (wordShift q v_L) (wordShift m₀ thueMorseBit)
        (by simpa [wordShift] using hm0.symm)
        (by simpa [wordShift] using hm1.symm) (r + i) hri_lt
      rw [h2, ← wordShift_pow_two_wordMu_iter L m₀ thueMorseBit, wordMu_iter_thueMorseBit]
      unfold wordShift
      congr 1
      omega
    rw [hu_val]
  · intro w hw ε hε N
    obtain ⟨L, hL_pow⟩ := pow_unbounded_of_one_lt (1 / ε) (by norm_num : (1 : ℝ) < 16)
    have hinv_lt : 1 / (16 : ℝ) ^ L < ε := by
      have hp : 0 < (16 : ℝ) ^ L := by positivity
      exact (div_lt_iff₀ hp).mpr (by have := (div_lt_iff₀ hε).mp hL_pow; linarith)
    obtain ⟨p, hp⟩ := hw.2 L
    let K : ℕ := p + L
    obtain ⟨S_K, v_K, hv_bin, hv_eq, hv_ap, _⟩ :=
      desubst_iter_of_aperiodic_tmLex hu_bin hu_ap hu_lex K
    obtain ⟨j, hj_ge, hj0⟩ := exists_zero_of_aperiodic_bin hv_bin hv_ap N
    let m : ℕ := S_K + j * 2 ^ K + p
    refine ⟨N₀ + m, ?_, ?_⟩
    · have h2K_pos : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
      have hmul : j * 1 ≤ j * 2 ^ K := Nat.mul_le_mul_left j h2K_pos
      dsimp [m]
      omega
    · rw [hy_eq m]
      refine lt_of_le_of_lt
        (abs_tmHexVal_sub_le_of_prefix_eq (isBinWord_shift hu_bin m) hw.1 L ?_) hinv_lt
      intro i hi
      have hpi_lt : p + i < 2 ^ K := by
        have hK_lt : K < 2 ^ K := Nat.lt_two_pow_self
        dsimp [K] at hK_lt ⊢
        omega
      have hsh_m : (wordShift m u) i = (wordShift (j * 2 ^ K) (wordShift S_K u)) (p + i) := by
        unfold wordShift
        dsimp [m]
        congr 1
        omega
      rw [hsh_m, hv_eq, wordShift_pow_two_wordMu_iter K j v_K]
      have hpre_tm := wordMu_iter_prefix_eq_of_zero K (wordShift j v_K) thueMorseBit
        (by simp [wordShift, hj0, thueMorseBit_zero]) (p + i) hpi_lt
      rw [hpre_tm, wordMu_iter_thueMorseBit, hp i hi]

/-! ## Section 3: Sharp one-sided asymmetric thresholds (`(a, 1 - τ_TM)` and `(τ_TM, b)`) -/

/-- Sharp left-relaxed one-sided critical threshold: for **every** irrational `β`, **every**
`a < thueMorseHexConst`, and **every** `N : ℕ`, `Int.fract (16 ^ n * β)` visits
`Set.Ioo a (1 - thueMorseHexConst)` cofinally (without relaxing the upper endpoint
`1 - thueMorseHexConst`). -/
theorem irrational_cofinal_fract_mem_Ioo_left_thueMorse (β : ℝ) (hβ : Irrational β)
    (a : ℝ) (ha : a < thueMorseHexConst) (N : ℕ) :
    ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * β) ∈ Set.Ioo a (1 - thueMorseHexConst) := by
  by_contra hnot
  have havoid : ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Int.fract ((16 : ℝ) ^ n * β) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
    ⟨N, fun n hn hm => hnot ⟨n, hn, lt_trans ha hm.1, hm.2⟩⟩
  have htm := thueMorseHexConst_rational_brackets
  let ε : ℝ := min (thueMorseHexConst - a) (1 - 2 * thueMorseHexConst)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  obtain ⟨n, hn, hclose⟩ :=
    (irrational_critical_avoidance_omega_limit_tmSubshift β hβ havoid).2
      thueMorseBit isInTMSubshift_thueMorseBit ε hε N
  rw [tmHexVal_thueMorseBit] at hclose
  have habs := abs_lt.mp hclose
  have hε1 : ε ≤ thueMorseHexConst - a := min_le_left _ _
  have hε2 : ε ≤ 1 - 2 * thueMorseHexConst := min_le_right _ _
  exact hnot ⟨n, hn, by linarith, by linarith⟩

/-- Sharp right-relaxed one-sided critical threshold: for **every** irrational `β`, **every**
`b > 1 - thueMorseHexConst`, and **every** `N : ℕ`, `Int.fract (16 ^ n * β)` visits
`Set.Ioo thueMorseHexConst b` cofinally (without relaxing the lower endpoint
`thueMorseHexConst`). -/
theorem irrational_cofinal_fract_mem_Ioo_right_thueMorse (β : ℝ) (hβ : Irrational β)
    (b : ℝ) (hb : 1 - thueMorseHexConst < b) (N : ℕ) :
    ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * β) ∈ Set.Ioo thueMorseHexConst b := by
  by_contra hnot
  have havoid : ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Int.fract ((16 : ℝ) ^ n * β) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
    ⟨N, fun n hn hm => hnot ⟨n, hn, hm.1, lt_trans hm.2 hb⟩⟩
  have htm := thueMorseHexConst_rational_brackets
  let ε : ℝ := min (1 - 2 * thueMorseHexConst) (b - (1 - thueMorseHexConst))
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hw : isInTMSubshift (wordComp thueMorseBit) :=
    isInTMSubshift_comp isInTMSubshift_thueMorseBit
  obtain ⟨n, hn, hclose⟩ :=
    (irrational_critical_avoidance_omega_limit_tmSubshift β hβ havoid).2
      (wordComp thueMorseBit) hw ε hε N
  rw [tmHexVal_comp isBinWord_thueMorseBit, tmHexVal_thueMorseBit] at hclose
  have habs := abs_lt.mp hclose
  have hε1 : ε ≤ 1 - 2 * thueMorseHexConst := min_le_left _ _
  have hε2 : ε ≤ b - (1 - thueMorseHexConst) := min_le_right _ _
  exact hnot ⟨n, hn, by linarith, by linarith⟩

private lemma bbpCoeff_nonneg (j : ℕ) : 0 ≤ bbpCoeff j := by
  rw [← cast_bbpCoeffRat]
  exact Rat.cast_nonneg.mpr (bbpCoeffRat_pos j).le

private lemma bbpTail_nonneg_local (n : ℕ) : 0 ≤ bbpTail n := by
  rw [← (hasSum_bbpTail n).tsum_eq]
  exact tsum_nonneg (fun r => div_nonneg (bbpCoeff_nonneg _) (by positivity))

/-- Unconditional one-sided critical-threshold visits for `Real.pi` (both left-relaxed
`(a, 1 - τ_TM)` and right-relaxed `(τ_TM, b)`) and for `bbpRecurrence (n + 1)` on left-relaxed
`(a, 1 - τ_TM)` (`∀ a < thueMorseHexConst`, exploiting `0 ≤ bbpTail n → 0` so subtracting
`bbpTail n` never crosses the unrelaxed upper endpoint `1 - thueMorseHexConst`). -/
theorem pi_orbit_and_bbpRecurrence_cofinal_asymmetric_thueMorse :
    (∀ a < thueMorseHexConst, ∀ N : ℕ,
      ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo a (1 - thueMorseHexConst)) ∧
    (∀ b > 1 - thueMorseHexConst, ∀ N : ℕ,
      ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo thueMorseHexConst b) ∧
    (∀ a < thueMorseHexConst, ∀ N : ℕ,
      ∃ n ≥ N, bbpRecurrence (n + 1) ∈ Set.Ioo a (1 - thueMorseHexConst)) := by
  refine ⟨fun a ha N =>
      irrational_cofinal_fract_mem_Ioo_left_thueMorse Real.pi irrational_pi a ha N,
    fun b hb N =>
      irrational_cofinal_fract_mem_Ioo_right_thueMorse Real.pi irrational_pi b hb N, ?_⟩
  intro a ha N
  have htm_bounds := thueMorseHexConst_rational_brackets
  let a' : ℝ := max a 0
  have ha'_lt : a' < thueMorseHexConst := max_lt ha (by linarith)
  let ε : ℝ := (thueMorseHexConst - a') / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp tendsto_bbpTail ε hε
  obtain ⟨n, hn_ge, hmem⟩ :=
    irrational_cofinal_fract_mem_Ioo_left_thueMorse Real.pi irrational_pi (a' + ε)
      (by dsimp [ε]; linarith) (max N M₀)
  have htail_nn : 0 ≤ bbpTail n := bbpTail_nonneg_local n
  have htail_lt : bbpTail n < ε := by
    have habs : |bbpTail n| < ε := by
      simpa only [Real.dist_eq, sub_zero] using hM₀ n ((le_max_right N M₀).trans hn_ge)
    rwa [abs_of_nonneg htail_nn] at habs
  have ha'_nn : 0 ≤ a' := le_max_right a 0
  have ha_le : a ≤ a' := le_max_left a 0
  have hfr_eq : bbpRecurrence (n + 1) = Int.fract ((16 : ℝ) ^ n * Real.pi) - bbpTail n := by
    rw [bbpRecurrence_succ_eq_fract_bbpPartialSum]
    have hpi := pow_mul_pi_eq_bbpPartialSum_add_bbpTail n
    have hfl := Int.floor_add_fract ((16 : ℝ) ^ n * Real.pi)
    apply Int.fract_eq_iff.mpr
    refine ⟨by linarith [hmem.1], by linarith [hmem.2], ⌊(16 : ℝ) ^ n * Real.pi⌋, ?_⟩
    linarith
  refine ⟨n, (le_max_left N M₀).trans hn_ge, ?_⟩
  rw [hfr_eq]
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-! ## Section 4: Supercritical `271 / 4352` depth-one dichotomy & parity-free BBP criteria -/

/-- Exact rational recurrence rewrite `S_{s+1}^{(A)} + S_s^{(A)} = 17 S_s^{(A)} + A(s + 1)` for
adjacent inclusive BBP prefixes. -/
theorem bbpPartialSumRat_succ_add_self (s : ℕ) :
    bbpPartialSumRat (s + 1) + bbpPartialSumRat s =
      17 * bbpPartialSumRat s + bbpCoeffRat (s + 1) := by
  have hstep : bbpPartialSumRat (s + 1) = 16 * bbpPartialSumRat s + bbpCoeffRat (s + 1) := by
    unfold bbpPartialSumRat
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj_le : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show s + 1 - j = (s - j) + 1 by omega, pow_succ]
    ring
  rw [hstep]
  ring

private lemma realCircleNorm_le_abs_sub_int (y : ℝ) (z : ℤ) :
    realCircleNorm y ≤ |y - (z : ℝ)| := by
  unfold realCircleNorm
  have hf0 := Int.fract_nonneg y
  have hf1 := Int.fract_lt_one y
  have hdecomp : y - (z : ℝ) = Int.fract y + ((⌊y⌋ - z : ℤ) : ℝ) := by
    have hfl := Int.floor_add_fract y
    push_cast
    linarith
  let m : ℤ := ⌊y⌋ - z
  change y - (z : ℝ) = Int.fract y + (m : ℝ) at hdecomp
  rw [hdecomp]
  rcases lt_trichotomy m 0 with hm_neg | hm0 | hm_pos
  · rcases eq_or_lt_of_le (Int.le_sub_one_of_lt hm_neg) with hm_m1 | hm_lt_m1
    · rw [hm_m1]; push_cast
      rw [abs_of_neg (by linarith)]
      exact le_trans (min_le_right _ _) (by linarith)
    · have hm_le : (m : ℝ) ≤ -2 := by exact_mod_cast Int.le_sub_one_of_lt hm_lt_m1
      rw [abs_of_neg (by linarith)]
      exact le_trans (min_le_left _ _) (by linarith)
  · rw [hm0]; push_cast
    rw [add_zero, abs_of_nonneg hf0]
    exact min_le_left _ _
  · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    rw [abs_of_nonneg (by linarith)]
    exact le_trans (min_le_left _ _) (by linarith)

private lemma exists_int_realCircleNorm_eq (w : ℝ) :
    ∃ z : ℤ, realCircleNorm w = |w - (z : ℝ)| := by
  unfold realCircleNorm
  have hf0 := Int.fract_nonneg w
  have hf1 := Int.fract_lt_one w
  have hfl := Int.floor_add_fract w
  by_cases hle : Int.fract w ≤ 1 - Int.fract w
  · refine ⟨⌊w⌋, ?_⟩
    rw [min_eq_left hle, show w - (⌊w⌋ : ℝ) = Int.fract w by linarith, abs_of_nonneg hf0]
  · refine ⟨⌊w⌋ + 1, ?_⟩
    push Not at hle
    rw [min_eq_right hle.le]
    have hrew : w - ((⌊w⌋ + 1 : ℤ) : ℝ) = Int.fract w - 1 := by push_cast; linarith
    rw [hrew, abs_of_neg (by linarith)]
    ring

private lemma abs_realCircleNorm_sub_le (y e : ℝ) :
    |realCircleNorm (y + e) - realCircleNorm y| ≤ |e| := by
  have hhalf : ∀ a b : ℝ, realCircleNorm a - |b| ≤ realCircleNorm (a + b) := by
    intro a b
    obtain ⟨z, hz⟩ := exists_int_realCircleNorm_eq (a + b)
    have hle := realCircleNorm_le_abs_sub_int a z
    have htri : |a - (z : ℝ)| ≤ |(a + b) - (z : ℝ)| + |b| := by
      have hsplit : a - (z : ℝ) = ((a + b) - (z : ℝ)) + (-b) := by ring
      rw [hsplit]
      simpa only [abs_neg] using abs_add_le ((a + b) - (z : ℝ)) (-b)
    linarith
  have h1 := hhalf y e
  have h2 := hhalf (y + e) (-e)
  rw [add_neg_cancel_right, abs_neg] at h2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma realCircleNorm_seventeen_of_pair_or_doublet
    (x : ℝ) (τ' : ℝ) (hτ'_lo : 16 / 257 < τ') (hτ'_hi : τ' < 271 / 4352)
    (N₀ : ℕ) {u : ℕ → ℕ} (hu_bin : IsBinWord u)
    (hy_eq : ∀ k : ℕ, Int.fract ((16 : ℝ) ^ (N₀ + k) * x) = tmHexVal (wordShift k u))
    (hu_sides : ∀ k : ℕ,
      (u k = 0 → Int.fract ((16 : ℝ) ^ (N₀ + k) * x) ∈ Set.Ioc 0 τ') ∧
      (u k = 1 → Int.fract ((16 : ℝ) ^ (N₀ + k) * x) ∈ Set.Ico (1 - τ') 1))
    (k : ℕ) (hk1 : 1 ≤ k) (hnot3 : ¬ (u (k - 1) = u k ∧ u k = u (k + 1))) :
    (u (k + 1) ≠ u k →
      realCircleNorm (17 * (16 : ℝ) ^ (N₀ + k) * x) ≤ 17 * τ' - 1) ∧
    (u (k + 1) = u k →
      realCircleNorm (17 * (16 : ℝ) ^ (N₀ + k) * x) ∈
        Set.Icc (17 * (1 - 16 * τ')) (17 * τ' / 16)) := by
  let X : ℝ := (16 : ℝ) ^ (N₀ + k) * x
  let z : ℤ := ⌊X⌋
  let y : ℝ := Int.fract X
  have hX_split : X = (z : ℝ) + y := (Int.floor_add_fract X).symm
  have hy_next : Int.fract ((16 : ℝ) ^ (N₀ + (k + 1)) * x) =
      16 * y - 15 * (u k : ℝ) := by
    rw [hy_eq (k + 1)]
    have hyk : y = tmHexVal (wordShift k u) := hy_eq k
    rw [hyk, tmHexVal_split (isBinWord_shift hu_bin k) 1, Finset.sum_range_one]
    unfold wordHexTerm
    rw [wordShift_comp, show k + 1 = 1 + k by omega]
    have hw0 : wordShift k u 0 = u k := by unfold wordShift; simp
    simp only [hw0, pow_one]
    ring
  have hy_prev : Int.fract ((16 : ℝ) ^ (N₀ + (k - 1)) * x) =
      (15 * (u (k - 1) : ℝ) + y) / 16 := by
    rw [hy_eq (k - 1), tmHexVal_split (isBinWord_shift hu_bin (k - 1)) 1, Finset.sum_range_one]
    unfold wordHexTerm
    rw [wordShift_comp, show (k - 1) + 1 = k by omega]
    have hyk : y = tmHexVal (wordShift k u) := hy_eq k
    rw [← hyk]
    unfold wordShift
    simp only [Nat.add_zero, zero_add, pow_one]
    ring
  have huk := hu_bin k
  have huk1 := hu_bin (k + 1)
  have hukm := hu_bin (k - 1)
  have h17X : 17 * (16 : ℝ) ^ (N₀ + k) * x = 17 * X := by dsimp [X]; ring
  constructor
  · intro hne
    rw [h17X]
    rcases (show u k = 0 ∨ u k = 1 by omega) with h0 | h1
    · have hu1 : u (k + 1) = 1 := by omega
      have hy_ub : y ≤ τ' := ((hu_sides k).1 h0).2
      have hnext_lb : 1 - τ' ≤ 16 * y := by
        have h := ((hu_sides (k + 1)).2 hu1).1
        rw [hy_next, h0] at h
        simpa using h
      refine le_trans (realCircleNorm_le_abs_sub_int (17 * X) (17 * z + 1)) ?_
      have hdiff : 17 * X - ((17 * z + 1 : ℤ) : ℝ) = 17 * y - 1 := by
        rw [hX_split]; push_cast; ring
      rw [hdiff, abs_le]
      exact ⟨by linarith, by linarith⟩
    · have hu0 : u (k + 1) = 0 := by omega
      have hy_lb : 1 - τ' ≤ y := ((hu_sides k).2 h1).1
      have hnext_ub : 16 * y - 15 ≤ τ' := by
        have h := ((hu_sides (k + 1)).1 hu0).2
        rw [hy_next, h1] at h
        simpa using h
      refine le_trans (realCircleNorm_le_abs_sub_int (17 * X) (17 * z + 16)) ?_
      have hdiff : 17 * X - ((17 * z + 16 : ℤ) : ℝ) = 17 * y - 16 := by
        rw [hX_split]; push_cast; ring
      rw [hdiff, abs_le]
      exact ⟨by linarith, by linarith⟩
  · intro hsame
    rw [h17X]
    have hprev_ne : u (k - 1) ≠ u k := fun h => hnot3 ⟨h, hsame.symm⟩
    rcases (show u k = 0 ∨ u k = 1 by omega) with h0 | h1
    · have hu0 : u (k + 1) = 0 := by omega
      have hum1 : u (k - 1) = 1 := by omega
      have hnext_ub : 16 * y ≤ τ' := by
        have h := ((hu_sides (k + 1)).1 hu0).2
        rw [hy_next, h0] at h
        simpa using h
      have hprev_lb : 1 - τ' ≤ (15 + y) / 16 := by
        have h := ((hu_sides (k - 1)).2 hum1).1
        rw [hy_prev, hum1] at h
        simpa using h
      have hfr17 : Int.fract (17 * X) = 17 * y := by
        apply Int.fract_eq_iff.mpr
        refine ⟨by linarith, by linarith, 17 * z, ?_⟩
        rw [hX_split]; push_cast; ring
      have hnorm17 : realCircleNorm (17 * X) = 17 * y := by
        unfold realCircleNorm
        rw [hfr17, min_eq_left (by linarith)]
      rw [hnorm17]
      exact ⟨by linarith, by linarith⟩
    · have hu1 : u (k + 1) = 1 := by omega
      have hum0 : u (k - 1) = 0 := by omega
      have hnext_lb : 1 - τ' ≤ 16 * y - 15 := by
        have h := ((hu_sides (k + 1)).2 hu1).1
        rw [hy_next, h1] at h
        simpa using h
      have hprev_ub : y / 16 ≤ τ' := by
        have h := ((hu_sides (k - 1)).1 hum0).2
        rw [hy_prev, hum0] at h
        simpa using h
      have hfr17 : Int.fract (17 * X) = 1 - 17 * (1 - y) := by
        apply Int.fract_eq_iff.mpr
        refine ⟨by linarith, by linarith, 17 * z + 16, ?_⟩
        rw [hX_split]; push_cast; ring
      have hnorm17 : realCircleNorm (17 * X) = 17 * (1 - y) := by
        unfold realCircleNorm
        rw [hfr17, show 1 - (1 - 17 * (1 - y)) = 17 * (1 - y) by ring,
          min_eq_right (by linarith)]
      rw [hnorm17]
      exact ⟨by linarith, by linarith⟩

private lemma supercritical_avoid_word_and_no_triple
    (x : ℝ) (hx : Irrational x) (τ' : ℝ) (hτ' : τ' < 271 / 4352)
    (N₀ : ℕ) (hN₀ : ∀ n ≥ N₀, Int.fract ((16 : ℝ) ^ n * x) ∉ Set.Ioo τ' (1 - τ')) :
    (16 : ℝ) / 257 < τ' ∧
    ∃ u : ℕ → ℕ, IsBinWord u ∧ IsAperiodicWord u ∧
      (∀ k : ℕ, Int.fract ((16 : ℝ) ^ (N₀ + k) * x) = tmHexVal (wordShift k u)) ∧
      (∀ k : ℕ,
        (u k = 0 → Int.fract ((16 : ℝ) ^ (N₀ + k) * x) ∈ Set.Ioc 0 τ') ∧
        (u k = 1 → Int.fract ((16 : ℝ) ^ (N₀ + k) * x) ∈ Set.Ico (1 - τ') 1)) ∧
      ∃ m₀ : ℕ, u (m₀ + 1) ≠ u m₀ ∧
        ∀ p ≥ m₀ + 1, ¬ (u p = u (p + 1) ∧ u (p + 1) = u (p + 2)) := by
  have hτ'_ge_tm : thueMorseHexConst ≤ τ' := by
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn, hmem⟩ := irrational_cofinal_fract_mem_Ioo_thueMorse x hx τ' hlt N₀
    exact hN₀ n hn hmem
  have htm_bounds := thueMorseHexConst_rational_brackets
  have hτ'_lo : 16 / 257 < τ' := lt_of_lt_of_le htm_bounds.2.2.1 hτ'_ge_tm
  obtain ⟨u, hu_bin, hu_ap, hy_eq, hu_sides⟩ :=
    irrational_word_of_avoid_lt_sixteenth x hx τ' (by linarith) N₀
      (fun k => hN₀ (N₀ + k) (Nat.le_add_right N₀ k))
  have hno0111 : ∀ q : ℕ, u q = 0 → u (q + 1) = 1 → u (q + 2) = 1 → u (q + 3) = 0 := by
    intro q h0 h1 h2
    by_contra hne0
    have h3 : u (q + 3) = 1 := by have := hu_bin (q + 3); omega
    have hub : tmHexVal (wordShift q u) ≤ τ' := by
      rw [← hy_eq q]; exact ((hu_sides q).1 h0).2
    rw [tmHexVal_split (isBinWord_shift hu_bin q) 4] at hub
    have hsum4 : (∑ j ∈ Finset.range 4, wordHexTerm (wordShift q u) j) = 4095 / 65536 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      unfold wordHexTerm wordShift
      rw [show q + 0 = q by omega, h0, h1, h2, h3]
      norm_num
    have htail_nn : 0 ≤ tmHexVal (wordShift 4 (wordShift q u)) / (16 : ℝ) ^ 4 :=
      div_nonneg (tmHexVal_nonneg _) (by positivity)
    linarith
  have hno1000 : ∀ q : ℕ, u q = 1 → u (q + 1) = 0 → u (q + 2) = 0 → u (q + 3) = 1 := by
    intro q h0 h1 h2
    by_contra hne1
    have h3 : u (q + 3) = 0 := by have := hu_bin (q + 3); omega
    have hlb : 1 - τ' ≤ tmHexVal (wordShift q u) := by
      rw [← hy_eq q]; exact ((hu_sides q).2 h0).1
    rw [tmHexVal_split (isBinWord_shift hu_bin q) 4] at hlb
    have hsum4 : (∑ j ∈ Finset.range 4, wordHexTerm (wordShift q u) j) = 15 / 16 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      unfold wordHexTerm wordShift
      rw [show q + 0 = q by omega, h0, h1, h2, h3]
      norm_num
    have htail_le : tmHexVal (wordShift 4 (wordShift q u)) / (16 : ℝ) ^ 4 ≤ 1 / 65536 := by
      have h1 := tmHexVal_le_one (isBinWord_shift (isBinWord_shift hu_bin q) 4)
      have h2 : (16 : ℝ) ^ 4 = 65536 := by norm_num
      rw [h2]
      exact div_le_div_of_nonneg_right h1 (by norm_num)
    linarith
  have hex_trans : ∃ m₀ : ℕ, u (m₀ + 1) ≠ u m₀ := by
    by_contra hconst
    push Not at hconst
    exact hu_ap ⟨0, 1, by decide, fun j _ => hconst j⟩
  obtain ⟨m₀, htrans⟩ := hex_trans
  have hnot3_from : ∀ p ≥ m₀ + 1, ¬ (u p = u (p + 1) ∧ u (p + 1) = u (p + 2)) := by
    intro p hp
    have h := no_triple_of_no_four_alt hu_bin hno0111 hno1000 m₀ htrans (p - (m₀ + 1))
    rwa [show m₀ + 1 + (p - (m₀ + 1)) = p by omega] at h
  exact ⟨hτ'_lo, u, hu_bin, hu_ap, hy_eq, hu_sides, m₀, htrans, hnot3_from⟩

/-- Supercritical `271 / 4352` depth-one circle-norm dichotomy: if an irrational `x` eventually
avoids `Set.Ioo τ' (1 - τ')` for any `τ' < 271 / 4352` (covering `thueMorseHexConst` and the
entire supercritical window `[thueMorseHexConst, 271 / 4352)`), then eventually every
`realCircleNorm (17 * 16 ^ s * x)` either lies in `[0, 17 * τ' - 1]` (`< 15 / 256`) or in
`[17 * (1 - 16 * τ'), 17 * τ' / 16]` (`⊂ (1 / 16, 271 / 4096)`), permanently avoiding the
forbidden gap `(17 * τ' - 1, 17 * (1 - 16 * τ')) ⊃ [15 / 256, 1 / 16]`. -/
theorem irrational_avoid_supercritical_seventeen_norm_dichotomy
    (x : ℝ) (hx : Irrational x) (τ' : ℝ) (hτ' : τ' < 271 / 4352)
    (havoid : ∃ N₀ : ℕ, ∀ n ≥ N₀, Int.fract ((16 : ℝ) ^ n * x) ∉ Set.Ioo τ' (1 - τ')) :
    ∃ M₀ : ℕ, ∀ s ≥ M₀,
      realCircleNorm (17 * (16 : ℝ) ^ s * x) ≤ 17 * τ' - 1 ∨
      realCircleNorm (17 * (16 : ℝ) ^ s * x) ∈
        Set.Icc (17 * (1 - 16 * τ')) (17 * τ' / 16) := by
  obtain ⟨N₀, hN₀⟩ := havoid
  obtain ⟨hτ'_lo, u, hu_bin, _, hy_eq, hu_sides, m₀, _, hnot3_from⟩ :=
    supercritical_avoid_word_and_no_triple x hx τ' hτ' N₀ hN₀
  refine ⟨N₀ + m₀ + 2, ?_⟩
  intro s hs
  let k : ℕ := s - N₀
  have hs_eq : s = N₀ + k := by dsimp [k]; omega
  have hk_ge : m₀ + 2 ≤ k := by dsimp [k]; omega
  have hnot3 : ¬ (u (k - 1) = u k ∧ u k = u (k + 1)) := by
    have h := hnot3_from (k - 1) (by omega)
    simpa [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] using h
  obtain ⟨hopp, hdoub⟩ :=
    realCircleNorm_seventeen_of_pair_or_doublet x τ' hτ'_lo hτ' N₀ hu_bin hy_eq hu_sides
      k (by omega) hnot3
  rw [hs_eq]
  by_cases heq : u (k + 1) = u k
  · exact Or.inr (hdoub heq)
  · exact Or.inl (hopp heq)

/-- Exact parity split under critical avoidance `A(x)`: one alignment parity `r < 2` is eventually
locked below `17 * τ_TM - 1 < 15 / 256`, while the opposite parity `1 - r` hits the doublet band
`[17 * (1 - 16 * τ_TM), 17 * τ_TM / 16] ⊂ (1 / 16, 271 / 4096)` cofinally. -/
theorem irrational_critical_avoidance_parity_norm_split
    (x : ℝ) (hx : Irrational x)
    (havoid : ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Int.fract ((16 : ℝ) ^ n * x) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)) :
    ∃ r < 2,
      (∃ M₀ : ℕ, ∀ j ≥ M₀,
        realCircleNorm (17 * (16 : ℝ) ^ (r + 2 * j) * x) ≤ 17 * thueMorseHexConst - 1) ∧
      (∀ J : ℕ, ∃ j ≥ J,
        realCircleNorm (17 * (16 : ℝ) ^ ((1 - r) + 2 * j) * x) ∈
          Set.Icc (17 * (1 - 16 * thueMorseHexConst)) (17 * thueMorseHexConst / 16)) := by
  obtain ⟨N₀, hN₀⟩ := havoid
  have htm_bounds := thueMorseHexConst_rational_brackets
  obtain ⟨u, hu_bin, hu_ap, hu_lex, hy_eq, hu_sides⟩ :=
    irrational_word_of_avoid_thueMorse x hx N₀ (fun k => hN₀ (N₀ + k) (Nat.le_add_right N₀ k))
  obtain ⟨S₁, v₁, hv₁_bin, hv₁_eq, hv₁_ap, _⟩ :=
    desubst_once_of_aperiodic_tmLex hu_bin hu_ap hu_lex
  have hno_triple_S1 : ∀ k ≥ S₁ + 1, ¬ (u (k - 1) = u k ∧ u k = u (k + 1)) := by
    intro k hk ⟨he1, he2⟩
    rcases Nat.even_or_odd' (k - 1 - S₁) with ⟨q, hq | hq⟩
    · have hk1 : k - 1 = S₁ + 2 * q := by omega
      have hk0 : k = S₁ + (2 * q + 1) := by omega
      have h0 := congrFun hv₁_eq (2 * q)
      have h1 := congrFun hv₁_eq (2 * q + 1)
      unfold wordShift at h0 h1
      rw [wordMu_two_mul] at h0
      rw [wordMu_two_mul_add_one] at h1
      have hvq := hv₁_bin q
      rw [hk1, hk0] at he1
      omega
    · have hk0 : k = S₁ + 2 * (q + 1) := by omega
      have hk2 : k + 1 = S₁ + (2 * (q + 1) + 1) := by omega
      have h0 := congrFun hv₁_eq (2 * (q + 1))
      have h1 := congrFun hv₁_eq (2 * (q + 1) + 1)
      unfold wordShift at h0 h1
      rw [wordMu_two_mul] at h0
      rw [wordMu_two_mul_add_one] at h1
      have hvq := hv₁_bin (q + 1)
      have he2' : u (S₁ + 2 * (q + 1)) = u (S₁ + (2 * (q + 1) + 1)) := by
        rwa [← hk0, ← hk2]
      omega
  let M₁ : ℕ := N₀ + S₁
  let r : ℕ := M₁ % 2
  have hr_lt : r < 2 := Nat.mod_lt M₁ (by decide)
  refine ⟨r, hr_lt, ⟨M₁ / 2 + 1, ?_⟩, ?_⟩
  · intro j hj
    let q : ℕ := j - M₁ / 2
    have hq_pos : 1 ≤ q := by dsimp [q]; omega
    have halign : r + 2 * j = N₀ + (S₁ + 2 * q) := by
      have hdiv := (Nat.div_add_mod M₁ 2).symm
      dsimp [r, q, M₁] at hdiv ⊢
      omega
    have hk_opp : u (S₁ + 2 * q + 1) ≠ u (S₁ + 2 * q) := by
      have h0 := congrFun hv₁_eq (2 * q)
      have h1 := congrFun hv₁_eq (2 * q + 1)
      unfold wordShift at h0 h1
      rw [wordMu_two_mul] at h0
      rw [wordMu_two_mul_add_one] at h1
      have hvq := hv₁_bin q
      rw [show S₁ + 2 * q + 1 = S₁ + (2 * q + 1) by omega]
      omega
    have hbounds := realCircleNorm_seventeen_of_pair_or_doublet x thueMorseHexConst
      htm_bounds.2.2.1 htm_bounds.2.2.2.1 N₀ hu_bin hy_eq hu_sides (S₁ + 2 * q)
      (by omega) (hno_triple_S1 (S₁ + 2 * q) (by omega))
    rw [halign]
    exact hbounds.1 hk_opp
  · intro J
    have hex_vtrans : ∃ q ≥ J, v₁ (q + 1) ≠ v₁ q := by
      by_contra hconst
      push Not at hconst
      exact hv₁_ap ⟨J, 1, by decide, fun q hq => hconst q hq⟩
    obtain ⟨q, hq_ge, hq_ne⟩ := hex_vtrans
    let j : ℕ := M₁ / 2 + q + r
    refine ⟨j, by dsimp [j]; omega, ?_⟩
    have halign : (1 - r) + 2 * j = N₀ + (S₁ + 2 * q + 1) := by
      have hdiv := (Nat.div_add_mod M₁ 2).symm
      dsimp [r, j, M₁] at hdiv hr_lt ⊢
      omega
    have hk_doub : u (S₁ + 2 * q + 1 + 1) = u (S₁ + 2 * q + 1) := by
      have h1 := congrFun hv₁_eq (2 * q + 1)
      have h2 := congrFun hv₁_eq (2 * (q + 1))
      unfold wordShift at h1 h2
      rw [wordMu_two_mul_add_one] at h1
      rw [wordMu_two_mul] at h2
      have hv0 := hv₁_bin q
      have hv1 := hv₁_bin (q + 1)
      rw [show S₁ + 2 * q + 1 + 1 = S₁ + 2 * (q + 1) by omega,
        show S₁ + 2 * q + 1 = S₁ + (2 * q + 1) by omega]
      omega
    have hbounds := realCircleNorm_seventeen_of_pair_or_doublet x thueMorseHexConst
      htm_bounds.2.2.1 htm_bounds.2.2.2.1 N₀ hu_bin hy_eq hu_sides (S₁ + 2 * q + 1)
      (by omega) (hno_triple_S1 (S₁ + 2 * q + 1) (by omega))
    rw [halign]
    exact hbounds.2 hk_doub

private lemma bbp_pi_and_rec_mem_Ioo_of_pi_supercritical
    (hpi : ∀ τ' < (271 / 4352 : ℝ), ∀ N : ℕ,
      ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo τ' (1 - τ'))
    (δ : ℝ) (hδ : δ < 271 / 4352) (N : ℕ) :
    (∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo δ (1 - δ)) ∧
    (∃ n ≥ N, bbpRecurrence (n + 1) ∈ Set.Ioo δ (1 - δ)) := by
  refine ⟨hpi δ hδ N, ?_⟩
  let δ₀ : ℝ := max δ 0
  have hδ₀_lt : δ₀ < 271 / 4352 := max_lt hδ (by norm_num)
  let τ' : ℝ := (δ₀ + 271 / 4352) / 2
  have hτ'_lt : τ' < 271 / 4352 := by dsimp [τ']; linarith
  let ε : ℝ := (271 / 4352 - δ₀) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp tendsto_bbpTail ε hε
  obtain ⟨n, hn_ge, hmem⟩ := hpi τ' hτ'_lt (max N M₀)
  have herr : |bbpTail n| < ε := by
    simpa only [Real.dist_eq, sub_zero] using hM₀ n ((le_max_right N M₀).trans hn_ge)
  have habs := abs_lt.mp herr
  have hδ₀_nn : 0 ≤ δ₀ := le_max_right δ 0
  have hδ_le : δ ≤ δ₀ := le_max_left δ 0
  have hfr_eq : bbpRecurrence (n + 1) = Int.fract ((16 : ℝ) ^ n * Real.pi) - bbpTail n := by
    rw [bbpRecurrence_succ_eq_fract_bbpPartialSum]
    have hpi_split := pow_mul_pi_eq_bbpPartialSum_add_bbpTail n
    have hfl := Int.floor_add_fract ((16 : ℝ) ^ n * Real.pi)
    apply Int.fract_eq_iff.mpr
    refine ⟨by dsimp [τ', ε] at hmem habs; linarith [hmem.1, habs.2],
      by dsimp [τ', ε] at hmem habs; linarith [hmem.2, habs.1],
      ⌊(16 : ℝ) ^ n * Real.pi⌋, ?_⟩
    linarith
  refine ⟨n, (le_max_left N M₀).trans hn_ge, ?_⟩
  rw [hfr_eq]
  dsimp [τ', ε] at hmem habs
  exact ⟨by linarith [hmem.1, habs.2], by linarith [hmem.2, habs.1]⟩

private lemma realCircleNorm_seventeen_pi_sub_rat_le (s : ℕ) :
    |realCircleNorm (17 * (16 : ℝ) ^ s * Real.pi) -
      (ratCircleNorm (17 * bbpPartialSumRat s + bbpCoeffRat (s + 1)) : ℝ)| ≤
      |bbpTail (s + 1)| + |bbpTail s| := by
  let q_sum : ℚ := 17 * bbpPartialSumRat s + bbpCoeffRat (s + 1)
  have hq_eq : q_sum = bbpPartialSumRat (s + 1) + bbpPartialSumRat s :=
    (bbpPartialSumRat_succ_add_self s).symm
  have hsplit : 17 * (16 : ℝ) ^ s * Real.pi =
      (q_sum : ℝ) + (bbpTail (s + 1) + bbpTail s) := by
    rw [hq_eq, Rat.cast_add, cast_bbpPartialSumRat, cast_bbpPartialSumRat]
    have h1 := pow_mul_pi_eq_bbpPartialSum_add_bbpTail (s + 1)
    have h2 := pow_mul_pi_eq_bbpPartialSum_add_bbpTail s
    rw [pow_succ'] at h1
    linarith
  rw [hsplit, ← realCircleNorm_ratCast q_sum]
  exact le_trans (abs_realCircleNorm_sub_le (q_sum : ℝ) (bbpTail (s + 1) + bbpTail s))
    (abs_add_le _ _)

private lemma supercritical_parity_switch_sum_id :
    ∀ m : ℕ,
      (255 : ℝ) / 4096 + (∑ r ∈ Finset.range m, (15 : ℝ) / (16 : ℝ) ^ (5 + 2 * r)) +
        (255 : ℝ) / (16 : ℝ) ^ (2 * m + 6) =
      (271 : ℝ) / 4352 + (239 : ℝ) / (17 * (16 : ℝ) ^ (2 * m + 6))
  | 0 => by norm_num
  | m + 1 => by
    rw [Finset.sum_range_succ,
      show (255 : ℝ) / 4096 +
          ((∑ r ∈ Finset.range m, (15 : ℝ) / (16 : ℝ) ^ (5 + 2 * r)) +
            (15 : ℝ) / (16 : ℝ) ^ (5 + 2 * m)) +
          (255 : ℝ) / (16 : ℝ) ^ (2 * (m + 1) + 6) =
        ((255 : ℝ) / 4096 + (∑ r ∈ Finset.range m, (15 : ℝ) / (16 : ℝ) ^ (5 + 2 * r)) +
          (255 : ℝ) / (16 : ℝ) ^ (2 * m + 6)) +
        ((15 : ℝ) / (16 : ℝ) ^ (5 + 2 * m) + (255 : ℝ) / (16 : ℝ) ^ (2 * (m + 1) + 6) -
          (255 : ℝ) / (16 : ℝ) ^ (2 * m + 6)) by ring,
      supercritical_parity_switch_sum_id m]
    have hpow5 : (16 : ℝ) ^ (5 + 2 * m) = (16 : ℝ) ^ (2 * m) * 16 ^ 5 := by
      rw [show 5 + 2 * m = 2 * m + 5 by omega, pow_add]
    have hpow6 : (16 : ℝ) ^ (2 * m + 6) = (16 : ℝ) ^ (2 * m) * 16 ^ 6 := by
      rw [pow_add]
    have hpow8 : (16 : ℝ) ^ (2 * (m + 1) + 6) = (16 : ℝ) ^ (2 * m) * 16 ^ 8 := by
      rw [show 2 * (m + 1) + 6 = 2 * m + 8 by omega, pow_add]
    have hne : ((16 : ℝ) ^ (2 * m)) ≠ 0 := by positivity
    rw [hpow5, hpow6, hpow8]
    field_simp
    ring

private lemma irrational_avoid_supercritical_locked_parity
    (x : ℝ) (hx : Irrational x) (τ' : ℝ) (hτ' : τ' < 271 / 4352)
    (N₀ : ℕ) (hN₀ : ∀ n ≥ N₀, Int.fract ((16 : ℝ) ^ n * x) ∉ Set.Ioo τ' (1 - τ')) :
    ∃ r < 2, ∃ M₀ : ℕ, ∀ j ≥ M₀,
      realCircleNorm (17 * (16 : ℝ) ^ (r + 2 * j) * x) ≤ 17 * τ' - 1 := by
  obtain ⟨hτ'_lo, u, hu_bin, hu_ap, hy_eq, hu_sides, m₀, htrans, hnot3_from⟩ :=
    supercritical_avoid_word_and_no_triple x hx τ' hτ' N₀ hN₀
  have hex_doub : ∃ p : ℕ, m₀ + 1 ≤ p ∧ u p = u (p + 1) := by
    by_contra hnodoub
    push Not at hnodoub
    refine hu_ap ⟨m₀ + 1, 2, by decide, ?_⟩
    intro j hj
    have h1 := hnodoub j hj
    have h2 := hnodoub (j + 1) (by omega)
    rw [show j + 1 + 1 = j + 2 by omega] at h2
    have := hu_bin j; have := hu_bin (j + 1); have := hu_bin (j + 2)
    omega
  obtain ⟨p₀, hp₀, hdoub₀⟩ := hex_doub
  have hno_alt_chain : ∀ (p m : ℕ), m₀ + 1 ≤ p → u p = u (p + 1) →
      (∀ t : ℕ, p + 1 ≤ t → t < p + 2 * m + 3 → u t ≠ u (t + 1)) →
      u (p + 2 * m + 3) ≠ u (p + 2 * m + 4) := by
    intro p m hp hdoub_p halt hdoub_q
    have hprev_ne : u (p - 1) ≠ u p := by
      rcases eq_or_lt_of_le hp with hpeq | hplt
      · rw [← hpeq]; exact htrans.symm
      · intro hsame
        exact hnot3_from (p - 1) (by omega)
          ⟨by simpa [show p - 1 + 1 = p by omega] using hsame,
            by simpa [show p - 1 + 1 = p by omega, show p - 1 + 2 = p + 1 by omega] using hdoub_p⟩
    have hup := hu_bin p
    have hupm := hu_bin (p - 1)
    rcases (show u p = 1 ∨ u p = 0 by omega) with hp1 | hp0
    · have hum0 : u (p - 1) = 0 := by omega
      have hup1 : u (p + 1) = 1 := by omega
      have halt_vals : ∀ r ≤ m, u (p + 2 + 2 * r) = 0 ∧
          (r < m → u (p + 3 + 2 * r) = 1) := by
        intro r
        induction r with
        | zero =>
          intro _
          simp only [Nat.mul_zero, Nat.add_zero]
          refine ⟨?_, fun _ => ?_⟩
          · have hne := halt (p + 1) (le_refl _) (by omega)
            rw [show p + 1 + 1 = p + 2 by omega] at hne
            have := hu_bin (p + 2); omega
          · have hne0 := halt (p + 1) (le_refl _) (by omega)
            have hne1 := halt (p + 2) (by omega) (by omega)
            rw [show p + 1 + 1 = p + 2 by omega] at hne0
            rw [show p + 2 + 1 = p + 3 by omega] at hne1
            have := hu_bin (p + 2); have := hu_bin (p + 3); omega
        | succ r ih =>
          intro hrm
          obtain ⟨_, ihr1⟩ := ih (by omega)
          have hprev1 := ihr1 (by omega)
          have h0_next : u (p + 2 + 2 * (r + 1)) = 0 := by
            have hne := halt (p + 3 + 2 * r) (by omega) (by omega)
            have := hu_bin (p + 3 + 2 * r + 1)
            rw [show p + 2 + 2 * (r + 1) = p + 3 + 2 * r + 1 by omega]
            omega
          refine ⟨h0_next, fun _ => ?_⟩
          have hne := halt (p + 2 + 2 * (r + 1)) (by omega) (by omega)
          have := hu_bin (p + 2 + 2 * (r + 1) + 1)
          rw [show p + 3 + 2 * (r + 1) = p + 2 + 2 * (r + 1) + 1 by omega]
          omega
      have hu_qm1 : u (p + 2 * m + 2) = 0 := by
        simpa [show p + 2 + 2 * m = p + 2 * m + 2 by omega] using (halt_vals m (le_refl m)).1
      have hu_q : u (p + 2 * m + 3) = 1 := by
        have hne := halt (p + 2 * m + 2) (by omega) (by omega)
        have := hu_bin (p + 2 * m + 2 + 1)
        rw [show p + 2 * m + 3 = p + 2 * m + 2 + 1 by omega]
        omega
      have hu_qp1 : u (p + 2 * m + 4) = 1 := by rw [← hdoub_q]; exact hu_q
      let w : ℕ → ℕ := wordShift (p - 1) u
      have hw_ub : tmHexVal w ≤ τ' := by
        dsimp [w]
        rw [← hy_eq (p - 1)]
        exact ((hu_sides (p - 1)).1 hum0).2
      rw [tmHexVal_split (isBinWord_shift hu_bin (p - 1)) (2 * m + 6)] at hw_ub
      have htail_nn : 0 ≤ tmHexVal (wordShift (2 * m + 6) w) / (16 : ℝ) ^ (2 * m + 6) :=
        div_nonneg (tmHexVal_nonneg _) (by positivity)
      have hhead_val : (∑ j ∈ Finset.range (2 * m + 6), wordHexTerm w j) =
          (255 : ℝ) / 4096 + (∑ r ∈ Finset.range m, (15 : ℝ) / (16 : ℝ) ^ (5 + 2 * r)) +
            (255 : ℝ) / (16 : ℝ) ^ (2 * m + 6) := by
        have hw0 : w 0 = 0 := by dsimp [w, wordShift]; exact hum0
        have hw1 : w 1 = 1 := by dsimp [w, wordShift]; rwa [show p - 1 + 1 = p by omega]
        have hw2 : w 2 = 1 := by dsimp [w, wordShift]; rwa [show p - 1 + 2 = p + 1 by omega]
        have hwm3 : w (2 * m + 3) = 0 := by
          dsimp [w, wordShift]; rwa [show p - 1 + (2 * m + 3) = p + 2 * m + 2 by omega]
        have hwm4 : w (2 * m + 4) = 1 := by
          dsimp [w, wordShift]; rwa [show p - 1 + (2 * m + 4) = p + 2 * m + 3 by omega]
        have hwm5 : w (2 * m + 5) = 1 := by
          dsimp [w, wordShift]; rwa [show p - 1 + (2 * m + 5) = p + 2 * m + 4 by omega]
        have hmid : ∀ k ≤ m,
            (∑ j ∈ Finset.range (2 * k + 3), wordHexTerm w j) =
              (255 : ℝ) / 4096 + ∑ r ∈ Finset.range k, (15 : ℝ) / (16 : ℝ) ^ (5 + 2 * r) := by
          intro k
          induction k with
          | zero =>
            intro _
            rw [Finset.sum_range_zero, add_zero, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_one]
            unfold wordHexTerm
            rw [hw0, hw1, hw2]
            norm_num
          | succ k ih =>
            intro hkm
            rw [show 2 * (k + 1) + 3 = (2 * k + 3) + 1 + 1 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ]
            have hwk3 : w (2 * k + 3) = 0 := by
              dsimp [w, wordShift]
              rw [show p - 1 + (2 * k + 3) = p + 2 + 2 * k by omega]
              exact (halt_vals k (by omega)).1
            have hwk4 : w (2 * k + 3 + 1) = 1 := by
              dsimp [w, wordShift]
              rw [show p - 1 + (2 * k + 3 + 1) = p + 3 + 2 * k by omega]
              exact (halt_vals k (by omega)).2 (by omega)
            unfold wordHexTerm
            rw [hwk3, hwk4, show 2 * k + 3 + 1 + 1 = 5 + 2 * k by omega]
            ring
        rw [show 2 * m + 6 = (2 * m + 3) + 1 + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, hmid m (le_refl m)]
        unfold wordHexTerm
        rw [show (2 * m + 3) + 1 + 1 = 2 * m + 5 by omega,
          show (2 * m + 3) + 1 = 2 * m + 4 by omega, hwm3, hwm4, hwm5]
        have hp5 : (16 : ℝ) ^ (2 * m + 4 + 1) = (16 : ℝ) ^ (2 * m) * 16 ^ 5 := by
          rw [← pow_add]
        have hp6 : (16 : ℝ) ^ (2 * m + 5 + 1) = (16 : ℝ) ^ (2 * m) * 16 ^ 6 := by
          rw [← pow_add]
        have hne : ((16 : ℝ) ^ (2 * m)) ≠ 0 := by positivity
        rw [hp5, hp6]
        push_cast
        field_simp
        ring
      rw [hhead_val, supercritical_parity_switch_sum_id m] at hw_ub
      have hpos_rem : 0 < (239 : ℝ) / (17 * (16 : ℝ) ^ (2 * m + 6)) := by positivity
      linarith
    · -- Symmetric `u p = 0` case via `wordComp`
      have hum1 : u (p - 1) = 1 := by omega
      have hup0 : u (p + 1) = 0 := by omega
      have halt_vals : ∀ r ≤ m, u (p + 2 + 2 * r) = 1 ∧
          (r < m → u (p + 3 + 2 * r) = 0) := by
        intro r
        induction r with
        | zero =>
          intro _
          simp only [Nat.mul_zero, Nat.add_zero]
          refine ⟨?_, fun _ => ?_⟩
          · have hne := halt (p + 1) (le_refl _) (by omega)
            rw [show p + 1 + 1 = p + 2 by omega] at hne
            have := hu_bin (p + 2); omega
          · have hne0 := halt (p + 1) (le_refl _) (by omega)
            have hne1 := halt (p + 2) (by omega) (by omega)
            rw [show p + 1 + 1 = p + 2 by omega] at hne0
            rw [show p + 2 + 1 = p + 3 by omega] at hne1
            have := hu_bin (p + 2); have := hu_bin (p + 3); omega
        | succ r ih =>
          intro hrm
          obtain ⟨_, ihr1⟩ := ih (by omega)
          have hprev0 := ihr1 (by omega)
          have h1_next : u (p + 2 + 2 * (r + 1)) = 1 := by
            have hne := halt (p + 3 + 2 * r) (by omega) (by omega)
            have := hu_bin (p + 3 + 2 * r + 1)
            rw [show p + 2 + 2 * (r + 1) = p + 3 + 2 * r + 1 by omega]
            omega
          refine ⟨h1_next, fun _ => ?_⟩
          have hne := halt (p + 2 + 2 * (r + 1)) (by omega) (by omega)
          have := hu_bin (p + 2 + 2 * (r + 1) + 1)
          rw [show p + 3 + 2 * (r + 1) = p + 2 + 2 * (r + 1) + 1 by omega]
          omega
      have hu_qm1 : u (p + 2 * m + 2) = 1 := by
        simpa [show p + 2 + 2 * m = p + 2 * m + 2 by omega] using (halt_vals m (le_refl m)).1
      have hu_q : u (p + 2 * m + 3) = 0 := by
        have hne := halt (p + 2 * m + 2) (by omega) (by omega)
        have := hu_bin (p + 2 * m + 2 + 1)
        rw [show p + 2 * m + 3 = p + 2 * m + 2 + 1 by omega]
        omega
      have hu_qp1 : u (p + 2 * m + 4) = 0 := by rw [← hdoub_q]; exact hu_q
      let w : ℕ → ℕ := wordComp (wordShift (p - 1) u)
      have hw_ub : tmHexVal w ≤ τ' := by
        dsimp [w]
        rw [tmHexVal_comp (isBinWord_shift hu_bin (p - 1)), ← hy_eq (p - 1)]
        have hlb := ((hu_sides (p - 1)).2 hum1).1
        linarith
      rw [tmHexVal_split (isBinWord_comp _) (2 * m + 6)] at hw_ub
      have htail_nn : 0 ≤ tmHexVal (wordShift (2 * m + 6) w) / (16 : ℝ) ^ (2 * m + 6) :=
        div_nonneg (tmHexVal_nonneg _) (by positivity)
      have hhead_val : (∑ j ∈ Finset.range (2 * m + 6), wordHexTerm w j) =
          (255 : ℝ) / 4096 + (∑ r ∈ Finset.range m, (15 : ℝ) / (16 : ℝ) ^ (5 + 2 * r)) +
            (255 : ℝ) / (16 : ℝ) ^ (2 * m + 6) := by
        have hw0 : w 0 = 0 := by dsimp [w, wordComp, wordShift]; rw [hum1]
        have hw1 : w 1 = 1 := by
          dsimp [w, wordComp, wordShift]; rw [show p - 1 + 1 = p by omega, hp0]
        have hw2 : w 2 = 1 := by
          dsimp [w, wordComp, wordShift]; rw [show p - 1 + 2 = p + 1 by omega, hup0]
        have hwm3 : w (2 * m + 3) = 0 := by
          dsimp [w, wordComp, wordShift]
          rw [show p - 1 + (2 * m + 3) = p + 2 * m + 2 by omega, hu_qm1]
        have hwm4 : w (2 * m + 4) = 1 := by
          dsimp [w, wordComp, wordShift]
          rw [show p - 1 + (2 * m + 4) = p + 2 * m + 3 by omega, hu_q]
        have hwm5 : w (2 * m + 5) = 1 := by
          dsimp [w, wordComp, wordShift]
          rw [show p - 1 + (2 * m + 5) = p + 2 * m + 4 by omega, hu_qp1]
        have hmid : ∀ k ≤ m,
            (∑ j ∈ Finset.range (2 * k + 3), wordHexTerm w j) =
              (255 : ℝ) / 4096 + ∑ r ∈ Finset.range k, (15 : ℝ) / (16 : ℝ) ^ (5 + 2 * r) := by
          intro k
          induction k with
          | zero =>
            intro _
            rw [Finset.sum_range_zero, add_zero, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_one]
            unfold wordHexTerm
            rw [hw0, hw1, hw2]
            norm_num
          | succ k ih =>
            intro hkm
            rw [show 2 * (k + 1) + 3 = (2 * k + 3) + 1 + 1 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ]
            have hwk3 : w (2 * k + 3) = 0 := by
              dsimp [w, wordComp, wordShift]
              rw [show p - 1 + (2 * k + 3) = p + 2 + 2 * k by omega,
                (halt_vals k (by omega)).1]
            have hwk4 : w (2 * k + 3 + 1) = 1 := by
              dsimp [w, wordComp, wordShift]
              rw [show p - 1 + (2 * k + 3 + 1) = p + 3 + 2 * k by omega,
                (halt_vals k (by omega)).2 (by omega)]
            unfold wordHexTerm
            rw [hwk3, hwk4, show 2 * k + 3 + 1 + 1 = 5 + 2 * k by omega]
            ring
        rw [show 2 * m + 6 = (2 * m + 3) + 1 + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, hmid m (le_refl m)]
        unfold wordHexTerm
        rw [show (2 * m + 3) + 1 + 1 = 2 * m + 5 by omega,
          show (2 * m + 3) + 1 = 2 * m + 4 by omega, hwm3, hwm4, hwm5]
        have hp5 : (16 : ℝ) ^ (2 * m + 4 + 1) = (16 : ℝ) ^ (2 * m) * 16 ^ 5 := by
          rw [← pow_add]
        have hp6 : (16 : ℝ) ^ (2 * m + 5 + 1) = (16 : ℝ) ^ (2 * m) * 16 ^ 6 := by
          rw [← pow_add]
        have hne : ((16 : ℝ) ^ (2 * m)) ≠ 0 := by positivity
        rw [hp5, hp6]
        push_cast
        field_simp
        ring
      rw [hhead_val, supercritical_parity_switch_sum_id m] at hw_ub
      have hpos_rem : 0 < (239 : ℝ) / (17 * (16 : ℝ) ^ (2 * m + 6)) := by positivity
      linarith
  have hall_opp : ∀ j : ℕ, u (p₀ + 1 + 2 * j) ≠ u (p₀ + 1 + 2 * j + 1) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | j₁
      · exact fun h => hnot3_from p₀ hp₀ ⟨hdoub₀, h⟩
      · intro hdoub_j
        let S_doub :=
          (Finset.range (j₁ + 1)).filter (fun i => u (p₀ + 2 * i) = u (p₀ + 2 * i + 1))
        have h0_mem : 0 ∈ S_doub := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by simpa using hdoub₀⟩
        let i₀ : ℕ := S_doub.max' ⟨0, h0_mem⟩
        have hi₀_mem : i₀ ∈ S_doub := Finset.max'_mem S_doub ⟨0, h0_mem⟩
        have hi₀_le : i₀ ≤ j₁ :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₀_mem).1)
        have hi₀_doub : u (p₀ + 2 * i₀) = u (p₀ + 2 * i₀ + 1) :=
          (Finset.mem_filter.mp hi₀_mem).2
        let p : ℕ := p₀ + 2 * i₀
        let m : ℕ := j₁ - i₀
        have hq_eq : p₀ + 1 + 2 * (j₁ + 1) = p + 2 * m + 3 := by dsimp [p, m]; omega
        have hqp1_eq : p₀ + 1 + 2 * (j₁ + 1) + 1 = p + 2 * m + 4 := by dsimp [p, m]; omega
        refine hno_alt_chain p m (by dsimp [p]; omega) hi₀_doub (fun t ht_lo ht_hi => ?_) ?_
        · have ht_p0 : p₀ + 1 ≤ t := by dsimp [p] at ht_lo; omega
          rcases Nat.even_or_odd' (t - (p₀ + 1)) with ⟨i', hi' | hi'⟩
          · have ht_eq : t = p₀ + 1 + 2 * i' := by omega
            have hi'_lt : i' < j₁ + 1 := by dsimp [p, m] at ht_hi; omega
            rw [ht_eq]
            exact ih i' hi'_lt
          · have ht_eq : t = p₀ + 2 * (i' + 1) := by omega
            have hi'_gt : i₀ < i' + 1 := by
              change p₀ + 2 * i₀ + 1 ≤ t at ht_lo
              omega
            have hpm : p + 2 * m + 3 = p₀ + 2 * j₁ + 3 := by
              change (p₀ + 2 * i₀) + 2 * (j₁ - i₀) + 3 = p₀ + 2 * j₁ + 3
              rw [Nat.add_assoc p₀, ← Nat.mul_add, Nat.add_sub_of_le hi₀_le]
            have hi'_le1 : i' + 1 ≤ j₁ + 1 := by
              rw [ht_eq, hpm] at ht_hi
              omega
            rcases eq_or_lt_of_le hi'_le1 with heq_top | hlt_top
            · intro hdoub_t
              rw [ht_eq, heq_top] at hdoub_t
              refine hnot3_from (p₀ + 2 * (j₁ + 1)) (by omega) ⟨hdoub_t, ?_⟩
              simpa [show p₀ + 2 * (j₁ + 1) + 1 = p₀ + 1 + 2 * (j₁ + 1) by omega,
                show p₀ + 2 * (j₁ + 1) + 2 = p₀ + 1 + 2 * (j₁ + 1) + 1 by omega] using hdoub_j
            · intro hdoub_t
              rw [ht_eq] at hdoub_t
              have hmem' : i' + 1 ∈ S_doub :=
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_top, hdoub_t⟩
              have hle_max := Finset.le_max' S_doub (i' + 1) hmem'
              change i' + 1 ≤ i₀ at hle_max
              omega
        · rwa [← hq_eq, ← hqp1_eq]
  let S₁ : ℕ := p₀ + 1
  let M₁ : ℕ := N₀ + S₁
  let r : ℕ := M₁ % 2
  refine ⟨r, Nat.mod_lt M₁ (by decide), M₁ / 2 + 1, ?_⟩
  intro j hj
  let q : ℕ := j - M₁ / 2
  have halign : r + 2 * j = N₀ + (S₁ + 2 * q) := by
    have hdiv := (Nat.div_add_mod M₁ 2).symm
    dsimp [r, q, M₁] at hdiv ⊢
    omega
  have hk_ge : m₀ + 2 ≤ S₁ + 2 * q := by dsimp [S₁, q]; omega
  have hnot3 : ¬ (u (S₁ + 2 * q - 1) = u (S₁ + 2 * q) ∧ u (S₁ + 2 * q) = u (S₁ + 2 * q + 1)) := by
    have h := hnot3_from (S₁ + 2 * q - 1) (by omega)
    simpa [show S₁ + 2 * q - 1 + 1 = S₁ + 2 * q by omega,
      show S₁ + 2 * q - 1 + 2 = S₁ + 2 * q + 1 by omega] using h
  have hbounds := realCircleNorm_seventeen_of_pair_or_doublet x τ' hτ'_lo hτ' N₀ hu_bin
    hy_eq hu_sides (S₁ + 2 * q) (by omega) hnot3
  rw [halign]
  exact hbounds.1 (hall_opp q).symm

/-- Zero-`ε` two-parity rational BBP-prefix supercritical criterion: if both even and odd indices
satisfy `15 / 256 ≤ ratCircleNorm (17 * bbpPartialSumRat s + bbpCoeffRat (s + 1))` cofinally, then
for **every** `δ < 271 / 4352` (in particular `δ = thueMorseHexConst`), both
`Int.fract (16 ^ n * Real.pi)` and `bbpRecurrence (n + 1)` visit `Set.Ioo δ (1 - δ)` cofinally. -/
theorem bbp_supercritical_mem_Ioo_of_two_parity_ge_15_div_256
    (hall : ∀ r < 2, ∀ J : ℕ, ∃ j ≥ J,
      (15 / 256 : ℚ) ≤
        ratCircleNorm (17 * bbpPartialSumRat (r + 2 * j) + bbpCoeffRat (r + 2 * j + 1)))
    (δ : ℝ) (hδ : δ < 271 / 4352) (N : ℕ) :
    (∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo δ (1 - δ)) ∧
    (∃ n ≥ N, bbpRecurrence (n + 1) ∈ Set.Ioo δ (1 - δ)) := by
  refine bbp_pi_and_rec_mem_Ioo_of_pi_supercritical (fun τ' hτ' N₀ => ?_) δ hδ N
  by_contra hnot
  push Not at hnot
  obtain ⟨r, hr_lt, M₀, hM₀⟩ :=
    irrational_avoid_supercritical_locked_parity Real.pi irrational_pi τ' hτ' N₀ hnot
  let η : ℝ := (15 / 256 : ℝ) - (17 * τ' - 1)
  have hη_pos : 0 < η := by dsimp [η]; linarith
  obtain ⟨M_t, hM_t⟩ := Metric.tendsto_atTop.mp tendsto_bbpTail (η / 2) (by linarith)
  obtain ⟨j, hj_ge, hrat_ge⟩ := hall r hr_lt (max M₀ M_t)
  have hj_M₀ : M₀ ≤ j := (le_max_left M₀ M_t).trans hj_ge
  have hs_Mt : M_t ≤ r + 2 * j := by have := (le_max_right M₀ M_t).trans hj_ge; omega
  have ht1 : |bbpTail (r + 2 * j + 1)| < η / 2 := by
    simpa only [Real.dist_eq, sub_zero] using hM_t (r + 2 * j + 1) (by omega)
  have ht2 : |bbpTail (r + 2 * j)| < η / 2 := by
    simpa only [Real.dist_eq, sub_zero] using hM_t (r + 2 * j) hs_Mt
  have hclose := abs_le.mp (realCircleNorm_seventeen_pi_sub_rat_le (r + 2 * j))
  have hrat_real : (15 / 256 : ℝ) ≤
      (ratCircleNorm (17 * bbpPartialSumRat (r + 2 * j) + bbpCoeffRat (r + 2 * j + 1)) : ℝ) := by
    have hcast := (Rat.cast_le (K := ℝ)).mpr hrat_ge
    norm_num at hcast
    exact hcast
  have hlock := hM₀ j hj_M₀
  dsimp [η] at ht1 ht2
  linarith

/-- Parity-free, zero-`ε` rational BBP-prefix supercritical criteria: if cofinally many `s : ℕ`
(with no alignment-parity restriction) satisfy either
`ratCircleNorm (17 * bbpPartialSumRat s + bbpCoeffRat (s + 1)) ∈ [15 / 256, 1 / 16]`
(forbidden gap) or `271 / 4096 ≤ ratCircleNorm (17 * bbpPartialSumRat s + bbpCoeffRat (s + 1))`
(upper wall), then for **every** `δ < 271 / 4352` (in particular `δ = thueMorseHexConst`), both
`Int.fract (16 ^ n * Real.pi)` and `bbpRecurrence (n + 1)` visit `Set.Ioo δ (1 - δ)` cofinally. -/
theorem bbp_supercritical_mem_Ioo_of_parity_free_gap_or_upper_wall
    (hcrit :
      (∀ N₀ : ℕ, ∃ s ≥ N₀,
        ratCircleNorm (17 * bbpPartialSumRat s + bbpCoeffRat (s + 1)) ∈
          Set.Icc (15 / 256 : ℚ) (1 / 16)) ∨
      (∀ N₀ : ℕ, ∃ s ≥ N₀,
        (271 / 4096 : ℚ) ≤
          ratCircleNorm (17 * bbpPartialSumRat s + bbpCoeffRat (s + 1))))
    (δ : ℝ) (hδ : δ < 271 / 4352) (N : ℕ) :
    (∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo δ (1 - δ)) ∧
    (∃ n ≥ N, bbpRecurrence (n + 1) ∈ Set.Ioo δ (1 - δ)) := by
  refine bbp_pi_and_rec_mem_Ioo_of_pi_supercritical (fun τ' hτ' N₀ => ?_) δ hδ N
  by_contra hnot
  push Not at hnot
  obtain ⟨M₀, hM₀⟩ :=
    irrational_avoid_supercritical_seventeen_norm_dichotomy Real.pi irrational_pi τ' hτ' ⟨N₀, hnot⟩
  rcases hcrit with hgap | hwall
  · let η : ℝ := min ((15 / 256 : ℝ) - (17 * τ' - 1)) (17 * (1 - 16 * τ') - (1 / 16 : ℝ))
    have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
    obtain ⟨M_t, hM_t⟩ := Metric.tendsto_atTop.mp tendsto_bbpTail (η / 2) (by linarith)
    obtain ⟨s, hs_ge, hmem⟩ := hgap (max M₀ M_t)
    have hs_M₀ : M₀ ≤ s := (le_max_left M₀ M_t).trans hs_ge
    have hs_Mt : M_t ≤ s := (le_max_right M₀ M_t).trans hs_ge
    have ht1 : |bbpTail (s + 1)| < η / 2 := by
      simpa only [Real.dist_eq, sub_zero] using hM_t (s + 1) (by omega)
    have ht2 : |bbpTail s| < η / 2 := by
      simpa only [Real.dist_eq, sub_zero] using hM_t s hs_Mt
    have hclose := abs_le.mp (realCircleNorm_seventeen_pi_sub_rat_le s)
    have hlo_r : (15 / 256 : ℝ) ≤
        (ratCircleNorm (17 * bbpPartialSumRat s + bbpCoeffRat (s + 1)) : ℝ) := by
      have hcast := (Rat.cast_le (K := ℝ)).mpr hmem.1
      norm_num at hcast
      exact hcast
    have hhi_r : (ratCircleNorm (17 * bbpPartialSumRat s + bbpCoeffRat (s + 1)) : ℝ) ≤
        (1 / 16 : ℝ) := by
      have hcast := (Rat.cast_le (K := ℝ)).mpr hmem.2
      norm_num at hcast
      exact hcast
    have hη1 : η ≤ (15 / 256 : ℝ) - (17 * τ' - 1) := min_le_left _ _
    have hη2 : η ≤ 17 * (1 - 16 * τ') - (1 / 16 : ℝ) := min_le_right _ _
    rcases hM₀ s hs_M₀ with hleft | hright
    · linarith
    · linarith [hright.1]
  · let η : ℝ := (271 / 4096 : ℝ) - 17 * τ' / 16
    have hη_pos : 0 < η := by dsimp [η]; linarith
    obtain ⟨M_t, hM_t⟩ := Metric.tendsto_atTop.mp tendsto_bbpTail (η / 2) (by linarith)
    obtain ⟨s, hs_ge, hge⟩ := hwall (max M₀ M_t)
    have hs_M₀ : M₀ ≤ s := (le_max_left M₀ M_t).trans hs_ge
    have hs_Mt : M_t ≤ s := (le_max_right M₀ M_t).trans hs_ge
    have ht1 : |bbpTail (s + 1)| < η / 2 := by
      simpa only [Real.dist_eq, sub_zero] using hM_t (s + 1) (by omega)
    have ht2 : |bbpTail s| < η / 2 := by
      simpa only [Real.dist_eq, sub_zero] using hM_t s hs_Mt
    have hclose := abs_le.mp (realCircleNorm_seventeen_pi_sub_rat_le s)
    have hge_r : (271 / 4096 : ℝ) ≤
        (ratCircleNorm (17 * bbpPartialSumRat s + bbpCoeffRat (s + 1)) : ℝ) := by
      have hcast := (Rat.cast_le (K := ℝ)).mpr hge
      norm_num at hcast
      exact hcast
    have h17_ub : 17 * τ' - 1 < 17 * τ' / 16 := by linarith
    rcases hM₀ s hs_M₀ with hleft | hright
    · dsimp [η] at ht1 ht2; linarith
    · dsimp [η] at ht1 ht2; linarith [hright.2]

end PiDisjunctivity
