/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import Mathlib.Data.Nat.Digits.Defs
public import PiDisjunctivity.BBP.CollisionVisitationBridge
public import PiDisjunctivity.BBP.MultiShiftNonCollapse

import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-!
# Sharp universal irrational Thue–Morse central-interval threshold and critical carry blocks

This module formalizes the Research Cycle 10 Core (`Traction-Ladder Rung 2`, explicitly distinct
from universal visitation `V`) strengthening of `PiDisjunctivity/BBP/MultiShiftNonCollapse.lean`:

1. **Hexadecimal `{0, F}` Thue–Morse threshold (`thueMorseBit`, `thueMorseHexConst`):**
   `thueMorseBit n = (Nat.digits 2 n).sum % 2` defines binary popcount parity `t_n ∈ {0, 1}`, and
   `thueMorseHexConst = ∑' j, (15 * t_j) / 16 ^ (j + 1)` (`τ_TM ≈ 0.0622701682`) satisfies the
   rational brackets `1 / 17 < 255 / 4096 < 16 / 257 < thueMorseHexConst < 271 / 4352 < 1 / 16`
   (`thueMorseHexConst_rational_brackets`) and certified 10-decimal-place rounding enclosure
   `6227016815 / 10 ^ 11 < thueMorseHexConst < 6227016825 / 10 ^ 11`
   (`thueMorseHexConst_decimal_enclosure`).
2. **Sharpness among all irrationals (`irrational_thueMorseHexConst`,
   `thueMorseHexConst_orbit_not_mem_Ioo`):**
   `thueMorseHexConst` is irrational (via `t_{2m} ≠ t_{2m+1}` vs. odd-index doublets
   `t_{4n+1} = t_{4n+2} = 1 - t_n`) and its hexadecimal orbit
   `Int.fract (16 ^ n * thueMorseHexConst)` never enters
   `Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)`.
3. **Universal irrational `δ < thueMorseHexConst` central-interval visitation & BBP transfers:**
   `irrational_cofinal_fract_mem_Ioo_thueMorse` proves directly via doublet spacing and iterated
   `μ(0) = 01, μ(1) = 10` desubstitution that for **every** irrational `β`, **every**
   `δ < thueMorseHexConst`, and **every** `N : ℕ`, there exists `n ≥ N` with
   `Int.fract (16 ^ n * β) ∈ Set.Ioo δ (1 - δ)`. Importing `irrational_pi`,
   `bbpMultiShiftPrefix_cofinal_mem_Ioo_thueMorse`, `pi_orbit_cofinal_mem_Ioo_thueMorse`, and
   `bbpRecurrence_cofinal_mem_Ioo_thueMorse` transfer this sharp irrational threshold
   unconditionally to every `M_u ≠ 0` multi-shift BBP prefix, `Real.pi`, and
   `bbpRecurrence (n + 1)`.
4. **Quantified critical endpoint carry-block implication & BBP prefix contrapositive:**
   `irrational_critical_avoidance_aligned_carry_le` proves that if an irrational `x` eventually
   avoids `Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)`, then for every depth `k ≥ 1`
   (`ℓ = 2 ^ (k - 1)`) there exists a depth-dependent alignment offset `S : ℕ` such that for all
   `j : ℕ`, `realCircleNorm ((16 ^ ℓ + 1) * 16 ^ (S + j * 2 ^ k) * x) ≤ 1 / 16 ^ ℓ`. Conversely,
   `irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_all_classes_carry_gt` and
   `pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_all_classes_bbpPrefix_gt` prove that cofinal
   violations across all `2 ^ k` alignment classes `r < 2 ^ k` at any fixed depth `k ≥ 1` force
   cofinal visits to `Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)`.

`V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain open: `δ < thueMorseHexConst` is the sharp
universal ceiling achievable from `Irrational Real.pi` alone.
-/

public section

namespace PiDisjunctivity

/-! ## Part 1: Thue–Morse binary popcount parity and basic identities -/

/-- Binary popcount parity `t_n = (∑ d ∈ Nat.digits 2 n, d) % 2 ∈ {0, 1}` of `n : ℕ`
(the Thue–Morse word `0, 1, 1, 0, 1, 0, 0, 1, ...`). -/
@[expose] def thueMorseBit (n : ℕ) : ℕ :=
  (Nat.digits 2 n).sum % 2

/-- `t_0 = 0`. -/
theorem thueMorseBit_zero : thueMorseBit 0 = 0 := by
  decide

/-- Every Thue–Morse symbol lies in `{0, 1}` (`t_n ≤ 1`). -/
theorem thueMorseBit_le_one (n : ℕ) : thueMorseBit n ≤ 1 := by
  unfold thueMorseBit
  omega

private lemma thueMorseBit_eq_zero_or_one (n : ℕ) :
    thueMorseBit n = 0 ∨ thueMorseBit n = 1 := by
  have h := thueMorseBit_le_one n
  omega

/-- Even-index Thue–Morse recurrence `t_{2n} = t_n`. -/
theorem thueMorseBit_two_mul (n : ℕ) : thueMorseBit (2 * n) = thueMorseBit n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · unfold thueMorseBit
    rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 2) (by omega : 0 < 2 * n)]
    have hmod : (2 * n) % 2 = 0 := by omega
    have hdiv : (2 * n) / 2 = n := by omega
    rw [hmod, hdiv, List.sum_cons, Nat.zero_add]

/-- Odd-index Thue–Morse recurrence `t_{2n + 1} = 1 - t_n`. -/
theorem thueMorseBit_two_mul_add_one (n : ℕ) :
    thueMorseBit (2 * n + 1) = 1 - thueMorseBit n := by
  unfold thueMorseBit
  rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 2) (by omega : 0 < 2 * n + 1)]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hmod, hdiv, List.sum_cons]
  omega

private lemma thueMorseBit_even_ne_odd (m : ℕ) :
    thueMorseBit (2 * m) ≠ thueMorseBit (2 * m + 1) := by
  rw [thueMorseBit_two_mul, thueMorseBit_two_mul_add_one]
  have h := thueMorseBit_le_one m
  omega

private lemma thueMorseBit_four_mul_add_one (n : ℕ) :
    thueMorseBit (4 * n + 1) = 1 - thueMorseBit n := by
  have h1 : 4 * n + 1 = 2 * (2 * n) + 1 := by omega
  rw [h1, thueMorseBit_two_mul_add_one, thueMorseBit_two_mul]

private lemma thueMorseBit_four_mul_add_two (n : ℕ) :
    thueMorseBit (4 * n + 2) = 1 - thueMorseBit n := by
  have h2 : 4 * n + 2 = 2 * (2 * n + 1) := by omega
  rw [h2, thueMorseBit_two_mul, thueMorseBit_two_mul_add_one]

/-! ## Part 2: `{0, F}` hexadecimal word valuation, shifts, complement, and lexicographic order -/

private def wordShift (k : ℕ) (w : ℕ → ℕ) : ℕ → ℕ :=
  fun j => w (k + j)

private def wordComp (w : ℕ → ℕ) : ℕ → ℕ :=
  fun j => 1 - w j

private def wordMu (w : ℕ → ℕ) : ℕ → ℕ :=
  fun j => if j % 2 = 0 then w (j / 2) else 1 - w (j / 2)

private def IsBinWord (w : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, w j ≤ 1

private def wordLexLe (u v : ℕ → ℕ) : Prop :=
  (∀ j : ℕ, u j = v j) ∨ ∃ m : ℕ, (∀ j < m, u j = v j) ∧ u m < v m

private noncomputable def wordHexTerm (w : ℕ → ℕ) (j : ℕ) : ℝ :=
  (15 * (w j : ℝ)) / (16 : ℝ) ^ (j + 1)

private noncomputable def wordHexVal (w : ℕ → ℕ) : ℝ :=
  ∑' j : ℕ, wordHexTerm w j

/-- Individual term `(15 * t_j) / 16 ^ (j + 1)` of the hexadecimal Thue–Morse constant. -/
@[expose] noncomputable def thueMorseHexTerm (j : ℕ) : ℝ :=
  (15 * (thueMorseBit j : ℝ)) / (16 : ℝ) ^ (j + 1)

/-- Sharp irrational hexadecimal central-interval threshold
`τ_TM = ∑' j, (15 * t_j) / 16 ^ (j + 1) ≈ 0.0622701682`. -/
@[expose] noncomputable def thueMorseHexConst : ℝ :=
  ∑' j : ℕ, thueMorseHexTerm j

private lemma isBinWord_thueMorseBit : IsBinWord thueMorseBit :=
  thueMorseBit_le_one

private lemma thueMorseHexConst_eq_wordHexVal :
    thueMorseHexConst = wordHexVal thueMorseBit := rfl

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

/-- `thueMorseHexTerm` sums to `thueMorseHexConst`. -/
theorem hasSum_thueMorseHexTerm : HasSum thueMorseHexTerm thueMorseHexConst :=
  (summable_wordHexTerm isBinWord_thueMorseBit).hasSum

private lemma wordHexVal_nonneg (w : ℕ → ℕ) : 0 ≤ wordHexVal w :=
  tsum_nonneg (wordHexTerm_nonneg w)

private lemma wordHexVal_le_one {w : ℕ → ℕ} (hw : IsBinWord w) : wordHexVal w ≤ 1 := by
  unfold wordHexVal
  rw [← tsum_fifteen_div_sixteen_pow]
  exact (summable_wordHexTerm hw).tsum_le_tsum (wordHexTerm_le hw)
    summable_fifteen_div_sixteen_pow

private lemma isBinWord_shift {w : ℕ → ℕ} (hw : IsBinWord w) (k : ℕ) :
    IsBinWord (wordShift k w) :=
  fun j => hw (k + j)

private lemma isBinWord_comp (w : ℕ → ℕ) : IsBinWord (wordComp w) := by
  intro j
  unfold wordComp
  omega

private lemma wordHexVal_split {w : ℕ → ℕ} (hw : IsBinWord w) (m : ℕ) :
    wordHexVal w =
      (∑ j ∈ Finset.range m, wordHexTerm w j) +
        wordHexVal (wordShift m w) / (16 : ℝ) ^ m := by
  have hsum := (summable_wordHexTerm hw).sum_add_tsum_nat_add m
  unfold wordHexVal
  rw [← hsum]
  congr 1
  have htail : (fun i : ℕ => wordHexTerm w (i + m)) =
      (fun i : ℕ => (1 / (16 : ℝ) ^ m) * wordHexTerm (wordShift m w) i) := by
    funext i
    unfold wordHexTerm wordShift
    rw [Nat.add_comm i m, show m + i + 1 = m + (i + 1) by omega, pow_add]
    ring
  rw [htail, tsum_mul_left]
  ring

private lemma wordHexVal_comp {w : ℕ → ℕ} (hw : IsBinWord w) :
    wordHexVal (wordComp w) = 1 - wordHexVal w := by
  have hadd : wordHexVal w + wordHexVal (wordComp w) = 1 := by
    unfold wordHexVal
    rw [← (summable_wordHexTerm hw).tsum_add (summable_wordHexTerm (isBinWord_comp w)),
      ← tsum_fifteen_div_sixteen_pow]
    congr 1
    funext j
    unfold wordHexTerm wordComp
    have hwj := hw j
    have hcast : ((1 - w j : ℕ) : ℝ) = 1 - (w j : ℝ) := by
      rw [Nat.cast_sub hwj, Nat.cast_one]
    rw [hcast]
    ring
  linarith

private lemma wordHexVal_lt_one_of_exists_zero {w : ℕ → ℕ} (hw : IsBinWord w)
    (h0 : ∃ m : ℕ, w m = 0) : wordHexVal w < 1 := by
  obtain ⟨m, hm⟩ := h0
  have hcomp1 : wordComp w m = 1 := by unfold wordComp; omega
  have hpos : 0 < wordHexVal (wordComp w) := by
    rw [wordHexVal_split (isBinWord_comp w) (m + 1)]
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    have hterm_pos : 0 < wordHexTerm (wordComp w) m := by
      unfold wordHexTerm
      rw [hcomp1]
      positivity
    have hsum_ge : wordHexTerm (wordComp w) m ≤
        ∑ j ∈ Finset.range (m + 1), wordHexTerm (wordComp w) j :=
      Finset.single_le_sum (fun j _ => wordHexTerm_nonneg _ j) hmem
    have htail_nn : 0 ≤ wordHexVal (wordShift (m + 1) (wordComp w)) / (16 : ℝ) ^ (m + 1) :=
      div_nonneg (wordHexVal_nonneg _) (by positivity)
    linarith
  have hc := wordHexVal_comp hw
  linarith

private lemma wordHexVal_sub_ge_of_first_diff {u v : ℕ → ℕ} (hu : IsBinWord u) (hv : IsBinWord v)
    (m : ℕ) (hpre : ∀ j < m, u j = v j) (hum : u m = 0) (hvm : v m = 1) :
    (14 : ℝ) / (16 : ℝ) ^ (m + 1) ≤ wordHexVal v - wordHexVal u := by
  rw [wordHexVal_split hv (m + 1), wordHexVal_split hu (m + 1)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hpre_sum : (∑ j ∈ Finset.range m, wordHexTerm u j) =
      ∑ j ∈ Finset.range m, wordHexTerm v j := by
    apply Finset.sum_congr rfl
    intro j hj
    unfold wordHexTerm
    rw [hpre j (Finset.mem_range.mp hj)]
  rw [hpre_sum]
  have htu : wordHexTerm u m = 0 := by unfold wordHexTerm; rw [hum]; simp
  have htv : wordHexTerm v m = (15 : ℝ) / (16 : ℝ) ^ (m + 1) := by
    unfold wordHexTerm; rw [hvm]; ring
  rw [htu, htv]
  have hv_tail : 0 ≤ wordHexVal (wordShift (m + 1) v) / (16 : ℝ) ^ (m + 1) :=
    div_nonneg (wordHexVal_nonneg _) (by positivity)
  have hu_tail : wordHexVal (wordShift (m + 1) u) / (16 : ℝ) ^ (m + 1) ≤
      1 / (16 : ℝ) ^ (m + 1) := by
    apply div_le_div_of_nonneg_right (wordHexVal_le_one (isBinWord_shift hu (m + 1)))
      (by positivity)
  have h14 : (15 : ℝ) / (16 : ℝ) ^ (m + 1) - 1 / (16 : ℝ) ^ (m + 1) =
      (14 : ℝ) / (16 : ℝ) ^ (m + 1) := by ring
  linarith

private lemma exists_first_diff_of_ne {u v : ℕ → ℕ} (hne : ∃ k : ℕ, u k ≠ v k) :
    ∃ m : ℕ, (∀ j < m, u j = v j) ∧ u m ≠ v m := by
  classical
  refine ⟨Nat.find hne, ?_, Nat.find_spec hne⟩
  intro j hj
  by_contra hne_j
  exact Nat.find_min hne hj hne_j

private lemma wordHexVal_lt_of_first_diff {u v : ℕ → ℕ} (hu : IsBinWord u) (hv : IsBinWord v)
    (m : ℕ) (hpre : ∀ j < m, u j = v j) (hlt : u m < v m) :
    wordHexVal u < wordHexVal v := by
  have hum : u m = 0 := by have := hv m; omega
  have hvm : v m = 1 := by have := hv m; omega
  have hge := wordHexVal_sub_ge_of_first_diff hu hv m hpre hum hvm
  have hpos : (0 : ℝ) < (14 : ℝ) / (16 : ℝ) ^ (m + 1) := by positivity
  linarith

private lemma wordHexVal_le_iff_wordLexLe {u v : ℕ → ℕ} (hu : IsBinWord u) (hv : IsBinWord v) :
    wordHexVal u ≤ wordHexVal v ↔ wordLexLe u v := by
  constructor
  · intro hle
    by_cases hall : ∀ j : ℕ, u j = v j
    · exact Or.inl hall
    · push Not at hall
      obtain ⟨m, hpre, hne⟩ := exists_first_diff_of_ne hall
      rcases lt_trichotomy (u m) (v m) with hlt | heq | hgt
      · exact Or.inr ⟨m, hpre, hlt⟩
      · exact absurd heq hne
      · have hv_lt := wordHexVal_lt_of_first_diff hv hu m (fun j hj => (hpre j hj).symm) hgt
        linarith
  · rintro (hall | ⟨m, hpre, hlt⟩)
    · have heq : u = v := funext hall
      rw [heq]
    · exact (wordHexVal_lt_of_first_diff hu hv m hpre hlt).le

private lemma wordHexVal_inj {u v : ℕ → ℕ} (hu : IsBinWord u) (hv : IsBinWord v)
    (heq : wordHexVal u = wordHexVal v) : u = v := by
  funext j
  by_contra hne
  obtain ⟨m, hpre, hne_m⟩ := exists_first_diff_of_ne ⟨j, hne⟩
  rcases lt_trichotomy (u m) (v m) with hlt | hsame | hgt
  · have := wordHexVal_lt_of_first_diff hu hv m hpre hlt; linarith
  · exact hne_m hsame
  · have := wordHexVal_lt_of_first_diff hv hu m (fun i hi => (hpre i hi).symm) hgt; linarith

private lemma pow_mul_wordHexVal_eq_nat_add {w : ℕ → ℕ} (hw : IsBinWord w) (n : ℕ) :
    ∃ M : ℕ, (16 : ℝ) ^ n * wordHexVal w = (M : ℝ) + wordHexVal (wordShift n w) := by
  rw [wordHexVal_split hw n]
  have h16 : ((16 : ℝ) ^ n) ≠ 0 := by positivity
  refine ⟨∑ j ∈ Finset.range n, 15 * w j * 16 ^ (n - 1 - j), ?_⟩
  rw [mul_add, mul_div_cancel₀ _ h16]
  congr 1
  rw [Finset.mul_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hlt : j < n := Finset.mem_range.mp hj
  unfold wordHexTerm
  push_cast
  have hpow : (16 : ℝ) ^ n = (16 : ℝ) ^ (n - 1 - j) * (16 : ℝ) ^ (j + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hden : ((16 : ℝ) ^ (j + 1)) ≠ 0 := by positivity
  rw [hpow]
  field_simp

private lemma fract_pow_mul_wordHexVal_eq {w : ℕ → ℕ} (hw : IsBinWord w) (n : ℕ)
    (h0 : ∃ m : ℕ, w (n + m) = 0) :
    Int.fract ((16 : ℝ) ^ n * wordHexVal w) = wordHexVal (wordShift n w) := by
  obtain ⟨M, hM⟩ := pow_mul_wordHexVal_eq_nat_add hw n
  rw [hM, add_comm, show ((M : ℕ) : ℝ) = ((M : ℤ) : ℝ) by norm_num, Int.fract_add_intCast]
  exact Int.fract_eq_self.mpr ⟨wordHexVal_nonneg _,
    wordHexVal_lt_one_of_exists_zero (isBinWord_shift hw n) h0⟩

/-! ## Part 3: Rational & 10-decimal-place brackets for `thueMorseHexConst` -/

/-- Rational enclosures `1 / 17 < 255 / 4096 < 16 / 257 < thueMorseHexConst < 271 / 4352 < 1 / 16`
separating the irrational Thue–Morse cutoff from the rational two-cycle endpoint `1 / 17` and the
`{0, F}` digit wall `1 / 16`. -/
theorem thueMorseHexConst_rational_brackets :
    (1 : ℝ) / 17 < 255 / 4096 ∧
      (255 : ℝ) / 4096 < 16 / 257 ∧
      (16 : ℝ) / 257 < thueMorseHexConst ∧
      thueMorseHexConst < 271 / 4352 ∧
      (271 : ℝ) / 4352 < 1 / 16 := by
  have hsplit8 := wordHexVal_split isBinWord_thueMorseBit 8
  rw [← thueMorseHexConst_eq_wordHexVal] at hsplit8
  have hb0 : thueMorseBit 0 = 0 := by decide
  have hb1 : thueMorseBit 1 = 1 := by decide
  have hb2 : thueMorseBit 2 = 1 := by decide
  have hb3 : thueMorseBit 3 = 0 := by decide
  have hb4 : thueMorseBit 4 = 1 := by decide
  have hb5 : thueMorseBit 5 = 0 := by decide
  have hb6 : thueMorseBit 6 = 0 := by decide
  have hb7 : thueMorseBit 7 = 1 := by decide
  have hsum8 : (∑ j ∈ Finset.range 8, wordHexTerm thueMorseBit j) =
      (267448335 : ℝ) / 16 ^ 8 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [wordHexTerm, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  rw [hsum8] at hsplit8
  have htail_nn : 0 ≤ wordHexVal (wordShift 8 thueMorseBit) / (16 : ℝ) ^ 8 :=
    div_nonneg (wordHexVal_nonneg _) (by positivity)
  have htail_le : wordHexVal (wordShift 8 thueMorseBit) / (16 : ℝ) ^ 8 ≤ 1 / (16 : ℝ) ^ 8 :=
    div_le_div_of_nonneg_right (wordHexVal_le_one (isBinWord_shift isBinWord_thueMorseBit 8))
      (by positivity)
  have hlo8 : (16 : ℝ) / 257 < (267448335 : ℝ) / 16 ^ 8 := by norm_num
  have hhi8 : (267448335 : ℝ) / 16 ^ 8 + 1 / (16 : ℝ) ^ 8 < 271 / 4352 := by norm_num
  refine ⟨by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  · linarith
  · linarith

/-- Certified 10-decimal-place rounding enclosure
`6227016815 / 10 ^ 11 < thueMorseHexConst < 6227016825 / 10 ^ 11` (`τ_TM ≈ 0.0622701682`). -/
theorem thueMorseHexConst_decimal_enclosure :
    (6227016815 : ℝ) / 10 ^ 11 < thueMorseHexConst ∧
      thueMorseHexConst < (6227016825 : ℝ) / 10 ^ 11 := by
  have hsplit16 := wordHexVal_split isBinWord_thueMorseBit 16
  rw [← thueMorseHexConst_eq_wordHexVal] at hsplit16
  have hb0 : thueMorseBit 0 = 0 := by decide
  have hb1 : thueMorseBit 1 = 1 := by decide
  have hb2 : thueMorseBit 2 = 1 := by decide
  have hb3 : thueMorseBit 3 = 0 := by decide
  have hb4 : thueMorseBit 4 = 1 := by decide
  have hb5 : thueMorseBit 5 = 0 := by decide
  have hb6 : thueMorseBit 6 = 0 := by decide
  have hb7 : thueMorseBit 7 = 1 := by decide
  have hb8 : thueMorseBit 8 = 1 := by decide
  have hb9 : thueMorseBit 9 = 0 := by decide
  have hb10 : thueMorseBit 10 = 0 := by decide
  have hb11 : thueMorseBit 11 = 1 := by decide
  have hb12 : thueMorseBit 12 = 0 := by decide
  have hb13 : thueMorseBit 13 = 1 := by decide
  have hb14 : thueMorseBit 14 = 1 := by decide
  have hb15 : thueMorseBit 15 = 0 := by decide
  have hsum16 : (∑ j ∈ Finset.range 16, wordHexTerm thueMorseBit j) =
      (1148681856222171120 : ℝ) / 16 ^ 16 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [wordHexTerm, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7,
      hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15]
  rw [hsum16] at hsplit16
  have htail_nn : 0 ≤ wordHexVal (wordShift 16 thueMorseBit) / (16 : ℝ) ^ 16 :=
    div_nonneg (wordHexVal_nonneg _) (by positivity)
  have htail_le : wordHexVal (wordShift 16 thueMorseBit) / (16 : ℝ) ^ 16 ≤ 1 / (16 : ℝ) ^ 16 :=
    div_le_div_of_nonneg_right (wordHexVal_le_one (isBinWord_shift isBinWord_thueMorseBit 16))
      (by positivity)
  have hlo16 : (6227016815 : ℝ) / 10 ^ 11 < (1148681856222171120 : ℝ) / 16 ^ 16 := by norm_num
  have hhi16 : (1148681856222171120 : ℝ) / 16 ^ 16 + 1 / (16 : ℝ) ^ 16 <
      (6227016825 : ℝ) / 10 ^ 11 := by norm_num
  constructor <;> linarith

/-! ## Part 4: Sharpness among irrationals (`Irrational τ_TM` & `Ioo τ_TM (1 - τ_TM)` avoidance) -/

private lemma thueMorseBit_exists_zero_after (n : ℕ) :
    ∃ m : ℕ, thueMorseBit (n + m) = 0 := by
  rcases thueMorseBit_eq_zero_or_one (2 * n) with h0 | h1
  · exact ⟨n, by simpa only [two_mul] using h0⟩
  · refine ⟨n + 1, ?_⟩
    have hneq := thueMorseBit_even_ne_odd n
    have hle := thueMorseBit_le_one (2 * n + 1)
    have hidx : n + (n + 1) = 2 * n + 1 := by omega
    rw [hidx]
    omega

private lemma thueMorseBit_not_eventually_periodic :
    ¬ ∃ K P : ℕ, 0 < P ∧ ∀ m ≥ K, thueMorseBit (m + P) = thueMorseBit m := by
  rintro ⟨K, P, hP0, hper⟩
  revert K hP0 hper
  induction P using Nat.strong_induction_on with
  | ind P ih =>
    intro K hP0 hper
    rcases Nat.even_or_odd' P with ⟨P', rfl | rfl⟩
    · refine ih P' (by omega) K (by omega) ?_
      intro m hm
      have h2m : 2 * m ≥ K := by omega
      calc
        thueMorseBit (m + P') = thueMorseBit (2 * (m + P')) := (thueMorseBit_two_mul _).symm
        _ = thueMorseBit (2 * m + 2 * P') := by ring_nf
        _ = thueMorseBit (2 * m) := hper (2 * m) h2m
        _ = thueMorseBit m := thueMorseBit_two_mul m
    · have h1 : 4 * K + 1 ≥ K := by omega
      have h2 : 4 * K + 2 ≥ K := by omega
      have heq1 := hper (4 * K + 1) h1
      have heq2 := hper (4 * K + 2) h2
      have hpair : thueMorseBit (4 * K + 1) = thueMorseBit (4 * K + 2) := by
        rw [thueMorseBit_four_mul_add_one, thueMorseBit_four_mul_add_two]
      let r : ℕ := 2 * K + P' + 1
      have hr0 : (4 * K + 1) + (2 * P' + 1) = 2 * r := by dsimp [r]; omega
      have hr1 : (4 * K + 2) + (2 * P' + 1) = 2 * r + 1 := by dsimp [r]; omega
      rw [hr0] at heq1
      rw [hr1] at heq2
      exact thueMorseBit_even_ne_odd r (by omega)

/-- `thueMorseHexConst` (`τ_TM`) is irrational. -/
theorem irrational_thueMorseHexConst : Irrational thueMorseHexConst := by
  intro ⟨q, hq⟩
  have hpos_real : 0 < thueMorseHexConst := by
    have hb := thueMorseHexConst_rational_brackets
    linarith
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
  obtain ⟨m₁, m₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hex_lt : ∃ i j : ℕ, i < j ∧ (16 ^ i * a) % b = (16 ^ j * a) % b := by
    rcases lt_trichotomy m₁.val m₂.val with hlt | heq | hgt
    · exact ⟨m₁.val, m₂.val, hlt, congrArg Fin.val hfeq⟩
    · exact absurd (Fin.ext heq) hne
    · exact ⟨m₂.val, m₁.val, hgt, (congrArg Fin.val hfeq).symm⟩
  obtain ⟨i, j, hij, hmod_eq⟩ := hex_lt
  have hfract_rat : ∀ n : ℕ,
      Int.fract ((16 : ℝ) ^ n * thueMorseHexConst) = (((16 ^ n * a) % b : ℕ) : ℝ) / (b : ℝ) := by
    intro n
    rw [← hq, hq_eq]
    have hdiv := (Nat.div_add_mod (16 ^ n * a) b).symm
    have hb_ne : (b : ℝ) ≠ 0 := by positivity
    have hsplit : (16 : ℝ) ^ n * ((a : ℝ) / (b : ℝ)) =
        (((16 ^ n * a) % b : ℕ) : ℝ) / (b : ℝ) + ((((16 ^ n * a) / b : ℕ) : ℤ) : ℝ) := by
      have hcast : ((16 ^ n * a : ℕ) : ℝ) =
          ((b * ((16 ^ n * a) / b) + (16 ^ n * a) % b : ℕ) : ℝ) := by rw [← hdiv]
      push_cast at hcast ⊢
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
  have hval_eq : wordHexVal (wordShift i thueMorseBit) =
      wordHexVal (wordShift j thueMorseBit) := by
    have hfi := fract_pow_mul_wordHexVal_eq isBinWord_thueMorseBit i
      (thueMorseBit_exists_zero_after i)
    have hfj := fract_pow_mul_wordHexVal_eq isBinWord_thueMorseBit j
      (thueMorseBit_exists_zero_after j)
    rw [← thueMorseHexConst_eq_wordHexVal] at hfi hfj
    rw [← hfi, ← hfj, hfract_rat i, hfract_rat j, hmod_eq]
  have hshift_eq := wordHexVal_inj
    (isBinWord_shift isBinWord_thueMorseBit i)
    (isBinWord_shift isBinWord_thueMorseBit j) hval_eq
  refine thueMorseBit_not_eventually_periodic ⟨i, j - i, by omega, ?_⟩
  intro m hm
  have h1 : i + (m - i) = m := by omega
  have h2 : j + (m - i) = m + (j - i) := by omega
  have hpt := congrFun hshift_eq (m - i)
  unfold wordShift at hpt
  rw [h1, h2] at hpt
  exact hpt.symm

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
      have h := hall (2 * j)
      simpa only [wordMu_two_mul] using h
    · right
      rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
      · refine ⟨q, ?_, ?_⟩
        · intro j hj
          simpa only [wordMu_two_mul] using hpre (2 * j) (by omega)
        · simpa only [wordMu_two_mul] using hlt
      · have heq_even := hpre (2 * q) (by omega)
        rw [wordMu_two_mul, wordMu_two_mul] at heq_even
        rw [wordMu_two_mul_add_one, wordMu_two_mul_add_one, heq_even] at hlt
        exact absurd hlt (Nat.lt_irrefl _)
  · rintro (hall | ⟨m, hpre, hlt⟩)
    · left
      intro j
      rw [show u = v from funext hall]
    · right
      refine ⟨2 * m, ?_, ?_⟩
      · intro j hj
        rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
        · rw [wordMu_two_mul, wordMu_two_mul, hpre q (by omega)]
        · rw [wordMu_two_mul_add_one, wordMu_two_mul_add_one, hpre q (by omega)]
      · simpa only [wordMu_two_mul] using hlt

private lemma thueMorseBit_suffix_lexLe (n : ℕ) :
    (thueMorseBit n = 0 → wordLexLe (wordShift n thueMorseBit) thueMorseBit) ∧
      (thueMorseBit n = 1 → wordLexLe (wordComp (wordShift n thueMorseBit)) thueMorseBit) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · constructor
      · intro _; exact Or.inl (fun j => by simp [wordShift])
      · intro h; simp [thueMorseBit_zero] at h
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm_lt : m < 2 * m := by omega
        obtain ⟨ih0, ih1⟩ := ih m hm_lt
        have hsh : wordShift (2 * m) thueMorseBit = wordMu (wordShift m thueMorseBit) := by
          simpa only [wordMu_thueMorseBit] using wordShift_two_mul_wordMu m thueMorseBit
        constructor
        · intro h0
          rw [thueMorseBit_two_mul] at h0
          have h0_mu := wordLexLe_wordMu_iff.mpr (ih0 h0)
          rwa [wordMu_thueMorseBit, ← hsh] at h0_mu
        · intro h1
          rw [thueMorseBit_two_mul] at h1
          have h1_mu := wordLexLe_wordMu_iff.mpr (ih1 h1)
          rwa [wordMu_thueMorseBit, ← wordComp_wordMu, ← hsh] at h1_mu
      · have ht0 : thueMorseBit 0 = 0 := by decide
        have ht1 : thueMorseBit 1 = 1 := by decide
        have ht2 : thueMorseBit 2 = 1 := by decide
        constructor
        · intro h0
          right
          rcases thueMorseBit_eq_zero_or_one (m + 1) with hm1_0 | hm1_1
          · refine ⟨1, ?_, ?_⟩
            · intro j hj
              have hj0 : j = 0 := by omega
              subst hj0
              simpa [wordShift, ht0] using h0
            · have h2m2 : (2 * m + 1) + 1 = 2 * (m + 1) := by omega
              unfold wordShift
              rw [h2m2, thueMorseBit_two_mul, hm1_0, ht1]
              decide
          · refine ⟨2, ?_, ?_⟩
            · intro j hj
              rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
              · simpa [wordShift, ht0] using h0
              · have h2m2 : (2 * m + 1) + 1 = 2 * (m + 1) := by omega
                unfold wordShift
                rw [h2m2, thueMorseBit_two_mul, hm1_1, ht1]
            · have h2m3 : (2 * m + 1) + 2 = 2 * (m + 1) + 1 := by omega
              unfold wordShift
              rw [h2m3, thueMorseBit_two_mul_add_one, hm1_1, ht2]
              decide
        · intro h1
          right
          rcases thueMorseBit_eq_zero_or_one (m + 1) with hm1_0 | hm1_1
          · refine ⟨2, ?_, ?_⟩
            · intro j hj
              rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
              · simp [wordComp, wordShift, h1, ht0]
              · have h2m2 : (2 * m + 1) + 1 = 2 * (m + 1) := by omega
                unfold wordComp wordShift
                rw [h2m2, thueMorseBit_two_mul, hm1_0, ht1]
            · have h2m3 : (2 * m + 1) + 2 = 2 * (m + 1) + 1 := by omega
              unfold wordComp wordShift
              rw [h2m3, thueMorseBit_two_mul_add_one, hm1_0, ht2]
              decide
          · refine ⟨1, ?_, ?_⟩
            · intro j hj
              have hj0 : j = 0 := by omega
              subst hj0
              simp [wordComp, wordShift, h1, ht0]
            · have h2m2 : (2 * m + 1) + 1 = 2 * (m + 1) := by omega
              unfold wordComp wordShift
              rw [h2m2, thueMorseBit_two_mul, hm1_1, ht1]
              decide

/-- The hexadecimal orbit of `thueMorseHexConst` never enters
`Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)`, proving sharpness of `thueMorseHexConst`
among all irrational real orbits. -/
theorem thueMorseHexConst_orbit_not_mem_Ioo (n : ℕ) :
    Int.fract ((16 : ℝ) ^ n * thueMorseHexConst) ∉
      Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) := by
  have hfr := fract_pow_mul_wordHexVal_eq isBinWord_thueMorseBit n
    (thueMorseBit_exists_zero_after n)
  rw [← thueMorseHexConst_eq_wordHexVal] at hfr
  rw [hfr]
  obtain ⟨hl0, hl1⟩ := thueMorseBit_suffix_lexLe n
  rcases thueMorseBit_eq_zero_or_one n with h0 | h1
  · have hle : wordHexVal (wordShift n thueMorseBit) ≤ thueMorseHexConst := by
      rw [thueMorseHexConst_eq_wordHexVal,
        wordHexVal_le_iff_wordLexLe (isBinWord_shift isBinWord_thueMorseBit n)
          isBinWord_thueMorseBit]
      exact hl0 h0
    intro hmem
    linarith [hmem.1]
  · have hle : wordHexVal (wordComp (wordShift n thueMorseBit)) ≤ thueMorseHexConst := by
      rw [thueMorseHexConst_eq_wordHexVal,
        wordHexVal_le_iff_wordLexLe (isBinWord_comp _) isBinWord_thueMorseBit]
      exact hl1 h1
    rw [wordHexVal_comp (isBinWord_shift isBinWord_thueMorseBit n)] at hle
    intro hmem
    linarith [hmem.2]

/-! ## Part 5: Doublet spacing, iterated `μ`-desubstitution, and sharp `δ < τ_TM` visitation -/

private def IsAperiodicWord (w : ℕ → ℕ) : Prop :=
  ¬ ∃ K P : ℕ, 0 < P ∧ ∀ j ≥ K, w (j + P) = w j

private def SatisfiesTMLexBound (w : ℕ → ℕ) : Prop :=
  ∀ k : ℕ,
    (w k = 0 → wordLexLe (wordShift k w) thueMorseBit) ∧
      (w k = 1 → wordLexLe (wordComp (wordShift k w)) thueMorseBit)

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

private lemma no_triple_after_transition {w : ℕ → ℕ} (hw : IsBinWord w)
    (hlex : SatisfiesTMLexBound w) (m₀ : ℕ) (htrans : w (m₀ + 1) ≠ w m₀) :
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
      have h3 := not_zero_one_one_one_of_lexLe (isBinWord_shift hw m₀) ((hlex m₀).1 h0)
        (by simpa [wordShift] using h0)
        (by simpa [wordShift] using hw1)
        (by unfold wordShift; rw [← heq1]; exact hw1)
      unfold wordShift at h3
      rw [show m₀ + 3 = m₀ + 1 + 2 by omega] at h3
      omega
    · have hw1 : w (m₀ + 1) = 0 := by omega
      have hc := satisfiesTMLexBound_comp hw hlex m₀
      have hc0 : wordComp w m₀ = 0 := by unfold wordComp; omega
      have h3 := not_zero_one_one_one_of_lexLe (isBinWord_shift (isBinWord_comp w) m₀)
        (hc.1 hc0)
        (by simpa [wordShift] using hc0)
        (by simp [wordShift, wordComp, hw1])
        (by unfold wordShift wordComp; rw [← heq1]; simp [hw1])
      unfold wordShift wordComp at h3
      rw [show m₀ + 3 = m₀ + 1 + 2 by omega] at h3
      have := hw (m₀ + 1 + 2)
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
      have h3 := not_zero_one_one_one_of_lexLe (isBinWord_shift hw q)
        ((hlex q).1 h0)
        (by simpa [wordShift] using h0)
        (by simpa [wordShift] using hw1)
        (by unfold wordShift; rw [← hq1_eq]; exact hw1)
      unfold wordShift at h3
      omega
    · have hw1 : w (q + 1) = 0 := by omega
      have hc := satisfiesTMLexBound_comp hw hlex q
      have hc0 : wordComp w q = 0 := by unfold wordComp; omega
      have h3 := not_zero_one_one_one_of_lexLe
        (isBinWord_shift (isBinWord_comp w) q)
        (hc.1 hc0)
        (by simpa [wordShift] using hc0)
        (by simp [wordShift, wordComp, hw1])
        (by unfold wordShift wordComp; rw [← hq1_eq]; simp [hw1])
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
    have hp1 : p ≥ 1 := by omega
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
    · rw [wordMu_two_mul]
      rfl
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
      have hwk0 : w (S + 2 * k) = 0 := hvk0
      have hle_mu := hk0 hwk0
      rw [← hsh_k, ← wordMu_thueMorseBit] at hle_mu
      exact wordLexLe_wordMu_iff.mp hle_mu
    · intro hvk1
      have hwk1 : w (S + 2 * k) = 1 := hvk1
      have hle_mu := hk1 hwk1
      rw [← hsh_k, wordComp_wordMu, ← wordMu_thueMorseBit] at hle_mu
      exact wordLexLe_wordMu_iff.mp hle_mu
  exact ⟨S, v, hv_bin, hmu, hv_ap, hv_lex⟩

private lemma wordShift_comp (a b : ℕ) (w : ℕ → ℕ) :
    wordShift b (wordShift a w) = wordShift (a + b) w := by
  funext j
  unfold wordShift
  congr 1
  omega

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

private lemma irrational_word_of_avoid_thueMorse (x : ℝ) (hx : Irrational x) (N₀ : ℕ)
    (havoid : ∀ k : ℕ,
      Int.fract ((16 : ℝ) ^ (N₀ + k) * x) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)) :
    ∃ u : ℕ → ℕ, IsBinWord u ∧ IsAperiodicWord u ∧ SatisfiesTMLexBound u ∧
      ∀ k : ℕ, Int.fract ((16 : ℝ) ^ (N₀ + k) * x) = wordHexVal (wordShift k u) := by
  have htm_bounds := thueMorseHexConst_rational_brackets
  have htm_lt : thueMorseHexConst < 1 / 16 := by linarith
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
  have hy_dichot : ∀ k : ℕ,
      (0 < y k ∧ y k ≤ thueMorseHexConst) ∨ (1 - thueMorseHexConst ≤ y k ∧ y k < 1) := by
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
    by_cases hlo : Int.fract ((16 : ℝ) ^ (N₀ + k) * x) ≤ thueMorseHexConst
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
  have hy_rec : ∀ k : ℕ, y k = wordHexTerm u k * (16 : ℝ) ^ k + y (k + 1) / 16 := by
    intro k
    rcases hy_dichot k with ⟨hpos, hlo⟩ | ⟨hhi, hlt1⟩
    · have hlt16 : y k < 1 / 16 := lt_of_le_of_lt hlo htm_lt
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
  have hy_eq_val : ∀ k : ℕ, y k = wordHexVal (wordShift k u) := by
    intro k
    by_contra hne
    have hpos : 0 < |y k - wordHexVal (wordShift k u)| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt
      (1 / |y k - wordHexVal (wordShift k u)|) (by norm_num : (1 : ℝ) < 16)
    have hlt_pow : 1 / (16 : ℝ) ^ m < |y k - wordHexVal (wordShift k u)| := by
      have hp : 0 < (16 : ℝ) ^ m := by positivity
      exact (div_lt_iff₀ hp).mpr (by
        have := (div_lt_iff₀ hpos).mp hm
        linarith)
    have hdiff_le : |y k - wordHexVal (wordShift k u)| ≤ 1 / (16 : ℝ) ^ m := by
      have hf := hy_finite k m
      have hs := wordHexVal_split (isBinWord_shift hu_bin k) m
      have hy_nn : 0 ≤ y (k + m) / (16 : ℝ) ^ m :=
        div_nonneg (Int.fract_nonneg _) (by positivity)
      have hy_le : y (k + m) / (16 : ℝ) ^ m ≤ 1 / (16 : ℝ) ^ m :=
        div_le_div_of_nonneg_right (Int.fract_lt_one _).le (by positivity)
      have hw_nn : 0 ≤ wordHexVal (wordShift m (wordShift k u)) / (16 : ℝ) ^ m :=
        div_nonneg (wordHexVal_nonneg _) (by positivity)
      have hw_le : wordHexVal (wordShift m (wordShift k u)) / (16 : ℝ) ^ m ≤ 1 / (16 : ℝ) ^ m :=
        div_le_div_of_nonneg_right
          (wordHexVal_le_one (isBinWord_shift (isBinWord_shift hu_bin k) m)) (by positivity)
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
  have hu_lex : SatisfiesTMLexBound u := by
    intro k
    rcases hy_dichot k with ⟨_, hlo⟩ | ⟨hhi, _⟩
    · have hlt16 : y k < 1 / 16 := lt_of_le_of_lt hlo htm_lt
      have huk : u k = 0 := by simp [u]; linarith
      constructor
      · intro _
        rw [← wordHexVal_le_iff_wordLexLe (isBinWord_shift hu_bin k) isBinWord_thueMorseBit,
          ← thueMorseHexConst_eq_wordHexVal, ← hy_eq_val k]
        exact hlo
      · intro h1; omega
    · have hgt16 : ¬ y k < 1 / 16 := by linarith
      have huk : u k = 1 := by simp [u]; linarith
      constructor
      · intro h0; omega
      · intro _
        rw [← wordHexVal_le_iff_wordLexLe (isBinWord_comp _) isBinWord_thueMorseBit,
          ← thueMorseHexConst_eq_wordHexVal,
          wordHexVal_comp (isBinWord_shift hu_bin k), ← hy_eq_val k]
        linarith
  exact ⟨u, hu_bin, hu_ap, hu_lex, hy_eq_val⟩

/-- Sharp universal base-16 irrational central-interval threshold: for **every** irrational `β`,
**every** `δ < thueMorseHexConst`, and **every** `N : ℕ`, there exists `n ≥ N` such that
`Int.fract (16 ^ n * β) ∈ Set.Ioo δ (1 - δ)`. -/
theorem irrational_cofinal_fract_mem_Ioo_thueMorse (β : ℝ) (hβ : Irrational β)
    (δ : ℝ) (hδ : δ < thueMorseHexConst) (N : ℕ) :
    ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * β) ∈ Set.Ioo δ (1 - δ) := by
  have htm_bounds := thueMorseHexConst_rational_brackets
  have htm_pos : 0 < thueMorseHexConst := by linarith
  have htm_lt16 : thueMorseHexConst < 1 / 16 := by linarith
  let η : ℝ := max δ 0
  have hη_lt : η < thueMorseHexConst := max_lt hδ htm_pos
  have hsub_Ioo : Set.Ioo η (1 - η) ⊆ Set.Ioo δ (1 - δ) := by
    intro y hy
    have hle : δ ≤ η := le_max_left δ 0
    exact ⟨lt_of_le_of_lt hle hy.1, lt_of_lt_of_le hy.2 (by linarith)⟩
  by_contra hnot
  have hall_η : ∀ m : ℕ, Int.fract ((16 : ℝ) ^ (N + m) * β) ∉ Set.Ioo η (1 - η) := by
    intro m hm
    exact hnot ⟨N + m, Nat.le_add_right N m, hsub_Ioo hm⟩
  have hall_tm : ∀ m : ℕ,
      Int.fract ((16 : ℝ) ^ (N + m) * β) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) := by
    intro m hm
    exact hall_η m ⟨lt_trans hη_lt hm.1, lt_trans hm.2 (by linarith)⟩
  obtain ⟨u, hu_bin, hu_ap, hu_lex, hy_eq⟩ :=
    irrational_word_of_avoid_thueMorse β hβ N hall_tm
  have hgap : 0 < thueMorseHexConst - η := by linarith
  obtain ⟨k, hk_pow⟩ := pow_unbounded_of_one_lt (1 / (thueMorseHexConst - η))
    (by norm_num : (1 : ℝ) < 16)
  have h2k_ge : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self)
  have h16_2k : (16 : ℝ) ^ k ≤ (16 : ℝ) ^ (2 ^ k) :=
    pow_le_pow_right₀ (by norm_num) h2k_ge
  have hinv_lt : 1 / (16 : ℝ) ^ (2 ^ k) < thueMorseHexConst - η := by
    have hp : 0 < (16 : ℝ) ^ (2 ^ k) := by positivity
    apply (div_lt_iff₀ hp).mpr
    have hk_mul := (div_lt_iff₀ hgap).mp hk_pow
    have hmul_le : (thueMorseHexConst - η) * (16 : ℝ) ^ k ≤
        (thueMorseHexConst - η) * (16 : ℝ) ^ (2 ^ k) :=
      mul_le_mul_of_nonneg_left h16_2k hgap.le
    linarith
  obtain ⟨S_k, v_k, hv_bin, hv_eq, hv_ap, _⟩ :=
    desubst_iter_of_aperiodic_tmLex hu_bin hu_ap hu_lex k
  have hex_zero : ∃ j : ℕ, v_k j = 0 := by
    by_contra hall1
    push Not at hall1
    refine hv_ap ⟨0, 1, by decide, ?_⟩
    intro j _
    have h1 := hv_bin j
    have h2 := hv_bin (j + 1)
    have h3 := hall1 j
    have h4 := hall1 (j + 1)
    omega
  obtain ⟨j₀, hj₀⟩ := hex_zero
  let m : ℕ := S_k + j₀ * 2 ^ k
  have hsh_m : wordShift m u = wordMu^[k] (wordShift j₀ v_k) := by
    dsimp [m]
    rw [← wordShift_comp, hv_eq, wordShift_pow_two_wordMu_iter k j₀ v_k]
  have hpre_eq : ∀ i < 2 ^ k, (wordShift m u) i = thueMorseBit i := by
    intro i hi
    rw [hsh_m]
    conv_rhs => rw [← wordMu_iter_thueMorseBit k]
    exact wordMu_iter_prefix_eq_of_zero k (wordShift j₀ v_k) thueMorseBit
      (by simp [wordShift, hj₀, thueMorseBit_zero]) i hi
  have hval_ge : thueMorseHexConst - 1 / (16 : ℝ) ^ (2 ^ k) ≤ wordHexVal (wordShift m u) := by
    have hs1 := wordHexVal_split (isBinWord_shift hu_bin m) (2 ^ k)
    have hs2 := wordHexVal_split isBinWord_thueMorseBit (2 ^ k)
    rw [← thueMorseHexConst_eq_wordHexVal] at hs2
    have hsum_eq : (∑ i ∈ Finset.range (2 ^ k), wordHexTerm (wordShift m u) i) =
        ∑ i ∈ Finset.range (2 ^ k), wordHexTerm thueMorseBit i := by
      apply Finset.sum_congr rfl
      intro i hi
      unfold wordHexTerm
      rw [hpre_eq i (Finset.mem_range.mp hi)]
    have htail1_nn : 0 ≤ wordHexVal (wordShift (2 ^ k) (wordShift m u)) / (16 : ℝ) ^ (2 ^ k) :=
      div_nonneg (wordHexVal_nonneg _) (by positivity)
    have htail2_le : wordHexVal (wordShift (2 ^ k) thueMorseBit) / (16 : ℝ) ^ (2 ^ k) ≤
        1 / (16 : ℝ) ^ (2 ^ k) :=
      div_le_div_of_nonneg_right
        (wordHexVal_le_one (isBinWord_shift isBinWord_thueMorseBit (2 ^ k))) (by positivity)
    linarith
  have hval_le : wordHexVal (wordShift m u) ≤ 1 / 16 := by
    have hs0 := wordHexVal_split (isBinWord_shift hu_bin m) 1
    have h0_bit : (wordShift m u) 0 = 0 := by
      rw [hpre_eq 0 (by positivity), thueMorseBit_zero]
    have hsum1 : (∑ i ∈ Finset.range 1, wordHexTerm (wordShift m u) i) = 0 := by
      simp [wordHexTerm, h0_bit]
    have htail_le : wordHexVal (wordShift 1 (wordShift m u)) / (16 : ℝ) ^ 1 ≤ 1 / 16 := by
      simpa using div_le_div_of_nonneg_right
        (wordHexVal_le_one (isBinWord_shift (isBinWord_shift hu_bin m) 1))
        (by norm_num : (0 : ℝ) ≤ 16)
    linarith
  apply hall_η m
  rw [hy_eq m]
  exact ⟨by linarith, by linarith⟩

/-- Every nonzero multi-shift BBP prefix combination visits `Set.Ioo δ (1 - δ)` arbitrarily late
for every `δ < thueMorseHexConst`. -/
theorem bbpMultiShiftPrefix_cofinal_mem_Ioo_thueMorse (d : ℕ) (u : Fin d → ℤ)
    (hM : bbpMultiShiftMultiplier d u ≠ 0) (δ : ℝ) (hδ : δ < thueMorseHexConst) (N : ℕ) :
    ∃ n ≥ N, Int.fract (bbpMultiShiftPrefix d u n) ∈ Set.Ioo δ (1 - δ) := by
  have htm_bounds := thueMorseHexConst_rational_brackets
  have htm_pos : 0 < thueMorseHexConst := by linarith
  let δ' : ℝ := max δ 0
  have hδ'_lt : δ' < thueMorseHexConst := max_lt hδ htm_pos
  have hδ_le : δ ≤ δ' := le_max_left δ 0
  let ε : ℝ := (thueMorseHexConst - δ') / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hδε_lt : δ' + ε < thueMorseHexConst := by dsimp [ε]; linarith
  have hirr : Irrational ((bbpMultiShiftMultiplier d u : ℝ) * Real.pi) := by
    have hq : ((bbpMultiShiftMultiplier d u : ℚ)) ≠ 0 := by exact_mod_cast hM
    simpa only [Rat.cast_intCast] using irrational_pi.ratCast_mul hq
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_bbpMultiShiftTail d u) ε hε_pos
  obtain ⟨n, hn_ge, hmem⟩ := irrational_cofinal_fract_mem_Ioo_thueMorse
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
    have hδ'_nn : 0 ≤ δ' := le_max_right δ 0
    apply Int.fract_eq_iff.mpr
    refine ⟨by linarith, by linarith, ⌊x⌋, ?_⟩
    ring
  refine ⟨n, (le_max_left N N₁).trans hn_ge, ?_⟩
  rw [hfr_eq]
  exact ⟨lt_of_le_of_lt hδ_le hsum_lo, lt_of_lt_of_le hsum_hi (by linarith)⟩

/-- Unconditional cofinal visits of `Real.pi`'s hexadecimal orbit to `Set.Ioo δ (1 - δ)` for
every `δ < thueMorseHexConst`. -/
theorem pi_orbit_cofinal_mem_Ioo_thueMorse (δ : ℝ) (hδ : δ < thueMorseHexConst) (N : ℕ) :
    ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo δ (1 - δ) :=
  irrational_cofinal_fract_mem_Ioo_thueMorse Real.pi irrational_pi δ hδ N

/-- Unconditional cofinal visits of `bbpRecurrence (n + 1)` to `Set.Ioo δ (1 - δ)` for every
`δ < thueMorseHexConst`. -/
theorem bbpRecurrence_cofinal_mem_Ioo_thueMorse (δ : ℝ) (hδ : δ < thueMorseHexConst) (N : ℕ) :
    ∃ n ≥ N, bbpRecurrence (n + 1) ∈ Set.Ioo δ (1 - δ) := by
  let u1 : Fin 1 → ℤ := fun _ => 1
  have hM : bbpMultiShiftMultiplier 1 u1 ≠ 0 := by decide
  obtain ⟨n, hn_ge, hmem⟩ := bbpMultiShiftPrefix_cofinal_mem_Ioo_thueMorse 1 u1 hM δ hδ N
  have hpref : bbpMultiShiftPrefix 1 u1 n = bbpPartialSum n := by
    unfold bbpMultiShiftPrefix u1
    simp
  rw [hpref, ← bbpRecurrence_succ_eq_fract_bbpPartialSum] at hmem
  exact ⟨n, hn_ge, hmem⟩

/-! ## Part 6: Quantified critical aligned carry-block bound & BBP prefix contrapositive -/

/-- Real circle distance `‖x‖_{ℝ/ℤ} = min (Int.fract x) (1 - Int.fract x)` to the nearest
integer, extending `ratCircleNorm`. -/
@[expose] noncomputable def realCircleNorm (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

/-- `realCircleNorm` agrees with `ratCircleNorm` on all rational inputs. -/
theorem realCircleNorm_ratCast (q : ℚ) : realCircleNorm (q : ℝ) = (ratCircleNorm q : ℝ) := by
  have hfr : Int.fract (q : ℝ) = ((Int.fract q : ℚ) : ℝ) := by
    apply Int.fract_eq_iff.mpr
    refine ⟨by exact_mod_cast Int.fract_nonneg q, by exact_mod_cast Int.fract_lt_one q, ⌊q⌋, ?_⟩
    have hq := (Int.floor_add_fract q).symm
    have hcast : (q : ℝ) = (⌊q⌋ : ℝ) + ((Int.fract q : ℚ) : ℝ) := by exact_mod_cast hq
    linarith
  unfold realCircleNorm ratCircleNorm
  rw [Rat.cast_min, Rat.cast_sub, Rat.cast_one, ← hfr]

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
    · rw [hm_m1]
      push_cast
      rw [abs_of_neg (by linarith)]
      exact le_trans (min_le_right _ _) (by linarith)
    · have hm_le : (m : ℝ) ≤ -2 := by exact_mod_cast Int.le_sub_one_of_lt hm_lt_m1
      rw [abs_of_neg (by linarith)]
      exact le_trans (min_le_left _ _) (by linarith)
  · rw [hm0]
    push_cast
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

private lemma realCircleNorm_sub_abs_le_add (y e : ℝ) :
    realCircleNorm y - |e| ≤ realCircleNorm (y + e) := by
  obtain ⟨z, hz⟩ := exists_int_realCircleNorm_eq (y + e)
  have hle := realCircleNorm_le_abs_sub_int y z
  have htri : |y - (z : ℝ)| ≤ |(y + e) - (z : ℝ)| + |e| := by
    have hsplit : y - (z : ℝ) = ((y + e) - (z : ℝ)) + (-e) := by ring
    rw [hsplit]
    simpa only [abs_neg] using abs_add_le ((y + e) - (z : ℝ)) (-e)
  linarith

private lemma wordMu_iter_succ_half_complement {v : ℕ → ℕ} (hv : IsBinWord v) :
    ∀ (m : ℕ), ∀ i < 2 ^ m,
      (wordMu^[m + 1] v) (2 ^ m + i) = 1 - (wordMu^[m + 1] v) i
  | 0, i, hi => by
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    change wordMu v 1 = 1 - wordMu v 0
    unfold wordMu
    simp
  | m + 1, i, hi => by
    have hprev := wordMu_iter_succ_half_complement hv m
    rw [Function.iterate_succ_apply' wordMu (m + 1) v]
    rcases Nat.even_or_odd' i with ⟨q, rfl | rfl⟩
    · have hq : q < 2 ^ m := by rw [pow_succ] at hi; omega
      rw [show 2 ^ (m + 1) + 2 * q = 2 * (2 ^ m + q) by ring,
        wordMu_two_mul, wordMu_two_mul]
      exact hprev q hq
    · have hq : q < 2 ^ m := by rw [pow_succ] at hi; omega
      rw [show 2 ^ (m + 1) + (2 * q + 1) = 2 * (2 ^ m + q) + 1 by ring,
        wordMu_two_mul_add_one, wordMu_two_mul_add_one, hprev q hq]

private lemma sum_fifteen_mul_sixteen_pow (ℓ : ℕ) :
    (∑ i ∈ Finset.range ℓ, 15 * 16 ^ (ℓ - 1 - i)) + 1 = 16 ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hsplit : (∑ i ∈ Finset.range (ℓ + 1), 15 * 16 ^ (ℓ + 1 - 1 - i)) =
        15 * 16 ^ ℓ + ∑ i ∈ Finset.range ℓ, 15 * 16 ^ (ℓ - 1 - i) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_cancel, Nat.sub_zero, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      congr 2
      have hlt := Finset.mem_range.mp hi
      omega
    rw [hsplit, pow_succ]
    omega

/-- Quantified critical endpoint carry-block theorem: if an irrational `x` eventually avoids
`Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)`, then for every depth `k ≥ 1`
(`ℓ = 2 ^ (k - 1)`) there exists a depth-dependent alignment offset `S : ℕ` such that for all
`j : ℕ`, `realCircleNorm ((16 ^ ℓ + 1) * 16 ^ (S + j * 2 ^ k) * x) ≤ 1 / 16 ^ ℓ`. -/
theorem irrational_critical_avoidance_aligned_carry_le (x : ℝ) (hx : Irrational x)
    (havoid : ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Int.fract ((16 : ℝ) ^ n * x) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst))
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ S : ℕ, ∀ j : ℕ,
      realCircleNorm (((16 : ℝ) ^ (2 ^ (k - 1)) + 1) * (16 : ℝ) ^ (S + j * 2 ^ k) * x) ≤
        1 / (16 : ℝ) ^ (2 ^ (k - 1)) := by
  obtain ⟨N₀, hN₀⟩ := havoid
  have hall_tm : ∀ m : ℕ,
      Int.fract ((16 : ℝ) ^ (N₀ + m) * x) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
    fun m => hN₀ (N₀ + m) (Nat.le_add_right N₀ m)
  obtain ⟨u, hu_bin, hu_ap, hu_lex, hy_eq⟩ :=
    irrational_word_of_avoid_thueMorse x hx N₀ hall_tm
  obtain ⟨S_k, v_k, hv_bin, hv_eq, _, _⟩ :=
    desubst_iter_of_aperiodic_tmLex hu_bin hu_ap hu_lex k
  refine ⟨N₀ + S_k, ?_⟩
  intro j
  let ℓ : ℕ := 2 ^ (k - 1)
  have hk_sub : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  let w : ℕ → ℕ := wordShift (S_k + j * 2 ^ k) u
  have hw_bin : IsBinWord w := isBinWord_shift hu_bin _
  have hw_mu : w = wordMu^[(k - 1) + 1] (wordShift j v_k) := by
    dsimp only [w]
    rw [← wordShift_comp, hv_eq, wordShift_pow_two_wordMu_iter k j v_k]
    conv_lhs => rw [← hk_sub]
  have hcomp_half : ∀ i < ℓ, w (ℓ + i) = 1 - w i := by
    intro i hi
    rw [hw_mu]
    exact wordMu_iter_succ_half_complement (isBinWord_shift hv_bin j) (k - 1) i hi
  have hfr_eq : Int.fract ((16 : ℝ) ^ (N₀ + S_k + j * 2 ^ k) * x) = wordHexVal w := by
    rw [show N₀ + S_k + j * 2 ^ k = N₀ + (S_k + j * 2 ^ k) by omega, hy_eq]
  obtain ⟨U, hU_split⟩ := pow_mul_wordHexVal_eq_nat_add hw_bin (2 * ℓ)
  have hU_val : U = ∑ r ∈ Finset.range (2 * ℓ), 15 * w r * 16 ^ (2 * ℓ - 1 - r) := by
    have h1 := wordHexVal_split hw_bin (2 * ℓ)
    have h16_ne : ((16 : ℝ) ^ (2 * ℓ)) ≠ 0 := by positivity
    have hmul : (16 : ℝ) ^ (2 * ℓ) * wordHexVal w =
        ((∑ r ∈ Finset.range (2 * ℓ), 15 * w r * 16 ^ (2 * ℓ - 1 - r) : ℕ) : ℝ) +
          wordHexVal (wordShift (2 * ℓ) w) := by
      rw [h1, mul_add, mul_div_cancel₀ _ h16_ne]
      congr 1
      rw [Finset.mul_sum, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hlt := Finset.mem_range.mp hr
      unfold wordHexTerm
      push_cast
      have hpow : (16 : ℝ) ^ (2 * ℓ) = (16 : ℝ) ^ (2 * ℓ - 1 - r) * (16 : ℝ) ^ (r + 1) := by
        rw [← pow_add]; congr 1; omega
      have hden : ((16 : ℝ) ^ (r + 1)) ≠ 0 := by positivity
      rw [hpow]; field_simp
    have hcast_eq : (U : ℝ) =
        ((∑ r ∈ Finset.range (2 * ℓ), 15 * w r * 16 ^ (2 * ℓ - 1 - r) : ℕ) : ℝ) := by
      linarith
    exact_mod_cast hcast_eq
  let A₁ : ℕ := ∑ i ∈ Finset.range ℓ, 15 * w i * 16 ^ (ℓ - 1 - i)
  have hA₁_lt : A₁ < 16 ^ ℓ := by
    have hle : A₁ ≤ ∑ i ∈ Finset.range ℓ, 15 * 16 ^ (ℓ - 1 - i) := by
      apply Finset.sum_le_sum
      intro i _
      have hwi := hw_bin i
      have : 15 * w i ≤ 15 := by omega
      exact Nat.mul_le_mul_right _ this
    have hgeom := sum_fifteen_mul_sixteen_pow ℓ
    omega
  have hU_fact : U = (A₁ + 1) * (16 ^ ℓ - 1) := by
    rw [hU_val, show 2 * ℓ = ℓ + ℓ by omega, Finset.sum_range_add]
    have hfirst : (∑ i ∈ Finset.range ℓ, 15 * w i * 16 ^ (ℓ + ℓ - 1 - i)) = A₁ * 16 ^ ℓ := by
      dsimp [A₁]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hlt := Finset.mem_range.mp hi
      have hexp : ℓ + ℓ - 1 - i = (ℓ - 1 - i) + ℓ := by omega
      rw [hexp, pow_add]
      ring
    have hsecond : A₁ + (∑ i ∈ Finset.range ℓ, 15 * w (ℓ + i) * 16 ^ (ℓ + ℓ - 1 - (ℓ + i))) =
        16 ^ ℓ - 1 := by
      dsimp [A₁]
      rw [← Finset.sum_add_distrib]
      have hsum15 : (∑ i ∈ Finset.range ℓ,
          (15 * w i * 16 ^ (ℓ - 1 - i) + 15 * w (ℓ + i) * 16 ^ (ℓ + ℓ - 1 - (ℓ + i)))) =
          ∑ i ∈ Finset.range ℓ, 15 * 16 ^ (ℓ - 1 - i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hlt := Finset.mem_range.mp hi
        have hexp : ℓ + ℓ - 1 - (ℓ + i) = ℓ - 1 - i := by omega
        rw [hexp, hcomp_half i hlt]
        have hwi := hw_bin i
        have h15 : 15 * w i + 15 * (1 - w i) = 15 := by omega
        calc
          15 * w i * 16 ^ (ℓ - 1 - i) + 15 * (1 - w i) * 16 ^ (ℓ - 1 - i) =
              (15 * w i + 15 * (1 - w i)) * 16 ^ (ℓ - 1 - i) := by ring
          _ = 15 * 16 ^ (ℓ - 1 - i) := by rw [h15]
      rw [hsum15]
      have hgeom := sum_fifteen_mul_sixteen_pow ℓ
      omega
    rw [hfirst]
    have hB_pos : 1 ≤ 16 ^ ℓ := Nat.one_le_pow ℓ 16 (by decide)
    zify [hB_pos] at hsecond ⊢
    linarith
  let B : ℝ := (16 : ℝ) ^ ℓ
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hB2 : (16 : ℝ) ^ (2 * ℓ) = B ^ 2 := by
    dsimp [B]; rw [← pow_mul, mul_comm]
  let z : ℝ := wordHexVal (wordShift (2 * ℓ) w)
  have hz_nn : 0 ≤ z := wordHexVal_nonneg _
  have hz_le : z ≤ 1 := wordHexVal_le_one (isBinWord_shift hw_bin (2 * ℓ))
  have hval_form : wordHexVal w = ((U : ℝ) + z) / B ^ 2 := by
    dsimp [z] at hU_split ⊢
    rw [hB2] at hU_split
    have hB2_ne : B ^ 2 ≠ 0 := by positivity
    apply (eq_div_iff hB2_ne).mpr
    linarith
  have hU_real : (U : ℝ) = ((A₁ + 1 : ℕ) : ℝ) * (B - 1) := by
    have hB_ge1 : 1 ≤ 16 ^ ℓ := Nat.one_le_pow ℓ 16 (by decide)
    rw [hU_fact, Nat.cast_mul, Nat.cast_sub hB_ge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  let y_s : ℝ := (16 : ℝ) ^ (N₀ + S_k + j * 2 ^ k) * x
  let z_fl : ℤ := ⌊y_s⌋
  let M_int : ℤ := ((16 : ℤ) ^ ℓ + 1) * z_fl + ((A₁ + 1 : ℕ) : ℤ)
  rw [mul_assoc]
  change realCircleNorm ((B + 1) * y_s) ≤ 1 / B
  refine le_trans (realCircleNorm_le_abs_sub_int ((B + 1) * y_s) M_int) ?_
  have hy_fl : y_s = (z_fl : ℝ) + wordHexVal w := by
    have hf := Int.floor_add_fract y_s
    dsimp [y_s, z_fl] at hf ⊢
    rw [hfr_eq] at hf
    linarith
  have hM_real : (M_int : ℝ) = (B + 1) * (z_fl : ℝ) + ((A₁ + 1 : ℕ) : ℝ) := by
    dsimp [M_int, B]
    push_cast
    ring
  have hdiff_eq : (B + 1) * y_s - (M_int : ℝ) =
      ((B + 1) * z - ((A₁ + 1 : ℕ) : ℝ)) / B ^ 2 := by
    have hB2_ne : B ^ 2 ≠ 0 := by positivity
    rw [hM_real, hy_fl, hval_form, hU_real]
    field_simp [hB2_ne]
    ring
  rw [hdiff_eq, abs_le]
  have hA1_ge1 : (1 : ℝ) ≤ ((A₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos A₁
  have hA1_leB : ((A₁ + 1 : ℕ) : ℝ) ≤ B := by
    dsimp [B]
    exact_mod_cast hA₁_lt
  have hB2_pos : 0 < B ^ 2 := by positivity
  constructor
  · have hneg : -(1 / B) = (-1) / B := by ring
    rw [hneg, div_le_div_iff₀ hB_pos hB2_pos]
    nlinarith
  · rw [div_le_div_iff₀ hB2_pos hB_pos]
    nlinarith

/-- Contrapositive critical-threshold criterion: if at **one** fixed depth `k ≥ 1`
(`ℓ = 2 ^ (k - 1)`), **every** residue class `r < 2 ^ k` admits cofinally many `j` with
`realCircleNorm ((16 ^ ℓ + 1) * 16 ^ (r + j * 2 ^ k) * x) > 1 / 16 ^ ℓ`, then the irrational
`x` visits the critical open interval `Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)`
cofinally. -/
theorem irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_all_classes_carry_gt
    (x : ℝ) (hx : Irrational x) (k : ℕ) (hk : 1 ≤ k)
    (hall : ∀ r < 2 ^ k, ∀ J : ℕ, ∃ j ≥ J,
      1 / (16 : ℝ) ^ (2 ^ (k - 1)) <
        realCircleNorm (((16 : ℝ) ^ (2 ^ (k - 1)) + 1) * (16 : ℝ) ^ (r + j * 2 ^ k) * x))
    (N : ℕ) :
    ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * x) ∈
      Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨S, hS⟩ := irrational_critical_avoidance_aligned_carry_le x hx ⟨N, hnot⟩ k hk
  let r : ℕ := S % (2 ^ k)
  let q : ℕ := S / (2 ^ k)
  have hr_lt : r < 2 ^ k := Nat.mod_lt S (by positivity)
  obtain ⟨j, hj_ge, hgt⟩ := hall r hr_lt q
  have halign : r + j * 2 ^ k = S + (j - q) * 2 ^ k := by
    have hdiv := (Nat.div_add_mod S (2 ^ k)).symm
    dsimp [r, q] at hdiv ⊢
    calc
      S % 2 ^ k + j * 2 ^ k = (S % 2 ^ k + (S / 2 ^ k) * 2 ^ k) + (j - S / 2 ^ k) * 2 ^ k := by
        rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hj_ge]
      _ = S + (j - S / 2 ^ k) * 2 ^ k := by
        rw [Nat.add_comm (S % 2 ^ k), mul_comm (S / 2 ^ k), ← hdiv]
  rw [halign] at hgt
  exact absurd (hS (j - q)) (not_le_of_gt hgt)

/-- Rational BBP-prefix critical-threshold criterion for `Real.pi`: if at **one** fixed depth
`k ≥ 1` (`ℓ = 2 ^ (k - 1)`) and margin `ε > 0`, **every** alignment class `r < 2 ^ k` admits
cofinally many `j` such that
`ratCircleNorm (bbpPartialSumRat (r + j * 2 ^ k + ℓ) + bbpPartialSumRat (r + j * 2 ^ k))`
is at least `1 / 16 ^ ℓ + ε`, then `Real.pi`'s hexadecimal orbit visits
`Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)` cofinally. -/
theorem pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_all_classes_bbpPrefix_gt
    (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε)
    (hall : ∀ r < 2 ^ k, ∀ J : ℕ, ∃ j ≥ J,
      1 / (16 : ℝ) ^ (2 ^ (k - 1)) + ε ≤
        (ratCircleNorm (bbpPartialSumRat (r + j * 2 ^ k + 2 ^ (k - 1)) +
          bbpPartialSumRat (r + j * 2 ^ k)) : ℝ))
    (N : ℕ) :
    ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
      Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) := by
  apply irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_all_classes_carry_gt
    Real.pi irrational_pi k hk _ N
  intro r hr J
  let ℓ : ℕ := 2 ^ (k - 1)
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp tendsto_bbpTail (ε / 2) (by linarith)
  obtain ⟨j, hj_ge, hrat_ge⟩ := hall r hr (max J M₀)
  refine ⟨j, (le_max_left J M₀).trans hj_ge, ?_⟩
  let s : ℕ := r + j * 2 ^ k
  have hs_ge : M₀ ≤ s := by
    have hjM : M₀ ≤ j := (le_max_right J M₀).trans hj_ge
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hmul : j * 1 ≤ j * 2 ^ k := Nat.mul_le_mul_left j h2k_pos
    dsimp [s]
    omega
  have ht1 : |bbpTail (s + ℓ)| < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero] using hM₀ (s + ℓ) (Nat.le_add_right_of_le hs_ge)
  have ht2 : |bbpTail s| < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero] using hM₀ s hs_ge
  have herr_lt : |bbpTail (s + ℓ) + bbpTail s| < ε :=
    lt_of_le_of_lt (abs_add_le _ _) (by linarith)
  let q_sum : ℚ := bbpPartialSumRat (s + ℓ) + bbpPartialSumRat s
  have hsplit : ((16 : ℝ) ^ ℓ + 1) * (16 : ℝ) ^ s * Real.pi =
      (q_sum : ℝ) + (bbpTail (s + ℓ) + bbpTail s) := by
    dsimp [q_sum]
    rw [Rat.cast_add, cast_bbpPartialSumRat, cast_bbpPartialSumRat]
    have h1 := pow_mul_pi_eq_bbpPartialSum_add_bbpTail (s + ℓ)
    have h2 := pow_mul_pi_eq_bbpPartialSum_add_bbpTail s
    have hpow : (16 : ℝ) ^ (s + ℓ) = (16 : ℝ) ^ ℓ * (16 : ℝ) ^ s := by
      rw [pow_add, mul_comm]
    have hdistrib : ((16 : ℝ) ^ ℓ + 1) * (16 : ℝ) ^ s * Real.pi =
        (16 : ℝ) ^ ℓ * (16 : ℝ) ^ s * Real.pi + (16 : ℝ) ^ s * Real.pi := by ring
    rw [hdistrib, ← hpow, h1, h2]
    ring
  have htri := realCircleNorm_sub_abs_le_add (q_sum : ℝ) (bbpTail (s + ℓ) + bbpTail s)
  rw [realCircleNorm_ratCast] at htri
  change 1 / (16 : ℝ) ^ ℓ < realCircleNorm (((16 : ℝ) ^ ℓ + 1) * (16 : ℝ) ^ s * Real.pi)
  rw [hsplit]
  dsimp [s, ℓ, q_sum] at hrat_ge htri herr_lt ⊢
  linarith

end PiDisjunctivity
