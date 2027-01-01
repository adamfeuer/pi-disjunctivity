/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.BBP.ThueMorseEndpoint

import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Tactic

/-!
# Conditional polynomial, cubic, and quadratic waiting-time deadlines at `thueMorseHexConst`

This module upgrades the qualitative critical-endpoint visitation theorem in
`PiDisjunctivity/BBP/ThueMorseEndpoint.lean` to quantitative finite-window waiting-time
deadlines at the exact Thue–Morse hexadecimal threshold `δ = thueMorseHexConst`, using only
Mathlib and public `PiDisjunctivity` modules:

1. **Finite-horizon `μ`-desubstitution (`≤ 6` lost units per depth):**
   Every length-`L` binary `{0, 1}`-word obeying the finite-prefix Thue–Morse suffix-lexicographic
   rule decomposes into a constant prefix of length `m` followed by `L'` exact `μ`-doublets with
   `m + 2 * L' ≤ L ≤ m + 2 * L' + 6`, preserving the finite-prefix Thue–Morse rule on `L'` units.
2. **Parameterized certificate-free 5-block complementary-pair contraction:**
   For any irrational `x : ℝ` (with no `0 ≤ x` sign restriction) and horizontal scale `C = 10 * M`
   (`M ≥ 2`), `SmoothPartBoundAt 16 (1 / P) x` (whenever `C + 3 ≤ P` and
   `2 ^ (P + 1) ≤ 16 ^ (P - (C + 3))`) rules out 5 consecutive complementary length-`t`
   hexadecimal blocks at offset `a ≤ C * t` (`t ≥ Q + 1`). Combined with 5-block constant-run
   regrouping (`d = m_k / 5`) on a finite avoidance window `[N, R₀]`, after the preliminary
   threshold depths `k < T = Q + 1` (`s_T ≤ 2 ^ T * (N + 5 * T * 2 ^ T)`), every active depth
   `k ≥ T` retaining at least `5` depth-`k` units (`5 ≤ finLen st₀ k`) satisfies both lower growth
   `(10 * M) * 2 ^ k < s_k` and contraction `M * s_{k+1} ≤ (M + 1) * s_k` until the stopping depth
   where fewer than `5` units remain (`finLen st₀ k < 5`).
3. **Single-exponent `[N, N ^ 2]` and `[N, N ^ 3]` deadlines (`SmoothPartBoundAt 16 (1 / 150)`):**
   At `M = 6` (`C = 60`, `P = 150`), `(7 / 6) ^ 3 = 343 / 216 < 12 / 7 = (2 * 6) / (6 + 1)`.
   Thus for every irrational `x : ℝ`, the single-exponent hypothesis
   `SmoothPartBoundAt 16 (1 / 150) x` already forces eventual `[N, N ^ 2]` quadratic
   waiting-time hits—and a fortiori `[N, N ^ 3]` cubic waiting-time hits—in
   `Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)`, instantiated conditionally on `Real.pi`.
4. **All-exponent `[N, ⌊N ^ (1 + ε)⌋₊]` polynomial waiting times (`SmoothPartBound 16`):**
   For every irrational `x : ℝ`, under `SmoothPartBound 16 x`
   (`∀ δ > 0, SmoothPartBoundAt 16 δ x`), choosing `P = 20 * M + 7` yields eventual visits
   inside `[N, ⌊N ^ (1 + ε)⌋₊]` (and `[N, N ^ (1 + ε)]`) for every `ε > 0`, while every
   `tmHexVal w` (`w ∈ Ω_TM`, including `thueMorseHexConst`) unconditionally violates every
   polynomial waiting-time bound.

`SmoothPartBoundAt 16 (1 / 150) Real.pi`, `SmoothPartBound 16 Real.pi`, universal visitation `V`,
`H(Real.pi)`, M4, and `PiHexadecimalDisjunctivity` remain open inside this Mathlib-only core.
-/

public section

namespace PiDisjunctivity

/-- All-exponent written-denominator smooth-part Diophantine lower bound at base `b`:
for every `ε > 0`, `SmoothPartBoundAt b ε x` holds. -/
@[expose] def SmoothPartBound (b : ℕ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → SmoothPartBoundAt b ε x

/-! ## Section 1: Finite-horizon binary-word helpers and finite-prefix `μ`-desubstitution -/

private def wordShift (k : ℕ) (w : ℕ → ℕ) : ℕ → ℕ :=
  fun j => w (k + j)

private def wordComp (w : ℕ → ℕ) : ℕ → ℕ :=
  fun j => 1 - w j

private def wordMu (w : ℕ → ℕ) : ℕ → ℕ :=
  fun j => if j % 2 = 0 then w (j / 2) else 1 - w (j / 2)

private def IsBinWord (w : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, w j ≤ 1

private def FiniteLexLe (L : ℕ) (u v : ℕ → ℕ) : Prop :=
  ∀ d < L, (∀ j < d, u j = v j) → u d ≤ v d

private def SatisfiesFiniteTMLex (L : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ k < L,
    (w k = 0 → FiniteLexLe (L - k) (wordShift k w) thueMorseBit) ∧
      (w k = 1 → FiniteLexLe (L - k) (wordComp (wordShift k w)) thueMorseBit)

private noncomputable def wordHexTerm (w : ℕ → ℕ) (j : ℕ) : ℝ :=
  (15 * (w j : ℝ)) / (16 : ℝ) ^ (j + 1)

private def wordBlockNat (w : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ r ∈ Finset.range t, (15 * w r) * 16 ^ (t - 1 - r)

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

private lemma tmHexVal_le_one {w : ℕ → ℕ} (hw : IsBinWord w) : tmHexVal w ≤ 1 := by
  rw [tmHexVal_eq_tsum_wordHexTerm, ← tsum_fifteen_div_sixteen_pow]
  exact (summable_wordHexTerm hw).tsum_le_tsum (wordHexTerm_le hw)
    summable_fifteen_div_sixteen_pow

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

private lemma sum_fifteen_div_sixteen_pow (m : ℕ) :
    (∑ j ∈ Finset.range m, (15 : ℝ) / (16 : ℝ) ^ (j + 1)) = 1 - 1 / (16 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h16 : ((16 : ℝ) ^ m) ≠ 0 := by positivity
    field_simp
    ring

private lemma sum_wordHexTerm_eq_wordBlockNat_div (w : ℕ → ℕ) (t : ℕ) :
    (∑ r ∈ Finset.range t, wordHexTerm w r) =
      (wordBlockNat w t : ℝ) / (16 : ℝ) ^ t := by
  unfold wordBlockNat
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r hr
  have hrt : r < t := Finset.mem_range.mp hr
  unfold wordHexTerm
  push_cast
  have hpow : (16 : ℝ) ^ t = (16 : ℝ) ^ (r + 1) * (16 : ℝ) ^ (t - 1 - r) := by
    rw [← pow_add]
    congr 1
    omega
  have hne1 : ((16 : ℝ) ^ (r + 1)) ≠ 0 := by positivity
  have hne2 : ((16 : ℝ) ^ (t - 1 - r)) ≠ 0 := by positivity
  rw [hpow]
  field_simp

private lemma sum_fifteen_mul_pow_sixteen (t : ℕ) :
    (∑ r ∈ Finset.range t, 15 * 16 ^ (t - 1 - r)) = 16 ^ t - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have hprev : (∑ r ∈ Finset.range t, 15 * 16 ^ (t + 1 - 1 - r)) =
        16 * ∑ r ∈ Finset.range t, 15 * 16 ^ (t - 1 - r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hrt : r < t := Finset.mem_range.mp hr
      have hexp : t + 1 - 1 - r = (t - 1 - r) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hprev, ih]
    have hlast : t + 1 - 1 - t = 0 := by omega
    rw [hlast, pow_zero, mul_one]
    have hpos : 1 ≤ 16 ^ t := Nat.one_le_pow t 16 (by decide)
    omega

private lemma wordBlockNat_add_comp {w : ℕ → ℕ} (hw : IsBinWord w) (t : ℕ) :
    wordBlockNat w t + wordBlockNat (wordComp w) t = 16 ^ t - 1 := by
  unfold wordBlockNat
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ r ∈ Finset.range t,
      (15 * w r) * 16 ^ (t - 1 - r) + (15 * wordComp w r) * 16 ^ (t - 1 - r) =
        15 * 16 ^ (t - 1 - r) := by
    intro r _
    have hwr := hw r
    unfold wordComp
    have hsum : 15 * w r + 15 * (1 - w r) = 15 := by omega
    calc
      (15 * w r) * 16 ^ (t - 1 - r) + (15 * (1 - w r)) * 16 ^ (t - 1 - r)
          = (15 * w r + 15 * (1 - w r)) * 16 ^ (t - 1 - r) := by ring
      _ = 15 * 16 ^ (t - 1 - r) := by rw [hsum]
  rw [Finset.sum_congr rfl hterm, sum_fifteen_mul_pow_sixteen]

private lemma wordBlockNat_le {w : ℕ → ℕ} (hw : IsBinWord w) (t : ℕ) :
    wordBlockNat w t ≤ 16 ^ t - 1 := by
  have h := wordBlockNat_add_comp hw t
  omega

private lemma wordBlockNat_congr {u v : ℕ → ℕ} {t : ℕ} (h : ∀ r < t, u r = v r) :
    wordBlockNat u t = wordBlockNat v t := by
  unfold wordBlockNat
  apply Finset.sum_congr rfl
  intro r hr
  rw [h r (Finset.mem_range.mp hr)]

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

private lemma isBinWord_wordMu {w : ℕ → ℕ} (hw : IsBinWord w) :
    IsBinWord (wordMu w) := by
  intro j
  unfold wordMu
  have h := hw (j / 2)
  split_ifs <;> omega

private lemma isBinWord_wordMu_iter {w : ℕ → ℕ} (hw : IsBinWord w) :
    ∀ k : ℕ, IsBinWord (wordMu^[k] w)
  | 0 => hw
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact isBinWord_wordMu (isBinWord_wordMu_iter hw k)

private lemma wordComp_wordMu (w : ℕ → ℕ) :
    wordComp (wordMu w) = wordMu (wordComp w) := by
  funext j
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · simp [wordComp, wordMu_two_mul]
  · simp only [wordComp, wordMu_two_mul_add_one]

private lemma wordComp_wordMu_iter :
    ∀ (k : ℕ) (w : ℕ → ℕ), wordComp (wordMu^[k] w) = wordMu^[k] (wordComp w)
  | 0, _ => rfl
  | k + 1, w => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      wordComp_wordMu, wordComp_wordMu_iter k w]

private lemma wordShift_two_mul_wordMu (k : ℕ) (w : ℕ → ℕ) :
    wordShift (2 * k) (wordMu w) = wordMu (wordShift k w) := by
  funext j
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · unfold wordShift
    rw [show 2 * k + 2 * m = 2 * (k + m) by omega, wordMu_two_mul, wordMu_two_mul]
  · unfold wordShift
    rw [show 2 * k + (2 * m + 1) = 2 * (k + m) + 1 by omega,
      wordMu_two_mul_add_one, wordMu_two_mul_add_one]

private lemma wordShift_pow_two_wordMu_iter :
    ∀ (k j : ℕ) (v : ℕ → ℕ),
      wordShift (j * 2 ^ k) (wordMu^[k] v) = wordMu^[k] (wordShift j v)
  | 0, j, v => by simp
  | k + 1, j, v => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show j * 2 ^ (k + 1) = 2 * (j * 2 ^ k) by ring,
      wordShift_two_mul_wordMu, wordShift_pow_two_wordMu_iter k j v]

private lemma wordMu_prefix_congr {u v : ℕ → ℕ} {A : ℕ}
    (hpre : ∀ i < A, u i = v i) :
    ∀ idx < 2 * A, wordMu u idx = wordMu v idx := by
  intro idx hidx
  unfold wordMu
  rw [hpre (idx / 2) (by omega)]

private lemma wordMu_iter_prefix_congr :
    ∀ (k A : ℕ) (u v : ℕ → ℕ),
      (∀ i < A, u i = v i) →
        ∀ idx < A * 2 ^ k, (wordMu^[k] u) idx = (wordMu^[k] v) idx
  | 0, A, u, v, hpre, idx, hidx => hpre idx (by simpa using hidx)
  | k + 1, A, u, v, hpre, idx, hidx => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine wordMu_prefix_congr (wordMu_iter_prefix_congr k A u v hpre) idx ?_
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2] at hidx
    exact hidx

private lemma wordMu_iter_prefix_eq_of_zero (k : ℕ) (u v : ℕ → ℕ) (h0 : u 0 = v 0) :
    ∀ i < 2 ^ k, (wordMu^[k] u) i = (wordMu^[k] v) i := by
  have hpre : ∀ j < 1, u j = v j := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact h0
  simpa using wordMu_iter_prefix_congr k 1 u v hpre

private lemma satisfiesFiniteTMLex_comp {L : ℕ} {w : ℕ → ℕ} (hw : IsBinWord w)
    (hlex : SatisfiesFiniteTMLex L w) : SatisfiesFiniteTMLex L (wordComp w) := by
  intro k hk
  obtain ⟨hk0, hk1⟩ := hlex k hk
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

private lemma not_zero_one_one_one_of_finiteLexLe {L : ℕ} {w : ℕ → ℕ} (hw : IsBinWord w)
    (hL : 3 < L) (hlex : FiniteLexLe L w thueMorseBit)
    (h0 : w 0 = 0) (h1 : w 1 = 1) (h2 : w 2 = 1) :
    w 3 = 0 := by
  have ht0 : thueMorseBit 0 = 0 := by decide
  have ht1 : thueMorseBit 1 = 1 := by decide
  have ht2 : thueMorseBit 2 = 1 := by decide
  have ht3 : thueMorseBit 3 = 0 := by decide
  have hpre : ∀ j < 3, w j = thueMorseBit j := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> simp [*]
  have hle := hlex 3 hL hpre
  have hw3 := hw 3
  omega

private lemma doublet_one_continuation_of_finiteLexLe {L : ℕ} {w : ℕ → ℕ} (hw : IsBinWord w)
    (hL : 6 < L) (hlex : FiniteLexLe L w thueMorseBit)
    (h0 : w 0 = 0) (h1 : w 1 = 1) (h2 : w 2 = 1) (h3 : w 3 = 0) (h4 : w 4 = 1) :
    w 5 = 0 ∧ w 6 = 0 := by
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
  have h5_le := hlex 5 (by omega) hpre5
  have hw5 : w 5 = 0 := by have := hw 5; omega
  have hpre6 : ∀ j < 6, w j = thueMorseBit j := by
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt5 | rfl
    · exact hpre5 j hlt5
    · simp [hw5, ht5]
  have h6_le := hlex 6 hL hpre6
  have hw6 : w 6 = 0 := by have := hw 6; omega
  exact ⟨hw5, hw6⟩

private lemma no_triple_after_transition_finite {L : ℕ} {w : ℕ → ℕ} (hw : IsBinWord w)
    (hlex : SatisfiesFiniteTMLex L w) (m₀ : ℕ) (htrans : w (m₀ + 1) ≠ w m₀) :
    ∀ d : ℕ, m₀ + 1 + d + 2 < L →
      ¬ (w (m₀ + 1 + d) = w (m₀ + 1 + d + 1) ∧
        w (m₀ + 1 + d + 1) = w (m₀ + 1 + d + 2)) := by
  have hno0111 : ∀ q : ℕ, q + 3 < L →
      w q = 0 → w (q + 1) = 1 → w (q + 2) = 1 → w (q + 3) = 0 := by
    intro q hqL h0 h1 h2
    have h3 := not_zero_one_one_one_of_finiteLexLe (isBinWord_shift hw q)
      (by omega : 3 < L - q) ((hlex q (by omega)).1 h0)
      (by simpa [wordShift] using h0)
      (by simpa [wordShift] using h1)
      (by simpa [wordShift] using h2)
    simpa [wordShift] using h3
  have hno1000 : ∀ q : ℕ, q + 3 < L →
      w q = 1 → w (q + 1) = 0 → w (q + 2) = 0 → w (q + 3) = 1 := by
    intro q hqL h0 h1 h2
    have hc := satisfiesFiniteTMLex_comp hw hlex q (by omega)
    have hc0 : wordComp w q = 0 := by unfold wordComp; omega
    have h3 := not_zero_one_one_one_of_finiteLexLe
      (isBinWord_shift (isBinWord_comp w) q)
      (by omega : 3 < L - q) (hc.1 hc0)
      (by simpa [wordShift] using hc0)
      (by simp [wordShift, wordComp, h1])
      (by simp [wordShift, wordComp, h2])
    unfold wordShift wordComp at h3
    have := hw (q + 3)
    omega
  intro d
  induction d with
  | zero =>
    intro hdL
    simp only [Nat.add_zero]
    rintro ⟨heq1, heq2⟩
    have hwm0 := hw m₀
    have hwm1 := hw (m₀ + 1)
    rcases (show w m₀ = 0 ∨ w m₀ = 1 by omega) with h0 | h1
    · have hw1 : w (m₀ + 1) = 1 := by omega
      have h3 := hno0111 m₀ (by omega) h0 hw1 (by rw [← heq1]; exact hw1)
      rw [show m₀ + 3 = m₀ + 1 + 2 by omega] at h3
      omega
    · have hw0 : w (m₀ + 1) = 0 := by omega
      have h3 := hno1000 m₀ (by omega) h1 hw0 (by rw [← heq1]; exact hw0)
      rw [show m₀ + 3 = m₀ + 1 + 2 by omega] at h3
      omega
  | succ d ih =>
    intro hdL
    rintro ⟨heq1, heq2⟩
    let q : ℕ := m₀ + 1 + d
    have hprev_ne : w q ≠ w (q + 1) := by
      intro hsame
      exact ih (by omega) ⟨hsame, by simpa [q, Nat.add_assoc] using heq1⟩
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
      have h3 := hno0111 q (by dsimp [q]; omega) h0 hw1 (by rw [← hq1_eq]; exact hw1)
      omega
    · have hw0 : w (q + 1) = 0 := by omega
      have h3 := hno1000 q (by dsimp [q]; omega) h1 hw0 (by rw [← hq1_eq]; exact hw0)
      omega

private lemma doublet_step_dichotomy_finite {L : ℕ} {w : ℕ → ℕ} (hw : IsBinWord w)
    (hlex : SatisfiesFiniteTMLex L w) (m₀ : ℕ) (htrans : w (m₀ + 1) ≠ w m₀)
    (p : ℕ) (hp : m₀ + 1 ≤ p) (hpL : p + 5 < L) (hdoub : w p = w (p + 1)) :
    w (p + 1) ≠ w (p + 2) ∧
      (w (p + 2) = w (p + 3) ∨
        (w (p + 3) ≠ w (p + 4) ∧ w (p + 4) = w (p + 5))) := by
  have hnot3 : ¬ (w p = w (p + 1) ∧ w (p + 1) = w (p + 2)) := by
    have hp_eq : p = m₀ + 1 + (p - (m₀ + 1)) := by omega
    have h := no_triple_after_transition_finite hw hlex m₀ htrans (p - (m₀ + 1)) (by omega)
    rwa [← hp_eq] at h
  have hne12 : w (p + 1) ≠ w (p + 2) := fun h => hnot3 ⟨hdoub, h⟩
  have hprev_ne : w (p - 1) ≠ w p := by
    rcases eq_or_lt_of_le hp with hpeq | hplt
    · rw [← hpeq]; exact htrans.symm
    · intro hsame
      have hpred : p - 1 = m₀ + 1 + (p - 1 - (m₀ + 1)) := by omega
      have h := no_triple_after_transition_finite hw hlex m₀ htrans
        (p - 1 - (m₀ + 1)) (by omega)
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
      obtain ⟨h5, h6⟩ := doublet_one_continuation_of_finiteLexLe
        (isBinWord_shift hw (p - 1))
        (by omega : 6 < L - (p - 1))
        ((hlex (p - 1) (by omega)).1 h0)
        (by simpa [wordShift] using h0)
        (by unfold wordShift; rw [idx1]; exact hp_one)
        (by unfold wordShift; rw [idx2]; exact h1_p1)
        (by unfold wordShift; rw [idx3]; exact h2)
        (by unfold wordShift; rw [idx4]; exact h3)
      unfold wordShift at h5 h6
      rw [idx5] at h5
      rw [idx6] at h6
      exact ⟨by omega, by omega⟩
    · have hc := satisfiesFiniteTMLex_comp hw hlex (p - 1) (by omega)
      have hc0 : wordComp w (p - 1) = 0 := by unfold wordComp; omega
      have h0_p1 : w (p + 1) = 0 := by omega
      have h2 : w (p + 2) = 1 := by omega
      have h3 : w (p + 3) = 0 := by omega
      obtain ⟨h5, h6⟩ := doublet_one_continuation_of_finiteLexLe
        (isBinWord_shift (isBinWord_comp w) (p - 1))
        (by omega : 6 < L - (p - 1))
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

private lemma aligned_pairs_opposite_after_doublet_finite {L : ℕ} {w : ℕ → ℕ}
    (hw : IsBinWord w) (hlex : SatisfiesFiniteTMLex L w) (m₀ : ℕ)
    (htrans : w (m₀ + 1) ≠ w m₀) :
    ∀ j p : ℕ, m₀ + 1 ≤ p → p + 5 + 2 * j < L → w p = w (p + 1) →
      w (p + 1 + 2 * j) ≠ w (p + 1 + 2 * j + 1) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro p hp hpL hdoub
    obtain ⟨hne12, hstep⟩ :=
      doublet_step_dichotomy_finite hw hlex m₀ htrans p hp (by omega) hdoub
    rcases j with _ | j₁
    · simpa using hne12
    · rcases hstep with hdoub2 | ⟨hne34, hdoub4⟩
      · have h := ih j₁ (Nat.lt_succ_self j₁) (p + 2) (by omega) (by omega) hdoub2
        convert h using 2 <;> omega
      · rcases j₁ with _ | j₂
        · simpa [show p + 1 + 2 * 1 = p + 3 by omega,
            show p + 1 + 2 * 1 + 1 = p + 4 by omega] using hne34
        · have h := ih j₂ (by omega) (p + 4) (by omega) (by omega) hdoub4
          convert h using 2 <;> omega

private lemma paired_word_finiteTMLex {L m L' : ℕ} {w : ℕ → ℕ}
    (hw : IsBinWord w) (hlex : SatisfiesFiniteTMLex L w)
    (hfit : m + 2 * L' ≤ L)
    (hopp : ∀ j < L', w (m + 2 * j) ≠ w (m + 2 * j + 1)) :
    let v : ℕ → ℕ := fun j => w (m + 2 * j)
    IsBinWord v ∧
      (∀ idx < 2 * L', wordShift m w idx = wordMu v idx) ∧
      SatisfiesFiniteTMLex L' v := by
  intro v
  have hv_bin : IsBinWord v := fun j => hw (m + 2 * j)
  have hodd : ∀ j < L', w (m + 2 * j + 1) = 1 - v j := by
    intro j hj
    have hne := hopp j hj
    have h1 := hw (m + 2 * j)
    have h2 := hw (m + 2 * j + 1)
    dsimp only [v] at *
    omega
  have hmu : ∀ idx < 2 * L', wordShift m w idx = wordMu v idx := by
    intro idx hidx
    rcases Nat.even_or_odd' idx with ⟨j, rfl | rfl⟩
    · rw [wordMu_two_mul]
      rfl
    · rw [wordMu_two_mul_add_one]
      unfold wordShift
      rw [show m + (2 * j + 1) = m + 2 * j + 1 by omega]
      exact hodd j (by omega)
  have hv_lex : SatisfiesFiniteTMLex L' v := by
    intro k hk
    obtain ⟨hk0, hk1⟩ := hlex (m + 2 * k) (by omega)
    constructor
    · intro hvk0 d hd hpre
      have hd2 : 2 * d < L - (m + 2 * k) := by omega
      have hpre2 : ∀ i < 2 * d, wordShift (m + 2 * k) w i = thueMorseBit i := by
        intro i hi
        rcases Nat.even_or_odd' i with ⟨q, rfl | rfl⟩
        · have hq : q < d := by omega
          have heq := hpre q hq
          unfold wordShift at heq ⊢
          rw [thueMorseBit_two_mul, ← heq]
          dsimp only [v]
          congr 1
          omega
        · have hq : q < d := by omega
          have heq := hpre q hq
          unfold wordShift at heq ⊢
          rw [thueMorseBit_two_mul_add_one, ← heq,
            show m + 2 * k + (2 * q + 1) = m + 2 * (k + q) + 1 by omega,
            hodd (k + q) (by omega)]
      have hle := hk0 hvk0 (2 * d) hd2 hpre2
      unfold wordShift at hle ⊢
      rw [thueMorseBit_two_mul] at hle
      dsimp only [v]
      rwa [show m + 2 * (k + d) = m + 2 * k + 2 * d by omega]
    · intro hvk1 d hd hpre
      have hd2 : 2 * d < L - (m + 2 * k) := by omega
      have hpre2 : ∀ i < 2 * d,
          wordComp (wordShift (m + 2 * k) w) i = thueMorseBit i := by
        intro i hi
        rcases Nat.even_or_odd' i with ⟨q, rfl | rfl⟩
        · have hq : q < d := by omega
          have heq := hpre q hq
          unfold wordComp wordShift at heq ⊢
          rw [thueMorseBit_two_mul, ← heq]
          dsimp only [v]
          rw [show m + 2 * k + 2 * q = m + 2 * (k + q) by omega]
        · have hq : q < d := by omega
          have heq := hpre q hq
          unfold wordComp wordShift at heq ⊢
          rw [thueMorseBit_two_mul_add_one, ← heq,
            show m + 2 * k + (2 * q + 1) = m + 2 * (k + q) + 1 by omega,
            hodd (k + q) (by omega)]
      have hle := hk1 hvk1 (2 * d) hd2 hpre2
      unfold wordComp wordShift at hle ⊢
      rw [thueMorseBit_two_mul] at hle
      dsimp only [v]
      rwa [show m + 2 * (k + d) = m + 2 * k + 2 * d by omega]
  exact ⟨hv_bin, hmu, hv_lex⟩

/-- Finite-window one-step `μ`-desubstitution: every length-`L` binary word satisfying the
finite-prefix Thue–Morse lexicographic rule decomposes into a constant prefix of length `m`
followed by `L'` exact `μ`-pairs (`m + 2 * L' ≤ L ≤ m + 2 * L' + 6`), losing at most `6` units. -/
private lemma desubst_const_prefix_finite {L : ℕ} {w : ℕ → ℕ}
    (hw : IsBinWord w) (hlex : SatisfiesFiniteTMLex L w) :
    ∃ (m L' : ℕ) (v : ℕ → ℕ),
      m + 2 * L' ≤ L ∧
        L ≤ m + 2 * L' + 6 ∧
        (∀ i < m, w i = w 0) ∧
        IsBinWord v ∧
        (∀ idx < 2 * L', wordShift m w idx = wordMu v idx) ∧
        SatisfiesFiniteTMLex L' v := by
  classical
  by_cases hex_trans : ∃ q : ℕ, q + 1 < L ∧ w (q + 1) ≠ w q
  · let m₀ : ℕ := Nat.find hex_trans
    obtain ⟨hm₀L, htrans⟩ := Nat.find_spec hex_trans
    have hconst_m₀ : ∀ i ≤ m₀, w i = w 0 := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        have hlt : i < m₀ := by omega
        have heq : w (i + 1) = w i := by
          by_contra hne
          exact Nat.find_min hex_trans hlt ⟨by omega, hne⟩
        exact heq.trans (ih (by omega))
    by_cases hex_doub : ∃ p : ℕ, m₀ + 1 ≤ p ∧ p + 1 < L ∧ w p = w (p + 1)
    · let p₀ : ℕ := Nat.find hex_doub
      obtain ⟨hp₀, hp₀L, hdoub₀⟩ := Nat.find_spec hex_doub
      have halt_before : ∀ q : ℕ, m₀ ≤ q → q < p₀ → w q ≠ w (q + 1) := by
        intro q hmq hqp
        rcases eq_or_lt_of_le hmq with rfl | hgt
        · exact htrans.symm
        · intro heq
          exact Nat.find_min hex_doub hqp ⟨hgt, by omega, heq⟩
      have hex_align : ∃ m : ℕ, m ≤ L ∧ (∀ i < m, w i = w 0) ∧
          ∀ j : ℕ, m + 2 * j + 4 < L → w (m + 2 * j) ≠ w (m + 2 * j + 1) := by
        rcases Nat.even_or_odd' ((p₀ + 1) - m₀) with ⟨r, hr | hr⟩
        · refine ⟨m₀, by omega, fun i hi => hconst_m₀ i (by omega), fun j hjL => ?_⟩
          by_cases hj : j < r
          · exact halt_before (m₀ + 2 * j) (by omega) (by omega)
          · have hopp := aligned_pairs_opposite_after_doublet_finite hw hlex m₀ htrans
              (j - r) p₀ hp₀ (by omega) hdoub₀
            rwa [show p₀ + 1 + 2 * (j - r) = m₀ + 2 * j by omega] at hopp
        · refine ⟨m₀ + 1, by omega, fun i hi => hconst_m₀ i (by omega), fun j hjL => ?_⟩
          by_cases hj : j < r
          · exact halt_before (m₀ + 1 + 2 * j) (by omega) (by omega)
          · have hopp := aligned_pairs_opposite_after_doublet_finite hw hlex m₀ htrans
              (j - r) p₀ hp₀ (by omega) hdoub₀
            rwa [show p₀ + 1 + 2 * (j - r) = m₀ + 1 + 2 * j by omega] at hopp
      obtain ⟨m, hmL, hconst, hopp_raw⟩ := hex_align
      let L' : ℕ := (L - 4 - m) / 2
      have hfit : m + 2 * L' ≤ L := by dsimp [L']; omega
      have hloss : L ≤ m + 2 * L' + 6 := by dsimp [L']; omega
      have hopp : ∀ j < L', w (m + 2 * j) ≠ w (m + 2 * j + 1) := by
        intro j hj
        exact hopp_raw j (by dsimp [L'] at hj; omega)
      obtain ⟨hv_bin, hmu, hv_lex⟩ := paired_word_finiteTMLex hw hlex hfit hopp
      exact ⟨m, L', fun j => w (m + 2 * j), hfit, hloss, hconst, hv_bin, hmu, hv_lex⟩
    · push Not at hex_doub
      let L' : ℕ := (L - m₀) / 2
      have hfit : m₀ + 2 * L' ≤ L := by dsimp [L']; omega
      have hloss : L ≤ m₀ + 2 * L' + 6 := by dsimp [L']; omega
      have hopp : ∀ j < L', w (m₀ + 2 * j) ≠ w (m₀ + 2 * j + 1) := by
        intro j hj
        rcases eq_or_lt_of_le (Nat.zero_le j) with h0 | hpos
        · subst h0
          simpa using htrans.symm
        · exact hex_doub (m₀ + 2 * j) (by omega) (by dsimp [L'] at hj; omega)
      obtain ⟨hv_bin, hmu, hv_lex⟩ :=
        paired_word_finiteTMLex hw hlex hfit hopp
      exact ⟨m₀, L', fun j => w (m₀ + 2 * j),
        hfit, hloss, fun i hi => hconst_m₀ i (by omega), hv_bin, hmu, hv_lex⟩
  · push Not at hex_trans
    have hconst : ∀ i < L, w i = w 0 := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih => exact (hex_trans i hi).trans (ih (by omega))
    refine ⟨L, 0, fun _ => 0, by omega, by omega, hconst, fun _ => Nat.zero_le 1,
      fun _ h => by omega, fun _ h => by omega⟩

private structure FiniteValidTMWord where
  L : ℕ
  w : ℕ → ℕ
  bin : IsBinWord w
  lex : SatisfiesFiniteTMLex L w

private noncomputable def finNextOffset (st : FiniteValidTMWord) : ℕ :=
  Classical.choose (desubst_const_prefix_finite st.bin st.lex)

private noncomputable def finNextWord (st : FiniteValidTMWord) : FiniteValidTMWord :=
  let h1 := Classical.choose_spec (desubst_const_prefix_finite st.bin st.lex)
  let L' := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let v := Classical.choose h2
  let hv := Classical.choose_spec h2
  ⟨L', v, hv.2.2.2.1, hv.2.2.2.2.2⟩

private lemma finNext_fit (st : FiniteValidTMWord) :
    finNextOffset st + 2 * (finNextWord st).L ≤ st.L :=
  (Classical.choose_spec
    (Classical.choose_spec
      (Classical.choose_spec (desubst_const_prefix_finite st.bin st.lex)))).1

private lemma finNext_loss (st : FiniteValidTMWord) :
    st.L ≤ finNextOffset st + 2 * (finNextWord st).L + 6 :=
  (Classical.choose_spec
    (Classical.choose_spec
      (Classical.choose_spec (desubst_const_prefix_finite st.bin st.lex)))).2.1

private lemma finNext_const (st : FiniteValidTMWord) :
    ∀ i < finNextOffset st, st.w i = st.w 0 :=
  (Classical.choose_spec
    (Classical.choose_spec
      (Classical.choose_spec (desubst_const_prefix_finite st.bin st.lex)))).2.2.1

private lemma finNext_shift (st : FiniteValidTMWord) :
    ∀ idx < 2 * (finNextWord st).L,
      wordShift (finNextOffset st) st.w idx = wordMu (finNextWord st).w idx :=
  (Classical.choose_spec
    (Classical.choose_spec
      (Classical.choose_spec (desubst_const_prefix_finite st.bin st.lex)))).2.2.2.2.1

private noncomputable def finWordAtDepth (st₀ : FiniteValidTMWord) : ℕ → FiniteValidTMWord
  | 0 => st₀
  | k + 1 => finNextWord (finWordAtDepth st₀ k)

private noncomputable def finRunLen (st₀ : FiniteValidTMWord) (k : ℕ) : ℕ :=
  finNextOffset (finWordAtDepth st₀ k)

private noncomputable def finLen (st₀ : FiniteValidTMWord) (k : ℕ) : ℕ :=
  (finWordAtDepth st₀ k).L

private noncomputable def finRelOffset (st₀ : FiniteValidTMWord) : ℕ → ℕ
  | 0 => 0
  | k + 1 => finRelOffset st₀ k + finRunLen st₀ k * 2 ^ k

private lemma finRelOffset_add_len_le (st₀ : FiniteValidTMWord) :
    ∀ k : ℕ, finRelOffset st₀ k + finLen st₀ k * 2 ^ k ≤ st₀.L
  | 0 => by simp [finRelOffset, finLen, finWordAtDepth]
  | k + 1 => by
    have hfit := finNext_fit (finWordAtDepth st₀ k)
    have hmul : (finRunLen st₀ k + 2 * finLen st₀ (k + 1)) * 2 ^ k ≤
        finLen st₀ k * 2 ^ k :=
      Nat.mul_le_mul_right (2 ^ k) hfit
    calc
      finRelOffset st₀ (k + 1) + finLen st₀ (k + 1) * 2 ^ (k + 1)
          = finRelOffset st₀ k + (finRunLen st₀ k + 2 * finLen st₀ (k + 1)) * 2 ^ k := by
            simp only [finRelOffset, pow_succ]
            ring
      _ ≤ finRelOffset st₀ k + finLen st₀ k * 2 ^ k := Nat.add_le_add_left hmul _
      _ ≤ st₀.L := finRelOffset_add_len_le st₀ k

private lemma le_finRelOffset_add_len_add_six (st₀ : FiniteValidTMWord) :
    ∀ k : ℕ, st₀.L + 6 ≤ finRelOffset st₀ k + (finLen st₀ k + 6) * 2 ^ k
  | 0 => by simp [finRelOffset, finLen, finWordAtDepth]
  | k + 1 => by
    have hloss := finNext_loss (finWordAtDepth st₀ k)
    have hstep : finLen st₀ k + 6 ≤ finRunLen st₀ k + 2 * (finLen st₀ (k + 1) + 6) := by
      dsimp only [finLen, finRunLen, finWordAtDepth] at *
      omega
    have hmul : (finLen st₀ k + 6) * 2 ^ k ≤
        (finRunLen st₀ k + 2 * (finLen st₀ (k + 1) + 6)) * 2 ^ k :=
      Nat.mul_le_mul_right (2 ^ k) hstep
    calc
      st₀.L + 6 ≤ finRelOffset st₀ k + (finLen st₀ k + 6) * 2 ^ k :=
        le_finRelOffset_add_len_add_six st₀ k
      _ ≤ finRelOffset st₀ k +
            (finRunLen st₀ k + 2 * (finLen st₀ (k + 1) + 6)) * 2 ^ k :=
        Nat.add_le_add_left hmul _
      _ = finRelOffset st₀ (k + 1) + (finLen st₀ (k + 1) + 6) * 2 ^ (k + 1) := by
        simp only [finRelOffset, pow_succ]
        ring

private lemma wordShift_finRelOffset_eq_wordMu_iter (st₀ : FiniteValidTMWord) :
    ∀ (k : ℕ) (idx : ℕ), idx < finLen st₀ k * 2 ^ k →
      wordShift (finRelOffset st₀ k) st₀.w idx =
        (wordMu^[k] (finWordAtDepth st₀ k).w) idx
  | 0, idx, _ => by simp [finRelOffset, finWordAtDepth, wordShift]
  | k + 1, idx, hidx => by
    have hfit := finNext_fit (finWordAtDepth st₀ k)
    have hsub_lt : finRunLen st₀ k * 2 ^ k + idx < finLen st₀ k * 2 ^ k := by
      have h1 : idx < 2 * finLen st₀ (k + 1) * 2 ^ k := by
        simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hidx
      have h2 : (finRunLen st₀ k + 2 * finLen st₀ (k + 1)) * 2 ^ k ≤
          finLen st₀ k * 2 ^ k :=
        Nat.mul_le_mul_right (2 ^ k) hfit
      linarith
    have hih := wordShift_finRelOffset_eq_wordMu_iter st₀ k
      (finRunLen st₀ k * 2 ^ k + idx) hsub_lt
    have hsh : wordShift (finRelOffset st₀ (k + 1)) st₀.w idx =
        wordShift (finRelOffset st₀ k) st₀.w (finRunLen st₀ k * 2 ^ k + idx) := by
      simp only [finRelOffset, wordShift, Nat.add_assoc]
    rw [hsh, hih]
    have hsh2 : (wordMu^[k] (finWordAtDepth st₀ k).w) (finRunLen st₀ k * 2 ^ k + idx) =
        wordShift (finRunLen st₀ k * 2 ^ k) (wordMu^[k] (finWordAtDepth st₀ k).w) idx := rfl
    rw [hsh2, wordShift_pow_two_wordMu_iter,
      wordMu_iter_prefix_congr k (2 * finLen st₀ (k + 1))
        (wordShift (finRunLen st₀ k) (finWordAtDepth st₀ k).w)
        (wordMu (finWordAtDepth st₀ (k + 1)).w)
        (finNext_shift (finWordAtDepth st₀ k)) idx
        (by simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hidx),
      ← Function.iterate_succ_apply]

/-! ## Section 2: Sign-unrestricted finite-window orbit extraction & 5-block expansions -/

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

private lemma finite_word_of_avoid_window_any (x : ℝ) (hx_irr : Irrational x)
    (N L₀ : ℕ)
    (havoid : ∀ k < L₀,
      Int.fract ((16 : ℝ) ^ (N + k) * x) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)) :
    ∃ u : ℕ → ℕ, IsBinWord u ∧ SatisfiesFiniteTMLex L₀ u ∧
      ∀ s m : ℕ, s + m ≤ L₀ →
        Int.fract ((16 : ℝ) ^ (N + s) * x) =
          (∑ j ∈ Finset.range m, wordHexTerm (wordShift s u) j) +
            Int.fract ((16 : ℝ) ^ (N + (s + m)) * x) / (16 : ℝ) ^ m := by
  have htm_lt : thueMorseHexConst < 1 / 16 := by
    have hb := thueMorseHexConst_rational_brackets
    linarith
  let y : ℕ → ℝ := fun k => Int.fract ((16 : ℝ) ^ (N + k) * x)
  have hy_step : ∀ k : ℕ, y (k + 1) = Int.fract (16 * y k) := by
    intro k
    dsimp only [y]
    rw [show N + (k + 1) = (N + k) + 1 by omega, fract_pow_succ_mul]
  have hy_pos : ∀ k : ℕ, 0 < y k := by
    intro k
    rcases eq_or_lt_of_le (Int.fract_nonneg ((16 : ℝ) ^ (N + k) * x)) with heq | hlt
    · exfalso
      have hpow_ne : ((16 : ℝ) ^ (N + k)) ≠ 0 := by positivity
      apply hx_irr
      refine ⟨(⌊(16 : ℝ) ^ (N + k) * x⌋ : ℚ) / (16 : ℚ) ^ (N + k), ?_⟩
      push_cast
      apply (div_eq_iff hpow_ne).mpr
      have hfl := Int.floor_add_fract ((16 : ℝ) ^ (N + k) * x)
      linarith
    · exact hlt
  have hy_lt_one : ∀ k : ℕ, y k < 1 := fun k => Int.fract_lt_one _
  have hy_dichot : ∀ k < L₀,
      (0 < y k ∧ y k ≤ thueMorseHexConst) ∨ (1 - thueMorseHexConst ≤ y k ∧ y k < 1) := by
    intro k hk
    have hout := havoid k hk
    dsimp only [y] at hout ⊢
    by_cases hlo : y k ≤ thueMorseHexConst
    · exact Or.inl ⟨hy_pos k, hlo⟩
    · right
      refine ⟨?_, hy_lt_one k⟩
      by_contra hlt_hi
      push Not at hlo hlt_hi
      exact hout ⟨hlo, hlt_hi⟩
  let u : ℕ → ℕ := fun k => if y k < 1 / 16 then 0 else 1
  have hu_bin : IsBinWord u := by
    intro k
    dsimp only [u]
    split_ifs <;> omega
  have hu_sides : ∀ k < L₀,
      (u k = 0 → y k ≤ thueMorseHexConst) ∧
        (u k = 1 → 1 - thueMorseHexConst ≤ y k) := by
    intro k hk
    rcases hy_dichot k hk with ⟨_, hlo⟩ | ⟨hhi, _⟩
    · have hlt16 : y k < 1 / 16 := lt_of_le_of_lt hlo htm_lt
      have huk : u k = 0 := by simp only [u, hlt16, ↓reduceIte]
      exact ⟨fun _ => hlo, fun h1 => by omega⟩
    · have hgt16 : ¬ y k < 1 / 16 := by linarith
      have huk : u k = 1 := by simp only [u, hgt16, ↓reduceIte]
      exact ⟨fun h0 => by omega, fun _ => hhi⟩
  have hy_rec : ∀ k < L₀, y k = (15 * (u k : ℝ) + y (k + 1)) / 16 := by
    intro k hk
    rcases hy_dichot k hk with ⟨hpos, hlo⟩ | ⟨hhi, hlt1⟩
    · have hlt16 : y k < 1 / 16 := lt_of_le_of_lt hlo htm_lt
      have huk : u k = 0 := by simp only [u, hlt16, ↓reduceIte]
      have h16y : y (k + 1) = 16 * y k := by
        rw [hy_step k]
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      rw [huk, h16y]
      norm_num
    · have hgt16 : ¬ y k < 1 / 16 := by linarith
      have huk : u k = 1 := by simp only [u, hgt16, ↓reduceIte]
      have h16y : y (k + 1) = 16 * y k - 15 := by
        rw [hy_step k]
        apply Int.fract_eq_iff.mpr
        refine ⟨by linarith, by linarith, 15, ?_⟩
        push_cast
        ring
      rw [huk, h16y]
      push_cast
      ring
  have hy_finite : ∀ k m : ℕ, k + m ≤ L₀ →
      y k = (∑ j ∈ Finset.range m, wordHexTerm (wordShift k u) j) +
        y (k + m) / (16 : ℝ) ^ m := by
    intro k m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hkm
      rw [ih (by omega), Finset.sum_range_succ, hy_rec (k + m) (by omega)]
      unfold wordHexTerm wordShift
      rw [show k + (m + 1) = k + m + 1 by omega, pow_succ]
      have h16m : ((16 : ℝ) ^ m) ≠ 0 := by positivity
      field_simp
      ring
  have hu_lex : SatisfiesFiniteTMLex L₀ u := by
    intro k hk
    constructor
    · intro huk0 d hd hpre
      by_contra hgt
      have hud1 : wordShift k u d = 1 := by
        have := hu_bin (k + d)
        unfold wordShift at *
        omega
      have htmd0 : thueMorseBit d = 0 := by
        have := isBinWord_thueMorseBit d
        omega
      have hval_le : y k ≤ tmHexVal thueMorseBit := by
        rw [tmHexVal_thueMorseBit]
        exact (hu_sides k hk).1 huk0
      have hy_exp := hy_finite k (d + 1) (by omega)
      have htm_exp := tmHexVal_split isBinWord_thueMorseBit (d + 1)
      rw [Finset.sum_range_succ] at hy_exp htm_exp
      have hsum_eq : (∑ j ∈ Finset.range d, wordHexTerm (wordShift k u) j) =
          ∑ j ∈ Finset.range d, wordHexTerm thueMorseBit j := by
        apply Finset.sum_congr rfl
        intro j hj
        unfold wordHexTerm
        rw [hpre j (Finset.mem_range.mp hj)]
      have htu : wordHexTerm (wordShift k u) d = (15 : ℝ) / (16 : ℝ) ^ (d + 1) := by
        simp [wordHexTerm, hud1]
      have htt : wordHexTerm thueMorseBit d = 0 := by
        simp [wordHexTerm, htmd0]
      have htail_y : 0 < y (k + (d + 1)) / (16 : ℝ) ^ (d + 1) :=
        div_pos (hy_pos _) (by positivity)
      have htail_tm : tmHexVal (wordShift (d + 1) thueMorseBit) / (16 : ℝ) ^ (d + 1) ≤
          1 / (16 : ℝ) ^ (d + 1) :=
        div_le_div_of_nonneg_right
          (tmHexVal_le_one (isBinWord_shift isBinWord_thueMorseBit (d + 1))) (by positivity)
      have hgap : (1 : ℝ) / (16 : ℝ) ^ (d + 1) < (15 : ℝ) / (16 : ℝ) ^ (d + 1) :=
        div_lt_div_of_pos_right (by norm_num) (by positivity)
      linarith
    · intro huk1 d hd hpre
      by_contra hgt
      have hud1 : wordComp (wordShift k u) d = 1 := by
        have := isBinWord_comp (wordShift k u) d
        omega
      have htmd0 : thueMorseBit d = 0 := by
        have := isBinWord_thueMorseBit d
        omega
      have hval_le : 1 - y k ≤ tmHexVal thueMorseBit := by
        rw [tmHexVal_thueMorseBit]
        linarith [(hu_sides k hk).2 huk1]
      have hy_exp := hy_finite k (d + 1) (by omega)
      have hpair : (∑ j ∈ Finset.range (d + 1), wordHexTerm (wordShift k u) j) +
          (∑ j ∈ Finset.range (d + 1), wordHexTerm (wordComp (wordShift k u)) j) =
          1 - 1 / (16 : ℝ) ^ (d + 1) := by
        rw [← Finset.sum_add_distrib, ← sum_fifteen_div_sixteen_pow (d + 1)]
        apply Finset.sum_congr rfl
        intro j _
        have hwj := hu_bin (k + j)
        unfold wordHexTerm wordComp wordShift
        rcases (show u (k + j) = 0 ∨ u (k + j) = 1 by omega) with h0 | h1
        · simp [h0]
        · simp [h1]
      have hcomp_exp : 1 - y k =
          (∑ j ∈ Finset.range (d + 1), wordHexTerm (wordComp (wordShift k u)) j) +
            (1 - y (k + (d + 1))) / (16 : ℝ) ^ (d + 1) := by
        have h16 : ((16 : ℝ) ^ (d + 1)) ≠ 0 := by positivity
        have htail : y (k + (d + 1)) / (16 : ℝ) ^ (d + 1) +
            (1 - y (k + (d + 1))) / (16 : ℝ) ^ (d + 1) = 1 / (16 : ℝ) ^ (d + 1) := by
          field_simp
          ring
        linarith
      have htm_exp := tmHexVal_split isBinWord_thueMorseBit (d + 1)
      rw [Finset.sum_range_succ] at hcomp_exp htm_exp
      have hsum_eq :
          (∑ j ∈ Finset.range d, wordHexTerm (wordComp (wordShift k u)) j) =
            ∑ j ∈ Finset.range d, wordHexTerm thueMorseBit j := by
        apply Finset.sum_congr rfl
        intro j hj
        unfold wordHexTerm
        rw [hpre j (Finset.mem_range.mp hj)]
      have htu : wordHexTerm (wordComp (wordShift k u)) d = (15 : ℝ) / (16 : ℝ) ^ (d + 1) := by
        simp [wordHexTerm, hud1]
      have htt : wordHexTerm thueMorseBit d = 0 := by
        simp [wordHexTerm, htmd0]
      have htail_y : 0 < (1 - y (k + (d + 1))) / (16 : ℝ) ^ (d + 1) :=
        div_pos (sub_pos.mpr (hy_lt_one _)) (by positivity)
      have htail_tm : tmHexVal (wordShift (d + 1) thueMorseBit) / (16 : ℝ) ^ (d + 1) ≤
          1 / (16 : ℝ) ^ (d + 1) :=
        div_le_div_of_nonneg_right
          (tmHexVal_le_one (isBinWord_shift isBinWord_thueMorseBit (d + 1))) (by positivity)
      have hgap : (1 : ℝ) / (16 : ℝ) ^ (d + 1) < (15 : ℝ) / (16 : ℝ) ^ (d + 1) :=
        div_lt_div_of_pos_right (by norm_num) (by positivity)
      linarith
  exact ⟨u, hu_bin, hu_lex, hy_finite⟩

private lemma fract_eq_blockNat_div_add_finite {x : ℝ} {u : ℕ → ℕ} {N L₀ : ℕ}
    (hfin : ∀ s m : ℕ, s + m ≤ L₀ →
      Int.fract ((16 : ℝ) ^ (N + s) * x) =
        (∑ j ∈ Finset.range m, wordHexTerm (wordShift s u) j) +
          Int.fract ((16 : ℝ) ^ (N + (s + m)) * x) / (16 : ℝ) ^ m)
    {s t : ℕ} (hst : s + t ≤ L₀) :
    Int.fract ((16 : ℝ) ^ (N + s) * x) =
      (wordBlockNat (wordShift s u) t : ℝ) / (16 : ℝ) ^ t +
        Int.fract ((16 : ℝ) ^ (N + (s + t)) * x) / (16 : ℝ) ^ t := by
  rw [hfin s t hst, sum_wordHexTerm_eq_wordBlockNat_div]

private lemma pow_mul_x_three_blocks_finite {x : ℝ} {u : ℕ → ℕ} {N L₀ : ℕ}
    (hfin : ∀ s m : ℕ, s + m ≤ L₀ →
      Int.fract ((16 : ℝ) ^ (N + s) * x) =
        (∑ j ∈ Finset.range m, wordHexTerm (wordShift s u) j) +
          Int.fract ((16 : ℝ) ^ (N + (s + m)) * x) / (16 : ℝ) ^ m)
    {s t : ℕ} (hst : s + 3 * t ≤ L₀) :
    ∃ M : ℤ, ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      (16 : ℝ) ^ (N + s) * x =
        (M : ℝ) +
          (wordBlockNat (wordShift s u) t : ℝ) / (16 : ℝ) ^ t +
          (wordBlockNat (wordShift (s + t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 2 +
          (wordBlockNat (wordShift (s + 2 * t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 3 +
          θ / ((16 : ℝ) ^ t) ^ 3 := by
  have hB_ne : ((16 : ℝ) ^ t) ≠ 0 := by positivity
  refine ⟨⌊(16 : ℝ) ^ (N + s) * x⌋, Int.fract ((16 : ℝ) ^ (N + (s + 3 * t)) * x),
    Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩
  have hfl := (Int.floor_add_fract ((16 : ℝ) ^ (N + s) * x)).symm
  have h1 := fract_eq_blockNat_div_add_finite hfin (s := s) (t := t) (by omega)
  have h2 := fract_eq_blockNat_div_add_finite hfin (s := s + t) (t := t) (by omega)
  have h3 := fract_eq_blockNat_div_add_finite hfin (s := s + 2 * t) (t := t) (by omega)
  rw [show s + t + t = s + 2 * t by omega] at h2
  rw [show s + 2 * t + t = s + 3 * t by omega] at h3
  calc
    (16 : ℝ) ^ (N + s) * x
        = (⌊(16 : ℝ) ^ (N + s) * x⌋ : ℝ) + Int.fract ((16 : ℝ) ^ (N + s) * x) := hfl
    _ = (⌊(16 : ℝ) ^ (N + s) * x⌋ : ℝ) +
          (wordBlockNat (wordShift s u) t : ℝ) / (16 : ℝ) ^ t +
          (wordBlockNat (wordShift (s + t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 2 +
          (wordBlockNat (wordShift (s + 2 * t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 3 +
          Int.fract ((16 : ℝ) ^ (N + (s + 3 * t)) * x) / ((16 : ℝ) ^ t) ^ 3 := by
      rw [h1, h2, h3]
      field_simp
      ring

private lemma pow_mul_x_five_blocks_finite {x : ℝ} {u : ℕ → ℕ} {N L₀ : ℕ}
    (hfin : ∀ s m : ℕ, s + m ≤ L₀ →
      Int.fract ((16 : ℝ) ^ (N + s) * x) =
        (∑ j ∈ Finset.range m, wordHexTerm (wordShift s u) j) +
          Int.fract ((16 : ℝ) ^ (N + (s + m)) * x) / (16 : ℝ) ^ m)
    {s t : ℕ} (hst : s + 5 * t ≤ L₀) :
    ∃ M : ℤ, ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      (16 : ℝ) ^ (N + s) * x =
        (M : ℝ) +
          (wordBlockNat (wordShift s u) t : ℝ) / (16 : ℝ) ^ t +
          (wordBlockNat (wordShift (s + t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 2 +
          (wordBlockNat (wordShift (s + 2 * t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 3 +
          (wordBlockNat (wordShift (s + 3 * t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 4 +
          (wordBlockNat (wordShift (s + 4 * t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 5 +
          θ / ((16 : ℝ) ^ t) ^ 5 := by
  have hB_ne : ((16 : ℝ) ^ t) ≠ 0 := by positivity
  refine ⟨⌊(16 : ℝ) ^ (N + s) * x⌋, Int.fract ((16 : ℝ) ^ (N + (s + 5 * t)) * x),
    Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩
  have hfl := (Int.floor_add_fract ((16 : ℝ) ^ (N + s) * x)).symm
  have h1 := fract_eq_blockNat_div_add_finite hfin (s := s) (t := t) (by omega)
  have h2 := fract_eq_blockNat_div_add_finite hfin (s := s + t) (t := t) (by omega)
  have h3 := fract_eq_blockNat_div_add_finite hfin (s := s + 2 * t) (t := t) (by omega)
  have h4 := fract_eq_blockNat_div_add_finite hfin (s := s + 3 * t) (t := t) (by omega)
  have h5 := fract_eq_blockNat_div_add_finite hfin (s := s + 4 * t) (t := t) (by omega)
  rw [show s + t + t = s + 2 * t by omega] at h2
  rw [show s + 2 * t + t = s + 3 * t by omega] at h3
  rw [show s + 3 * t + t = s + 4 * t by omega] at h4
  rw [show s + 4 * t + t = s + 5 * t by omega] at h5
  calc
    (16 : ℝ) ^ (N + s) * x
        = (⌊(16 : ℝ) ^ (N + s) * x⌋ : ℝ) + Int.fract ((16 : ℝ) ^ (N + s) * x) := hfl
    _ = (⌊(16 : ℝ) ^ (N + s) * x⌋ : ℝ) +
          (wordBlockNat (wordShift s u) t : ℝ) / (16 : ℝ) ^ t +
          (wordBlockNat (wordShift (s + t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 2 +
          (wordBlockNat (wordShift (s + 2 * t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 3 +
          (wordBlockNat (wordShift (s + 3 * t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 4 +
          (wordBlockNat (wordShift (s + 4 * t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 5 +
          Int.fract ((16 : ℝ) ^ (N + (s + 5 * t)) * x) / ((16 : ℝ) ^ t) ^ 5 := by
      rw [h1, h2, h3, h4, h5]
      field_simp
      ring

/-! ## Section 3: Parameterized certificate-free 5-block complementary-pair inequality -/

private lemma smoothPartBoundAt_inv_nat_contradiction {x : ℝ} {Q P K q a t h : ℕ} {p : ℤ}
    (hQ1 : 1 ≤ Q) (hQq : Q ≤ q) (hP1 : 1 ≤ P) (hKP : K ≤ P)
    (hpow2 : (2 : ℝ) ^ (P + 1) ≤ (16 : ℝ) ^ (P - K))
    (hsmooth_q : (16 : ℝ) ^ a * (q : ℝ) ^ (-(2 + 1 / (P : ℝ))) < |x - (p : ℝ) / (q : ℝ)|)
    (ht : 1 ≤ t) (hah : a + h * t ≤ K * t)
    (hq_ub : q ≤ 2 * 16 ^ a * (16 ^ t) ^ h)
    (happrox : |(q : ℝ) * x - (p : ℝ)| ≤ 1 / ((16 : ℝ) ^ t) ^ (h + 1)) :
    False := by
  let B : ℝ := (16 : ℝ) ^ t
  have hB_ge : (16 : ℝ) ≤ B := by
    dsimp only [B]
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) ht)
  have hB_pos : 0 < B := by linarith
  have hq_pos_nat : 0 < q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos_nat
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have habs_div : |x - (p : ℝ) / (q : ℝ)| = |(q : ℝ) * x - (p : ℝ)| / (q : ℝ) := by
    rw [show x - (p : ℝ) / (q : ℝ) = ((q : ℝ) * x - (p : ℝ)) / (q : ℝ) by field_simp,
      abs_div, abs_of_pos hq_pos]
  have hlt1 : (16 : ℝ) ^ a * (q : ℝ) ^ (-(2 + 1 / (P : ℝ))) <
      1 / ((q : ℝ) * B ^ (h + 1)) := by
    have hdiv_le : |(q : ℝ) * x - (p : ℝ)| / (q : ℝ) ≤ 1 / ((q : ℝ) * B ^ (h + 1)) := by
      calc
        |(q : ℝ) * x - (p : ℝ)| / (q : ℝ) ≤ (1 / B ^ (h + 1)) / (q : ℝ) :=
          div_le_div_of_nonneg_right happrox hq_pos.le
        _ = 1 / ((q : ℝ) * B ^ (h + 1)) := by rw [div_div, mul_comm]
    exact lt_of_lt_of_le (by rwa [← habs_div]) hdiv_le
  have hrpow_pos : 0 < (q : ℝ) ^ (2 + 1 / (P : ℝ)) := Real.rpow_pos_of_pos hq_pos _
  have hmul1 : (16 : ℝ) ^ a * (q : ℝ) * B ^ (h + 1) < (q : ℝ) ^ (2 + 1 / (P : ℝ)) := by
    rw [Real.rpow_neg hq_pos.le] at hlt1
    have hden_pos : 0 < (q : ℝ) * B ^ (h + 1) := by positivity
    have hstep := (mul_lt_mul_iff_left₀ hrpow_pos).mpr hlt1
    have hstep2 := (mul_lt_mul_iff_left₀ hden_pos).mpr hstep
    have hcancel : (q : ℝ) ^ (2 + 1 / (P : ℝ)) * ((q : ℝ) ^ (2 + 1 / (P : ℝ)))⁻¹ = 1 :=
      mul_inv_cancel₀ hrpow_pos.ne'
    have hcancel2 : (q : ℝ) * B ^ (h + 1) * (1 / ((q : ℝ) * B ^ (h + 1))) = 1 := by
      field_simp
    have hlhs : (q : ℝ) * B ^ (h + 1) * ((q : ℝ) ^ (2 + 1 / (P : ℝ)) *
        ((16 : ℝ) ^ a * ((q : ℝ) ^ (2 + 1 / (P : ℝ)))⁻¹)) =
        (16 : ℝ) ^ a * (q : ℝ) * B ^ (h + 1) := by
      calc
        (q : ℝ) * B ^ (h + 1) * ((q : ℝ) ^ (2 + 1 / (P : ℝ)) *
            ((16 : ℝ) ^ a * ((q : ℝ) ^ (2 + 1 / (P : ℝ)))⁻¹))
            = (16 : ℝ) ^ a * (q : ℝ) * B ^ (h + 1) *
              ((q : ℝ) ^ (2 + 1 / (P : ℝ)) * ((q : ℝ) ^ (2 + 1 / (P : ℝ)))⁻¹) := by ring
        _ = (16 : ℝ) ^ a * (q : ℝ) * B ^ (h + 1) := by rw [hcancel, mul_one]
    have hrhs : (q : ℝ) * B ^ (h + 1) *
        ((q : ℝ) ^ (2 + 1 / (P : ℝ)) * (1 / ((q : ℝ) * B ^ (h + 1)))) =
        (q : ℝ) ^ (2 + 1 / (P : ℝ)) := by
      calc
        (q : ℝ) * B ^ (h + 1) *
            ((q : ℝ) ^ (2 + 1 / (P : ℝ)) * (1 / ((q : ℝ) * B ^ (h + 1))))
            = (q : ℝ) ^ (2 + 1 / (P : ℝ)) *
              ((q : ℝ) * B ^ (h + 1) * (1 / ((q : ℝ) * B ^ (h + 1)))) := by ring
        _ = (q : ℝ) ^ (2 + 1 / (P : ℝ)) := by rw [hcancel2, mul_one]
    linarith
  have hpowP : ((16 : ℝ) ^ a * (q : ℝ) * B ^ (h + 1)) ^ P < (q : ℝ) ^ (2 * P + 1) := by
    have h1 := pow_lt_pow_left₀ hmul1 (by positivity) (by omega : P ≠ 0)
    have hexp_mul : (2 + 1 / (P : ℝ)) * (P : ℝ) = ((2 * P + 1 : ℕ) : ℝ) := by
      have hP_ne : (P : ℝ) ≠ 0 := hP_pos.ne'
      push_cast
      field_simp
    have hr : ((q : ℝ) ^ (2 + 1 / (P : ℝ))) ^ P = (q : ℝ) ^ (2 * P + 1) := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ (2 + 1 / (P : ℝ))) P,
        ← Real.rpow_mul hq_pos.le, hexp_mul, Real.rpow_natCast]
    rwa [hr] at h1
  have hpowP1 : ((16 : ℝ) ^ a * B ^ (h + 1)) ^ P < (q : ℝ) ^ (P + 1) := by
    have hqP : 0 < (q : ℝ) ^ P := by positivity
    have hrew_l : ((16 : ℝ) ^ a * (q : ℝ) * B ^ (h + 1)) ^ P =
        (q : ℝ) ^ P * ((16 : ℝ) ^ a * B ^ (h + 1)) ^ P := by ring
    have hrew_r : (q : ℝ) ^ (2 * P + 1) = (q : ℝ) ^ P * (q : ℝ) ^ (P + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hrew_l, hrew_r] at hpowP
    exact (mul_lt_mul_iff_right₀ hqP).mp hpowP
  have hq_ub_r : (q : ℝ) ≤ 2 * (16 : ℝ) ^ a * B ^ h := by
    dsimp only [B]
    exact_mod_cast hq_ub
  have hq_ub_K : (q : ℝ) ≤ 2 * B ^ K := by
    have hpow_le : (16 : ℝ) ^ a * B ^ h ≤ B ^ K := by
      dsimp only [B]
      rw [← pow_mul, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) (by nlinarith)
    nlinarith
  have hqP1_le : (q : ℝ) ^ (P + 1) ≤
      (2 : ℝ) ^ (P + 1) * ((16 : ℝ) ^ a) ^ P * B ^ (P * h + K) := by
    have hP_le : (q : ℝ) ^ P ≤ (2 * (16 : ℝ) ^ a * B ^ h) ^ P :=
      pow_le_pow_left₀ hq_pos.le hq_ub_r P
    have hprod : (q : ℝ) ^ P * (q : ℝ) ≤
        (2 * (16 : ℝ) ^ a * B ^ h) ^ P * (2 * B ^ K) :=
      mul_le_mul hP_le hq_ub_K hq_pos.le (by positivity)
    calc
      (q : ℝ) ^ (P + 1) = (q : ℝ) ^ P * (q : ℝ) := by rw [pow_succ]
      _ ≤ (2 * (16 : ℝ) ^ a * B ^ h) ^ P * (2 * B ^ K) := hprod
      _ = (2 : ℝ) ^ (P + 1) * ((16 : ℝ) ^ a) ^ P * B ^ (P * h + K) := by
        rw [mul_pow, mul_pow, ← pow_mul B h P, mul_comm h P, pow_add]
        ring
  have h2_le_B : (2 : ℝ) ^ (P + 1) ≤ B ^ (P - K) :=
    le_trans hpow2 (pow_le_pow_left₀ (by norm_num) hB_ge (P - K))
  have hlhs_eq : ((16 : ℝ) ^ a * B ^ (h + 1)) ^ P =
      B ^ (P - K) * ((16 : ℝ) ^ a) ^ P * B ^ (P * h + K) := by
    rw [mul_pow, ← pow_mul B (h + 1) P]
    have hexp : (h + 1) * P = (P - K) + (P * h + K) := by
      have : (h + 1) * P = P * h + P := by ring
      omega
    rw [hexp, pow_add]
    ring
  have hqP1_le_lhs : (q : ℝ) ^ (P + 1) ≤ ((16 : ℝ) ^ a * B ^ (h + 1)) ^ P := by
    rw [hlhs_eq]
    calc
      (q : ℝ) ^ (P + 1) ≤ (2 : ℝ) ^ (P + 1) * ((16 : ℝ) ^ a) ^ P * B ^ (P * h + K) := hqP1_le
      _ ≤ B ^ (P - K) * ((16 : ℝ) ^ a) ^ P * B ^ (P * h + K) := by
        have hfac : 0 ≤ ((16 : ℝ) ^ a) ^ P * B ^ (P * h + K) := by positivity
        nlinarith
  linarith

private lemma five_blocks_complementary_contradiction_at_scale
    {x : ℝ} {Q P C a t U V : ℕ}
    (hQ1 : 1 ≤ Q) (hP1 : 1 ≤ P) (hCP : C + 3 ≤ P)
    (hpow2 : (2 : ℝ) ^ (P + 1) ≤ (16 : ℝ) ^ (P - (C + 3)))
    (hsmooth : ∀ q : ℕ, Q ≤ q → ∀ n : ℕ, 16 ^ n ∣ q → ∀ p : ℤ,
      (16 : ℝ) ^ n * (q : ℝ) ^ (-(2 + 1 / (P : ℝ))) < |x - (p : ℝ) / (q : ℝ)|)
    (ht : 1 ≤ t) (hQ : Q + 1 ≤ 16 ^ t) (ha : a ≤ C * t)
    (hUV : U + V = 16 ^ t - 1)
    (w : Fin 5 → ℕ) (hw_mem : ∀ j : Fin 5, w j = U ∨ w j = V)
    (hexp3 : ∀ j : Fin 3, ∃ M : ℤ, ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      (16 : ℝ) ^ (a + j.val * t) * x =
        (M : ℝ) +
          (w ⟨j.val, by omega⟩ : ℝ) / (16 : ℝ) ^ t +
          (w ⟨j.val + 1, by omega⟩ : ℝ) / ((16 : ℝ) ^ t) ^ 2 +
          (w ⟨j.val + 2, by omega⟩ : ℝ) / ((16 : ℝ) ^ t) ^ 3 +
          θ / ((16 : ℝ) ^ t) ^ 3)
    (hexp5 : ∃ M : ℤ, ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      (16 : ℝ) ^ a * x =
        (M : ℝ) +
          (w 0 : ℝ) / (16 : ℝ) ^ t +
          (w 1 : ℝ) / ((16 : ℝ) ^ t) ^ 2 +
          (w 2 : ℝ) / ((16 : ℝ) ^ t) ^ 3 +
          (w 3 : ℝ) / ((16 : ℝ) ^ t) ^ 4 +
          (w 4 : ℝ) / ((16 : ℝ) ^ t) ^ 5 +
          θ / ((16 : ℝ) ^ t) ^ 5) :
    False := by
  let B : ℕ := 16 ^ t
  have hB_cast : (B : ℝ) = (16 : ℝ) ^ t := by
    dsimp only [B]
    push_cast
    rfl
  have hB_ge16 : 16 ≤ B := by
    dsimp only [B]
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 16) ht
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hB_ne : (B : ℝ) ≠ 0 := hB_pos.ne'
  have hw_le : ∀ j : Fin 5, w j ≤ B - 1 := by
    intro j
    rcases hw_mem j with hU | hV <;> omega
  have hcomp_or : ∀ i j : Fin 5, w i = w j ∨ w i + w j = B - 1 := by
    intro i j
    rcases hw_mem i with hi | hi <;> rcases hw_mem j with hj | hj <;> omega
  by_cases hpair : ∃ j : Fin 3, w ⟨j.val + 2, by omega⟩ = w ⟨j.val, by omega⟩
  · obtain ⟨j, hj_eq⟩ := hpair
    obtain ⟨M, θ, hθ0, hθ1, hxeq⟩ := hexp3 j
    let a' : ℕ := a + j.val * t
    have ha'_le : a' + 1 * t ≤ (C + 3) * t := by
      dsimp only [a']
      have hj2 : j.val ≤ 2 := by omega
      nlinarith
    have hw0_le : (w ⟨j.val, by omega⟩ : ℝ) ≤ (B : ℝ) - 1 := by
      have h := hw_le ⟨j.val, by omega⟩
      have hcast : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
      rw [← hcast]
      exact_mod_cast h
    have hw0_nn : (0 : ℝ) ≤ (w ⟨j.val, by omega⟩ : ℝ) := Nat.cast_nonneg _
    rcases hcomp_or ⟨j.val + 1, by omega⟩ ⟨j.val, by omega⟩ with hsame | hcomp
    · let q : ℕ := 16 ^ a' * (B - 1)
      let p : ℤ := ((B - 1 : ℕ) : ℤ) * M + (w ⟨j.val, by omega⟩ : ℤ)
      have hQq : Q ≤ q := by
        have h1 : 1 ≤ 16 ^ a' := Nat.one_le_pow a' 16 (by decide)
        have h2 : Q ≤ B - 1 := by dsimp only [B]; omega
        calc
          Q ≤ 1 * (B - 1) := by omega
          _ ≤ 16 ^ a' * (B - 1) := Nat.mul_le_mul_right (B - 1) h1
      have hq_ub : q ≤ 2 * 16 ^ a' * (16 ^ t) ^ 1 := by
        dsimp only [q, B]
        rw [pow_one]
        have hsub : 16 ^ t - 1 ≤ 2 * 16 ^ t := by omega
        calc
          16 ^ a' * (16 ^ t - 1) ≤ 16 ^ a' * (2 * 16 ^ t) := Nat.mul_le_mul_left _ hsub
          _ = 2 * 16 ^ a' * 16 ^ t := by ring
      have hdiff : (q : ℝ) * x - (p : ℝ) =
          (((B : ℝ) - 1) * θ - (w ⟨j.val, by omega⟩ : ℝ)) / (B : ℝ) ^ 3 := by
        have hq_cast : (q : ℝ) = (16 : ℝ) ^ a' * ((B : ℝ) - 1) := by
          dsimp only [q]
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
            Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
        have hp_cast : (p : ℝ) = ((B : ℝ) - 1) * (M : ℝ) + (w ⟨j.val, by omega⟩ : ℝ) := by
          dsimp only [p]
          push_cast
          rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
        have hxeq' : (16 : ℝ) ^ a' * x =
            (M : ℝ) + (w ⟨j.val, by omega⟩ : ℝ) / (B : ℝ) +
              (w ⟨j.val, by omega⟩ : ℝ) / (B : ℝ) ^ 2 +
              (w ⟨j.val, by omega⟩ : ℝ) / (B : ℝ) ^ 3 +
              θ / (B : ℝ) ^ 3 := by
          dsimp only [a']
          rw [hB_cast]
          rw [hsame, hj_eq] at hxeq
          exact hxeq
        rw [hq_cast, hp_cast]
        have hmul :
            (16 : ℝ) ^ a' * ((B : ℝ) - 1) * x = ((B : ℝ) - 1) * ((16 : ℝ) ^ a' * x) := by
          ring
        rw [hmul, hxeq']
        field_simp
        ring
      have happrox : |(q : ℝ) * x - (p : ℝ)| ≤ 1 / ((16 : ℝ) ^ t) ^ (1 + 1) := by
        rw [← hB_cast]
        rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < (B : ℝ) ^ 3)]
        have hnum_le : |((B : ℝ) - 1) * θ - (w ⟨j.val, by omega⟩ : ℝ)| ≤ (B : ℝ) := by
          rw [abs_le]
          constructor <;> nlinarith
        calc
          |((B : ℝ) - 1) * θ - (w ⟨j.val, by omega⟩ : ℝ)| / (B : ℝ) ^ 3
              ≤ (B : ℝ) / (B : ℝ) ^ 3 := div_le_div_of_nonneg_right hnum_le (by positivity)
          _ = 1 / (B : ℝ) ^ (1 + 1) := by field_simp
      exact smoothPartBoundAt_inv_nat_contradiction hQ1 hQq hP1 hCP hpow2
        (hsmooth q hQq a' ⟨B - 1, rfl⟩ p) ht ha'_le hq_ub happrox
    · let q : ℕ := 16 ^ a' * (B + 1)
      let p : ℤ := ((B + 1 : ℕ) : ℤ) * M + (w ⟨j.val, by omega⟩ : ℤ) + 1
      have hQq : Q ≤ q := by
        have h1 : 1 ≤ 16 ^ a' := Nat.one_le_pow a' 16 (by decide)
        have h2 : Q ≤ B + 1 := by dsimp only [B]; omega
        calc
          Q ≤ 1 * (B + 1) := by omega
          _ ≤ 16 ^ a' * (B + 1) := Nat.mul_le_mul_right (B + 1) h1
      have hq_ub : q ≤ 2 * 16 ^ a' * (16 ^ t) ^ 1 := by
        dsimp only [q, B]
        rw [pow_one]
        have hadd : 16 ^ t + 1 ≤ 2 * 16 ^ t := by omega
        calc
          16 ^ a' * (16 ^ t + 1) ≤ 16 ^ a' * (2 * 16 ^ t) := Nat.mul_le_mul_left _ hadd
          _ = 2 * 16 ^ a' * 16 ^ t := by ring
      have hw1_cast :
          (w ⟨j.val + 1, by omega⟩ : ℝ) = (B : ℝ) - 1 - (w ⟨j.val, by omega⟩ : ℝ) := by
        have hcast : ((w ⟨j.val + 1, by omega⟩ + w ⟨j.val, by omega⟩ : ℕ) : ℝ) =
            ((B - 1 : ℕ) : ℝ) := by exact_mod_cast hcomp
        rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one] at hcast
        linarith
      have hdiff : (q : ℝ) * x - (p : ℝ) =
          (-(B : ℝ) + (w ⟨j.val, by omega⟩ : ℝ) + ((B : ℝ) + 1) * θ) / (B : ℝ) ^ 3 := by
        have hq_cast : (q : ℝ) = (16 : ℝ) ^ a' * ((B : ℝ) + 1) := by
          dsimp only [q]
          push_cast
          ring
        have hp_cast :
            (p : ℝ) = ((B : ℝ) + 1) * (M : ℝ) + (w ⟨j.val, by omega⟩ : ℝ) + 1 := by
          dsimp only [p]
          push_cast
          ring
        have hxeq' : (16 : ℝ) ^ a' * x =
            (M : ℝ) + (w ⟨j.val, by omega⟩ : ℝ) / (B : ℝ) +
              ((B : ℝ) - 1 - (w ⟨j.val, by omega⟩ : ℝ)) / (B : ℝ) ^ 2 +
              (w ⟨j.val, by omega⟩ : ℝ) / (B : ℝ) ^ 3 +
              θ / (B : ℝ) ^ 3 := by
          dsimp only [a']
          rw [hB_cast]
          rw [hj_eq, hw1_cast, hB_cast] at hxeq
          exact hxeq
        rw [hq_cast, hp_cast]
        have hmul :
            (16 : ℝ) ^ a' * ((B : ℝ) + 1) * x = ((B : ℝ) + 1) * ((16 : ℝ) ^ a' * x) := by
          ring
        rw [hmul, hxeq']
        field_simp
        ring
      have happrox : |(q : ℝ) * x - (p : ℝ)| ≤ 1 / ((16 : ℝ) ^ t) ^ (1 + 1) := by
        rw [← hB_cast]
        rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < (B : ℝ) ^ 3)]
        have hnum_le :
            |-(B : ℝ) + (w ⟨j.val, by omega⟩ : ℝ) + ((B : ℝ) + 1) * θ| ≤ (B : ℝ) := by
          rw [abs_le]
          constructor <;> nlinarith
        calc
          |-(B : ℝ) + (w ⟨j.val, by omega⟩ : ℝ) + ((B : ℝ) + 1) * θ| / (B : ℝ) ^ 3
              ≤ (B : ℝ) / (B : ℝ) ^ 3 := div_le_div_of_nonneg_right hnum_le (by positivity)
          _ = 1 / (B : ℝ) ^ (1 + 1) := by field_simp
      exact smoothPartBoundAt_inv_nat_contradiction hQ1 hQq hP1 hCP hpow2
        (hsmooth q hQq a' ⟨B + 1, rfl⟩ p) ht ha'_le hq_ub happrox
  · push Not at hpair
    have h20 : w 2 + w 0 = B - 1 := by
      rcases hcomp_or 2 0 with heq | hsum
      · exact absurd heq (hpair 0)
      · exact hsum
    have h31 : w 3 + w 1 = B - 1 := by
      rcases hcomp_or 3 1 with heq | hsum
      · exact absurd heq (hpair 1)
      · exact hsum
    have h42 : w 4 + w 2 = B - 1 := by
      rcases hcomp_or 4 2 with heq | hsum
      · exact absurd heq (hpair 2)
      · exact hsum
    have h40 : w 4 = w 0 := by omega
    obtain ⟨M, θ, hθ0, hθ1, hxeq⟩ := hexp5
    let W : ℕ := B * w 0 + w 1
    let q : ℕ := 16 ^ a * (B ^ 2 + 1)
    let p : ℤ := ((B ^ 2 + 1 : ℕ) : ℤ) * M + (W : ℤ) + 1
    have hQq : Q ≤ q := by
      have h1 : 1 ≤ 16 ^ a := Nat.one_le_pow a 16 (by decide)
      have h2 : Q ≤ B ^ 2 + 1 := by
        have hBB : B ≤ B ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) B
        dsimp only [B] at hBB ⊢
        omega
      calc
        Q ≤ 1 * (B ^ 2 + 1) := by omega
        _ ≤ 16 ^ a * (B ^ 2 + 1) := Nat.mul_le_mul_right (B ^ 2 + 1) h1
    have ha_le : a + 2 * t ≤ (C + 3) * t := by nlinarith
    have hq_ub : q ≤ 2 * 16 ^ a * (16 ^ t) ^ 2 := by
      dsimp only [q, B]
      have h1 : 1 ≤ (16 ^ t) ^ 2 := Nat.one_le_pow 2 (16 ^ t) (by positivity)
      have hadd : (16 ^ t) ^ 2 + 1 ≤ 2 * (16 ^ t) ^ 2 := by omega
      calc
        16 ^ a * ((16 ^ t) ^ 2 + 1) ≤ 16 ^ a * (2 * (16 ^ t) ^ 2) := Nat.mul_le_mul_left _ hadd
        _ = 2 * 16 ^ a * (16 ^ t) ^ 2 := by ring
    have hw2_cast : (w 2 : ℝ) = (B : ℝ) - 1 - (w 0 : ℝ) := by
      have hcast : ((w 2 + w 0 : ℕ) : ℝ) = ((B - 1 : ℕ) : ℝ) := by exact_mod_cast h20
      rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one] at hcast
      linarith
    have hw3_cast : (w 3 : ℝ) = (B : ℝ) - 1 - (w 1 : ℝ) := by
      have hcast : ((w 3 + w 1 : ℕ) : ℝ) = ((B - 1 : ℕ) : ℝ) := by exact_mod_cast h31
      rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one] at hcast
      linarith
    have hw4_cast : (w 4 : ℝ) = (w 0 : ℝ) := by exact_mod_cast h40
    have hdiff : (q : ℝ) * x - (p : ℝ) =
        ((B : ℝ) * ((B : ℝ) * θ - (w 1 : ℝ) - 1) + (w 0 : ℝ) + θ) / (B : ℝ) ^ 5 := by
      have hq_cast : (q : ℝ) = (16 : ℝ) ^ a * ((B : ℝ) ^ 2 + 1) := by
        dsimp only [q]
        push_cast
        ring
      have hp_cast :
          (p : ℝ) = ((B : ℝ) ^ 2 + 1) * (M : ℝ) + (B : ℝ) * (w 0 : ℝ) + (w 1 : ℝ) + 1 := by
        dsimp only [p, W]
        push_cast
        ring
      have hxeq' : (16 : ℝ) ^ a * x =
          (M : ℝ) + (w 0 : ℝ) / (B : ℝ) + (w 1 : ℝ) / (B : ℝ) ^ 2 +
            ((B : ℝ) - 1 - (w 0 : ℝ)) / (B : ℝ) ^ 3 +
            ((B : ℝ) - 1 - (w 1 : ℝ)) / (B : ℝ) ^ 4 +
            (w 0 : ℝ) / (B : ℝ) ^ 5 + θ / (B : ℝ) ^ 5 := by
        rw [hB_cast]
        rw [hw2_cast, hw3_cast, hw4_cast, hB_cast] at hxeq
        exact hxeq
      rw [hq_cast, hp_cast]
      have hmul :
          (16 : ℝ) ^ a * ((B : ℝ) ^ 2 + 1) * x = ((B : ℝ) ^ 2 + 1) * ((16 : ℝ) ^ a * x) := by
        ring
      rw [hmul, hxeq']
      field_simp
      ring
    have hw0_le : (w 0 : ℝ) ≤ (B : ℝ) - 1 := by
      have h := hw_le 0
      have hcast : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
      rw [← hcast]
      exact_mod_cast h
    have hw1_le : (w 1 : ℝ) ≤ (B : ℝ) - 1 := by
      have h := hw_le 1
      have hcast : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
      rw [← hcast]
      exact_mod_cast h
    have hw0_nn : (0 : ℝ) ≤ (w 0 : ℝ) := Nat.cast_nonneg _
    have hw1_nn : (0 : ℝ) ≤ (w 1 : ℝ) := Nat.cast_nonneg _
    have happrox : |(q : ℝ) * x - (p : ℝ)| ≤ 1 / ((16 : ℝ) ^ t) ^ (2 + 1) := by
      rw [← hB_cast]
      rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < (B : ℝ) ^ 5)]
      have hnum_le :
          |(B : ℝ) * ((B : ℝ) * θ - (w 1 : ℝ) - 1) + (w 0 : ℝ) + θ| ≤ (B : ℝ) ^ 2 := by
        rw [abs_le]
        constructor <;> nlinarith
      calc
        |(B : ℝ) * ((B : ℝ) * θ - (w 1 : ℝ) - 1) + (w 0 : ℝ) + θ| / (B : ℝ) ^ 5
            ≤ (B : ℝ) ^ 2 / (B : ℝ) ^ 5 := div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = 1 / (B : ℝ) ^ (2 + 1) := by field_simp
    exact smoothPartBoundAt_inv_nat_contradiction hQ1 hQq hP1 hCP hpow2
      (hsmooth q hQq a ⟨B ^ 2 + 1, rfl⟩ p) ht ha_le hq_ub happrox

private lemma nat_le_sixteen_pow (t : ℕ) : t ≤ 16 ^ t := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hpos : 1 ≤ 16 ^ t := Nat.one_le_pow t 16 (by decide)
    rw [pow_succ]
    omega

private lemma five_blocks_complementary_contradiction_of_finite_orbit
    {Q P C : ℕ} {x : ℝ} {N L₀ rOff t U V : ℕ} {u : ℕ → ℕ}
    (hQ1 : 1 ≤ Q) (hP1 : 1 ≤ P) (hCP : C + 3 ≤ P)
    (hpow2 : (2 : ℝ) ^ (P + 1) ≤ (16 : ℝ) ^ (P - (C + 3)))
    (hsmooth_q : ∀ q : ℕ, Q ≤ q → ∀ n : ℕ, 16 ^ n ∣ q → ∀ p : ℤ,
      (16 : ℝ) ^ n * (q : ℝ) ^ (-(2 + 1 / (P : ℝ))) < |x - (p : ℝ) / (q : ℝ)|)
    (hfin : ∀ s m : ℕ, s + m ≤ L₀ →
      Int.fract ((16 : ℝ) ^ (N + s) * x) =
        (∑ j ∈ Finset.range m, wordHexTerm (wordShift s u) j) +
          Int.fract ((16 : ℝ) ^ (N + (s + m)) * x) / (16 : ℝ) ^ m)
    (ht : 1 ≤ t) (hpow_ge : Q + 1 ≤ 16 ^ t) (hfit5 : rOff + 5 * t ≤ L₀)
    (hle : N + rOff ≤ C * t) (hUV : U + V = 16 ^ t - 1)
    (hw5_mem : ∀ j : Fin 5,
      wordBlockNat (wordShift (rOff + j.val * t) u) t = U ∨
      wordBlockNat (wordShift (rOff + j.val * t) u) t = V) :
    False := by
  let w5 : Fin 5 → ℕ := fun j => wordBlockNat (wordShift (rOff + j.val * t) u) t
  have hexp3 : ∀ j : Fin 3, ∃ M : ℤ, ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      (16 : ℝ) ^ ((N + rOff) + j.val * t) * x =
        (M : ℝ) +
          (w5 ⟨j.val, by omega⟩ : ℝ) / (16 : ℝ) ^ t +
          (w5 ⟨j.val + 1, by omega⟩ : ℝ) / ((16 : ℝ) ^ t) ^ 2 +
          (w5 ⟨j.val + 2, by omega⟩ : ℝ) / ((16 : ℝ) ^ t) ^ 3 +
          θ / ((16 : ℝ) ^ t) ^ 3 := by
    intro j
    have hj_fit : (rOff + j.val * t) + 3 * t ≤ L₀ := by
      have hj2 : j.val ≤ 2 := by omega
      nlinarith
    have h3 := pow_mul_x_three_blocks_finite hfin hj_fit
    have hidx0 : N + (rOff + j.val * t) = (N + rOff) + j.val * t := by omega
    have hidx1 : rOff + j.val * t + t = rOff + (j.val + 1) * t := by ring
    have hidx2 : rOff + j.val * t + 2 * t = rOff + (j.val + 2) * t := by ring
    simpa only [w5, hidx0, hidx1, hidx2] using h3
  have hexp5 : ∃ M : ℤ, ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      (16 : ℝ) ^ (N + rOff) * x =
        (M : ℝ) +
          (w5 0 : ℝ) / (16 : ℝ) ^ t +
          (w5 1 : ℝ) / ((16 : ℝ) ^ t) ^ 2 +
          (w5 2 : ℝ) / ((16 : ℝ) ^ t) ^ 3 +
          (w5 3 : ℝ) / ((16 : ℝ) ^ t) ^ 4 +
          (w5 4 : ℝ) / ((16 : ℝ) ^ t) ^ 5 +
          θ / ((16 : ℝ) ^ t) ^ 5 := by
    have h5 := pow_mul_x_five_blocks_finite hfin hfit5
    have h0 : (0 : Fin 5).val = 0 := rfl
    have h1 : (1 : Fin 5).val = 1 := rfl
    have h2 : (2 : Fin 5).val = 2 := rfl
    have h3 : (3 : Fin 5).val = 3 := rfl
    have h4 : (4 : Fin 5).val = 4 := rfl
    simpa only [w5, h0, h1, h2, h3, h4, Nat.zero_mul, Nat.add_zero, Nat.one_mul] using h5
  exact five_blocks_complementary_contradiction_at_scale hQ1 hP1 hCP hpow2 hsmooth_q
    ht hpow_ge hle hUV w5 hw5_mem hexp3 hexp5

/-! ## Section 4: Finite-window 5-block contraction and waiting-time deadlines -/

private lemma avoid_window_bound_at_scale_five
    (x : ℝ) (hx_irr : Irrational x)
    (M Q P : ℕ) (hM : 2 ≤ M) (hQ1 : 1 ≤ Q) (hP1 : 1 ≤ P) (hMP : 10 * M + 3 ≤ P)
    (hpow2 : (2 : ℝ) ^ (P + 1) ≤ (16 : ℝ) ^ (P - (10 * M + 3)))
    (hsmooth_q : ∀ q : ℕ, Q ≤ q → ∀ n : ℕ, 16 ^ n ∣ q → ∀ p : ℤ,
      (16 : ℝ) ^ n * (q : ℝ) ^ (-(2 + 1 / (P : ℝ))) < |x - (p : ℝ) / (q : ℝ)|)
    (N R₀ : ℕ) (hNR : N ≤ R₀)
    (havoid : ∀ n : ℕ, N ≤ n → n ≤ R₀ →
      Int.fract ((16 : ℝ) ^ n * x) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)) :
    let T : ℕ := Q + 1
    ∃ s₀ : ℕ,
      N ≤ s₀ ∧
        s₀ ≤ 2 ^ T * (N + 5 * T * 2 ^ T) ∧
        (R₀ ≤ s₀ + 10 * 2 ^ T ∨
          ∃ m : ℕ,
            ((2 * (M : ℝ)) / ((M : ℝ) + 1)) ^ m ≤ (s₀ : ℝ) ∧
              (R₀ : ℝ) ≤ 3 * (((M : ℝ) + 1) / (M : ℝ)) ^ m * (s₀ : ℝ)) := by
  classical
  intro T
  let L₀ : ℕ := R₀ - N + 1
  have havoid_L : ∀ k < L₀,
      Int.fract ((16 : ℝ) ^ (N + k) * x) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
    fun k hk => havoid (N + k) (Nat.le_add_right N k) (by dsimp [L₀] at hk; omega)
  obtain ⟨u, hu_bin, hu_lex, hfin⟩ :=
    finite_word_of_avoid_window_any x hx_irr N L₀ havoid_L
  let st₀ : FiniteValidTMWord := ⟨L₀, u, hu_bin, hu_lex⟩
  let rOff : ℕ → ℕ := finRelOffset st₀
  let s : ℕ → ℕ := fun k => N + rOff k
  let m : ℕ → ℕ := finRunLen st₀
  let blk : ℕ → ℕ → ℕ := fun k b => wordBlockNat (wordMu^[k] (fun _ => b)) (2 ^ k)
  have hblk_comp : ∀ k : ℕ, blk k 0 + blk k 1 = 16 ^ (2 ^ k) - 1 := by
    intro k
    dsimp only [blk]
    have h1 : (fun _ : ℕ => 1) = wordComp (fun _ : ℕ => 0) := rfl
    rw [h1, ← wordComp_wordMu_iter k (fun _ => 0)]
    exact wordBlockNat_add_comp (isBinWord_wordMu_iter (fun _ => by omega) k) (2 ^ k)
  have hm_le_len : ∀ k : ℕ, m k ≤ finLen st₀ k := by
    intro k
    have hfit := finNext_fit (finWordAtDepth st₀ k)
    dsimp only [m, finRunLen, finLen, finWordAtDepth] at *
    omega
  have hblk_eq : ∀ (k j : ℕ), j < finLen st₀ k →
      wordBlockNat (wordShift (rOff k + j * 2 ^ k) u) (2 ^ k) =
        blk k ((finWordAtDepth st₀ k).w j) := by
    intro k j hj
    dsimp only [blk]
    apply wordBlockNat_congr
    intro r hr
    have hidx_lt : j * 2 ^ k + r < finLen st₀ k * 2 ^ k := by
      have h1 : j * 2 ^ k + r < (j + 1) * 2 ^ k := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left hr _
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right (2 ^ k) (Nat.succ_le_of_lt hj))
    have hsh0 : wordShift (rOff k + j * 2 ^ k) u r =
        wordShift (rOff k) st₀.w (j * 2 ^ k + r) := by
      simp only [st₀, wordShift, Nat.add_assoc]
    rw [hsh0, wordShift_finRelOffset_eq_wordMu_iter st₀ k _ hidx_lt]
    have hsh : (wordMu^[k] (finWordAtDepth st₀ k).w) (j * 2 ^ k + r) =
        wordShift (j * 2 ^ k) (wordMu^[k] (finWordAtDepth st₀ k).w) r := rfl
    rw [hsh, wordShift_pow_two_wordMu_iter]
    exact wordMu_iter_prefix_eq_of_zero k
      (wordShift j (finWordAtDepth st₀ k).w)
      (fun _ => (finWordAtDepth st₀ k).w j)
      (by simp [wordShift])
      r hr
  have hregroup_bound : ∀ k : ℕ, 5 ≤ m k → T ≤ (m k / 5) * 2 ^ k →
      M * (m k * 2 ^ k) < s k := by
    intro k hm5 ht_ge
    let d : ℕ := m k / 5
    have hd_pos : 1 ≤ d := by dsimp [d]; omega
    let L : ℕ := d * 2 ^ k
    have hL_pos : 1 ≤ L := le_trans (by dsimp [T]; omega) ht_ge
    have hfit5 : rOff k + 5 * L ≤ L₀ := by
      have h5d : 5 * d ≤ finLen st₀ k :=
        le_trans (by dsimp [d]; omega) (hm_le_len k)
      have h5L : 5 * L ≤ finLen st₀ k * 2 ^ k := by
        dsimp [L]
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right (2 ^ k) h5d
      exact le_trans (Nat.add_le_add_left h5L (rOff k)) (finRelOffset_add_len_le st₀ k)
    have hL_low : (10 * M) * L < s k := by
      by_contra hle
      push Not at hle
      let w5 : Fin 5 → ℕ := fun j => wordBlockNat (wordShift (rOff k + j.val * L) u) L
      have hw5_const : ∀ j : Fin 5, w5 j = w5 0 := by
        intro j
        dsimp only [w5]
        apply wordBlockNat_congr
        intro r hr
        let q_div : ℕ := r / 2 ^ k
        let r_mod : ℕ := r % 2 ^ k
        have hdiv_lt : q_div < d :=
          (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ k)).2 hr
        have hmod_lt : r_mod < 2 ^ k := Nat.mod_lt r (by positivity)
        have hr_eq : r = q_div * 2 ^ k + r_mod := by
          dsimp only [q_div, r_mod]
          have := Nat.div_add_mod r (2 ^ k)
          nlinarith
        have hjc_lt : j.val * d + q_div < m k := by
          have h1 : j.val * d + q_div < (j.val + 1) * d := by
            rw [Nat.add_mul, Nat.one_mul]
            omega
          have h2 : (j.val + 1) * d ≤ 5 * d := Nat.mul_le_mul_right d (by omega)
          have h3 : 5 * d ≤ m k := by dsimp only [d]; omega
          omega
        have hc_lt : q_div < m k := by
          have h3 : 5 * d ≤ m k := by dsimp only [d]; omega
          omega
        have heval : ∀ idx : ℕ, idx < m k →
            u (rOff k + idx * 2 ^ k + r_mod) =
              (wordMu^[k] (fun _ => (finWordAtDepth st₀ k).w 0)) r_mod := by
          intro idx hidx
          have hidx_len : idx < finLen st₀ k := lt_of_lt_of_le hidx (hm_le_len k)
          have hpos_lt : idx * 2 ^ k + r_mod < finLen st₀ k * 2 ^ k := by
            have h1 : idx * 2 ^ k + r_mod < (idx + 1) * 2 ^ k := by
              rw [Nat.add_mul, Nat.one_mul]
              exact Nat.add_lt_add_left hmod_lt _
            exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right (2 ^ k) (Nat.succ_le_of_lt hidx_len))
          rw [show rOff k + idx * 2 ^ k + r_mod = rOff k + (idx * 2 ^ k + r_mod) by omega]
          change wordShift (rOff k) st₀.w (idx * 2 ^ k + r_mod) = _
          rw [wordShift_finRelOffset_eq_wordMu_iter st₀ k _ hpos_lt]
          have hsh : (wordMu^[k] (finWordAtDepth st₀ k).w) (idx * 2 ^ k + r_mod) =
              wordShift (idx * 2 ^ k) (wordMu^[k] (finWordAtDepth st₀ k).w) r_mod := rfl
          rw [hsh, wordShift_pow_two_wordMu_iter]
          exact wordMu_iter_prefix_eq_of_zero k
            (wordShift idx (finWordAtDepth st₀ k).w)
            (fun _ => (finWordAtDepth st₀ k).w 0)
            (by simpa only [wordShift, Nat.add_zero] using
              finNext_const (finWordAtDepth st₀ k) idx hidx)
            r_mod hmod_lt
        have hpos_j : rOff k + j.val * L + r =
            rOff k + (j.val * d + q_div) * 2 ^ k + r_mod := by
          dsimp only [L]
          rw [hr_eq]
          ring
        have hpos_0 : rOff k + 0 * L + r =
            rOff k + q_div * 2 ^ k + r_mod := by
          rw [hr_eq]
          ring
        change u (rOff k + j.val * L + r) = u (rOff k + 0 * L + r)
        rw [hpos_j, hpos_0, heval _ hjc_lt, heval _ hc_lt]
      let U : ℕ := w5 0
      let V : ℕ := 16 ^ L - 1 - U
      have hU_le : U ≤ 16 ^ L - 1 :=
        wordBlockNat_le (isBinWord_shift hu_bin (rOff k + 0 * L)) L
      have hUV : U + V = 16 ^ L - 1 := by dsimp only [V]; omega
      have hw5_mem : ∀ j : Fin 5,
          wordBlockNat (wordShift (rOff k + j.val * L) u) L = U ∨
          wordBlockNat (wordShift (rOff k + j.val * L) u) L = V :=
        fun j => Or.inl (hw5_const j)
      exact five_blocks_complementary_contradiction_of_finite_orbit
        hQ1 hP1 hMP hpow2 hsmooth_q hfin hL_pos
        (le_trans ht_ge (nat_le_sixteen_pow L)) hfit5 hle hUV hw5_mem
    have hmk_lt : m k < 10 * d := by dsimp [d]; omega
    have hmul : M * (m k * 2 ^ k) < (10 * M) * L := by
      dsimp [L]
      calc
        M * (m k * 2 ^ k) = M * m k * 2 ^ k := by ring
        _ < M * (10 * d) * 2 ^ k := by
          apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
          exact Nat.mul_lt_mul_of_pos_left hmk_lt (by omega)
        _ = (10 * M) * (d * 2 ^ k) := by ring
    exact lt_trans hmul hL_low
  let B₀ : ℕ := 5 * T * 2 ^ T
  have hs_pre : ∀ k ≤ T, s k + B₀ ≤ 2 ^ k * (N + B₀) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [s, rOff, finRelOffset]
    | succ k ih =>
      intro hkT
      have hs_succ : s (k + 1) = s k + m k * 2 ^ k := by
        simp only [s, rOff, finRelOffset, m]
        omega
      have hstep : s (k + 1) + B₀ ≤ 2 * (s k + B₀) := by
        by_cases hmT : m k < 5 * T
        · have hpow : 2 ^ k ≤ 2 ^ T := Nat.pow_le_pow_right (by decide) (by omega)
          have hmk_le : m k * 2 ^ k ≤ B₀ := by
            dsimp [B₀]
            calc
              m k * 2 ^ k ≤ (5 * T) * 2 ^ k := Nat.mul_le_mul_right _ hmT.le
              _ ≤ (5 * T) * 2 ^ T := Nat.mul_le_mul_left _ hpow
          omega
        · push Not at hmT
          have hT_pos : 1 ≤ T := by dsimp [T]; omega
          have hd_ge : T ≤ m k / 5 := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
          have ht_ge : T ≤ (m k / 5) * 2 ^ k :=
            le_trans hd_ge (Nat.le_mul_of_pos_right _ (by positivity))
          have hlt := hregroup_bound k (by omega) ht_ge
          have h1 : 1 * (m k * 2 ^ k) ≤ M * (m k * 2 ^ k) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      calc
        s (k + 1) + B₀ ≤ 2 * (s k + B₀) := hstep
        _ ≤ 2 * (2 ^ k * (N + B₀)) := Nat.mul_le_mul_left 2 (ih (by omega))
        _ = 2 ^ (k + 1) * (N + B₀) := by rw [pow_succ]; ring
  have hsT_le : s T ≤ 2 ^ T * (N + B₀) := by
    have h := hs_pre T le_rfl
    omega
  have hsT_ge : N ≤ s T := Nat.le_add_right N _
  have hlow_active : ∀ k : ℕ, T ≤ k → 5 ≤ finLen st₀ k → (10 * M) * 2 ^ k < s k := by
    intro k hk hlen
    have h2k : T ≤ 2 ^ k := le_trans hk (Nat.le_of_lt Nat.lt_two_pow_self)
    have hfit5 : rOff k + 5 * 2 ^ k ≤ L₀ := by
      have h5k : 5 * 2 ^ k ≤ finLen st₀ k * 2 ^ k :=
        Nat.mul_le_mul_right (2 ^ k) hlen
      exact le_trans (Nat.add_le_add_left h5k (rOff k)) (finRelOffset_add_len_le st₀ k)
    by_contra hle
    push Not at hle
    have hw5_mem : ∀ j : Fin 5,
        wordBlockNat (wordShift (rOff k + j.val * 2 ^ k) u) (2 ^ k) = blk k 0 ∨
        wordBlockNat (wordShift (rOff k + j.val * 2 ^ k) u) (2 ^ k) = blk k 1 := by
      intro j
      rw [hblk_eq k j.val (lt_of_lt_of_le j.isLt hlen)]
      have hb := (finWordAtDepth st₀ k).bin j.val
      rcases (show (finWordAtDepth st₀ k).w j.val = 0 ∨
          (finWordAtDepth st₀ k).w j.val = 1 by omega) with h0 | h1
      · exact Or.inl (by rw [h0])
      · exact Or.inr (by rw [h1])
    exact five_blocks_complementary_contradiction_of_finite_orbit
      hQ1 hP1 hMP hpow2 hsmooth_q hfin (Nat.one_le_pow k 2 (by decide))
      (le_trans h2k (nat_le_sixteen_pow (2 ^ k))) hfit5 hle (hblk_comp k) hw5_mem
  have hcontr_active : ∀ k : ℕ, T ≤ k → 5 ≤ finLen st₀ k →
      M * s (k + 1) ≤ (M + 1) * s k := by
    intro k hk hlen
    have hsk_low := hlow_active k hk hlen
    have hstep_lt : M * (m k * 2 ^ k) < s k := by
      by_cases hm5 : m k < 5
      · have hmul : M * (m k * 2 ^ k) < (10 * M) * 2 ^ k := by
          calc
            M * (m k * 2 ^ k) = (M * m k) * 2 ^ k := by ring
            _ < (10 * M) * 2 ^ k := by
              apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
              nlinarith
        exact lt_trans hmul hsk_low
      · push Not at hm5
        have hd_pos : 1 ≤ m k / 5 := by omega
        have h2k : T ≤ 2 ^ k := le_trans hk (Nat.le_of_lt Nat.lt_two_pow_self)
        have ht_ge : T ≤ (m k / 5) * 2 ^ k :=
          le_trans h2k (by simpa using Nat.mul_le_mul_right (2 ^ k) hd_pos)
        exact hregroup_bound k hm5 ht_ge
    have hs_succ : s (k + 1) = s k + m k * 2 ^ k := by
      simp only [s, rOff, finRelOffset, m]
      omega
    rw [hs_succ, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    omega
  have hex_stop : ∃ n : ℕ, finLen st₀ (T + n) < 5 := by
    refine ⟨L₀ + 1, ?_⟩
    have hle := finRelOffset_add_len_le st₀ (T + (L₀ + 1))
    have hpow : L₀ < 2 ^ (T + (L₀ + 1)) := by
      have h1 : L₀ < L₀ + 1 := Nat.lt_succ_self L₀
      have h2 : L₀ + 1 < 2 ^ (L₀ + 1) := Nat.lt_two_pow_self
      have h3 : 2 ^ (L₀ + 1) ≤ 2 ^ (T + (L₀ + 1)) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
      omega
    have hzero : finLen st₀ (T + (L₀ + 1)) = 0 := by
      by_contra hnz
      have hpos : 1 ≤ finLen st₀ (T + (L₀ + 1)) := by omega
      have hmul : 2 ^ (T + (L₀ + 1)) ≤ finLen st₀ (T + (L₀ + 1)) * 2 ^ (T + (L₀ + 1)) :=
        by simpa using Nat.mul_le_mul_right (2 ^ (T + (L₀ + 1))) hpos
      change finRelOffset st₀ (T + (L₀ + 1)) +
        finLen st₀ (T + (L₀ + 1)) * 2 ^ (T + (L₀ + 1)) ≤ L₀ at hle
      omega
    omega
  let n₀ : ℕ := Nat.find hex_stop
  have hn₀_lt : finLen st₀ (T + n₀) < 5 := Nat.find_spec hex_stop
  have hn₀_active : ∀ j < n₀, 5 ≤ finLen st₀ (T + j) := by
    intro j hj
    by_contra hlt
    push Not at hlt
    exact Nat.find_min hex_stop hj hlt
  have hiter : ∀ j ≤ n₀, M ^ j * s (T + j) ≤ (M + 1) ^ j * s T := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hstep := hcontr_active (T + j) (Nat.le_add_right T j)
        (hn₀_active j (by omega))
      calc
        M ^ (j + 1) * s (T + (j + 1)) = M ^ j * (M * s (T + j + 1)) := by
          rw [show T + (j + 1) = T + j + 1 by omega, pow_succ]
          ring
        _ ≤ M ^ j * ((M + 1) * s (T + j)) := Nat.mul_le_mul_left _ hstep
        _ = (M + 1) * (M ^ j * s (T + j)) := by ring
        _ ≤ (M + 1) * ((M + 1) ^ j * s T) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = (M + 1) ^ (j + 1) * s T := by rw [pow_succ]; ring
  have hR_stop : R₀ ≤ s (T + n₀) + 10 * 2 ^ (T + n₀) := by
    have hlow : R₀ - N + 1 + 6 ≤
        finRelOffset st₀ (T + n₀) + (finLen st₀ (T + n₀) + 6) * 2 ^ (T + n₀) :=
      le_finRelOffset_add_len_add_six st₀ (T + n₀)
    have hlen10 : finLen st₀ (T + n₀) + 6 ≤ 10 := by omega
    have hmul := Nat.mul_le_mul_right (2 ^ (T + n₀)) hlen10
    dsimp only [s, rOff]
    omega
  refine ⟨s T, hsT_ge, hsT_le, ?_⟩
  rcases n₀ with _ | m₁
  · left
    simpa using hR_stop
  · right
    refine ⟨m₁, ?_, ?_⟩
    · have hm_active := hn₀_active m₁ (Nat.lt_succ_self m₁)
      have hlow_m := hlow_active (T + m₁) (Nat.le_add_right T m₁) hm_active
      have hiter_m := hiter m₁ (Nat.le_succ m₁)
      have hnat : (2 * M) ^ m₁ ≤ (M + 1) ^ m₁ * s T := by
        have h1 : (2 * M) ^ m₁ = M ^ m₁ * 2 ^ m₁ := by rw [mul_comm 2 M, mul_pow]
        have h2 : 1 * 2 ^ m₁ ≤ (10 * M * 2 ^ T) * 2 ^ m₁ :=
          Nat.mul_le_mul_right _ (by
            have : 1 ≤ 2 ^ T := Nat.one_le_two_pow
            nlinarith)
        have h3 : (10 * M * 2 ^ T) * 2 ^ m₁ = (10 * M) * 2 ^ (T + m₁) := by
          rw [pow_add]
          ring
        calc
          (2 * M) ^ m₁ = M ^ m₁ * (1 * 2 ^ m₁) := by rw [h1, Nat.one_mul]
          _ ≤ M ^ m₁ * ((10 * M) * 2 ^ (T + m₁)) := by
            rw [← h3]
            exact Nat.mul_le_mul_left _ h2
          _ ≤ M ^ m₁ * s (T + m₁) := Nat.mul_le_mul_left _ hlow_m.le
          _ ≤ (M + 1) ^ m₁ * s T := hiter_m
      have hcast : ((2 * (M : ℝ)) ^ m₁) ≤ (((M : ℝ) + 1) ^ m₁) * (s T : ℝ) := by
        exact_mod_cast hnat
      have hden_pos : (0 : ℝ) < ((M : ℝ) + 1) ^ m₁ := by positivity
      rw [div_pow]
      exact (div_le_iff₀ hden_pos).mpr (by linarith)
    · have hm_active := hn₀_active m₁ (Nat.lt_succ_self m₁)
      have hlow_m := hlow_active (T + m₁) (Nat.le_add_right T m₁) hm_active
      have hstep_m := hcontr_active (T + m₁) (Nat.le_add_right T m₁) hm_active
      have hs_next_le : s (T + (m₁ + 1)) ≤ 2 * s (T + m₁) := by
        rw [show T + (m₁ + 1) = T + m₁ + 1 by omega]
        have h1 : M * s (T + m₁ + 1) ≤ M * (2 * s (T + m₁)) := by nlinarith
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      have htail_le : 10 * 2 ^ (T + (m₁ + 1)) ≤ s (T + m₁) := by
        have h1 : 10 * 2 ^ (T + (m₁ + 1)) = 20 * 2 ^ (T + m₁) := by
          rw [show T + (m₁ + 1) = (T + m₁) + 1 by omega, pow_succ]
          ring
        have h2 : 20 ≤ 10 * M := by omega
        rw [h1]
        exact le_trans (Nat.mul_le_mul_right _ h2) hlow_m.le
      have hR_le_3 : R₀ ≤ 3 * s (T + m₁) := by
        calc
          R₀ ≤ s (T + (m₁ + 1)) + 10 * 2 ^ (T + (m₁ + 1)) := hR_stop
          _ ≤ 2 * s (T + m₁) + s (T + m₁) := Nat.add_le_add hs_next_le htail_le
          _ = 3 * s (T + m₁) := by ring
      have hiter_m := hiter m₁ (Nat.le_succ m₁)
      have hcast_iter : ((M : ℝ) ^ m₁) * (s (T + m₁) : ℝ) ≤
          (((M : ℝ) + 1) ^ m₁) * (s T : ℝ) := by exact_mod_cast hiter_m
      have hM_pow : (0 : ℝ) < (M : ℝ) ^ m₁ := by positivity
      have hs_real : (s (T + m₁) : ℝ) ≤ (((M : ℝ) + 1) / (M : ℝ)) ^ m₁ * (s T : ℝ) := by
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hM_pow]
        linarith
      have hR_real : (R₀ : ℝ) ≤ 3 * (s (T + m₁) : ℝ) := by exact_mod_cast hR_le_3
      nlinarith

/-- **Single-exponent conditional quadratic `[N, N ^ 2]` waiting-time theorem:**
for every irrational `x : ℝ` (with no `0 ≤ x` restriction) satisfying
`SmoothPartBoundAt 16 (1 / 150) x`, eventually every window `[N, N ^ 2]` contains a shift `n`
with `Int.fract (16 ^ n * x) ∈ Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)`. -/
theorem quadratic_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt
    (x : ℝ) (hx_irr : Irrational x) (hsmooth : SmoothPartBoundAt 16 (1 / 150) x) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ n ≤ N ^ 2 ∧
        Int.fract ((16 : ℝ) ^ n * x) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) := by
  obtain ⟨Q, hQ1, hsmooth_q_raw⟩ := hsmooth
  have hsmooth_q : ∀ q : ℕ, Q ≤ q → ∀ n : ℕ, 16 ^ n ∣ q → ∀ p : ℤ,
      (16 : ℝ) ^ n * (q : ℝ) ^ (-(2 + 1 / ((150 : ℕ) : ℝ))) < |x - (p : ℝ) / (q : ℝ)| := by
    intro q hQq n hdvd p
    simpa using hsmooth_q_raw q hQq n hdvd p
  let T : ℕ := Q + 1
  let B₀ : ℕ := 5 * T * 2 ^ T
  let A : ℕ := 12 * 2 ^ T
  let N₀ : ℕ := max (max 1 B₀) (27 * A ^ 4 + 1)
  refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left 1 B₀) (le_trans (le_max_left _ _) hN)
  have hNB₀ : B₀ ≤ N := le_trans (le_max_right 1 B₀) (le_trans (le_max_left _ _) hN)
  have hN_big : 27 * A ^ 4 + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNN2 : N ≤ N ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) N
  by_contra hnot
  have havoid : ∀ n : ℕ, N ≤ n → n ≤ N ^ 2 →
      Int.fract ((16 : ℝ) ^ n * x) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
    fun n hnlo hnhi hmem => hnot ⟨n, hnlo, hnhi, hmem⟩
  obtain ⟨s₀, _, hs₀_le, hcases⟩ :=
    avoid_window_bound_at_scale_five x hx_irr 6 Q 150
      (by decide) hQ1 (by decide) (by decide) (by norm_num) hsmooth_q
      N (N ^ 2) hNN2 havoid
  have hs₀_A : s₀ + 10 * 2 ^ T ≤ A * N := by
    dsimp [A]
    have h1 : s₀ ≤ 2 ^ T * (N + N) :=
      le_trans hs₀_le (Nat.mul_le_mul_left _ (Nat.add_le_add_left hNB₀ N))
    nlinarith [Nat.one_le_two_pow (n := T)]
  have hA_pos : 1 ≤ A := by
    dsimp [A]
    have := Nat.one_le_two_pow (n := T)
    omega
  rcases hcases with hlin | ⟨m₁, hm_pow, hR_m⟩
  · have h1 : N ^ 2 ≤ A * N := le_trans hlin hs₀_A
    have h2 : A * N < N ^ 2 := by
      have hAN : A < N := by
        have hA4 : A ≤ A ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) A
        nlinarith
      nlinarith
    omega
  · have hratio_cube : (((7 : ℝ) / 6) ^ m₁) ^ 3 ≤ (s₀ : ℝ) := by
      have hbase : ((7 : ℝ) / 6) ^ 3 ≤ (12 : ℝ) / 7 := by norm_num
      calc
        (((7 : ℝ) / 6) ^ m₁) ^ 3 = (((7 : ℝ) / 6) ^ 3) ^ m₁ := by
          rw [← pow_mul, mul_comm m₁ 3, pow_mul]
        _ ≤ ((12 : ℝ) / 7) ^ m₁ := pow_le_pow_left₀ (by positivity) hbase m₁
        _ ≤ (s₀ : ℝ) := by norm_num at hm_pow; exact hm_pow
    have hR_real : (N : ℝ) ^ 2 ≤ 3 * ((7 : ℝ) / 6) ^ m₁ * (s₀ : ℝ) := by
      norm_num at hR_m
      exact hR_m
    have hR_cube : ((N : ℝ) ^ 2) ^ 3 ≤ 27 * (s₀ : ℝ) ^ 4 := by
      have h1 : ((N : ℝ) ^ 2) ^ 3 ≤ (3 * ((7 : ℝ) / 6) ^ m₁ * (s₀ : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hR_real 3
      calc
        ((N : ℝ) ^ 2) ^ 3 ≤ 27 * (((7 : ℝ) / 6) ^ m₁) ^ 3 * (s₀ : ℝ) ^ 3 := by linarith
        _ ≤ 27 * (s₀ : ℝ) * (s₀ : ℝ) ^ 3 := by
          have hs3 : (0 : ℝ) ≤ (s₀ : ℝ) ^ 3 := by positivity
          nlinarith
        _ = 27 * (s₀ : ℝ) ^ 4 := by ring
    have hs₀_AN : s₀ ≤ A * N := by omega
    have hnat_pow : N ^ 6 ≤ 27 * (A * N) ^ 4 := by
      have hcast : ((N : ℝ) ^ 6) ≤ 27 * ((A * N : ℕ) : ℝ) ^ 4 := by
        have hs4 : (s₀ : ℝ) ^ 4 ≤ ((A * N : ℕ) : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hs₀_AN) 4
        calc
          (N : ℝ) ^ 6 = ((N : ℝ) ^ 2) ^ 3 := by ring
          _ ≤ 27 * (s₀ : ℝ) ^ 4 := hR_cube
          _ ≤ 27 * ((A * N : ℕ) : ℝ) ^ 4 := by linarith
      exact_mod_cast hcast
    have hgt : 27 * (A * N) ^ 4 < N ^ 6 := by
      have hN5_le : N ^ 5 ≤ N ^ 6 := Nat.pow_le_pow_right hN1 (by decide : 5 ≤ 6)
      have hlt5 : 27 * (A * N) ^ 4 < N ^ 5 := by
        calc
          27 * (A * N) ^ 4 = (27 * A ^ 4) * N ^ 4 := by ring
          _ < N * N ^ 4 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
          _ = N ^ 5 := by ring
      exact lt_of_lt_of_le hlt5 hN5_le
    omega

/-- **Single-exponent conditional cubic `[N, N ^ 3]` waiting-time corollary:**
for every irrational `x : ℝ` satisfying `SmoothPartBoundAt 16 (1 / 150) x`, eventually every
window `[N, N ^ 3]` contains a shift `n` with
`Int.fract (16 ^ n * x) ∈ Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)`. -/
theorem cubic_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt
    (x : ℝ) (hx_irr : Irrational x) (hsmooth : SmoothPartBoundAt 16 (1 / 150) x) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ n ≤ N ^ 3 ∧
        Int.fract ((16 : ℝ) ^ n * x) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) := by
  filter_upwards [
    quadratic_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt x hx_irr hsmooth,
    Filter.eventually_ge_atTop (1 : ℕ)] with N ⟨n, hlo, hhi, hmem⟩ hN1
  exact ⟨n, hlo, le_trans hhi (Nat.pow_le_pow_right hN1 (by decide : 2 ≤ 3)), hmem⟩

/-- Conditional quadratic `[N, N ^ 2]` waiting-time theorem for `Real.pi` at the critical
Thue–Morse endpoint under `SmoothPartBoundAt 16 (1 / 150) Real.pi`. -/
theorem pi_orbit_quadratic_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt
    (hsmooth : SmoothPartBoundAt 16 (1 / 150) Real.pi) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ n ≤ N ^ 2 ∧
        Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  quadratic_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt
    Real.pi irrational_pi hsmooth

/-- Conditional cubic `[N, N ^ 3]` waiting-time theorem for `Real.pi` at the critical
Thue–Morse endpoint under `SmoothPartBoundAt 16 (1 / 150) Real.pi`. -/
theorem pi_orbit_cubic_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt
    (hsmooth : SmoothPartBoundAt 16 (1 / 150) Real.pi) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ n ≤ N ^ 3 ∧
        Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  cubic_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt
    Real.pi irrational_pi hsmooth

/-- **All-exponent conditional polynomial `[N, ⌊N ^ (1 + ε)⌋₊]` waiting-time theorem:**
for every irrational `x : ℝ` satisfying `SmoothPartBound 16 x` and every `ε > 0`, eventually
every window `[N, ⌊N ^ (1 + ε)⌋₊]` contains a shift `n` with
`Int.fract (16 ^ n * x) ∈ Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)`. -/
theorem polynomial_waiting_floor_mem_Ioo_exact_thueMorse_of_smoothPartBound
    (x : ℝ) (hx_irr : Irrational x) (hsmooth : SmoothPartBound 16 x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ n ≤ Nat.floor ((N : ℝ) ^ (1 + ε)) ∧
        Int.fract ((16 : ℝ) ^ n * x) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) := by
  let α : ℝ := ((4 : ℝ) / 3) ^ (ε / 2)
  have hα_gt : 1 < α := Real.one_lt_rpow (by norm_num) (half_pos hε)
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα_gt
  let M : ℕ := max 2 (Nat.ceil (1 / (α - 1)))
  have hM2 : 2 ≤ M := le_max_left 2 _
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_ratio_α : ((M : ℝ) + 1) / (M : ℝ) ≤ α := by
    have hceil : 1 / (α - 1) ≤ (M : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 2 _)
    have hmul : 1 ≤ (M : ℝ) * (α - 1) := (div_le_iff₀ hα_sub).mp hceil
    apply (div_le_iff₀ hMR_pos).mpr
    linarith
  have h43_le : (4 : ℝ) / 3 ≤ (2 * (M : ℝ)) / ((M : ℝ) + 1) := by
    have hMR2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hM_ratio_rpow :
      ((M : ℝ) + 1) / (M : ℝ) ≤ ((2 * (M : ℝ)) / ((M : ℝ) + 1)) ^ (ε / 2) :=
    le_trans hM_ratio_α (Real.rpow_le_rpow (by norm_num) h43_le (half_pos hε).le)
  let K : ℕ := 10 * M + 3
  let P : ℕ := 2 * K + 1
  have hP1 : 1 ≤ P := by dsimp [P]; omega
  have hMP : 10 * M + 3 ≤ P := by dsimp [P, K]; omega
  have hpow2 : (2 : ℝ) ^ (P + 1) ≤ (16 : ℝ) ^ (P - (10 * M + 3)) := by
    have hsub : P - (10 * M + 3) = K + 1 := by dsimp [P, K]; omega
    have hadd : P + 1 = 2 * (K + 1) := by dsimp [P]; omega
    rw [hsub, hadd, pow_mul]
    norm_num
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : (4 : ℝ) ≤ 16) (K + 1)
  have hinvP_pos : (0 : ℝ) < 1 / (P : ℝ) := by positivity
  obtain ⟨Q, hQ1, hsmooth_q⟩ := hsmooth (1 / (P : ℝ)) hinvP_pos
  let T : ℕ := Q + 1
  let B₀ : ℕ := 5 * T * 2 ^ T
  let A : ℝ := (2 * 2 ^ T + 10 * 2 ^ T : ℝ)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let C₁ : ℝ := 3 * A ^ (1 + ε / 2) + 1
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  let N₀ : ℕ := max (max 1 B₀) (Nat.ceil (C₁ ^ (2 / ε)) + 1)
  refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left 1 B₀) (le_trans (le_max_left _ _) hN)
  have hNB₀ : B₀ ≤ N := le_trans (le_max_right 1 B₀) (le_trans (le_max_left _ _) hN)
  have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNR_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hNR1
  let R₀ : ℕ := Nat.floor ((N : ℝ) ^ (1 + ε))
  have hNR₀ : N ≤ R₀ := by
    apply Nat.le_floor
    calc
      (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (N : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith)
  by_contra hnot
  have havoid : ∀ n : ℕ, N ≤ n → n ≤ R₀ →
      Int.fract ((16 : ℝ) ^ n * x) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
    fun n hnlo hnhi hmem => hnot ⟨n, hnlo, hnhi, hmem⟩
  obtain ⟨s₀, hs₀_ge, hs₀_le, hcases⟩ :=
    avoid_window_bound_at_scale_five x hx_irr M Q P hM2 hQ1 hP1 hMP hpow2 hsmooth_q
      N R₀ hNR₀ havoid
  have hs₀_pos : (0 : ℝ) < (s₀ : ℝ) :=
    lt_of_lt_of_le hNR_pos (by exact_mod_cast hs₀_ge)
  have hs₀_A : (s₀ : ℝ) + 10 * (2 : ℝ) ^ T ≤ A * (N : ℝ) := by
    have hnat : s₀ ≤ 2 * 2 ^ T * N := by
      calc
        s₀ ≤ 2 ^ T * (N + B₀) := hs₀_le
        _ ≤ 2 ^ T * (N + N) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hNB₀ N)
        _ = 2 * 2 ^ T * N := by ring
    have hcast : (s₀ : ℝ) ≤ 2 * (2 : ℝ) ^ T * (N : ℝ) := by exact_mod_cast hnat
    dsimp [A]
    nlinarith
  have hR₀_upper : (R₀ : ℝ) ≤ 3 * (A * (N : ℝ)) ^ (1 + ε / 2) := by
    have hAN_ge1 : (1 : ℝ) ≤ A * (N : ℝ) := by
      have : (1 : ℝ) ≤ A := by
        dsimp [A]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ T := by exact_mod_cast (Nat.one_le_two_pow (n := T))
        linarith
      nlinarith
    rcases hcases with hlin | ⟨m₁, hm_pow, hR_m⟩
    · have hlinR : (R₀ : ℝ) ≤ A * (N : ℝ) :=
        le_trans (by exact_mod_cast hlin) hs₀_A
      have hrpow_ge : A * (N : ℝ) ≤ (A * (N : ℝ)) ^ (1 + ε / 2) := by
        calc
          A * (N : ℝ) = (A * (N : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (A * (N : ℝ)) ^ (1 + ε / 2) :=
            Real.rpow_le_rpow_of_exponent_le hAN_ge1 (by linarith)
      linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ A * (N : ℝ)) (1 + ε / 2)]
    · let base : ℝ := (2 * (M : ℝ)) / ((M : ℝ) + 1)
      have hbase_pos : 0 < base := by dsimp [base]; positivity
      have hm_rpow : (((M : ℝ) + 1) / (M : ℝ)) ^ m₁ ≤ (s₀ : ℝ) ^ (ε / 2) := by
        calc
          (((M : ℝ) + 1) / (M : ℝ)) ^ m₁ ≤ (base ^ (ε / 2)) ^ m₁ :=
            pow_le_pow_left₀ (by positivity) hM_ratio_rpow m₁
          _ = (base ^ m₁) ^ (ε / 2) := by
            rw [← Real.rpow_natCast (base ^ (ε / 2)) m₁,
              ← Real.rpow_mul hbase_pos.le, mul_comm,
              Real.rpow_mul hbase_pos.le, Real.rpow_natCast]
          _ ≤ (s₀ : ℝ) ^ (ε / 2) :=
            Real.rpow_le_rpow (by positivity) hm_pow (half_pos hε).le
      have hs₀_le_AN : (s₀ : ℝ) ≤ A * (N : ℝ) := by
        have : (0 : ℝ) ≤ 10 * (2 : ℝ) ^ T := by positivity
        linarith
      calc
        (R₀ : ℝ) ≤ 3 * (((M : ℝ) + 1) / (M : ℝ)) ^ m₁ * (s₀ : ℝ) := hR_m
        _ ≤ 3 * (s₀ : ℝ) ^ (ε / 2) * (s₀ : ℝ) := by nlinarith
        _ = 3 * (s₀ : ℝ) ^ (1 + ε / 2) := by
          rw [mul_assoc, show 1 + ε / 2 = ε / 2 + 1 by ring,
            Real.rpow_add hs₀_pos, Real.rpow_one]
        _ ≤ 3 * (A * (N : ℝ)) ^ (1 + ε / 2) := by gcongr
  have hAN_split : (A * (N : ℝ)) ^ (1 + ε / 2) = A ^ (1 + ε / 2) * (N : ℝ) ^ (1 + ε / 2) :=
    Real.mul_rpow hA_pos.le hNR_pos.le
  have hN_rpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 + ε / 2) :=
    Real.one_le_rpow hNR1 (by linarith)
  have hfloor_gt : (N : ℝ) ^ (1 + ε) < (R₀ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hlt_C₁ : (N : ℝ) ^ (1 + ε) < C₁ * (N : ℝ) ^ (1 + ε / 2) := by
    dsimp [C₁]
    rw [hAN_split] at hR₀_upper
    nlinarith
  have hC₁_lt_N : C₁ < (N : ℝ) ^ (ε / 2) := by
    have hN_gt : C₁ ^ (2 / ε) < (N : ℝ) := by
      have h1 : Nat.ceil (C₁ ^ (2 / ε)) + 1 ≤ N :=
        le_trans (le_max_right _ _) hN
      have h2 : C₁ ^ (2 / ε) ≤ (Nat.ceil (C₁ ^ (2 / ε)) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (C₁ ^ (2 / ε)) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
      linarith
    calc
      C₁ = (C₁ ^ (2 / ε)) ^ (ε / 2) := by
        rw [← Real.rpow_mul hC₁_pos.le,
          show (2 / ε) * (ε / 2) = 1 by field_simp, Real.rpow_one]
      _ < (N : ℝ) ^ (ε / 2) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hC₁_pos.le _) hN_gt (half_pos hε)
  have hprod_gt : C₁ * (N : ℝ) ^ (1 + ε / 2) < (N : ℝ) ^ (1 + ε) := by
    have hmul := mul_lt_mul_of_pos_right hC₁_lt_N (Real.rpow_pos_of_pos hNR_pos (1 + ε / 2))
    rwa [← Real.rpow_add hNR_pos, show ε / 2 + (1 + ε / 2) = 1 + ε by ring] at hmul
  linarith

/-- Real-exponent form of `polynomial_waiting_floor_mem_Ioo_exact_thueMorse_of_smoothPartBound`:
under `SmoothPartBound 16 x`, for every `ε > 0`, eventually every window `[N, N ^ (1 + ε)]`
contains a shift `n` with
`Int.fract (16 ^ n * x) ∈ Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)`. -/
theorem polynomial_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBound
    (x : ℝ) (hx_irr : Irrational x) (hsmooth : SmoothPartBound 16 x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ (n : ℝ) ≤ (N : ℝ) ^ (1 + ε) ∧
        Int.fract ((16 : ℝ) ^ n * x) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) := by
  filter_upwards [
    polynomial_waiting_floor_mem_Ioo_exact_thueMorse_of_smoothPartBound
      x hx_irr hsmooth hε] with N ⟨n, hlo, hhi, hmem⟩
  refine ⟨n, hlo, ?_, hmem⟩
  exact (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity))

/-- Conditional polynomial `[N, ⌊N ^ (1 + ε)⌋₊]` waiting-time theorem for `Real.pi` at the
critical Thue–Morse endpoint under `SmoothPartBound 16 Real.pi`. -/
theorem pi_orbit_polynomial_waiting_floor_mem_Ioo_exact_thueMorse_of_smoothPartBound
    (hsmooth : SmoothPartBound 16 Real.pi) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ n ≤ Nat.floor ((N : ℝ) ^ (1 + ε)) ∧
        Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  polynomial_waiting_floor_mem_Ioo_exact_thueMorse_of_smoothPartBound
    Real.pi irrational_pi hsmooth hε

/-- Conditional real-exponent polynomial `[N, N ^ (1 + ε)]` waiting-time theorem for `Real.pi`
at the critical Thue–Morse endpoint under `SmoothPartBound 16 Real.pi`. -/
theorem pi_orbit_polynomial_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBound
    (hsmooth : SmoothPartBound 16 Real.pi) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ (n : ℝ) ≤ (N : ℝ) ^ (1 + ε) ∧
        Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  polynomial_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBound
    Real.pi irrational_pi hsmooth hε

/-- Unconditional sharpness across `Ω_TM`: for every `w ∈ Ω_TM` and every degree `d : ℕ`,
`tmHexVal w` violates eventual `[N, N ^ d]` waiting-time visitation of
`Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)`. -/
theorem tmHexVal_not_eventually_pow_waiting {w : ℕ → ℕ} (hw : isInTMSubshift w) (d : ℕ) :
    ¬ ∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ n ≤ N ^ d ∧
        Int.fract ((16 : ℝ) ^ n * tmHexVal w) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) := by
  intro hev
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨n, _, _, hmem⟩ := hN₀ N₀ le_rfl
  exact tmHexVal_orbit_not_mem_Ioo hw n hmem

/-- Every `tmHexVal w` (`w ∈ Ω_TM`) violates `SmoothPartBound 16`. -/
theorem not_smoothPartBound_tmHexVal {w : ℕ → ℕ} (hw : isInTMSubshift w) :
    ¬ SmoothPartBound 16 (tmHexVal w) :=
  fun h => not_smoothPartBoundAt_tmHexVal hw (h (1 / 150) (by norm_num))

end PiDisjunctivity
