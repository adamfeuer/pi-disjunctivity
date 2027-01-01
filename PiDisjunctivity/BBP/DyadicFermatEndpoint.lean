/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.Definitions
public import PiDisjunctivity.BBP.ThueMorseEndpoint

import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Tactic

/-!
# Pure `+1` dyadic-Fermat critical Thue–Morse endpoint & `{2, 3}` strict-weakening separation

This module strengthens `PiDisjunctivity/BBP/ThueMorseEndpoint.lean` by factoring the conditional
exact critical Thue–Morse visitation theorem through written denominators of the pure `+1`
dyadic-Fermat shape `q = 16 ^ a * (16 ^ m + 1)` (`1 ≤ m`), and proves unconditionally that this
restricted premise is **strictly weaker** than `SmoothPartBoundAt 16 (1 / 150)` on irrational
2-automatic reals:

1. **Pure `+1` dyadic-Fermat written-denominator premise (`DyadicFermatPlusBoundAt`):**
   `DyadicFermatPlusBoundAt b ε x` restricts `SmoothPartBoundAt b ε x` to written denominators
   `q = b ^ a * (b ^ m + 1)` (`1 ≤ m`), with immediate implication
   `DyadicFermatPlusBoundAt.of_smoothPartBoundAt`.
2. **Elimination of `-1` Mersenne denominators via half-block `μ`-decomposition:**
   At every desubstitution depth `k = k' + 1 ≥ 1`, each aligned length-`2 ^ (k' + 1)` block splits
   into two complementary half-blocks `(A, B' - 1 - A)` of length `2 ^ k'` (`B' = 16 ^ (2 ^ k')`).
   Consequently, any repeated adjacent block `v_{j+1} = v_j` yields an alternating complementary
   half-block triple `(A, B' - 1 - A, A)` handled by `q = 16 ^ a' * (16 ^ (2 ^ k') + 1)`, while long
   constant prefixes `m_k ≥ 5` group into three super-blocks of odd half-block count
   `2 * (m_k / 5) - 1` handled by `q = 16 ^ (s_k) * (16 ^ L + 1)`. This yields a `C = 20`
   contraction `2 * s_{k+1} ≤ 3 * s_k` using **only** `+1` dyadic-Fermat denominators
   (`irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_dyadicFermatPlusBoundAt`,
   `pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_dyadicFermatPlusBoundAt`,
   `not_dyadicFermatPlusBoundAt_tmHexVal`, `not_dyadicFermatPlusBoundAt_thueMorseHexConst`).
3. **Unconditional `{2, 3}` Thue–Morse strict-weakening separation (`thueMorseTwoThreeConst`):**
   For `thueMorseTwoThreeConst = 2 / 15 + thueMorseHexConst / 15` (whose post-radix base-16 digits
   are `2 + thueMorseBit n ∈ {2, 3}`, hence non-disjunctive), multiplying by any
   `q = 16 ^ a * (16 ^ m + 1)` (`1 ≤ m`) splits off an exact integer plus a fractional remainder in
   `[4 / 15, 2 / 5]`, establishing `DyadicFermatPlusBoundAt 16 ε thueMorseTwoThreeConst` for all
   `0 ≤ ε` (with threshold `Q = 1`), whereas multiplying `16 ^ (2 * 2 ^ k) * (16 ^ (2 ^ k) + 1)` by
   the odd factor `15` clears `/ 15` and refutes `SmoothPartBoundAt 16 (1 / 150)`
   (`not_smoothPartBoundAt_thueMorseTwoThreeConst`,
   `exists_irrational_dyadicFermatPlusBoundAt_not_smoothPartBoundAt`).

`DyadicFermatPlusBoundAt 16 (1 / 150) Real.pi`, `SmoothPartBoundAt 16 (1 / 150) Real.pi`, universal
visitation `V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain open inside this Mathlib-only
core.
-/

public section

namespace PiDisjunctivity

/-- Single-exponent `+1` dyadic-Fermat written-denominator Diophantine lower bound at base `b`
and exponent `ε`: for all sufficiently large `q : ℕ` of the exact form `q = b ^ a * (b ^ m + 1)`
with `1 ≤ m`, and all `p : ℤ`,
`(b : ℝ) ^ a * (q : ℝ) ^ (-(2 + ε)) < |x - (p : ℝ) / (q : ℝ)|`. -/
@[expose] def DyadicFermatPlusBoundAt (b : ℕ) (ε : ℝ) (x : ℝ) : Prop :=
  ∃ Q : ℕ, 1 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ a m : ℕ, 1 ≤ m → q = b ^ a * (b ^ m + 1) → ∀ p : ℤ,
    (b : ℝ) ^ a * (q : ℝ) ^ (-(2 + ε)) < |x - (p : ℝ) / (q : ℝ)|

/-- Every real satisfying `SmoothPartBoundAt b ε x` automatically satisfies the restricted `+1`
dyadic-Fermat premise `DyadicFermatPlusBoundAt b ε x`. -/
theorem DyadicFermatPlusBoundAt.of_smoothPartBoundAt {b : ℕ} {ε x : ℝ}
    (h : SmoothPartBoundAt b ε x) : DyadicFermatPlusBoundAt b ε x := by
  rcases h with ⟨Q, hQ1, hsmooth⟩
  exact ⟨Q, hQ1, fun q hQq a m _ hq p => hsmooth q hQq a ⟨b ^ m + 1, hq⟩ p⟩

/-- The 2-automatic `{2, 3}`-hexadecimal Thue–Morse constant
`2 / 15 + thueMorseHexConst / 15`, whose post-radix base-16 digits are
`2 + thueMorseBit n ∈ {2, 3}`. -/
@[expose] noncomputable def thueMorseTwoThreeConst : ℝ :=
  (2 : ℝ) / 15 + thueMorseHexConst / 15

/-! ## Part 1: Internal binary-word valuation and `{0, F}` block sums -/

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

private lemma tmHexVal_eq_blockNat_div_add {w : ℕ → ℕ} (hw : IsBinWord w) (t : ℕ) :
    tmHexVal w =
      (wordBlockNat w t : ℝ) / (16 : ℝ) ^ t +
        tmHexVal (wordShift t w) / (16 : ℝ) ^ t := by
  rw [tmHexVal_split hw t, sum_wordHexTerm_eq_wordBlockNat_div]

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
  have hgap : (1 : ℝ) / (16 : ℝ) ^ (m + 1) < (15 : ℝ) / (16 : ℝ) ^ (m + 1) :=
    div_lt_div_of_pos_right (by norm_num) (by positivity)
  linarith

private lemma tmHexVal_le_iff_wordLexLe {u v : ℕ → ℕ} (hu : IsBinWord u) (hv : IsBinWord v) :
    tmHexVal u ≤ tmHexVal v ↔ wordLexLe u v := by
  constructor
  · intro hle
    by_cases hall : ∀ j : ℕ, u j = v j
    · exact Or.inl hall
    · right
      push Not at hall
      let m : ℕ := Nat.find hall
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

/-! ## Part 2: Parity-adjusted constant-prefix `μ`-desubstitution -/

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

private lemma no_triple_after_transition {w : ℕ → ℕ} (hw : IsBinWord w)
    (hlex : SatisfiesTMLexBound w) (m₀ : ℕ) (htrans : w (m₀ + 1) ≠ w m₀) :
    ∀ d : ℕ, ¬ (w (m₀ + 1 + d) = w (m₀ + 1 + d + 1) ∧
      w (m₀ + 1 + d + 1) = w (m₀ + 1 + d + 2)) := by
  have hno0111 : ∀ q : ℕ, w q = 0 → w (q + 1) = 1 → w (q + 2) = 1 → w (q + 3) = 0 := by
    intro q h0 h1 h2
    have h3 := not_zero_one_one_one_of_lexLe (isBinWord_shift hw q) ((hlex q).1 h0)
      (by simpa [wordShift] using h0)
      (by simpa [wordShift] using h1)
      (by simpa [wordShift] using h2)
    simpa [wordShift] using h3
  have hno1000 : ∀ q : ℕ, w q = 1 → w (q + 1) = 0 → w (q + 2) = 0 → w (q + 3) = 1 := by
    intro q h0 h1 h2
    have hc := satisfiesTMLexBound_comp hw hlex q
    have hc0 : wordComp w q = 0 := by unfold wordComp; omega
    have h3 := not_zero_one_one_one_of_lexLe (isBinWord_shift (isBinWord_comp w) q) (hc.1 hc0)
      (by simpa [wordShift] using hc0)
      (by simp [wordShift, wordComp, h1])
      (by simp [wordShift, wordComp, h2])
    unfold wordShift wordComp at h3
    have := hw (q + 3)
    omega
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

private lemma desubst_const_prefix_of_aperiodic_tmLex {w : ℕ → ℕ} (hw : IsBinWord w)
    (hap : IsAperiodicWord w) (hlex : SatisfiesTMLexBound w) :
    ∃ (m : ℕ) (v : ℕ → ℕ),
      (∀ i < m, w i = w 0) ∧
        IsBinWord v ∧
        wordShift m w = wordMu v ∧
        IsAperiodicWord v ∧
        SatisfiesTMLexBound v := by
  classical
  have hex_trans : ∃ m : ℕ, w (m + 1) ≠ w m := by
    by_contra hconst
    push Not at hconst
    exact hap ⟨0, 1, by decide, fun j _ => hconst j⟩
  let m₀ : ℕ := Nat.find hex_trans
  have htrans : w (m₀ + 1) ≠ w m₀ := Nat.find_spec hex_trans
  have hconst_m₀ : ∀ i ≤ m₀, w i = w 0 := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have hlt : i < m₀ := by omega
      have heq : w (i + 1) = w i := by
        by_contra hne
        exact Nat.find_min hex_trans hlt hne
      exact heq.trans (ih (by omega))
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
  let p₀ : ℕ := Nat.find hex_doub
  obtain ⟨hp₀, hdoub₀⟩ := Nat.find_spec hex_doub
  have halt_before : ∀ q : ℕ, m₀ ≤ q → q < p₀ → w q ≠ w (q + 1) := by
    intro q hmq hqp
    rcases eq_or_lt_of_le hmq with rfl | hgt
    · exact htrans.symm
    · intro heq
      exact Nat.find_min hex_doub hqp ⟨hgt, heq⟩
  have hex_align : ∃ m : ℕ, (∀ i < m, w i = w 0) ∧
      ∀ j : ℕ, w (m + 2 * j) ≠ w (m + 2 * j + 1) := by
    rcases Nat.even_or_odd' ((p₀ + 1) - m₀) with ⟨r, hr | hr⟩
    · refine ⟨m₀, fun i hi => hconst_m₀ i (by omega), fun j => ?_⟩
      by_cases hj : j < r
      · exact halt_before (m₀ + 2 * j) (by omega) (by omega)
      · have hopp :=
          aligned_pairs_opposite_after_doublet hw hlex m₀ htrans (j - r) p₀ hp₀ hdoub₀
        rwa [show p₀ + 1 + 2 * (j - r) = m₀ + 2 * j by omega] at hopp
    · refine ⟨m₀ + 1, fun i hi => hconst_m₀ i (by omega), fun j => ?_⟩
      by_cases hj : j < r
      · exact halt_before (m₀ + 1 + 2 * j) (by omega) (by omega)
      · have hopp :=
          aligned_pairs_opposite_after_doublet hw hlex m₀ htrans (j - r) p₀ hp₀ hdoub₀
        rwa [show p₀ + 1 + 2 * (j - r) = m₀ + 1 + 2 * j by omega] at hopp
  obtain ⟨m, hconst, hopp⟩ := hex_align
  let v : ℕ → ℕ := fun j => w (m + 2 * j)
  have hv_bin : IsBinWord v := fun j => hw (m + 2 * j)
  have hmu : wordShift m w = wordMu v := by
    funext idx
    rcases Nat.even_or_odd' idx with ⟨j, rfl | rfl⟩
    · rw [wordMu_two_mul]
      rfl
    · rw [wordMu_two_mul_add_one]
      have hne := hopp j
      have h1 := hw (m + 2 * j)
      have h2 := hw (m + (2 * j + 1))
      dsimp only [wordShift, v] at h1 h2 ⊢
      rw [show m + (2 * j + 1) = m + 2 * j + 1 by omega] at h2 ⊢
      omega
  have hv_ap : IsAperiodicWord v := by
    rintro ⟨K, P, hP0, hv_per⟩
    refine hap ⟨m + 2 * K, 2 * P, by omega, ?_⟩
    intro idx hidx
    have h1 : idx = m + (idx - m) := by omega
    have h2 : idx + 2 * P = m + ((idx - m) + 2 * P) := by omega
    have heq_mu : wordShift m w ((idx - m) + 2 * P) = wordShift m w (idx - m) := by
      rw [hmu]
      rcases Nat.even_or_odd' (idx - m) with ⟨q, hq | hq⟩
      · rw [hq, show 2 * q + 2 * P = 2 * (q + P) by omega, wordMu_two_mul, wordMu_two_mul]
        exact hv_per q (by omega)
      · rw [hq, show 2 * q + 1 + 2 * P = 2 * (q + P) + 1 by omega,
          wordMu_two_mul_add_one, wordMu_two_mul_add_one, hv_per q (by omega)]
    unfold wordShift at heq_mu
    rwa [← h1, ← h2] at heq_mu
  have hv_lex : SatisfiesTMLexBound v := by
    intro k
    have hsh_k : wordMu (wordShift k v) = wordShift (m + 2 * k) w := by
      rw [← wordShift_two_mul_wordMu k v, ← hmu]
      funext j
      unfold wordShift
      congr 1
      omega
    obtain ⟨hk0, hk1⟩ := hlex (m + 2 * k)
    constructor
    · intro hvk0
      have hle_mu := hk0 hvk0
      rw [← hsh_k, ← wordMu_thueMorseBit] at hle_mu
      exact wordLexLe_wordMu_iff.mp hle_mu
    · intro hvk1
      have hle_mu := hk1 hvk1
      rw [← hsh_k, wordComp_wordMu, ← wordMu_thueMorseBit] at hle_mu
      exact wordLexLe_wordMu_iff.mp hle_mu
  exact ⟨m, v, hconst, hv_bin, hmu, hv_ap, hv_lex⟩

/-! ## Part 3: Orbit-to-word extraction for arbitrary real irrationals -/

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
      ∀ k : ℕ, Int.fract ((16 : ℝ) ^ (N₀ + k) * x) = tmHexVal (wordShift k u) := by
  have htm_lt : thueMorseHexConst < 1 / 16 := by
    have hb := thueMorseHexConst_rational_brackets
    linarith
  let y : ℕ → ℝ := fun k => Int.fract ((16 : ℝ) ^ (N₀ + k) * x)
  have hy_step : ∀ k : ℕ, y (k + 1) = Int.fract (16 * y k) := by
    intro k
    dsimp only [y]
    rw [show N₀ + (k + 1) = (N₀ + k) + 1 by omega, fract_pow_succ_mul]
  have hy_not_int_16 : ∀ k : ℕ, ∀ z : ℤ, 16 * y k ≠ (z : ℝ) := by
    intro k z hz
    have hpow_ne : ((16 : ℝ) ^ (N₀ + k + 1)) ≠ 0 := by positivity
    apply hx
    refine ⟨((16 * ⌊(16 : ℝ) ^ (N₀ + k) * x⌋ + z : ℤ) : ℚ) / (16 : ℚ) ^ (N₀ + k + 1), ?_⟩
    push_cast
    apply (div_eq_iff hpow_ne).mpr
    have hfl := Int.floor_add_fract ((16 : ℝ) ^ (N₀ + k) * x)
    dsimp only [y] at hz
    rw [pow_succ']
    linarith
  have hy_dichot : ∀ k : ℕ,
      (0 < y k ∧ y k ≤ thueMorseHexConst) ∨ (1 - thueMorseHexConst ≤ y k ∧ y k < 1) := by
    intro k
    have hout := havoid k
    dsimp only [y] at hout ⊢
    have h0 : 0 < Int.fract ((16 : ℝ) ^ (N₀ + k) * x) := by
      rcases eq_or_lt_of_le (Int.fract_nonneg ((16 : ℝ) ^ (N₀ + k) * x)) with heq | hlt
      · exfalso
        apply hy_not_int_16 k 0
        dsimp only [y]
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
    dsimp only [u]
    split_ifs <;> omega
  have hu_sides : ∀ k : ℕ,
      (u k = 0 → y k ∈ Set.Ioc 0 thueMorseHexConst) ∧
        (u k = 1 → y k ∈ Set.Ico (1 - thueMorseHexConst) 1) := by
    intro k
    rcases hy_dichot k with ⟨hpos, hlo⟩ | ⟨hhi, hlt1⟩
    · have hlt16 : y k < 1 / 16 := lt_of_le_of_lt hlo htm_lt
      have huk : u k = 0 := by simp only [u, hlt16, ↓reduceIte]
      exact ⟨fun _ => ⟨hpos, hlo⟩, fun h1 => by omega⟩
    · have hgt16 : ¬ y k < 1 / 16 := by linarith
      have huk : u k = 1 := by simp only [u, hgt16, ↓reduceIte]
      exact ⟨fun h0 => by omega, fun _ => ⟨hhi, hlt1⟩⟩
  have hy_rec : ∀ k : ℕ, y k = wordHexTerm u k * (16 : ℝ) ^ k + y (k + 1) / 16 := by
    intro k
    rcases hy_dichot k with ⟨hpos, hlo⟩ | ⟨hhi, hlt1⟩
    · have hlt16 : y k < 1 / 16 := lt_of_le_of_lt hlo htm_lt
      have huk : u k = 0 := by simp only [u, hlt16, ↓reduceIte]
      have h16y : y (k + 1) = 16 * y k := by
        rw [hy_step k]
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      unfold wordHexTerm
      rw [huk, h16y]
      simp
    · have hgt16 : ¬ y k < 1 / 16 := by linarith
      have huk : u k = 1 := by simp only [u, hgt16, ↓reduceIte]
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
    dsimp only [y] at hy_same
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
    constructor
    · intro h0
      rw [← tmHexVal_le_iff_wordLexLe (isBinWord_shift hu_bin k) isBinWord_thueMorseBit,
        tmHexVal_thueMorseBit, ← hy_eq_val k]
      exact ((hu_sides k).1 h0).2
    · intro h1
      rw [← tmHexVal_le_iff_wordLexLe (isBinWord_comp _) isBinWord_thueMorseBit,
        tmHexVal_thueMorseBit, tmHexVal_comp (isBinWord_shift hu_bin k), ← hy_eq_val k]
      have hhi := ((hu_sides k).2 h1).1
      linarith
  exact ⟨u, hu_bin, hu_ap, hu_lex, hy_eq_val⟩


private lemma smoothPartBoundAt_150_contradiction {x : ℝ} {Q q a t h : ℕ} {p : ℤ}
    (hQ1 : 1 ≤ Q) (hQq : Q ≤ q)
    (hsmooth_q : (16 : ℝ) ^ a * (q : ℝ) ^ (-(2 + (1 : ℝ) / 150)) < |x - (p : ℝ) / (q : ℝ)|)
    (ht : 1 ≤ t) (hah : a + h * t ≤ 63 * t)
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
  have habs_div : |x - (p : ℝ) / (q : ℝ)| = |(q : ℝ) * x - (p : ℝ)| / (q : ℝ) := by
    rw [show x - (p : ℝ) / (q : ℝ) = ((q : ℝ) * x - (p : ℝ)) / (q : ℝ) by field_simp,
      abs_div, abs_of_pos hq_pos]
  have hlt1 : (16 : ℝ) ^ a * (q : ℝ) ^ (-(2 + (1 : ℝ) / 150)) <
      1 / ((q : ℝ) * B ^ (h + 1)) := by
    have hdiv_le : |(q : ℝ) * x - (p : ℝ)| / (q : ℝ) ≤ 1 / ((q : ℝ) * B ^ (h + 1)) := by
      calc
        |(q : ℝ) * x - (p : ℝ)| / (q : ℝ) ≤ (1 / B ^ (h + 1)) / (q : ℝ) :=
          div_le_div_of_nonneg_right happrox hq_pos.le
        _ = 1 / ((q : ℝ) * B ^ (h + 1)) := by rw [div_div, mul_comm]
    exact lt_of_lt_of_le (by rwa [← habs_div]) hdiv_le
  have hrpow_pos : 0 < (q : ℝ) ^ (2 + (1 : ℝ) / 150) := Real.rpow_pos_of_pos hq_pos _
  have hmul1 : (16 : ℝ) ^ a * (q : ℝ) * B ^ (h + 1) < (q : ℝ) ^ (2 + (1 : ℝ) / 150) := by
    rw [Real.rpow_neg hq_pos.le] at hlt1
    have hden_pos : 0 < (q : ℝ) * B ^ (h + 1) := by positivity
    have hstep := (mul_lt_mul_iff_left₀ hrpow_pos).mpr hlt1
    have hstep2 := (mul_lt_mul_iff_left₀ hden_pos).mpr hstep
    have hcancel : (q : ℝ) ^ (2 + (1 : ℝ) / 150) * ((q : ℝ) ^ (2 + (1 : ℝ) / 150))⁻¹ = 1 :=
      mul_inv_cancel₀ hrpow_pos.ne'
    have hcancel2 : (q : ℝ) * B ^ (h + 1) * (1 / ((q : ℝ) * B ^ (h + 1))) = 1 := by
      field_simp
    have hlhs : (q : ℝ) * B ^ (h + 1) * ((q : ℝ) ^ (2 + (1 : ℝ) / 150) *
        ((16 : ℝ) ^ a * ((q : ℝ) ^ (2 + (1 : ℝ) / 150))⁻¹)) =
        (16 : ℝ) ^ a * (q : ℝ) * B ^ (h + 1) := by
      calc
        (q : ℝ) * B ^ (h + 1) * ((q : ℝ) ^ (2 + (1 : ℝ) / 150) *
            ((16 : ℝ) ^ a * ((q : ℝ) ^ (2 + (1 : ℝ) / 150))⁻¹))
            = (16 : ℝ) ^ a * (q : ℝ) * B ^ (h + 1) *
              ((q : ℝ) ^ (2 + (1 : ℝ) / 150) * ((q : ℝ) ^ (2 + (1 : ℝ) / 150))⁻¹) := by ring
        _ = (16 : ℝ) ^ a * (q : ℝ) * B ^ (h + 1) := by rw [hcancel, mul_one]
    have hrhs : (q : ℝ) * B ^ (h + 1) *
        ((q : ℝ) ^ (2 + (1 : ℝ) / 150) * (1 / ((q : ℝ) * B ^ (h + 1)))) =
        (q : ℝ) ^ (2 + (1 : ℝ) / 150) := by
      calc
        (q : ℝ) * B ^ (h + 1) *
            ((q : ℝ) ^ (2 + (1 : ℝ) / 150) * (1 / ((q : ℝ) * B ^ (h + 1))))
            = (q : ℝ) ^ (2 + (1 : ℝ) / 150) *
              ((q : ℝ) * B ^ (h + 1) * (1 / ((q : ℝ) * B ^ (h + 1)))) := by ring
        _ = (q : ℝ) ^ (2 + (1 : ℝ) / 150) := by rw [hcancel2, mul_one]
    linarith
  have hpow150 : ((16 : ℝ) ^ a * (q : ℝ) * B ^ (h + 1)) ^ (150 : ℕ) < (q : ℝ) ^ (301 : ℕ) := by
    have h1 := pow_lt_pow_left₀ hmul1 (by positivity) (by decide : 150 ≠ 0)
    have hr : ((q : ℝ) ^ (2 + (1 : ℝ) / 150)) ^ (150 : ℕ) = (q : ℝ) ^ (301 : ℕ) := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ (2 + (1 : ℝ) / 150)) 150,
        ← Real.rpow_mul hq_pos.le,
        show (2 + (1 : ℝ) / 150) * (150 : ℕ) = (301 : ℕ) by norm_num,
        Real.rpow_natCast]
    rwa [hr] at h1
  have hpow151 : ((16 : ℝ) ^ a * B ^ (h + 1)) ^ (150 : ℕ) < (q : ℝ) ^ (151 : ℕ) := by
    have hq150 : 0 < (q : ℝ) ^ (150 : ℕ) := by positivity
    have hrew_l : ((16 : ℝ) ^ a * (q : ℝ) * B ^ (h + 1)) ^ (150 : ℕ) =
        (q : ℝ) ^ (150 : ℕ) * ((16 : ℝ) ^ a * B ^ (h + 1)) ^ (150 : ℕ) := by ring
    have hrew_r : (q : ℝ) ^ (301 : ℕ) = (q : ℝ) ^ (150 : ℕ) * (q : ℝ) ^ (151 : ℕ) := by
      rw [← pow_add]
    rw [hrew_l, hrew_r] at hpow150
    exact (mul_lt_mul_iff_right₀ hq150).mp hpow150
  have hq_ub_r : (q : ℝ) ≤ 2 * (16 : ℝ) ^ a * B ^ h := by
    dsimp only [B]
    exact_mod_cast hq_ub
  have hq_ub_63 : (q : ℝ) ≤ 2 * B ^ 63 := by
    have hpow_le : (16 : ℝ) ^ a * B ^ h ≤ B ^ 63 := by
      dsimp only [B]
      rw [← pow_mul, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) (by nlinarith)
    nlinarith
  have hq151_le : (q : ℝ) ^ 151 ≤
      (2 : ℝ) ^ 151 * ((16 : ℝ) ^ a) ^ 150 * B ^ (150 * h + 63) := by
    have h150 : (q : ℝ) ^ 150 ≤ (2 * (16 : ℝ) ^ a * B ^ h) ^ 150 :=
      pow_le_pow_left₀ hq_pos.le hq_ub_r 150
    have hprod : (q : ℝ) ^ 150 * (q : ℝ) ≤
        (2 * (16 : ℝ) ^ a * B ^ h) ^ 150 * (2 * B ^ 63) :=
      mul_le_mul h150 hq_ub_63 hq_pos.le (by positivity)
    calc
      (q : ℝ) ^ 151 = (q : ℝ) ^ 150 * (q : ℝ) := by rw [pow_succ]
      _ ≤ (2 * (16 : ℝ) ^ a * B ^ h) ^ 150 * (2 * B ^ 63) := hprod
      _ = (2 : ℝ) ^ 151 * ((16 : ℝ) ^ a) ^ 150 * B ^ (150 * h + 63) := by
        rw [mul_pow, mul_pow, ← pow_mul B h 150, mul_comm h 150, pow_add]
        ring
  have h2_le_B87 : (2 : ℝ) ^ 151 ≤ B ^ 87 := by
    calc
      (2 : ℝ) ^ 151 ≤ (16 : ℝ) ^ 87 := by norm_num
      _ ≤ B ^ 87 := pow_le_pow_left₀ (by norm_num) hB_ge 87
  have hlhs_eq : ((16 : ℝ) ^ a * B ^ (h + 1)) ^ 150 =
      B ^ 87 * ((16 : ℝ) ^ a) ^ 150 * B ^ (150 * h + 63) := by
    rw [mul_pow, ← pow_mul B (h + 1) 150]
    have hexp : (h + 1) * 150 = 87 + (150 * h + 63) := by omega
    rw [hexp, pow_add]
    ring
  have hq151_le_lhs : (q : ℝ) ^ 151 ≤ ((16 : ℝ) ^ a * B ^ (h + 1)) ^ 150 := by
    rw [hlhs_eq]
    calc
      (q : ℝ) ^ 151 ≤ (2 : ℝ) ^ 151 * ((16 : ℝ) ^ a) ^ 150 * B ^ (150 * h + 63) := hq151_le
      _ ≤ B ^ 87 * ((16 : ℝ) ^ a) ^ 150 * B ^ (150 * h + 63) := by
        have hfac : 0 ≤ ((16 : ℝ) ^ a) ^ 150 * B ^ (150 * h + 63) := by positivity
        nlinarith
  linarith

private structure ValidTMWord where
  w : ℕ → ℕ
  bin : IsBinWord w
  ap : IsAperiodicWord w
  lex : SatisfiesTMLexBound w

private noncomputable def nextOffset (st : ValidTMWord) : ℕ :=
  Classical.choose (desubst_const_prefix_of_aperiodic_tmLex st.bin st.ap st.lex)

private noncomputable def nextValidWord (st : ValidTMWord) : ValidTMWord :=
  let h := Classical.choose_spec
    (desubst_const_prefix_of_aperiodic_tmLex st.bin st.ap st.lex)
  ⟨Classical.choose h, (Classical.choose_spec h).2.1,
    (Classical.choose_spec h).2.2.2.1, (Classical.choose_spec h).2.2.2.2⟩

private lemma nextOffset_const (st : ValidTMWord) :
    ∀ i < nextOffset st, st.w i = st.w 0 :=
  (Classical.choose_spec
    (Classical.choose_spec
      (desubst_const_prefix_of_aperiodic_tmLex st.bin st.ap st.lex))).1

private lemma nextValidWord_shift (st : ValidTMWord) :
    wordShift (nextOffset st) st.w = wordMu (nextValidWord st).w :=
  (Classical.choose_spec
    (Classical.choose_spec
      (desubst_const_prefix_of_aperiodic_tmLex st.bin st.ap st.lex))).2.2.1

private noncomputable def wordAtDepth (st₀ : ValidTMWord) : ℕ → ValidTMWord
  | 0 => st₀
  | k + 1 => nextValidWord (wordAtDepth st₀ k)

private noncomputable def runLenAtDepth (st₀ : ValidTMWord) (k : ℕ) : ℕ :=
  nextOffset (wordAtDepth st₀ k)

private noncomputable def relOffsetAtDepth (st₀ : ValidTMWord) : ℕ → ℕ
  | 0 => 0
  | k + 1 => relOffsetAtDepth st₀ k + runLenAtDepth st₀ k * 2 ^ k

private lemma wordShift_relOffset_eq_wordMu_iter (st₀ : ValidTMWord) :
    ∀ k : ℕ,
      wordShift (relOffsetAtDepth st₀ k) st₀.w =
        wordMu^[k] (wordAtDepth st₀ k).w
  | 0 => by
    funext j
    simp [relOffsetAtDepth, wordAtDepth, wordShift]
  | k + 1 => by
    simp only [relOffsetAtDepth, wordAtDepth]
    rw [← wordShift_comp, wordShift_relOffset_eq_wordMu_iter st₀ k,
      wordShift_pow_two_wordMu_iter k (runLenAtDepth st₀ k) (wordAtDepth st₀ k).w]
    unfold runLenAtDepth
    rw [nextValidWord_shift, Function.iterate_succ_apply]

private lemma pow_mul_x_three_blocks {x : ℝ} {u : ℕ → ℕ} (hu : IsBinWord u) {N₀ : ℕ}
    (hval : ∀ k : ℕ, Int.fract ((16 : ℝ) ^ (N₀ + k) * x) = tmHexVal (wordShift k u))
    (s t : ℕ) :
    ∃ M : ℤ, ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      (16 : ℝ) ^ (N₀ + s) * x =
        (M : ℝ) +
          (wordBlockNat (wordShift s u) t : ℝ) / (16 : ℝ) ^ t +
          (wordBlockNat (wordShift (s + t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 2 +
          (wordBlockNat (wordShift (s + 2 * t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 3 +
          θ / ((16 : ℝ) ^ t) ^ 3 := by
  let B : ℝ := (16 : ℝ) ^ t
  have hB_ne : B ≠ 0 := by dsimp only [B]; positivity
  refine ⟨⌊(16 : ℝ) ^ (N₀ + s) * x⌋, tmHexVal (wordShift (s + 3 * t) u),
    tmHexVal_nonneg _, ?_, ?_⟩
  · rw [← hval (s + 3 * t)]
    exact Int.fract_lt_one _
  · have hfl := (Int.floor_add_fract ((16 : ℝ) ^ (N₀ + s) * x)).symm
    rw [hval s] at hfl
    have h1 := tmHexVal_eq_blockNat_div_add (isBinWord_shift hu s) t
    have h2 := tmHexVal_eq_blockNat_div_add (isBinWord_shift hu (s + t)) t
    have h3 := tmHexVal_eq_blockNat_div_add (isBinWord_shift hu (s + 2 * t)) t
    rw [wordShift_comp] at h1 h2 h3
    rw [show s + t + t = s + 2 * t by omega] at h2
    rw [show s + 2 * t + t = s + 3 * t by omega] at h3
    calc
      (16 : ℝ) ^ (N₀ + s) * x
          = (⌊(16 : ℝ) ^ (N₀ + s) * x⌋ : ℝ) + tmHexVal (wordShift s u) := hfl
      _ = (⌊(16 : ℝ) ^ (N₀ + s) * x⌋ : ℝ) +
            (wordBlockNat (wordShift s u) t : ℝ) / (16 : ℝ) ^ t +
            (wordBlockNat (wordShift (s + t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 2 +
            (wordBlockNat (wordShift (s + 2 * t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 3 +
            tmHexVal (wordShift (s + 3 * t) u) / ((16 : ℝ) ^ t) ^ 3 := by
        rw [h1, h2, h3]
        dsimp only [B] at hB_ne
        field_simp
        ring

private lemma pow_mul_x_five_blocks {x : ℝ} {u : ℕ → ℕ} (hu : IsBinWord u) {N₀ : ℕ}
    (hval : ∀ k : ℕ, Int.fract ((16 : ℝ) ^ (N₀ + k) * x) = tmHexVal (wordShift k u))
    (s t : ℕ) :
    ∃ M : ℤ, ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      (16 : ℝ) ^ (N₀ + s) * x =
        (M : ℝ) +
          (wordBlockNat (wordShift s u) t : ℝ) / (16 : ℝ) ^ t +
          (wordBlockNat (wordShift (s + t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 2 +
          (wordBlockNat (wordShift (s + 2 * t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 3 +
          (wordBlockNat (wordShift (s + 3 * t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 4 +
          (wordBlockNat (wordShift (s + 4 * t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 5 +
          θ / ((16 : ℝ) ^ t) ^ 5 := by
  have hB_ne : (16 : ℝ) ^ t ≠ 0 := by positivity
  refine ⟨⌊(16 : ℝ) ^ (N₀ + s) * x⌋, tmHexVal (wordShift (s + 5 * t) u),
    tmHexVal_nonneg _, ?_, ?_⟩
  · rw [← hval (s + 5 * t)]
    exact Int.fract_lt_one _
  · have hfl := (Int.floor_add_fract ((16 : ℝ) ^ (N₀ + s) * x)).symm
    rw [hval s] at hfl
    have h1 := tmHexVal_eq_blockNat_div_add (isBinWord_shift hu s) t
    have h2 := tmHexVal_eq_blockNat_div_add (isBinWord_shift hu (s + t)) t
    have h3 := tmHexVal_eq_blockNat_div_add (isBinWord_shift hu (s + 2 * t)) t
    have h4 := tmHexVal_eq_blockNat_div_add (isBinWord_shift hu (s + 3 * t)) t
    have h5 := tmHexVal_eq_blockNat_div_add (isBinWord_shift hu (s + 4 * t)) t
    rw [wordShift_comp] at h1 h2 h3 h4 h5
    rw [show s + t + t = s + 2 * t by omega] at h2
    rw [show s + 2 * t + t = s + 3 * t by omega] at h3
    rw [show s + 3 * t + t = s + 4 * t by omega] at h4
    rw [show s + 4 * t + t = s + 5 * t by omega] at h5
    calc
      (16 : ℝ) ^ (N₀ + s) * x
          = (⌊(16 : ℝ) ^ (N₀ + s) * x⌋ : ℝ) + tmHexVal (wordShift s u) := hfl
      _ = (⌊(16 : ℝ) ^ (N₀ + s) * x⌋ : ℝ) +
            (wordBlockNat (wordShift s u) t : ℝ) / (16 : ℝ) ^ t +
            (wordBlockNat (wordShift (s + t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 2 +
            (wordBlockNat (wordShift (s + 2 * t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 3 +
            (wordBlockNat (wordShift (s + 3 * t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 4 +
            (wordBlockNat (wordShift (s + 4 * t) u) t : ℝ) / ((16 : ℝ) ^ t) ^ 5 +
            tmHexVal (wordShift (s + 5 * t) u) / ((16 : ℝ) ^ t) ^ 5 := by
        rw [h1, h2, h3, h4, h5]
        field_simp
        ring

private lemma nat_le_sixteen_pow (t : ℕ) : t ≤ 16 ^ t := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hpos : 1 ≤ 16 ^ t := Nat.one_le_pow t 16 (by decide)
    rw [pow_succ]
    omega
/-! ## Part 4: Pure `+1` dyadic-Fermat block contradictions and `C = 20` contraction -/

private lemma three_blocks_alt_dyadic_contradiction
    {Q : ℕ} {x : ℝ} {N off t : ℕ} {u : ℕ → ℕ}
    (hQ1 : 1 ≤ Q)
    (hdyadic_q : ∀ q : ℕ, Q ≤ q → ∀ a m : ℕ, 1 ≤ m → q = 16 ^ a * (16 ^ m + 1) → ∀ p : ℤ,
      (16 : ℝ) ^ a * (q : ℝ) ^ (-(2 + (1 : ℝ) / 150)) < |x - (p : ℝ) / (q : ℝ)|)
    (hu_bin : IsBinWord u)
    (hval : ∀ k : ℕ, Int.fract ((16 : ℝ) ^ (N + k) * x) = tmHexVal (wordShift k u))
    (ht : 1 ≤ t) (hQt : Q ≤ 16 ^ t + 1) (hah : (N + off) + 1 * t ≤ 63 * t)
    (hcomp : wordBlockNat (wordShift (off + t) u) t +
        wordBlockNat (wordShift off u) t = 16 ^ t - 1)
    (hsame2 : wordBlockNat (wordShift (off + 2 * t) u) t =
        wordBlockNat (wordShift off u) t) :
    False := by
  let B : ℕ := 16 ^ t
  let a : ℕ := N + off
  let w0 : ℕ := wordBlockNat (wordShift off u) t
  let w1 : ℕ := wordBlockNat (wordShift (off + t) u) t
  let w2 : ℕ := wordBlockNat (wordShift (off + 2 * t) u) t
  have hB_cast : (B : ℝ) = (16 : ℝ) ^ t := by
    dsimp only [B]
    push_cast
    rfl
  have hB_ge16 : 16 ≤ B := by
    dsimp only [B]
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 16) ht
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hB_ne : (B : ℝ) ≠ 0 := hB_pos.ne'
  obtain ⟨M, θ, hθ0, hθ1, hxeq⟩ := pow_mul_x_three_blocks hu_bin hval off t
  let q : ℕ := 16 ^ a * (16 ^ t + 1)
  let p : ℤ := ((B + 1 : ℕ) : ℤ) * M + (w0 : ℤ) + 1
  have hQq : Q ≤ q := by
    have h1 : 1 ≤ 16 ^ a := Nat.one_le_pow a 16 (by decide)
    calc
      Q ≤ 1 * (16 ^ t + 1) := by omega
      _ ≤ 16 ^ a * (16 ^ t + 1) := Nat.mul_le_mul_right (16 ^ t + 1) h1
  have hq_ub : q ≤ 2 * 16 ^ a * (16 ^ t) ^ 1 := by
    dsimp only [q]
    rw [pow_one]
    have hadd : 16 ^ t + 1 ≤ 2 * 16 ^ t := by omega
    calc
      16 ^ a * (16 ^ t + 1) ≤ 16 ^ a * (2 * 16 ^ t) := Nat.mul_le_mul_left _ hadd
      _ = 2 * 16 ^ a * 16 ^ t := by ring
  have hw0_le : (w0 : ℝ) ≤ (B : ℝ) - 1 := by
    have hle_nat : w0 ≤ B - 1 := by dsimp only [w0, w1, B] at hcomp ⊢; omega
    have hcast : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hle_nat
  have hw0_nn : (0 : ℝ) ≤ (w0 : ℝ) := Nat.cast_nonneg _
  have hw1_cast : (w1 : ℝ) = (B : ℝ) - 1 - (w0 : ℝ) := by
    have hcast : ((w1 + w0 : ℕ) : ℝ) = ((B - 1 : ℕ) : ℝ) := by exact_mod_cast hcomp
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one] at hcast
    linarith
  have hw2_cast : (w2 : ℝ) = (w0 : ℝ) := by exact_mod_cast hsame2
  have hdiff : (q : ℝ) * x - (p : ℝ) =
      (-(B : ℝ) + (w0 : ℝ) + ((B : ℝ) + 1) * θ) / (B : ℝ) ^ 3 := by
    have hq_cast : (q : ℝ) = (16 : ℝ) ^ a * ((B : ℝ) + 1) := by
      dsimp only [q, B]
      push_cast
      ring
    have hp_cast : (p : ℝ) = ((B : ℝ) + 1) * (M : ℝ) + (w0 : ℝ) + 1 := by
      dsimp only [p]
      push_cast
      ring
    have hxeq' : (16 : ℝ) ^ a * x =
        (M : ℝ) + (w0 : ℝ) / (B : ℝ) +
          ((B : ℝ) - 1 - (w0 : ℝ)) / (B : ℝ) ^ 2 +
          (w0 : ℝ) / (B : ℝ) ^ 3 +
          θ / (B : ℝ) ^ 3 := by
      dsimp only [a, w0, w1, w2] at hw1_cast hw2_cast ⊢
      rw [hB_cast]
      rw [hw1_cast, hw2_cast, hB_cast] at hxeq
      exact hxeq
    rw [hq_cast, hp_cast]
    have hmul : (16 : ℝ) ^ a * ((B : ℝ) + 1) * x = ((B : ℝ) + 1) * ((16 : ℝ) ^ a * x) := by
      ring
    rw [hmul, hxeq']
    field_simp
    ring
  have happrox : |(q : ℝ) * x - (p : ℝ)| ≤ 1 / ((16 : ℝ) ^ t) ^ (1 + 1) := by
    rw [← hB_cast]
    rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < (B : ℝ) ^ 3)]
    have hnum_le : |-(B : ℝ) + (w0 : ℝ) + ((B : ℝ) + 1) * θ| ≤ (B : ℝ) := by
      rw [abs_le]
      constructor <;> nlinarith
    calc
      |-(B : ℝ) + (w0 : ℝ) + ((B : ℝ) + 1) * θ| / (B : ℝ) ^ 3
          ≤ (B : ℝ) / (B : ℝ) ^ 3 := div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = 1 / (B : ℝ) ^ (1 + 1) := by field_simp
  exact smoothPartBoundAt_150_contradiction hQ1 hQq
    (hdyadic_q q hQq a t ht rfl p) ht hah hq_ub happrox

private lemma five_blocks_double_alt_dyadic_contradiction
    {Q : ℕ} {x : ℝ} {N off t : ℕ} {u : ℕ → ℕ}
    (hQ1 : 1 ≤ Q)
    (hdyadic_q : ∀ q : ℕ, Q ≤ q → ∀ a m : ℕ, 1 ≤ m → q = 16 ^ a * (16 ^ m + 1) → ∀ p : ℤ,
      (16 : ℝ) ^ a * (q : ℝ) ^ (-(2 + (1 : ℝ) / 150)) < |x - (p : ℝ) / (q : ℝ)|)
    (hu_bin : IsBinWord u)
    (hval : ∀ k : ℕ, Int.fract ((16 : ℝ) ^ (N + k) * x) = tmHexVal (wordShift k u))
    (ht : 1 ≤ t) (hQt : Q ≤ 16 ^ (2 * t) + 1) (hah : (N + off) + 2 * t ≤ 63 * t)
    (h20 : wordBlockNat (wordShift (off + 2 * t) u) t +
        wordBlockNat (wordShift off u) t = 16 ^ t - 1)
    (h31 : wordBlockNat (wordShift (off + 3 * t) u) t +
        wordBlockNat (wordShift (off + t) u) t = 16 ^ t - 1)
    (h40 : wordBlockNat (wordShift (off + 4 * t) u) t =
        wordBlockNat (wordShift off u) t) :
    False := by
  let B : ℕ := 16 ^ t
  let a : ℕ := N + off
  let w0 : ℕ := wordBlockNat (wordShift off u) t
  let w1 : ℕ := wordBlockNat (wordShift (off + t) u) t
  let w2 : ℕ := wordBlockNat (wordShift (off + 2 * t) u) t
  let w3 : ℕ := wordBlockNat (wordShift (off + 3 * t) u) t
  let w4 : ℕ := wordBlockNat (wordShift (off + 4 * t) u) t
  have hB_cast : (B : ℝ) = (16 : ℝ) ^ t := by
    dsimp only [B]
    push_cast
    rfl
  have hB_ge16 : 16 ≤ B := by
    dsimp only [B]
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 16) ht
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hB_ne : (B : ℝ) ≠ 0 := hB_pos.ne'
  have hB2 : B ^ 2 = 16 ^ (2 * t) := by
    dsimp only [B]
    rw [← pow_mul, mul_comm]
  obtain ⟨M, θ, hθ0, hθ1, hxeq⟩ := pow_mul_x_five_blocks hu_bin hval off t
  let W : ℕ := B * w0 + w1
  let q : ℕ := 16 ^ a * (16 ^ (2 * t) + 1)
  let p : ℤ := ((B ^ 2 + 1 : ℕ) : ℤ) * M + (W : ℤ) + 1
  have hQq : Q ≤ q := by
    have h1 : 1 ≤ 16 ^ a := Nat.one_le_pow a 16 (by decide)
    calc
      Q ≤ 1 * (16 ^ (2 * t) + 1) := by omega
      _ ≤ 16 ^ a * (16 ^ (2 * t) + 1) := Nat.mul_le_mul_right (16 ^ (2 * t) + 1) h1
  have hq_ub : q ≤ 2 * 16 ^ a * (16 ^ t) ^ 2 := by
    dsimp only [q]
    rw [← hB2]
    have h1 : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B (by omega)
    have hadd : B ^ 2 + 1 ≤ 2 * B ^ 2 := by omega
    calc
      16 ^ a * (B ^ 2 + 1) ≤ 16 ^ a * (2 * B ^ 2) := Nat.mul_le_mul_left _ hadd
      _ = 2 * 16 ^ a * (16 ^ t) ^ 2 := by dsimp only [B]; ring
  have hw0_le : (w0 : ℝ) ≤ (B : ℝ) - 1 := by
    have hle_nat : w0 ≤ B - 1 := by dsimp only [w0, w2, B] at h20 ⊢; omega
    have hcast : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hle_nat
  have hw1_le : (w1 : ℝ) ≤ (B : ℝ) - 1 := by
    have hle_nat : w1 ≤ B - 1 := by dsimp only [w1, w3, B] at h31 ⊢; omega
    have hcast : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hle_nat
  have hw0_nn : (0 : ℝ) ≤ (w0 : ℝ) := Nat.cast_nonneg _
  have hw1_nn : (0 : ℝ) ≤ (w1 : ℝ) := Nat.cast_nonneg _
  have hw2_cast : (w2 : ℝ) = (B : ℝ) - 1 - (w0 : ℝ) := by
    have hcast : ((w2 + w0 : ℕ) : ℝ) = ((B - 1 : ℕ) : ℝ) := by exact_mod_cast h20
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one] at hcast
    linarith
  have hw3_cast : (w3 : ℝ) = (B : ℝ) - 1 - (w1 : ℝ) := by
    have hcast : ((w3 + w1 : ℕ) : ℝ) = ((B - 1 : ℕ) : ℝ) := by exact_mod_cast h31
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one] at hcast
    linarith
  have hw4_cast : (w4 : ℝ) = (w0 : ℝ) := by exact_mod_cast h40
  have hdiff : (q : ℝ) * x - (p : ℝ) =
      ((B : ℝ) * ((B : ℝ) * θ - (w1 : ℝ) - 1) + (w0 : ℝ) + θ) / (B : ℝ) ^ 5 := by
    have hq_cast : (q : ℝ) = (16 : ℝ) ^ a * ((B : ℝ) ^ 2 + 1) := by
      dsimp only [q]
      rw [← hB2]
      push_cast
      ring
    have hp_cast :
        (p : ℝ) = ((B : ℝ) ^ 2 + 1) * (M : ℝ) + (B : ℝ) * (w0 : ℝ) + (w1 : ℝ) + 1 := by
      dsimp only [p, W]
      push_cast
      ring
    have hxeq' : (16 : ℝ) ^ a * x =
        (M : ℝ) + (w0 : ℝ) / (B : ℝ) + (w1 : ℝ) / (B : ℝ) ^ 2 +
          ((B : ℝ) - 1 - (w0 : ℝ)) / (B : ℝ) ^ 3 +
          ((B : ℝ) - 1 - (w1 : ℝ)) / (B : ℝ) ^ 4 +
          (w0 : ℝ) / (B : ℝ) ^ 5 + θ / (B : ℝ) ^ 5 := by
      dsimp only [a, w0, w1, w2, w3, w4] at hw2_cast hw3_cast hw4_cast ⊢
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
  have happrox : |(q : ℝ) * x - (p : ℝ)| ≤ 1 / ((16 : ℝ) ^ t) ^ (2 + 1) := by
    rw [← hB_cast]
    rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < (B : ℝ) ^ 5)]
    have hnum_le :
        |(B : ℝ) * ((B : ℝ) * θ - (w1 : ℝ) - 1) + (w0 : ℝ) + θ| ≤ (B : ℝ) ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith
    calc
      |(B : ℝ) * ((B : ℝ) * θ - (w1 : ℝ) - 1) + (w0 : ℝ) + θ| / (B : ℝ) ^ 5
          ≤ (B : ℝ) ^ 2 / (B : ℝ) ^ 5 := div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = 1 / (B : ℝ) ^ (2 + 1) := by field_simp
  exact smoothPartBoundAt_150_contradiction hQ1 hQq
    (hdyadic_q q hQq a (2 * t) (by omega) rfl p) ht hah hq_ub happrox

/-- Conditional exact critical Thue–Morse endpoint theorem under the restricted `+1`
dyadic-Fermat written-denominator premise: every irrational `x : ℝ` satisfying
`DyadicFermatPlusBoundAt 16 (1 / 150) x` has base-16 fractional orbit entering
`Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)` arbitrarily late. -/
theorem irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_dyadicFermatPlusBoundAt
    (x : ℝ) (hx : Irrational x) (hdyadic : DyadicFermatPlusBoundAt 16 (1 / 150) x) (N : ℕ) :
    ∃ n ≥ N,
      Int.fract ((16 : ℝ) ^ n * x) ∈
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) := by
  by_contra hnot
  have havoid : ∀ k : ℕ,
      Int.fract ((16 : ℝ) ^ (N + k) * x) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
    fun k hk => hnot ⟨N + k, Nat.le_add_right N k, hk⟩
  obtain ⟨u, hu_bin, hu_ap, hu_lex, hval⟩ :=
    irrational_word_of_avoid_thueMorse x hx N havoid
  obtain ⟨Q, hQ1, hdyadic_q⟩ := hdyadic
  let st₀ : ValidTMWord := ⟨u, hu_bin, hu_ap, hu_lex⟩
  let rOff : ℕ → ℕ := relOffsetAtDepth st₀
  let s : ℕ → ℕ := fun k => N + rOff k
  let m : ℕ → ℕ := runLenAtDepth st₀
  let blk : ℕ → ℕ → ℕ := fun k b => wordBlockNat (wordMu^[k] (fun _ => b)) (2 ^ k)
  have hblk_comp : ∀ k : ℕ, blk k 0 + blk k 1 = 16 ^ (2 ^ k) - 1 := by
    intro k
    dsimp only [blk]
    have h1 : (fun _ : ℕ => 1) = wordComp (fun _ : ℕ => 0) := rfl
    rw [h1, ← wordComp_wordMu_iter k (fun _ => 0)]
    exact wordBlockNat_add_comp (isBinWord_wordMu_iter (fun _ => by omega) k) (2 ^ k)
  have hblk_opp : ∀ (k b : ℕ), b ≤ 1 → blk k (1 - b) + blk k b = 16 ^ (2 ^ k) - 1 := by
    intro k b hb
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · rw [Nat.add_comm]
      exact hblk_comp k
    · exact hblk_comp k
  have hblk_eq : ∀ k j : ℕ,
      wordBlockNat (wordShift (rOff k + j * 2 ^ k) u) (2 ^ k) =
        blk k ((wordAtDepth st₀ k).w j) := by
    intro k j
    dsimp only [blk]
    apply wordBlockNat_congr
    intro r hr
    have hsh : wordShift (rOff k + j * 2 ^ k) u =
        wordMu^[k] (wordShift j (wordAtDepth st₀ k).w) := by
      rw [← wordShift_comp, wordShift_relOffset_eq_wordMu_iter st₀ k,
        wordShift_pow_two_wordMu_iter]
    rw [hsh]
    exact wordMu_iter_prefix_eq_of_zero k
      (wordShift j (wordAtDepth st₀ k).w)
      (fun _ => (wordAtDepth st₀ k).w j)
      (by simp [wordShift])
      r hr
  have hblk_half : ∀ k' idx : ℕ,
      wordBlockNat (wordShift (rOff (k' + 1) + idx * 2 ^ k') u) (2 ^ k') =
        blk k' (wordMu (wordAtDepth st₀ (k' + 1)).w idx) := by
    intro k' idx
    dsimp only [blk]
    apply wordBlockNat_congr
    intro r hr
    have hsh : wordShift (rOff (k' + 1) + idx * 2 ^ k') u =
        wordMu^[k'] (wordShift idx (wordMu (wordAtDepth st₀ (k' + 1)).w)) := by
      rw [← wordShift_comp, wordShift_relOffset_eq_wordMu_iter st₀ (k' + 1),
        Function.iterate_succ_apply, wordShift_pow_two_wordMu_iter]
    rw [hsh]
    exact wordMu_iter_prefix_eq_of_zero k'
      (wordShift idx (wordMu (wordAtDepth st₀ (k' + 1)).w))
      (fun _ => wordMu (wordAtDepth st₀ (k' + 1)).w idx)
      (by simp [wordShift])
      r hr
  have hlow : ∀ k' : ℕ, Q + 1 ≤ 2 ^ k' → 20 * 2 ^ (k' + 1) < s (k' + 1) := by
    intro k' hk'
    by_contra hle
    push Not at hle
    let v : ℕ → ℕ := (wordAtDepth st₀ (k' + 1)).w
    have hv_bin : IsBinWord v := (wordAtDepth st₀ (k' + 1)).bin
    let t' : ℕ := 2 ^ k'
    let t : ℕ := 2 ^ (k' + 1)
    have ht_eq : t = 2 * t' := by
      dsimp only [t, t']
      rw [pow_succ]
      ring
    have ht'1 : 1 ≤ t' := Nat.one_le_pow k' 2 (by decide)
    have ht1 : 1 ≤ t := Nat.one_le_pow (k' + 1) 2 (by decide)
    have hQt' : Q ≤ 16 ^ t' + 1 := by
      have h1 := le_trans hk' (nat_le_sixteen_pow t')
      omega
    have hQt : Q ≤ 16 ^ t + 1 := by
      have h1 : t' ≤ t := by omega
      have h2 : 16 ^ t' ≤ 16 ^ t := Nat.pow_le_pow_right (by decide) h1
      omega
    have hQ2t : Q ≤ 16 ^ (2 * t) + 1 := by
      have h1 : t ≤ 2 * t := by omega
      have h2 : 16 ^ t ≤ 16 ^ (2 * t) := Nat.pow_le_pow_right (by decide) h1
      omega
    by_cases hpair : ∃ j : Fin 3, v (j.val + 2) = v j.val
    · obtain ⟨j, hj2⟩ := hpair
      have hj_le : j.val ≤ 2 := by omega
      by_cases hsame : v (j.val + 1) = v j.val
      · -- Repeated full blocks decompose into alternating complementary half-blocks `(A, A', A)`.
        let off' : ℕ := rOff (k' + 1) + 2 * j.val * t'
        have hah' : (N + off') + 1 * t' ≤ 63 * t' := by
          have hs_le : s (k' + 1) ≤ 40 * t' := by
            change N + rOff (k' + 1) ≤ 40 * t'
            have : s (k' + 1) ≤ 20 * (2 * t') := by rwa [← ht_eq]
            dsimp only [s] at this
            omega
          dsimp only [off', s] at hs_le ⊢
          nlinarith
        have hb0 : wordBlockNat (wordShift off' u) t' = blk k' (v j.val) := by
          dsimp only [off', t']
          rw [hblk_half k' (2 * j.val), wordMu_two_mul]
        have hb1 : wordBlockNat (wordShift (off' + t') u) t' = blk k' (1 - v j.val) := by
          have hoff1 : off' + t' = rOff (k' + 1) + (2 * j.val + 1) * t' := by
            dsimp only [off']
            ring
          rw [hoff1]
          dsimp only [t']
          rw [hblk_half k' (2 * j.val + 1), wordMu_two_mul_add_one]
        have hb2 : wordBlockNat (wordShift (off' + 2 * t') u) t' = blk k' (v j.val) := by
          have hoff2 : off' + 2 * t' = rOff (k' + 1) + (2 * (j.val + 1)) * t' := by
            dsimp only [off']
            ring
          rw [hoff2]
          dsimp only [t']
          rw [hblk_half k' (2 * (j.val + 1)), wordMu_two_mul]
          change blk k' (v (j.val + 1)) = blk k' (v j.val)
          rw [hsame]
        exact three_blocks_alt_dyadic_contradiction hQ1 hdyadic_q hu_bin hval
          ht'1 hQt' hah'
          (by rw [hb1, hb0]; exact hblk_opp k' (v j.val) (hv_bin j.val))
          (by rw [hb2, hb0])
      · -- Alternating full blocks `(U, V, U)` at length `t = 2 ^ (k' + 1)`.
        have hv1_opp : v (j.val + 1) = 1 - v j.val := by
          have h0 := hv_bin j.val
          have h1 := hv_bin (j.val + 1)
          omega
        let off : ℕ := rOff (k' + 1) + j.val * t
        have hah : (N + off) + 1 * t ≤ 63 * t := by
          dsimp only [off, s, t] at hle ⊢
          nlinarith
        have hb0 : wordBlockNat (wordShift off u) t = blk (k' + 1) (v j.val) := by
          dsimp only [off, t]
          exact hblk_eq (k' + 1) j.val
        have hb1 : wordBlockNat (wordShift (off + t) u) t = blk (k' + 1) (1 - v j.val) := by
          have hoff1 : off + t = rOff (k' + 1) + (j.val + 1) * t := by
            dsimp only [off]
            ring
          rw [hoff1]
          dsimp only [t]
          rw [hblk_eq (k' + 1) (j.val + 1)]
          change blk (k' + 1) (v (j.val + 1)) = blk (k' + 1) (1 - v j.val)
          rw [hv1_opp]
        have hb2 : wordBlockNat (wordShift (off + 2 * t) u) t = blk (k' + 1) (v j.val) := by
          have hoff2 : off + 2 * t = rOff (k' + 1) + (j.val + 2) * t := by
            dsimp only [off]
            ring
          rw [hoff2]
          dsimp only [t]
          rw [hblk_eq (k' + 1) (j.val + 2)]
          change blk (k' + 1) (v (j.val + 2)) = blk (k' + 1) (v j.val)
          rw [hj2]
        exact three_blocks_alt_dyadic_contradiction hQ1 hdyadic_q hu_bin hval
          ht1 hQt hah
          (by rw [hb1, hb0]; exact hblk_opp (k' + 1) (v j.val) (hv_bin j.val))
          (by rw [hb2, hb0])
    · -- Period-4 complementary pattern `v_{j+2} = 1 - v_j` for `j = 0, 1, 2`.
      push Not at hpair
      have hv20 : v 2 = 1 - v 0 := by
        have hne : v 2 ≠ v 0 := by simpa using hpair 0
        have := hv_bin 0; have := hv_bin 2; omega
      have hv31 : v 3 = 1 - v 1 := by
        have hne : v 3 ≠ v 1 := by simpa using hpair 1
        have := hv_bin 1; have := hv_bin 3; omega
      have hv42 : v 4 = 1 - v 2 := by
        have hne : v 4 ≠ v 2 := by simpa using hpair 2
        have := hv_bin 2; have := hv_bin 4; omega
      have hv40 : v 4 = v 0 := by have := hv_bin 0; omega
      let off : ℕ := rOff (k' + 1)
      have hah : (N + off) + 2 * t ≤ 63 * t := by
        dsimp only [off, s, t] at hle ⊢
        omega
      have hb0 : wordBlockNat (wordShift off u) t = blk (k' + 1) (v 0) := by
        simpa only [off, t, Nat.zero_mul, Nat.add_zero] using hblk_eq (k' + 1) 0
      have hb1 : wordBlockNat (wordShift (off + t) u) t = blk (k' + 1) (v 1) := by
        simpa only [off, t, Nat.one_mul] using hblk_eq (k' + 1) 1
      have hb2 : wordBlockNat (wordShift (off + 2 * t) u) t = blk (k' + 1) (1 - v 0) := by
        rw [← hv20]
        simpa only [off, t] using hblk_eq (k' + 1) 2
      have hb3 : wordBlockNat (wordShift (off + 3 * t) u) t = blk (k' + 1) (1 - v 1) := by
        rw [← hv31]
        simpa only [off, t] using hblk_eq (k' + 1) 3
      have hb4 : wordBlockNat (wordShift (off + 4 * t) u) t = blk (k' + 1) (v 0) := by
        rw [← hv40]
        simpa only [off, t] using hblk_eq (k' + 1) 4
      exact five_blocks_double_alt_dyadic_contradiction hQ1 hdyadic_q hu_bin hval
        ht1 hQ2t hah
        (by rw [hb2, hb0]; exact hblk_opp (k' + 1) (v 0) (hv_bin 0))
        (by rw [hb3, hb1]; exact hblk_opp (k' + 1) (v 1) (hv_bin 1))
        (by rw [hb4, hb0])
  have hcontr : ∀ k' : ℕ, Q + 1 ≤ 2 ^ k' → 2 * s (k' + 2) ≤ 3 * s (k' + 1) := by
    intro k' hk'
    have hsk_low := hlow k' hk'
    have hstep_lt : 2 * (m (k' + 1) * 2 ^ (k' + 1)) < s (k' + 1) := by
      by_cases hm5 : m (k' + 1) < 5
      · have h2m : 2 * m (k' + 1) < 20 := by omega
        have hmul : 2 * m (k' + 1) * 2 ^ (k' + 1) < 20 * 2 ^ (k' + 1) :=
          Nat.mul_lt_mul_of_pos_right h2m (by positivity)
        rw [show 2 * (m (k' + 1) * 2 ^ (k' + 1)) = 2 * m (k' + 1) * 2 ^ (k' + 1) by ring]
        exact lt_trans hmul hsk_low
      · let c : ℕ := m (k' + 1) / 5
        have hc_pos : 1 ≤ c := by dsimp only [c]; omega
        let q_odd : ℕ := 2 * c - 1
        have hq_odd_pos : 1 ≤ q_odd := by dsimp only [q_odd]; omega
        have h3q_le : 3 * q_odd ≤ 2 * m (k' + 1) := by dsimp only [q_odd, c]; omega
        let L : ℕ := q_odd * 2 ^ k'
        have hL_ge : Q + 1 ≤ L :=
          le_trans hk'
            (by simpa only [L, Nat.one_mul] using Nat.mul_le_mul_right (2 ^ k') hq_odd_pos)
        have hL1 : 1 ≤ L := by omega
        have hQL : Q ≤ 16 ^ L + 1 := by
          have := le_trans hL_ge (nat_le_sixteen_pow L)
          omega
        have hL_low : 60 * L < s (k' + 1) := by
          by_contra hle
          push Not at hle
          let v : ℕ → ℕ := (wordAtDepth st₀ (k' + 1)).w
          have hv0_bin : v 0 ≤ 1 := (wordAtDepth st₀ (k' + 1)).bin 0
          have hmu_const : ∀ idx < 2 * m (k' + 1),
              wordMu v idx = if idx % 2 = 0 then v 0 else 1 - v 0 := by
            intro idx hidx
            rcases Nat.even_or_odd' idx with ⟨q, rfl | rfl⟩
            · rw [wordMu_two_mul]
              have hq_lt : q < m (k' + 1) := by omega
              have hconst := nextOffset_const (wordAtDepth st₀ (k' + 1)) q hq_lt
              have hmod : (2 * q) % 2 = 0 := by omega
              simpa only [v, hmod, ↓reduceIte] using hconst
            · rw [wordMu_two_mul_add_one]
              have hq_lt : q < m (k' + 1) := by omega
              have hconst := nextOffset_const (wordAtDepth st₀ (k' + 1)) q hq_lt
              have hmod : (2 * q + 1) % 2 ≠ 0 := by omega
              simp only [v, hmod, ↓reduceIte]
              rw [hconst]
          have heval_half : ∀ idx < 2 * m (k' + 1), ∀ rem < 2 ^ k',
              u (rOff (k' + 1) + idx * 2 ^ k' + rem) =
                (wordMu^[k'] (fun _ => if idx % 2 = 0 then v 0 else 1 - v 0)) rem := by
            intro idx hidx rem hrem
            have hsh : wordShift (rOff (k' + 1) + idx * 2 ^ k') u =
                wordMu^[k'] (wordShift idx (wordMu v)) := by
              rw [← wordShift_comp, wordShift_relOffset_eq_wordMu_iter st₀ (k' + 1),
                Function.iterate_succ_apply, wordShift_pow_two_wordMu_iter]
            change (wordShift (rOff (k' + 1) + idx * 2 ^ k') u) rem = _
            rw [hsh]
            exact wordMu_iter_prefix_eq_of_zero k'
              (wordShift idx (wordMu v))
              (fun _ => if idx % 2 = 0 then v 0 else 1 - v 0)
              (by simpa only [wordShift, Nat.add_zero] using hmu_const idx hidx)
              rem hrem
          have hbit_comp : ∀ r < L,
              wordShift (rOff (k' + 1) + L) u r =
                wordComp (wordShift (rOff (k' + 1)) u) r := by
            intro r hr
            let h : ℕ := r / 2 ^ k'
            let rem : ℕ := r % 2 ^ k'
            have hh_lt : h < q_odd :=
              (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ k')).2 hr
            have hrem_lt : rem < 2 ^ k' := Nat.mod_lt r (by positivity)
            have hr_eq : r = h * 2 ^ k' + rem := by
              dsimp only [h, rem]
              have := Nat.div_add_mod r (2 ^ k')
              nlinarith
            have hidx0 : h < 2 * m (k' + 1) := by omega
            have hidx1 : q_odd + h < 2 * m (k' + 1) := by omega
            have hpos0 : rOff (k' + 1) + r = rOff (k' + 1) + h * 2 ^ k' + rem := by
              rw [hr_eq]; ring
            have hpos1 : rOff (k' + 1) + L + r =
                rOff (k' + 1) + (q_odd + h) * 2 ^ k' + rem := by
              dsimp only [L]
              rw [hr_eq]
              ring
            change u (rOff (k' + 1) + L + r) = 1 - u (rOff (k' + 1) + r)
            rw [hpos1, hpos0, heval_half (q_odd + h) hidx1 rem hrem_lt,
              heval_half h hidx0 rem hrem_lt]
            have hfun_comp :
                (fun _ : ℕ => if (q_odd + h) % 2 = 0 then v 0 else 1 - v 0) =
                  wordComp (fun _ => if h % 2 = 0 then v 0 else 1 - v 0) := by
              funext _
              simp only [wordComp]
              have hq_mod : q_odd % 2 = 1 := by dsimp only [q_odd]; omega
              split_ifs <;> omega
            rw [hfun_comp, ← wordComp_wordMu_iter]
            rfl
          have hbit_same2 : ∀ r < L,
              wordShift (rOff (k' + 1) + 2 * L) u r =
                wordShift (rOff (k' + 1)) u r := by
            intro r hr
            let h : ℕ := r / 2 ^ k'
            let rem : ℕ := r % 2 ^ k'
            have hh_lt : h < q_odd :=
              (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ k')).2 hr
            have hrem_lt : rem < 2 ^ k' := Nat.mod_lt r (by positivity)
            have hr_eq : r = h * 2 ^ k' + rem := by
              dsimp only [h, rem]
              have := Nat.div_add_mod r (2 ^ k')
              nlinarith
            have hidx0 : h < 2 * m (k' + 1) := by omega
            have hidx2 : 2 * q_odd + h < 2 * m (k' + 1) := by omega
            have hpos0 : rOff (k' + 1) + r = rOff (k' + 1) + h * 2 ^ k' + rem := by
              rw [hr_eq]; ring
            have hpos2 : rOff (k' + 1) + 2 * L + r =
                rOff (k' + 1) + (2 * q_odd + h) * 2 ^ k' + rem := by
              dsimp only [L]
              rw [hr_eq]
              ring
            change u (rOff (k' + 1) + 2 * L + r) = u (rOff (k' + 1) + r)
            rw [hpos2, hpos0, heval_half (2 * q_odd + h) hidx2 rem hrem_lt,
              heval_half h hidx0 rem hrem_lt]
            have hpar : (2 * q_odd + h) % 2 = h % 2 := by omega
            rw [hpar]
          have hZ1_comp :
              wordBlockNat (wordShift (rOff (k' + 1) + L) u) L +
                wordBlockNat (wordShift (rOff (k' + 1)) u) L = 16 ^ L - 1 := by
            rw [wordBlockNat_congr hbit_comp, Nat.add_comm]
            exact wordBlockNat_add_comp (isBinWord_shift hu_bin (rOff (k' + 1))) L
          have hZ2_same :
              wordBlockNat (wordShift (rOff (k' + 1) + 2 * L) u) L =
                wordBlockNat (wordShift (rOff (k' + 1)) u) L :=
            wordBlockNat_congr hbit_same2
          exact three_blocks_alt_dyadic_contradiction hQ1 hdyadic_q hu_bin hval
            hL1 hQL (by dsimp only [s] at hle; omega) hZ1_comp hZ2_same
        have h4m_lt : 4 * m (k' + 1) < 60 * q_odd := by
          dsimp only [q_odd, c]
          omega
        have hmul : 4 * m (k' + 1) * 2 ^ k' < 60 * q_odd * 2 ^ k' :=
          Nat.mul_lt_mul_of_pos_right h4m_lt (by positivity)
        have hlhs_eq : 2 * (m (k' + 1) * 2 ^ (k' + 1)) = 4 * m (k' + 1) * 2 ^ k' := by
          rw [pow_succ]
          ring
        have hrhs_eq : 60 * L = 60 * q_odd * 2 ^ k' := by
          dsimp only [L]
          ring
        rw [hlhs_eq]
        rw [hrhs_eq] at hL_low
        exact lt_trans hmul hL_low
    have hs_succ : s (k' + 2) = s (k' + 1) + m (k' + 1) * 2 ^ (k' + 1) := by
      change N + relOffsetAtDepth st₀ ((k' + 1) + 1) =
        N + relOffsetAtDepth st₀ (k' + 1) + m (k' + 1) * 2 ^ (k' + 1)
      simp only [relOffsetAtDepth, m]
      omega
    omega
  let k₀ : ℕ := Q + 2
  have hiter : ∀ n : ℕ, 2 ^ n * s (k₀ + n) ≤ 3 ^ n * s k₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hk'_ge : Q + 1 ≤ 2 ^ (Q + 1 + n) :=
        le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_right (Q + 1) n))
      have hstep := hcontr (Q + 1 + n) hk'_ge
      have hidx1 : k₀ + (n + 1) = (Q + 1 + n) + 2 := by dsimp only [k₀]; omega
      have hidx0 : k₀ + n = (Q + 1 + n) + 1 := by dsimp only [k₀]; omega
      calc
        2 ^ (n + 1) * s (k₀ + (n + 1)) = 2 ^ n * (2 * s ((Q + 1 + n) + 2)) := by
          rw [hidx1, pow_succ]
          ring
        _ ≤ 2 ^ n * (3 * s ((Q + 1 + n) + 1)) := Nat.mul_le_mul_left (2 ^ n) hstep
        _ = 3 * (2 ^ n * s (k₀ + n)) := by rw [← hidx0]; ring
        _ ≤ 3 * (3 ^ n * s k₀) := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (n + 1) * s k₀ := by rw [pow_succ]; ring
  have hfour : ∀ n : ℕ, 2 ^ n * 2 ^ n = 4 ^ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      calc
        2 ^ (n + 1) * 2 ^ (n + 1) = (2 ^ n * 2 ^ n) * 4 := by
          rw [pow_succ]
          ring
        _ = 4 ^ (n + 1) := by rw [ih, pow_succ]
  have hpow_bound : ∀ n : ℕ, 20 * 2 ^ k₀ * 4 ^ n < 3 ^ n * s k₀ := by
    intro n
    have hk'_ge : Q + 1 ≤ 2 ^ (Q + 1 + n) :=
      le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right (Q + 1) n))
    have hidx0 : (Q + 1 + n) + 1 = k₀ + n := by dsimp only [k₀]; omega
    have hlow_n : 20 * 2 ^ (k₀ + n) < s (k₀ + n) := by
      simpa only [hidx0] using hlow (Q + 1 + n) hk'_ge
    have h1 : 2 ^ n * (20 * 2 ^ (k₀ + n)) < 2 ^ n * s (k₀ + n) :=
      Nat.mul_lt_mul_of_pos_left hlow_n (by positivity)
    have h2 : 2 ^ n * (20 * 2 ^ (k₀ + n)) = 20 * 2 ^ k₀ * 4 ^ n := by
      calc
        2 ^ n * (20 * 2 ^ (k₀ + n)) = 20 * 2 ^ k₀ * (2 ^ n * 2 ^ n) := by
          rw [pow_add]
          ring
        _ = 20 * 2 ^ k₀ * 4 ^ n := by rw [hfour n]
    rw [h2] at h1
    exact lt_of_lt_of_le h1 (hiter n)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    ((s k₀ : ℝ) / (20 * (2 : ℝ) ^ k₀)) (by norm_num : (1 : ℝ) < 4 / 3)
  rw [div_pow] at hn
  have hn1 : (s k₀ : ℝ) < ((4 : ℝ) ^ n / (3 : ℝ) ^ n) * (20 * (2 : ℝ) ^ k₀) :=
    (div_lt_iff₀ (by positivity)).mp hn
  have hn2 : (s k₀ : ℝ) < ((4 : ℝ) ^ n * (20 * (2 : ℝ) ^ k₀)) / (3 : ℝ) ^ n := by
    convert hn1 using 1
    ring
  have hn3 : (s k₀ : ℝ) * (3 : ℝ) ^ n < (4 : ℝ) ^ n * (20 * (2 : ℝ) ^ k₀) :=
    (lt_div_iff₀ (by positivity)).mp hn2
  have hcast : (((20 * 2 ^ k₀ * 4 ^ n : ℕ)) : ℝ) < (((3 ^ n * s k₀ : ℕ)) : ℝ) :=
    Nat.cast_lt.mpr (hpow_bound n)
  push_cast at hcast
  linarith

/-- Conditional exact critical Thue–Morse endpoint theorem for `Real.pi` under the pure `+1`
dyadic-Fermat written-denominator hypothesis `DyadicFermatPlusBoundAt 16 (1 / 150) Real.pi`. -/
theorem pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_dyadicFermatPlusBoundAt
    (hdyadic : DyadicFermatPlusBoundAt 16 (1 / 150) Real.pi) (N : ℕ) :
    ∃ n ≥ N,
      Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_dyadicFermatPlusBoundAt
    Real.pi irrational_pi hdyadic N

/-- Unconditional exclusion across the minimal Thue–Morse subshift `Ω_TM`: no point `tmHexVal w`
(`isInTMSubshift w`) satisfies `DyadicFermatPlusBoundAt 16 (1 / 150)`. -/
theorem not_dyadicFermatPlusBoundAt_tmHexVal {w : ℕ → ℕ} (hw : isInTMSubshift w) :
    ¬ DyadicFermatPlusBoundAt 16 (1 / 150) (tmHexVal w) := by
  intro hdyadic
  obtain ⟨n, _, hmem⟩ :=
    irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_dyadicFermatPlusBoundAt
      (tmHexVal w) (irrational_tmHexVal_of_isInTMSubshift hw) hdyadic 0
  exact tmHexVal_orbit_not_mem_Ioo hw n hmem

/-- In particular, `thueMorseHexConst` violates `DyadicFermatPlusBoundAt 16 (1 / 150)`. -/
theorem not_dyadicFermatPlusBoundAt_thueMorseHexConst :
    ¬ DyadicFermatPlusBoundAt 16 (1 / 150) thueMorseHexConst := by
  rw [← tmHexVal_thueMorseBit]
  exact not_dyadicFermatPlusBoundAt_tmHexVal isInTMSubshift_thueMorseBit

/-! ## Part 5: Strict-weakening separation on `{2, 3}`-hexadecimal `thueMorseTwoThreeConst` -/

/-- `thueMorseTwoThreeConst` is irrational. -/
theorem irrational_thueMorseTwoThreeConst : Irrational thueMorseTwoThreeConst := by
  have htm : Irrational thueMorseHexConst := by
    rw [← tmHexVal_thueMorseBit]
    exact irrational_tmHexVal_of_isInTMSubshift isInTMSubshift_thueMorseBit
  rintro ⟨r, hr⟩
  apply htm
  refine ⟨15 * r - 2, ?_⟩
  unfold thueMorseTwoThreeConst at hr
  push_cast
  linarith

private def geomSixteenNat (k : ℕ) : ℕ :=
  ∑ r ∈ Finset.range k, 16 ^ r

private lemma fifteen_mul_geomSixteenNat_add_one (k : ℕ) :
    15 * geomSixteenNat k + 1 = 16 ^ k := by
  induction k with
  | zero => simp [geomSixteenNat]
  | succ k ih =>
    unfold geomSixteenNat at ih ⊢
    rw [Finset.sum_range_succ, Nat.mul_add, pow_succ]
    omega

private lemma geomSixteenNat_succ (n : ℕ) :
    geomSixteenNat (n + 1) = 16 * geomSixteenNat n + 1 := by
  have h1 := fifteen_mul_geomSixteenNat_add_one (n + 1)
  have h2 := fifteen_mul_geomSixteenNat_add_one n
  rw [pow_succ] at h1
  omega

private def wordRawBlockNat (w : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ r ∈ Finset.range k, w r * 16 ^ (k - 1 - r)

private lemma wordBlockNat_eq_fifteen_mul_raw (w : ℕ → ℕ) (k : ℕ) :
    wordBlockNat w k = 15 * wordRawBlockNat w k := by
  unfold wordBlockNat wordRawBlockNat
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

private lemma wordRawBlockNat_succ (w : ℕ → ℕ) (n : ℕ) :
    wordRawBlockNat w (n + 1) = 16 * wordRawBlockNat w n + w n := by
  unfold wordRawBlockNat
  rw [Finset.sum_range_succ, Finset.mul_sum]
  have hprev : (∑ r ∈ Finset.range n, w r * 16 ^ (n + 1 - 1 - r)) =
      ∑ r ∈ Finset.range n, 16 * (w r * 16 ^ (n - 1 - r)) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hrt : r < n := Finset.mem_range.mp hr
    have hexp : n + 1 - 1 - r = (n - 1 - r) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  rw [hprev]
  have hlast : n + 1 - 1 - n = 0 := by omega
  rw [hlast, pow_zero, mul_one]

private def twoThreeShiftInt (k : ℕ) : ℕ :=
  2 * geomSixteenNat k + wordRawBlockNat thueMorseBit k

private lemma pow_sixteen_mul_thueMorseTwoThreeConst (k : ℕ) :
    (16 : ℝ) ^ k * thueMorseTwoThreeConst =
      (twoThreeShiftInt k : ℝ) +
        (2 + tmHexVal (wordShift k thueMorseBit)) / 15 := by
  have h16k_ne : ((16 : ℝ) ^ k) ≠ 0 := by positivity
  have hgeom : (16 : ℝ) ^ k = 15 * (geomSixteenNat k : ℝ) + 1 := by
    have hnat := fifteen_mul_geomSixteenNat_add_one k
    have hcast : ((15 * geomSixteenNat k + 1 : ℕ) : ℝ) = ((16 ^ k : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    linarith
  have htm_split :
      (16 : ℝ) ^ k * thueMorseHexConst =
        15 * (wordRawBlockNat thueMorseBit k : ℝ) +
          tmHexVal (wordShift k thueMorseBit) := by
    rw [← tmHexVal_thueMorseBit,
      tmHexVal_eq_blockNat_div_add isBinWord_thueMorseBit k,
      wordBlockNat_eq_fifteen_mul_raw]
    push_cast
    field_simp
  unfold thueMorseTwoThreeConst twoThreeShiftInt
  push_cast
  calc
    (16 : ℝ) ^ k * ((2 : ℝ) / 15 + thueMorseHexConst / 15)
        = ((16 : ℝ) ^ k * 2 + (16 : ℝ) ^ k * thueMorseHexConst) / 15 := by ring
    _ = ((15 * (geomSixteenNat k : ℝ) + 1) * 2 +
          (15 * (wordRawBlockNat thueMorseBit k : ℝ) +
            tmHexVal (wordShift k thueMorseBit))) / 15 := by
      rw [htm_split, hgeom]
    _ = 2 * (geomSixteenNat k : ℝ) + (wordRawBlockNat thueMorseBit k : ℝ) +
          (2 + tmHexVal (wordShift k thueMorseBit)) / 15 := by ring

/-- Post-radix base-16 digit formula for `thueMorseTwoThreeConst`: the `n`-th hexadecimal digit is
`2 + thueMorseBit n ∈ {2, 3}`. -/
theorem baseDigit_sixteen_thueMorseTwoThreeConst (n : ℕ) :
    baseDigit 16 thueMorseTwoThreeConst n = 2 + thueMorseBit n := by
  have hnn : 0 ≤ thueMorseTwoThreeConst := by
    unfold thueMorseTwoThreeConst
    rw [← tmHexVal_thueMorseBit]
    have := tmHexVal_nonneg thueMorseBit
    linarith
  have hfl : Nat.floor ((16 : ℝ) ^ (n + 1) * thueMorseTwoThreeConst) =
      twoThreeShiftInt (n + 1) := by
    rw [Nat.floor_eq_iff (by positivity)]
    rw [pow_sixteen_mul_thueMorseTwoThreeConst (n + 1)]
    have h0 := tmHexVal_nonneg (wordShift (n + 1) thueMorseBit)
    have h1 := tmHexVal_le_one (isBinWord_shift isBinWord_thueMorseBit (n + 1))
    constructor <;> linarith
  have hrec : twoThreeShiftInt (n + 1) =
      16 * twoThreeShiftInt n + (2 + thueMorseBit n) := by
    unfold twoThreeShiftInt
    rw [geomSixteenNat_succ, wordRawBlockNat_succ]
    ring
  unfold baseDigit
  push_cast
  rw [hfl, hrec]
  have hb := thueMorseBit_le_one n
  omega

/-- Because all post-radix base-16 digits of `thueMorseTwoThreeConst` lie in `{2, 3}`, it is not
base-16 disjunctive. -/
theorem not_isDisjunctive_sixteen_thueMorseTwoThreeConst :
    ¬ IsDisjunctive 16 thueMorseTwoThreeConst := by
  intro hdisj
  obtain ⟨n, hn⟩ := hdisj 1 (fun _ => ⟨0, by decide⟩)
  have h0 := hn ⟨0, by decide⟩
  rw [baseDigit_sixteen_thueMorseTwoThreeConst] at h0
  dsimp only at h0
  omega

/-- `thueMorseTwoThreeConst` satisfies `DyadicFermatPlusBoundAt 16 ε` for **every** `0 ≤ ε`
(with threshold `Q = 1`), since `(16 ^ a * (16 ^ m + 1)) * thueMorseTwoThreeConst` always lies at
distance at least `4 / 15 > 1 / 17` from `ℤ`. -/
theorem dyadicFermatPlusBoundAt_thueMorseTwoThreeConst_of_nonneg {ε : ℝ} (hε : 0 ≤ ε) :
    DyadicFermatPlusBoundAt 16 ε thueMorseTwoThreeConst := by
  refine ⟨1, le_rfl, fun q _ a m hm hq p => ?_⟩
  have h16m : 16 ≤ 16 ^ m := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 16) hm
  have h17m : 17 ≤ 16 ^ m + 1 := by omega
  have h16a : 1 ≤ 16 ^ a := Nat.one_le_pow a 16 (by decide)
  have hq17_nat : 17 * 16 ^ a ≤ q := by
    rw [hq]
    calc
      17 * 16 ^ a = 16 ^ a * 17 := Nat.mul_comm _ _
      _ ≤ 16 ^ a * (16 ^ m + 1) := Nat.mul_le_mul_left (16 ^ a) h17m
  have hq_ge17 : 17 ≤ q := le_trans (by omega : 17 ≤ 17 * 16 ^ a) hq17_nat
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hq17 : 17 * (16 : ℝ) ^ a ≤ (q : ℝ) := by exact_mod_cast hq17_nat
  have hq_expand : (q : ℝ) = (16 : ℝ) ^ (a + m) + (16 : ℝ) ^ a := by
    rw [hq]
    push_cast
    rw [pow_add]
    ring
  let N_int : ℤ := (twoThreeShiftInt (a + m) : ℤ) + (twoThreeShiftInt a : ℤ)
  let η : ℝ :=
    (4 + tmHexVal (wordShift (a + m) thueMorseBit) +
      tmHexVal (wordShift a thueMorseBit)) / 15
  have hdecomp : (q : ℝ) * thueMorseTwoThreeConst - (p : ℝ) =
      ((N_int - p : ℤ) : ℝ) + η := by
    rw [hq_expand, add_mul, pow_sixteen_mul_thueMorseTwoThreeConst (a + m),
      pow_sixteen_mul_thueMorseTwoThreeConst a]
    dsimp only [N_int, η]
    push_cast
    ring
  have hη_lo : (4 : ℝ) / 15 ≤ η := by
    dsimp only [η]
    have h1 := tmHexVal_nonneg (wordShift (a + m) thueMorseBit)
    have h2 := tmHexVal_nonneg (wordShift a thueMorseBit)
    linarith
  have hη_hi : η ≤ (2 : ℝ) / 5 := by
    dsimp only [η]
    have h1 := tmHexVal_le_one (isBinWord_shift isBinWord_thueMorseBit (a + m))
    have h2 := tmHexVal_le_one (isBinWord_shift isBinWord_thueMorseBit a)
    linarith
  have hdist_ge : (4 : ℝ) / 15 ≤ |(q : ℝ) * thueMorseTwoThreeConst - (p : ℝ)| := by
    rw [hdecomp]
    let d : ℤ := N_int - p
    change (4 : ℝ) / 15 ≤ |(d : ℝ) + η|
    rcases lt_trichotomy d 0 with hlt | hd0 | hgt
    · have hd_le : (d : ℝ) ≤ -1 := by exact_mod_cast (show d ≤ -1 by omega)
      rw [abs_of_neg (by linarith)]
      linarith
    · rw [hd0]
      simp only [Int.cast_zero, zero_add]
      rw [abs_of_nonneg (by linarith)]
      exact hη_lo
    · have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hrhs_ge : (4 : ℝ) / (15 * (q : ℝ)) ≤
      |thueMorseTwoThreeConst - (p : ℝ) / (q : ℝ)| := by
    have habs : |thueMorseTwoThreeConst - (p : ℝ) / (q : ℝ)| =
        |(q : ℝ) * thueMorseTwoThreeConst - (p : ℝ)| / (q : ℝ) := by
      rw [show thueMorseTwoThreeConst - (p : ℝ) / (q : ℝ) =
          ((q : ℝ) * thueMorseTwoThreeConst - (p : ℝ)) / (q : ℝ) by field_simp,
        abs_div, abs_of_pos hq_pos]
    rw [habs]
    calc
      (4 : ℝ) / (15 * (q : ℝ)) = ((4 : ℝ) / 15) / (q : ℝ) := by rw [div_div]
      _ ≤ |(q : ℝ) * thueMorseTwoThreeConst - (p : ℝ)| / (q : ℝ) :=
        div_le_div_of_nonneg_right hdist_ge hq_pos.le
  have hrpow_le : (q : ℝ) ^ (-(2 + ε)) ≤ 1 / (q : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) ^ ε := Real.one_le_rpow hq_ge1 hε
    have hge : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ (2 + ε) := by
      rw [Real.rpow_add hq_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith [sq_nonneg (q : ℝ)]
    rw [Real.rpow_neg hq_pos.le, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hge
  have hlhs_le : (16 : ℝ) ^ a * (q : ℝ) ^ (-(2 + ε)) ≤ 1 / (17 * (q : ℝ)) := by
    calc
      (16 : ℝ) ^ a * (q : ℝ) ^ (-(2 + ε))
          ≤ (16 : ℝ) ^ a * (1 / (q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ ≤ ((q : ℝ) / 17) * (1 / (q : ℝ) ^ 2) := by
        have ha_le : (16 : ℝ) ^ a ≤ (q : ℝ) / 17 := by linarith
        exact mul_le_mul_of_nonneg_right ha_le (by positivity)
      _ = 1 / (17 * (q : ℝ)) := by field_simp
  have hstrict : 1 / (17 * (q : ℝ)) < (4 : ℝ) / (15 * (q : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact lt_of_le_of_lt hlhs_le (lt_of_lt_of_le hstrict hrhs_ge)

/-- In particular, `thueMorseTwoThreeConst` satisfies `DyadicFermatPlusBoundAt 16 (1 / 150)`. -/
theorem dyadicFermatPlusBoundAt_thueMorseTwoThreeConst :
    DyadicFermatPlusBoundAt 16 (1 / 150) thueMorseTwoThreeConst :=
  dyadicFermatPlusBoundAt_thueMorseTwoThreeConst_of_nonneg (by norm_num)

private lemma wordMu_iter_thueMorseBit :
    ∀ k : ℕ, wordMu^[k] thueMorseBit = thueMorseBit
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply, wordMu_thueMorseBit, wordMu_iter_thueMorseBit k]

/-- `thueMorseTwoThreeConst` violates `SmoothPartBoundAt 16 (1 / 150)`: multiplying the `+1`
dyadic-Fermat denominator `16 ^ (2 * 2 ^ k) * (16 ^ (2 ^ k) + 1)` by `15` preserves the smooth
factor `16 ^ (2 * 2 ^ k)` while clearing `/ 15` and exposing the complementary-block cancellation
`(thueMorseBit 2, thueMorseBit 3, thueMorseBit 4) = (1, 0, 1)`. -/
theorem not_smoothPartBoundAt_thueMorseTwoThreeConst :
    ¬ SmoothPartBoundAt 16 (1 / 150) thueMorseTwoThreeConst := by
  rintro ⟨Q, hQ1, hsmooth⟩
  let k : ℕ := Q + 2
  let t : ℕ := 2 ^ k
  let B : ℕ := 16 ^ t
  let a : ℕ := 2 * t
  have ht4 : 4 ≤ t := by
    dsimp only [t, k]
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (Q + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hB_ge : 65536 ≤ B := by
    dsimp only [B]
    calc
      65536 = 16 ^ 4 := by decide
      _ ≤ 16 ^ t := Nat.pow_le_pow_right (by decide) ht4
  have hB_cast : (B : ℝ) = (16 : ℝ) ^ t := by
    dsimp only [B]
    push_cast
    rfl
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hB_ne : (B : ℝ) ≠ 0 := hB_pos.ne'
  let blk : ℕ → ℕ := fun b => wordBlockNat (wordMu^[k] (fun _ => b)) t
  have hblk_comp : blk 0 + blk 1 = B - 1 := by
    dsimp only [blk, B]
    have h1 : (fun _ : ℕ => 1) = wordComp (fun _ : ℕ => 0) := rfl
    rw [h1, ← wordComp_wordMu_iter k (fun _ => 0)]
    exact wordBlockNat_add_comp (isBinWord_wordMu_iter (fun _ => by omega) k) t
  have htm_blk : ∀ j : ℕ,
      wordBlockNat (wordShift (j * t) thueMorseBit) t = blk (thueMorseBit j) := by
    intro j
    dsimp only [blk]
    apply wordBlockNat_congr
    intro r hr
    have hsh : wordShift (j * t) thueMorseBit =
        wordMu^[k] (wordShift j thueMorseBit) := by
      dsimp only [t]
      conv_lhs => rw [← wordMu_iter_thueMorseBit k]
      exact wordShift_pow_two_wordMu_iter k j thueMorseBit
    rw [hsh]
    exact wordMu_iter_prefix_eq_of_zero k
      (wordShift j thueMorseBit)
      (fun _ => thueMorseBit j)
      (by simp [wordShift])
      r hr
  let M_nat : ℕ := wordBlockNat thueMorseBit a
  let w2 : ℕ := wordBlockNat (wordShift a thueMorseBit) t
  let w3 : ℕ := wordBlockNat (wordShift (a + t) thueMorseBit) t
  let w4 : ℕ := wordBlockNat (wordShift (a + 2 * t) thueMorseBit) t
  let θ : ℝ := tmHexVal (wordShift (a + 3 * t) thueMorseBit)
  have hw2_eq : w2 = blk 1 := by
    dsimp only [w2, a]
    rw [htm_blk 2, show thueMorseBit 2 = 1 by decide]
  have hw3_eq : w3 = blk 0 := by
    have hidx : a + t = 3 * t := by dsimp only [a]; ring
    dsimp only [w3]
    rw [hidx, htm_blk 3, show thueMorseBit 3 = 0 by decide]
  have hw4_eq : w4 = w2 := by
    have hidx : a + 2 * t = 4 * t := by dsimp only [a]; ring
    dsimp only [w4]
    rw [hidx, htm_blk 4, show thueMorseBit 4 = 1 by decide, hw2_eq]
  have hw32 : w3 + w2 = B - 1 := by
    rw [hw3_eq, hw2_eq]
    exact hblk_comp
  have hw2_le : (w2 : ℝ) ≤ (B : ℝ) - 1 := by
    have hle_nat : w2 ≤ B - 1 := by omega
    have hcast : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hle_nat
  have hw2_nn : (0 : ℝ) ≤ (w2 : ℝ) := Nat.cast_nonneg _
  have hw3_cast : (w3 : ℝ) = (B : ℝ) - 1 - (w2 : ℝ) := by
    have hcast : ((w3 + w2 : ℕ) : ℝ) = ((B - 1 : ℕ) : ℝ) := by exact_mod_cast hw32
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one] at hcast
    linarith
  have hw4_cast : (w4 : ℝ) = (w2 : ℝ) := by exact_mod_cast hw4_eq
  have hθ0 : 0 ≤ θ := tmHexVal_nonneg _
  have hθ1 : θ ≤ 1 := tmHexVal_le_one (isBinWord_shift isBinWord_thueMorseBit (a + 3 * t))
  have htm_exp : (16 : ℝ) ^ a * thueMorseHexConst =
      (M_nat : ℝ) + (w2 : ℝ) / (B : ℝ) + (w3 : ℝ) / (B : ℝ) ^ 2 +
        (w4 : ℝ) / (B : ℝ) ^ 3 + θ / (B : ℝ) ^ 3 := by
    have h0 := tmHexVal_eq_blockNat_div_add isBinWord_thueMorseBit a
    have h1 := tmHexVal_eq_blockNat_div_add (isBinWord_shift isBinWord_thueMorseBit a) t
    have h2 := tmHexVal_eq_blockNat_div_add (isBinWord_shift isBinWord_thueMorseBit (a + t)) t
    have h3 := tmHexVal_eq_blockNat_div_add (isBinWord_shift isBinWord_thueMorseBit (a + 2 * t)) t
    rw [wordShift_comp] at h1 h2 h3
    rw [show a + t + t = a + 2 * t by omega] at h2
    rw [show a + 2 * t + t = a + 3 * t by omega] at h3
    rw [← tmHexVal_thueMorseBit]
    have ha_ne : ((16 : ℝ) ^ a) ≠ 0 := by positivity
    dsimp only [M_nat, w2, w3, w4, θ]
    rw [h0, h1, h2, h3, ← hB_cast]
    field_simp
    ring
  let q : ℕ := 16 ^ a * (B + 1)
  let p : ℤ := ((B + 1 : ℕ) : ℤ) * (M_nat : ℤ) + (w2 : ℤ) + 1
  have hdiff_tm : (q : ℝ) * thueMorseHexConst - (p : ℝ) =
      (-(B : ℝ) + (w2 : ℝ) + ((B : ℝ) + 1) * θ) / (B : ℝ) ^ 3 := by
    have hq_cast : (q : ℝ) = (16 : ℝ) ^ a * ((B : ℝ) + 1) := by
      dsimp only [q]
      push_cast
      ring
    have hp_cast : (p : ℝ) = ((B : ℝ) + 1) * (M_nat : ℝ) + (w2 : ℝ) + 1 := by
      dsimp only [p]
      push_cast
      ring
    rw [hq_cast, hp_cast]
    have hmul : (16 : ℝ) ^ a * ((B : ℝ) + 1) * thueMorseHexConst =
        ((B : ℝ) + 1) * ((16 : ℝ) ^ a * thueMorseHexConst) := by ring
    rw [hmul, htm_exp, hw3_cast, hw4_cast]
    field_simp
    ring
  let q' : ℕ := 15 * q
  let p' : ℤ := 2 * (q : ℤ) + p
  have hQq' : Q ≤ q' := by
    have hQt : Q ≤ t := by
      dsimp only [t, k]
      exact le_trans (by omega : Q ≤ Q + 2) (Nat.le_of_lt Nat.lt_two_pow_self)
    have htB : t ≤ B := nat_le_sixteen_pow t
    have hBq' : B ≤ q' := by
      dsimp only [q', q]
      have h1 : 1 ≤ 15 * 16 ^ a := by
        have := Nat.one_le_pow a 16 (by decide)
        omega
      calc
        B ≤ 1 * (B + 1) := by omega
        _ ≤ (15 * 16 ^ a) * (B + 1) := Nat.mul_le_mul_right (B + 1) h1
        _ = 15 * (16 ^ a * (B + 1)) := by ring
    exact le_trans hQt (le_trans htB hBq')
  have hdvd : 16 ^ a ∣ q' := ⟨15 * (B + 1), by dsimp only [q', q]; ring⟩
  have hdiff_23 : (q' : ℝ) * thueMorseTwoThreeConst - (p' : ℝ) =
      (q : ℝ) * thueMorseHexConst - (p : ℝ) := by
    dsimp only [q', p', thueMorseTwoThreeConst]
    push_cast
    ring
  have happrox : |(q' : ℝ) * thueMorseTwoThreeConst - (p' : ℝ)| ≤ 1 / (B : ℝ) ^ 2 := by
    rw [hdiff_23, hdiff_tm, abs_div, abs_of_pos (by positivity : 0 < (B : ℝ) ^ 3)]
    have hnum_le : |-(B : ℝ) + (w2 : ℝ) + ((B : ℝ) + 1) * θ| ≤ (B : ℝ) := by
      rw [abs_le]
      constructor <;> nlinarith
    calc
      |-(B : ℝ) + (w2 : ℝ) + ((B : ℝ) + 1) * θ| / (B : ℝ) ^ 3
          ≤ (B : ℝ) / (B : ℝ) ^ 3 := div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = 1 / (B : ℝ) ^ 2 := by field_simp
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < Q) hQq')
  have hsmooth_inst := hsmooth q' hQq' a hdvd p'
  have habs_div : |thueMorseTwoThreeConst - (p' : ℝ) / (q' : ℝ)| =
      |(q' : ℝ) * thueMorseTwoThreeConst - (p' : ℝ)| / (q' : ℝ) := by
    rw [show thueMorseTwoThreeConst - (p' : ℝ) / (q' : ℝ) =
        ((q' : ℝ) * thueMorseTwoThreeConst - (p' : ℝ)) / (q' : ℝ) by field_simp,
      abs_div, abs_of_pos hq'_pos]
  have h16a_eq : (16 : ℝ) ^ a = (B : ℝ) ^ 2 := by
    dsimp only [a]
    rw [hB_cast, ← pow_mul, mul_comm]
  have hlt1 : (B : ℝ) ^ 2 * (q' : ℝ) ^ (-(2 + (1 : ℝ) / 150)) <
      1 / ((q' : ℝ) * (B : ℝ) ^ 2) := by
    have hdiv_le : |(q' : ℝ) * thueMorseTwoThreeConst - (p' : ℝ)| / (q' : ℝ) ≤
        1 / ((q' : ℝ) * (B : ℝ) ^ 2) := by
      calc
        |(q' : ℝ) * thueMorseTwoThreeConst - (p' : ℝ)| / (q' : ℝ)
            ≤ (1 / (B : ℝ) ^ 2) / (q' : ℝ) := div_le_div_of_nonneg_right happrox hq'_pos.le
        _ = 1 / ((q' : ℝ) * (B : ℝ) ^ 2) := by rw [div_div, mul_comm]
    have hsmooth_inst' : (B : ℝ) ^ 2 * (q' : ℝ) ^ (-(2 + (1 : ℝ) / 150)) <
        |(q' : ℝ) * thueMorseTwoThreeConst - (p' : ℝ)| / (q' : ℝ) := by
      rw [← h16a_eq, ← habs_div]
      simpa using hsmooth_inst
    exact lt_of_lt_of_le hsmooth_inst' hdiv_le
  have hrpow_pos : 0 < (q' : ℝ) ^ (2 + (1 : ℝ) / 150) := Real.rpow_pos_of_pos hq'_pos _
  have hmul1 : (B : ℝ) ^ 4 * (q' : ℝ) < (q' : ℝ) ^ (2 + (1 : ℝ) / 150) := by
    rw [Real.rpow_neg hq'_pos.le] at hlt1
    have hden_pos : 0 < (q' : ℝ) * (B : ℝ) ^ 2 := by positivity
    have hstep := (mul_lt_mul_iff_left₀ hrpow_pos).mpr hlt1
    have hstep2 := (mul_lt_mul_iff_left₀ hden_pos).mpr hstep
    have hc1 : (q' : ℝ) ^ (2 + (1 : ℝ) / 150) * ((q' : ℝ) ^ (2 + (1 : ℝ) / 150))⁻¹ = 1 :=
      mul_inv_cancel₀ hrpow_pos.ne'
    have hc2 : (q' : ℝ) * (B : ℝ) ^ 2 * (1 / ((q' : ℝ) * (B : ℝ) ^ 2)) = 1 := by field_simp
    have hl : (q' : ℝ) * (B : ℝ) ^ 2 * ((q' : ℝ) ^ (2 + (1 : ℝ) / 150) *
        ((B : ℝ) ^ 2 * ((q' : ℝ) ^ (2 + (1 : ℝ) / 150))⁻¹)) = (B : ℝ) ^ 4 * (q' : ℝ) := by
      calc
        (q' : ℝ) * (B : ℝ) ^ 2 * ((q' : ℝ) ^ (2 + (1 : ℝ) / 150) *
            ((B : ℝ) ^ 2 * ((q' : ℝ) ^ (2 + (1 : ℝ) / 150))⁻¹))
            = (B : ℝ) ^ 4 * (q' : ℝ) *
              ((q' : ℝ) ^ (2 + (1 : ℝ) / 150) * ((q' : ℝ) ^ (2 + (1 : ℝ) / 150))⁻¹) := by ring
        _ = (B : ℝ) ^ 4 * (q' : ℝ) := by rw [hc1, mul_one]
    have hr : (q' : ℝ) * (B : ℝ) ^ 2 *
        ((q' : ℝ) ^ (2 + (1 : ℝ) / 150) * (1 / ((q' : ℝ) * (B : ℝ) ^ 2))) =
        (q' : ℝ) ^ (2 + (1 : ℝ) / 150) := by
      calc
        (q' : ℝ) * (B : ℝ) ^ 2 *
            ((q' : ℝ) ^ (2 + (1 : ℝ) / 150) * (1 / ((q' : ℝ) * (B : ℝ) ^ 2)))
            = (q' : ℝ) ^ (2 + (1 : ℝ) / 150) *
              ((q' : ℝ) * (B : ℝ) ^ 2 * (1 / ((q' : ℝ) * (B : ℝ) ^ 2))) := by ring
        _ = (q' : ℝ) ^ (2 + (1 : ℝ) / 150) := by rw [hc2, mul_one]
    linarith
  have hpow150 : ((B : ℝ) ^ 4 * (q' : ℝ)) ^ (150 : ℕ) < (q' : ℝ) ^ (301 : ℕ) := by
    have h1 := pow_lt_pow_left₀ hmul1 (by positivity) (by decide : 150 ≠ 0)
    have hr : ((q' : ℝ) ^ (2 + (1 : ℝ) / 150)) ^ (150 : ℕ) = (q' : ℝ) ^ (301 : ℕ) := by
      rw [← Real.rpow_natCast ((q' : ℝ) ^ (2 + (1 : ℝ) / 150)) 150,
        ← Real.rpow_mul hq'_pos.le,
        show (2 + (1 : ℝ) / 150) * (150 : ℕ) = (301 : ℕ) by norm_num,
        Real.rpow_natCast]
    rwa [hr] at h1
  have hB600_lt : (B : ℝ) ^ (600 : ℕ) < (q' : ℝ) ^ (151 : ℕ) := by
    have hq150 : 0 < (q' : ℝ) ^ (150 : ℕ) := by positivity
    have hrew_l : ((B : ℝ) ^ 4 * (q' : ℝ)) ^ (150 : ℕ) =
        (q' : ℝ) ^ (150 : ℕ) * (B : ℝ) ^ (600 : ℕ) := by ring
    have hrew_r : (q' : ℝ) ^ (301 : ℕ) = (q' : ℝ) ^ (150 : ℕ) * (q' : ℝ) ^ (151 : ℕ) := by
      rw [← pow_add]
    rw [hrew_l, hrew_r] at hpow150
    exact (mul_lt_mul_iff_right₀ hq150).mp hpow150
  have hq'_ub : (q' : ℝ) ≤ 30 * (B : ℝ) ^ 3 := by
    have hnat : q' ≤ 30 * B ^ 3 := by
      have ha_eq : 16 ^ a = B ^ 2 := by
        dsimp only [a, B]
        rw [← pow_mul, mul_comm]
      have hB1 : B + 1 ≤ 2 * B := by omega
      calc
        q' = 15 * (16 ^ a * (B + 1)) := rfl
        _ = 15 * (B ^ 2 * (B + 1)) := by rw [ha_eq]
        _ ≤ 15 * (B ^ 2 * (2 * B)) :=
          Nat.mul_le_mul_left 15 (Nat.mul_le_mul_left (B ^ 2) hB1)
        _ = 30 * B ^ 3 := by ring
    exact_mod_cast hnat
  have h30_le : (30 : ℝ) ^ (151 : ℕ) ≤ (B : ℝ) ^ (147 : ℕ) := by
    have hB_ge_r : (65536 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge
    have h900 : (30 : ℝ) ^ (2 : ℕ) ≤ (B : ℝ) := by linarith [show (30 : ℝ) ^ 2 = 900 by norm_num]
    calc
      (30 : ℝ) ^ (151 : ℕ) ≤ (30 : ℝ) ^ (152 : ℕ) :=
        pow_le_pow_right₀ (by norm_num) (by decide)
      _ = ((30 : ℝ) ^ (2 : ℕ)) ^ (76 : ℕ) := by ring
      _ ≤ (B : ℝ) ^ (76 : ℕ) := pow_le_pow_left₀ (by norm_num) h900 76
      _ ≤ (B : ℝ) ^ (147 : ℕ) :=
        pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (B : ℝ)) (by decide)
  have hq'151_le : (q' : ℝ) ^ (151 : ℕ) ≤ (B : ℝ) ^ (600 : ℕ) := by
    calc
      (q' : ℝ) ^ (151 : ℕ) ≤ (30 * (B : ℝ) ^ 3) ^ (151 : ℕ) :=
        pow_le_pow_left₀ hq'_pos.le hq'_ub 151
      _ = (30 : ℝ) ^ (151 : ℕ) * (B : ℝ) ^ (453 : ℕ) := by ring
      _ ≤ (B : ℝ) ^ (147 : ℕ) * (B : ℝ) ^ (453 : ℕ) :=
        mul_le_mul_of_nonneg_right h30_le (by positivity)
      _ = (B : ℝ) ^ (600 : ℕ) := by ring
  linarith

/-- Strict-weakening separation theorem: there exists an irrational real `x` (explicitly witnessed
by the 2-automatic `{2, 3}`-hexadecimal constant `thueMorseTwoThreeConst`) that satisfies
`DyadicFermatPlusBoundAt 16 (1 / 150) x`, violates `SmoothPartBoundAt 16 (1 / 150) x`, and has
base-16 fractional orbit cofinally entering the exact critical Thue–Morse window
`Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)`. -/
theorem exists_irrational_dyadicFermatPlusBoundAt_not_smoothPartBoundAt :
    ∃ x : ℝ,
      Irrational x ∧
      DyadicFermatPlusBoundAt 16 (1 / 150) x ∧
      ¬ SmoothPartBoundAt 16 (1 / 150) x ∧
      ∀ N : ℕ, ∃ n ≥ N,
        Int.fract ((16 : ℝ) ^ n * x) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  ⟨thueMorseTwoThreeConst,
    irrational_thueMorseTwoThreeConst,
    dyadicFermatPlusBoundAt_thueMorseTwoThreeConst,
    not_smoothPartBoundAt_thueMorseTwoThreeConst,
    irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_dyadicFermatPlusBoundAt
      thueMorseTwoThreeConst irrational_thueMorseTwoThreeConst
      dyadicFermatPlusBoundAt_thueMorseTwoThreeConst⟩

end PiDisjunctivity
