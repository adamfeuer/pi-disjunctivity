/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.BBP.RationalPrefix
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
Exact-forcing altered-seed BBP avoiding countermodel (Cycle 3 Theorem 4.2).

Shifting only the initial seed `α` of the Bailey–Borwein–Plouffe recurrence while retaining
the exact unchanged rational forcing `bbpCoeff n` yields an uncountable family of orbits
permanently confined to `(1 / 18, 14 / 15)` (and for the binary `{2, 3}` Cantor family,
to `(1 / 8, 1 / 5)`), hence failing universal open-interval visitation.
-/

public section

namespace PiDisjunctivity

/-- The exact-forcing BBP recurrence initialized at an arbitrary real seed `α`. -/
@[expose] noncomputable def bbpAlteredRecurrence (α : ℝ) : ℕ → ℝ
  | 0 => α
  | n + 1 => Int.fract (16 * bbpAlteredRecurrence α n + bbpCoeff n)

/-- Initializing the altered-seed BBP recurrence at `0` recovers `bbpRecurrence`. -/
theorem bbpAlteredRecurrence_zero_eq : bbpAlteredRecurrence 0 = bbpRecurrence := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [bbpAlteredRecurrence, bbpRecurrence, ih]

/-- Every positive iterate of the altered-seed BBP recurrence lies in `[0, 1)`. -/
theorem bbpAlteredRecurrence_succ_mem_Ico (α : ℝ) (n : ℕ) :
    bbpAlteredRecurrence α (n + 1) ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Shifting the seed adds `16 ^ (n + 1) * α` modulo `1` to the zero-initialized recurrence. -/
theorem bbpAlteredRecurrence_succ_eq_fract_add_bbpRecurrence (α : ℝ) (n : ℕ) :
    bbpAlteredRecurrence α (n + 1) =
      Int.fract ((16 : ℝ) ^ (n + 1) * α + bbpRecurrence (n + 1)) := by
  induction n with
  | zero =>
    simp only [bbpAlteredRecurrence, bbpRecurrence, zero_add, pow_one, mul_zero, zero_add]
    exact (Int.fract_add_fract _ _).symm
  | succ n ih =>
    change Int.fract (16 * bbpAlteredRecurrence α (n + 1) + bbpCoeff (n + 1)) =
      Int.fract ((16 : ℝ) ^ (n + 2) * α +
        Int.fract (16 * bbpRecurrence (n + 1) + bbpCoeff (n + 1)))
    rw [ih]
    apply Int.fract_eq_fract.mpr
    refine ⟨-16 * ⌊(16 : ℝ) ^ (n + 1) * α + bbpRecurrence (n + 1)⌋ +
      ⌊16 * bbpRecurrence (n + 1) + bbpCoeff (n + 1)⌋, ?_⟩
    simp only [Int.fract, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, pow_succ]
    ring

/-- The `(n + 1)`-st altered-seed iterate equals the fractional part of
`16 ^ (n + 1) * α + bbpPartialSum n`. -/
theorem bbpAlteredRecurrence_succ_eq_fract (α : ℝ) (n : ℕ) :
    bbpAlteredRecurrence α (n + 1) =
      Int.fract ((16 : ℝ) ^ (n + 1) * α + bbpPartialSum n) := by
  rw [bbpAlteredRecurrence_succ_eq_fract_add_bbpRecurrence,
    bbpRecurrence_succ_eq_fract_bbpPartialSum, Int.fract_add_fract]

/-- Choosing the shifted seed `Int.fract ((ξ - Real.pi) / 16)` makes the exact-forcing BBP
recurrence track `Int.fract (16 ^ n * ξ - bbpTail n)` at every step `n`. -/
theorem bbpAlteredRecurrence_shift_eq_fract (ξ : ℝ) (n : ℕ) :
    bbpAlteredRecurrence (Int.fract ((ξ - Real.pi) / 16)) (n + 1) =
      Int.fract ((16 : ℝ) ^ n * ξ - bbpTail n) := by
  rw [bbpAlteredRecurrence_succ_eq_fract]
  have hpi := pow_mul_pi_eq_bbpPartialSum_add_bbpTail n
  apply Int.fract_eq_fract.mpr
  refine ⟨-(16 : ℤ) ^ (n + 1) * ⌊(ξ - Real.pi) / 16⌋, ?_⟩
  simp only [Int.fract, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat]
  have hpow : (16 : ℝ) ^ (n + 1) * ((ξ - Real.pi) / 16) =
      (16 : ℝ) ^ n * ξ - (16 : ℝ) ^ n * Real.pi := by
    rw [pow_succ]
    ring
  linarith only [hpi, hpow]

/-- Every real BBP coefficient is strictly positive. -/
theorem bbpCoeff_pos (j : ℕ) : 0 < bbpCoeff j := by
  rw [← cast_bbpCoeffRat]
  exact_mod_cast bbpCoeffRat_pos j

private theorem bbpCoeff_eq_posFractions (j : ℕ) :
    bbpCoeff j = 6 / ((8 * (j : ℝ) + 1) * (8 * j + 4)) +
      4 / ((8 * (j : ℝ) + 1) * (8 * j + 5)) +
      5 / ((8 * (j : ℝ) + 1) * (8 * j + 6)) := by
  have h1 : (8 * (j : ℝ) + 1) ≠ 0 := by positivity
  have h4 : (8 * (j : ℝ) + 4) ≠ 0 := by positivity
  have h5 : (8 * (j : ℝ) + 5) ≠ 0 := by positivity
  have h6 : (8 * (j : ℝ) + 6) ≠ 0 := by positivity
  unfold bbpCoeff
  field_simp
  ring

/-- The BBP coefficients are strictly decreasing. -/
theorem bbpCoeff_strictAnti : StrictAnti bbpCoeff := by
  intro i j hij
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  rw [bbpCoeff_eq_posFractions i, bbpCoeff_eq_posFractions j]
  have hterm (c a : ℝ) (hc : 0 < c) (ha : 0 < a) :
      c / ((8 * (j : ℝ) + 1) * (8 * j + a)) <
        c / ((8 * (i : ℝ) + 1) * (8 * i + a)) := by
    apply div_lt_div_of_pos_left hc (by positivity)
    exact mul_lt_mul (by linarith) (by linarith) (by positivity) (by positivity)
  exact add_lt_add
    (add_lt_add (hterm 6 4 (by norm_num) (by norm_num))
      (hterm 4 5 (by norm_num) (by norm_num)))
    (hterm 5 6 (by norm_num) (by norm_num))

/-- Every BBP tail is strictly positive. -/
theorem bbpTail_pos_exact (n : ℕ) : 0 < bbpTail n := by
  rw [bbpTail]
  exact (hasSum_bbpTail n).summable.tsum_pos
    (fun r => (div_pos (bbpCoeff_pos _) (by positivity)).le) 0
    (div_pos (bbpCoeff_pos _) (by positivity))

/-- The BBP tails are strictly decreasing. -/
theorem bbpTail_strictAnti : StrictAnti bbpTail := by
  intro m n hmn
  rw [bbpTail, bbpTail]
  refine (hasSum_bbpTail n).summable.tsum_lt_tsum (i := 0) ?_ ?_ (hasSum_bbpTail m).summable
  · intro r
    exact div_le_div_of_nonneg_right
      (bbpCoeff_strictAnti.antitone (by omega)) (by positivity)
  · exact div_lt_div_of_pos_right (bbpCoeff_strictAnti (by omega)) (by positivity)

/-- Every BBP tail is bounded above by the initial tail `bbpTail 0`. -/
theorem bbpTail_le_bbpTail_zero (n : ℕ) : bbpTail n ≤ bbpTail 0 :=
  bbpTail_strictAnti.antitone (Nat.zero_le n)

/-- The initial BBP tail equals `π - 47 / 15`. -/
theorem bbpTail_zero_eq : bbpTail 0 = Real.pi - 47 / 15 := by
  have h0 := pow_mul_pi_eq_bbpPartialSum_add_bbpTail 0
  have hp0 : bbpPartialSum 0 = 47 / 15 := by
    norm_num [bbpPartialSum, bbpCoeff]
  linarith only [h0, hp0]

/-- The initial BBP tail is strictly less than `1 / 120`. -/
theorem bbpTail_zero_lt_inv_120 : bbpTail 0 < 1 / 120 := by
  rw [bbpTail_zero_eq]
  linarith only [Real.pi_lt_d4]

/-- Every BBP tail lies strictly inside `(0, 1 / 120)`. -/
theorem bbpTail_mem_Ioo (n : ℕ) : bbpTail n ∈ Set.Ioo (0 : ℝ) (1 / 120) :=
  ⟨bbpTail_pos_exact n, (bbpTail_le_bbpTail_zero n).trans_lt bbpTail_zero_lt_inv_120⟩

/-- **Cycle 3 Theorem 4.2 (Exact-Forcing Altered-Seed Avoiding Countermodel):**
If the hexadecimal orbit of `ξ` stays in `[1 / 15, 14 / 15]`, then the exact-forcing BBP
recurrence initialized at `α = Int.fract ((ξ - Real.pi) / 16)` never wraps modulo `1`
and remains strictly inside `(1 / 18, 14 / 15)` for every positive step. -/
theorem bbpAlteredRecurrence_avoids_of_safe_orbit (ξ : ℝ)
    (hξ : ∀ n : ℕ, Int.fract ((16 : ℝ) ^ n * ξ) ∈ Set.Icc (1 / 15 : ℝ) (14 / 15))
    (n : ℕ) :
    bbpAlteredRecurrence (Int.fract ((ξ - Real.pi) / 16)) (n + 1) =
        Int.fract ((16 : ℝ) ^ n * ξ) - bbpTail n ∧
      bbpAlteredRecurrence (Int.fract ((ξ - Real.pi) / 16)) (n + 1) ∈
        Set.Ioo (1 / 18 : ℝ) (14 / 15) := by
  obtain ⟨hlo, hhi⟩ := hξ n
  obtain ⟨ht0, ht1⟩ := bbpTail_mem_Ioo n
  have hsub_lo : (1 / 18 : ℝ) < Int.fract ((16 : ℝ) ^ n * ξ) - bbpTail n := by linarith
  have hsub_hi : Int.fract ((16 : ℝ) ^ n * ξ) - bbpTail n < 14 / 15 := by linarith
  have heq : bbpAlteredRecurrence (Int.fract ((ξ - Real.pi) / 16)) (n + 1) =
      Int.fract ((16 : ℝ) ^ n * ξ) - bbpTail n := by
    rw [bbpAlteredRecurrence_shift_eq_fract]
    have hshift : Int.fract ((16 : ℝ) ^ n * ξ - bbpTail n) =
        Int.fract (Int.fract ((16 : ℝ) ^ n * ξ) - bbpTail n) := by
      apply Int.fract_eq_fract.mpr
      refine ⟨⌊(16 : ℝ) ^ n * ξ⌋, ?_⟩
      simp only [Int.fract]
      ring
    rw [hshift, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  exact ⟨heq, heq.symm ▸ ⟨hsub_lo, hsub_hi⟩⟩

/-- For any boundary-avoiding target `ξ`, the positive iterates of the altered-seed BBP
recurrence fail universal open-interval visitation. -/
theorem not_hitsOpenIntervals_bbpAlteredRecurrence_succ (ξ : ℝ)
    (hξ : ∀ n : ℕ, Int.fract ((16 : ℝ) ^ n * ξ) ∈ Set.Icc (1 / 15 : ℝ) (14 / 15)) :
    ¬ (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∃ n : ℕ,
        bbpAlteredRecurrence (Int.fract ((ξ - Real.pi) / 16)) (n + 1) ∈ Set.Ioo a b) := by
  intro hvisit
  obtain ⟨n, _, hlt⟩ := hvisit 0 (1 / 18) (by norm_num) (by norm_num) (by norm_num)
  have hmem := (bbpAlteredRecurrence_avoids_of_safe_orbit ξ hξ n).2
  linarith [hmem.1]

/-- For any boundary-avoiding target `ξ`, the full altered-seed BBP recurrence (including
index `0`) fails universal open-interval visitation. -/
theorem not_hitsOpenIntervals_bbpAlteredRecurrence (ξ : ℝ)
    (hξ : ∀ n : ℕ, Int.fract ((16 : ℝ) ^ n * ξ) ∈ Set.Icc (1 / 15 : ℝ) (14 / 15)) :
    ¬ (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∃ n : ℕ, bbpAlteredRecurrence (Int.fract ((ξ - Real.pi) / 16)) n ∈ Set.Ioo a b) := by
  intro hvisit
  obtain ⟨n₁, _, hlt₁⟩ := hvisit 0 (1 / 18) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n₂, hgt₂, _⟩ := hvisit (14 / 15) 1 (by norm_num) (by norm_num) (by norm_num)
  cases n₁ with
  | succ m₁ =>
    linarith [(bbpAlteredRecurrence_avoids_of_safe_orbit ξ hξ m₁).2.1]
  | zero =>
    cases n₂ with
    | succ m₂ =>
      linarith [(bbpAlteredRecurrence_avoids_of_safe_orbit ξ hξ m₂).2.2]
    | zero =>
      linarith

/-- The real value represented by a hexadecimal fractional digit stream `d : ℕ → ℕ`. -/
@[expose] noncomputable def hexSeries (d : ℕ → ℕ) : ℝ :=
  ∑' k : ℕ, (d k : ℝ) / (16 : ℝ) ^ (k + 1)

private theorem hasSum_const_div_pow_sixteen (c : ℝ) :
    HasSum (fun k : ℕ => c / (16 : ℝ) ^ (k + 1)) (c / 15) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (by norm_num : (1 / 16 : ℝ) < 1)).mul_left (c / 16)
  convert h using 1
  · funext k
    simp only [div_pow, one_pow, pow_succ]
    ring
  · ring

/-- Any bounded hexadecimal digit stream yields a summable series. -/
theorem summable_hexSeries_term (d : ℕ → ℕ) (b : ℕ) (hb : ∀ k, d k ≤ b) :
    Summable (fun k : ℕ => (d k : ℝ) / (16 : ℝ) ^ (k + 1)) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (hasSum_const_div_pow_sixteen (b : ℝ)).summable
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hb k)) (by positivity)

/-- If all digits of `d` lie in `[a, b]`, then `hexSeries d` lies in `[a / 15, b / 15]`. -/
theorem hexSeries_mem_Icc (d : ℕ → ℕ) (a b : ℕ) (hd : ∀ k, a ≤ d k ∧ d k ≤ b) :
    hexSeries d ∈ Set.Icc ((a : ℝ) / 15) ((b : ℝ) / 15) := by
  have hsum := summable_hexSeries_term d b (fun k => (hd k).2)
  have ha := hasSum_const_div_pow_sixteen (a : ℝ)
  have hb := hasSum_const_div_pow_sixteen (b : ℝ)
  constructor
  · rw [← ha.tsum_eq, hexSeries]
    exact ha.summable.tsum_le_tsum
      (fun k => div_le_div_of_nonneg_right (Nat.cast_le.mpr (hd k).1) (by positivity)) hsum
  · rw [← hb.tsum_eq, hexSeries]
    exact hsum.tsum_le_tsum
      (fun k => div_le_div_of_nonneg_right (Nat.cast_le.mpr (hd k).2) (by positivity)) hb.summable

/-- Shifting `hexSeries d` by `16 ^ n` shifts the digit stream by `n` modulo `1`,
provided all digits are at most `14`. -/
theorem fract_pow_mul_hexSeries_eq (d : ℕ → ℕ) (a b : ℕ) (hb : b ≤ 14)
    (hd : ∀ k, a ≤ d k ∧ d k ≤ b) (n : ℕ) :
    Int.fract ((16 : ℝ) ^ n * hexSeries d) = hexSeries (fun k => d (n + k)) := by
  have hsum := summable_hexSeries_term d b (fun k => (hd k).2)
  have htail := (hasSum_nat_add_iff' n).2 (hsum.hasSum.mul_left ((16 : ℝ) ^ n))
  have hshift :
      HasSum (fun r : ℕ => (d (n + r) : ℝ) / (16 : ℝ) ^ (r + 1))
        ((16 : ℝ) ^ n * hexSeries d -
          ∑ k ∈ Finset.range n, (16 : ℝ) ^ n * ((d k : ℝ) / (16 : ℝ) ^ (k + 1))) := by
    convert htail using 1
    · funext r
      have hi : r + n = n + r := Nat.add_comm r n
      rw [hi, Nat.add_assoc, pow_add]
      field_simp
      ring
    · rfl
  have hpref : (∑ k ∈ Finset.range n, (16 : ℝ) ^ n * ((d k : ℝ) / (16 : ℝ) ^ (k + 1))) =
      ((∑ k ∈ Finset.range n, d k * 16 ^ (n - (k + 1)) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      pow_sub₀ (16 : ℝ) (by norm_num : (16 : ℝ) ≠ 0) hkn]
    ring
  have heq : (16 : ℝ) ^ n * hexSeries d =
      ((∑ k ∈ Finset.range n, d k * 16 ^ (n - (k + 1)) : ℕ) : ℝ) +
        hexSeries (fun k => d (n + k)) := by
    have hts : hexSeries (fun k => d (n + k)) =
        (16 : ℝ) ^ n * hexSeries d -
          ((∑ k ∈ Finset.range n, d k * 16 ^ (n - (k + 1)) : ℕ) : ℝ) := by
      change (∑' r : ℕ, (d (n + r) : ℝ) / (16 : ℝ) ^ (r + 1)) = _
      rw [← hpref]
      exact hshift.tsum_eq
    linarith only [hts]
  have hmem := hexSeries_mem_Icc (fun k => d (n + k)) a b (fun k => hd (n + k))
  have hlo : (0 : ℝ) ≤ hexSeries (fun k => d (n + k)) :=
    le_trans (by positivity) hmem.1
  have hhi : hexSeries (fun k => d (n + k)) < 1 := by
    have hb' : (b : ℝ) ≤ 14 := Nat.cast_le.mpr hb
    linarith [hmem.2]
  rw [heq, show ((∑ k ∈ Finset.range n, d k * 16 ^ (n - (k + 1)) : ℕ) : ℝ) =
      (((∑ k ∈ Finset.range n, d k * 16 ^ (n - (k + 1)) : ℕ) : ℤ) : ℝ) by norm_cast,
    Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨hlo, hhi⟩]

/-- Every hexadecimal orbit point of a stream with digits in `[a, b]` (`b ≤ 14`) lies in
`[a / 15, b / 15]`. -/
theorem fract_pow_mul_hexSeries_mem_Icc (d : ℕ → ℕ) (a b : ℕ) (hb : b ≤ 14)
    (hd : ∀ k, a ≤ d k ∧ d k ≤ b) (n : ℕ) :
    Int.fract ((16 : ℝ) ^ n * hexSeries d) ∈ Set.Icc ((a : ℝ) / 15) ((b : ℝ) / 15) := by
  rw [fract_pow_mul_hexSeries_eq d a b hb hd n]
  exact hexSeries_mem_Icc (fun k => d (n + k)) a b (fun k => hd (n + k))

/-- Explicit binary Cantor family of hexadecimal numbers using only digits `2` and `3`. -/
@[expose] noncomputable def cantorHex (f : ℕ → Bool) : ℝ :=
  hexSeries (fun k => if f k then 3 else 2)

/-- The altered BBP seed associated to a binary Cantor sequence `f : ℕ → Bool`. -/
@[expose] noncomputable def cantorAlteredSeed (f : ℕ → Bool) : ℝ :=
  Int.fract ((cantorHex f - Real.pi) / 16)

/-- Every altered seed in the binary Cantor family lies in `[0, 1)`. -/
theorem cantorAlteredSeed_mem_Ico (f : ℕ → Bool) :
    cantorAlteredSeed f ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

private theorem cantorDigit_bounds (f : ℕ → Bool) (k : ℕ) :
    2 ≤ (if f k then 3 else 2) ∧ (if f k then 3 else 2) ≤ 3 := by
  cases f k <;> norm_num

/-- Every hexadecimal orbit point of `cantorHex f` lies in `[2 / 15, 3 / 15]`. -/
theorem fract_pow_mul_cantorHex_mem_Icc (f : ℕ → Bool) (n : ℕ) :
    Int.fract ((16 : ℝ) ^ n * cantorHex f) ∈ Set.Icc (2 / 15 : ℝ) (3 / 15) := by
  simpa only [cantorHex, Nat.cast_ofNat] using
    fract_pow_mul_hexSeries_mem_Icc (fun k => if f k then 3 else 2) 2 3 (by norm_num)
      (cantorDigit_bounds f) n

/-- Concrete witness of a hexadecimal orbit strictly avoiding the boundary strip. -/
theorem exists_safe_cantor_seed :
    ∃ ξ : ℝ,
      ∀ n : ℕ, Int.fract ((16 : ℝ) ^ n * ξ) ∈ Set.Ioo (1 / 15 : ℝ) (14 / 15) := by
  refine ⟨cantorHex (fun _ => false), fun n => ?_⟩
  obtain ⟨hlo, hhi⟩ := fract_pow_mul_cantorHex_mem_Icc (fun _ => false) n
  exact ⟨by linarith, by linarith⟩

/-- Distinct binary streams produce distinct values in the `{2, 3}` hexadecimal Cantor set. -/
theorem cantorHex_injective : Function.Injective cantorHex := by
  intro f g hfg
  by_contra hne
  obtain ⟨n, hfn⟩ := Function.ne_iff.mp hne
  have hshift_eq : cantorHex (fun k => f (n + k)) = cantorHex (fun k => g (n + k)) := by
    have hf := fract_pow_mul_hexSeries_eq (fun k => if f k then 3 else 2) 2 3 (by norm_num)
      (cantorDigit_bounds f) n
    have hg := fract_pow_mul_hexSeries_eq (fun k => if g k then 3 else 2) 2 3 (by norm_num)
      (cantorDigit_bounds g) n
    change hexSeries (fun k => if f (n + k) then 3 else 2) =
      hexSeries (fun k => if g (n + k) then 3 else 2)
    rw [← hf, ← hg]
    exact congrArg (fun x => Int.fract ((16 : ℝ) ^ n * x)) hfg
  have hsplit (h : ℕ → Bool) :
      cantorHex h =
        ((if h 0 then (3 : ℝ) else 2) + cantorHex (fun k => h (k + 1))) / 16 := by
    have hs := summable_hexSeries_term (fun k => if h k then 3 else 2) 3 (fun k =>
      (cantorDigit_bounds h k).2)
    unfold cantorHex hexSeries
    rw [hs.tsum_eq_zero_add]
    have htail :
        (∑' k : ℕ, ((if h (k + 1) then (3 : ℕ) else 2 : ℕ) : ℝ) /
            (16 : ℝ) ^ (k + 1 + 1)) =
          (∑' k : ℕ, ((if h (k + 1) then (3 : ℕ) else 2 : ℕ) : ℝ) /
            (16 : ℝ) ^ (k + 1)) / 16 := by
      rw [← tsum_div_const]
      congr 1
      funext k
      rw [pow_succ]
      ring
    rw [htail]
    cases h 0 <;> norm_num <;> ring
  have hmem_f := hexSeries_mem_Icc (fun k => if f (n + (k + 1)) then 3 else 2) 2 3
    (fun k => cantorDigit_bounds f (n + (k + 1)))
  have hmem_g := hexSeries_mem_Icc (fun k => if g (n + (k + 1)) then 3 else 2) 2 3
    (fun k => cantorDigit_bounds g (n + (k + 1)))
  rw [hsplit (fun k => f (n + k)), hsplit (fun k => g (n + k))] at hshift_eq
  simp only [Nat.add_zero] at hshift_eq
  have hmem_f' : cantorHex (fun k => f (n + (k + 1))) ∈ Set.Icc (2 / 15 : ℝ) (3 / 15) := by
    simpa only [cantorHex, Nat.cast_ofNat] using hmem_f
  have hmem_g' : cantorHex (fun k => g (n + (k + 1))) ∈ Set.Icc (2 / 15 : ℝ) (3 / 15) := by
    simpa only [cantorHex, Nat.cast_ofNat] using hmem_g
  cases hfn_eq : f n <;> cases hgn_eq : g n
  · exact hfn (hfn_eq.trans hgn_eq.symm)
  · simp only [hfn_eq, hgn_eq] at hshift_eq
    norm_num at hshift_eq
    linarith [hmem_f'.2, hmem_g'.1]
  · simp only [hfn_eq, hgn_eq] at hshift_eq
    norm_num at hshift_eq
    linarith [hmem_f'.1, hmem_g'.2]
  · exact hfn (hfn_eq.trans hgn_eq.symm)

/-- The binary Cantor family injects into distinct altered seeds in `[0, 1)`. -/
theorem cantorAlteredSeed_injective : Function.Injective cantorAlteredSeed := by
  intro f g hfg
  have hdiff : ∃ z : ℤ,
      (cantorHex f - Real.pi) / 16 - (cantorHex g - Real.pi) / 16 = z :=
    Int.fract_eq_fract.mp hfg
  obtain ⟨z, hz⟩ := hdiff
  have hmf := hexSeries_mem_Icc (fun k => if f k then 3 else 2) 2 3 (cantorDigit_bounds f)
  have hmg := hexSeries_mem_Icc (fun k => if g k then 3 else 2) 2 3 (cantorDigit_bounds g)
  have hmf' : cantorHex f ∈ Set.Icc (2 / 15 : ℝ) (3 / 15) := by
    simpa only [cantorHex, Nat.cast_ofNat] using hmf
  have hmg' : cantorHex g ∈ Set.Icc (2 / 15 : ℝ) (3 / 15) := by
    simpa only [cantorHex, Nat.cast_ofNat] using hmg
  have hz_lt : (z : ℝ) < 1 := by linarith [hmf'.2, hmg'.1]
  have hz_gt : (-1 : ℝ) < (z : ℝ) := by linarith [hmf'.1, hmg'.2]
  have hz_zero : z = 0 := by
    have h1 : z < 1 := by exact_mod_cast hz_lt
    have h2 : -1 < z := by exact_mod_cast hz_gt
    omega
  rw [hz_zero, Int.cast_zero] at hz
  exact cantorHex_injective (by linarith)

/-- Every orbit in the `{2, 3}` binary Cantor family stays strictly inside `(1 / 8, 1 / 5)`. -/
theorem bbpAlteredRecurrence_cantorAlteredSeed_mem_Ioo (f : ℕ → Bool) (n : ℕ) :
    bbpAlteredRecurrence (cantorAlteredSeed f) (n + 1) ∈ Set.Ioo (1 / 8 : ℝ) (1 / 5) := by
  have hsafe : ∀ m : ℕ, Int.fract ((16 : ℝ) ^ m * cantorHex f) ∈
      Set.Icc (1 / 15 : ℝ) (14 / 15) := fun m => by
    obtain ⟨hlo, hhi⟩ := fract_pow_mul_cantorHex_mem_Icc f m
    exact ⟨by linarith, by linarith⟩
  have heq := (bbpAlteredRecurrence_avoids_of_safe_orbit (cantorHex f) hsafe n).1
  obtain ⟨hlo, hhi⟩ := fract_pow_mul_cantorHex_mem_Icc f n
  obtain ⟨ht0, ht1⟩ := bbpTail_mem_Ioo n
  change bbpAlteredRecurrence (Int.fract ((cantorHex f - Real.pi) / 16)) (n + 1) ∈ _
  rw [heq]
  exact ⟨by linarith, by linarith⟩

/-- Every orbit in the `{2, 3}` binary Cantor family fails universal open-interval visitation. -/
theorem not_hitsOpenIntervals_cantorAlteredSeed (f : ℕ → Bool) :
    ¬ (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∃ n : ℕ, bbpAlteredRecurrence (cantorAlteredSeed f) n ∈ Set.Ioo a b) := by
  have hsafe : ∀ n : ℕ, Int.fract ((16 : ℝ) ^ n * cantorHex f) ∈
      Set.Icc (1 / 15 : ℝ) (14 / 15) := fun n => by
    obtain ⟨hlo, hhi⟩ := fract_pow_mul_cantorHex_mem_Icc f n
    exact ⟨by linarith, by linarith⟩
  exact not_hitsOpenIntervals_bbpAlteredRecurrence (cantorHex f) hsafe

/-- Unconditional concrete witness: there exists an explicit seed `α ∈ [0, 1)` whose
exact-BBP-forcing orbit stays inside `(1 / 18, 14 / 15)` at every positive step and fails
universal open-interval visitation. -/
theorem exists_altered_seed_avoiding_bbpRecurrence :
    ∃ α ∈ Set.Ico (0 : ℝ) 1,
      (∀ n : ℕ, bbpAlteredRecurrence α (n + 1) ∈ Set.Ioo (1 / 18 : ℝ) (14 / 15)) ∧
      ¬ (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        ∃ n : ℕ, bbpAlteredRecurrence α n ∈ Set.Ioo a b) := by
  let f : ℕ → Bool := fun _ => false
  refine ⟨cantorAlteredSeed f, cantorAlteredSeed_mem_Ico f, ?_,
    not_hitsOpenIntervals_cantorAlteredSeed f⟩
  intro n
  obtain ⟨hlo, hhi⟩ := bbpAlteredRecurrence_cantorAlteredSeed_mem_Ioo f n
  exact ⟨by linarith, by linarith⟩

end PiDisjunctivity
