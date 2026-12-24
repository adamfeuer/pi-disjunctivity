/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.BBP.RationalPrefix
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
Unconditional all-`n` `5`-adic non-cancellation for the actual BBP rational prefix
`bbpPartialSumRat`.

For every `n : ℕ`, letting `fiveExp n := Nat.log 5 (8 * n + 5)` be the largest `e ≥ 1`
with `5 ^ e ≤ 8 * n + 5`, the scaled prefix `5 ^ (fiveExp n) * bbpPartialSumRat n` is
`5`-integral with exact leading residue `-1` (when `2 * n + 1 < 5 ^ fiveExp n`) or `+1`
(when `5 ^ fiveExp n ≤ 2 * n + 1`) modulo `5`. In particular, `padicValRat 5 (bbpPartialSumRat n)
= -(fiveExp n : ℤ)`, `multiplicity 5 (bbpPartialSumRat n).den = fiveExp n`, and the prime `5`
never cancels (even partially) in `bbpPartialSumRat n`.

This module establishes an arithmetic property of the exact BBP partial sums and asserts no
visitation, equidistribution, or normality theorem.
-/

public section

namespace PiDisjunctivity

local instance prime5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The exact `5`-adic exponent threshold `max { e ≥ 1 | 5 ^ e ≤ 8 * n + 5 }`. -/
@[expose] def fiveExp (n : ℕ) : ℕ := Nat.log 5 (8 * n + 5)

/-- The `5`-adic exponent threshold is at least `1` for every `n`. -/
theorem fiveExp_pos (n : ℕ) : 1 ≤ fiveExp n :=
  Nat.le_log_of_pow_le (by norm_num) (by omega)

/-- By definition, `5 ^ fiveExp n ≤ 8 * n + 5`. -/
theorem pow_fiveExp_le (n : ℕ) : 5 ^ fiveExp n ≤ 8 * n + 5 :=
  Nat.pow_log_le_self 5 (by omega)

/-- By definition, `8 * n + 5 < 5 ^ (fiveExp n + 1)`. -/
theorem lt_pow_fiveExp_succ (n : ℕ) : 8 * n + 5 < 5 ^ (fiveExp n + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) (8 * n + 5)

private theorem five_le_pow_fiveExp (m : ℕ) : 5 ≤ 5 ^ fiveExp m := by
  calc
    5 = 5 ^ 1 := by norm_num
    _ ≤ 5 ^ fiveExp m := Nat.pow_le_pow_right (by norm_num) (fiveExp_pos m)

private theorem five_pow_mod_eight (k : ℕ) : 5 ^ k % 8 = 1 ∨ 5 ^ k % 8 = 5 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
      rw [pow_succ, Nat.mul_mod]
      omega

private theorem five_pow_mod_two (k : ℕ) : 5 ^ k % 2 = 1 := by
  have h := five_pow_mod_eight k
  omega

private theorem eight_mul_add_six_lt_pow_fiveExp_succ (n : ℕ) :
    8 * n + 6 < 5 ^ (fiveExp n + 1) := by
  have h1 := lt_pow_fiveExp_succ n
  have h2 := five_pow_mod_two (fiveExp n + 1)
  omega

private theorem fiveExp_succ_cases (n : ℕ) :
    fiveExp (n + 1) = fiveExp n ∨ fiveExp (n + 1) = fiveExp n + 1 := by
  have hle : fiveExp n ≤ fiveExp (n + 1) :=
    Nat.log_mono_right (by omega)
  have hlt : fiveExp (n + 1) < fiveExp n + 2 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    have h1 := lt_pow_fiveExp_succ n
    have h2 : 25 ≤ 5 ^ (fiveExp n + 1) := by
      have hp : 1 ≤ fiveExp n := fiveExp_pos n
      calc
        25 = 5 ^ 2 := by norm_num
        _ ≤ 5 ^ (fiveExp n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 5 ^ (fiveExp n + 2) = 5 ^ (fiveExp n + 1) * 5 := pow_succ 5 (fiveExp n + 1)
    omega
  omega

private theorem dvd_pow_fiveExp_cases {m d : ℕ} (hd0 : 0 < d)
    (hd : d < 5 ^ (fiveExp m + 1)) (hdiv : 5 ^ fiveExp m ∣ d) :
    d = 5 ^ fiveExp m ∨ d = 2 * 5 ^ fiveExp m ∨ d = 3 * 5 ^ fiveExp m ∨
      d = 4 * 5 ^ fiveExp m := by
  rcases hdiv with ⟨k, rfl⟩
  have hklt : k < 5 := by
    rw [pow_succ] at hd
    exact Nat.lt_of_mul_lt_mul_left hd
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left hd0
  interval_cases k <;> omega

private theorem not_pow_fiveExp_dvd_add_six (m : ℕ) :
    ¬ 5 ^ fiveExp m ∣ 8 * m + 6 := by
  intro hdiv
  have hc := dvd_pow_fiveExp_cases (by omega) (eight_mul_add_six_lt_pow_fiveExp_succ m) hdiv
  have hm := five_pow_mod_eight (fiveExp m)
  omega

private theorem pow_fiveExp_dvd_add_one_iff (m : ℕ) :
    5 ^ fiveExp m ∣ 8 * m + 1 ↔ 8 * m + 1 = 5 ^ fiveExp m := by
  constructor
  · intro hdiv
    have hlt : 8 * m + 1 < 5 ^ (fiveExp m + 1) := by
      have := lt_pow_fiveExp_succ m
      omega
    have hc := dvd_pow_fiveExp_cases (by omega) hlt hdiv
    have hm := five_pow_mod_eight (fiveExp m)
    omega
  · intro h
    rw [h]

private theorem pow_fiveExp_dvd_add_five_iff (m : ℕ) :
    5 ^ fiveExp m ∣ 8 * m + 5 ↔ 8 * m + 5 = 5 ^ fiveExp m := by
  constructor
  · intro hdiv
    have hc := dvd_pow_fiveExp_cases (by omega) (lt_pow_fiveExp_succ m) hdiv
    have hm := five_pow_mod_eight (fiveExp m)
    omega
  · intro h
    rw [h]

private theorem pow_fiveExp_dvd_add_four_iff (m : ℕ) :
    5 ^ fiveExp m ∣ 8 * m + 4 ↔ 2 * m + 1 = 5 ^ fiveExp m := by
  constructor
  · intro hdiv
    have hlt : 8 * m + 4 < 5 ^ (fiveExp m + 1) := by
      have := lt_pow_fiveExp_succ m
      omega
    have hc := dvd_pow_fiveExp_cases (by omega) hlt hdiv
    have hm := five_pow_mod_eight (fiveExp m)
    omega
  · intro h
    exact ⟨4, by omega⟩

private theorem bbpPartialSumRat_zero : bbpPartialSumRat 0 = 47 / 15 := by
  unfold bbpPartialSumRat bbpCoeffRat
  norm_num

private theorem bbpPartialSumRat_succ (n : ℕ) :
    bbpPartialSumRat (n + 1) = 16 * bbpPartialSumRat n + bbpCoeffRat (n + 1) := by
  unfold bbpPartialSumRat
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← mul_assoc, show n + 1 - j = (n - j) + 1 by omega, pow_succ']

/-- `q` is `5`-integral with residue `r` modulo `5`. -/
private def HasFiveRes (q : ℚ) (r : ZMod 5) : Prop :=
  ∃ (a : ℤ) (b : ℕ), ¬ 5 ∣ b ∧ q = (a : ℚ) / (b : ℚ) ∧
    (a : ZMod 5) = r * (b : ZMod 5)

private theorem not_dvd_five_mul {b₁ b₂ : ℕ} (h₁ : ¬ 5 ∣ b₁) (h₂ : ¬ 5 ∣ b₂) :
    ¬ 5 ∣ b₁ * b₂ := by
  intro h
  rcases (by norm_num : Nat.Prime 5).dvd_mul.mp h with h' | h'
  · exact h₁ h'
  · exact h₂ h'

private theorem nat_ne_zero_of_not_five_dvd {b : ℕ} (hb : ¬ 5 ∣ b) : b ≠ 0 := by
  intro h
  exact hb (by rw [h]; exact dvd_zero 5)

private theorem HasFiveRes.add {q₁ q₂ : ℚ} {r₁ r₂ : ZMod 5}
    (h₁ : HasFiveRes q₁ r₁) (h₂ : HasFiveRes q₂ r₂) :
    HasFiveRes (q₁ + q₂) (r₁ + r₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, hq₁, hr₁⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, hq₂, hr₂⟩
  have hb₁0 : (b₁ : ℚ) ≠ 0 := by exact_mod_cast nat_ne_zero_of_not_five_dvd hb₁
  have hb₂0 : (b₂ : ℚ) ≠ 0 := by exact_mod_cast nat_ne_zero_of_not_five_dvd hb₂
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, not_dvd_five_mul hb₁ hb₂, ?_, ?_⟩
  · rw [hq₁, hq₂]
    push_cast
    field_simp [hb₁0, hb₂0]
  · push_cast
    rw [hr₁, hr₂]
    ring

private theorem HasFiveRes.sub {q₁ q₂ : ℚ} {r₁ r₂ : ZMod 5}
    (h₁ : HasFiveRes q₁ r₁) (h₂ : HasFiveRes q₂ r₂) :
    HasFiveRes (q₁ - q₂) (r₁ - r₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, hq₁, hr₁⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, hq₂, hr₂⟩
  have hb₁0 : (b₁ : ℚ) ≠ 0 := by exact_mod_cast nat_ne_zero_of_not_five_dvd hb₁
  have hb₂0 : (b₂ : ℚ) ≠ 0 := by exact_mod_cast nat_ne_zero_of_not_five_dvd hb₂
  refine ⟨a₁ * b₂ - a₂ * b₁, b₁ * b₂, not_dvd_five_mul hb₁ hb₂, ?_, ?_⟩
  · rw [hq₁, hq₂]
    push_cast
    field_simp [hb₁0, hb₂0]
  · push_cast
    rw [hr₁, hr₂]
    ring

private theorem HasFiveRes.mul_nat {q : ℚ} {r : ZMod 5} (k : ℕ) (h : HasFiveRes q r) :
    HasFiveRes ((k : ℚ) * q) ((k : ZMod 5) * r) := by
  rcases h with ⟨a, b, hb, hq, hr⟩
  refine ⟨(k : ℤ) * a, b, hb, ?_, ?_⟩
  · rw [hq]
    push_cast
    ring
  · push_cast
    rw [hr]
    ring

private theorem HasFiveRes.of_int (z : ℤ) : HasFiveRes (z : ℚ) (z : ZMod 5) :=
  ⟨z, 1, by norm_num, by simp only [Nat.cast_one, div_one],
    by simp only [Nat.cast_one, mul_one]⟩

private theorem HasFiveRes.of_half : HasFiveRes ((1 : ℚ) / 2) 3 :=
  ⟨1, 2, by norm_num, by norm_num, by decide⟩

private theorem HasFiveRes.pow_five_mul_div_zero {e : ℕ} (a : ℤ) {b : ℕ}
    (hb : 0 < b) (hnd : ¬ 5 ^ e ∣ b) :
    HasFiveRes ((5 : ℚ) ^ e * ((a : ℚ) / (b : ℚ))) 0 := by
  set k := b.factorization 5
  set m := ordCompl[5] b
  have hb0 : b ≠ 0 := Nat.ne_of_gt hb
  have hfac : 5 ^ k * m = b := Nat.ordProj_mul_ordCompl_eq_self b 5
  have hm5 : ¬ 5 ∣ m := by
    have hcop : Nat.Coprime 5 m := Nat.coprime_ordCompl (by norm_num : Nat.Prime 5) hb0
    intro hd
    have h1 : 5 ∣ Nat.gcd 5 m := Nat.dvd_gcd dvd_rfl hd
    rw [hcop.gcd_eq_one] at h1
    omega
  have hke : k < e := by
    by_contra h
    apply hnd
    rw [← hfac]
    exact (Nat.pow_dvd_pow 5 (by omega)).trans (dvd_mul_right _ _)
  refine ⟨(5 : ℤ) ^ (e - k) * a, m, hm5, ?_, ?_⟩
  · have h5k : (5 : ℚ) ^ k ≠ 0 := by positivity
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast nat_ne_zero_of_not_five_dvd hm5
    have hbeq : (b : ℚ) = (5 : ℚ) ^ k * (m : ℚ) := by exact_mod_cast hfac.symm
    rw [hbeq, show e = k + (e - k) by omega, pow_add]
    push_cast
    field_simp [h5k, hm0]
    simp only [Nat.add_sub_cancel_left]
    ring
  · push_cast
    rw [show (5 : ZMod 5) = 0 by rfl, zero_pow (by omega : e - k ≠ 0), zero_mul, zero_mul]

private theorem exists_hasFiveRes_pow_five_mul_div {e : ℕ} (a : ℤ) {b : ℕ}
    (hb : 0 < b) (hblt : b < 5 ^ (e + 1)) :
    ∃ r : ZMod 5, HasFiveRes ((5 : ℚ) ^ e * ((a : ℚ) / (b : ℚ))) r := by
  set k := b.factorization 5
  set m := ordCompl[5] b
  have hb0 : b ≠ 0 := Nat.ne_of_gt hb
  have hfac : 5 ^ k * m = b := Nat.ordProj_mul_ordCompl_eq_self b 5
  have hm5 : ¬ 5 ∣ m := by
    have hcop : Nat.Coprime 5 m := Nat.coprime_ordCompl (by norm_num : Nat.Prime 5) hb0
    intro hd
    have h1 : 5 ∣ Nat.gcd 5 m := Nat.dvd_gcd dvd_rfl hd
    rw [hcop.gcd_eq_one] at h1
    omega
  have hke : k ≤ e := by
    by_contra h
    have hd : 5 ^ (e + 1) ∣ b := by
      rw [← hfac]
      exact (Nat.pow_dvd_pow 5 (by omega)).trans (dvd_mul_right _ _)
    exact (not_le_of_gt hblt) (Nat.le_of_dvd hb hd)
  have hmZ : (m : ZMod 5) ≠ 0 := by
    intro h
    exact hm5 ((ZMod.natCast_eq_zero_iff m 5).mp h)
  refine ⟨(((5 : ℤ) ^ (e - k) * a : ℤ) : ZMod 5) / (m : ZMod 5),
    (5 : ℤ) ^ (e - k) * a, m, hm5, ?_, ?_⟩
  · have h5k : (5 : ℚ) ^ k ≠ 0 := by positivity
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast nat_ne_zero_of_not_five_dvd hm5
    have hbeq : (b : ℚ) = (5 : ℚ) ^ k * (m : ℚ) := by exact_mod_cast hfac.symm
    rw [hbeq, show e = k + (e - k) by omega, pow_add]
    push_cast
    field_simp [h5k, hm0]
    simp only [Nat.add_sub_cancel_left]
    ring
  · exact (div_mul_cancel₀ _ hmZ).symm

private theorem mul_bbpCoeffRat_split (c : ℚ) (m : ℕ) :
    c * bbpCoeffRat m =
      c * ((4 : ℤ) / ((8 * m + 1 : ℕ) : ℚ))
      - c * ((2 : ℤ) / ((8 * m + 4 : ℕ) : ℚ))
      - c * ((1 : ℤ) / ((8 * m + 5 : ℕ) : ℚ))
      - c * ((1 : ℤ) / ((8 * m + 6 : ℕ) : ℚ)) := by
  unfold bbpCoeffRat
  push_cast
  ring

private theorem hasFiveRes_coeff_at_add_one {m : ℕ} (h1 : 8 * m + 1 = 5 ^ fiveExp m) :
    HasFiveRes ((5 : ℚ) ^ fiveExp m * bbpCoeffRat m) (-1) := by
  rw [mul_bbpCoeffRat_split]
  have h5pos := five_le_pow_fiveExp m
  have ht1 : HasFiveRes ((5 : ℚ) ^ fiveExp m * ((4 : ℤ) / ((8 * m + 1 : ℕ) : ℚ))) (-1) := by
    have hq : (5 : ℚ) ^ fiveExp m * ((4 : ℤ) / ((8 * m + 1 : ℕ) : ℚ)) = (4 : ℤ) := by
      have hcast : ((8 * m + 1 : ℕ) : ℚ) = (5 : ℚ) ^ fiveExp m := by exact_mod_cast h1
      have h5 : (5 : ℚ) ^ fiveExp m ≠ 0 := by positivity
      rw [hcast]
      field_simp [h5]
    rw [hq]
    simpa only [show ((4 : ℤ) : ZMod 5) = -1 by decide] using HasFiveRes.of_int 4
  have ht4 : HasFiveRes ((5 : ℚ) ^ fiveExp m * ((2 : ℤ) / ((8 * m + 4 : ℕ) : ℚ))) 0 :=
    HasFiveRes.pow_five_mul_div_zero 2 (by omega)
      (by rw [pow_fiveExp_dvd_add_four_iff]; omega)
  have ht5 : HasFiveRes ((5 : ℚ) ^ fiveExp m * ((1 : ℤ) / ((8 * m + 5 : ℕ) : ℚ))) 0 :=
    HasFiveRes.pow_five_mul_div_zero 1 (by omega)
      (by rw [pow_fiveExp_dvd_add_five_iff]; omega)
  have ht6 : HasFiveRes ((5 : ℚ) ^ fiveExp m * ((1 : ℤ) / ((8 * m + 6 : ℕ) : ℚ))) 0 :=
    HasFiveRes.pow_five_mul_div_zero 1 (by omega) (not_pow_fiveExp_dvd_add_six m)
  simpa only [sub_zero] using ((ht1.sub ht4).sub ht5).sub ht6

private theorem hasFiveRes_coeff_at_add_five {m : ℕ} (h5 : 8 * m + 5 = 5 ^ fiveExp m) :
    HasFiveRes ((5 : ℚ) ^ fiveExp m * bbpCoeffRat m) (-1) := by
  rw [mul_bbpCoeffRat_split]
  have ht1 : HasFiveRes ((5 : ℚ) ^ fiveExp m * ((4 : ℤ) / ((8 * m + 1 : ℕ) : ℚ))) 0 :=
    HasFiveRes.pow_five_mul_div_zero 4 (by omega)
      (by rw [pow_fiveExp_dvd_add_one_iff]; omega)
  have ht4 : HasFiveRes ((5 : ℚ) ^ fiveExp m * ((2 : ℤ) / ((8 * m + 4 : ℕ) : ℚ))) 0 :=
    HasFiveRes.pow_five_mul_div_zero 2 (by omega)
      (by rw [pow_fiveExp_dvd_add_four_iff]; omega)
  have ht5 : HasFiveRes ((5 : ℚ) ^ fiveExp m * ((1 : ℤ) / ((8 * m + 5 : ℕ) : ℚ))) 1 := by
    have hq : (5 : ℚ) ^ fiveExp m * ((1 : ℤ) / ((8 * m + 5 : ℕ) : ℚ)) = (1 : ℤ) := by
      have hcast : ((8 * m + 5 : ℕ) : ℚ) = (5 : ℚ) ^ fiveExp m := by exact_mod_cast h5
      have h5p : (5 : ℚ) ^ fiveExp m ≠ 0 := by positivity
      rw [hcast]
      field_simp [h5p]
    rw [hq]
    simpa only [Int.cast_one] using HasFiveRes.of_int 1
  have ht6 : HasFiveRes ((5 : ℚ) ^ fiveExp m * ((1 : ℤ) / ((8 * m + 6 : ℕ) : ℚ))) 0 :=
    HasFiveRes.pow_five_mul_div_zero 1 (by omega) (not_pow_fiveExp_dvd_add_six m)
  simpa only [sub_zero, zero_sub] using ((ht1.sub ht4).sub ht5).sub ht6

private theorem hasFiveRes_coeff_at_add_four {m : ℕ} (h4 : 2 * m + 1 = 5 ^ fiveExp m) :
    HasFiveRes ((5 : ℚ) ^ fiveExp m * bbpCoeffRat m) 2 := by
  rw [mul_bbpCoeffRat_split]
  have h5pos := five_le_pow_fiveExp m
  have ht1 : HasFiveRes ((5 : ℚ) ^ fiveExp m * ((4 : ℤ) / ((8 * m + 1 : ℕ) : ℚ))) 0 :=
    HasFiveRes.pow_five_mul_div_zero 4 (by omega)
      (by rw [pow_fiveExp_dvd_add_one_iff]; omega)
  have ht4 : HasFiveRes ((5 : ℚ) ^ fiveExp m * ((2 : ℤ) / ((8 * m + 4 : ℕ) : ℚ))) 3 := by
    have hq : (5 : ℚ) ^ fiveExp m * ((2 : ℤ) / ((8 * m + 4 : ℕ) : ℚ)) = (1 : ℚ) / 2 := by
      have hcast : ((8 * m + 4 : ℕ) : ℚ) = 4 * (5 : ℚ) ^ fiveExp m := by
        have : 8 * m + 4 = 4 * 5 ^ fiveExp m := by omega
        exact_mod_cast this
      have h5p : (5 : ℚ) ^ fiveExp m ≠ 0 := by positivity
      rw [hcast]
      field_simp [h5p]
      ring
    rw [hq]
    exact HasFiveRes.of_half
  have ht5 : HasFiveRes ((5 : ℚ) ^ fiveExp m * ((1 : ℤ) / ((8 * m + 5 : ℕ) : ℚ))) 0 :=
    HasFiveRes.pow_five_mul_div_zero 1 (by omega)
      (by rw [pow_fiveExp_dvd_add_five_iff]; omega)
  have ht6 : HasFiveRes ((5 : ℚ) ^ fiveExp m * ((1 : ℤ) / ((8 * m + 6 : ℕ) : ℚ))) 0 :=
    HasFiveRes.pow_five_mul_div_zero 1 (by omega) (not_pow_fiveExp_dvd_add_six m)
  have hres : ((0 : ZMod 5) - 3 - 0 - 0) = 2 := by decide
  rw [← hres]
  exact ((ht1.sub ht4).sub ht5).sub ht6

private theorem hasFiveRes_coeff_nonpole {m : ℕ}
    (h1 : 8 * m + 1 ≠ 5 ^ fiveExp m) (h4 : 2 * m + 1 ≠ 5 ^ fiveExp m)
    (h5 : 8 * m + 5 ≠ 5 ^ fiveExp m) :
    HasFiveRes ((5 : ℚ) ^ fiveExp m * bbpCoeffRat m) 0 := by
  rw [mul_bbpCoeffRat_split]
  have ht1 : HasFiveRes ((5 : ℚ) ^ fiveExp m * ((4 : ℤ) / ((8 * m + 1 : ℕ) : ℚ))) 0 :=
    HasFiveRes.pow_five_mul_div_zero 4 (by omega)
      (by rw [pow_fiveExp_dvd_add_one_iff]; exact h1)
  have ht4 : HasFiveRes ((5 : ℚ) ^ fiveExp m * ((2 : ℤ) / ((8 * m + 4 : ℕ) : ℚ))) 0 :=
    HasFiveRes.pow_five_mul_div_zero 2 (by omega)
      (by rw [pow_fiveExp_dvd_add_four_iff]; exact h4)
  have ht5 : HasFiveRes ((5 : ℚ) ^ fiveExp m * ((1 : ℤ) / ((8 * m + 5 : ℕ) : ℚ))) 0 :=
    HasFiveRes.pow_five_mul_div_zero 1 (by omega)
      (by rw [pow_fiveExp_dvd_add_five_iff]; exact h5)
  have ht6 : HasFiveRes ((5 : ℚ) ^ fiveExp m * ((1 : ℤ) / ((8 * m + 6 : ℕ) : ℚ))) 0 :=
    HasFiveRes.pow_five_mul_div_zero 1 (by omega) (not_pow_fiveExp_dvd_add_six m)
  simpa only [sub_zero] using ((ht1.sub ht4).sub ht5).sub ht6

private theorem hasFiveRes_bbpPartialSumRat (n : ℕ) :
    HasFiveRes ((5 : ℚ) ^ fiveExp n * bbpPartialSumRat n)
      (if 2 * n + 1 < 5 ^ fiveExp n then (-1 : ZMod 5) else 1) := by
  induction n with
  | zero =>
      have h0 : fiveExp 0 = 1 := by
        unfold fiveExp
        norm_num
      rw [h0, bbpPartialSumRat_zero]
      simp only [Nat.mul_zero, zero_add, pow_one, show (1 : ℕ) < 5 by norm_num, ↓reduceIte]
      exact ⟨47, 3, by norm_num, by norm_num, by decide⟩
  | succ n ih =>
      rw [bbpPartialSumRat_succ, mul_add]
      rcases fiveExp_succ_cases n with heq | hsucc
      · -- Same 5-adic exponent: `fiveExp (n + 1) = fiveExp n`.
        have hprev_eq :
            (5 : ℚ) ^ fiveExp (n + 1) * (16 * bbpPartialSumRat n) =
              ((16 : ℕ) : ℚ) * ((5 : ℚ) ^ fiveExp n * bbpPartialSumRat n) := by
          rw [heq]
          push_cast
          ring
        have hprev : HasFiveRes ((5 : ℚ) ^ fiveExp (n + 1) * (16 * bbpPartialSumRat n))
            (if 2 * n + 1 < 5 ^ fiveExp n then (-1 : ZMod 5) else 1) := by
          rw [hprev_eq]
          simpa only [show ((16 : ℕ) : ZMod 5) = 1 by decide, one_mul] using ih.mul_nat 16
        have hle_n : 5 ^ fiveExp (n + 1) ≤ 8 * n + 5 := by
          rw [heq]
          exact pow_fiveExp_le n
        by_cases hmid : 2 * (n + 1) + 1 = 5 ^ fiveExp (n + 1)
        · have hlt_n : 2 * n + 1 < 5 ^ fiveExp n := by
            rw [heq] at hmid
            omega
          have hnotlt : ¬ 2 * (n + 1) + 1 < 5 ^ fiveExp (n + 1) := by omega
          simp only [hlt_n, ↓reduceIte] at hprev
          simp only [hnotlt, ↓reduceIte]
          have hadd := hprev.add (hasFiveRes_coeff_at_add_four hmid)
          simpa only [show (-1 : ZMod 5) + 2 = 1 by decide] using hadd
        · have hiff : 2 * (n + 1) + 1 < 5 ^ fiveExp (n + 1) ↔ 2 * n + 1 < 5 ^ fiveExp n := by
            have hodd := five_pow_mod_two (fiveExp n)
            rw [heq] at hmid ⊢
            omega
          have hcoeff : HasFiveRes ((5 : ℚ) ^ fiveExp (n + 1) * bbpCoeffRat (n + 1)) 0 :=
            hasFiveRes_coeff_nonpole (by omega) hmid (by omega)
          have hadd := hprev.add hcoeff
          simpa only [add_zero, hiff] using hadd
      · -- New 5-power entry: `fiveExp (n + 1) = fiveExp n + 1`.
        have hprev_eq :
            (5 : ℚ) ^ fiveExp (n + 1) * (16 * bbpPartialSumRat n) =
              ((80 : ℕ) : ℚ) * ((5 : ℚ) ^ fiveExp n * bbpPartialSumRat n) := by
          rw [hsucc, pow_succ]
          push_cast
          ring
        have hprev : HasFiveRes ((5 : ℚ) ^ fiveExp (n + 1) * (16 * bbpPartialSumRat n)) 0 := by
          rw [hprev_eq]
          simpa only [show ((80 : ℕ) : ZMod 5) = 0 by decide, zero_mul] using ih.mul_nat 80
        have hgt : 8 * n + 5 < 5 ^ fiveExp (n + 1) := by
          rw [hsucc]
          exact lt_pow_fiveExp_succ n
        have hle : 5 ^ fiveExp (n + 1) ≤ 8 * (n + 1) + 5 := pow_fiveExp_le (n + 1)
        have hmod := five_pow_mod_eight (fiveExp (n + 1))
        have hlt_mid : 2 * (n + 1) + 1 < 5 ^ fiveExp (n + 1) := by omega
        simp only [hlt_mid, ↓reduceIte]
        have hcoeff : HasFiveRes ((5 : ℚ) ^ fiveExp (n + 1) * bbpCoeffRat (n + 1)) (-1) := by
          rcases hmod with h1 | h5
          · exact hasFiveRes_coeff_at_add_one (by omega)
          · exact hasFiveRes_coeff_at_add_five (by omega)
        simpa only [zero_add] using hprev.add hcoeff

/-- **Cycle 9 Theorem 1.1 (Leading `5`-adic residue).** For every `n : ℕ`, the scaled BBP
prefix `5 ^ fiveExp n * bbpPartialSumRat n` is `5`-integral and has exact leading residue `-1`
modulo `5` when `2 * n + 1 < 5 ^ fiveExp n`, and `+1` modulo `5` when
`5 ^ fiveExp n ≤ 2 * n + 1`. -/
theorem bbpPartialSumRat_five_leading_residue (n : ℕ) :
    ∃ (a : ℤ) (b : ℕ), ¬ 5 ∣ b ∧
      (5 : ℚ) ^ fiveExp n * bbpPartialSumRat n = (a : ℚ) / (b : ℚ) ∧
      (a : ZMod 5) =
        (if 2 * n + 1 < 5 ^ fiveExp n then (-1 : ZMod 5) else 1) * (b : ZMod 5) :=
  hasFiveRes_bbpPartialSumRat n

/-- Reduced-fraction form of the leading `5`-adic residue theorem. -/
theorem bbpPartialSumRat_five_leading_residue_reduced (n : ℕ) :
    let q : ℚ := (5 : ℚ) ^ fiveExp n * bbpPartialSumRat n
    ¬ 5 ∣ q.den ∧
      (q.num : ZMod 5) =
        (if 2 * n + 1 < 5 ^ fiveExp n then (-1 : ZMod 5) else 1) * (q.den : ZMod 5) := by
  intro q
  rcases bbpPartialSumRat_five_leading_residue n with ⟨a, b, hb, hq, hres⟩
  have hb0 : b ≠ 0 := nat_ne_zero_of_not_five_dvd hb
  have hdvd : q.den ∣ b := by
    apply Int.natCast_dvd_natCast.mp
    have hq' : q = (a : ℚ) / (b : ℚ) := hq
    rw [hq']
    simpa only [Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd a (b : ℤ)
  have hqden : ¬ 5 ∣ q.den := fun h => hb (h.trans hdvd)
  refine ⟨hqden, ?_⟩
  have hmulQ : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
    rw [Rat.num_div_den]
    exact hq
  have hqden0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hb0Q : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
  have hmulZ : q.num * (b : ℤ) = a * (q.den : ℤ) := by
    have hQ : ((q.num * (b : ℤ) : ℤ) : ℚ) = ((a * (q.den : ℤ) : ℤ) : ℚ) := by
      push_cast
      field_simp [hqden0, hb0Q] at hmulQ
      linarith
    exact_mod_cast hQ
  have hZ : (q.num : ZMod 5) * (b : ZMod 5) = (a : ZMod 5) * (q.den : ZMod 5) := by
    have := congrArg (fun x : ℤ => (x : ZMod 5)) hmulZ
    simpa only [Int.cast_mul, Int.cast_natCast] using this
  have hbZ : (b : ZMod 5) ≠ 0 := by
    intro h0
    exact hb ((ZMod.natCast_eq_zero_iff b 5).mp h0)
  rw [hres] at hZ
  apply mul_right_cancel₀ hbZ
  calc
    (q.num : ZMod 5) * (b : ZMod 5) =
        ((if 2 * n + 1 < 5 ^ fiveExp n then (-1 : ZMod 5) else 1) * (b : ZMod 5)) *
          (q.den : ZMod 5) := hZ
    _ = ((if 2 * n + 1 < 5 ^ fiveExp n then (-1 : ZMod 5) else 1) * (q.den : ZMod 5)) *
          (b : ZMod 5) := by ring

private theorem HasFiveRes.padicValRat_eq_zero {q : ℚ} {r : ZMod 5}
    (h : HasFiveRes q r) (hr : r ≠ 0) :
    padicValRat 5 q = 0 := by
  rcases h with ⟨a, b, hb, hq, hres⟩
  have hbZ : (b : ZMod 5) ≠ 0 := by
    intro h0
    exact hb ((ZMod.natCast_eq_zero_iff b 5).mp h0)
  have haZ : (a : ZMod 5) ≠ 0 := by
    rw [hres]
    exact mul_ne_zero hr hbZ
  have ha5 : ¬ (5 : ℤ) ∣ a := by
    intro hd
    exact haZ ((ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mpr hd)
  have ha0 : a ≠ 0 := by
    intro h0
    exact ha5 (by rw [h0]; exact dvd_zero 5)
  have hb0 : b ≠ 0 := nat_ne_zero_of_not_five_dvd hb
  have ha_abs : ¬ 5 ∣ a.natAbs := by
    intro hd
    exact ha5 (Int.natCast_dvd.mpr hd)
  rw [hq, padicValRat.div (by exact_mod_cast ha0) (by exact_mod_cast hb0),
    padicValRat.of_int, padicValRat.of_nat,
    padicValInt, multiplicity_eq_zero_of_not_dvd ha_abs,
    multiplicity_eq_zero_of_not_dvd hb]
  simp only [Nat.cast_zero, sub_self]

private theorem padicValRat_five_of_hasFiveRes {q : ℚ} {e : ℕ} {r : ZMod 5}
    (hq0 : q ≠ 0) (h : HasFiveRes ((5 : ℚ) ^ e * q) r) (hr : r ≠ 0) :
    padicValRat 5 q = -(e : ℤ) := by
  have hv := h.padicValRat_eq_zero hr
  have h5e : (5 : ℚ) ^ e ≠ 0 := by positivity
  rw [padicValRat.mul h5e hq0, padicValRat.pow,
    show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num,
    padicValRat.self (by norm_num : 1 < 5), mul_one] at hv
  omega

/-- **Cycle 9 Theorem 1.1 (`5`-adic valuation).** For every `n : ℕ`,
`padicValRat 5 (bbpPartialSumRat n) = -(fiveExp n : ℤ)`. -/
theorem bbpPartialSumRat_padicValRat_five (n : ℕ) :
    padicValRat 5 (bbpPartialSumRat n) = -(fiveExp n : ℤ) := by
  refine padicValRat_five_of_hasFiveRes (ne_of_gt (bbpPartialSumRat_pos n))
    (hasFiveRes_bbpPartialSumRat n) ?_
  split_ifs <;> decide

private theorem den_multiplicity_five_of_padicValRat {q : ℚ} {e : ℕ}
    (he : 0 < e) (hv : padicValRat 5 q = -(e : ℤ)) :
    multiplicity 5 q.den = e := by
  have hz := Rat.num_or_den_zero_padicVal q (by norm_num : Nat.Prime 5)
  unfold padicValRat at hv
  rcases hz with hn | hd
  · rw [hn] at hv
    omega
  · rw [hd] at hv
    omega

/-- **Cycle 9 Theorem 1.1 (`multiplicity` of `5` in the reduced denominator).**
For every `n : ℕ`, `multiplicity 5 (bbpPartialSumRat n).den = fiveExp n`. -/
theorem bbpPartialSumRat_den_multiplicity_five (n : ℕ) :
    multiplicity 5 (bbpPartialSumRat n).den = fiveExp n :=
  den_multiplicity_five_of_padicValRat (fiveExp_pos n) (bbpPartialSumRat_padicValRat_five n)

/-- **Cycle 9 Theorem 1.1 (`padicValNat` of `5` in the reduced denominator).**
For every `n : ℕ`, `padicValNat 5 (bbpPartialSumRat n).den = fiveExp n`. -/
theorem bbpPartialSumRat_den_padicValNat_five (n : ℕ) :
    padicValNat 5 (bbpPartialSumRat n).den = fiveExp n := by
  rw [Nat.padicValNat_def]
  exact bbpPartialSumRat_den_multiplicity_five n

private theorem den_padicValNat_five_le_of_hasFiveRes {q : ℚ} {e : ℕ} {r : ZMod 5}
    (h : HasFiveRes ((5 : ℚ) ^ e * q) r) :
    padicValNat 5 q.den ≤ e := by
  rcases h with ⟨a, b, hb, hq, _⟩
  have hb0 : b ≠ 0 := nat_ne_zero_of_not_five_dvd hb
  have hq' : q = (a : ℚ) / (((5 ^ e * b : ℕ) : ℚ)) := by
    have h5e : (5 : ℚ) ^ e ≠ 0 := by positivity
    have hmul : q = ((5 : ℚ) ^ e * q) / (5 : ℚ) ^ e := by field_simp [h5e]
    rw [hmul, hq]
    push_cast
    ring
  have hdvd : q.den ∣ 5 ^ e * b := by
    apply Int.natCast_dvd_natCast.mp
    rw [hq']
    simpa only [Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd a ((5 ^ e * b : ℕ) : ℤ)
  rw [Nat.padicValNat_def]
  have h5b0 : 5 ^ e * b ≠ 0 := by positivity
  have hle : multiplicity 5 q.den ≤ multiplicity 5 (5 ^ e * b) := by
    by_contra hlt
    have hd : 5 ^ (multiplicity 5 (5 ^ e * b) + 1) ∣ q.den :=
      (multiplicity_dvd_iff_le (p := 5) (Nat.ne_of_gt q.den_pos)).mpr (by omega)
    have hle2 := (multiplicity_dvd_iff_le (p := 5) h5b0).mp (hd.trans hdvd)
    omega
  rw [Nat.multiplicity_mul (by positivity) hb0, Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd hb, add_zero] at hle
  exact hle

/-- **Cycle 9 Theorem 1.1 (Zero `5`-adic cancellation).** For every `n : ℕ` and every `j ≤ n`,
the `5`-adic valuation of `(bbpCoeffRat j).den` never exceeds that of `(bbpPartialSumRat n).den`. -/
theorem bbpPartialSumRat_five_no_cancellation (n : ℕ) :
    ∀ j ≤ n, padicValNat 5 (bbpCoeffRat j).den ≤ padicValNat 5 (bbpPartialSumRat n).den := by
  intro j hj
  rw [bbpPartialSumRat_den_padicValNat_five n]
  have h6 : 8 * j + 6 < 5 ^ (fiveExp n + 1) := by
    have := eight_mul_add_six_lt_pow_fiveExp_succ n
    omega
  obtain ⟨r₁, ht1⟩ := exists_hasFiveRes_pow_five_mul_div (e := fiveExp n) 4 (b := 8 * j + 1)
    (by omega) (by omega)
  obtain ⟨r₄, ht4⟩ := exists_hasFiveRes_pow_five_mul_div (e := fiveExp n) 2 (b := 8 * j + 4)
    (by omega) (by omega)
  obtain ⟨r₅, ht5⟩ := exists_hasFiveRes_pow_five_mul_div (e := fiveExp n) 1 (b := 8 * j + 5)
    (by omega) (by omega)
  obtain ⟨r₆, ht6⟩ := exists_hasFiveRes_pow_five_mul_div (e := fiveExp n) 1 (b := 8 * j + 6)
    (by omega) h6
  have hsum : HasFiveRes ((5 : ℚ) ^ fiveExp n * bbpCoeffRat j) (r₁ - r₄ - r₅ - r₆) := by
    rw [mul_bbpCoeffRat_split]
    exact ((ht1.sub ht4).sub ht5).sub ht6
  exact den_padicValNat_five_le_of_hasFiveRes hsum

/-- The `5`-adic valuation of `(bbpPartialSumRat n).den` equals the exact maximum
`sup_{j ≤ n} v_5((bbpCoeffRat j).den)`. -/
theorem bbpPartialSumRat_den_padicValNat_five_eq_sup (n : ℕ) :
    (Finset.range (n + 1)).sup (fun j => padicValNat 5 (bbpCoeffRat j).den) =
      padicValNat 5 (bbpPartialSumRat n).den := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    exact bbpPartialSumRat_five_no_cancellation n j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  · rw [bbpPartialSumRat_den_padicValNat_five n]
    have hpow_le : 5 ^ fiveExp n ≤ 8 * n + 5 := pow_fiveExp_le n
    have h5pos := five_le_pow_fiveExp n
    rcases five_pow_mod_eight (fiveExp n) with h1 | h5
    · let j₀ := (5 ^ fiveExp n - 1) / 8
      have hj₀_eq : 8 * j₀ + 1 = 5 ^ fiveExp n := by omega
      have hj₀_le : j₀ ≤ n := by omega
      have hj₀_exp : fiveExp j₀ = fiveExp n := by
        change Nat.log 5 (8 * j₀ + 5) = fiveExp n
        have hlt : 8 * j₀ + 5 < 5 ^ (fiveExp n + 1) := by
          have hmul : 5 ^ (fiveExp n + 1) = 5 ^ fiveExp n * 5 := pow_succ 5 (fiveExp n)
          omega
        exact Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩) |>.mpr ⟨by omega, hlt⟩
      have hres : HasFiveRes ((5 : ℚ) ^ fiveExp j₀ * bbpCoeffRat j₀) (-1) :=
        hasFiveRes_coeff_at_add_one (by rw [hj₀_exp]; exact hj₀_eq)
      have hv : padicValRat 5 (bbpCoeffRat j₀) = -(fiveExp j₀ : ℤ) :=
        padicValRat_five_of_hasFiveRes (ne_of_gt (bbpCoeffRat_pos j₀)) hres (by decide)
      have hden : padicValNat 5 (bbpCoeffRat j₀).den = fiveExp n := by
        rw [Nat.padicValNat_def,
          den_multiplicity_five_of_padicValRat (fiveExp_pos j₀) hv, hj₀_exp]
      calc
        fiveExp n = padicValNat 5 (bbpCoeffRat j₀).den := hden.symm
        _ ≤ (Finset.range (n + 1)).sup (fun j => padicValNat 5 (bbpCoeffRat j).den) :=
          Finset.le_sup (f := fun j => padicValNat 5 (bbpCoeffRat j).den)
            (Finset.mem_range.mpr (by omega))
    · let j₀ := (5 ^ fiveExp n - 5) / 8
      have hj₀_eq : 8 * j₀ + 5 = 5 ^ fiveExp n := by omega
      have hj₀_le : j₀ ≤ n := by omega
      have hj₀_exp : fiveExp j₀ = fiveExp n := by
        change Nat.log 5 (8 * j₀ + 5) = fiveExp n
        rw [hj₀_eq]
        exact Nat.log_pow (by norm_num) (fiveExp n)
      have hres : HasFiveRes ((5 : ℚ) ^ fiveExp j₀ * bbpCoeffRat j₀) (-1) :=
        hasFiveRes_coeff_at_add_five (by rw [hj₀_exp]; exact hj₀_eq)
      have hv : padicValRat 5 (bbpCoeffRat j₀) = -(fiveExp j₀ : ℤ) :=
        padicValRat_five_of_hasFiveRes (ne_of_gt (bbpCoeffRat_pos j₀)) hres (by decide)
      have hden : padicValNat 5 (bbpCoeffRat j₀).den = fiveExp n := by
        rw [Nat.padicValNat_def,
          den_multiplicity_five_of_padicValRat (fiveExp_pos j₀) hv, hj₀_exp]
      calc
        fiveExp n = padicValNat 5 (bbpCoeffRat j₀).den := hden.symm
        _ ≤ (Finset.range (n + 1)).sup (fun j => padicValNat 5 (bbpCoeffRat j).den) :=
          Finset.le_sup (f := fun j => padicValNat 5 (bbpCoeffRat j).den)
            (Finset.mem_range.mpr (by omega))

end PiDisjunctivity
