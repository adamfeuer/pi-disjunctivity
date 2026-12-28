/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.Definitions
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import PiDisjunctivity.Cylinders
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic

/-!
Global `C^r(ℤ₂)` exact `2`-adic isometry countermodels with odd `3`-power polynomial
denominators, strict `K`-monotonicity, exact BBP decay, and permanent interval avoidance
(global `C^r(ℤ₂)` isometry countermodel).

For every `r : ℕ`, `K : ℕ` (`1 ≤ K`), and binary stream `b : ℕ → Bool`, recursive
nearest-integer Mahler interpolation on the polynomial mesh
`s_n = 2 ^ mahlerV r n / 3 ^ mahlerE r K n` produces a rational forcing `mahlerG r K b`
whose zero-initialized base-`16` orbit `mahlerOrbit r K b` stays permanently in
`[112 / 585, 4 / 15)` while realizing the non-disjunctive target `twoAdicXi K b`.

This module establishes standalone properties of smooth `2`-adic countermodels and asserts no
visitation, normality, or disjunctivity claim for `Real.pi` or `PiHexadecimalDisjunctivity`.
-/

public section

namespace PiDisjunctivity

local instance prime2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩

/-! ### Parameters and recursive Mahler-series construction -/

/-- Base BBP-like rational tail sequence `t_n = 1 / ((8n + 1)(8n + 5))`. -/
@[expose] def twoAdicBaseTRat (n : ℕ) : ℚ :=
  1 / ((8 * (n : ℚ) + 1) * (8 * (n : ℚ) + 5))

/-- Base forcing sequence `f_n = 16 t_n - t_{n + 1}`. -/
@[expose] def twoAdicBaseFRat (n : ℕ) : ℚ :=
  16 * twoAdicBaseTRat n - twoAdicBaseTRat (n + 1)

/-- Initial base forcing value `b_0 = f_0 = 1867 / 585`. -/
@[expose] def twoAdicBaseB0 : ℚ :=
  twoAdicBaseFRat 0

/-- Tail cutoff `m₀(K)` ensuring `1 / (15 * 16 ^ (m₀ - 1)) < 1 / (1700 * 2^K * (K+3)^(K+2))`. -/
@[expose] def twoAdicM0 (K : ℕ) : ℕ :=
  Nat.log 16 (1700 * 2 ^ K * (K + 3) ^ (K + 2)) + 2

/-- Binary tail perturbation `η(K, b) = ∑_{m ≥ m₀(K)} [b m] / 16^m`. -/
@[expose] noncomputable def twoAdicEta (K : ℕ) (b : ℕ → Bool) : ℝ :=
  ∑' m : ℕ, if twoAdicM0 K ≤ m ∧ b m then (1 : ℝ) / (16 : ℝ) ^ m else 0

/-- Target limit `ξ(K, b) = 16 / 5 + η(K, b)`. -/
@[expose] noncomputable def twoAdicXi (K : ℕ) (b : ℕ → Bool) : ℝ :=
  16 / 5 + twoAdicEta K b

/-- `2`-adic exponent schedule `v_n = (r + 1) ⌊log₂(n + 2)⌋ + 1`. -/
@[expose] def mahlerV (r n : ℕ) : ℕ :=
  (r + 1) * Nat.log 2 (n + 2) + 1

/-- `3`-adic denominator exponent schedule `e_n`. -/
@[expose] def mahlerE (r K n : ℕ) : ℕ :=
  Nat.log 3 (850 * 2 ^ K * 2 ^ mahlerV r n * (n + K + 3) ^ (K + 2)) + 1

/-- Rational mesh step `s_n = 2 ^ v_n / 3 ^ e_n`. -/
@[expose] def mahlerStep (r K n : ℕ) : ℚ :=
  (2 : ℚ) ^ mahlerV r n / (3 : ℚ) ^ mahlerE r K n

/-- Recursive nearest-integer Mahler coefficient `a_n` (`a_0 = 0`). -/
@[expose] noncomputable def mahlerCoeff (r K : ℕ) (b : ℕ → Bool) : ℕ → ℚ
  | 0 => 0
  | n + 1 =>
    let prev : ℚ :=
      twoAdicBaseB0 * ((n + 2 : ℕ) : ℚ) +
        ∑ j : Fin (n + 1),
          mahlerCoeff r K b j.val * ((n + 2).choose (j.val + 1) : ℚ)
    let target : ℝ :=
      (16 : ℝ) ^ (n + 1) * twoAdicXi K b - (twoAdicBaseTRat (n + 2) : ℝ)
    let p : ℤ := round ((target - (prev : ℝ)) / (mahlerStep r K (n + 1) : ℝ))
    (p : ℚ) * mahlerStep r K (n + 1)
termination_by n => n
decreasing_by exact j.isLt

/-- Mahler-interpolated partial sum `B(n) = b_0(n + 1) + ∑_{j=1}^n a_j C(n + 1, j + 1)`. -/
@[expose] noncomputable def mahlerB (r K : ℕ) (b : ℕ → Bool) (n : ℕ) : ℚ :=
  twoAdicBaseB0 * ((n + 1 : ℕ) : ℚ) +
    ∑ j ∈ Finset.Icc 1 n, mahlerCoeff r K b j * ((n + 1).choose (j + 1) : ℚ)

/-- Constructed rational forcing `g_0 = B(0)`, `g_{n+1} = B(n + 1) - 16 B(n)`. -/
@[expose] noncomputable def mahlerG (r K : ℕ) (b : ℕ → Bool) : ℕ → ℚ
  | 0 => mahlerB r K b 0
  | n + 1 => mahlerB r K b (n + 1) - 16 * mahlerB r K b n

/-- Zero-initialized rational base-`16` orbit driven by `mahlerG r K b`. -/
@[expose] noncomputable def mahlerOrbitRat (r K : ℕ) (b : ℕ → Bool) : ℕ → ℚ
  | 0 => 0
  | n + 1 => Int.fract (16 * mahlerOrbitRat r K b n + mahlerG r K b n)

/-- Zero-initialized real base-`16` orbit driven by `mahlerG r K b`. -/
@[expose] noncomputable def mahlerOrbit (r K : ℕ) (b : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | n + 1 => Int.fract (16 * mahlerOrbit r K b n + (mahlerG r K b n : ℝ))

/-! ### Basic identities and parameter bounds -/

/-- Exact rational value of `twoAdicBaseB0`. -/
theorem twoAdicBaseB0_eq : twoAdicBaseB0 = 1867 / 585 := by
  norm_num [twoAdicBaseB0, twoAdicBaseFRat, twoAdicBaseTRat]

/-- `mahlerB` at `0` equals `twoAdicBaseB0`. -/
theorem mahlerB_zero (r K : ℕ) (b : ℕ → Bool) : mahlerB r K b 0 = twoAdicBaseB0 := by
  simp [mahlerB]

/-- `mahlerG` at `0` equals `twoAdicBaseB0`. -/
theorem mahlerG_zero (r K : ℕ) (b : ℕ → Bool) : mahlerG r K b 0 = twoAdicBaseB0 := by
  simp [mahlerG, mahlerB_zero]

/-- Exact telescoping weighted prefix sum of `mahlerG` equals `mahlerB`. -/
theorem mahlerG_weighted_prefix_sum (r K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (16 : ℚ) ^ (n - j) * mahlerG r K b j =
      mahlerB r K b n := by
  induction n with
  | zero =>
    simp [mahlerG]
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hpref :
        ∑ j ∈ Finset.range (n + 1), (16 : ℚ) ^ (n + 1 - j) * mahlerG r K b j =
          16 * ∑ j ∈ Finset.range (n + 1), (16 : ℚ) ^ (n - j) * mahlerG r K b j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - j = n - j + 1 by omega, pow_succ]
      ring
    rw [hpref, ih]
    simp only [mahlerG]
    ring

/-- The rational orbit at step `n + 1` equals `Int.fract (mahlerB r K b n)`. -/
theorem mahlerOrbitRat_succ_eq_fract_mahlerB (r K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    mahlerOrbitRat r K b (n + 1) = Int.fract (mahlerB r K b n) := by
  induction n with
  | zero =>
    simp [mahlerOrbitRat, mahlerG]
  | succ n ih =>
    change Int.fract (16 * mahlerOrbitRat r K b (n + 1) + mahlerG r K b (n + 1)) = _
    rw [ih]
    simp only [mahlerG]
    apply Int.fract_eq_fract.mpr
    refine ⟨-16 * ⌊mahlerB r K b n⌋, ?_⟩
    simp only [Int.fract, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
    ring

/-- The real orbit at step `n + 1` equals `Int.fract (mahlerB r K b n : ℝ)`. -/
theorem mahlerOrbit_succ_eq_fract_mahlerB (r K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    mahlerOrbit r K b (n + 1) = Int.fract (mahlerB r K b n : ℝ) := by
  induction n with
  | zero =>
    simp [mahlerOrbit, mahlerG]
  | succ n ih =>
    change Int.fract (16 * mahlerOrbit r K b (n + 1) + (mahlerG r K b (n + 1) : ℝ)) = _
    rw [ih]
    simp only [mahlerG, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
    apply Int.fract_eq_fract.mpr
    refine ⟨-16 * ⌊(mahlerB r K b n : ℝ)⌋, ?_⟩
    simp only [Int.fract, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
    ring

/-- Casting `mahlerOrbitRat` to `ℝ` recovers `mahlerOrbit`. -/
theorem cast_mahlerOrbitRat (r K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    (mahlerOrbitRat r K b n : ℝ) = mahlerOrbit r K b n := by
  cases n with
  | zero => simp [mahlerOrbitRat, mahlerOrbit]
  | succ n =>
    rw [mahlerOrbitRat_succ_eq_fract_mahlerB, mahlerOrbit_succ_eq_fract_mahlerB]
    have hfl : (⌊(mahlerB r K b n : ℝ)⌋ : ℤ) = ⌊mahlerB r K b n⌋ := by
      rw [Int.floor_eq_iff]
      exact ⟨by exact_mod_cast Int.floor_le (mahlerB r K b n),
        by exact_mod_cast Int.lt_floor_add_one (mahlerB r K b n)⟩
    simp only [Int.fract, Rat.cast_sub, Rat.cast_intCast, hfl]

private theorem mahlerV_mono (r : ℕ) : Monotone (mahlerV r) := by
  intro m n hmn
  unfold mahlerV
  have hlog : Nat.log 2 (m + 2) ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left (r + 1) hlog) 1

private theorem mahlerE_mono (r K : ℕ) : Monotone (mahlerE r K) := by
  intro m n hmn
  unfold mahlerE
  have hv : 2 ^ mahlerV r m ≤ 2 ^ mahlerV r n :=
    Nat.pow_le_pow_right (by norm_num) (mahlerV_mono r hmn)
  have hp : (m + K + 3) ^ (K + 2) ≤ (n + K + 3) ^ (K + 2) :=
    Nat.pow_le_pow_left (by omega) (K + 2)
  have hprod :
      850 * 2 ^ K * 2 ^ mahlerV r m * (m + K + 3) ^ (K + 2) ≤
        850 * 2 ^ K * 2 ^ mahlerV r n * (n + K + 3) ^ (K + 2) := by
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hv) hp
  exact Nat.add_le_add_right (Nat.log_mono_right hprod) 1

private theorem two_le_mahlerE (r K n : ℕ) : 2 ≤ mahlerE r K n := by
  unfold mahlerE
  have hpos1 : 1 ≤ 2 ^ K := Nat.one_le_pow _ _ (by norm_num)
  have hpos2 : 1 ≤ 2 ^ mahlerV r n := Nat.one_le_pow _ _ (by norm_num)
  have hpos3 : 1 ≤ (n + K + 3) ^ (K + 2) := Nat.one_le_pow _ _ (by omega)
  have hge : 3 ^ 1 ≤ 850 * 2 ^ K * 2 ^ mahlerV r n * (n + K + 3) ^ (K + 2) := by
    have h1 : 850 ≤ 850 * 2 ^ K := Nat.le_mul_of_pos_right _ hpos1
    have h2 : 850 ≤ 850 * 2 ^ K * 2 ^ mahlerV r n :=
      le_trans h1 (Nat.le_mul_of_pos_right _ hpos2)
    have h3 : 850 ≤ 850 * 2 ^ K * 2 ^ mahlerV r n * (n + K + 3) ^ (K + 2) :=
      le_trans h2 (Nat.le_mul_of_pos_right _ hpos3)
    omega
  have hlog := Nat.le_log_of_pow_le (by norm_num) hge
  omega

private theorem mahlerStep_pos (r K n : ℕ) : (0 : ℚ) < mahlerStep r K n := by
  unfold mahlerStep
  positivity

private theorem mahlerStep_half_lt (r K n : ℕ) :
    (mahlerStep r K n : ℝ) / 2 <
      1 / (1700 * (2 : ℝ) ^ K * ((n + K + 3 : ℕ) : ℝ) ^ (K + 2)) := by
  have hpow :
      850 * 2 ^ K * 2 ^ mahlerV r n * (n + K + 3) ^ (K + 2) < 3 ^ mahlerE r K n := by
    unfold mahlerE
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hpowR :
      (850 : ℝ) * (2 : ℝ) ^ K * (2 : ℝ) ^ mahlerV r n * ((n + K + 3 : ℕ) : ℝ) ^ (K + 2) <
        (3 : ℝ) ^ mahlerE r K n := by
    exact_mod_cast hpow
  unfold mahlerStep
  push_cast at hpowR ⊢
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ mahlerE r K n := by positivity
  have hdpos :
      (0 : ℝ) < 1700 * (2 : ℝ) ^ K * ((n : ℝ) + (K : ℝ) + 3) ^ (K + 2) := by positivity
  rw [div_div, div_lt_div_iff₀ (by positivity) hdpos]
  nlinarith

private theorem mahlerCoeff_exists_int (r K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    ∃ p : ℤ, mahlerCoeff r K b n = (p : ℚ) * mahlerStep r K n := by
  cases n with
  | zero =>
    refine ⟨0, ?_⟩
    simp [mahlerCoeff]
  | succ n =>
    rw [mahlerCoeff]
    exact ⟨_, rfl⟩

/-- Approximation bound for `mahlerB r K b n` at every positive index `n ≥ 1`. -/
theorem mahlerB_approx (r K : ℕ) (b : ℕ → Bool) (n : ℕ) (hn : 1 ≤ n) :
    |(mahlerB r K b n : ℝ) -
        ((16 : ℝ) ^ n * twoAdicXi K b - (twoAdicBaseTRat (n + 1) : ℝ))| ≤
      (mahlerStep r K n : ℝ) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hsum_split :
      ∑ j ∈ Finset.Icc 1 (m + 1),
          mahlerCoeff r K b j * ((m + 2).choose (j + 1) : ℚ) =
        (∑ j : Fin (m + 1),
          mahlerCoeff r K b j.val * ((m + 2).choose (j.val + 1) : ℚ)) +
          mahlerCoeff r K b (m + 1) := by
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
      simp
    rw [hIcc, Finset.sum_insert hnotmem, Nat.choose_self, Nat.cast_one, mul_one, add_comm]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j => mahlerCoeff r K b j * ((m + 2).choose (j + 1) : ℚ))]
    have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0not : 0 ∉ Finset.Icc 1 m := by simp
    rw [hrange, Finset.sum_insert h0not]
    simp [mahlerCoeff]
  have hB :
      mahlerB r K b (m + 1) =
        (twoAdicBaseB0 * ((m + 2 : ℕ) : ℚ) +
          ∑ j : Fin (m + 1),
            mahlerCoeff r K b j.val * ((m + 2).choose (j.val + 1) : ℚ)) +
          mahlerCoeff r K b (m + 1) := by
    unfold mahlerB
    rw [hsum_split]
    ring
  set prev : ℚ :=
    twoAdicBaseB0 * ((m + 2 : ℕ) : ℚ) +
      ∑ j : Fin (m + 1), mahlerCoeff r K b j.val * ((m + 2).choose (j.val + 1) : ℚ)
  set target : ℝ := (16 : ℝ) ^ (m + 1) * twoAdicXi K b - (twoAdicBaseTRat (m + 2) : ℝ)
  set s : ℝ := (mahlerStep r K (m + 1) : ℝ)
  have hs_pos : 0 < s := Rat.cast_pos.mpr (mahlerStep_pos r K (m + 1))
  have hcoeff :
      (mahlerCoeff r K b (m + 1) : ℝ) = (round ((target - (prev : ℝ)) / s) : ℝ) * s := by
    rw [mahlerCoeff, Rat.cast_mul, Rat.cast_intCast]
  have hB_cast :
      (mahlerB r K b (m + 1) : ℝ) = (prev : ℝ) + (mahlerCoeff r K b (m + 1) : ℝ) := by
    rw [hB]
    push_cast
    rfl
  have hdiff :
      (mahlerB r K b (m + 1) : ℝ) - target =
        -(((target - (prev : ℝ)) / s - (round ((target - (prev : ℝ)) / s) : ℝ)) * s) := by
    rw [hB_cast, hcoeff]
    field_simp [hs_pos.ne']
    ring
  rw [hdiff, abs_neg, abs_mul, abs_of_pos hs_pos]
  have hround := abs_sub_round ((target - (prev : ℝ)) / s)
  calc
    |(target - (prev : ℝ)) / s - (round ((target - (prev : ℝ)) / s) : ℝ)| * s ≤
        (1 / 2 : ℝ) * s := mul_le_mul_of_nonneg_right hround hs_pos.le
    _ = s / 2 := by ring

/-! ### Part (1): Schikhof `C^r(ℤ₂)` decay and exact `2`-adic isometry -/

private theorem padicNorm_two_pow (k : ℕ) :
    padicNorm 2 ((2 : ℚ) ^ k) = (2 : ℚ) ^ (-(k : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : padicNorm 2 (2 : ℚ) = (2 : ℚ)⁻¹ := by
      simpa using (padicNorm.padicNorm_p_of_prime (p := 2))
    rw [pow_succ, padicNorm.mul, ih, h2]
    rw [Nat.cast_succ, neg_add, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_neg_one]

private theorem padicNorm_two_three_pow (k : ℕ) :
    padicNorm 2 ((3 : ℚ) ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h3 : padicNorm 2 (3 : ℚ) = 1 := by
      have h := (padicNorm.int_eq_one_iff (p := 2) 3).mpr (by decide)
      simpa using h
    rw [pow_succ, padicNorm.mul, ih, h3, one_mul]

private theorem padicNorm_two_baseB0 : padicNorm 2 twoAdicBaseB0 = 1 := by
  rw [twoAdicBaseB0_eq, padicNorm.div]
  have hnum : padicNorm 2 (1867 : ℚ) = 1 := by
    simpa using (padicNorm.int_eq_one_iff (p := 2) 1867).mpr (by decide)
  have hden : padicNorm 2 (585 : ℚ) = 1 := by
    simpa using (padicNorm.int_eq_one_iff (p := 2) 585).mpr (by decide)
  rw [hnum, hden, div_one]

private theorem padicNorm_two_nat_le_one (k : ℕ) : padicNorm 2 (k : ℚ) ≤ 1 := by
  simpa using padicNorm.of_int (p := 2) (k : ℤ)

private theorem padicNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℚ) {B : ℚ}
    (hB : 0 ≤ B) (hf : ∀ i ∈ s, padicNorm 2 (f i) ≤ B) :
    padicNorm 2 (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans padicNorm.nonarchimedean (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Every Mahler coefficient has `2`-adic norm at most `2 ^ (-mahlerV r n)`. -/
theorem mahlerCoeff_padicNorm_le (r K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    padicNorm 2 (mahlerCoeff r K b n) ≤ (2 : ℚ) ^ (-(mahlerV r n : ℤ)) := by
  obtain ⟨p, hp⟩ := mahlerCoeff_exists_int r K b n
  rw [hp, padicNorm.mul, mahlerStep, padicNorm.div, padicNorm_two_pow,
    padicNorm_two_three_pow, div_one]
  calc
    padicNorm 2 (p : ℚ) * (2 : ℚ) ^ (-(mahlerV r n : ℤ)) ≤
        1 * (2 : ℚ) ^ (-(mahlerV r n : ℤ)) :=
      mul_le_mul_of_nonneg_right (padicNorm.of_int p) (by positivity)
    _ = (2 : ℚ) ^ (-(mahlerV r n : ℤ)) := one_mul _

/-- Every Mahler coefficient numerator is divisible by `2 ^ mahlerV r n`. -/
theorem mahlerCoeff_num_dvd (r K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    (2 : ℤ) ^ mahlerV r n ∣ (mahlerCoeff r K b n).num := by
  set q := mahlerCoeff r K b n
  have hnorm : padicNorm 2 (q.num : ℚ) ≤ (2 : ℚ) ^ (-(mahlerV r n : ℤ)) := by
    have hq : (q.num : ℚ) = q * (q.den : ℚ) := by
      have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      conv_rhs => arg 1; rw [← Rat.num_div_den q]
      field_simp [hden]
    rw [hq, padicNorm.mul]
    calc
      padicNorm 2 q * padicNorm 2 (q.den : ℚ) ≤
          (2 : ℚ) ^ (-(mahlerV r n : ℤ)) * 1 :=
        mul_le_mul (mahlerCoeff_padicNorm_le r K b n) (padicNorm_two_nat_le_one q.den)
          (padicNorm.nonneg _) (by positivity)
      _ = (2 : ℚ) ^ (-(mahlerV r n : ℤ)) := mul_one _
  have hdvd := (padicNorm.dvd_iff_norm_le (p := 2) (n := mahlerV r n) (z := q.num)).mpr hnorm
  simpa using hdvd

/-- **`C^r(ℤ₂)` countermodel (1a) — Schikhof `C^r(ℤ₂)` decay of Mahler coefficients.** -/
theorem mahlerCoeff_twoAdic_decay (r K : ℕ) (b : ℕ → Bool) :
    (∀ m ≤ r, Filter.Tendsto
        (fun n : ℕ => ((n : ℝ) ^ m) * (2 : ℝ) ^ (-(mahlerV r n : ℤ)))
        Filter.atTop (nhds 0)) ∧
      (∀ m ≤ r, Filter.Tendsto
        (fun n : ℕ => ((n : ℝ) ^ m) * (padicNorm 2 (mahlerCoeff r K b n) : ℝ))
        Filter.atTop (nhds 0)) ∧
      (∀ n : ℕ, (2 : ℤ) ^ mahlerV r n ∣ (mahlerCoeff r K b n).num) := by
  have hdecay : ∀ m ≤ r, Filter.Tendsto
      (fun n : ℕ => ((n : ℝ) ^ m) * (2 : ℝ) ^ (-(mahlerV r n : ℤ)))
      Filter.atTop (nhds 0) := by
    intro m hm
    have htop :
        Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ r / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using h1.const_mul ((2 : ℝ) ^ r)
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) htop
    have hlog : (n + 2 : ℕ) < 2 ^ (Nat.log 2 (n + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (n + 2)
    have hlogR : ((n : ℝ) + 2) / 2 ≤ (2 : ℝ) ^ Nat.log 2 (n + 2) := by
      have h' : (n : ℝ) + 2 < 2 * (2 : ℝ) ^ Nat.log 2 (n + 2) := by
        have hcast : ((n + 2 : ℕ) : ℝ) < ((2 ^ (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ) :=
          Nat.cast_lt.mpr hlog
        push_cast at hcast
        rw [pow_succ'] at hcast
        exact hcast
      linarith
    have hpow : (((n : ℝ) + 2) / 2) ^ (r + 1) ≤ (2 : ℝ) ^ ((r + 1) * Nat.log 2 (n + 2)) := by
      rw [pow_mul']
      exact pow_le_pow_left₀ (by positivity) hlogR (r + 1)
    have hv_lo : ((n : ℝ) + 2) ^ (r + 1) / (2 : ℝ) ^ r ≤ (2 : ℝ) ^ mahlerV r n := by
      unfold mahlerV
      have h2 :
          (((n : ℝ) + 2) / 2) ^ (r + 1) * 2 = ((n : ℝ) + 2) ^ (r + 1) / (2 : ℝ) ^ r := by
        rw [div_pow, pow_succ]
        field_simp
        ring
      calc
        ((n : ℝ) + 2) ^ (r + 1) / (2 : ℝ) ^ r = (((n : ℝ) + 2) / 2) ^ (r + 1) * 2 := h2.symm
        _ ≤ (2 : ℝ) ^ ((r + 1) * Nat.log 2 (n + 2)) * 2 :=
            mul_le_mul_of_nonneg_right hpow (by norm_num : (0 : ℝ) ≤ 2)
        _ = (2 : ℝ) ^ ((r + 1) * Nat.log 2 (n + 2) + 1) := (pow_succ _ _).symm
    have hnm : (n : ℝ) ^ m ≤ ((n : ℝ) + 2) ^ r := by
      calc
        (n : ℝ) ^ m ≤ ((n : ℝ) + 2) ^ m :=
          pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) m
        _ ≤ ((n : ℝ) + 2) ^ r := pow_le_pow_right₀ (by linarith) hm
    rw [zpow_neg, zpow_natCast]
    have hv_pos : (0 : ℝ) < (2 : ℝ) ^ mahlerV r n := by positivity
    rw [← div_eq_mul_inv, div_le_div_iff₀ hv_pos (by positivity)]
    have hmul :
        (n : ℝ) ^ m * ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ (r + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right hnm (by positivity)
    have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hstep := (div_le_iff₀ h2r).mp hv_lo
    nlinarith
  refine ⟨hdecay, ?_, mahlerCoeff_num_dvd r K b⟩
  intro m hm
  refine squeeze_zero (fun n => mul_nonneg (by positivity) (by exact_mod_cast padicNorm.nonneg _))
    (fun n => ?_) (hdecay m hm)
  have hle : (padicNorm 2 (mahlerCoeff r K b n) : ℝ) ≤ (2 : ℝ) ^ (-(mahlerV r n : ℤ)) := by
    simpa using (Rat.cast_le (K := ℝ).mpr (mahlerCoeff_padicNorm_le r K b n))
  exact mul_le_mul_of_nonneg_left hle (by positivity)

private theorem padicNorm_two_inv_nat_le (i j : ℕ) (hij : i ≤ j) :
    1 / padicNorm 2 ((i + 1 : ℕ) : ℚ) ≤ (2 : ℚ) ^ Nat.log 2 (j + 1) := by
  have hi0 : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [padicNorm.eq_zpow_of_ne_zero hi0, one_div, zpow_neg, inv_inv]
  have hval : padicValRat 2 ((i + 1 : ℕ) : ℚ) = (multiplicity 2 (i + 1) : ℤ) :=
    padicValRat.of_nat
  rw [hval, zpow_natCast]
  have hdvd : 2 ^ multiplicity 2 (i + 1) ∣ i + 1 := pow_multiplicity_dvd 2 (i + 1)
  have hle1 : 2 ^ multiplicity 2 (i + 1) ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) hdvd
  have hlog : multiplicity 2 (i + 1) ≤ Nat.log 2 (j + 1) :=
    Nat.le_log_of_pow_le (by norm_num) (le_trans hle1 (by omega))
  exact pow_le_pow_right₀ (by norm_num) hlog

private theorem padicNorm_two_choose_le (d i j : ℕ) (hd : 1 ≤ d) (hij : i ≤ j) :
    padicNorm 2 ((d.choose (i + 1) : ℕ) : ℚ) ≤
      (2 : ℚ) ^ Nat.log 2 (j + 1) * padicNorm 2 (d : ℚ) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hchoose : (d' + 1) * d'.choose i = (d' + 1).choose (i + 1) * (i + 1) :=
    Nat.add_one_mul_choose_eq d' i
  have hchooseQ :
      (((d' + 1).choose (i + 1) : ℕ) : ℚ) =
        (((d' + 1 : ℕ) : ℚ) / ((i + 1 : ℕ) : ℚ)) * ((d'.choose i : ℕ) : ℚ) := by
    have hi : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, eq_div_iff hi]
    exact_mod_cast hchoose.symm
  rw [hchooseQ, padicNorm.mul, padicNorm.div]
  calc
    padicNorm 2 ((d' + 1 : ℕ) : ℚ) / padicNorm 2 ((i + 1 : ℕ) : ℚ) *
        padicNorm 2 ((d'.choose i : ℕ) : ℚ)
      ≤ padicNorm 2 ((d' + 1 : ℕ) : ℚ) / padicNorm 2 ((i + 1 : ℕ) : ℚ) * 1 :=
        mul_le_mul_of_nonneg_left (padicNorm_two_nat_le_one _)
          (div_nonneg (padicNorm.nonneg _) (padicNorm.nonneg _))
    _ = 1 / padicNorm 2 ((i + 1 : ℕ) : ℚ) * padicNorm 2 ((d' + 1 : ℕ) : ℚ) := by ring
    _ ≤ (2 : ℚ) ^ Nat.log 2 (j + 1) * padicNorm 2 ((d' + 1 : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_right (padicNorm_two_inv_nat_le i j hij) (padicNorm.nonneg _)

private theorem padicNorm_two_choose_sub_le (n m j : ℕ) :
    padicNorm 2
        ((((n + 1).choose (j + 1) : ℕ) : ℚ) - (((m + 1).choose (j + 1) : ℕ) : ℚ)) ≤
      (2 : ℚ) ^ Nat.log 2 (j + 1) * padicNorm 2 ((n : ℚ) - (m : ℚ)) := by
  wlog hmn : m ≤ n generalizing n m
  · rw [← padicNorm.neg, neg_sub, ← padicNorm.neg ((n : ℚ) - (m : ℚ)), neg_sub]
    exact this m n (le_of_not_ge hmn)
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · simp
  set d := n - m
  have hd : 1 ≤ d := by omega
  have hnm : n + 1 = d + (m + 1) := by omega
  have hdiffQ : (n : ℚ) - (m : ℚ) = (d : ℚ) := by
    have : n = d + m := by omega
    rw [this]
    push_cast
    ring
  rw [hdiffQ, hnm]
  have hvand :
      (d + (m + 1)).choose (j + 1) =
        ∑ i ∈ Finset.range (j + 2), d.choose i * (m + 1).choose (j + 1 - i) := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [hvand, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.cast_add, add_sub_cancel_right,
    Nat.cast_sum, Nat.cast_mul]
  refine padicNorm_sum_le (Finset.range (j + 1)) _
    (mul_nonneg (by positivity) (padicNorm.nonneg _)) ?_
  intro i hi
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [padicNorm.mul]
  calc
    padicNorm 2 ((d.choose (i + 1) : ℕ) : ℚ) *
        padicNorm 2 (((m + 1).choose (j + 1 - (i + 1)) : ℕ) : ℚ)
      ≤ padicNorm 2 ((d.choose (i + 1) : ℕ) : ℚ) * 1 :=
        mul_le_mul_of_nonneg_left (padicNorm_two_nat_le_one _) (padicNorm.nonneg _)
    _ = padicNorm 2 ((d.choose (i + 1) : ℕ) : ℚ) := mul_one _
    _ ≤ (2 : ℚ) ^ Nat.log 2 (j + 1) * padicNorm 2 (d : ℚ) :=
        padicNorm_two_choose_le d i j hd hij

private theorem padicNorm_two_coeff_factor_le (r K j : ℕ) (b : ℕ → Bool) :
    padicNorm 2 (mahlerCoeff r K b j) * (2 : ℚ) ^ Nat.log 2 (j + 1) ≤ (1 / 2 : ℚ) := by
  have hlog : Nat.log 2 (j + 1) + 1 ≤ mahlerV r j := by
    unfold mahlerV
    have h1 : Nat.log 2 (j + 1) ≤ Nat.log 2 (j + 2) := Nat.log_mono_right (by omega)
    have h2 : Nat.log 2 (j + 2) ≤ (r + 1) * Nat.log 2 (j + 2) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos r)
    omega
  calc
    padicNorm 2 (mahlerCoeff r K b j) * (2 : ℚ) ^ Nat.log 2 (j + 1)
      ≤ (2 : ℚ) ^ (-(mahlerV r j : ℤ)) * (2 : ℚ) ^ (Nat.log 2 (j + 1) : ℤ) := by
        rw [zpow_natCast]
        exact mul_le_mul_of_nonneg_right (mahlerCoeff_padicNorm_le r K b j) (by positivity)
    _ = (2 : ℚ) ^ ((Nat.log 2 (j + 1) : ℤ) - (mahlerV r j : ℤ)) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), add_comm, ← sub_eq_add_neg]
    _ ≤ (2 : ℚ) ^ (-1 : ℤ) := by
        apply zpow_le_zpow_right₀ (by norm_num)
        omega
    _ = 1 / 2 := by norm_num

/-- Exact reflected-zero `2`-adic valuation `|B(n)|₂ = |n + 1|₂` (`B(-1) = 0`). -/
theorem mahlerB_padicNorm_eq (r K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    padicNorm 2 (mahlerB r K b n) = padicNorm 2 ((n : ℚ) + 1) := by
  have hlead :
      padicNorm 2 (twoAdicBaseB0 * ((n + 1 : ℕ) : ℚ)) = padicNorm 2 ((n : ℚ) + 1) := by
    rw [padicNorm.mul, padicNorm_two_baseB0, one_mul]
    push_cast
    rfl
  have htail :
      padicNorm 2
          (∑ j ∈ Finset.Icc 1 n, mahlerCoeff r K b j * ((n + 1).choose (j + 1) : ℚ)) ≤
        (1 / 2 : ℚ) * padicNorm 2 ((n : ℚ) + 1) := by
    refine padicNorm_sum_le (Finset.Icc 1 n) _
      (mul_nonneg (by norm_num) (padicNorm.nonneg _)) ?_
    intro j _
    rw [padicNorm.mul]
    have hch :
        padicNorm 2 (((n + 1).choose (j + 1) : ℕ) : ℚ) ≤
          (2 : ℚ) ^ Nat.log 2 (j + 1) * padicNorm 2 ((n : ℚ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        padicNorm_two_choose_le (n + 1) j j (by omega) le_rfl
    calc
      padicNorm 2 (mahlerCoeff r K b j) * padicNorm 2 (((n + 1).choose (j + 1) : ℕ) : ℚ)
        ≤ padicNorm 2 (mahlerCoeff r K b j) *
            ((2 : ℚ) ^ Nat.log 2 (j + 1) * padicNorm 2 ((n : ℚ) + 1)) :=
          mul_le_mul_of_nonneg_left hch (padicNorm.nonneg _)
      _ = (padicNorm 2 (mahlerCoeff r K b j) * (2 : ℚ) ^ Nat.log 2 (j + 1)) *
            padicNorm 2 ((n : ℚ) + 1) := by ring
      _ ≤ (1 / 2 : ℚ) * padicNorm 2 ((n : ℚ) + 1) :=
          mul_le_mul_of_nonneg_right (padicNorm_two_coeff_factor_le r K j b) (padicNorm.nonneg _)
  have hpos : 0 < padicNorm 2 ((n : ℚ) + 1) := by
    have hne : (n : ℚ) + 1 ≠ 0 := by positivity
    exact lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.ne_zero hne))
  have hlt :
      padicNorm 2
          (∑ j ∈ Finset.Icc 1 n, mahlerCoeff r K b j * ((n + 1).choose (j + 1) : ℚ)) <
        padicNorm 2 (twoAdicBaseB0 * ((n + 1 : ℕ) : ℚ)) := by
    rw [hlead]
    linarith
  unfold mahlerB
  rw [padicNorm.add_eq_max_of_ne hlt.ne', max_eq_left hlt.le, hlead]

private theorem mahlerB_eq_sum_Icc_of_le (r K : ℕ) (b : ℕ → Bool) {n M : ℕ} (h : n ≤ M) :
    mahlerB r K b n =
      twoAdicBaseB0 * ((n + 1 : ℕ) : ℚ) +
        ∑ j ∈ Finset.Icc 1 M, mahlerCoeff r K b j * ((n + 1).choose (j + 1) : ℚ) := by
  unfold mahlerB
  congr 1
  apply Finset.sum_subset (Finset.Icc_subset_Icc_right h)
  intro j hj hnot
  simp only [Finset.mem_Icc] at hj hnot
  have hgt : n + 1 < j + 1 := by omega
  simp [Nat.choose_eq_zero_of_lt hgt]

/-- **`C^r(ℤ₂)` countermodel (1b) — Exact `2`-adic isometry of `mahlerB` on `ℕ`.** -/
theorem mahlerB_twoAdic_isometry (r K : ℕ) (b : ℕ → Bool) (n m : ℕ) :
    padicNorm 2 (mahlerB r K b n - mahlerB r K b m) = padicNorm 2 ((n : ℚ) - (m : ℚ)) := by
  rcases eq_or_ne n m with rfl | hne
  · simp
  set M := max n m
  have hsub :
      mahlerB r K b n - mahlerB r K b m =
        twoAdicBaseB0 * ((n : ℚ) - (m : ℚ)) +
          ∑ j ∈ Finset.Icc 1 M,
            mahlerCoeff r K b j *
              ((((n + 1).choose (j + 1) : ℕ) : ℚ) -
                (((m + 1).choose (j + 1) : ℕ) : ℚ)) := by
    rw [mahlerB_eq_sum_Icc_of_le r K b (le_max_left n m),
      mahlerB_eq_sum_Icc_of_le r K b (le_max_right n m)]
    have hsum :
        (∑ j ∈ Finset.Icc 1 M, mahlerCoeff r K b j * (((n + 1).choose (j + 1) : ℕ) : ℚ)) -
          (∑ j ∈ Finset.Icc 1 M, mahlerCoeff r K b j * (((m + 1).choose (j + 1) : ℕ) : ℚ)) =
          ∑ j ∈ Finset.Icc 1 M,
            mahlerCoeff r K b j *
              ((((n + 1).choose (j + 1) : ℕ) : ℚ) -
                (((m + 1).choose (j + 1) : ℕ) : ℚ)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    push_cast
    linarith
  have hlead :
      padicNorm 2 (twoAdicBaseB0 * ((n : ℚ) - (m : ℚ))) =
        padicNorm 2 ((n : ℚ) - (m : ℚ)) := by
    rw [padicNorm.mul, padicNorm_two_baseB0, one_mul]
  have htail :
      padicNorm 2
          (∑ j ∈ Finset.Icc 1 M,
            mahlerCoeff r K b j *
              ((((n + 1).choose (j + 1) : ℕ) : ℚ) - (((m + 1).choose (j + 1) : ℕ) : ℚ))) ≤
        (1 / 2 : ℚ) * padicNorm 2 ((n : ℚ) - (m : ℚ)) := by
    refine padicNorm_sum_le (Finset.Icc 1 M) _
      (mul_nonneg (by norm_num) (padicNorm.nonneg _)) ?_
    intro j _
    rw [padicNorm.mul]
    calc
      padicNorm 2 (mahlerCoeff r K b j) *
          padicNorm 2 ((((n + 1).choose (j + 1) : ℕ) : ℚ) -
            (((m + 1).choose (j + 1) : ℕ) : ℚ))
        ≤ padicNorm 2 (mahlerCoeff r K b j) *
            ((2 : ℚ) ^ Nat.log 2 (j + 1) * padicNorm 2 ((n : ℚ) - (m : ℚ))) :=
          mul_le_mul_of_nonneg_left (padicNorm_two_choose_sub_le n m j) (padicNorm.nonneg _)
      _ = (padicNorm 2 (mahlerCoeff r K b j) * (2 : ℚ) ^ Nat.log 2 (j + 1)) *
            padicNorm 2 ((n : ℚ) - (m : ℚ)) := by ring
      _ ≤ (1 / 2 : ℚ) * padicNorm 2 ((n : ℚ) - (m : ℚ)) :=
          mul_le_mul_of_nonneg_right (padicNorm_two_coeff_factor_le r K j b) (padicNorm.nonneg _)
  have hpos : 0 < padicNorm 2 ((n : ℚ) - (m : ℚ)) := by
    have hdiff_ne : (n : ℚ) - (m : ℚ) ≠ 0 := by
      intro h0
      exact hne (Nat.cast_injective (sub_eq_zero.mp h0))
    exact lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.ne_zero hdiff_ne))
  have hlt :
      padicNorm 2
          (∑ j ∈ Finset.Icc 1 M,
            mahlerCoeff r K b j *
              ((((n + 1).choose (j + 1) : ℕ) : ℚ) - (((m + 1).choose (j + 1) : ℕ) : ℚ))) <
        padicNorm 2 (twoAdicBaseB0 * ((n : ℚ) - (m : ℚ))) := by
    rw [hlead]
    linarith
  rw [hsub, padicNorm.add_eq_max_of_ne hlt.ne', max_eq_left hlt.le, hlead]

private theorem padicNorm_two_sixteen : padicNorm 2 (16 : ℚ) = 1 / 16 := by
  have h16 : (16 : ℚ) = (2 : ℚ) ^ 4 := by norm_num
  rw [h16, padicNorm_two_pow]
  norm_num

/-- **`C^r(ℤ₂)` countermodel (1c) — Exact `2`-adic isometry of `mahlerG` on `ℕ`.** -/
theorem mahlerG_twoAdic_isometry (r K : ℕ) (b : ℕ → Bool) (n m : ℕ) :
    padicNorm 2 (mahlerG r K b n - mahlerG r K b m) = padicNorm 2 ((n : ℚ) - (m : ℚ)) := by
  rcases eq_or_ne n m with rfl | hne
  · simp
  have hpos : 0 < padicNorm 2 ((n : ℚ) - (m : ℚ)) := by
    have hdiff_ne : (n : ℚ) - (m : ℚ) ≠ 0 := by
      intro h0
      exact hne (Nat.cast_injective (sub_eq_zero.mp h0))
    exact lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.ne_zero hdiff_ne))
  cases n with
  | zero =>
    cases m with
    | zero => exact (hne rfl).elim
    | succ m =>
      have hsplit :
          mahlerG r K b 0 - mahlerG r K b (m + 1) =
            (mahlerB r K b 0 - mahlerB r K b (m + 1)) + 16 * mahlerB r K b m := by
        simp only [mahlerG]
        ring
      have h1 :
          padicNorm 2 (mahlerB r K b 0 - mahlerB r K b (m + 1)) =
            padicNorm 2 ((0 : ℚ) - ((m + 1 : ℕ) : ℚ)) :=
        mahlerB_twoAdic_isometry r K b 0 (m + 1)
      have h2 :
          padicNorm 2 (16 * mahlerB r K b m) =
            (1 / 16 : ℚ) * padicNorm 2 ((0 : ℚ) - ((m + 1 : ℕ) : ℚ)) := by
        rw [padicNorm.mul, padicNorm_two_sixteen, mahlerB_padicNorm_eq]
        have hneg : ((0 : ℚ) - ((m + 1 : ℕ) : ℚ)) = -((m : ℚ) + 1) := by
          push_cast
          ring
        rw [hneg, padicNorm.neg]
      have hlt :
          padicNorm 2 (16 * mahlerB r K b m) <
            padicNorm 2 (mahlerB r K b 0 - mahlerB r K b (m + 1)) := by
        rw [h1, h2]
        have hpos' : 0 < padicNorm 2 ((0 : ℚ) - ((m + 1 : ℕ) : ℚ)) := by
          simpa using hpos
        linarith
      rw [hsplit, padicNorm.add_eq_max_of_ne hlt.ne', max_eq_left hlt.le, h1]
      simp
  | succ n =>
    cases m with
    | zero =>
      have hsplit :
          mahlerG r K b (n + 1) - mahlerG r K b 0 =
            (mahlerB r K b (n + 1) - mahlerB r K b 0) + (-(16 * mahlerB r K b n)) := by
        simp only [mahlerG]
        ring
      have h1 :
          padicNorm 2 (mahlerB r K b (n + 1) - mahlerB r K b 0) =
            padicNorm 2 (((n + 1 : ℕ) : ℚ) - (0 : ℚ)) :=
        mahlerB_twoAdic_isometry r K b (n + 1) 0
      have h2 :
          padicNorm 2 (-(16 * mahlerB r K b n)) =
            (1 / 16 : ℚ) * padicNorm 2 (((n + 1 : ℕ) : ℚ) - (0 : ℚ)) := by
        rw [padicNorm.neg, padicNorm.mul, padicNorm_two_sixteen, mahlerB_padicNorm_eq]
        simp
      have hlt :
          padicNorm 2 (-(16 * mahlerB r K b n)) <
            padicNorm 2 (mahlerB r K b (n + 1) - mahlerB r K b 0) := by
        rw [h1, h2]
        have hpos' : 0 < padicNorm 2 (((n + 1 : ℕ) : ℚ) - (0 : ℚ)) := by
          simpa using hpos
        linarith
      rw [hsplit, padicNorm.add_eq_max_of_ne hlt.ne', max_eq_left hlt.le, h1]
      simp
    | succ m =>
      have hsplit :
          mahlerG r K b (n + 1) - mahlerG r K b (m + 1) =
            (mahlerB r K b (n + 1) - mahlerB r K b (m + 1)) +
              (-(16 * (mahlerB r K b n - mahlerB r K b m))) := by
        simp only [mahlerG]
        ring
      have h1 :
          padicNorm 2 (mahlerB r K b (n + 1) - mahlerB r K b (m + 1)) =
            padicNorm 2 (((n + 1 : ℕ) : ℚ) - ((m + 1 : ℕ) : ℚ)) :=
        mahlerB_twoAdic_isometry r K b (n + 1) (m + 1)
      have h2 :
          padicNorm 2 (-(16 * (mahlerB r K b n - mahlerB r K b m))) =
            (1 / 16 : ℚ) * padicNorm 2 (((n + 1 : ℕ) : ℚ) - ((m + 1 : ℕ) : ℚ)) := by
        rw [padicNorm.neg, padicNorm.mul, padicNorm_two_sixteen, mahlerB_twoAdic_isometry]
        have hdiff : ((n + 1 : ℕ) : ℚ) - ((m + 1 : ℕ) : ℚ) = (n : ℚ) - (m : ℚ) := by
          push_cast
          ring
        rw [hdiff]
      have hlt :
          padicNorm 2 (-(16 * (mahlerB r K b n - mahlerB r K b m))) <
            padicNorm 2 (mahlerB r K b (n + 1) - mahlerB r K b (m + 1)) := by
        rw [h1, h2]
        linarith
      rw [hsplit, padicNorm.add_eq_max_of_ne hlt.ne', max_eq_left hlt.le, h1]

/-! ### Part (2): Strictly odd `3`-power polynomial denominators -/

private theorem rat_den_dvd_of_mul_eq_int {q : ℚ} {D : ℕ} {z : ℤ}
    (h : q * (D : ℚ) = (z : ℚ)) : q.den ∣ D := by
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hQ : (q.num : ℚ) * (D : ℚ) = (z : ℚ) * (q.den : ℚ) := by
    rw [← Rat.num_div_den q] at h
    field_simp [hden0] at h
    linarith
  have hZ : q.num * (D : ℤ) = z * (q.den : ℤ) := by exact_mod_cast hQ
  have hdvd : (q.den : ℤ) ∣ q.num * (D : ℤ) := ⟨z, by linarith⟩
  have hcop : IsCoprime (q.den : ℤ) q.num := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact q.reduced.symm
  have hdvdZ : (q.den : ℤ) ∣ (D : ℤ) := hcop.dvd_of_dvd_mul_left hdvd
  exact Int.ofNat_dvd.mp hdvdZ

private theorem exists_int_mul_mahlerB (r K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    ∃ z : ℤ, mahlerB r K b n * ((65 * 3 ^ max (mahlerE r K n) 2 : ℕ) : ℚ) = (z : ℚ) := by
  set E := max (mahlerE r K n) 2
  have h2E : 2 ≤ E := le_max_right _ _
  have hlead :
      ∃ z₀ : ℤ,
        twoAdicBaseB0 * ((n + 1 : ℕ) : ℚ) * ((65 * 3 ^ E : ℕ) : ℚ) = (z₀ : ℚ) := by
    refine ⟨1867 * (n + 1 : ℤ) * 3 ^ (E - 2), ?_⟩
    rw [twoAdicBaseB0_eq]
    have h3 : (3 : ℚ) ^ E = (3 : ℚ) ^ 2 * (3 : ℚ) ^ (E - 2) := by
      rw [← pow_add, Nat.add_sub_of_le h2E]
    push_cast
    rw [h3]
    ring
  have hterm :
      ∀ j ∈ Finset.Icc 1 n,
        ∃ z : ℤ,
          mahlerCoeff r K b j * (((n + 1).choose (j + 1) : ℕ) : ℚ) *
            ((65 * 3 ^ E : ℕ) : ℚ) = (z : ℚ) := by
    intro j hj
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hEj : mahlerE r K j ≤ E := le_trans (mahlerE_mono r K hjn) (le_max_left _ _)
    obtain ⟨p, hp⟩ := mahlerCoeff_exists_int r K b j
    refine ⟨p * 2 ^ mahlerV r j * ((n + 1).choose (j + 1) : ℤ) * 65 * 3 ^ (E - mahlerE r K j),
      ?_⟩
    rw [hp, mahlerStep]
    have h3 : (3 : ℚ) ^ E = (3 : ℚ) ^ mahlerE r K j * (3 : ℚ) ^ (E - mahlerE r K j) := by
      rw [← pow_add, Nat.add_sub_of_le hEj]
    have h3ne : (3 : ℚ) ^ mahlerE r K j ≠ 0 := by positivity
    push_cast
    rw [h3]
    field_simp [h3ne]
  choose f hf using hterm
  obtain ⟨z₀, hz₀⟩ := hlead
  refine ⟨z₀ + ∑ j ∈ (Finset.Icc 1 n).attach, f j.val j.property, ?_⟩
  unfold mahlerB
  rw [add_mul, hz₀, Finset.sum_mul, Int.cast_add, Int.cast_sum]
  congr 1
  rw [← Finset.sum_attach (Finset.Icc 1 n)]
  apply Finset.sum_congr rfl
  intro j _
  exact hf j.val j.property

/-- **`C^r(ℤ₂)` countermodel (2a) — Denominator divisibility of `mahlerB`.** -/
theorem mahlerB_den_dvd (r K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    (mahlerB r K b n).den ∣ 65 * 3 ^ max (mahlerE r K n) 2 := by
  obtain ⟨z, hz⟩ := exists_int_mul_mahlerB r K b n
  exact rat_den_dvd_of_mul_eq_int hz

/-- **`C^r(ℤ₂)` countermodel (2b) — Denominator divisibility of `mahlerG`.** -/
theorem mahlerG_den_dvd (r K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    (mahlerG r K b n).den ∣ 65 * 3 ^ max (mahlerE r K n) 2 := by
  cases n with
  | zero =>
    simpa [mahlerG] using mahlerB_den_dvd r K b 0
  | succ n =>
    obtain ⟨z₁, hz₁⟩ := exists_int_mul_mahlerB r K b (n + 1)
    obtain ⟨z₀, hz₀⟩ := exists_int_mul_mahlerB r K b n
    set E₀ := max (mahlerE r K n) 2
    set E₁ := max (mahlerE r K (n + 1)) 2
    have hE : E₀ ≤ E₁ := max_le_max_right 2 (mahlerE_mono r K (Nat.le_succ n))
    refine rat_den_dvd_of_mul_eq_int (z := z₁ - 16 * z₀ * 3 ^ (E₁ - E₀)) ?_
    simp only [mahlerG, sub_mul, hz₁]
    have h3 :
        ((65 * 3 ^ E₁ : ℕ) : ℚ) =
          ((65 * 3 ^ E₀ : ℕ) : ℚ) * (3 : ℚ) ^ (E₁ - E₀) := by
      push_cast
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hE]
    have hmul :
        16 * mahlerB r K b n * ((65 * 3 ^ E₁ : ℕ) : ℚ) =
          16 * (z₀ : ℚ) * (3 : ℚ) ^ (E₁ - E₀) := by
      rw [h3]
      calc
        16 * mahlerB r K b n * (((65 * 3 ^ E₀ : ℕ) : ℚ) * (3 : ℚ) ^ (E₁ - E₀))
          = 16 * (mahlerB r K b n * ((65 * 3 ^ E₀ : ℕ) : ℚ)) *
              (3 : ℚ) ^ (E₁ - E₀) := by ring
        _ = 16 * (z₀ : ℚ) * (3 : ℚ) ^ (E₁ - E₀) := by rw [hz₀]
    rw [hmul]
    push_cast
    ring

/-- **`C^r(ℤ₂)` countermodel (2c) — Denominator divisibility of `mahlerOrbitRat`.** -/
theorem mahlerOrbitRat_den_dvd (r K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    (mahlerOrbitRat r K b (n + 1)).den ∣ 65 * 3 ^ max (mahlerE r K n) 2 := by
  rw [mahlerOrbitRat_succ_eq_fract_mahlerB]
  obtain ⟨z, hz⟩ := exists_int_mul_mahlerB r K b n
  refine rat_den_dvd_of_mul_eq_int
    (z := z - ⌊mahlerB r K b n⌋ * (65 * 3 ^ max (mahlerE r K n) 2 : ℤ)) ?_
  simp only [Int.fract, sub_mul, hz]
  push_cast
  ring

private theorem odd_of_dvd_denBound (r K n d : ℕ) (h : d ∣ 65 * 3 ^ max (mahlerE r K n) 2) :
    Odd d := by
  have hodd : Odd (65 * 3 ^ max (mahlerE r K n) 2) :=
    Odd.mul (by decide) (Odd.pow (by decide))
  exact hodd.of_dvd_nat h

private theorem denBound_poly (r K : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, 65 * 3 ^ max (mahlerE r K n) 2 ≤ C * (n + 1) ^ (r + K + 3) := by
  refine ⟨65 * 3 * 850 * 2 ^ K * 2 ^ (r + 2) * (K + 3) ^ (K + 2), fun n => ?_⟩
  have hmax : max (mahlerE r K n) 2 = mahlerE r K n := max_eq_left (two_le_mahlerE r K n)
  rw [hmax]
  have hE :
      3 ^ mahlerE r K n ≤
        3 * (850 * 2 ^ K * 2 ^ mahlerV r n * (n + K + 3) ^ (K + 2)) := by
    unfold mahlerE
    rw [pow_succ']
    refine Nat.mul_le_mul_left 3 (Nat.pow_log_le_self 3 ?_)
    positivity
  have hV : 2 ^ mahlerV r n ≤ 2 ^ (r + 2) * (n + 1) ^ (r + 1) := by
    unfold mahlerV
    rw [pow_succ', pow_mul']
    have hlog : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
    have hn2 : n + 2 ≤ 2 * (n + 1) := by omega
    have hpow : (2 ^ Nat.log 2 (n + 2)) ^ (r + 1) ≤ (2 * (n + 1)) ^ (r + 1) :=
      Nat.pow_le_pow_left (le_trans hlog hn2) (r + 1)
    calc
      2 * (2 ^ Nat.log 2 (n + 2)) ^ (r + 1) ≤ 2 * (2 * (n + 1)) ^ (r + 1) :=
        Nat.mul_le_mul_left 2 hpow
      _ = 2 ^ (r + 2) * (n + 1) ^ (r + 1) := by
        rw [mul_pow, ← mul_assoc, ← pow_succ']
  have hK : (n + K + 3) ^ (K + 2) ≤ (K + 3) ^ (K + 2) * (n + 1) ^ (K + 2) := by
    rw [← mul_pow]
    apply Nat.pow_le_pow_left
    have hmul : 1 * n ≤ (K + 3) * n := Nat.mul_le_mul_right n (by omega)
    rw [Nat.mul_add, mul_one]
    omega
  calc
    65 * 3 ^ mahlerE r K n
      ≤ 65 * (3 * (850 * 2 ^ K * 2 ^ mahlerV r n * (n + K + 3) ^ (K + 2))) :=
        Nat.mul_le_mul_left 65 hE
    _ ≤ 65 * (3 * (850 * 2 ^ K * (2 ^ (r + 2) * (n + 1) ^ (r + 1)) *
          ((K + 3) ^ (K + 2) * (n + 1) ^ (K + 2)))) := by
        refine Nat.mul_le_mul_left 65 (Nat.mul_le_mul_left 3 ?_)
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hV) hK
    _ = 65 * 3 * 850 * 2 ^ K * 2 ^ (r + 2) * (K + 3) ^ (K + 2) *
          ((n + 1) ^ (r + 1) * (n + 1) ^ (K + 2)) := by ring
    _ = 65 * 3 * 850 * 2 ^ K * 2 ^ (r + 2) * (K + 3) ^ (K + 2) *
          (n + 1) ^ (r + K + 3) := by
        rw [← pow_add, show r + 1 + (K + 2) = r + K + 3 by omega]

/-- **`C^r(ℤ₂)` countermodel (2d) — Odd polynomial denominators for `mahlerB`.** -/
theorem mahlerB_den_odd_and_poly (r K : ℕ) :
    (∀ b n, Odd (mahlerB r K b n).den) ∧
      ∃ C : ℕ, ∀ b n, (mahlerB r K b n).den ≤ C * (n + 1) ^ (r + K + 3) := by
  obtain ⟨C, hC⟩ := denBound_poly r K
  refine ⟨fun b n => odd_of_dvd_denBound r K n _ (mahlerB_den_dvd r K b n), C, fun b n => ?_⟩
  exact le_trans (Nat.le_of_dvd (by positivity) (mahlerB_den_dvd r K b n)) (hC n)

/-- **`C^r(ℤ₂)` countermodel (2e) — Odd polynomial denominators for `mahlerG`.** -/
theorem mahlerG_den_odd_and_poly (r K : ℕ) :
    (∀ b n, Odd (mahlerG r K b n).den) ∧
      ∃ C : ℕ, ∀ b n, (mahlerG r K b n).den ≤ C * (n + 1) ^ (r + K + 3) := by
  obtain ⟨C, hC⟩ := denBound_poly r K
  refine ⟨fun b n => odd_of_dvd_denBound r K n _ (mahlerG_den_dvd r K b n), C, fun b n => ?_⟩
  exact le_trans (Nat.le_of_dvd (by positivity) (mahlerG_den_dvd r K b n)) (hC n)

/-- **`C^r(ℤ₂)` countermodel (2f) — Odd polynomial denominators for `mahlerOrbitRat`.** -/
theorem mahlerOrbitRat_den_odd_and_poly (r K : ℕ) :
    (∀ b n, Odd (mahlerOrbitRat r K b n).den) ∧
      ∃ C : ℕ, ∀ b n, (mahlerOrbitRat r K b n).den ≤ C * (n + 1) ^ (r + K + 3) := by
  obtain ⟨C, hC⟩ := denBound_poly r K
  refine ⟨fun b n => ?_, max C 1, fun b n => ?_⟩
  · cases n with
    | zero => simp [mahlerOrbitRat]
    | succ n => exact odd_of_dvd_denBound r K n _ (mahlerOrbitRat_den_dvd r K b n)
  · cases n with
    | zero =>
      simp only [mahlerOrbitRat, Rat.den_ofNat, zero_add, one_pow, mul_one]
      exact le_max_right C 1
    | succ n =>
      calc
        (mahlerOrbitRat r K b (n + 1)).den
          ≤ 65 * 3 ^ max (mahlerE r K n) 2 :=
            Nat.le_of_dvd (by positivity) (mahlerOrbitRat_den_dvd r K b n)
        _ ≤ C * (n + 1) ^ (r + K + 3) := hC n
        _ ≤ max C 1 * (n + 1 + 1) ^ (r + K + 3) :=
            Nat.mul_le_mul (le_max_left C 1) (Nat.pow_le_pow_left (by omega) _)

/-! ### Bounds on `twoAdicEta` and `twoAdicXi` -/

private theorem hasSum_inv_sixteen_pow_shift (m₀ : ℕ) :
    HasSum (fun k : ℕ => (1 : ℝ) / (16 : ℝ) ^ (m₀ + k))
      (16 / (15 * (16 : ℝ) ^ m₀)) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (by norm_num : (1 / 16 : ℝ) < 1)).mul_left (1 / (16 : ℝ) ^ m₀)
  convert h using 1
  · funext k
    rw [pow_add, one_div_pow]
    ring
  · have hp : (16 : ℝ) ^ m₀ ≠ 0 := by positivity
    field_simp [hp]
    ring

private theorem summable_inv_sixteen_pow :
    Summable (fun m : ℕ => (1 : ℝ) / (16 : ℝ) ^ m) := by
  simpa using (hasSum_inv_sixteen_pow_shift 0).summable

private theorem summable_twoAdicEta_term (K : ℕ) (b : ℕ → Bool) :
    Summable (fun m : ℕ =>
      if twoAdicM0 K ≤ m ∧ b m then (1 : ℝ) / (16 : ℝ) ^ m else 0) := by
  refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => ?_)
    summable_inv_sixteen_pow
  split_ifs
  · exact le_rfl
  · positivity

private theorem twoAdicEta_nonneg (K : ℕ) (b : ℕ → Bool) : 0 ≤ twoAdicEta K b := by
  unfold twoAdicEta
  apply tsum_nonneg
  intro m
  split_ifs <;> positivity

private theorem twoAdicEta_lt_bound (K : ℕ) (b : ℕ → Bool) :
    twoAdicEta K b < 1 / (1700 * (2 : ℝ) ^ K * ((K + 3 : ℕ) : ℝ) ^ (K + 2)) := by
  set m₀ := twoAdicM0 K
  have hshift :
      twoAdicEta K b =
        ∑' k : ℕ, if b (m₀ + k) then (1 : ℝ) / (16 : ℝ) ^ (m₀ + k) else 0 := by
    unfold twoAdicEta
    have hsplit := (summable_twoAdicEta_term K b).sum_add_tsum_nat_add m₀
    have hpref :
        ∑ m ∈ Finset.range m₀,
            (if m₀ ≤ m ∧ b m then (1 : ℝ) / (16 : ℝ) ^ m else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      have hlt : m < m₀ := Finset.mem_range.mp hm
      simp [Nat.not_le_of_lt hlt]
    rw [← hsplit, hpref, zero_add]
    congr 1
    funext k
    have hle : twoAdicM0 K ≤ k + m₀ := Nat.le_add_left _ _
    simp [hle, Nat.add_comm]
  have hle_geo : twoAdicEta K b ≤ 16 / (15 * (16 : ℝ) ^ m₀) := by
    rw [hshift, ← (hasSum_inv_sixteen_pow_shift m₀).tsum_eq]
    have hs1 :
        Summable (fun k : ℕ => if b (m₀ + k) then (1 : ℝ) / (16 : ℝ) ^ (m₀ + k) else 0) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
        (fun k => by split_ifs <;> [exact le_rfl; positivity])
        (hasSum_inv_sixteen_pow_shift m₀).summable
    refine hs1.tsum_le_tsum (fun k => ?_) (hasSum_inv_sixteen_pow_shift m₀).summable
    split_ifs
    · exact le_rfl
    · positivity
  have hm0_ge : 2 ≤ m₀ := by
    dsimp [m₀, twoAdicM0]
    omega
  have hpow :
      1700 * 2 ^ K * (K + 3) ^ (K + 2) < 16 ^ (m₀ - 1) := by
    have hsub : m₀ - 1 = Nat.log 16 (1700 * 2 ^ K * (K + 3) ^ (K + 2)) + 1 := by
      dsimp [m₀, twoAdicM0]
    rw [hsub]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hpowR :
      1700 * (2 : ℝ) ^ K * ((K + 3 : ℕ) : ℝ) ^ (K + 2) < (16 : ℝ) ^ (m₀ - 1) := by
    exact_mod_cast hpow
  have h16eq : 16 / (15 * (16 : ℝ) ^ m₀) = 1 / (15 * (16 : ℝ) ^ (m₀ - 1)) := by
    have hm : m₀ = (m₀ - 1) + 1 := by omega
    conv_lhs => rw [hm, pow_succ]
    have hp : (16 : ℝ) ^ (m₀ - 1) ≠ 0 := by positivity
    field_simp [hp]
  refine lt_of_le_of_lt hle_geo ?_
  rw [h16eq]
  apply div_lt_div_of_pos_left (by norm_num) (by positivity)
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 16) (m₀ - 1)]

private theorem twoAdicXi_pos (K : ℕ) (b : ℕ → Bool) : 0 < twoAdicXi K b := by
  unfold twoAdicXi
  linarith [twoAdicEta_nonneg K b]

/-! ### Part (3): Strict `K`-monotonicity and exact BBP asymptotic decay -/

/-- Uniform perturbation bound between `mahlerG` and the base forcing `twoAdicBaseFRat`. -/
theorem mahlerG_sub_baseFRat_bound (r K : ℕ) (b : ℕ → Bool) (m : ℕ) :
    |(mahlerG r K b m : ℝ) - (twoAdicBaseFRat m : ℝ)| <
      1 / (100 * (2 : ℝ) ^ K * ((m + K + 2 : ℕ) : ℝ) ^ (K + 2)) := by
  cases m with
  | zero =>
    have h0 : mahlerG r K b 0 = twoAdicBaseFRat 0 := by
      rw [mahlerG_zero, twoAdicBaseB0]
    rw [h0, sub_self, abs_zero]
    positivity
  | succ m =>
    cases m with
    | zero =>
      have h1 :
          (mahlerG r K b 1 : ℝ) - (twoAdicBaseFRat 1 : ℝ) =
            16 * twoAdicEta K b +
              ((mahlerB r K b 1 : ℝ) -
                ((16 : ℝ) ^ 1 * twoAdicXi K b - (twoAdicBaseTRat 2 : ℝ))) := by
        have hb0 : (mahlerB r K b 0 : ℝ) = 16 / 5 - (twoAdicBaseTRat 1 : ℝ) := by
          rw [mahlerB_zero, twoAdicBaseB0, twoAdicBaseFRat]
          norm_num [twoAdicBaseTRat]
        have hf1 :
            (twoAdicBaseFRat 1 : ℝ) =
              16 * (twoAdicBaseTRat 1 : ℝ) - (twoAdicBaseTRat 2 : ℝ) := by
          simp [twoAdicBaseFRat]
        simp only [mahlerG, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, hb0, hf1,
          twoAdicXi, pow_one]
        ring
      rw [h1]
      have hδ1 := lt_of_le_of_lt (mahlerB_approx r K b 1 le_rfl) (mahlerStep_half_lt r K 1)
      have hη := twoAdicEta_lt_bound K b
      have hη0 := twoAdicEta_nonneg K b
      have hmono :
          1 / (1700 * (2 : ℝ) ^ K * ((1 + K + 3 : ℕ) : ℝ) ^ (K + 2)) ≤
            1 / (1700 * (2 : ℝ) ^ K * ((1 + K + 2 : ℕ) : ℝ) ^ (K + 2)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have hpow : ((1 + K + 2 : ℕ) : ℝ) ^ (K + 2) ≤ ((1 + K + 3 : ℕ) : ℝ) ^ (K + 2) :=
          pow_le_pow_left₀ (by positivity)
            (by exact_mod_cast (by omega : 1 + K + 2 ≤ 1 + K + 3)) _
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) K]
      have hη' :
          twoAdicEta K b < 1 / (1700 * (2 : ℝ) ^ K * ((1 + K + 2 : ℕ) : ℝ) ^ (K + 2)) := by
        simpa [show 1 + K + 2 = K + 3 by omega] using hη
      calc
        |16 * twoAdicEta K b +
            ((mahlerB r K b 1 : ℝ) -
              ((16 : ℝ) ^ 1 * twoAdicXi K b - (twoAdicBaseTRat 2 : ℝ)))|
          ≤ |16 * twoAdicEta K b| +
              |(mahlerB r K b 1 : ℝ) -
                ((16 : ℝ) ^ 1 * twoAdicXi K b - (twoAdicBaseTRat 2 : ℝ))| := abs_add_le _ _
        _ = 16 * twoAdicEta K b +
              |(mahlerB r K b 1 : ℝ) -
                ((16 : ℝ) ^ 1 * twoAdicXi K b - (twoAdicBaseTRat 2 : ℝ))| := by
            rw [abs_of_nonneg (by positivity)]
        _ < 16 * (1 / (1700 * (2 : ℝ) ^ K * ((1 + K + 2 : ℕ) : ℝ) ^ (K + 2))) +
              1 / (1700 * (2 : ℝ) ^ K * ((1 + K + 2 : ℕ) : ℝ) ^ (K + 2)) := by
            linarith [lt_of_lt_of_le hδ1 hmono]
        _ = 1 / (100 * (2 : ℝ) ^ K * ((1 + K + 2 : ℕ) : ℝ) ^ (K + 2)) := by ring
    | succ k =>
      set m := k + 1
      have hdiff :
          (mahlerG r K b (m + 1) : ℝ) - (twoAdicBaseFRat (m + 1) : ℝ) =
            ((mahlerB r K b (m + 1) : ℝ) -
              ((16 : ℝ) ^ (m + 1) * twoAdicXi K b - (twoAdicBaseTRat (m + 2) : ℝ))) -
              16 * ((mahlerB r K b m : ℝ) -
                ((16 : ℝ) ^ m * twoAdicXi K b - (twoAdicBaseTRat (m + 1) : ℝ))) := by
        have hf :
            (twoAdicBaseFRat (m + 1) : ℝ) =
              16 * (twoAdicBaseTRat (m + 1) : ℝ) - (twoAdicBaseTRat (m + 2) : ℝ) := by
          simp [twoAdicBaseFRat]
        simp only [mahlerG, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, hf, pow_succ]
        ring
      rw [hdiff]
      have hδ1 := lt_of_le_of_lt (mahlerB_approx r K b (m + 1) (by omega))
        (mahlerStep_half_lt r K (m + 1))
      have hδ0 := lt_of_le_of_lt (mahlerB_approx r K b m (by omega))
        (mahlerStep_half_lt r K m)
      have hmono :
          1 / (1700 * (2 : ℝ) ^ K * ((m + 1 + K + 3 : ℕ) : ℝ) ^ (K + 2)) ≤
            1 / (1700 * (2 : ℝ) ^ K * ((m + 1 + K + 2 : ℕ) : ℝ) ^ (K + 2)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have hpow :
            ((m + 1 + K + 2 : ℕ) : ℝ) ^ (K + 2) ≤ ((m + 1 + K + 3 : ℕ) : ℝ) ^ (K + 2) :=
          pow_le_pow_left₀ (by positivity)
            (by exact_mod_cast (by omega : m + 1 + K + 2 ≤ m + 1 + K + 3)) _
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) K]
      have heqidx : m + K + 3 = m + 1 + K + 2 := by omega
      rw [heqidx] at hδ0
      have htri :
          |((mahlerB r K b (m + 1) : ℝ) -
              ((16 : ℝ) ^ (m + 1) * twoAdicXi K b - (twoAdicBaseTRat (m + 2) : ℝ))) -
              16 * ((mahlerB r K b m : ℝ) -
                ((16 : ℝ) ^ m * twoAdicXi K b - (twoAdicBaseTRat (m + 1) : ℝ)))| ≤
            |(mahlerB r K b (m + 1) : ℝ) -
              ((16 : ℝ) ^ (m + 1) * twoAdicXi K b - (twoAdicBaseTRat (m + 2) : ℝ))| +
              16 * |(mahlerB r K b m : ℝ) -
                ((16 : ℝ) ^ m * twoAdicXi K b - (twoAdicBaseTRat (m + 1) : ℝ))| := by
        calc
          _ ≤ |(mahlerB r K b (m + 1) : ℝ) -
                ((16 : ℝ) ^ (m + 1) * twoAdicXi K b - (twoAdicBaseTRat (m + 2) : ℝ))| +
              |16 * ((mahlerB r K b m : ℝ) -
                ((16 : ℝ) ^ m * twoAdicXi K b - (twoAdicBaseTRat (m + 1) : ℝ)))| := abs_sub _ _
          _ = _ := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      calc
        _ ≤ _ := htri
        _ < 1 / (1700 * (2 : ℝ) ^ K * ((m + 1 + K + 2 : ℕ) : ℝ) ^ (K + 2)) +
              16 * (1 / (1700 * (2 : ℝ) ^ K * ((m + 1 + K + 2 : ℕ) : ℝ) ^ (K + 2))) := by
            linarith [lt_of_lt_of_le hδ1 hmono]
        _ = 1 / (100 * (2 : ℝ) ^ K * ((m + 1 + K + 2 : ℕ) : ℝ) ^ (K + 2)) := by ring

private theorem altDiff_succ (f : ℕ → ℝ) (j n : ℕ) :
    ∑ i ∈ Finset.range (j + 2), (-1 : ℝ) ^ i * ((j + 1).choose i : ℝ) * f (n + i) =
      (∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * f (n + i)) -
        (∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * f (n + 1 + i)) := by
  rw [Finset.sum_range_succ', Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul, one_mul,
    Nat.add_zero]
  have hsplit :
      ∑ k ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ (k + 1) * ((j + 1).choose (k + 1) : ℝ) * f (n + (k + 1)) =
        (∑ k ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ (k + 1) * (j.choose (k + 1) : ℝ) * f (n + (k + 1))) -
          (∑ k ∈ Finset.range (j + 1),
            (-1 : ℝ) ^ k * (j.choose k : ℝ) * f (n + 1 + k)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ, show n + (k + 1) = n + 1 + k by omega]
    ring
  rw [hsplit]
  have hfirst :
      (∑ k ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ (k + 1) * (j.choose (k + 1) : ℝ) * f (n + (k + 1))) + f n =
        ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * f (n + i) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self j), Nat.cast_zero,
      mul_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ']
    simp
  rw [show f (n + 0) = f n from rfl, ← hfirst]
  ring

private theorem altDiff_inv_linear (a : ℝ) (ha : 0 < a) (j : ℕ) :
    ∀ n : ℕ,
      ∑ i ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ i * (j.choose i : ℝ) * (1 / (8 * ((n + i : ℕ) : ℝ) + a)) =
        (8 : ℝ) ^ j * (j.factorial : ℝ) /
          ∏ k ∈ Finset.range (j + 1), (8 * ((n + k : ℕ) : ℝ) + a) := by
  induction j with
  | zero =>
    intro n
    simp
  | succ j ih =>
    intro n
    rw [altDiff_succ (fun m => 1 / (8 * (m : ℝ) + a)) j n, ih n, ih (n + 1)]
    set P₁ := ∏ k ∈ Finset.range (j + 1), (8 * ((n + k : ℕ) : ℝ) + a)
    set P₂ := ∏ k ∈ Finset.range (j + 1), (8 * ((n + 1 + k : ℕ) : ℝ) + a)
    set P₃ := ∏ k ∈ Finset.range (j + 2), (8 * ((n + k : ℕ) : ℝ) + a)
    have hprod_lo : P₃ = P₁ * (8 * ((n + (j + 1) : ℕ) : ℝ) + a) :=
      Finset.prod_range_succ _ (j + 1)
    have hprod_hi : P₃ = (8 * (n : ℝ) + a) * P₂ := by
      dsimp [P₃, P₂]
      rw [Finset.prod_range_succ']
      simp only [Nat.add_zero]
      rw [mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro k _
      rw [show n + (k + 1) = n + 1 + k by omega]
    have hp1 : 0 < P₁ := Finset.prod_pos (fun k _ => by positivity)
    have hp2 : 0 < P₂ := Finset.prod_pos (fun k _ => by positivity)
    have hp3 : 0 < P₃ := Finset.prod_pos (fun k _ => by positivity)
    rw [div_sub_div _ _ hp1.ne' hp2.ne', div_eq_div_iff (mul_ne_zero hp1.ne' hp2.ne') hp3.ne']
    have hkey : (P₂ - P₁) * P₃ = (8 * ((j + 1 : ℕ) : ℝ)) * (P₁ * P₂) := by
      have hsub :
          (8 * ((n + (j + 1) : ℕ) : ℝ) + a) - (8 * (n : ℝ) + a) =
            8 * ((j + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      calc
        (P₂ - P₁) * P₃ = P₂ * P₃ - P₁ * P₃ := by ring
        _ = P₂ * (P₁ * (8 * ((n + (j + 1) : ℕ) : ℝ) + a)) -
              P₁ * ((8 * (n : ℝ) + a) * P₂) := by
            rw [← hprod_lo, ← hprod_hi]
        _ = ((8 * ((n + (j + 1) : ℕ) : ℝ) + a) - (8 * (n : ℝ) + a)) * (P₁ * P₂) := by ring
        _ = (8 * ((j + 1 : ℕ) : ℝ)) * (P₁ * P₂) := by rw [hsub]
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    calc
      ((8 : ℝ) ^ j * (j.factorial : ℝ) * P₂ -
          P₁ * ((8 : ℝ) ^ j * (j.factorial : ℝ))) * P₃
        = (8 : ℝ) ^ j * (j.factorial : ℝ) * ((P₂ - P₁) * P₃) := by ring
      _ = (8 : ℝ) ^ j * (j.factorial : ℝ) * ((8 * ((j + 1 : ℕ) : ℝ)) * (P₁ * P₂)) := by
          rw [hkey]
      _ = (8 : ℝ) ^ j * 8 * (((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ)) *
          (P₁ * P₂) := by ring

private theorem altDiff_baseTRat_eq (j n : ℕ) :
    ∑ i ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ i * (j.choose i : ℝ) * (twoAdicBaseTRat (n + i) : ℝ) =
      (1 / 4 : ℝ) * ((8 : ℝ) ^ j * (j.factorial : ℝ)) *
        (1 / (∏ k ∈ Finset.range (j + 1), (8 * ((n + k : ℕ) : ℝ) + 1)) -
          1 / (∏ k ∈ Finset.range (j + 1), (8 * ((n + k : ℕ) : ℝ) + 5))) := by
  have hpart : ∀ m : ℕ,
      (twoAdicBaseTRat m : ℝ) =
        (1 / 4 : ℝ) * (1 / (8 * (m : ℝ) + 1) - 1 / (8 * (m : ℝ) + 5)) := by
    intro m
    unfold twoAdicBaseTRat
    push_cast
    have h1 : (8 * (m : ℝ) + 1) ≠ 0 := by positivity
    have h5 : (8 * (m : ℝ) + 5) ≠ 0 := by positivity
    field_simp [h1, h5]
    ring
  calc
    ∑ i ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ i * (j.choose i : ℝ) * (twoAdicBaseTRat (n + i) : ℝ)
      = (1 / 4 : ℝ) *
          ((∑ i ∈ Finset.range (j + 1),
              (-1 : ℝ) ^ i * (j.choose i : ℝ) * (1 / (8 * ((n + i : ℕ) : ℝ) + 1))) -
            (∑ i ∈ Finset.range (j + 1),
              (-1 : ℝ) ^ i * (j.choose i : ℝ) * (1 / (8 * ((n + i : ℕ) : ℝ) + 5)))) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hpart (n + i)]
        ring
    _ = _ := by
        rw [altDiff_inv_linear 1 (by norm_num) j n, altDiff_inv_linear 5 (by norm_num) j n]
        ring

private theorem altDiff_baseTRat_pos (j n : ℕ) :
    0 < ∑ i ∈ Finset.range (j + 1),
      (-1 : ℝ) ^ i * (j.choose i : ℝ) * (twoAdicBaseTRat (n + i) : ℝ) := by
  rw [altDiff_baseTRat_eq]
  have hp1 : 0 < ∏ k ∈ Finset.range (j + 1), (8 * ((n + k : ℕ) : ℝ) + 1) :=
    Finset.prod_pos (fun k _ => by positivity)
  have hlt :
      ∏ k ∈ Finset.range (j + 1), (8 * ((n + k : ℕ) : ℝ) + 1) <
        ∏ k ∈ Finset.range (j + 1), (8 * ((n + k : ℕ) : ℝ) + 5) := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hle :
        ∏ k ∈ Finset.range j, (8 * ((n + k : ℕ) : ℝ) + 1) ≤
          ∏ k ∈ Finset.range j, (8 * ((n + k : ℕ) : ℝ) + 5) :=
      Finset.prod_le_prod₀ (fun k _ => by positivity) (fun k _ => by linarith)
    have hpos : 0 < ∏ k ∈ Finset.range j, (8 * ((n + k : ℕ) : ℝ) + 1) :=
      Finset.prod_pos (fun k _ => by positivity)
    have hlast : (8 * ((n + j : ℕ) : ℝ) + 1) < (8 * ((n + j : ℕ) : ℝ) + 5) := by linarith
    have h1 :
        (∏ k ∈ Finset.range j, (8 * ((n + k : ℕ) : ℝ) + 1)) *
            (8 * ((n + j : ℕ) : ℝ) + 1) <
          (∏ k ∈ Finset.range j, (8 * ((n + k : ℕ) : ℝ) + 1)) *
            (8 * ((n + j : ℕ) : ℝ) + 5) :=
      mul_lt_mul_of_pos_left hlast hpos
    have h2 :
        (∏ k ∈ Finset.range j, (8 * ((n + k : ℕ) : ℝ) + 1)) *
            (8 * ((n + j : ℕ) : ℝ) + 5) ≤
          (∏ k ∈ Finset.range j, (8 * ((n + k : ℕ) : ℝ) + 5)) *
            (8 * ((n + j : ℕ) : ℝ) + 5) :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    linarith
  have hinv :
      1 / (∏ k ∈ Finset.range (j + 1), (8 * ((n + k : ℕ) : ℝ) + 5)) <
        1 / (∏ k ∈ Finset.range (j + 1), (8 * ((n + k : ℕ) : ℝ) + 1)) :=
    one_div_lt_one_div_of_lt hp1 hlt
  have hfac : 0 < (1 / 4 : ℝ) * ((8 : ℝ) ^ j * (j.factorial : ℝ)) := by
    have : 0 < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    positivity
  exact mul_pos hfac (sub_pos.mpr hinv)

private theorem altDiff_baseFRat_lower (j n : ℕ) :
    15 / (64 * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2)) <
      ∑ i ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ i * (j.choose i : ℝ) * (twoAdicBaseFRat (n + i) : ℝ) := by
  have hF :
      ∑ i ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ i * (j.choose i : ℝ) * (twoAdicBaseFRat (n + i) : ℝ) =
        16 * (∑ i ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ i * (j.choose i : ℝ) * (twoAdicBaseTRat (n + i) : ℝ)) -
          (∑ i ∈ Finset.range (j + 1),
            (-1 : ℝ) ^ i * (j.choose i : ℝ) * (twoAdicBaseTRat (n + 1 + i) : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hf :
        (twoAdicBaseFRat (n + i) : ℝ) =
          16 * (twoAdicBaseTRat (n + i) : ℝ) - (twoAdicBaseTRat (n + 1 + i) : ℝ) := by
      simp [twoAdicBaseFRat, show n + i + 1 = n + 1 + i by omega]
    rw [hf]
    ring
  have hdec :
      ∑ i ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ i * (j.choose i : ℝ) * (twoAdicBaseTRat (n + 1 + i) : ℝ) <
        ∑ i ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ i * (j.choose i : ℝ) * (twoAdicBaseTRat (n + i) : ℝ) := by
    have hpos := altDiff_baseTRat_pos (j + 1) n
    rw [altDiff_succ (fun m => (twoAdicBaseTRat m : ℝ)) j n] at hpos
    linarith
  have h15 :
      15 * (∑ i ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ i * (j.choose i : ℝ) * (twoAdicBaseTRat (n + i) : ℝ)) <
        ∑ i ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ i * (j.choose i : ℝ) * (twoAdicBaseFRat (n + i) : ℝ) := by
    linarith
  refine lt_of_le_of_lt ?_ h15
  rw [altDiff_baseTRat_eq]
  set P₁ := ∏ k ∈ Finset.range (j + 1), (8 * ((n + k : ℕ) : ℝ) + 1)
  set P₅ := ∏ k ∈ Finset.range (j + 1), (8 * ((n + k : ℕ) : ℝ) + 5)
  set P₁' := ∏ k ∈ Finset.range j, (8 * ((n + k : ℕ) : ℝ) + 1)
  set P₅' := ∏ k ∈ Finset.range j, (8 * ((n + k : ℕ) : ℝ) + 5)
  have hP₁ : P₁ = P₁' * (8 * ((n + j : ℕ) : ℝ) + 1) := Finset.prod_range_succ _ j
  have hP₅ : P₅ = P₅' * (8 * ((n + j : ℕ) : ℝ) + 5) := Finset.prod_range_succ _ j
  have hP₁pos : 0 < P₁ := Finset.prod_pos (fun k _ => by positivity)
  have hP₅pos : 0 < P₅ := Finset.prod_pos (fun k _ => by positivity)
  have hP'le : P₁' ≤ P₅' :=
    Finset.prod_le_prod₀ (fun k _ => by positivity) (fun k _ => by linarith)
  have hPdiff : 4 * P₁' ≤ P₅ - P₁ := by
    have hmul :
        P₁' * (8 * ((n + j : ℕ) : ℝ) + 5) ≤ P₅' * (8 * ((n + j : ℕ) : ℝ) + 5) :=
      mul_le_mul_of_nonneg_right hP'le (by positivity)
    linarith [hP₁, hP₅]
  have hinv_diff :
      4 / ((8 * ((n + j : ℕ) : ℝ) + 1) * P₅) ≤ 1 / P₁ - 1 / P₅ := by
    rw [div_sub_div _ _ hP₁pos.ne' hP₅pos.ne', one_mul, mul_one,
      div_le_div_iff₀ (by positivity) (mul_pos hP₁pos hP₅pos)]
    have hstep : 4 * (P₁ * P₅) = (4 * P₁') * ((8 * ((n + j : ℕ) : ℝ) + 1) * P₅) := by
      rw [hP₁]
      ring
    rw [hstep]
    exact mul_le_mul_of_nonneg_right hPdiff (by positivity)
  have hP₅_le : P₅ ≤ (8 * ((n + j + 2 : ℕ) : ℝ)) ^ (j + 1) := by
    calc
      P₅ ≤ ∏ _k ∈ Finset.range (j + 1), (8 * ((n + j + 2 : ℕ) : ℝ)) := by
        apply Finset.prod_le_prod₀ (fun k _ => by positivity)
        intro k hk
        have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hle : (n + k : ℝ) ≤ (n + j : ℝ) := by exact_mod_cast (by omega : n + k ≤ n + j)
        push_cast
        linarith
      _ = (8 * ((n + j + 2 : ℕ) : ℝ)) ^ (j + 1) := by simp
  have ha_le : (8 * ((n + j : ℕ) : ℝ) + 1) ≤ 8 * ((n + j + 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hden_le :
      (8 * ((n + j : ℕ) : ℝ) + 1) * P₅ ≤ (8 * ((n + j + 2 : ℕ) : ℝ)) ^ (j + 2) := by
    rw [pow_succ']
    exact mul_le_mul ha_le hP₅_le hP₅pos.le (by positivity)
  have hfac1 : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  calc
    15 / (64 * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2))
      = 15 * (1 / 4 : ℝ) * (8 : ℝ) ^ j * 1 *
          (4 / (8 * ((n + j + 2 : ℕ) : ℝ)) ^ (j + 2)) := by
        rw [mul_pow, pow_succ, pow_succ]
        have hpos : ((n + j + 2 : ℕ) : ℝ) ^ (j + 2) ≠ 0 := by positivity
        field_simp [hpos]
        ring
    _ ≤ 15 * (1 / 4 : ℝ) * (8 : ℝ) ^ j * (j.factorial : ℝ) *
          (4 / ((8 * ((n + j : ℕ) : ℝ) + 1) * P₅)) := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · exact mul_le_mul_of_nonneg_left hfac1 (by positivity)
        · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le
    _ ≤ 15 * ((1 / 4 : ℝ) * ((8 : ℝ) ^ j * (j.factorial : ℝ)) * (1 / P₁ - 1 / P₅)) := by
        have heq :
            15 * ((1 / 4 : ℝ) * ((8 : ℝ) ^ j * (j.factorial : ℝ)) * (1 / P₁ - 1 / P₅)) =
              15 * (1 / 4 : ℝ) * (8 : ℝ) ^ j * (j.factorial : ℝ) *
                (1 / P₁ - 1 / P₅) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hinv_diff (by positivity)

/-- **`C^r(ℤ₂)` countermodel (3a) — Strict `K`-monotonicity of `mahlerG`.** -/
theorem mahlerG_k_monotone (r K : ℕ) (b : ℕ → Bool) :
    ∀ n : ℕ, ∀ j ≤ K,
      0 < ∑ i ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ i * (j.choose i : ℝ) * (mahlerG r K b (n + i) : ℝ) := by
  intro n j hj
  have hsplit :
      ∑ i ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ i * (j.choose i : ℝ) * (mahlerG r K b (n + i) : ℝ) =
        (∑ i ∈ Finset.range (j + 1),
            (-1 : ℝ) ^ i * (j.choose i : ℝ) * (twoAdicBaseFRat (n + i) : ℝ)) +
          (∑ i ∈ Finset.range (j + 1),
            (-1 : ℝ) ^ i * (j.choose i : ℝ) *
              ((mahlerG r K b (n + i) : ℝ) - (twoAdicBaseFRat (n + i) : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have herr :
      |∑ i ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ i * (j.choose i : ℝ) *
            ((mahlerG r K b (n + i) : ℝ) - (twoAdicBaseFRat (n + i) : ℝ))| ≤
        1 / (100 * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2)) := by
    calc
      |∑ i ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ i * (j.choose i : ℝ) *
            ((mahlerG r K b (n + i) : ℝ) - (twoAdicBaseFRat (n + i) : ℝ))|
        ≤ ∑ i ∈ Finset.range (j + 1),
            |(-1 : ℝ) ^ i * (j.choose i : ℝ) *
              ((mahlerG r K b (n + i) : ℝ) - (twoAdicBaseFRat (n + i) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) *
              (1 / (100 * (2 : ℝ) ^ K * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2))) := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _)]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hbd := (mahlerG_sub_baseFRat_bound r K b (n + i)).le
          refine le_trans hbd (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
          have hbase : ((n + j + 2 : ℕ) : ℝ) ≤ ((n + i + K + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n + j + 2 ≤ n + i + K + 2)
          have h1 : (1 : ℝ) ≤ ((n + j + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ n + j + 2)
          have hpow :
              ((n + j + 2 : ℕ) : ℝ) ^ (j + 2) ≤ ((n + i + K + 2 : ℕ) : ℝ) ^ (K + 2) :=
            le_trans (pow_le_pow_right₀ h1 (by omega : j + 2 ≤ K + 2))
              (pow_le_pow_left₀ (by positivity) hbase (K + 2))
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) K]
      _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) *
            (1 / (100 * (2 : ℝ) ^ K * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2))) := by
          rw [Finset.sum_mul]
      _ = (2 : ℝ) ^ j * (1 / (100 * (2 : ℝ) ^ K * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2))) := by
          rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (2 : ℝ) ^ K * (1 / (100 * (2 : ℝ) ^ K * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2))) := by
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
      _ = 1 / (100 * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2)) := by
          have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
          field_simp [h2K]
  have hmain := altDiff_baseFRat_lower j n
  have hcmp :
      1 / (100 * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2)) <
        15 / (64 * ((n + j + 2 : ℕ) : ℝ) ^ (j + 2)) := by
    have hp : (0 : ℝ) < ((n + j + 2 : ℕ) : ℝ) ^ (j + 2) := by positivity
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have herr_lo := (abs_le.mp herr).1
  rw [hsplit]
  linarith

/-- Every `mahlerG r K b n` is strictly positive. -/
theorem mahlerG_pos (r K : ℕ) (b : ℕ → Bool) (n : ℕ) : 0 < (mahlerG r K b n : ℝ) := by
  have h := mahlerG_k_monotone r K b n 0 (Nat.zero_le K)
  simpa using h

/-- **`C^r(ℤ₂)` countermodel (3b) — Exact BBP leading asymptotic decay
`15 / (64 n²) + O(n⁻³)`.** -/
theorem mahlerG_bbp_asymptotic (r K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, ∀ b : ℕ → Bool, ∀ n : ℕ, 1 ≤ n →
      |(mahlerG r K b n : ℝ) - 15 / (64 * (n : ℝ) ^ 2)| ≤ C / (n : ℝ) ^ 3 := by
  refine ⟨3, fun b n hn => ?_⟩
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hpert : |(mahlerG r K b n : ℝ) - (twoAdicBaseFRat n : ℝ)| ≤ 1 / (n : ℝ) ^ 3 := by
    refine le_trans (mahlerG_sub_baseFRat_bound r K b n).le ?_
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have hpow : (n : ℝ) ^ 3 ≤ ((n + K + 2 : ℕ) : ℝ) ^ (K + 2) := by
      have h1 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ (K + 2) := pow_le_pow_right₀ hnR (by omega)
      have h2 : (n : ℝ) ^ (K + 2) ≤ ((n + K + 2 : ℕ) : ℝ) ^ (K + 2) :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : n ≤ n + K + 2)) _
      exact le_trans h1 h2
    have h2K : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    nlinarith [pow_pos (by linarith : (0 : ℝ) < (n : ℝ)) 3]
  have hbase : |(twoAdicBaseFRat n : ℝ) - 15 / (64 * (n : ℝ) ^ 2)| ≤ 2 / (n : ℝ) ^ 3 := by
    have hsplit :
        (twoAdicBaseFRat n : ℝ) - 15 / (64 * (n : ℝ) ^ 2) =
          (16 / ((8 * (n : ℝ) + 1) * (8 * (n : ℝ) + 5)) - 16 / (64 * (n : ℝ) ^ 2)) +
            (1 / (64 * (n : ℝ) ^ 2) - 1 / ((8 * (n : ℝ) + 9) * (8 * (n : ℝ) + 13))) := by
      unfold twoAdicBaseFRat twoAdicBaseTRat
      push_cast
      ring
    have hpart1 :
        |16 / ((8 * (n : ℝ) + 1) * (8 * (n : ℝ) + 5)) - 16 / (64 * (n : ℝ) ^ 2)| ≤
          1 / (n : ℝ) ^ 3 := by
      have h1 : (8 * (n : ℝ) + 1) ≠ 0 := by positivity
      have h5 : (8 * (n : ℝ) + 5) ≠ 0 := by positivity
      have heq :
          16 / ((8 * (n : ℝ) + 1) * (8 * (n : ℝ) + 5)) - 16 / (64 * (n : ℝ) ^ 2) =
            -(16 * (48 * (n : ℝ) + 5) /
              (64 * (n : ℝ) ^ 2 * ((8 * (n : ℝ) + 1) * (8 * (n : ℝ) + 5)))) := by
        field_simp [h1, h5, hn0]
        ring
      rw [heq, abs_neg, abs_of_pos (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hpart2 :
        |1 / (64 * (n : ℝ) ^ 2) - 1 / ((8 * (n : ℝ) + 9) * (8 * (n : ℝ) + 13))| ≤
          1 / (n : ℝ) ^ 3 := by
      have h9 : (8 * (n : ℝ) + 9) ≠ 0 := by positivity
      have h13 : (8 * (n : ℝ) + 13) ≠ 0 := by positivity
      have heq :
          1 / (64 * (n : ℝ) ^ 2) - 1 / ((8 * (n : ℝ) + 9) * (8 * (n : ℝ) + 13)) =
            (176 * (n : ℝ) + 117) /
              (64 * (n : ℝ) ^ 2 * ((8 * (n : ℝ) + 9) * (8 * (n : ℝ) + 13))) := by
        field_simp [h9, h13, hn0]
        ring
      rw [heq, abs_of_pos (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    rw [hsplit]
    calc
      _ ≤ |16 / ((8 * (n : ℝ) + 1) * (8 * (n : ℝ) + 5)) - 16 / (64 * (n : ℝ) ^ 2)| +
            |1 / (64 * (n : ℝ) ^ 2) - 1 / ((8 * (n : ℝ) + 9) * (8 * (n : ℝ) + 13))| :=
          abs_add_le _ _
      _ ≤ 1 / (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 3 := add_le_add hpart1 hpart2
      _ = 2 / (n : ℝ) ^ 3 := by ring
  have htri :
      (mahlerG r K b n : ℝ) - 15 / (64 * (n : ℝ) ^ 2) =
        ((mahlerG r K b n : ℝ) - (twoAdicBaseFRat n : ℝ)) +
          ((twoAdicBaseFRat n : ℝ) - 15 / (64 * (n : ℝ) ^ 2)) := by ring
  rw [htri]
  calc
    _ ≤ |(mahlerG r K b n : ℝ) - (twoAdicBaseFRat n : ℝ)| +
          |(twoAdicBaseFRat n : ℝ) - 15 / (64 * (n : ℝ) ^ 2)| := abs_add_le _ _
    _ ≤ 1 / (n : ℝ) ^ 3 + 2 / (n : ℝ) ^ 3 := add_le_add hpert hbase
    _ = 3 / (n : ℝ) ^ 3 := by ring

/-! ### Part (4): Exact weighted sum and non-disjunctivity -/

/-- **`C^r(ℤ₂)` countermodel (4a) — Exact weighted sum `∑ g_n / 16^n = twoAdicXi K b`.** -/
theorem mahlerG_hasSum_xi (r K : ℕ) (b : ℕ → Bool) :
    HasSum (fun n : ℕ => (mahlerG r K b n : ℝ) / (16 : ℝ) ^ n) (twoAdicXi K b) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun n => div_nonneg (mahlerG_pos r K b n).le (by positivity))]
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hpart : ∀ n : ℕ,
      ∑ j ∈ Finset.range (n + 1), (mahlerG r K b j : ℝ) / (16 : ℝ) ^ j =
        (mahlerB r K b n : ℝ) / (16 : ℝ) ^ n := by
    intro n
    have hsumQ := congrArg (fun q : ℚ => (q : ℝ) / (16 : ℝ) ^ n)
      (mahlerG_weighted_prefix_sum r K b n)
    rw [Rat.cast_sum, Finset.sum_div] at hsumQ
    rw [← hsumQ]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    push_cast
    rw [pow_sub₀ (16 : ℝ) (by norm_num : (16 : ℝ) ≠ 0) hjn]
    field_simp
  simp_rw [hpart]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have htop : Filter.Tendsto (fun n : ℕ => (2 : ℝ) / (16 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    have hgeo : Filter.Tendsto (fun n : ℕ => (1 / 16 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [one_div_pow, div_eq_mul_inv] using hgeo.const_mul (2 : ℝ)
  refine squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_ htop
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs]
  have h16pos : (0 : ℝ) < (16 : ℝ) ^ n := by positivity
  have hdiff :
      (mahlerB r K b n : ℝ) / (16 : ℝ) ^ n - twoAdicXi K b =
        (((mahlerB r K b n : ℝ) -
          ((16 : ℝ) ^ n * twoAdicXi K b - (twoAdicBaseTRat (n + 1) : ℝ))) -
            (twoAdicBaseTRat (n + 1) : ℝ)) / (16 : ℝ) ^ n := by
    field_simp [h16pos.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos h16pos]
  apply div_le_div_of_nonneg_right _ h16pos.le
  have hδ :
      |(mahlerB r K b n : ℝ) -
          ((16 : ℝ) ^ n * twoAdicXi K b - (twoAdicBaseTRat (n + 1) : ℝ))| ≤ 1 := by
    refine le_trans (mahlerB_approx r K b n hn) (le_trans (mahlerStep_half_lt r K n).le ?_)
    rw [div_le_one (by positivity)]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ ((n + K + 3 : ℕ) : ℝ) ^ (K + 2) :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n + K + 3))
    nlinarith
  have ht : |(twoAdicBaseTRat (n + 1) : ℝ)| ≤ 1 := by
    unfold twoAdicBaseTRat
    push_cast
    rw [abs_of_pos (by positivity), div_le_one (by positivity)]
    nlinarith
  linarith [abs_sub ((mahlerB r K b n : ℝ) -
    ((16 : ℝ) ^ n * twoAdicXi K b - (twoAdicBaseTRat (n + 1) : ℝ)))
    (twoAdicBaseTRat (n + 1) : ℝ)]

private theorem fract_pow_mul_twoAdicXi_mem_Icc (K : ℕ) (b : ℕ → Bool) (n : ℕ) :
    Int.fract ((16 : ℝ) ^ n * twoAdicXi K b) ∈ Set.Icc (1 / 5 : ℝ) (4 / 15) := by
  let d : ℕ → ℕ := fun k => 3 + if twoAdicM0 K ≤ k + 1 ∧ b (k + 1) then 1 else 0
  have hd_bounds : ∀ k, 3 ≤ d k ∧ d k ≤ 4 := fun k => by
    dsimp [d]
    split_ifs <;> omega
  have hsum_three : HasSum (fun k : ℕ => (3 : ℝ) / (16 : ℝ) ^ (k + 1)) (1 / 5) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
      (by norm_num : (1 / 16 : ℝ) < 1)).mul_left (3 / 16 : ℝ)
    convert h using 1
    · funext k
      rw [one_div_pow, pow_succ]
      ring
    · ring
  have hsum_eta_shift :
      HasSum (fun k : ℕ =>
          if twoAdicM0 K ≤ k + 1 ∧ b (k + 1) then (1 : ℝ) / (16 : ℝ) ^ (k + 1) else 0)
        (twoAdicEta K b) := by
    have hs := (summable_twoAdicEta_term K b).hasSum
    have hm0 : twoAdicM0 K ≠ 0 := by
      unfold twoAdicM0
      omega
    have h1 := (hasSum_nat_add_iff' 1).mpr hs
    simpa [Finset.sum_range_one, hm0, Nat.add_comm, twoAdicEta] using h1
  have hsum_d : HasSum (fun k : ℕ => (d k : ℝ) / (16 : ℝ) ^ (k + 1)) (twoAdicXi K b - 3) := by
    have h := hsum_three.add hsum_eta_shift
    convert h using 1
    · funext k
      dsimp [d]
      split_ifs <;> push_cast <;> ring
    · unfold twoAdicXi
      ring
  have htail := (hasSum_nat_add_iff' n).mpr (hsum_d.mul_left ((16 : ℝ) ^ n))
  have hshift :
      HasSum (fun r : ℕ => (d (n + r) : ℝ) / (16 : ℝ) ^ (r + 1))
        ((16 : ℝ) ^ n * (twoAdicXi K b - 3) -
          ∑ k ∈ Finset.range n, (16 : ℝ) ^ n * ((d k : ℝ) / (16 : ℝ) ^ (k + 1))) := by
    convert htail using 1
    · funext r
      rw [Nat.add_comm r n, Nat.add_assoc, pow_add]
      field_simp
      ring
  have hpref :
      (∑ k ∈ Finset.range n, (16 : ℝ) ^ n * ((d k : ℝ) / (16 : ℝ) ^ (k + 1))) =
        ((∑ k ∈ Finset.range n, d k * 16 ^ (n - (k + 1)) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      pow_sub₀ (16 : ℝ) (by norm_num : (16 : ℝ) ≠ 0) hkn]
    ring
  set tailVal : ℝ := ∑' r : ℕ, (d (n + r) : ℝ) / (16 : ℝ) ^ (r + 1)
  have htail_mem : tailVal ∈ Set.Icc (1 / 5 : ℝ) (4 / 15) := by
    have hsum_four : HasSum (fun k : ℕ => (4 : ℝ) / (16 : ℝ) ^ (k + 1)) (4 / 15) := by
      have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
        (by norm_num : (1 / 16 : ℝ) < 1)).mul_left (4 / 16 : ℝ)
      convert h using 1
      · funext k
        rw [one_div_pow, pow_succ]
        ring
      · ring
    constructor
    · rw [← hsum_three.tsum_eq]
      exact hsum_three.summable.tsum_le_tsum
        (fun r => div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (hd_bounds (n + r)).1) (by positivity))
        hshift.summable
    · rw [← hsum_four.tsum_eq]
      exact hshift.summable.tsum_le_tsum
        (fun r => div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (hd_bounds (n + r)).2) (by positivity))
        hsum_four.summable
  have hEq :
      (16 : ℝ) ^ n * twoAdicXi K b =
        ((3 * 16 ^ n +
          ∑ k ∈ Finset.range n, d k * 16 ^ (n - (k + 1)) : ℕ) : ℝ) + tailVal := by
    have hts : tailVal = (16 : ℝ) ^ n * (twoAdicXi K b - 3) -
        ((∑ k ∈ Finset.range n, d k * 16 ^ (n - (k + 1)) : ℕ) : ℝ) := by
      rw [← hpref]
      exact hshift.tsum_eq
    rw [hts]
    push_cast
    ring
  have hfr : Int.fract ((16 : ℝ) ^ n * twoAdicXi K b) = tailVal := by
    rw [hEq]
    have hcast :
        ((3 * 16 ^ n + ∑ k ∈ Finset.range n, d k * 16 ^ (n - (k + 1)) : ℕ) : ℝ) =
          (((3 * 16 ^ n +
            ∑ k ∈ Finset.range n, d k * 16 ^ (n - (k + 1)) : ℕ) : ℤ) : ℝ) := by
      norm_cast
    rw [hcast, Int.fract_intCast_add,
      Int.fract_eq_self.mpr ⟨by linarith [htail_mem.1], by linarith [htail_mem.2]⟩]
  rw [hfr]
  exact htail_mem

/-- **`C^r(ℤ₂)` countermodel (4b) — Non-disjunctivity of `twoAdicXi K b` in base `16`.** -/
theorem twoAdicXi_not_isDisjunctive (K : ℕ) (b : ℕ → Bool) :
    ¬ IsDisjunctive 16 (twoAdicXi K b) := by
  intro hdisj
  let zeroWord : Fin 1 → Fin 16 := fun _ => ⟨0, by decide⟩
  obtain ⟨n, hn⟩ := hdisj 1 zeroWord
  have hmem := (block_iff_mem_interval (twoAdicXi K b) (twoAdicXi_pos K b).le n 1 zeroWord).mp hn
  have hbv : blockValue 1 zeroWord = 0 := by decide
  rw [hbv] at hmem
  have hIcc := fract_pow_mul_twoAdicXi_mem_Icc K b n
  norm_num at hmem
  linarith [hIcc.1, hmem]

/-! ### Part (5): Permanent strict interval avoidance -/

/-- **`C^r(ℤ₂)` countermodel (5) — Permanent confinement to `[112 / 585, 4 / 15)`
(avoiding `> 92.4%` of `[0, 1)`).** -/
theorem mahlerOrbit_avoids (r K : ℕ) (b : ℕ → Bool) :
    ∀ n : ℕ, mahlerOrbit r K b (n + 1) ∈ Set.Ico (112 / 585 : ℝ) (4 / 15) := by
  intro n
  rw [mahlerOrbit_succ_eq_fract_mahlerB]
  cases n with
  | zero =>
    rw [mahlerB_zero, twoAdicBaseB0_eq]
    have hfr : Int.fract ((1867 / 585 : ℚ) : ℝ) = 112 / 585 := by
      have hsplit :
          ((1867 / 585 : ℚ) : ℝ) = ((3 : ℤ) : ℝ) + (112 / 585 : ℝ) := by norm_num
      rw [hsplit, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
    rw [hfr]
    exact ⟨le_rfl, by norm_num⟩
  | succ m =>
    set n := m + 1
    set δ : ℝ :=
      (16 : ℝ) ^ n * twoAdicXi K b - (twoAdicBaseTRat (n + 1) : ℝ) - (mahlerB r K b n : ℝ)
    set x : ℝ :=
      Int.fract ((16 : ℝ) ^ n * twoAdicXi K b) - ((twoAdicBaseTRat (n + 1) : ℝ) + δ)
    have hfr_eq : Int.fract (mahlerB r K b n : ℝ) = Int.fract x := by
      apply Int.fract_eq_fract.mpr
      refine ⟨⌊(16 : ℝ) ^ n * twoAdicXi K b⌋, ?_⟩
      dsimp only [x, δ]
      rw [Int.fract]
      ring
    have hξ := fract_pow_mul_twoAdicXi_mem_Icc K b n
    have hδ_lt : |δ| < 1 / (1700 * (2 : ℝ) ^ K * ((n + K + 3 : ℕ) : ℝ) ^ (K + 2)) := by
      have h := lt_of_le_of_lt (mahlerB_approx r K b n (by omega)) (mahlerStep_half_lt r K n)
      rw [abs_sub_comm] at h
      exact h
    have ht_lo : 1 / (64 * ((n + 2 : ℕ) : ℝ) ^ 2) < (twoAdicBaseTRat (n + 1) : ℝ) := by
      unfold twoAdicBaseTRat
      push_cast
      apply div_lt_div_of_pos_left (by norm_num) (by positivity)
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have ht_hi : (twoAdicBaseTRat (n + 1) : ℝ) ≤ 1 / 357 := by
      unfold twoAdicBaseTRat
      push_cast
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    have hδ_vs_t : |δ| < (twoAdicBaseTRat (n + 1) : ℝ) / 26 := by
      have h1 :
          1 / (1700 * (2 : ℝ) ^ K * ((n + K + 3 : ℕ) : ℝ) ^ (K + 2)) ≤
            1 / (1700 * ((n + 2 : ℕ) : ℝ) ^ 2) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have h2K : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
        have hbase : ((n + 2 : ℕ) : ℝ) ≤ ((n + K + 3 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n + 2 ≤ n + K + 3)
        have h1' : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ n + 2)
        have hpow : ((n + 2 : ℕ) : ℝ) ^ 2 ≤ ((n + K + 3 : ℕ) : ℝ) ^ (K + 2) :=
          le_trans (pow_le_pow_right₀ h1' (by omega : 2 ≤ K + 2))
            (pow_le_pow_left₀ (by positivity) hbase (K + 2))
        nlinarith
      have h2 :
          1 / (1700 * ((n + 2 : ℕ) : ℝ) ^ 2) <
            (1 / (64 * ((n + 2 : ℕ) : ℝ) ^ 2)) / 26 := by
        have hp : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ 2 := by positivity
        rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have hδ_abs := abs_lt.mp hδ_vs_t
    have hx_lo : (112 / 585 : ℝ) ≤ x := by
      dsimp [x]
      linarith [hξ.1, ht_hi, hδ_abs.2]
    have hx_hi : x < 4 / 15 := by
      dsimp [x]
      have ht_pos : 0 < (twoAdicBaseTRat (n + 1) : ℝ) := by
        unfold twoAdicBaseTRat
        positivity
      linarith [hξ.2, hδ_abs.1, ht_pos]
    rw [hfr_eq, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    exact ⟨hx_lo, hx_hi⟩

/-! ### Bundled `C^r(ℤ₂)` countermodel summary -/

/-- **`C^r(ℤ₂)` Countermodel (Bundled Statement):**
For every smoothness order `r : ℕ` and monotonicity order `K : ℕ` (`1 ≤ K`), the recursive
Mahler family `mahlerG r K b` (uniformly over all binary streams `b : ℕ → Bool`) achieves:
1. Schikhof `C^r(ℤ₂)` coefficient decay and exact `2`-adic isometry for `mahlerB` and `mahlerG`;
2. strictly odd `3`-power denominators for `mahlerB`, `mahlerG`, and `mahlerOrbitRat` bounded
   uniformly in `b` by `O((n + 1) ^ (r + K + 3))`;
3. strict `K`-monotonicity and exact BBP leading decay `15 / (64 n²) + O(n⁻³)` uniformly in `b`;
4. exact weighted sum `twoAdicXi K b` with `¬ IsDisjunctive 16 (twoAdicXi K b)`;
5. permanent orbit confinement `mahlerOrbit r K b (n + 1) ∈ [112 / 585, 4 / 15)`. -/
theorem twoAdicSmoothCountermodel_theorem (r K : ℕ) (hK : 1 ≤ K) :
    (∀ (b : ℕ → Bool), ∀ m ≤ r, Filter.Tendsto
        (fun n : ℕ => ((n : ℝ) ^ m) * (padicNorm 2 (mahlerCoeff r K b n) : ℝ))
        Filter.atTop (nhds 0)) ∧
      (∀ (b : ℕ → Bool) (n m : ℕ),
        padicNorm 2 (mahlerB r K b n - mahlerB r K b m) = padicNorm 2 ((n : ℚ) - (m : ℚ)) ∧
        padicNorm 2 (mahlerG r K b n - mahlerG r K b m) = padicNorm 2 ((n : ℚ) - (m : ℚ))) ∧
      (∃ C : ℕ, ∀ (b : ℕ → Bool) (n : ℕ),
        (Odd (mahlerB r K b n).den ∧ (mahlerB r K b n).den ≤ C * (n + 1) ^ (r + K + 3)) ∧
        (Odd (mahlerG r K b n).den ∧ (mahlerG r K b n).den ≤ C * (n + 1) ^ (r + K + 3)) ∧
        (Odd (mahlerOrbitRat r K b n).den ∧
          (mahlerOrbitRat r K b n).den ≤ C * (n + 1) ^ (r + K + 3))) ∧
      ((∀ (b : ℕ → Bool) (n : ℕ), ∀ j ≤ K,
          0 < ∑ i ∈ Finset.range (j + 1),
            (-1 : ℝ) ^ i * (j.choose i : ℝ) * (mahlerG r K b (n + i) : ℝ)) ∧
        ∃ C : ℝ, ∀ (b : ℕ → Bool) (n : ℕ), 1 ≤ n →
          |(mahlerG r K b n : ℝ) - 15 / (64 * (n : ℝ) ^ 2)| ≤ C / (n : ℝ) ^ 3) ∧
      (∀ (b : ℕ → Bool),
        HasSum (fun n : ℕ => (mahlerG r K b n : ℝ) / (16 : ℝ) ^ n) (twoAdicXi K b) ∧
        ¬ IsDisjunctive 16 (twoAdicXi K b)) ∧
      (∀ (b : ℕ → Bool) (n : ℕ),
        mahlerOrbit r K b (n + 1) ∈ Set.Ico (112 / 585 : ℝ) (4 / 15)) := by
  obtain ⟨hoddB, CB, hCB⟩ := mahlerB_den_odd_and_poly r K
  obtain ⟨hoddG, CG, hCG⟩ := mahlerG_den_odd_and_poly r K
  obtain ⟨hoddO, CO, hCO⟩ := mahlerOrbitRat_den_odd_and_poly r K
  obtain ⟨Cbbp, hCbbp⟩ := mahlerG_bbp_asymptotic r K hK
  let Cden : ℕ := max CB (max CG CO)
  refine ⟨fun b => (mahlerCoeff_twoAdic_decay r K b).2.1,
    fun b n m => ⟨mahlerB_twoAdic_isometry r K b n m, mahlerG_twoAdic_isometry r K b n m⟩,
    ⟨Cden, fun b n => ⟨⟨hoddB b n, ?_⟩, ⟨hoddG b n, ?_⟩, ⟨hoddO b n, ?_⟩⟩⟩,
    ⟨fun b => mahlerG_k_monotone r K b, Cbbp, hCbbp⟩,
    fun b => ⟨mahlerG_hasSum_xi r K b, twoAdicXi_not_isDisjunctive K b⟩,
    fun b => mahlerOrbit_avoids r K b⟩
  · exact le_trans (hCB b n) (Nat.mul_le_mul_right _ (le_max_left CB (max CG CO)))
  · exact le_trans (hCG b n)
      (Nat.mul_le_mul_right _ (le_trans (le_max_left CG CO) (le_max_right CB (max CG CO))))
  · exact le_trans (hCO b n)
      (Nat.mul_le_mul_right _ (le_trans (le_max_right CG CO) (le_max_right CB (max CG CO))))

end PiDisjunctivity
