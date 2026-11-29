/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.BBP.MomentTaylorWeights
import Mathlib.Tactic
/-! Dyadic residue constraints for actual BBP shifted numerator moments. -/

public section

open Finset
namespace PiDisjunctivity.BBPAsymptotics
private theorem odd_pow_four_mod_sixteen (x : ℤ) (hx : Odd x) : x ^ 4 ≡ 1 [ZMOD 16] := by
  obtain ⟨t,ht⟩ := Int.eight_dvd_sq_sub_one_of_odd hx
  have hs : x ^ 2 = 8 * t + 1 := by linarith only [ht]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(4 * t ^ 2 + t), ?_⟩
  rw [show x ^ 4 = (x ^ 2) ^ 2 by ring,hs]
  ring

private theorem odd_pow_dyadic_mod (x : ℤ) (hx : Odd x) (i : ℕ) :
    x ^ (4 * 2 ^ i) ≡ 1 [ZMOD 16 * (2 : ℤ) ^ i] := by
  induction i with
  | zero => simpa using odd_pow_four_mod_sixteen x hx
  | succ i ih =>
    obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp ih
    have hp : x ^ (4 * 2 ^ i) = 1 - 16 * (2 : ℤ) ^ i * t := by linarith only [ht]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨t - 8 * (2 : ℤ) ^ i * t ^ 2, ?_⟩
    rw [show 4 * 2 ^ (i + 1) = (4 * 2 ^ i) * 2 by rw [pow_succ]; ring, pow_mul, hp,
      pow_succ (2 : ℤ) i]
    ring

private theorem add_squareZero_pow_succ {R : Type*} [CommRing R] (x t : R)
    (ht : t * t = 0) (n : ℕ) :
    (x + t) ^ (n + 1) = x ^ (n + 1) + (n + 1 : ℕ) * x ^ n * t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (x + t), ih, pow_succ x (n + 1), pow_succ x n]
    simp only [Nat.cast_succ]
    linear_combination (((n : R) + 1) * x ^ n) * ht

private theorem dyadic_half_mul_of_odd {R : Type*} [CommRing R] (t : R)
    (ht : (2 : R) * t = 0) {u : ℤ} (hu : Odd u) : (u : R) * t = t := by
  obtain ⟨j, rfl⟩ := hu
  push_cast
  linear_combination (j : R) * ht

private theorem dyadic_basis_increment (i k : ℕ) (D d : ℤ) (a : ℕ)
    (hk : Odd k) (hki : i + 4 ≤ k) (hd : Odd d) :
    let Q : ℕ := 16 * 2 ^ i
    let T : ZMod Q := 8 * 2 ^ i
    (8 * ((D + d * (2 : ℤ) ^ i : ℤ) : ZMod Q) - (a : ZMod Q)) ^ (k + 4 * 2 ^ i) =
      (8 * (D : ZMod Q) - (a : ZMod Q)) ^ k + if Odd a then T else 0 := by
  let Q : ℕ := 16 * 2 ^ i
  let R := ZMod Q
  let T : R := 8 * 2 ^ i
  let X : ℤ := 8 * D - a
  let n : ℕ := k + 4 * 2 ^ i
  have hqint : (Q : ℤ) = 16 * 2 ^ i := by simp only [Q, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  have hzero : (16 : R) * 2 ^ i = 0 := by
    simpa only [Q, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using ZMod.natCast_self Q
  have h2T : (2 : R) * T = 0 := by
    dsimp only [T]
    rw [← mul_assoc, show (2 : R) * 8 = 16 by norm_num, hzero]
  have hnew : (8 : R) * ((D + d * (2 : ℤ) ^ i : ℤ) : R) - (a : R) =
      (X : R) + T * (d : R) := by
    simp only [X, T, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat,
      Int.cast_natCast]
    ring
  have hold : (8 : R) * (D : R) - (a : R) = (X : R) := by
    simp only [X, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  change ((8 : R) * ((D + d * (2 : ℤ) ^ i : ℤ) : R) - (a : R)) ^ n =
    ((8 : R) * (D : R) - (a : R)) ^ k + if Odd a then T else 0
  rw [hnew, hold]
  have hD : Even (8 * D) := ⟨4 * D, by ring⟩
  by_cases ha : Odd a
  · rw [ite_eq_left ha]
    have hX : Odd X := hD.sub_odd (Int.odd_natCast a |>.mpr ha)
    have hperiodInt := odd_pow_dyadic_mod X hX i
    rw [← hqint, ← ZMod.intCast_eq_intCast_iff] at hperiodInt
    push_cast at hperiodInt
    have hperiod : (X : R) ^ n = (X : R) ^ k := by
      dsimp only [n]
      rw [pow_add, hperiodInt, mul_one]
    have hodd : Odd n := hk.add_even (Nat.even_mul.mpr (Or.inl (by decide)))
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by
      intro h
      simp only [h, Nat.not_odd_zero] at hodd)
    have hsquare : (T * (d : R)) * (T * (d : R)) = 0 := by
      calc
        _ = ((2 : R) * T) * (4 * 2 ^ i * (d : R) ^ 2) := by dsimp only [T]; ring
        _ = 0 := by rw [h2T, zero_mul]
    have hcoeff : Odd (((m + 1 : ℕ) : ℤ) * X ^ m * d) :=
      (((Int.odd_natCast _).mpr (hm ▸ hodd)).mul hX.pow).mul hd
    have hlin := dyadic_half_mul_of_odd T h2T hcoeff
    push_cast at hlin
    have hpow : (X : R) ^ (m + 1) = (X : R) ^ k := hm ▸ hperiod
    rw [hm, add_squareZero_pow_succ _ _ hsquare, hpow]
    congr 1
    calc
      _ = ((m + 1 : ℕ) * (X : R) ^ m * (d : R)) * T := by ring
      _ = T := by simpa only [Nat.cast_succ] using hlin
  · rw [ite_eq_right ha]
    have hX : Even X := hD.sub (Int.even_natCast a |>.mpr (Nat.not_odd_iff_even.mp ha))
    have hadd : Even (X + 8 * d * (2 : ℤ) ^ i) :=
      hX.add ⟨4 * d * (2 : ℤ) ^ i, by ring⟩
    have heven_pow (y : ℤ) (hy : Even y) (p : ℕ) (hp : i + 4 ≤ p) :
        (y : R) ^ p = 0 := by
      apply pow_eq_zero_of_le hp
      obtain ⟨j, rfl⟩ := hy
      push_cast
      rw [← two_mul, mul_pow, pow_add (2 : R) i 4, show (2 : R) ^ 4 = 16 by norm_num,
        mul_comm ((2 : R) ^ i), hzero, zero_mul]
    have hn : i + 4 ≤ n := hki.trans (Nat.le_add_right _ _)
    have hcast : ((X + 8 * d * (2 : ℤ) ^ i : ℤ) : R) = (X : R) + T * (d : R) := by
      simp only [T, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      ring
    rw [← hcast, heven_pow _ hadd _ hn, heven_pow _ hX _ hki, zero_add]

/-- At odd order, an odd dyadic shift of the actual moment argument produces the
half-modulus increment, when the lower-order even bases vanish. -/
theorem shiftedNumeratorMoment_dyadic_lift (i k : ℕ) (D d z z' : ℤ)
    (hk : Odd k) (hki : i + 4 ≤ k) (hd : Odd d)
    (hz : shiftedNumeratorMoment k D = (z : ℝ))
    (hz' : shiftedNumeratorMoment (k + 4 * 2 ^ i) (D + d * (2 : ℤ) ^ i) = (z' : ℝ)) :
    z' ≡ z + 8 * (2 : ℤ) ^ i [ZMOD 16 * (2 : ℤ) ^ i] := by
  let Q : ℕ := 16 * 2 ^ i
  let R := ZMod Q
  let T : R := 8 * 2 ^ i
  have hqint : (Q : ℤ) = 16 * 2 ^ i := by simp only [Q, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  have hq_pos : 0 < Q := by dsimp only [Q]; positivity
  have hq_fac : Q ∣ Q.factorial := Nat.dvd_factorial hq_pos le_rfl
  have h2_fac : 2 ∣ Q.factorial :=
    Nat.dvd_factorial (by decide) (by
      dsimp only [Q]
      have := Nat.one_le_pow i 2 (by decide)
      omega)
  have h2T : (2 : R) * T = 0 := by
    dsimp only [T]
    rw [← mul_assoc, show (2 : R) * 8 = 16 by norm_num]
    simpa only [Q, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using ZMod.natCast_self Q
  rw [← hqint, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  change (z' : R) = (z : R) + T
  rw [shiftedNumeratorMoment_mod_factorial _ Q Q _ _ hq_fac hz',
    shiftedNumeratorMoment_mod_factorial _ Q Q _ _ hq_fac hz]
  simp_rw [dyadic_basis_increment i k D d _ hk hki hd, mul_add, Finset.sum_add_distrib]
  congr 1
  simp_rw [mul_ite, mul_zero]
  rw [← sum_filter, ← Finset.sum_mul, ← Int.cast_sum]
  apply dyadic_half_mul_of_odd T h2T
  have hsum := numeratorMomentWeight_odd_sum Q h2_fac
  rw [← Int.cast_sum, ← Int.cast_one, ZMod.intCast_eq_intCast_iff] at hsum
  exact Int.odd_iff.mpr hsum

private theorem shiftedNumeratorMoment_three_zero :
    shiftedNumeratorMoment 3 0 = (415 : ℝ) := by
  have h₀ := numeratorMoment_recurrence 0
  norm_num at h₀
  have h₁ := numeratorMoment_recurrence 1
  norm_num [sum_range_succ, h₀, denomMoment] at h₁
  have h₂ := numeratorMoment_recurrence 2
  norm_num [sum_range_succ, h₀, h₁, denomMoment] at h₂
  have h₂' : numeratorMomentShift 2 0 = -23 := by linarith only [h₂]
  have h₃ := numeratorMoment_recurrence 3
  norm_num [sum_range_succ, h₀, h₁, h₂', denomMoment] at h₃
  rw [shiftedNumeratorMoment_eq_binomial]
  norm_num [sum_range_succ, h₀, h₁, h₂']
  linarith only [h₃]

private theorem natCast_pow_eq_cube_zmod_eight (a k : ℕ) (hk : Odd k) (hk3 : 3 ≤ k) :
    (a : ZMod 8) ^ k = (a : ZMod 8) ^ 3 := by
  by_cases ha : Odd a
  · have hsq : (a : ZMod 8) ^ 2 = 1 := by
      have h : (8 : ℤ) ∣ (a : ℤ) ^ 2 - 1 := Int.eight_dvd_sq_sub_one_of_odd ha.natCast
      apply sub_eq_zero.mp
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((a : ℤ) ^ 2 - 1) 8).mpr h
      simpa only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one] using hz
    have hex : ∃ m : ℕ, k = 3 + 2 * m := by
      obtain ⟨j, hj⟩ := hk
      exact ⟨j - 1, by omega⟩
    obtain ⟨m, rfl⟩ := hex
    rw [pow_add, pow_mul, hsq, one_pow, mul_one]
  · have hcube : (a : ZMod 8) ^ 3 = 0 := by
      obtain ⟨j, rfl⟩ := Nat.not_odd_iff_even.mp ha
      rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat, mul_pow,
        show (2 : ZMod 8) ^ 3 = 0 by decide, zero_mul]
    rw [pow_eq_zero_of_le hk3 hcube, hcube]

/-- Every actual moment of odd order at least three has residue seven modulo eight,
independent of its signed integer shift. -/
theorem shiftedNumeratorMoment_mod_eight (k : ℕ) (D z : ℤ) (hk : Odd k) (hk3 : 3 ≤ k)
    (hz : shiftedNumeratorMoment k D = (z : ℝ)) :
    z ≡ 7 [ZMOD 8] := by
  have hfac : 8 ∣ (8 : ℕ).factorial := Nat.dvd_factorial (by decide) le_rfl
  have h₃ : shiftedNumeratorMoment 3 0 = ((415 : ℤ) : ℝ) := by
    simpa only [Int.cast_ofNat] using shiftedNumeratorMoment_three_zero
  have hlhs := shiftedNumeratorMoment_mod_factorial_odd _ 8 8 D z hk hfac hz
  have hrhs := shiftedNumeratorMoment_mod_factorial_odd _ 8 8 0 415 (by decide) hfac h₃
  have hcast : (z : ZMod 8) = (415 : ℤ) := by
    rw [hlhs, hrhs]
    simp only [show (8 : ZMod 8) = 0 by decide, zero_mul, sub_zero,
      natCast_pow_eq_cube_zmod_eight _ k hk hk3]
  apply ((ZMod.intCast_eq_intCast_iff z 7 8).mp _)
  exact hcast.trans (by decide)

end PiDisjunctivity.BBPAsymptotics
