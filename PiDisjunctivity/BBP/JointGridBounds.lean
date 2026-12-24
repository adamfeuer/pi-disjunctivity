/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.BBP.ShiftedTailExpansion
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-! Explicit uniform shifted-tail error for the initialized-prefix grid. -/
public section
namespace PiDisjunctivity.BBPAsymptotics

private theorem twice_prec_le_grid_size (t : ℕ) (ht : 1 ≤ t) :
    2 * t ≤ 2 ^ (4 * t - 3) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht0 : t = 0
    · subst t
      decide
    · have hp : 4 * (t + 1) - 3 = (4 * t - 3) + 4 := by omega
      have hb := ih (by omega)
      change 2 * (t + 1) ≤ 2 ^ (4 * (t + 1) - 3)
      rw [hp, pow_add]
      norm_num
      omega

private theorem quadratic_le_dyadic (s : ℕ) (hs : 32 ≤ s) :
    s * (s + 3) ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ]
    have hstep : (s + 1) * (s + 1 + 3) ≤ 2 * (s * (s + 3)) := by
      have hsq : 2 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
      nlinarith only [hs, hsq]
    exact hstep.trans (by omega)

private theorem shifted_grid_scale (s K E t : ℕ)
    (hK : (s + 3) * K = 4 * (E + t)) :
    2 * (16 : ℝ) ^ E / (8 * ((2 ^ s : ℕ) : ℝ)) ^ (K + 1) =
      ((16 : ℝ) ^ t)⁻¹ * (2 : ℝ) ^ (-(s : ℝ) - 2) := by
  have hb : 8 * ((2 ^ s : ℕ) : ℝ) = (2 : ℝ) ^ (s + 3) := by
    push_cast
    rw [pow_add]
    norm_num
    ring
  have hscale : ((2 : ℝ) ^ (s + 3)) ^ K = (16 : ℝ) ^ (E + t) := by
    rw [← pow_mul, hK, pow_mul]
    norm_num
  have hExp : (s : ℝ) + 2 = ((s + 2 : ℕ) : ℝ) := by push_cast; rfl
  rw [hb, pow_succ, hscale, pow_add (16 : ℝ),
    show -(s : ℝ) - 2 = -((s : ℝ) + 2) by ring,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), hExp, Real.rpow_natCast,
    pow_add (2 : ℝ) s 3, pow_add (2 : ℝ) s 2]
  norm_num
  field_simp
  ring

/-- The original joint-grid shifts are admissible and their amplified
shifted-tail remainders are uniformly exponentially small. -/
theorem joint_grid_geometry_and_remainder_bound (s h v t ell : ℕ)
    (hs : 32 ≤ s) (hh : 1 ≤ h)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊)
    (hv : v ≤ s / 16) (ht : 1 ≤ t)
    (hprecision : (16 : ℝ) ^ t ≤ (s : ℝ) / (8 * Real.logb 2 ((s : ℝ) + 2)))
    (hEllLo : h + t + 1 ≤ ell) (hEllHi : ell ≤ h + t + 2 ^ (4 * t - 3)) :
    let D := (ell - h) * (s + 3) - v - t
    let E := ell * (s + 3) - t
    1 ≤ D ∧ 2 * D ≤ 2 ^ s ∧ 4 * t ≤ s + 3 ∧
      E = h * (s + 3) + v + D ∧ (s + 3) * (4 * ell) = 4 * (E + t) ∧
      |(16 : ℝ) ^ E * shiftedTailRemainder (4 * ell) (2 ^ s) D| ≤
        ((16 : ℝ) ^ t)⁻¹ * (2 : ℝ) ^ (-(s : ℝ) / 4) := by
  let d := s + 3
  let L := Real.logb 2 ((s : ℝ) + 2)
  let q := 2 ^ (4 * t - 3)
  let D := (ell - h) * d - v - t
  let E := ell * d - t
  let K := 4 * ell
  change 1 ≤ D ∧ 2 * D ≤ 2 ^ s ∧ 4 * t ≤ d ∧
    E = h * d + v + D ∧ d * K = 4 * (E + t) ∧
    |(16 : ℝ) ^ E * shiftedTailRemainder K (2 ^ s) D| ≤
      ((16 : ℝ) ^ t)⁻¹ * (2 : ℝ) ^ (-(s : ℝ) / 4)
  have hsR : (32 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hL1 : 1 ≤ L := by
    dsimp [L]
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr
    norm_num
  have hL0 : 0 < L := by linarith
  have hqQ : 8 * q = 16 ^ t := by
    dsimp only [q]
    rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add,
      show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul]
    congr 1
    omega
  have hqQR : 8 * (q : ℝ) = 16 ^ t := by exact_mod_cast hqQ
  have hhL : (h : ℝ) * (16 * L) ≤ s := by
    change h ≤ ⌊(s : ℝ) / (16 * L)⌋₊ at hsize
    have hf : (h : ℝ) ≤ (⌊(s : ℝ) / (16 * L)⌋₊ : ℝ) := Nat.cast_le.mpr hsize
    have hf' := Nat.floor_le (show (0 : ℝ) ≤ (s : ℝ) / (16 * L) by positivity)
    exact (le_div_iff₀ (by positivity)).mp (hf.trans hf')
  have hqL : (q : ℝ) * (64 * L) ≤ s := by
    change (16 : ℝ) ^ t ≤ (s : ℝ) / (8 * L) at hprecision
    rw [← hqQR] at hprecision
    nlinarith only [(le_div_iff₀ (show 0 < 8 * L by positivity)).mp hprecision]
  have hqS : (q : ℝ) ≤ (s : ℝ) / 64 := by
    nlinarith only [hqL, mul_nonneg hq0 (sub_nonneg.mpr hL1)]
  have htq : 2 * t ≤ q := twice_prec_le_grid_size t ht
  have htqR : 2 * (t : ℝ) ≤ q := by exact_mod_cast htq
  have htD : 4 * t ≤ d := by
    have hb : 4 * (t : ℝ) ≤ (d : ℝ) := by
      dsimp [d]
      push_cast
      linarith only [htqR, hqS, hs0]
    exact_mod_cast hb
  have hEllH : h ≤ ell := by omega
  have htd : t ≤ d := by omega
  have hvd : v + 1 ≤ d := by dsimp [d]; omega
  have hDloRaw : v + t + 1 ≤ (ell - h) * d := by
    have ha : (t + 1) * d ≤ (ell - h) * d := Nat.mul_le_mul_right d (by omega)
    have hb : t ≤ t * d := by simpa only [Nat.mul_one] using
      (Nat.mul_le_mul_left t (show 1 ≤ d by dsimp [d]; omega))
    rw [Nat.add_mul, Nat.one_mul] at ha
    omega
  have hDlo : 1 ≤ D := by dsimp [D]; omega
  have hEraw : E + t = ell * d := by
    have he : d ≤ ell * d := by simpa only [Nat.one_mul] using
      (Nat.mul_le_mul_right d (hh.trans hEllH))
    exact Nat.sub_add_cancel (htd.trans he)
  have hE : E = h * d + v + D := by
    have ha : (ell - h) * d + h * d = ell * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hEllH]
    dsimp only [D]
    omega
  have hK : d * K = 4 * (E + t) := by
    rw [hEraw]
    dsimp [K]
    ring
  have hDupper : (D : ℝ) ≤ (3 * (q : ℝ) / 2) * (s + 3) := by
    have hb : D ≤ (ell - h) * d := by dsimp [D]; omega
    have hc : ell - h ≤ t + q := by
      change ell ≤ h + t + q at hEllHi
      omega
    have hb' : (D : ℝ) ≤ ((ell - h : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hb
    have hc' : ((ell - h : ℕ) : ℝ) ≤ (t : ℝ) + q := by exact_mod_cast hc
    have hd' : (d : ℝ) = (s : ℝ) + 3 := by dsimp [d]; push_cast; rfl
    rw [hd'] at hb'
    exact hb'.trans (mul_le_mul_of_nonneg_right
      (show ((ell - h : ℕ) : ℝ) ≤ 3 * (q : ℝ) / 2 by linarith only [hc', htqR])
      (by positivity))
  have hDpoly : (D : ℝ) ≤ 3 * (s : ℝ) * ((s : ℝ) + 3) / 128 := by
    refine hDupper.trans ?_
    have ha := mul_le_mul_of_nonneg_right hqS (show 0 ≤ (s : ℝ) + 3 by positivity)
    nlinarith only [ha]
  have hDhalf : 2 * D ≤ 2 ^ s := by
    have hb : 2 * (D : ℝ) ≤ (s : ℝ) * ((s : ℝ) + 3) := by
      nlinarith only [hDpoly, mul_nonneg hs0 (show 0 ≤ (s : ℝ) + 3 by positivity)]
    exact (show 2 * D ≤ s * (s + 3) by exact_mod_cast hb).trans (quadratic_le_dyadic s hs)
  have hEllR : (ell : ℝ) ≤ (h : ℝ) + 3 * (q : ℝ) / 2 := by
    have hb : (ell : ℝ) ≤ (h : ℝ) + t + q := by exact_mod_cast hEllHi
    linarith only [hb, htqR]
  have hKL : (K : ℝ) * L ≤ 11 * (s : ℝ) / 32 := by
    have hb := mul_le_mul_of_nonneg_right hEllR hL0.le
    dsimp only [K]
    push_cast
    nlinarith only [hb, hhL, hqL]
  have hKS : (K : ℝ) ≤ 11 * (s : ℝ) / 32 := by
    nlinarith only [hKL, mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sub_nonneg.mpr hL1)]
  have harg : 8 * ((D : ℝ) + K + 2) ≤ ((s : ℝ) + 2) ^ 2 := by
    nlinarith only [hDpoly, hKS, sq_nonneg (s : ℝ),
      mul_nonneg hs0 (sub_nonneg.mpr hsR), hsR]
  have hlog : Real.logb 2 (8 * ((D : ℝ) + K + 2)) ≤ 2 * L := by
    have hb := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < 8 * ((D : ℝ) + K + 2)) harg
    simpa only [Real.logb_pow, Nat.cast_ofNat, L] using hb
  have hpoly : (8 * ((D : ℝ) + K + 2)) ^ K ≤ (2 : ℝ) ^ (11 * (s : ℝ) / 16) := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).mp
    rw [Real.logb_pow]
    have hb := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) K)
    nlinarith only [hb, hKL]
  refine ⟨hDlo, hDhalf, htD, hE, hK, ?_⟩
  have hscale := shifted_grid_scale s K E t hK
  calc
    _ ≤ 2 * (16 : ℝ) ^ E * (8 * ((D : ℝ) + K + 2)) ^ K /
        (8 * ((2 ^ s : ℕ) : ℝ)) ^ (K + 1) :=
      shiftedTail_remainder_scaled_bound K (2 ^ s) D E (by positivity) hDhalf
    _ = (((16 : ℝ) ^ t)⁻¹ * (2 : ℝ) ^ (-(s : ℝ) - 2)) *
          (8 * ((D : ℝ) + K + 2)) ^ K := by rw [← hscale]; ring
    _ ≤ (((16 : ℝ) ^ t)⁻¹ * (2 : ℝ) ^ (-(s : ℝ) - 2)) *
          (2 : ℝ) ^ (11 * (s : ℝ) / 16) :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = ((16 : ℝ) ^ t)⁻¹ * (2 : ℝ) ^ (-(s : ℝ) - 2 + 11 * (s : ℝ) / 16) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      linarith only [hs0]

end PiDisjunctivity.BBPAsymptotics
