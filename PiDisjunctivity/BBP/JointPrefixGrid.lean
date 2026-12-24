/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.BBP.MomentResidueGrid
public import PiDisjunctivity.BBP.JointGridBounds
public import PiDisjunctivity.BBP.ShiftedTailShadow
import Mathlib.Tactic

/-! An actual initialized-prefix grid at a common output, with its matching-tail collapse. -/
public section
namespace PiDisjunctivity.BBPAsymptotics

/-- All lower shifted correction terms clear, leaving the last moment over the precision modulus. -/
theorem dyadic_correction_residual (s K D E t : ℕ) (hK : 0 < K)
    (ht : 4 * t ≤ s + 3) (hscale : (s + 3) * K = 4 * (E + t)) :
    ∃ z : ℤ, (16 : ℝ) ^ E * shiftedTailCorrection K (2 ^ s) D =
      (z : ℝ) + shiftedNumeratorMoment (K - 1) (D : ℤ) / (16 : ℝ) ^ t := by
  have hsplit : (s + 3) * K = (s + 3) * (K - 1) + (s + 3) := by
    have hk : K = (K - 1) + 1 := by omega
    conv_lhs => rw [hk]
    ring
  have hclear : (s + 3) * (K - 1) ≤ 4 * E := by nlinarith only [hscale, hsplit, ht]
  obtain ⟨z,hz⟩ := shiftedTailCorrection_dyadic_integer s (K - 1) D E hclear
  refine ⟨z,?_⟩
  have hc : shiftedTailCorrection K (2 ^ s) D = shiftedTailCorrection (K - 1) (2 ^ s) D +
      shiftedNumeratorMoment (K - 1) (D : ℤ) / (8 * ((2 ^ s : ℕ) : ℝ)) ^ K := by
    unfold shiftedTailCorrection
    conv_lhs => rw [show K = (K - 1) + 1 by omega, Finset.sum_range_succ]
    rw [show K - 1 + 1 = K by omega]
  rw [hc,mul_add,hz]
  congr 1
  have hp : (8 * ((2 ^ s : ℕ) : ℝ)) ^ K = (16 : ℝ) ^ (E + t) := by
    push_cast
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← pow_add, ← pow_mul,
      show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← pow_mul]
    congr 1
    nlinarith only [hscale]
  rw [hp,pow_add]
  field_simp


/-- An actual amplified older prefix retains its explicit final moment and actual remainder. -/
theorem dyadic_shifted_prefix_residual (s K D E j t : ℕ) (hK : 0 < K)
    (ht : 4 * t ≤ s + 3) (hscale : (s + 3) * K = 4 * (E + t))
    (hD : D ≤ 2 ^ s) (hE : E = j + D) :
    ∃ z : ℤ, (16 : ℝ) ^ E * bbpPartialSum (2 ^ s - D) =
      (16 : ℝ) ^ (2 ^ s + j) * Real.pi - z -
        shiftedNumeratorMoment (K - 1) (D : ℤ) / (16 : ℝ) ^ t -
        (16 : ℝ) ^ E * shiftedTailRemainder K (2 ^ s) D := by
  obtain ⟨z,hz⟩ := dyadic_correction_residual s K D E t hK ht hscale
  refine ⟨z,?_⟩
  have hp := pow_mul_pi_eq_bbpPartialSum_add_bbpTail (2 ^ s - D)
  have hm := congrArg (fun x : ℝ => (16 : ℝ) ^ E * x) hp
  rw [mul_add, ← mul_assoc, ← pow_add, show E + (2 ^ s - D) = 2 ^ s + j by omega] at hm
  rw [shiftedTail_expansion K (2 ^ s) D (by positivity) hD,mul_add,hz] at hm
  linarith only [hm]

/-- An actual integer moment representative selects the residual grid label. -/
theorem dyadic_shifted_prefix_residue (s K D E j t : ℕ) (hK : 0 < K)
    (ht : 4 * t ≤ s + 3) (hscale : (s + 3) * K = 4 * (E + t))
    (hD : D ≤ 2 ^ s) (hE : E = j + D) (m r : ℤ)
    (hm : shiftedNumeratorMoment (K - 1) (D : ℤ) = (m : ℝ))
    (hr : m ≡ r [ZMOD (16 : ℤ) ^ t]) :
    ∃ z : ℤ, (16 : ℝ) ^ E * bbpPartialSum (2 ^ s - D) =
      (16 : ℝ) ^ (2 ^ s + j) * Real.pi - z - (r : ℝ) / (16 : ℝ) ^ t -
        (16 : ℝ) ^ E * shiftedTailRemainder K (2 ^ s) D := by
  obtain ⟨z,heq⟩ := dyadic_shifted_prefix_residual s K D E j t hK ht hscale hD hE
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp hr
  have hreal := congrArg (fun z : ℤ => (z : ℝ)) ha
  push_cast at hreal
  have hf : (m : ℝ) / (16 : ℝ) ^ t = (r : ℝ) / (16 : ℝ) ^ t - (a : ℝ) := by
    field_simp
    linarith only [hreal]
  rw [hm,hf] at heq
  refine ⟨z-a,?_⟩
  push_cast
  linarith only [heq]

/-- Restoring the matching actual tail makes every amplified prefix the same output phase. -/
theorem dyadic_shifted_prefix_restored (s D E j : ℕ) (hD : D ≤ 2 ^ s) (hE : E = j + D) :
    (16 : ℝ) ^ E * bbpPartialSum (2 ^ s - D) + (16 : ℝ) ^ E * bbpTail (2 ^ s - D) =
      (16 : ℝ) ^ (2 ^ s + j) * Real.pi := by
  rw [← mul_add, ← pow_mul_pi_eq_bbpPartialSum_add_bbpTail, ← mul_assoc, ← pow_add,
    show E + (2 ^ s - D) = 2 ^ s + j by omega]

/-- All original admissible shifts have the actual older-prefix residue grid
with a uniform error. -/
theorem joint_prefix_grid_shadow (s h v t : ℕ) (hs : 32 ≤ s) (hEven : Even s) (hh : 1 ≤ h)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊)
    (hv : v ≤ s / 16) (ht : 1 ≤ t)
    (hprecision : (16 : ℝ) ^ t ≤ (s : ℝ) / (8 * Real.logb 2 ((s : ℝ) + 2))) :
    let N := 2 ^ s
    let d := s + 3
    let j := h * d + v
    ∀ r : ℤ, r ≡ 7 [ZMOD 8] →
      ∃ x < 2 ^ (4 * t - 3), ∃ (z : ℤ) (ε : ℝ),
        let ell := h + t + 1 + x
        let D := (ell - h) * d - v - t
        let E := ell * d - t
        (16 : ℝ) ^ E * bbpPartialSum (N - D) =
          (16 : ℝ) ^ (N + j) * Real.pi - z - (r : ℝ) / (16 : ℝ) ^ t - ε ∧
        |ε| ≤ ((16 : ℝ) ^ t)⁻¹ * (2 : ℝ) ^ (-(s : ℝ) / 4) := by
  dsimp only []
  intro r hr
  have hdNat : Odd (s + 3) := by
    obtain ⟨a,ha⟩ := hEven
    refine ⟨a+1,?_⟩
    omega
  obtain ⟨x,hx,m,hm,hmr⟩ := shiftedNumeratorMoment_residue_grid t h v
    ((s + 3 : ℕ) : ℤ) ht hdNat.natCast r hr
  let ell := h + t + 1 + x
  let D := (ell - h) * (s + 3) - v - t
  let E := ell * (s + 3) - t
  have hlo : h + t + 1 ≤ ell := by dsimp [ell]; omega
  have hhi : ell ≤ h + t + 2 ^ (4 * t - 3) := by dsimp [ell]; omega
  obtain ⟨hDlo,hDhalf,hprec,hE,hscale,hbound⟩ :=
    joint_grid_geometry_and_remainder_bound s h v t ell hs hh hsize hv ht hprecision hlo hhi
  have hbase : ell - h = t + 1 + x := by dsimp [ell]; omega
  have hm' : shiftedNumeratorMoment (4 * ell - 1) (D : ℤ) = (m : ℝ) := by
    have hv : v ≤ (ell - h) * (s + 3) := by omega
    have htv : t ≤ (ell - h) * (s + 3) - v := by omega
    dsimp [D]
    rw [Nat.cast_sub htv,Nat.cast_sub hv,hbase]
    push_cast
    exact hm
  obtain ⟨z,heq⟩ := dyadic_shifted_prefix_residue s (4 * ell) D E (h * (s + 3) + v) t
    (by dsimp [ell]; omega) hprec hscale (by omega) hE m r hm' hmr
  exact ⟨x,hx,z,(16 : ℝ) ^ E * shiftedTailRemainder (4 * ell) (2 ^ s) D,heq,hbound⟩


end PiDisjunctivity.BBPAsymptotics
