/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.BBP.MomentDyadicResidues
import Mathlib.Tactic

/-! A complete finite residue grid of actual shifted BBP moments. -/
public section
namespace PiDisjunctivity.BBPAsymptotics

private theorem binary_lift_surjective (n : ℕ) (g : ℕ → ℤ)
    (hg : ∀ i < n, ∀ x < 2 ^ i,
      g (x + 2 ^ i) ≡ g x + (2 : ℤ) ^ i [ZMOD (2 : ℤ) ^ (i + 1)]) :
    ∀ r : ℤ, ∃ x < 2 ^ n, g x ≡ r [ZMOD (2 : ℤ) ^ n] := by
  induction n with
  | zero =>
    intro r
    refine ⟨0, by norm_num, ?_⟩
    simp [Int.ModEq]
  | succ n ih =>
    intro r
    obtain ⟨x,hx,hm⟩ := ih (fun i hi => hg i (by omega)) r
    obtain ⟨m,heq⟩ := Int.modEq_iff_dvd.mp hm
    rcases Int.even_or_odd' m with ⟨k,hk | hk⟩
    · refine ⟨x, ?_, ?_⟩
      · rw [pow_succ]
        omega
      · apply Int.modEq_iff_dvd.mpr
        refine ⟨k, ?_⟩
        rw [hk] at heq
        rw [pow_succ]
        nlinarith only [heq]
    · refine ⟨x + 2 ^ n, ?_, ?_⟩
      · rw [pow_succ]
        omega
      · apply (hg n (by omega) x hx).trans
        apply Int.modEq_iff_dvd.mpr
        refine ⟨k, ?_⟩
        rw [hk] at heq
        rw [pow_succ]
        nlinarith only [heq]

private theorem integer_coset_grid (n : ℕ) (f : ℕ → ℤ)
    (hbase : ∀ x, f x ≡ 7 [ZMOD 8])
    (hlift : ∀ i < n, ∀ x < 2 ^ i,
      f (x + 2 ^ i) ≡ f x + 8 * (2 : ℤ) ^ i [ZMOD 16 * (2 : ℤ) ^ i]) :
    ∀ r : ℤ, r ≡ 7 [ZMOD 8] → ∃ x < 2 ^ n, f x ≡ r [ZMOD (2 : ℤ) ^ (n + 3)] := by
  let g : ℕ → ℤ := fun x => (f x - 7) / 8
  have hf (x : ℕ) : f x = 7 + 8 * g x := by
    have hd := Int.modEq_iff_dvd.mp (hbase x).symm
    have he := Int.ediv_mul_cancel hd
    dsimp [g]
    linarith only [he]
  have hg : ∀ i < n, ∀ x < 2 ^ i,
      g (x + 2 ^ i) ≡ g x + (2 : ℤ) ^ i [ZMOD (2 : ℤ) ^ (i + 1)] := by
    intro i hi x hx
    have h := hlift i hi x hx
    rw [hf (x + 2 ^ i),hf x] at h
    have he : 16 * (2 : ℤ) ^ i = 8 * (2 : ℤ) ^ (i + 1) := by rw [pow_succ]; ring
    rw [he,show 7 + 8 * g x + 8 * (2 : ℤ) ^ i =
        7 + 8 * (g x + (2 : ℤ) ^ i) by ring] at h
    exact Int.ModEq.mul_left_cancel' (by norm_num : (8 : ℤ) ≠ 0)
      (Int.ModEq.add_left_cancel' 7 h)
  intro r hr
  have hrdiv := Int.ediv_mul_cancel (Int.modEq_iff_dvd.mp hr.symm)
  obtain ⟨x,hx,hgxr⟩ := binary_lift_surjective n g hg ((r - 7) / 8)
  refine ⟨x,hx,?_⟩
  have hmul := hgxr.mul_left' (c := 8)
  have hsum := (Int.ModEq.refl (n := 8 * (2 : ℤ) ^ n) 7).add hmul
  have hmod : (2 : ℤ) ^ (n + 3) = 8 * (2 : ℤ) ^ n := by rw [pow_add]; norm_num; ring
  rw [hmod,hf x]
  have he : r = 7 + 8 * ((r - 7) / 8) := by linarith only [hrdiv]
  rwa [← he] at hsum


/-- The actual shifted moments cover every residue seven modulo eight in exactly
`2^(4*t-3)` specified slots, for every positive precision and odd integer stride. -/
theorem shiftedNumeratorMoment_residue_grid (t h v : ℕ) (d : ℤ) (ht : 1 ≤ t) (hd : Odd d) :
    ∀ r : ℤ, r ≡ 7 [ZMOD 8] →
      ∃ x < 2 ^ (4 * t - 3), ∃ z : ℤ,
        shiftedNumeratorMoment (4 * (h + t + 1 + x) - 1)
          (((t + 1 + x : ℕ) : ℤ) * d - v - t) = (z : ℝ) ∧
        z ≡ r [ZMOD (16 : ℤ) ^ t] := by
  classical
  let K : ℕ → ℕ := fun x => 4 * (h + t + 1 + x) - 1
  let D : ℕ → ℤ := fun x => ((t + 1 + x : ℕ) : ℤ) * d - v - t
  choose z hz using fun x => shiftedNumeratorMoment_integer (K x) (D x)
  have hbase : ∀ x, z x ≡ 7 [ZMOD 8] := by
    intro x
    apply shiftedNumeratorMoment_mod_eight (K x) (D x) (z x) _ _ (hz x)
    · refine ⟨2 * (h + t + 1 + x) - 1, ?_⟩
      dsimp [K]
      omega
    · dsimp [K]
      omega
  have hlift : ∀ i < 4 * t - 3, ∀ x < 2 ^ i,
      z (x + 2 ^ i) ≡ z x + 8 * (2 : ℤ) ^ i [ZMOD 16 * (2 : ℤ) ^ i] := by
    intro i hi x hx
    have hk : Odd (K x) := by
      refine ⟨2 * (h + t + 1 + x) - 1, ?_⟩
      dsimp [K]
      omega
    have hki : i + 4 ≤ K x := by dsimp [K]; omega
    have hkstep : K (x + 2 ^ i) = K x + 4 * 2 ^ i := by dsimp [K]; omega
    have hdstep : D (x + 2 ^ i) = D x + d * (2 : ℤ) ^ i := by
      dsimp [D]
      ring
    have hzstep : shiftedNumeratorMoment (K x + 4 * 2 ^ i) (D x + d * (2 : ℤ) ^ i) =
        (z (x + 2 ^ i) : ℝ) := by
      rw [← hkstep, ← hdstep]
      exact hz (x + 2 ^ i)
    exact shiftedNumeratorMoment_dyadic_lift i (K x) (D x) d (z x) (z (x + 2 ^ i))
      hk hki hd (hz x) hzstep
  intro r hr
  obtain ⟨x,hx,hres⟩ := integer_coset_grid (4 * t - 3) z hbase hlift r hr
  refine ⟨x,hx,z x,hz x,?_⟩
  have hmod : (2 : ℤ) ^ (4 * t - 3 + 3) = (16 : ℤ) ^ t := by
    rw [show 4 * t - 3 + 3 = 4 * t by omega, pow_mul]
    norm_num
  rwa [hmod] at hres

end PiDisjunctivity.BBPAsymptotics
