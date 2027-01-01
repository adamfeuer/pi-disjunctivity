/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.Stoneham.Normality
public import PiDisjunctivity.Stoneham.DivisorBound
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Weyl differencing and exact-rational Weyl inequality

This module establishes the Weyl differencing machinery for exponential sums over `eCircle`:
1. The single-step squaring inequality `weyl_squaring_step`.
2. Iterated Weyl differencing `weyl_differencing_iter` for real polynomials of degree `≤ d`.
3. The geometric-sum bound `linear_expSum_bound` in terms of `distToInt`.
4. The exact-rational reciprocal-distance sum bound `sum_min_inv_dist_exact_rat`.
5. Vaughan's Lemma 2.4 (`weyl_inequality_exact_rat`) for polynomials whose leading coefficient
   satisfies `d! * α_d = A / Q` with `gcd(|A|, Q) = 1`.
-/

public section

namespace PiDisjunctivity.Stoneham

open scoped ComplexConjugate Real

/-! ### Single-step Weyl squaring -/

private lemma sum_Ico_rev {α : Type*} [AddCommMonoid α] (Z : ℕ) (f : ℕ → α) :
    ∑ h ∈ Finset.Ico 1 (Z + 1), f (Z - h) = ∑ m ∈ Finset.range Z, f m := by
  refine Finset.sum_nbij (fun h => Z - h) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro h hh
    simp only [Finset.mem_Ico, Finset.mem_range] at hh ⊢
    omega
  · intro h₁ hh₁ h₂ hh₂ heq
    simp only [Finset.mem_coe, Finset.mem_Ico] at hh₁ hh₂
    dsimp only at heq
    omega
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_range] at hm
    refine ⟨Z - m, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_Ico]
      omega
    · dsimp only
      omega

private lemma sum_range_sq_split (g : ℕ → ℕ → ℂ) (Z : ℕ) :
    ∑ n ∈ Finset.range Z, ∑ m ∈ Finset.range Z, g n m =
      (∑ n ∈ Finset.range Z, g n n) +
      (∑ h ∈ Finset.Ico 1 Z, ∑ k ∈ Finset.range (Z - h), g (k + h) k) +
      (∑ h ∈ Finset.Ico 1 Z, ∑ k ∈ Finset.range (Z - h), g k (k + h)) := by
  induction Z with
  | zero => simp
  | succ Z ih =>
    have hdiag : ∑ n ∈ Finset.range (Z + 1), g n n = (∑ n ∈ Finset.range Z, g n n) + g Z Z :=
      Finset.sum_range_succ _ Z
    have hlhs :
        ∑ n ∈ Finset.range (Z + 1), ∑ m ∈ Finset.range (Z + 1), g n m =
          (∑ n ∈ Finset.range Z, ∑ m ∈ Finset.range Z, g n m) +
          (∑ n ∈ Finset.range Z, g n Z) +
          (∑ m ∈ Finset.range Z, g Z m) + g Z Z := by
      rw [Finset.sum_range_succ]
      simp_rw [Finset.sum_range_succ]
      rw [Finset.sum_add_distrib]
      ring
    have hshift : ∀ (F : ℕ → ℕ → ℂ),
        ∑ h ∈ Finset.Ico 1 (Z + 1), ∑ k ∈ Finset.range (Z + 1 - h), F (k + h) k =
          (∑ h ∈ Finset.Ico 1 Z, ∑ k ∈ Finset.range (Z - h), F (k + h) k) +
          ∑ m ∈ Finset.range Z, F Z m := by
      intro F
      cases Z with
      | zero => simp
      | succ Z' =>
        have htop :
            ∑ h ∈ Finset.Ico 1 (Z' + 2), ∑ k ∈ Finset.range (Z' + 2 - h), F (k + h) k =
              (∑ h ∈ Finset.Ico 1 (Z' + 1), ∑ k ∈ Finset.range (Z' + 2 - h), F (k + h) k) +
              F (Z' + 1) 0 := by
          rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ Z' + 1)]
          simp
        rw [htop]
        have hinner :
            ∑ h ∈ Finset.Ico 1 (Z' + 1), ∑ k ∈ Finset.range (Z' + 2 - h), F (k + h) k =
              (∑ h ∈ Finset.Ico 1 (Z' + 1), ∑ k ∈ Finset.range (Z' + 1 - h), F (k + h) k) +
              ∑ h ∈ Finset.Ico 1 (Z' + 1), F (Z' + 1) (Z' + 1 - h) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun h hh => ?_
          simp only [Finset.mem_Ico] at hh
          have hsub : Z' + 2 - h = (Z' + 1 - h) + 1 := by omega
          rw [hsub, Finset.sum_range_succ, Nat.sub_add_cancel (by omega : h ≤ Z' + 1)]
        rw [hinner, add_assoc]
        congr 1
        have htail :
            (∑ h ∈ Finset.Ico 1 (Z' + 1), F (Z' + 1) (Z' + 1 - h)) + F (Z' + 1) 0 =
              ∑ h ∈ Finset.Ico 1 (Z' + 2), F (Z' + 1) (Z' + 1 - h) := by
          rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ Z' + 1), Nat.sub_self]
        rw [htail]
        exact sum_Ico_rev (Z' + 1) (fun m => F (Z' + 1) m)
    have hupper := hshift g
    have hlower :
        ∑ h ∈ Finset.Ico 1 (Z + 1), ∑ k ∈ Finset.range (Z + 1 - h), g k (k + h) =
          (∑ h ∈ Finset.Ico 1 Z, ∑ k ∈ Finset.range (Z - h), g k (k + h)) +
          ∑ n ∈ Finset.range Z, g n Z :=
      hshift (fun a b => g b a)
    rw [hlhs, ih, hdiag, hupper, hlower]
    ring

/-- **Weyl's squaring step**: for any `f : ℕ → ℝ` and `Z : ℕ`,
`‖∑_{n < Z} e(f n)‖^2 ≤ Z + 2 ∑_{1 ≤ h < Z} ‖∑_{n < Z - h} e(f(n + h) - f n)‖`. -/
theorem weyl_squaring_step (f : ℕ → ℝ) (Z : ℕ) :
    ‖∑ n ∈ Finset.range Z, eCircle (f n)‖ ^ 2 ≤
      (Z : ℝ) +
        2 * ∑ h ∈ Finset.Ico 1 Z, ‖∑ n ∈ Finset.range (Z - h), eCircle (f (n + h) - f n)‖ := by
  set S : ℂ := ∑ n ∈ Finset.range Z, eCircle (f n)
  set T : ℂ := ∑ h ∈ Finset.Ico 1 Z, ∑ k ∈ Finset.range (Z - h), eCircle (f (k + h) - f k)
  have hnorm_sq : ‖S‖ ^ 2 = (S * conj S).re := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hexpand : S * conj S = (Z : ℂ) + T + conj T := by
    have hprod : S * conj S =
        ∑ n ∈ Finset.range Z, ∑ m ∈ Finset.range Z, eCircle (f n - f m) := by
      simp only [S, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
      exact (eCircle_sub (f n) (f m)).symm
    rw [hprod, sum_range_sq_split]
    have hdiag : ∑ n ∈ Finset.range Z, eCircle (f n - f n) = (Z : ℂ) := by
      simp [eCircle_zero]
    have hconjT :
        ∑ h ∈ Finset.Ico 1 Z, ∑ k ∈ Finset.range (Z - h), eCircle (f k - f (k + h)) = conj T := by
      simp only [T, map_sum]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
      rw [show f k - f (k + h) = -(f (k + h) - f k) by ring, eCircle_neg]
    rw [hdiag, hconjT]
  have hre : ‖S‖ ^ 2 = (Z : ℝ) + 2 * T.re := by
    rw [hnorm_sq, hexpand]
    simp only [Complex.add_re, Complex.natCast_re, Complex.conj_re]
    ring
  have hTle : T.re ≤
      ∑ h ∈ Finset.Ico 1 Z, ‖∑ k ∈ Finset.range (Z - h), eCircle (f (k + h) - f k)‖ :=
    (Complex.re_le_norm T).trans (norm_sum_le _ _)
  linarith

/-! ### Forward differences and iterated Weyl differencing -/

/-- Single forward difference `(Δ_h f)(n) = f (n + h) - f n`. -/
@[expose] def fwdDiff (h : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  f (n + h) - f n

/-- Iterated forward difference `Δ_{h_{k-1}} ⋯ Δ_{h_0} f`. -/
@[expose] def iterFwdDiff : (k : ℕ) → (Fin k → ℕ) → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, _, f => f
  | k + 1, h, f => fwdDiff (h (Fin.last k)) (iterFwdDiff k (fun i => h i.castSucc) f)

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp :
      ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 =
        2 * ((s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 - (∑ i ∈ s, a i) ^ 2) := by
    have h1 : ∀ i j, (a i - a j) ^ 2 = (a i) ^ 2 - 2 * (a i * a j) + (a j) ^ 2 := fun i j => by
      ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- Iterated Weyl differencing for an arbitrary real phase function `f : ℕ → ℝ`. -/
theorem weyl_differencing_iter_general (k : ℕ) (f : ℕ → ℝ) (Z : ℕ) :
    ‖∑ n ∈ Finset.range Z, eCircle (f n)‖ ^ (2 ^ k) ≤
      (4 : ℝ) ^ (2 ^ k - 1) *
        ((Z : ℝ) ^ (2 ^ k - 1) +
          (Z : ℝ) ^ (2 ^ k - k - 1) *
            ∑ h ∈ Fintype.piFinset (fun _ : Fin k => Finset.Ico 1 Z),
              ‖∑ n ∈ Finset.range (Z - ∑ i, h i), eCircle (iterFwdDiff k h f n)‖) := by
  by_cases hZ0 : Z = 0
  · subst hZ0
    cases k with
    | zero => simp [iterFwdDiff]
    | succ k =>
      have hpos : 0 < 2 ^ (k + 1) := by positivity
      simp [zero_pow hpos.ne']
  · have hZ1 : 1 ≤ Z := Nat.pos_of_ne_zero hZ0
    have hZnn : (0 : ℝ) ≤ (Z : ℝ) := Nat.cast_nonneg Z
    have hZge1 : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ1
    induction k with
    | zero =>
      simp only [pow_zero, Nat.sub_self, Nat.sub_zero, pow_one, one_mul, Fin.sum_univ_zero,
        iterFwdDiff]
      have hcard : (Fintype.piFinset (fun _ : Fin 0 => Finset.Ico 1 Z)) = {Fin.elim0} := by
        ext h
        simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ => Subsingleton.elim h Fin.elim0, fun _ i => Fin.elim0 i⟩
      rw [hcard, Finset.sum_singleton]
      linarith
    | succ k ih =>
      set box := Fintype.piFinset (fun _ : Fin k => Finset.Ico 1 Z)
      set box' := Fintype.piFinset (fun _ : Fin (k + 1) => Finset.Ico 1 Z)
      set R : ℝ := ∑ h ∈ box,
        ‖∑ n ∈ Finset.range (Z - ∑ i, h i), eCircle (iterFwdDiff k h f n)‖
      set R' : ℝ := ∑ h ∈ box',
        ‖∑ n ∈ Finset.range (Z - ∑ i, h i), eCircle (iterFwdDiff (k + 1) h f n)‖
      have hRnn : 0 ≤ R := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h2k_ge : k + 1 ≤ 2 ^ k := nat_add_one_le_two_pow k
      have h2k_pos : 1 ≤ 2 ^ k := by omega
      have hpow_split : ‖∑ n ∈ Finset.range Z, eCircle (f n)‖ ^ (2 ^ (k + 1)) =
          (‖∑ n ∈ Finset.range Z, eCircle (f n)‖ ^ (2 ^ k)) ^ 2 := by
        rw [pow_succ, pow_mul]
      have hsq :
          ‖∑ n ∈ Finset.range Z, eCircle (f n)‖ ^ (2 ^ (k + 1)) ≤
            ((4 : ℝ) ^ (2 ^ k - 1)) ^ 2 *
              (2 * ((Z : ℝ) ^ (2 ^ k - 1)) ^ 2 +
                2 * ((Z : ℝ) ^ (2 ^ k - k - 1)) ^ 2 * R ^ 2) := by
        rw [hpow_split]
        have h1 := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) ih 2
        rw [mul_pow] at h1
        have h2 :
            ((Z : ℝ) ^ (2 ^ k - 1) + (Z : ℝ) ^ (2 ^ k - k - 1) * R) ^ 2 ≤
              2 * ((Z : ℝ) ^ (2 ^ k - 1)) ^ 2 +
                2 * ((Z : ℝ) ^ (2 ^ k - k - 1)) ^ 2 * R ^ 2 := by
          have := sq_nonneg ((Z : ℝ) ^ (2 ^ k - 1) - (Z : ℝ) ^ (2 ^ k - k - 1) * R)
          nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
      have hcard_box : (box.card : ℝ) ≤ (Z : ℝ) ^ k := by
        have hc : box.card = (Z - 1) ^ k := by
          simp only [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, Nat.card_Ico]
        rw [hc]
        exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le Z 1) k
      have hcs :
          R ^ 2 ≤ (Z : ℝ) ^ k *
            ∑ h ∈ box, ‖∑ n ∈ Finset.range (Z - ∑ i, h i), eCircle (iterFwdDiff k h f n)‖ ^ 2 := by
        refine (sq_sum_le_card_mul_sum_sq box _).trans ?_
        exact mul_le_mul_of_nonneg_right hcard_box (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hsum_sq :
          ∑ h ∈ box, ‖∑ n ∈ Finset.range (Z - ∑ i, h i), eCircle (iterFwdDiff k h f n)‖ ^ 2 ≤
            (Z : ℝ) ^ (k + 1) + 2 * R' := by
        have hstep :
            ∑ h ∈ box, ‖∑ n ∈ Finset.range (Z - ∑ i, h i), eCircle (iterFwdDiff k h f n)‖ ^ 2 ≤
              ∑ h ∈ box, ((Z : ℝ) + 2 * ∑ h' ∈ Finset.Ico 1 Z,
                ‖∑ n ∈ Finset.range ((Z - ∑ i, h i) - h'),
                  eCircle (fwdDiff h' (iterFwdDiff k h f) n)‖) := by
          refine Finset.sum_le_sum fun h _ => ?_
          have hw := weyl_squaring_step (iterFwdDiff k h f) (Z - ∑ i, h i)
          have hle1 : ((Z - ∑ i, h i : ℕ) : ℝ) ≤ (Z : ℝ) := by exact_mod_cast Nat.sub_le Z _
          have hle2 :
              ∑ h' ∈ Finset.Ico 1 (Z - ∑ i, h i),
                ‖∑ n ∈ Finset.range ((Z - ∑ i, h i) - h'),
                  eCircle (iterFwdDiff k h f (n + h') - iterFwdDiff k h f n)‖ ≤
              ∑ h' ∈ Finset.Ico 1 Z,
                ‖∑ n ∈ Finset.range ((Z - ∑ i, h i) - h'),
                  eCircle (fwdDiff h' (iterFwdDiff k h f) n)‖ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
            exact Finset.Ico_subset_Ico_right (Nat.sub_le Z _)
          linarith
        have hbox_prod :
            ∑ h ∈ box, ∑ h' ∈ Finset.Ico 1 Z,
              ‖∑ n ∈ Finset.range ((Z - ∑ i, h i) - h'),
                eCircle (fwdDiff h' (iterFwdDiff k h f) n)‖ = R' := by
          rw [← Finset.sum_product']
          refine Finset.sum_nbij (fun p => Fin.snoc p.1 p.2) ?_ ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_product, box, box', Fintype.mem_piFinset] at hp ⊢
            intro i
            exact Fin.lastCases (by simpa using hp.2) (fun j => by simpa using hp.1 j) i
          · intro p₁ _ p₂ _ heq
            apply Prod.ext
            · funext j
              have := congrFun heq j.castSucc
              simpa only [Fin.snoc_castSucc] using this
            · have := congrFun heq (Fin.last k)
              simpa only [Fin.snoc_last] using this
          · intro h hh
            simp only [Finset.mem_coe, box', Fintype.mem_piFinset] at hh
            refine ⟨(fun j => h j.castSucc, h (Fin.last k)), ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_product, box, Fintype.mem_piFinset]
              exact ⟨fun j => hh j.castSucc, hh (Fin.last k)⟩
            · funext i
              exact Fin.lastCases (by simp) (fun j => by simp) i
          · intro p _
            have hsum_snoc : ∑ i : Fin (k + 1), Fin.snoc p.1 p.2 i = (∑ i, p.1 i) + p.2 := by
              rw [Fin.sum_univ_castSucc]
              simp
            have hdiff_snoc :
                iterFwdDiff (k + 1) (Fin.snoc p.1 p.2) f = fwdDiff p.2 (iterFwdDiff k p.1 f) := by
              simp only [iterFwdDiff, Fin.snoc_last, Fin.snoc_castSucc]
            rw [hsum_snoc, Nat.sub_add_eq, hdiff_snoc]
        calc
          ∑ h ∈ box, ‖∑ n ∈ Finset.range (Z - ∑ i, h i), eCircle (iterFwdDiff k h f n)‖ ^ 2
            ≤ (∑ _h ∈ box, (Z : ℝ)) + 2 * R' := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, hbox_prod] at hstep
              exact hstep
          _ = (box.card : ℝ) * (Z : ℝ) + 2 * R' := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Z : ℝ) ^ k * (Z : ℝ) + 2 * R' := by
              gcongr
          _ = (Z : ℝ) ^ (k + 1) + 2 * R' := by rw [pow_succ]
      have hRsq : R ^ 2 ≤ (Z : ℝ) ^ k * ((Z : ℝ) ^ (k + 1) + 2 * R') :=
        hcs.trans (mul_le_mul_of_nonneg_left hsum_sq (pow_nonneg hZnn k))
      have h4pow : ((4 : ℝ) ^ (2 ^ k - 1)) ^ 2 * 4 = (4 : ℝ) ^ (2 ^ (k + 1) - 1) := by
        rw [← pow_mul, ← pow_succ]
        congr 1
        rw [pow_succ]
        omega
      have hZpow1 : ((Z : ℝ) ^ (2 ^ k - 1)) ^ 2 ≤ (Z : ℝ) ^ (2 ^ (k + 1) - 1) := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hZge1 (by rw [pow_succ]; omega)
      have hZpow2 : ((Z : ℝ) ^ (2 ^ k - k - 1)) ^ 2 * (Z : ℝ) ^ k * (Z : ℝ) ^ (k + 1) =
          (Z : ℝ) ^ (2 ^ (k + 1) - 1) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        rw [pow_succ]
        omega
      have hZpow3 : ((Z : ℝ) ^ (2 ^ k - k - 1)) ^ 2 * (Z : ℝ) ^ k =
          (Z : ℝ) ^ (2 ^ (k + 1) - (k + 1) - 1) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        rw [pow_succ]
        omega
      have hmid :
          2 * ((Z : ℝ) ^ (2 ^ k - 1)) ^ 2 +
            2 * ((Z : ℝ) ^ (2 ^ k - k - 1)) ^ 2 * R ^ 2 ≤
          4 * ((Z : ℝ) ^ (2 ^ (k + 1) - 1) + (Z : ℝ) ^ (2 ^ (k + 1) - (k + 1) - 1) * R') := by
        have hA : 2 * ((Z : ℝ) ^ (2 ^ k - k - 1)) ^ 2 * R ^ 2 ≤
            2 * ((Z : ℝ) ^ (2 ^ k - k - 1)) ^ 2 *
              ((Z : ℝ) ^ k * ((Z : ℝ) ^ (k + 1) + 2 * R')) :=
          mul_le_mul_of_nonneg_left hRsq (by positivity)
        have hB : 2 * ((Z : ℝ) ^ (2 ^ k - k - 1)) ^ 2 *
              ((Z : ℝ) ^ k * ((Z : ℝ) ^ (k + 1) + 2 * R')) =
            2 * (Z : ℝ) ^ (2 ^ (k + 1) - 1) + 4 * (Z : ℝ) ^ (2 ^ (k + 1) - (k + 1) - 1) * R' := by
          calc
            2 * ((Z : ℝ) ^ (2 ^ k - k - 1)) ^ 2 *
                ((Z : ℝ) ^ k * ((Z : ℝ) ^ (k + 1) + 2 * R'))
              = 2 * (((Z : ℝ) ^ (2 ^ k - k - 1)) ^ 2 * (Z : ℝ) ^ k * (Z : ℝ) ^ (k + 1)) +
                4 * (((Z : ℝ) ^ (2 ^ k - k - 1)) ^ 2 * (Z : ℝ) ^ k) * R' := by ring
            _ = 2 * (Z : ℝ) ^ (2 ^ (k + 1) - 1) +
                4 * (Z : ℝ) ^ (2 ^ (k + 1) - (k + 1) - 1) * R' := by rw [hZpow2, hZpow3]
        linarith
      calc
        ‖∑ n ∈ Finset.range Z, eCircle (f n)‖ ^ (2 ^ (k + 1))
          ≤ ((4 : ℝ) ^ (2 ^ k - 1)) ^ 2 *
              (2 * ((Z : ℝ) ^ (2 ^ k - 1)) ^ 2 +
                2 * ((Z : ℝ) ^ (2 ^ k - k - 1)) ^ 2 * R ^ 2) := hsq
        _ ≤ ((4 : ℝ) ^ (2 ^ k - 1)) ^ 2 *
              (4 * ((Z : ℝ) ^ (2 ^ (k + 1) - 1) +
                (Z : ℝ) ^ (2 ^ (k + 1) - (k + 1) - 1) * R')) :=
            mul_le_mul_of_nonneg_left hmid (sq_nonneg _)
        _ = (4 : ℝ) ^ (2 ^ (k + 1) - 1) *
              ((Z : ℝ) ^ (2 ^ (k + 1) - 1) +
                (Z : ℝ) ^ (2 ^ (k + 1) - (k + 1) - 1) * R') := by
            rw [← mul_assoc, h4pow]

/-! ### Polynomial forward differences -/

private noncomputable def polyFwdDiff (h : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  P.comp (Polynomial.X + Polynomial.C h) - P

private noncomputable def iterPolyFwdDiff :
    (k : ℕ) → (Fin k → ℝ) → Polynomial ℝ → Polynomial ℝ
  | 0, _, P => P
  | k + 1, h, P => polyFwdDiff (h (Fin.last k)) (iterPolyFwdDiff k (fun i => h i.castSucc) P)

private lemma polyFwdDiff_eval (h : ℕ) (P : Polynomial ℝ) (n : ℕ) :
    (polyFwdDiff (h : ℝ) P).eval (n : ℝ) = fwdDiff h (fun m => P.eval (m : ℝ)) n := by
  simp [polyFwdDiff, fwdDiff, Polynomial.eval_comp, Nat.cast_add]

private lemma iterPolyFwdDiff_eval (k : ℕ) (h : Fin k → ℕ) (P : Polynomial ℝ) (n : ℕ) :
    (iterPolyFwdDiff k (fun i => (h i : ℝ)) P).eval (n : ℝ) =
      iterFwdDiff k h (fun m => P.eval (m : ℝ)) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [iterPolyFwdDiff, iterFwdDiff]
    rw [polyFwdDiff_eval]
    simp only [fwdDiff, ih]

private lemma monomial_fwdDiff (h : ℝ) (j : ℕ) :
    (Polynomial.X + Polynomial.C h) ^ j - Polynomial.X ^ j =
      ∑ i ∈ Finset.range j, Polynomial.C ((Nat.choose j i : ℝ) * h ^ (j - i)) *
        Polynomial.X ^ i := by
  have hexp :
      (Polynomial.X + Polynomial.C h) ^ j =
        ∑ i ∈ Finset.range (j + 1),
          Polynomial.X ^ i * (Polynomial.C h) ^ (j - i) * (Nat.choose j i : Polynomial ℝ) :=
    add_pow Polynomial.X (Polynomial.C h) j
  rw [hexp, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, mul_one, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_pow, ← Polynomial.C_eq_natCast, map_mul]
  ring

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma polyFwdDiff_natDegree_and_coeff {m : ℕ} (h : ℝ) (P : Polynomial ℝ)
    (hdeg : P.natDegree ≤ m + 1) :
    (polyFwdDiff h P).natDegree ≤ m ∧
      (polyFwdDiff h P).coeff m = ((m + 1 : ℕ) : ℝ) * h * P.coeff (m + 1) := by
  have hP : P = ∑ j ∈ Finset.range (m + 2), Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
    conv_lhs => rw [Polynomial.as_sum_range' P (m + 2) (by omega)]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (Polynomial.C_mul_X_pow_eq_monomial).symm
  have hdiff :
      polyFwdDiff h P =
        ∑ j ∈ Finset.range (m + 2),
          Polynomial.C (P.coeff j) *
            ((Polynomial.X + Polynomial.C h) ^ j - Polynomial.X ^ j) := by
    conv_lhs => rw [polyFwdDiff, hP]
    rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, mul_sub]
  rw [hdiff]
  have hterm : ∀ j ∈ Finset.range (m + 2),
      (Polynomial.C (P.coeff j) *
        ((Polynomial.X + Polynomial.C h) ^ j - Polynomial.X ^ j)).natDegree ≤ m := by
    intro j hj
    rw [monomial_fwdDiff, Finset.mul_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le m, fun i hi => ?_⟩
    simp only [Finset.mem_range] at hj hi
    dsimp only [Function.comp_apply]
    rw [← mul_assoc, ← map_mul]
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  constructor
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le m, hterm⟩
  · rw [coeff_finset_sum, Finset.sum_range_succ]
    have hlow :
        ∑ j ∈ Finset.range (m + 1),
          (Polynomial.C (P.coeff j) *
            ((Polynomial.X + Polynomial.C h) ^ j - Polynomial.X ^ j)).coeff m = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [monomial_fwdDiff, Finset.mul_sum, coeff_finset_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_range] at hj hi
      rw [← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
      simp [show m ≠ i by omega]
    rw [hlow, zero_add, monomial_fwdDiff, Finset.mul_sum, coeff_finset_sum,
      Finset.sum_range_succ]
    have hbelow :
        ∑ i ∈ Finset.range m,
          (Polynomial.C (P.coeff (m + 1)) *
            (Polynomial.C ((Nat.choose (m + 1) i : ℝ) * h ^ (m + 1 - i)) *
              Polynomial.X ^ i)).coeff m = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_range] at hi
      rw [← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
      simp [show m ≠ i by omega]
    rw [hbelow, zero_add, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    simp only [↓reduceIte, Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right]
    ring

private lemma iterPolyFwdDiff_natDegree_and_coeff (k m : ℕ) (h : Fin k → ℝ) (P : Polynomial ℝ)
    (hdeg : P.natDegree ≤ m + k) :
    (iterPolyFwdDiff k h P).natDegree ≤ m ∧
      (iterPolyFwdDiff k h P).coeff m =
        ((Nat.descFactorial (m + k) k : ℕ) : ℝ) * (∏ i, h i) * P.coeff (m + k) := by
  induction k generalizing m with
  | zero =>
    exact ⟨hdeg, by simp [iterPolyFwdDiff]⟩
  | succ k ih =>
    have hdeg' : P.natDegree ≤ (m + 1) + k := by omega
    obtain ⟨hQdeg, hQcoeff⟩ := ih (m + 1) (fun i => h i.castSucc) hdeg'
    obtain ⟨hdeg_next, hcoeff_next⟩ :=
      polyFwdDiff_natDegree_and_coeff (h (Fin.last k))
        (iterPolyFwdDiff k (fun i => h i.castSucc) P) hQdeg
    refine ⟨hdeg_next, ?_⟩
    rw [iterPolyFwdDiff, hcoeff_next, hQcoeff]
    have hidx : m + 1 + k = m + (k + 1) := by omega
    have hdesc :
        (m + 1) * Nat.descFactorial (m + (k + 1)) k = Nat.descFactorial (m + (k + 1)) (k + 1) := by
      rw [Nat.descFactorial_succ]
      congr 1
      omega
    have hprod : ∏ i : Fin (k + 1), h i = (∏ i : Fin k, h i.castSucc) * h (Fin.last k) :=
      Fin.prod_univ_castSucc h
    rw [hprod, hidx]
    have hdescR :
        ((m + 1 : ℕ) : ℝ) * ((Nat.descFactorial (m + (k + 1)) k : ℕ) : ℝ) =
          ((Nat.descFactorial (m + (k + 1)) (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hdesc
    calc
      ((m + 1 : ℕ) : ℝ) * h (Fin.last k) *
          (((Nat.descFactorial (m + (k + 1)) k : ℕ) : ℝ) *
            (∏ i : Fin k, h i.castSucc) * P.coeff (m + (k + 1)))
        = (((m + 1 : ℕ) : ℝ) * ((Nat.descFactorial (m + (k + 1)) k : ℕ) : ℝ)) *
            ((∏ i : Fin k, h i.castSucc) * h (Fin.last k)) * P.coeff (m + (k + 1)) := by ring
      _ = ((Nat.descFactorial (m + (k + 1)) (k + 1) : ℕ) : ℝ) *
            ((∏ i : Fin k, h i.castSucc) * h (Fin.last k)) * P.coeff (m + (k + 1)) := by
          rw [hdescR]

private lemma descFactorial_pred_eq_factorial (d : ℕ) (hd : 1 ≤ d) :
    Nat.descFactorial d (d - 1) = Nat.factorial d := by
  have h1 : d - 1 + 1 = d := by omega
  have h2 := Nat.descFactorial_succ d (d - 1)
  rw [show d - (d - 1) = 1 by omega, one_mul, h1, Nat.descFactorial_self] at h2
  exact h2.symm

private lemma linear_poly_eval (Q : Polynomial ℝ) (hdeg : Q.natDegree ≤ 1) (x : ℝ) :
    Q.eval x = Q.coeff 1 * x + Q.coeff 0 := by
  have hQ := Polynomial.as_sum_range' Q 2 (by omega)
  conv_lhs => rw [hQ]
  simp [Finset.sum_range_succ, add_comm]

/-- **Iterated Weyl differencing for degree-`d` polynomials**: for `d ≥ 2` and `P.natDegree ≤ d`,
iterating Weyl squaring `d - 1` times reduces the inner phases to linear phases
`(d! * P.coeff d * ∏ h_i) * n`. -/
theorem weyl_differencing_iter (d : ℕ) (hd : 2 ≤ d) (P : Polynomial ℝ)
    (hdeg : P.natDegree ≤ d) (Z : ℕ) :
    ‖∑ n ∈ Finset.range Z, eCircle (P.eval (n : ℝ))‖ ^ (2 ^ (d - 1)) ≤
      (4 : ℝ) ^ (2 ^ (d - 1) - 1) *
        ((Z : ℝ) ^ (2 ^ (d - 1) - 1) +
          (Z : ℝ) ^ (2 ^ (d - 1) - d) *
            ∑ h ∈ Fintype.piFinset (fun _ : Fin (d - 1) => Finset.Ico 1 Z),
              ‖∑ n ∈ Finset.range (Z - ∑ i, h i),
                eCircle ((Nat.factorial d : ℝ) * P.coeff d *
                  (∏ i, (h i : ℝ)) * (n : ℝ))‖) := by
  have hgen := weyl_differencing_iter_general (d - 1) (fun n => P.eval (n : ℝ)) Z
  have hexp : 2 ^ (d - 1) - (d - 1) - 1 = 2 ^ (d - 1) - d := by omega
  rw [hexp] at hgen
  refine hgen.trans_eq ?_
  congr 3
  refine Finset.sum_congr rfl fun h _ => ?_
  set Q : Polynomial ℝ := iterPolyFwdDiff (d - 1) (fun i => (h i : ℝ)) P
  have h1d : 1 + (d - 1) = d := by omega
  obtain ⟨hQdeg, hQcoeff⟩ :=
    iterPolyFwdDiff_natDegree_and_coeff (d - 1) 1 (fun i => (h i : ℝ)) P (by omega)
  rw [h1d, descFactorial_pred_eq_factorial d (by omega)] at hQcoeff
  have heq_sum :
      ∑ n ∈ Finset.range (Z - ∑ i, h i),
          eCircle (iterFwdDiff (d - 1) h (fun m => P.eval (m : ℝ)) n) =
        eCircle (Q.coeff 0) *
          ∑ n ∈ Finset.range (Z - ∑ i, h i),
            eCircle ((Nat.factorial d : ℝ) * P.coeff d * (∏ i, (h i : ℝ)) * (n : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← iterPolyFwdDiff_eval, linear_poly_eval Q hQdeg, hQcoeff]
    rw [← eCircle_add]
    congr 1
    ring
  rw [heq_sum, norm_mul, norm_eCircle, one_mul]

/-! ### Distance to the nearest integer and linear exponential sums -/

/-- Distance from a real number `θ` to the nearest integer. -/
@[expose] noncomputable def distToInt (θ : ℝ) : ℝ :=
  |θ - (round θ : ℝ)|

/-- The standard linear exponential-sum upper bound `min(M, 1 / (2 ‖θ‖))`, taking the value `M`
when `θ ∈ ℤ` (where `1 / (2 ‖θ‖) = +∞`). -/
@[expose] noncomputable def linearExpBound (M : ℕ) (θ : ℝ) : ℝ :=
  if distToInt θ = 0 then (M : ℝ) else min (M : ℝ) (1 / (2 * distToInt θ))

private lemma distToInt_nonneg (θ : ℝ) : 0 ≤ distToInt θ :=
  abs_nonneg _

private lemma distToInt_le_half (θ : ℝ) : distToInt θ ≤ 1 / 2 :=
  abs_sub_round θ

private lemma distToInt_add_int (θ : ℝ) (k : ℤ) : distToInt (θ + (k : ℝ)) = distToInt θ := by
  simp only [distToInt, round_add_intCast, Int.cast_add]
  ring_nf

private lemma distToInt_neg (θ : ℝ) : distToInt (-θ) = distToInt θ := by
  have hmin : ∀ x : ℝ, distToInt x = min (Int.fract x) (1 - Int.fract x) := by
    intro x
    unfold distToInt
    exact abs_sub_round_eq_min x
  by_cases hx : Int.fract θ = 0
  · have hneg : Int.fract (-θ) = 0 := by
      rw [Int.fract_eq_zero_iff] at hx ⊢
      obtain ⟨k, hk⟩ := hx
      exact ⟨-k, by simp [hk]⟩
    rw [hmin, hmin, hx, hneg]
  · have hneg : Int.fract (-θ) = 1 - Int.fract θ := Int.fract_neg hx
    rw [hmin, hmin, hneg, sub_sub_cancel, min_comm]

private lemma distToInt_zero : distToInt 0 = 0 := by
  simp [distToInt]

private lemma linearExpBound_nonneg (M : ℕ) (θ : ℝ) : 0 ≤ linearExpBound M θ := by
  unfold linearExpBound
  split_ifs with h
  · exact Nat.cast_nonneg M
  · exact le_min (Nat.cast_nonneg M) (by positivity [distToInt_nonneg θ])

private lemma linearExpBound_mono {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (θ : ℝ) :
    linearExpBound M₁ θ ≤ linearExpBound M₂ θ := by
  unfold linearExpBound
  have hcast : (M₁ : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM
  split_ifs
  · exact hcast
  · exact min_le_min_right _ hcast

private lemma linearExpBound_add_int (M : ℕ) (θ : ℝ) (k : ℤ) :
    linearExpBound M (θ + (k : ℝ)) = linearExpBound M θ := by
  simp only [linearExpBound, distToInt_add_int]

private lemma linearExpBound_neg (M : ℕ) (θ : ℝ) :
    linearExpBound M (-θ) = linearExpBound M θ := by
  simp only [linearExpBound, distToInt_neg]

private lemma norm_eCircle_sub_one (θ : ℝ) :
    4 * distToInt θ ≤ ‖eCircle θ - 1‖ := by
  set δ : ℝ := θ - (round θ : ℝ)
  have hθ : θ = δ + (round θ : ℝ) := by ring
  have heq : eCircle θ = eCircle δ := by
    conv_lhs => rw [hθ, eCircle_add_int]
  rw [heq]
  set u : ℝ := Real.pi * δ
  have hfac :
      eCircle δ - 1 =
        Complex.exp ((u : ℂ) * Complex.I) * (2 * (Real.sin u : ℂ) * Complex.I) := by
    have h2 : eCircle δ =
        Complex.exp ((u : ℂ) * Complex.I) * Complex.exp ((u : ℂ) * Complex.I) := by
      rw [eCircle, ← Complex.exp_add]
      congr 1
      simp only [u]
      push_cast
      ring
    have hinv : Complex.exp ((u : ℂ) * Complex.I) * Complex.exp (-((u : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hdiff :
        Complex.exp ((u : ℂ) * Complex.I) - Complex.exp (-((u : ℂ) * Complex.I)) =
          2 * (Real.sin u : ℂ) * Complex.I := by
      have hneg : -((u : ℂ) * Complex.I) = (((-u : ℝ) : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [hneg, Complex.exp_mul_I, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    calc
      eCircle δ - 1
        = Complex.exp ((u : ℂ) * Complex.I) * Complex.exp ((u : ℂ) * Complex.I) -
            Complex.exp ((u : ℂ) * Complex.I) * Complex.exp (-((u : ℂ) * Complex.I)) := by
          rw [h2, hinv]
      _ = Complex.exp ((u : ℂ) * Complex.I) *
            (Complex.exp ((u : ℂ) * Complex.I) - Complex.exp (-((u : ℂ) * Complex.I))) := by
          ring
      _ = Complex.exp ((u : ℂ) * Complex.I) * (2 * (Real.sin u : ℂ) * Complex.I) := by
          rw [hdiff]
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  have habs_u : |u| = Real.pi * distToInt θ := by
    simp only [u, distToInt, δ, abs_mul, abs_of_pos Real.pi_pos]
  have hu_le : |u| ≤ Real.pi / 2 := by
    rw [habs_u]
    have hle := distToInt_le_half θ
    nlinarith [Real.pi_pos]
  have hsin_abs : |Real.sin u| = Real.sin |u| := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu
        (by linarith [abs_of_nonneg hu, Real.pi_pos]))]
    · have hsin_nn : 0 ≤ Real.sin (-u) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [abs_of_nonpos hu, Real.pi_pos])
      rw [Real.sin_neg] at hsin_nn
      rw [abs_of_nonpos hu, Real.sin_neg, abs_of_nonpos (by linarith)]
  have hjordan : 2 / Real.pi * |u| ≤ Real.sin |u| :=
    Real.mul_le_sin (abs_nonneg u) hu_le
  rw [hsin_abs]
  have hcalc : 2 / Real.pi * |u| = 2 * distToInt θ := by
    rw [habs_u]
    field_simp [Real.pi_ne_zero]
  linarith

/-- Geometric-sum bound for linear exponential sums when `0 < distToInt θ`. -/
theorem linear_expSum_bound_of_pos (θ : ℝ) (hθ : 0 < distToInt θ) (M : ℕ) :
    ‖∑ n ∈ Finset.range M, eCircle (θ * (n : ℝ))‖ ≤
      min (M : ℝ) (1 / (2 * distToInt θ)) := by
  apply le_min
  · calc
      ‖∑ n ∈ Finset.range M, eCircle (θ * (n : ℝ))‖
        ≤ ∑ n ∈ Finset.range M, ‖eCircle (θ * (n : ℝ))‖ := norm_sum_le _ _
      _ = (M : ℝ) := by simp [norm_eCircle]
  · set z : ℂ := eCircle θ
    have hsum : ∑ n ∈ Finset.range M, eCircle (θ * (n : ℝ)) = ∑ n ∈ Finset.range M, z ^ n := by
      refine Finset.sum_congr rfl fun n _ => eCircle_mul_nat θ n
    rw [hsum]
    have hgeom : (∑ n ∈ Finset.range M, z ^ n) * (z - 1) = z ^ M - 1 :=
      geom_sum_mul z M
    have hlow : 4 * distToInt θ ≤ ‖z - 1‖ := norm_eCircle_sub_one θ
    have hlow_pos : 0 < ‖z - 1‖ := by linarith
    have htop : ‖z ^ M - 1‖ ≤ 2 := by
      calc
        ‖z ^ M - 1‖ ≤ ‖z ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_pow, norm_eCircle, one_pow, norm_one]
        _ = 2 := by norm_num
    have hmul : ‖∑ n ∈ Finset.range M, z ^ n‖ * ‖z - 1‖ ≤ 2 := by
      rw [← norm_mul, hgeom]
      exact htop
    have h4mul : ‖∑ n ∈ Finset.range M, z ^ n‖ * (4 * distToInt θ) ≤ 2 := by
      calc
        ‖∑ n ∈ Finset.range M, z ^ n‖ * (4 * distToInt θ)
          ≤ ‖∑ n ∈ Finset.range M, z ^ n‖ * ‖z - 1‖ :=
            mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
        _ ≤ 2 := hmul
    rw [le_div_iff₀ (by positivity : 0 < 2 * distToInt θ)]
    linarith

/-- Total geometric-sum bound for linear exponential sums: holds for every `θ : ℝ` and `M : ℕ`. -/
theorem linear_expSum_bound (θ : ℝ) (M : ℕ) :
    ‖∑ n ∈ Finset.range M, eCircle (θ * (n : ℝ))‖ ≤ linearExpBound M θ := by
  unfold linearExpBound
  split_ifs with h
  · calc
      ‖∑ n ∈ Finset.range M, eCircle (θ * (n : ℝ))‖
        ≤ ∑ n ∈ Finset.range M, ‖eCircle (θ * (n : ℝ))‖ := norm_sum_le _ _
      _ = (M : ℝ) := by simp [norm_eCircle]
  · exact linear_expSum_bound_of_pos θ (lt_of_le_of_ne (distToInt_nonneg θ) (Ne.symm h)) M

/-! ### Exact-rational reciprocal-distance sum bound -/

private lemma distToInt_div_nat {r Q : ℕ} (hr : r < Q) :
    distToInt ((r : ℝ) / (Q : ℝ)) = ((min r (Q - r) : ℕ) : ℝ) / (Q : ℝ) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hnn : 0 ≤ (r : ℝ) / (Q : ℝ) := by positivity
  have hlt1 : (r : ℝ) / (Q : ℝ) < 1 := (div_lt_one hQpos).mpr (by exact_mod_cast hr)
  have hfract : Int.fract ((r : ℝ) / (Q : ℝ)) = (r : ℝ) / (Q : ℝ) :=
    Int.fract_eq_self.mpr ⟨hnn, hlt1⟩
  rw [distToInt, abs_sub_round_eq_min, hfract]
  have hsub : 1 - (r : ℝ) / (Q : ℝ) = ((Q - r : ℕ) : ℝ) / (Q : ℝ) := by
    rw [Nat.cast_sub hr.le, sub_div, div_self hQpos.ne']
  rw [hsub]
  by_cases hle : r ≤ Q - r
  · rw [min_eq_left hle, min_eq_left]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hQpos.le
  · have hlt : Q - r ≤ r := by omega
    rw [min_eq_right hlt, min_eq_right]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hlt) hQpos.le

private lemma harmonic_Icc_le_log_add_one (n : ℕ) (hn : 1 ≤ n) :
    ∑ r ∈ Finset.Icc 1 n, (1 / (r : ℝ)) ≤ Real.log (n : ℝ) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit :
        ∑ r ∈ Finset.Icc 1 (m + 2), (1 / (r : ℝ)) =
          (∑ r ∈ Finset.Icc 1 (m + 1), (1 / (r : ℝ))) + 1 / ((m + 2 : ℕ) : ℝ) := by
      rw [show Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), add_comm]
    rw [hsplit]
    have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hm2pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hlog : Real.log (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ≤
        ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hm1pos hm2pos)
    rw [Real.log_div hm1pos.ne' hm2pos.ne'] at hlog
    have hrat : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 = -(1 / ((m + 2 : ℕ) : ℝ)) := by
      push_cast
      field_simp [hm2pos.ne']
      ring
    have hm2eq : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by norm_cast
    rw [hm2eq]
    linarith

private lemma harmonic_Ico_le_log_add_one (Q : ℕ) (hQ : 1 ≤ Q) :
    ∑ r ∈ Finset.Ico 1 Q, (1 / (r : ℝ)) ≤ Real.log (Q : ℝ) + 1 := by
  by_cases hQ1 : Q = 1
  · subst hQ1
    simp
  · have hQ2 : 2 ≤ Q := by omega
    have hIco : Finset.Ico 1 Q = Finset.Icc 1 (Q - 1) := by
      ext r
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [hIco]
    have h1 := harmonic_Icc_le_log_add_one (Q - 1) (by omega)
    have hlog : Real.log ((Q - 1 : ℕ) : ℝ) ≤ Real.log (Q : ℝ) := by
      refine Real.log_le_log (by exact_mod_cast (show 0 < Q - 1 by omega)) ?_
      exact_mod_cast Nat.sub_le Q 1
    linarith

private lemma sum_linearExpBound_complete_residue (Z Q : ℕ) (hQ : 1 ≤ Q) :
    ∑ r ∈ Finset.range Q, linearExpBound Z ((r : ℝ) / (Q : ℝ)) ≤
      (Z : ℝ) + (Q : ℝ) * (Real.log (Q : ℝ) + 1) := by
  have hsplit :
      ∑ r ∈ Finset.range Q, linearExpBound Z ((r : ℝ) / (Q : ℝ)) =
        linearExpBound Z 0 + ∑ r ∈ Finset.Ico 1 Q, linearExpBound Z ((r : ℝ) / (Q : ℝ)) := by
    have hrange : Finset.range Q = insert 0 (Finset.Ico 1 Q) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp
  rw [hsplit]
  have h0 : linearExpBound Z 0 = (Z : ℝ) := by
    simp [linearExpBound, distToInt_zero]
  rw [h0]
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have htail :
      ∑ r ∈ Finset.Ico 1 Q, linearExpBound Z ((r : ℝ) / (Q : ℝ)) ≤
        (Q : ℝ) * ∑ r ∈ Finset.Ico 1 Q, (1 / (r : ℝ)) := by
    have hpt : ∀ r ∈ Finset.Ico 1 Q,
        linearExpBound Z ((r : ℝ) / (Q : ℝ)) ≤
          ((Q : ℝ) / 2) * (1 / (r : ℝ) + 1 / ((Q - r : ℕ) : ℝ)) := by
      intro r hr
      simp only [Finset.mem_Ico] at hr
      have hd : distToInt ((r : ℝ) / (Q : ℝ)) = ((min r (Q - r) : ℕ) : ℝ) / (Q : ℝ) :=
        distToInt_div_nat hr.2
      have hmin_pos : 0 < min r (Q - r) := by omega
      have hd_pos : 0 < distToInt ((r : ℝ) / (Q : ℝ)) := by
        rw [hd]
        positivity
      have hle : linearExpBound Z ((r : ℝ) / (Q : ℝ)) ≤
          1 / (2 * distToInt ((r : ℝ) / (Q : ℝ))) := by
        simp only [linearExpBound, hd_pos.ne', ↓reduceIte]
        exact min_le_right _ _
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      have hQrpos : (0 : ℝ) < ((Q - r : ℕ) : ℝ) := by exact_mod_cast (show 0 < Q - r by omega)
      have hinv : 1 / ((min r (Q - r) : ℕ) : ℝ) ≤ 1 / (r : ℝ) + 1 / ((Q - r : ℕ) : ℝ) := by
        by_cases hcmp : r ≤ Q - r
        · rw [min_eq_left hcmp]
          linarith [one_div_pos.mpr hQrpos]
        · rw [min_eq_right (by omega : Q - r ≤ r)]
          linarith [one_div_pos.mpr hrpos]
      have hsimp :
          1 / (2 * (((min r (Q - r) : ℕ) : ℝ) / (Q : ℝ))) =
            ((Q : ℝ) / 2) * (1 / ((min r (Q - r) : ℕ) : ℝ)) := by
        have hmp : ((min r (Q - r) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hmin_pos.ne'
        field_simp [hQpos.ne', hmp]
      rw [hd, hsimp] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
    have hrev :
        ∑ r ∈ Finset.Ico 1 Q, (1 / ((Q - r : ℕ) : ℝ)) =
          ∑ r ∈ Finset.Ico 1 Q, (1 / (r : ℝ)) := by
      refine Finset.sum_nbij (fun r => Q - r) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro r hr
        simp only [Finset.mem_Ico] at hr ⊢
        omega
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [Finset.mem_coe, Finset.mem_Ico] at hr₁ hr₂
        dsimp only at heq
        omega
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_Ico] at hr
        refine ⟨Q - r, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_Ico]
          omega
        · dsimp only
          omega
    calc
      ∑ r ∈ Finset.Ico 1 Q, linearExpBound Z ((r : ℝ) / (Q : ℝ))
        ≤ ∑ r ∈ Finset.Ico 1 Q, ((Q : ℝ) / 2) * (1 / (r : ℝ) + 1 / ((Q - r : ℕ) : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = ((Q : ℝ) / 2) * (∑ r ∈ Finset.Ico 1 Q, (1 / (r : ℝ)) +
            ∑ r ∈ Finset.Ico 1 Q, (1 / ((Q - r : ℕ) : ℝ))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = (Q : ℝ) * ∑ r ∈ Finset.Ico 1 Q, (1 / (r : ℝ)) := by
          rw [hrev]
          ring
  have hharm := harmonic_Ico_le_log_add_one Q hQ
  have hmul : (Q : ℝ) * ∑ r ∈ Finset.Ico 1 Q, (1 / (r : ℝ)) ≤
      (Q : ℝ) * (Real.log (Q : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hharm hQpos.le
  linarith

/-- **Exact-rational reciprocal-distance sum bound**: for `1 ≤ Z`, `1 ≤ Q`, and
`gcd(|A|, Q) = 1`, summing `linearExpBound Z (m * A / Q)` over `1 ≤ m ≤ H` is bounded by
`(H / Q + 1) * (Z + Q * (log Q + 1))`. -/
theorem sum_min_inv_dist_exact_rat (H Z : ℕ) (_hZ : 1 ≤ Z) (A : ℤ) (Q : ℕ) (hQ : 1 ≤ Q)
    (hcop : Nat.Coprime A.natAbs Q) :
    ∑ m ∈ Finset.Icc 1 H, linearExpBound Z ((m : ℝ) * (A : ℝ) / (Q : ℝ)) ≤
      ((H / Q + 1 : ℕ) : ℝ) * ((Z : ℝ) + (Q : ℝ) * (Real.log (Q : ℝ) + 1)) := by
  set B : ℕ := H / Q + 1
  have hHlt : H < B * Q := by
    have h1 : Q * (H / Q) + H % Q = H := Nat.div_add_mod H Q
    have h2 : H % Q < Q := Nat.mod_lt H (by omega)
    have h3 : B * Q = Q * (H / Q) + Q := by
      simp only [B]
      ring
    omega
  have hsub : Finset.Icc 1 H ⊆ Finset.range (B * Q) := by
    intro m hm
    simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢
    omega
  have hle_ext :
      ∑ m ∈ Finset.Icc 1 H, linearExpBound Z ((m : ℝ) * (A : ℝ) / (Q : ℝ)) ≤
        ∑ m ∈ Finset.range (B * Q), linearExpBound Z ((m : ℝ) * (A : ℝ) / (Q : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => linearExpBound_nonneg _ _)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hblocks :
      ∑ m ∈ Finset.range (B * Q), linearExpBound Z ((m : ℝ) * (A : ℝ) / (Q : ℝ)) =
        (B : ℝ) * ∑ r ∈ Finset.range Q, linearExpBound Z ((r : ℝ) * (A : ℝ) / (Q : ℝ)) := by
    have hbij :
        ∑ m ∈ Finset.range (B * Q), linearExpBound Z ((m : ℝ) * (A : ℝ) / (Q : ℝ)) =
          ∑ p ∈ Finset.range B ×ˢ Finset.range Q,
            linearExpBound Z (((p.1 * Q + p.2 : ℕ) : ℝ) * (A : ℝ) / (Q : ℝ)) := by
      symm
      refine Finset.sum_nbij (fun p => p.1 * Q + p.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
        calc
          p.1 * Q + p.2 < p.1 * Q + Q := by omega
          _ = (p.1 + 1) * Q := by ring
          _ ≤ B * Q := Nat.mul_le_mul_right Q (by omega)
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
        dsimp only at heq
        have heq' : Q * p₁.1 + p₁.2 = Q * p₂.1 + p₂.2 := by linarith
        have hq : p₁.1 = p₂.1 := by
          have h1 := congrArg (· / Q) heq'
          simp only [Nat.mul_add_div (by omega : 0 < Q),
            Nat.div_eq_of_lt hp₁.2, Nat.div_eq_of_lt hp₂.2, add_zero] at h1
          exact h1
        have hr : p₁.2 = p₂.2 := by
          have h2 := congrArg (· % Q) heq'
          simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hp₁.2, Nat.mod_eq_of_lt hp₂.2] at h2
          exact h2
        exact Prod.ext hq hr
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_range] at hm
        refine ⟨(m / Q, m % Q), ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
          exact ⟨(Nat.div_lt_iff_lt_mul (by omega)).mpr hm, Nat.mod_lt m (by omega)⟩
        · dsimp only
          rw [mul_comm, Nat.div_add_mod]
    rw [hbij, Finset.sum_product]
    have hper : ∀ j r : ℕ,
        linearExpBound Z (((j * Q + r : ℕ) : ℝ) * (A : ℝ) / (Q : ℝ)) =
          linearExpBound Z ((r : ℝ) * (A : ℝ) / (Q : ℝ)) := by
      intro j r
      have harg :
          (((j * Q + r : ℕ) : ℝ) * (A : ℝ) / (Q : ℝ)) =
            (r : ℝ) * (A : ℝ) / (Q : ℝ) + ((j * A : ℤ) : ℝ) := by
        push_cast
        field_simp [hQpos.ne']
        ring
      rw [harg, linearExpBound_add_int]
    simp_rw [hper, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hperm :
      ∑ r ∈ Finset.range Q, linearExpBound Z ((r : ℝ) * (A : ℝ) / (Q : ℝ)) =
        ∑ r ∈ Finset.range Q, linearExpBound Z ((r : ℝ) / (Q : ℝ)) := by
    have habs : ∀ r : ℕ,
        linearExpBound Z ((r : ℝ) * (A : ℝ) / (Q : ℝ)) =
          linearExpBound Z (((r * A.natAbs % Q : ℕ) : ℝ) / (Q : ℝ)) := by
      intro r
      have hsign : linearExpBound Z ((r : ℝ) * (A : ℝ) / (Q : ℝ)) =
          linearExpBound Z (((r * A.natAbs : ℕ) : ℝ) / (Q : ℝ)) := by
        rcases Int.natAbs_eq A with hA | hA
        · conv_lhs => rw [hA]
          rw [Int.cast_natCast, Nat.cast_mul]
        · conv_lhs => rw [hA]
          have hneg : (r : ℝ) * ((-(A.natAbs : ℤ) : ℤ) : ℝ) / (Q : ℝ) =
              -(((r * A.natAbs : ℕ) : ℝ) / (Q : ℝ)) := by
            rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul]
            ring
          rw [hneg, linearExpBound_neg]
      rw [hsign]
      have hmod :
          (((r * A.natAbs : ℕ) : ℝ) / (Q : ℝ)) =
            (((r * A.natAbs % Q : ℕ) : ℝ) / (Q : ℝ)) + (((r * A.natAbs / Q : ℕ) : ℤ) : ℝ) := by
        have hdm : Q * (r * A.natAbs / Q) + r * A.natAbs % Q = r * A.natAbs :=
          Nat.div_add_mod (r * A.natAbs) Q
        have hdmR : (Q : ℝ) * ((r * A.natAbs / Q : ℕ) : ℝ) + ((r * A.natAbs % Q : ℕ) : ℝ) =
            ((r * A.natAbs : ℕ) : ℝ) := by
          exact_mod_cast hdm
        rw [Int.cast_natCast, ← hdmR]
        field_simp [hQpos.ne']
        ring
      rw [hmod, linearExpBound_add_int]
    simp_rw [habs]
    have hinj : Set.InjOn (fun r => r * A.natAbs % Q) (Finset.range Q : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
      have hmodEq : r₁ * A.natAbs ≡ r₂ * A.natAbs [MOD Q] := heq
      have hcancel : r₁ ≡ r₂ [MOD Q] := Nat.ModEq.cancel_right_of_coprime hcop.symm hmodEq
      rw [Nat.ModEq, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hcancel
      exact hcancel
    have hmaps : Set.MapsTo (fun r => r * A.natAbs % Q)
        (Finset.range Q : Set ℕ) (Finset.range Q : Set ℕ) := fun r _ =>
      Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
    have hbij := Finset.surjOn_of_injOn_of_card_le (fun r => r * A.natAbs % Q)
      (fun r hr => hmaps hr) hinj le_rfl
    exact Finset.sum_nbij (fun r => r * A.natAbs % Q)
      (fun r hr => Finset.mem_coe.mp (hmaps (Finset.mem_coe.mpr hr))) hinj hbij
      (fun _ _ => rfl)
  rw [hblocks, hperm] at hle_ext
  exact hle_ext.trans (mul_le_mul_of_nonneg_left
    (sum_linearExpBound_complete_residue Z Q hQ) (Nat.cast_nonneg B))

/-! ### Exact-rational Weyl inequality (Vaughan Lemma 2.4) -/

private lemma log_add_one_le_const_mul_rpow {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x + 1 ≤ (1 / δ + 1) * x ^ δ := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hxpow_ge1 : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  have hlog_le : Real.log (x ^ δ) ≤ x ^ δ - 1 :=
    Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hxpow_ge1)
  rw [Real.log_rpow hxpos] at hlog_le
  have h1 : Real.log x ≤ (1 / δ) * x ^ δ := by
    have : δ * Real.log x ≤ x ^ δ := by linarith
    have hmul := mul_le_mul_of_nonneg_left this (one_div_nonneg.mpr hδ.le)
    rwa [← mul_assoc, one_div_mul_cancel hδ.ne', one_mul] at hmul
  linarith

private lemma d_le_two_pow_pred (d : ℕ) (hd : 2 ≤ d) : d ≤ 2 ^ (d - 1) := by
  have h := nat_add_one_le_two_pow (d - 1)
  omega

/-- Explicit Weyl-inequality constant `C(d, ε)` from Vaughan Lemma 2.4. -/
@[expose] noncomputable def weylConst (d : ℕ) (ε : ℝ) : ℝ :=
  let k : ℕ := d - 1
  let K : ℕ := 2 ^ k
  let ε₁ : ℝ := ((K : ℝ) * ε) / (2 * (k : ℝ))
  let ε₂ : ℝ := ((K : ℝ) * ε) / (2 * (d : ℝ))
  let C_div : ℝ := prodTupleBoundConst k ε₁
  let C_log : ℝ := 1 / ε₂ + 1
  let C₁ : ℝ := (4 : ℝ) ^ (K - 1) * (1 + 2 * C_div * C_log)
  C₁ ^ ((1 : ℝ) / (K : ℝ))

/-- The explicit Weyl constant satisfies `1 ≤ weylConst d ε` for `d ≥ 2` and `ε > 0`. -/
theorem one_le_weylConst (d : ℕ) (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    1 ≤ weylConst d ε := by
  unfold weylConst
  dsimp only
  set k : ℕ := d - 1
  set K : ℕ := 2 ^ k
  have hKRpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by positivity)
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hε₂ : 0 < ((K : ℝ) * ε) / (2 * (d : ℝ)) := by positivity
  have hC_div : 1 ≤ prodTupleBoundConst k (((K : ℝ) * ε) / (2 * (k : ℝ))) :=
    one_le_prodTupleBoundConst _ _
  have hC_log : 1 ≤ 1 / (((K : ℝ) * ε) / (2 * (d : ℝ))) + 1 := by
    linarith [one_div_pos.mpr hε₂]
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (K - 1) := one_le_pow₀ (by norm_num)
  have hC₁ : 1 ≤ (4 : ℝ) ^ (K - 1) *
      (1 + 2 * prodTupleBoundConst k (((K : ℝ) * ε) / (2 * (k : ℝ))) *
        (1 / (((K : ℝ) * ε) / (2 * (d : ℝ))) + 1)) := by
    have h2 : (1 : ℝ) ≤ 1 + 2 * prodTupleBoundConst k (((K : ℝ) * ε) / (2 * (k : ℝ))) *
        (1 / (((K : ℝ) * ε) / (2 * (d : ℝ))) + 1) := by nlinarith
    nlinarith
  exact Real.one_le_rpow hC₁ (by positivity)

/-- The explicit Weyl constant is strictly positive for `d ≥ 2` and `ε > 0`. -/
theorem weylConst_pos (d : ℕ) (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    0 < weylConst d ε :=
  lt_of_lt_of_le zero_lt_one (one_le_weylConst d hd hε)

/-- Explicit doubly-exponential upper bound on `weylConst d ε` for `d ≥ 2` and `ε > 0`. -/
theorem weylConst_le_exp_exp (d : ℕ) (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    weylConst d ε ≤
      Real.exp (Real.exp ((d : ℝ) + 8 + 6 * (d : ℝ) ^ 2 / ((2 : ℝ) ^ (d - 1) * ε))) := by
  unfold weylConst
  dsimp only
  set k : ℕ := d - 1
  have hk1 : 1 ≤ k := by omega
  have hk_le_d : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show k ≤ d by omega)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  set K : ℕ := 2 ^ k
  have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Nat.one_le_two_pow (n := k))
  have hKR : (K : ℝ) = (2 : ℝ) ^ (d - 1) := by
    simp only [K, k]
    push_cast
    rfl
  set α : ℝ := (K : ℝ) * ε
  have hα : 0 < α := by positivity
  set ε₁ : ℝ := α / (2 * (k : ℝ))
  have hε₁ : 0 < ε₁ := by positivity
  set ε₂ : ℝ := α / (2 * (d : ℝ))
  have hε₂ : 0 < ε₂ := by positivity
  set C_div : ℝ := prodTupleBoundConst k ε₁
  set C_log : ℝ := 1 / ε₂ + 1
  set C₁ : ℝ := (4 : ℝ) ^ (K - 1) * (1 + 2 * C_div * C_log)
  have hC_div_ge1 : 1 ≤ C_div := one_le_prodTupleBoundConst _ _
  have hC_log_ge1 : 1 ≤ C_log := by
    simp only [C_log]
    linarith [one_div_pos.mpr hε₂]
  have hC₁_ge1 : 1 ≤ C₁ := by
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (K - 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 1 + 2 * C_div * C_log :=
      le_add_of_nonneg_right (by positivity)
    exact one_le_mul_of_one_le_of_one_le h4 h2
  have hC_le_C₁ : C₁ ^ ((1 : ℝ) / (K : ℝ)) ≤ C₁ := by
    conv_rhs => rw [← Real.rpow_one C₁]
    exact Real.rpow_le_rpow_of_exponent_le hC₁_ge1 (div_le_one_of_le₀ hKge1 (by linarith))
  set A : ℝ := (d : ℝ) + 6 + 6 * (d : ℝ) ^ 2 / α
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4pow_le : (4 : ℝ) ^ (K - 1) ≤ Real.exp (Real.exp A) := by
    have h1 : (4 : ℝ) ^ (K - 1) ≤ (4 : ℝ) ^ K :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le K 1)
    have h2 : (4 : ℝ) ^ K ≤ Real.exp (2 * (K : ℝ)) := by
      have h4e : (4 : ℝ) ≤ Real.exp 2 := by
        have hsq := pow_le_pow_left₀ (by norm_num) h2_le_e 2
        rw [← Real.exp_nat_mul] at hsq
        norm_num at hsq
        exact hsq
      calc
        (4 : ℝ) ^ K ≤ (Real.exp 2) ^ K := pow_le_pow_left₀ (by norm_num) h4e K
        _ = Real.exp ((K : ℝ) * 2) := (Real.exp_nat_mul 2 K).symm
        _ = Real.exp (2 * (K : ℝ)) := by ring_nf
    have h3 : 2 * (K : ℝ) ≤ Real.exp A := by
      have hKe : (K : ℝ) ≤ Real.exp (k : ℝ) := by
        calc
          (K : ℝ) = (2 : ℝ) ^ k := by simp only [K]; push_cast; rfl
          _ ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) h2_le_e k
          _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      have h2K : 2 * (K : ℝ) ≤ Real.exp ((k : ℝ) + 1) := by
        calc
          2 * (K : ℝ) ≤ Real.exp 1 * Real.exp (k : ℝ) :=
            mul_le_mul h2_le_e hKe (by positivity) (Real.exp_pos _).le
          _ = Real.exp ((k : ℝ) + 1) := by rw [← Real.exp_add]; ring_nf
      have hk1A : (k : ℝ) + 1 ≤ A := by
        simp only [A]
        have hnn : 0 ≤ 6 * (d : ℝ) ^ 2 / α := by positivity
        linarith
      exact h2K.trans (Real.exp_le_exp.mpr hk1A)
    exact (h1.trans h2).trans (Real.exp_le_exp.mpr h3)
  have hCdiv_le : C_div ≤ Real.exp (Real.exp A) := by
    have h1 := prodTupleBoundConst_le_exp_exp k hε₁
    have h2 : (k : ℝ) + 2 + 3 * (k : ℝ) / ε₁ ≤ A := by
      have heq : 3 * (k : ℝ) / ε₁ = 6 * (k : ℝ) ^ 2 / α := by
        simp only [ε₁]
        field_simp [hα.ne', hkpos.ne']
        ring
      have hk2 : (k : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith
      have hdiv : 6 * (k : ℝ) ^ 2 / α ≤ 6 * (d : ℝ) ^ 2 / α :=
        div_le_div_of_nonneg_right (by linarith) hα.le
      simp only [A]
      rw [heq]
      linarith
    exact h1.trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr h2))
  have h3Clog_le : 3 * C_log ≤ Real.exp (Real.exp A) := by
    have heq : 3 * C_log = 6 * (d : ℝ) / α + 3 := by
      simp only [C_log, ε₂]
      field_simp [hα.ne', hdpos.ne']
      ring
    have hd_le_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hle_A : 3 * C_log ≤ A := by
      rw [heq]
      simp only [A]
      have hdiv : 6 * (d : ℝ) / α ≤ 6 * (d : ℝ) ^ 2 / α :=
        div_le_div_of_nonneg_right (by linarith) hα.le
      linarith
    have hA_exp : A ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
    have hstep : 3 * C_log ≤ Real.exp (3 * C_log) := by linarith [Real.add_one_le_exp (3 * C_log)]
    exact hstep.trans (Real.exp_le_exp.mpr (hle_A.trans hA_exp))
  have hmid : 1 + 2 * C_div * C_log ≤ Real.exp (Real.exp A) * Real.exp (Real.exp A) := by
    have h1 : 1 + 2 * C_div * C_log ≤ C_div * (3 * C_log) := by nlinarith
    exact h1.trans (mul_le_mul hCdiv_le h3Clog_le (by positivity) (Real.exp_pos _).le)
  have hC₁_le : C₁ ≤ Real.exp (Real.exp (A + 2)) := by
    have h3e2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    calc
      C₁ ≤ Real.exp (Real.exp A) * (Real.exp (Real.exp A) * Real.exp (Real.exp A)) :=
          mul_le_mul h4pow_le hmid (by positivity) (Real.exp_pos _).le
      _ = Real.exp (3 * Real.exp A) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (Real.exp 2 * Real.exp A) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h3e2 (Real.exp_pos _).le)
      _ = Real.exp (Real.exp (A + 2)) := by
          rw [← Real.exp_add, add_comm]
  have hA2 : A + 2 = (d : ℝ) + 8 + 6 * (d : ℝ) ^ 2 / ((2 : ℝ) ^ (d - 1) * ε) := by
    simp only [A, α, hKR]
    ring
  rw [← hA2]
  exact hC_le_C₁.trans hC₁_le

/-- **Explicit Weyl's inequality for exact rational leading coefficients (Vaughan Lemma 2.4)**:
same bound as `weyl_inequality_exact_rat`, with explicit constant `weylConst d ε`. -/
theorem weyl_inequality_exact_rat_explicit (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ (Z : ℕ), 1 ≤ Z →
    ∀ (P : Polynomial ℝ), P.natDegree ≤ d →
    ∀ (A : ℤ) (Q : ℕ), 1 ≤ Q → Nat.Coprime A.natAbs Q →
      ((Nat.factorial d : ℝ) * P.coeff d = (A : ℝ) / (Q : ℝ)) →
      ‖∑ n ∈ Finset.range Z, eCircle (P.eval (n : ℝ))‖ ≤
        weylConst d ε * (Z : ℝ) ^ (1 + ε) *
          (1 / (Q : ℝ) + 1 / (Z : ℝ) + (Q : ℝ) / (Z : ℝ) ^ d) ^
            ((1 : ℝ) / (2 : ℝ) ^ (d - 1)) := by
  intro Z hZ P hdeg A Q hQ hcop hlead
  set k : ℕ := d - 1
  have hk1 : 1 ≤ k := by omega
  set K : ℕ := 2 ^ k
  have hKpos : 0 < K := by positivity
  have hKRpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  have hKR : (K : ℝ) = (2 : ℝ) ^ (d - 1) := by
    simp only [K, k]
    push_cast
    rfl
  set ε₁ : ℝ := ((K : ℝ) * ε) / (2 * (k : ℝ))
  have hε₁ : 0 < ε₁ := by
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    positivity
  set ε₂ : ℝ := ((K : ℝ) * ε) / (2 * (d : ℝ))
  have hε₂ : 0 < ε₂ := by
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    positivity
  set C_div : ℝ := prodTupleBoundConst k ε₁
  have hC_div_pos : 0 < C_div := prodTupleBoundConst_pos k ε₁
  have hC_div : ∀ m : ℕ, 1 ≤ m → (prodTupleCount k m : ℝ) ≤ C_div * (m : ℝ) ^ ε₁ := fun _ hm =>
    prodTupleCount_le_prodTupleBoundConst_mul_rpow k hk1 hε₁ hm
  set C_log : ℝ := 1 / ε₂ + 1
  have hC_log_ge1 : 1 ≤ C_log := by
    simp only [C_log]
    linarith [one_div_pos.mpr hε₂]
  set C₁ : ℝ := (4 : ℝ) ^ (K - 1) * (1 + 2 * C_div * C_log)
  have hC₁_ge1 : 1 ≤ C₁ := by
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (K - 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 1 + 2 * C_div * C_log :=
      le_add_of_nonneg_right (by positivity)
    exact one_le_mul_of_one_le_of_one_le h4 h2
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁_ge1
  set C : ℝ := C₁ ^ ((1 : ℝ) / (K : ℝ))
  change ‖∑ n ∈ Finset.range Z, eCircle (P.eval (n : ℝ))‖ ≤
    C * (Z : ℝ) ^ (1 + ε) *
      (1 / (Q : ℝ) + 1 / (Z : ℝ) + (Q : ℝ) / (Z : ℝ) ^ d) ^ ((1 : ℝ) / (2 : ℝ) ^ (d - 1))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hC₁_pos _
  set S : ℂ := ∑ n ∈ Finset.range Z, eCircle (P.eval (n : ℝ))
  set D : ℝ := 1 / (Q : ℝ) + 1 / (Z : ℝ) + (Q : ℝ) / (Z : ℝ) ^ d
  have hZpos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have hZge1 : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hQge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hDpos : 0 < D := by positivity
  suffices hpow : ‖S‖ ^ K ≤ C₁ * (Z : ℝ) ^ ((K : ℝ) + (K : ℝ) * ε) * D by
    set RHS : ℝ := C * (Z : ℝ) ^ (1 + ε) * D ^ ((1 : ℝ) / (K : ℝ))
    have hRHS_nn : 0 ≤ RHS := by positivity
    have hRHS_pow : RHS ^ K = C₁ * (Z : ℝ) ^ ((K : ℝ) + (K : ℝ) * ε) * D := by
      simp only [RHS, mul_pow, C]
      rw [← Real.rpow_natCast (C₁ ^ _), ← Real.rpow_mul hC₁_pos.le,
        one_div_mul_cancel hKRpos.ne', Real.rpow_one]
      rw [← Real.rpow_natCast ((Z : ℝ) ^ _), ← Real.rpow_mul hZpos.le]
      rw [← Real.rpow_natCast (D ^ _), ← Real.rpow_mul hDpos.le,
        one_div_mul_cancel hKRpos.ne', Real.rpow_one]
      congr 2
      congr 1
      ring
    have hle_pow : ‖S‖ ^ K ≤ RHS ^ K := hpow.trans_eq hRHS_pow.symm
    have hle := le_of_pow_le_pow_left₀ hKpos.ne' hRHS_nn hle_pow
    simpa only [RHS, hKR] using hle
  by_cases hQlarge : (Z : ℝ) ^ d ≤ (Q : ℝ)
  · have hD_ge1 : 1 ≤ D := by
      have hratio : 1 ≤ (Q : ℝ) / (Z : ℝ) ^ d := (one_le_div (pow_pos hZpos d)).mpr hQlarge
      have h1 : 0 ≤ 1 / (Q : ℝ) := by positivity
      have h2 : 0 ≤ 1 / (Z : ℝ) := by positivity
      dsimp only [D]
      linarith only [hratio, h1, h2]
    have hStriv : ‖S‖ ≤ (Z : ℝ) := by
      calc
        ‖S‖ ≤ ∑ n ∈ Finset.range Z, ‖eCircle (P.eval (n : ℝ))‖ := norm_sum_le _ _
        _ = (Z : ℝ) := by simp [norm_eCircle]
    have hZpow : (Z : ℝ) ^ K ≤ (Z : ℝ) ^ ((K : ℝ) + (K : ℝ) * ε) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hZge1 (by linarith only [mul_pos hKRpos hε])
    calc
      ‖S‖ ^ K ≤ (Z : ℝ) ^ K := pow_le_pow_left₀ (norm_nonneg _) hStriv K
      _ ≤ (Z : ℝ) ^ ((K : ℝ) + (K : ℝ) * ε) := hZpow
      _ ≤ C₁ * (Z : ℝ) ^ ((K : ℝ) + (K : ℝ) * ε) * D := by
        have hposZ : 0 ≤ (Z : ℝ) ^ ((K : ℝ) + (K : ℝ) * ε) := Real.rpow_nonneg hZpos.le _
        have h1 : 1 * (Z : ℝ) ^ ((K : ℝ) + (K : ℝ) * ε) ≤
            C₁ * (Z : ℝ) ^ ((K : ℝ) + (K : ℝ) * ε) :=
          mul_le_mul_of_nonneg_right hC₁_ge1 hposZ
        have h2 : C₁ * (Z : ℝ) ^ ((K : ℝ) + (K : ℝ) * ε) * 1 ≤
            C₁ * (Z : ℝ) ^ ((K : ℝ) + (K : ℝ) * ε) * D :=
          mul_le_mul_of_nonneg_left hD_ge1 (mul_nonneg hC₁_pos.le hposZ)
        linarith only [h1, h2]
  · push Not at hQlarge
    have hweyl := weyl_differencing_iter d hd P hdeg Z
    set box := Fintype.piFinset (fun _ : Fin k => Finset.Ico 1 Z)
    set R : ℝ := ∑ h ∈ box,
      ‖∑ n ∈ Finset.range (Z - ∑ i, h i),
        eCircle ((Nat.factorial d : ℝ) * P.coeff d * (∏ i, (h i : ℝ)) * (n : ℝ))‖
    have hR_le_lin :
        R ≤ ∑ h ∈ box, linearExpBound Z (((∏ i, h i : ℕ) : ℝ) * (A : ℝ) / (Q : ℝ)) := by
      refine Finset.sum_le_sum fun h _ => ?_
      have harg :
          (Nat.factorial d : ℝ) * P.coeff d * (∏ i, (h i : ℝ)) =
            ((∏ i, h i : ℕ) : ℝ) * (A : ℝ) / (Q : ℝ) := by
        rw [hlead]
        push_cast
        ring
      have hlin := linear_expSum_bound
        (((∏ i, h i : ℕ) : ℝ) * (A : ℝ) / (Q : ℝ)) (Z - ∑ i, h i)
      simp_rw [harg]
      exact hlin.trans (linearExpBound_mono (Nat.sub_le Z _) _)
    have hR_group :
        ∑ h ∈ box, linearExpBound Z (((∏ i, h i : ℕ) : ℝ) * (A : ℝ) / (Q : ℝ)) ≤
          ∑ m ∈ Finset.Icc 1 (Z ^ k),
            (prodTupleCount k m : ℝ) * linearExpBound Z ((m : ℝ) * (A : ℝ) / (Q : ℝ)) := by
      have hmaps : ∀ h ∈ box, ∏ i, h i ∈ Finset.Icc 1 (Z ^ k) := by
        intro h hh
        simp only [box, Fintype.mem_piFinset, Finset.mem_Ico] at hh
        simp only [Finset.mem_Icc]
        refine ⟨?_, ?_⟩
        · have : 1 = ∏ _i : Fin k, (1 : ℕ) := by simp
          rw [this]
          exact Finset.prod_le_prod fun i _ => (hh i).1
        · calc
            ∏ i : Fin k, h i ≤ ∏ _i : Fin k, Z :=
              Finset.prod_le_prod fun i _ => (hh i).2.le
            _ = Z ^ k := by simp
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum fun m hm => ?_
      have hcongr :
          ∑ h ∈ box.filter (fun h => ∏ i, h i = m),
              linearExpBound Z (((∏ i, h i : ℕ) : ℝ) * (A : ℝ) / (Q : ℝ)) =
            ((box.filter (fun h => ∏ i, h i = m)).card : ℝ) *
              linearExpBound Z ((m : ℝ) * (A : ℝ) / (Q : ℝ)) := by
        calc
          ∑ h ∈ box.filter (fun h => ∏ i, h i = m),
              linearExpBound Z (((∏ i, h i : ℕ) : ℝ) * (A : ℝ) / (Q : ℝ))
            = ∑ _h ∈ box.filter (fun h => ∏ i, h i = m),
                linearExpBound Z ((m : ℝ) * (A : ℝ) / (Q : ℝ)) := by
              refine Finset.sum_congr rfl fun h hh => ?_
              rw [(Finset.mem_filter.mp hh).2]
          _ = ((box.filter (fun h => ∏ i, h i = m)).card : ℝ) *
                linearExpBound Z ((m : ℝ) * (A : ℝ) / (Q : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]
      refine mul_le_mul_of_nonneg_right ?_ (linearExpBound_nonneg _ _)
      have hsub : box.filter (fun h => ∏ i, h i = m) ⊆ prodTuples k m := by
        intro h hh
        have hh' := Finset.mem_filter.mp hh
        have hbox' := Fintype.mem_piFinset.mp hh'.1
        exact mem_prodTuples_of_prod_eq (Finset.mem_Icc.mp hm).1
          (fun i => (Finset.mem_Ico.mp (hbox' i)).1) hh'.2
      exact_mod_cast Finset.card_le_card hsub
    have hZhalf1 : ((Z ^ k : ℕ) : ℝ) ^ ε₁ = (Z : ℝ) ^ ((K : ℝ) * ε / 2) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hZpos.le]
      congr 1
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      simp only [ε₁]
      field_simp [hkpos.ne']
    have hR_div :
        ∑ m ∈ Finset.Icc 1 (Z ^ k),
            (prodTupleCount k m : ℝ) * linearExpBound Z ((m : ℝ) * (A : ℝ) / (Q : ℝ)) ≤
          C_div * (Z : ℝ) ^ ((K : ℝ) * ε / 2) *
            ∑ m ∈ Finset.Icc 1 (Z ^ k), linearExpBound Z ((m : ℝ) * (A : ℝ) / (Q : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have hm' := Finset.mem_Icc.mp hm
      have hbound := hC_div m hm'.1
      have hmrpow : (m : ℝ) ^ ε₁ ≤ (Z : ℝ) ^ ((K : ℝ) * ε / 2) := by
        rw [← hZhalf1]
        exact Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hm'.2) hε₁.le
      have hcoef : (prodTupleCount k m : ℝ) ≤ C_div * (Z : ℝ) ^ ((K : ℝ) * ε / 2) :=
        hbound.trans (mul_le_mul_of_nonneg_left hmrpow hC_div_pos.le)
      exact mul_le_mul_of_nonneg_right hcoef (linearExpBound_nonneg _ _)
    have hrat_sum := sum_min_inv_dist_exact_rat (Z ^ k) Z hZ A Q hQ hcop
    have hlogQ : Real.log (Q : ℝ) + 1 ≤ C_log * (Z : ℝ) ^ ((K : ℝ) * ε / 2) := by
      have h1 := log_add_one_le_const_mul_rpow hε₂ hQge1
      have h2 : (Q : ℝ) ^ ε₂ ≤ ((Z : ℝ) ^ d) ^ ε₂ :=
        Real.rpow_le_rpow hQpos.le hQlarge.le hε₂.le
      have h3 : ((Z : ℝ) ^ d) ^ ε₂ = (Z : ℝ) ^ ((K : ℝ) * ε / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hZpos.le]
        congr 1
        have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
        simp only [ε₂]
        field_simp [hdpos.ne']
      rw [h3] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
    have hZhalf_ge1 : 1 ≤ (Z : ℝ) ^ ((K : ℝ) * ε / 2) :=
      Real.one_le_rpow hZge1 (by positivity)
    have hZQ_factor :
        (Z : ℝ) + (Q : ℝ) * (Real.log (Q : ℝ) + 1) ≤
          C_log * (Z : ℝ) ^ ((K : ℝ) * ε / 2) * ((Z : ℝ) + (Q : ℝ)) := by
      have hClogZ : 1 ≤ C_log * (Z : ℝ) ^ ((K : ℝ) * ε / 2) :=
        one_le_mul_of_one_le_of_one_le hC_log_ge1 hZhalf_ge1
      have hA : (Z : ℝ) ≤ C_log * (Z : ℝ) ^ ((K : ℝ) * ε / 2) * (Z : ℝ) :=
        le_mul_of_one_le_left hZpos.le hClogZ
      have hB : (Q : ℝ) * (Real.log (Q : ℝ) + 1) ≤
          (Q : ℝ) * (C_log * (Z : ℝ) ^ ((K : ℝ) * ε / 2)) :=
        mul_le_mul_of_nonneg_left hlogQ hQpos.le
      linarith only [hA, hB]
    have hdiv_le : ((Z ^ k / Q + 1 : ℕ) : ℝ) ≤ (Z : ℝ) ^ k / (Q : ℝ) + 1 := by
      push_cast
      have hq : ((Z ^ k / Q : ℕ) : ℝ) ≤ (Z : ℝ) ^ k / (Q : ℝ) := by
        rw [le_div_iff₀ hQpos]
        have : (Z ^ k / Q) * Q ≤ Z ^ k := Nat.div_mul_le_self (Z ^ k) Q
        exact_mod_cast this
      linarith only [hq]
    have hprod_D : ((Z : ℝ) ^ k / (Q : ℝ) + 1) * ((Z : ℝ) + (Q : ℝ)) ≤ 2 * (Z : ℝ) ^ d * D := by
      have hZk1 : (Z : ℝ) ^ k * (Z : ℝ) = (Z : ℝ) ^ d := by
        rw [← pow_succ]
        congr 1
        omega
      have hZle : (Z : ℝ) ≤ (Z : ℝ) ^ k := by
        conv_lhs => rw [← pow_one (Z : ℝ)]
        exact pow_le_pow_right₀ hZge1 hk1
      have hZk_eq : (Z : ℝ) ^ k = (Z : ℝ) ^ d * (1 / (Z : ℝ)) := by
        rw [← hZk1]
        field_simp [hZpos.ne']
      have hZdp : (Z : ℝ) ^ d ≠ 0 := (pow_pos hZpos d).ne'
      have hexp1 :
          ((Z : ℝ) ^ k / (Q : ℝ) + 1) * ((Z : ℝ) + (Q : ℝ)) =
            (Z : ℝ) ^ d / (Q : ℝ) + (Z : ℝ) ^ k + (Z : ℝ) + (Q : ℝ) := by
        have h1 : (Z : ℝ) ^ k / (Q : ℝ) * (Z : ℝ) = (Z : ℝ) ^ d / (Q : ℝ) := by
          rw [div_mul_eq_mul_div, hZk1]
        have h2 : (Z : ℝ) ^ k / (Q : ℝ) * (Q : ℝ) = (Z : ℝ) ^ k :=
          div_mul_cancel₀ _ hQpos.ne'
        linarith only [h1, h2]
      have hexp2 :
          (Z : ℝ) ^ d * D = (Z : ℝ) ^ d / (Q : ℝ) + (Z : ℝ) ^ k + (Q : ℝ) := by
        simp only [D]
        rw [mul_add, mul_add, mul_one_div, ← hZk_eq, mul_div_cancel₀ _ hZdp]
      have hnn1 : 0 ≤ (Z : ℝ) ^ d / (Q : ℝ) := by positivity
      linarith only [hexp1, hexp2, hZle, hnn1, hQpos]
    have hR_bound :
        R ≤ 2 * C_div * C_log * (Z : ℝ) ^ ((K : ℝ) * ε) * ((Z : ℝ) ^ d * D) := by
      have hcomb_rpow :
          (Z : ℝ) ^ ((K : ℝ) * ε / 2) * (Z : ℝ) ^ ((K : ℝ) * ε / 2) = (Z : ℝ) ^ ((K : ℝ) * ε) := by
        rw [← Real.rpow_add hZpos]
        congr 1
        ring
      have hrat_bound :
          ∑ m ∈ Finset.Icc 1 (Z ^ k), linearExpBound Z ((m : ℝ) * (A : ℝ) / (Q : ℝ)) ≤
            C_log * (Z : ℝ) ^ ((K : ℝ) * ε / 2) * (2 * (Z : ℝ) ^ d * D) := by
        calc
          ∑ m ∈ Finset.Icc 1 (Z ^ k), linearExpBound Z ((m : ℝ) * (A : ℝ) / (Q : ℝ))
            ≤ ((Z ^ k / Q + 1 : ℕ) : ℝ) * ((Z : ℝ) + (Q : ℝ) * (Real.log (Q : ℝ) + 1)) := hrat_sum
          _ ≤ ((Z : ℝ) ^ k / (Q : ℝ) + 1) *
                (C_log * (Z : ℝ) ^ ((K : ℝ) * ε / 2) * ((Z : ℝ) + (Q : ℝ))) :=
              mul_le_mul hdiv_le hZQ_factor (by positivity) (by positivity)
          _ = C_log * (Z : ℝ) ^ ((K : ℝ) * ε / 2) *
                (((Z : ℝ) ^ k / (Q : ℝ) + 1) * ((Z : ℝ) + (Q : ℝ))) := by ring
          _ ≤ C_log * (Z : ℝ) ^ ((K : ℝ) * ε / 2) * (2 * (Z : ℝ) ^ d * D) :=
              mul_le_mul_of_nonneg_left hprod_D (by positivity)
      calc
        R ≤ C_div * (Z : ℝ) ^ ((K : ℝ) * ε / 2) *
              ∑ m ∈ Finset.Icc 1 (Z ^ k), linearExpBound Z ((m : ℝ) * (A : ℝ) / (Q : ℝ)) :=
            hR_le_lin.trans (hR_group.trans hR_div)
        _ ≤ C_div * (Z : ℝ) ^ ((K : ℝ) * ε / 2) *
              (C_log * (Z : ℝ) ^ ((K : ℝ) * ε / 2) * (2 * (Z : ℝ) ^ d * D)) :=
            mul_le_mul_of_nonneg_left hrat_bound (by positivity)
        _ = 2 * C_div * C_log *
              ((Z : ℝ) ^ ((K : ℝ) * ε / 2) * (Z : ℝ) ^ ((K : ℝ) * ε / 2)) *
              ((Z : ℝ) ^ d * D) := by ring
        _ = 2 * C_div * C_log * (Z : ℝ) ^ ((K : ℝ) * ε) * ((Z : ℝ) ^ d * D) := by
            rw [hcomb_rpow]
    have hZK_rpow : (Z : ℝ) ^ K * (Z : ℝ) ^ ((K : ℝ) * ε) =
        (Z : ℝ) ^ ((K : ℝ) + (K : ℝ) * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hZpos]
    have hterm1 : (Z : ℝ) ^ (K - 1) ≤ (Z : ℝ) ^ ((K : ℝ) + (K : ℝ) * ε) * D := by
      have h1 : (Z : ℝ) ^ (K - 1) = (Z : ℝ) ^ K * (1 / (Z : ℝ)) := by
        have hK1 : K - 1 + 1 = K := by omega
        conv_rhs => rw [← hK1, pow_succ]
        field_simp [hZpos.ne']
      have h2 : 1 / (Z : ℝ) ≤ D := by
        have ha : 0 ≤ 1 / (Q : ℝ) := by positivity
        have hb : 0 ≤ (Q : ℝ) / (Z : ℝ) ^ d := by positivity
        dsimp only [D]
        linarith only [ha, hb]
      have h3 : (Z : ℝ) ^ K ≤ (Z : ℝ) ^ ((K : ℝ) + (K : ℝ) * ε) := by
        rw [← hZK_rpow]
        have hge : 1 ≤ (Z : ℝ) ^ ((K : ℝ) * ε) := Real.one_le_rpow hZge1 (by positivity)
        exact le_mul_of_one_le_right (pow_nonneg hZpos.le K) hge
      calc
        (Z : ℝ) ^ (K - 1) = (Z : ℝ) ^ K * (1 / (Z : ℝ)) := h1
        _ ≤ (Z : ℝ) ^ ((K : ℝ) + (K : ℝ) * ε) * D :=
            mul_le_mul h3 h2 (by positivity) (Real.rpow_nonneg hZpos.le _)
    have hterm2 :
        (Z : ℝ) ^ (K - d) * R ≤
          2 * C_div * C_log * (Z : ℝ) ^ ((K : ℝ) + (K : ℝ) * ε) * D := by
      have hdK : d ≤ K := d_le_two_pow_pred d hd
      have hKd : (Z : ℝ) ^ (K - d) * (Z : ℝ) ^ d = (Z : ℝ) ^ K := by
        rw [← pow_add, Nat.sub_add_cancel hdK]
      calc
        (Z : ℝ) ^ (K - d) * R
          ≤ (Z : ℝ) ^ (K - d) *
              (2 * C_div * C_log * (Z : ℝ) ^ ((K : ℝ) * ε) * ((Z : ℝ) ^ d * D)) :=
            mul_le_mul_of_nonneg_left hR_bound (pow_nonneg hZpos.le _)
        _ = 2 * C_div * C_log *
              (((Z : ℝ) ^ (K - d) * (Z : ℝ) ^ d) * (Z : ℝ) ^ ((K : ℝ) * ε)) * D := by ring
        _ = 2 * C_div * C_log * (Z : ℝ) ^ ((K : ℝ) + (K : ℝ) * ε) * D := by
            rw [hKd, hZK_rpow]
    calc
      ‖S‖ ^ K
        ≤ (4 : ℝ) ^ (K - 1) * ((Z : ℝ) ^ (K - 1) + (Z : ℝ) ^ (K - d) * R) := hweyl
      _ ≤ (4 : ℝ) ^ (K - 1) *
            ((Z : ℝ) ^ ((K : ℝ) + (K : ℝ) * ε) * D +
              2 * C_div * C_log * (Z : ℝ) ^ ((K : ℝ) + (K : ℝ) * ε) * D) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
      _ = C₁ * (Z : ℝ) ^ ((K : ℝ) + (K : ℝ) * ε) * D := by
          simp only [C₁]
          ring

/-- **Weyl's inequality for exact rational leading coefficients (Vaughan Lemma 2.4)**:
for every `d ≥ 2` and `ε > 0`, there exists `C > 0` such that for every `Z ≥ 1`, every
polynomial `P : Polynomial ℝ` of degree `≤ d`, and every `A : ℤ`, `Q ≥ 1` with `gcd(|A|, Q) = 1`
and `d! * P.coeff d = A / Q`,
`‖∑_{n < Z} e(P(n))‖ ≤ C * Z ^ (1 + ε) * (1 / Q + 1 / Z + Q / Z ^ d) ^ (1 / 2 ^ (d - 1))`. -/
theorem weyl_inequality_exact_rat (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Z : ℕ), 1 ≤ Z →
      ∀ (P : Polynomial ℝ), P.natDegree ≤ d →
      ∀ (A : ℤ) (Q : ℕ), 1 ≤ Q → Nat.Coprime A.natAbs Q →
        ((Nat.factorial d : ℝ) * P.coeff d = (A : ℝ) / (Q : ℝ)) →
        ‖∑ n ∈ Finset.range Z, eCircle (P.eval (n : ℝ))‖ ≤
          C * (Z : ℝ) ^ (1 + ε) *
            (1 / (Q : ℝ) + 1 / (Z : ℝ) + (Q : ℝ) / (Z : ℝ) ^ d) ^
              ((1 : ℝ) / (2 : ℝ) ^ (d - 1)) :=
  ⟨weylConst d ε, weylConst_pos d hd hε, weyl_inequality_exact_rat_explicit d hd ε hε⟩

end PiDisjunctivity.Stoneham
