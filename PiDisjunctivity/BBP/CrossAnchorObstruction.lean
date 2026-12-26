/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.BBP.TwoOrderHeightRigidity

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Cross-anchor shift/order tautology, homogeneous kernel reconstruction, and single-series global
# multi-anchor block-steering obstruction

This module formalizes Research Cycle 8 (testing and closing Priority 3's initial-prefix pinning and
cross-anchor shift-coupling question ahead of the Cycle 9 Strategy Review, with zero
`WeylDifferencing` modules in its `16`-module transitive project import closure):

1. **Combinatorial shift-to-order difference tautology and 1D homogeneous kernel reconstruction
   (`Outcome (c)`):** For any rational prefix sequence `S : ℕ → ℚ` and its accelerated shadow
   operator `seqAccelShadowRat S N k = (16 / 15)^k * ∑_{j=0}^k (-1)^j * C(k, j) * S (N - j)`,
   Pascal's identity implies `seqAccelShadowRat S (N + 1) k - 16 * seqAccelShadowRat S N k =
   15 * (seqAccelShadowRat S (N + 1) (k + 1) - seqAccelShadowRat S (N + 1) k)` for all `N, k : ℕ`
   (`seqAccelShadowRat_succ_sub_sixteen_mul`). At any fixed `N : ℕ`, agreeing on all `N` order
   differences `0 ≤ k < N` is equivalent (`↔`) to differing by a homogeneous geometric multiple
   `S₁ n - S₂ n = 16^n * (S₁ 0 - S₂ 0)` across `0 ≤ n ≤ N`
   (`seqAccelShadowRat_steps_eq_iff_hom_shift`), pinning `S 0 = bbpPartialSumRat 0` together with
   all `N` BBP Pochhammer steps forces `S n = bbpPartialSumRat n` identically for `n ≤ N`
   (`seqPrefix_eq_bbp_of_all_steps_and_init`), and for any fixed-degree rational function
   `M(m) = P(m) / Q(m)` (`Q(m) ≠ 0`), even cofinal step-`0` agreement forces `M = bbpCoeffRat`
   identically (`ratFunc_eq_bbpCoeffRat_of_cofinal_step_zero`).
2. **Common prime-to-`5` prefix denominator envelope `U_N` and PNT-free block modulus bound `B_L`:**
   Defining `stripFiveNat`, `bbpCommonPrimeToFiveLcm N` (`U_N`), and
   `bbpBlockFiveFiveLcm L` (`B_L = lcm_{L ≤ m ≤ 2 L} stripFiveNat (8 m + 5)`), every actual BBP
   accelerated shadow has prime-to-`5` reduced denominator dividing `3^k * U_N`
   (`bbpAccelShadowRat_oddCofactor_dvd_commonLcm`), `B_L ∣ U_N` whenever `2 * L ≤ N`
   (`bbpBlockFiveFiveLcm_dvd_commonLcm`), and an elementary arithmetic-progression partial-fraction
   argument (requiring zero Prime Number Theorem inputs) proves `16^L < 2 * B_L` for all `L : ℕ`
   (`sixteen_pow_lt_two_mul_bbpBlockFiveFiveLcm`) and `145 * 16^L < B_L ∧ 8 * L * 16^L < B_L` for
   all `L ≥ 15` (`bbpBlockFiveFiveLcm_gt_window_scale`).
3. **Single-series global multi-anchor block-steering obstruction (`Outcome (b)`):** Recursively
   steering `M(m) = bbpCoeffRat m + 5 * u_m / stripFiveNat (8 m + 5)` on the pairwise-disjoint
   blocks `[L_r, 2 L_r]` (`2 * L_r < N_r - k_r < N_r < 5 * N_r = L_{r+1}`) constructs **one single
   global computable positive rational coefficient sequence** `globalCrossAnchorCoeff : ℕ → ℚ`
   with convergent sum `globalCrossAnchorReal : ℝ` (`hasSum_globalCrossAnchorCoeff`) satisfying
   `globalCrossAnchorCoeff 0 = bbpCoeffRat 0`, `0 < globalCrossAnchorCoeff m < 14`, strict step-`0`
   positivity, and `globalCrossAnchorCoeff L_r ≥ bbpCoeffRat L_r + 5` (`∀ r ≥ 2`)
   (`globalCrossAnchorCoeff_bounds_and_ne_bbp`), exact BBP four-term Pochhammer step agreement on
   `0 ≤ k < N_r - 2 * L_r` (`globalCrossAnchor_pochhammer_steps_eq`), all-order `mod 5^(2r+1)`
   measurement congruences and identical primary directions `bbpPrimaryDir r`
   (`globalCrossAnchor_shadowMeas_congruence_and_primaryDir`), exact `5^(2r+k)` denominator
   factorization with `D' ∣ 3^k * U_{N_r}` (`globalCrossAnchor_den_decomposition5`), window Fourier
   coherence `‖A_h - 1‖ ≤ 7 * |h| / (4350 * L_r)` (`globalCrossAnchor_windowExpSum_sub_one_le`),
   and simultaneous `(1/16, 15/16)` window avoidance across `0 ≤ i < L_r` at **every** `r ≥ 2` for
   both the rational shadow (`ratHexNearCollisionCount = L_r * (L_r - 1) / 2`, `bbpPrimaryDir r`
   exceptional for `(1/4, 3/4)`, `globalCrossAnchor_shadow_window_avoidance_and_collisions`) and
   the convergent real sum `globalCrossAnchorReal` (`globalCrossAnchorReal_window_not_mem_Ioo`).

`V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain open.
-/

public section

namespace PiDisjunctivity

/-! ## Part 1: Combinatorial shift-to-order tautology and homogeneous kernel reconstruction -/

/-- Inclusive base-`16` scaled prefix `∑_{j=0}^n 16^(n - j) * M(j)` of an arbitrary rational
coefficient sequence `M : ℕ → ℚ`. -/
@[expose] def seqPrefixFromCoeff (M : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1), (16 : ℚ) ^ (n - j) * M j

/-- Order-`k` accelerated `(16 / 15)^k` backward-difference shadow of an arbitrary rational prefix
sequence `S : ℕ → ℚ` at anchor `N`. -/
@[expose] def seqAccelShadowRat (S : ℕ → ℚ) (N k : ℕ) : ℚ :=
  (16 / 15 : ℚ) ^ k *
    ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * S (N - j)

/-- Global base-`16` inhomogeneous shift recurrence for `seqPrefixFromCoeff M`. -/
theorem seqPrefixFromCoeff_succ (M : ℕ → ℚ) (n : ℕ) :
    seqPrefixFromCoeff M (n + 1) = 16 * seqPrefixFromCoeff M n + M (n + 1) := by
  unfold seqPrefixFromCoeff
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.sub_self, pow_zero, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Nat.succ_sub hjn, pow_succ]
  ring

private lemma seqPrefixFromCoeff_bbp_eq (n : ℕ) :
    seqPrefixFromCoeff bbpCoeffRat n = bbpPartialSumRat n := rfl

private lemma seqAccelShadowRat_bbp_eq (N k : ℕ) :
    seqAccelShadowRat bbpPartialSumRat N k = bbpAccelShadowRat N k := rfl

private def seqBackDiff (S : ℕ → ℚ) (N k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * S (N - j)

private lemma seqAccelShadowRat_eq_mul_backDiff (S : ℕ → ℚ) (N k : ℕ) :
    seqAccelShadowRat S N k = (16 / 15 : ℚ) ^ k * seqBackDiff S N k := rfl

private lemma seqBackDiff_sub (S₁ S₂ : ℕ → ℚ) (N k : ℕ) :
    seqBackDiff S₁ N k - seqBackDiff S₂ N k =
      seqBackDiff (fun n => S₁ n - S₂ n) N k := by
  unfold seqBackDiff
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma seqAccelShadowRat_sub_seq (S₁ S₂ : ℕ → ℚ) (N k : ℕ) :
    seqAccelShadowRat S₁ N k - seqAccelShadowRat S₂ N k =
      seqAccelShadowRat (fun n => S₁ n - S₂ n) N k := by
  simp only [seqAccelShadowRat_eq_mul_backDiff, ← mul_sub, seqBackDiff_sub]

private lemma seqBackDiff_succ_succ (S : ℕ → ℚ) (N k : ℕ) :
    seqBackDiff S (N + 1) (k + 1) = seqBackDiff S (N + 1) k - seqBackDiff S N k := by
  unfold seqBackDiff
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
    Nat.succ_sub_succ_eq_sub]
  have hsplit :
      (∑ j ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ (j + 1) * (Nat.choose (k + 1) (j + 1) : ℚ) * S (N - j)) =
      (∑ j ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ (j + 1) * (Nat.choose k (j + 1) : ℚ) * S (N - j)) -
      (∑ j ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * S (N - j)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ (-1 : ℚ)]
    ring
  rw [hsplit]
  have hfirst :
      S (N + 1) +
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℚ) ^ (j + 1) * (Nat.choose k (j + 1) : ℚ) * S (N - j)) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * S (N + 1 - j) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    symm
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub]
    ring
  linarith [hfirst]

/-- **Combinatorial shift-to-order difference tautology:** for every rational prefix sequence
`S : ℕ → ℚ` and all `N, k : ℕ`, the cross-anchor shift residual
`seqAccelShadowRat S (N + 1) k - 16 * seqAccelShadowRat S N k` equals `15` times the order-step
difference `seqAccelShadowRat S (N + 1) (k + 1) - seqAccelShadowRat S (N + 1) k`. -/
theorem seqAccelShadowRat_succ_sub_sixteen_mul (S : ℕ → ℚ) (N k : ℕ) :
    seqAccelShadowRat S (N + 1) k - 16 * seqAccelShadowRat S N k =
      15 * (seqAccelShadowRat S (N + 1) (k + 1) - seqAccelShadowRat S (N + 1) k) := by
  simp only [seqAccelShadowRat_eq_mul_backDiff, seqBackDiff_succ_succ, pow_succ]
  ring

/-- For any coefficient sequence `M : ℕ → ℚ` and `N ≥ 1`, step `0` of the accelerated shadow of
`seqPrefixFromCoeff M` equals `M N / 15`. -/
theorem seqAccelShadowRat_step_zero_eq (M : ℕ → ℚ) (N : ℕ) (hN : 1 ≤ N) :
    seqAccelShadowRat (seqPrefixFromCoeff M) N 1 -
      seqAccelShadowRat (seqPrefixFromCoeff M) N 0 = M N / 15 := by
  rcases Nat.exists_eq_add_one.mpr hN with ⟨m, rfl⟩
  unfold seqAccelShadowRat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, Nat.choose_self, Nat.choose_zero_right,
    Nat.cast_one, one_mul, Nat.sub_zero, Nat.add_sub_cancel]
  rw [seqPrefixFromCoeff_succ]
  ring

private lemma seqAccelShadowRat_geom_sixteen (c : ℚ) {N k : ℕ} (hk : k ≤ N) :
    seqAccelShadowRat (fun n => (16 : ℚ) ^ n * c) N k = (16 : ℚ) ^ N * c := by
  unfold seqAccelShadowRat
  have hsum :
      (∑ j ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * ((16 : ℚ) ^ (N - j) * c)) =
      (16 : ℚ) ^ N * c * (15 / 16 : ℚ) ^ k := by
    have hbin : (15 / 16 : ℚ) ^ k = ((-1 / 16 : ℚ) + 1) ^ k := by norm_num
    rw [hbin, add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hjN : j ≤ N := le_trans hjk hk
    have hpow : (16 : ℚ) ^ (N - j) = (16 : ℚ) ^ N * (1 / 16 : ℚ) ^ j := by
      rw [pow_sub₀ (16 : ℚ) (by norm_num) hjN]
      simp [one_div]
    rw [hpow, one_pow, mul_one]
    have hneg : (-1 / 16 : ℚ) ^ j = (-1 : ℚ) ^ j * (1 / 16 : ℚ) ^ j := by
      rw [← mul_pow]
      norm_num
    rw [hneg]
    ring
  rw [hsum]
  have hcancel : (16 / 15 : ℚ) ^ k * (15 / 16 : ℚ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (16 / 15 : ℚ) ^ k * ((16 : ℚ) ^ N * c * (15 / 16 : ℚ) ^ k)
      = (16 : ℚ) ^ N * c * ((16 / 15 : ℚ) ^ k * (15 / 16 : ℚ) ^ k) := by ring
    _ = (16 : ℚ) ^ N * c := by rw [hcancel, mul_one]

private lemma alt_sum_choose_eq_ite (m : ℕ) :
    (∑ r ∈ Finset.range (m + 1), (-1 : ℚ) ^ r * (Nat.choose m r : ℚ)) =
      if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have h0 : (0 : ℚ) ^ m = 0 := zero_pow hm
    have hbin : ((-1 : ℚ) + 1) ^ m = 0 := by simpa using h0
    rw [add_pow] at hbin
    simpa [mul_comm, mul_left_comm, mul_assoc] using hbin

private lemma choose_mul_choose_eq (j k i : ℕ) (hik : i ≤ k) (hkj : k ≤ j) :
    Nat.choose j k * Nat.choose k i = Nat.choose j i * Nat.choose (j - i) (k - i) := by
  have _ := hkj
  exact @Nat.choose_mul j k i hik

private lemma binomial_inv_seqBackDiff (D : ℕ → ℚ) {N j : ℕ} (hj : j ≤ N) :
    (∑ k ∈ Finset.range (j + 1), (-1 : ℚ) ^ k * (Nat.choose j k : ℚ) * seqBackDiff D N k) =
      D (N - j) := by
  unfold seqBackDiff
  simp_rw [Finset.mul_sum]
  have htri :
      (∑ k ∈ Finset.range (j + 1), ∑ i ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ k * (Nat.choose j k : ℚ) *
          ((-1 : ℚ) ^ i * (Nat.choose k i : ℚ) * D (N - i))) =
      ∑ i ∈ Finset.range (j + 1), ∑ k ∈ Finset.Icc i j,
        (-1 : ℚ) ^ k * (Nat.choose j k : ℚ) *
          ((-1 : ℚ) ^ i * (Nat.choose k i : ℚ) * D (N - i)) := by
    have h1 :
        (∑ k ∈ Finset.range (j + 1), ∑ i ∈ Finset.range (k + 1),
          (-1 : ℚ) ^ k * (Nat.choose j k : ℚ) *
            ((-1 : ℚ) ^ i * (Nat.choose k i : ℚ) * D (N - i))) =
        ∑ k ∈ Finset.range (j + 1), ∑ i ∈ Finset.range (j + 1),
          if i ≤ k then
            (-1 : ℚ) ^ k * (Nat.choose j k : ℚ) *
              ((-1 : ℚ) ^ i * (Nat.choose k i : ℚ) * D (N - i))
          else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      have _hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    have _hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [htri]
  have hinner (i : ℕ) (hi : i ∈ Finset.range (j + 1)) :
      (∑ k ∈ Finset.Icc i j,
        (-1 : ℚ) ^ k * (Nat.choose j k : ℚ) *
          ((-1 : ℚ) ^ i * (Nat.choose k i : ℚ) * D (N - i))) =
      if i = j then D (N - j) else 0 := by
    have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hreindex :
        (∑ k ∈ Finset.Icc i j,
          (-1 : ℚ) ^ k * (Nat.choose j k : ℚ) *
            ((-1 : ℚ) ^ i * (Nat.choose k i : ℚ) * D (N - i))) =
        (Nat.choose j i : ℚ) * D (N - i) *
          ∑ r ∈ Finset.range (j - i + 1),
            (-1 : ℚ) ^ r * (Nat.choose (j - i) r : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - i) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro r hr
        rw [Finset.mem_range] at hr
        refine ⟨i + r, ?_, by omega⟩
        rw [Finset.mem_Icc]
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hch := choose_mul_choose_eq j k i hk.1 hk.2
        have hch_q : (Nat.choose j k : ℚ) * (Nat.choose k i : ℚ) =
            (Nat.choose j i : ℚ) * (Nat.choose (j - i) (k - i) : ℚ) := by
          exact_mod_cast hch
        have hsign : (-1 : ℚ) ^ k * (-1 : ℚ) ^ i = (-1 : ℚ) ^ (k - i) := by
          have hk_eq : k = (k - i) + i := by omega
          conv_lhs => rw [hk_eq, pow_add]
          have hsq : (-1 : ℚ) ^ i * (-1 : ℚ) ^ i = 1 := by
            rw [← mul_pow]
            norm_num
          calc
            (-1 : ℚ) ^ (k - i) * (-1 : ℚ) ^ i * (-1 : ℚ) ^ i
              = (-1 : ℚ) ^ (k - i) * ((-1 : ℚ) ^ i * (-1 : ℚ) ^ i) := by ring
            _ = (-1 : ℚ) ^ (k - i) := by rw [hsq, mul_one]
        calc
          (-1 : ℚ) ^ k * (Nat.choose j k : ℚ) *
              ((-1 : ℚ) ^ i * (Nat.choose k i : ℚ) * D (N - i))
            = ((-1 : ℚ) ^ k * (-1 : ℚ) ^ i) *
                ((Nat.choose j k : ℚ) * (Nat.choose k i : ℚ)) * D (N - i) := by ring
          _ = (-1 : ℚ) ^ (k - i) *
                ((Nat.choose j i : ℚ) * (Nat.choose (j - i) (k - i) : ℚ)) * D (N - i) := by
              rw [hsign, hch_q]
          _ = (Nat.choose j i : ℚ) * D (N - i) *
                ((-1 : ℚ) ^ (k - i) * (Nat.choose (j - i) (k - i) : ℚ)) := by ring
    rw [hreindex, alt_sum_choose_eq_ite]
    split_ifs with hsub heq heq
    · subst heq
      simp
    · omega
    · omega
    · simp
  rw [Finset.sum_congr rfl hinner]
  simp

/-- **Exact 1D homogeneous kernel of the accelerated order-difference map (`Outcome (c)`):**
two rational prefix sequences `S₁, S₂` have identical order-step differences
`seqAccelShadowRat S N (k + 1) - seqAccelShadowRat S N k` for all `0 ≤ k < N` if and only if they
differ on `0 ≤ n ≤ N` by the homogeneous geometric sequence `16^n * (S₁ 0 - S₂ 0)`. -/
theorem seqAccelShadowRat_steps_eq_iff_hom_shift (S₁ S₂ : ℕ → ℚ) (N : ℕ) :
    (∀ k < N,
      seqAccelShadowRat S₁ N (k + 1) - seqAccelShadowRat S₁ N k =
        seqAccelShadowRat S₂ N (k + 1) - seqAccelShadowRat S₂ N k) ↔
    ∀ n ≤ N, S₁ n - S₂ n = (16 : ℚ) ^ n * (S₁ 0 - S₂ 0) := by
  let D : ℕ → ℚ := fun n => S₁ n - S₂ n
  constructor
  · intro hsteps
    have hconst : ∀ k ≤ N, seqAccelShadowRat D N k = D N := by
      intro k hk
      induction k with
      | zero =>
        simp [seqAccelShadowRat]
      | succ k ih =>
        have hlt : k < N := Nat.lt_of_succ_le hk
        have hdiff : seqAccelShadowRat D N (k + 1) - seqAccelShadowRat D N k = 0 := by
          have hs := hsteps k hlt
          have h1 := seqAccelShadowRat_sub_seq S₁ S₂ N (k + 1)
          have h2 := seqAccelShadowRat_sub_seq S₁ S₂ N k
          dsimp only [D]
          linarith
        linarith [ih (le_of_lt hlt), hdiff]
    have hbd (k : ℕ) (hk : k ≤ N) : seqBackDiff D N k = (15 / 16 : ℚ) ^ k * D N := by
      have hc := hconst k hk
      rw [seqAccelShadowRat_eq_mul_backDiff] at hc
      have hmul : (15 / 16 : ℚ) ^ k * ((16 / 15 : ℚ) ^ k * seqBackDiff D N k) =
          (15 / 16 : ℚ) ^ k * D N := by rw [hc]
      have hcancel : (15 / 16 : ℚ) ^ k * (16 / 15 : ℚ) ^ k = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        seqBackDiff D N k = ((15 / 16 : ℚ) ^ k * (16 / 15 : ℚ) ^ k) * seqBackDiff D N k := by
          rw [hcancel, one_mul]
        _ = (15 / 16 : ℚ) ^ k * D N := by linarith
    have hinv (j : ℕ) (hj : j ≤ N) : D (N - j) = (1 / 16 : ℚ) ^ j * D N := by
      rw [← binomial_inv_seqBackDiff D hj]
      have hsum :
          (∑ k ∈ Finset.range (j + 1),
            (-1 : ℚ) ^ k * (Nat.choose j k : ℚ) * seqBackDiff D N k) =
          D N * ∑ k ∈ Finset.range (j + 1),
            (Nat.choose j k : ℚ) * (-15 / 16 : ℚ) ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        rw [hbd k (le_trans hkj hj)]
        have hneg : (-15 / 16 : ℚ) ^ k = (-1 : ℚ) ^ k * (15 / 16 : ℚ) ^ k := by
          rw [← mul_pow]
          norm_num
        rw [hneg]
        ring
      rw [hsum]
      have hbin : (1 / 16 : ℚ) ^ j = ((-15 / 16 : ℚ) + 1) ^ j := by norm_num
      rw [hbin, add_pow, mul_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [one_pow, mul_one, mul_comm]
    have hD0 : D 0 = (1 / 16 : ℚ) ^ N * D N := by
      simpa using hinv N (le_refl N)
    have hDN : D N = (16 : ℚ) ^ N * D 0 := by
      rw [hD0]
      have hc : (16 : ℚ) ^ N * (1 / 16 : ℚ) ^ N = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        D N = ((16 : ℚ) ^ N * (1 / 16 : ℚ) ^ N) * D N := by rw [hc, one_mul]
        _ = (16 : ℚ) ^ N * ((1 / 16 : ℚ) ^ N * D N) := by ring
    intro n hn
    have hj : N - n ≤ N := Nat.sub_le N n
    have hsub_eq : N - (N - n) = n := Nat.sub_sub_self hn
    have hval := hinv (N - n) hj
    rw [hsub_eq, hDN] at hval
    have hpow : (1 / 16 : ℚ) ^ (N - n) * (16 : ℚ) ^ N = (16 : ℚ) ^ n := by
      have hN_pow : (16 : ℚ) ^ N = (16 : ℚ) ^ (N - n) * (16 : ℚ) ^ n := by
        rw [← pow_add, show N - n + n = N by omega]
      have hc : (1 / 16 : ℚ) ^ (N - n) * (16 : ℚ) ^ (N - n) = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        (1 / 16 : ℚ) ^ (N - n) * (16 : ℚ) ^ N
          = ((1 / 16 : ℚ) ^ (N - n) * (16 : ℚ) ^ (N - n)) * (16 : ℚ) ^ n := by
            rw [hN_pow]
            ring
        _ = (16 : ℚ) ^ n := by rw [hc, one_mul]
    dsimp only [D] at hval ⊢
    calc
      S₁ n - S₂ n = ((1 / 16 : ℚ) ^ (N - n) * (16 : ℚ) ^ N) * (S₁ 0 - S₂ 0) := by
        linarith [hval]
      _ = (16 : ℚ) ^ n * (S₁ 0 - S₂ 0) := by rw [hpow]
  · intro hhom k hk
    have hR (m : ℕ) (hm : m ≤ N) :
        seqAccelShadowRat D N m = (16 : ℚ) ^ N * D 0 := by
      rw [← seqAccelShadowRat_geom_sixteen (D 0) hm]
      unfold seqAccelShadowRat
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [D]
      rw [hhom (N - j) (Nat.sub_le N j)]
    have h1 := seqAccelShadowRat_sub_seq S₁ S₂ N (k + 1)
    have h2 := seqAccelShadowRat_sub_seq S₁ S₂ N k
    have hr1 := hR (k + 1) hk
    have hr2 := hR k (le_of_lt hk)
    dsimp only [D] at hr1 hr2
    linarith

/-- **Exact algebraic reconstruction under initial pinning (`Outcome (c)`):** if `S 0 =
bbpPartialSumRat 0` and all `N` order-step differences `0 ≤ k < N` match actual BBP's Pochhammer
steps at anchor `N`, then `S n = bbpPartialSumRat n` identically for all `0 ≤ n ≤ N`. -/
theorem seqPrefix_eq_bbp_of_all_steps_and_init (S : ℕ → ℚ) (N : ℕ)
    (h0 : S 0 = bbpPartialSumRat 0)
    (hsteps : ∀ k < N,
      seqAccelShadowRat S N (k + 1) - seqAccelShadowRat S N k =
        bbpAccelShadowRat N (k + 1) - bbpAccelShadowRat N k) :
    ∀ n ≤ N, S n = bbpPartialSumRat n := by
  have hiff := (seqAccelShadowRat_steps_eq_iff_hom_shift S bbpPartialSumRat N).mp hsteps
  intro n hn
  have hsub := hiff n hn
  rw [h0, sub_self, mul_zero] at hsub
  exact sub_eq_zero.mp hsub

private lemma poly_eq_zero_of_cofinal_nat_roots (R : Polynomial ℚ)
    (hroots : ∀ N₀ : ℕ, ∃ N ≥ N₀, R.eval (N : ℚ) = 0) : R = 0 := by
  by_contra hne
  have hbuild : ∀ k : ℕ, ∃ s : Finset ℕ, s.card = k ∧ ∀ n ∈ s, R.eval (n : ℚ) = 0 := by
    intro k
    induction k with
    | zero => exact ⟨∅, rfl, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    | succ k ih =>
      rcases ih with ⟨s, hcard, hev⟩
      let bound : ℕ := if h : s.Nonempty then s.max' h + 1 else 0
      rcases hroots bound with ⟨N, hN_ge, hN_root⟩
      have hnot : N ∉ s := by
        intro hmem
        have hne_s : s.Nonempty := ⟨N, hmem⟩
        have hle : N ≤ s.max' hne_s := Finset.le_max' s N hmem
        have hb : bound = s.max' hne_s + 1 := by simp [bound, hne_s]
        omega
      refine ⟨insert N s, by rw [Finset.card_insert_of_notMem hnot, hcard], ?_⟩
      intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hmem
      · exact hN_root
      · exact hev n hmem
  rcases hbuild (R.natDegree + 1) with ⟨s, hcard, hev⟩
  let sQ : Finset ℚ := s.image (fun n : ℕ => (n : ℚ))
  have hcardQ : sQ.card = R.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, hcard]
  have hsub : sQ.val ⊆ R.roots := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_def.mpr hx) with ⟨n, hn, rfl⟩
    exact (Polynomial.mem_roots hne).mpr (hev n hn)
  have hle : sQ.card ≤ R.roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset sQ.nodup).mpr hsub)
  have hdeg : R.roots.card ≤ R.natDegree := Polynomial.card_roots' R
  omega

/-- **Fixed-degree rational-function rigidity across cofinal anchors (`Outcome (c)`):**
if `M(m) = P(m) / Q(m)` for fixed polynomials `P, Q ∈ ℚ[X]` (`Q(m) ≠ 0` for all `m : ℕ`) agrees
with BBP even at order-step `0` across cofinally many positive indices `N ≥ 1`, then
`M m = bbpCoeffRat m` for every `m : ℕ`. -/
theorem ratFunc_eq_bbpCoeffRat_of_cofinal_step_zero (P Q : Polynomial ℚ)
    (hQ : ∀ m : ℕ, Q.eval (m : ℚ) ≠ 0)
    (hstep0 : ∀ N₀ : ℕ, ∃ N ≥ N₀, 1 ≤ N ∧
      seqAccelShadowRat (seqPrefixFromCoeff (fun m => P.eval (m : ℚ) / Q.eval (m : ℚ))) N 1 -
        seqAccelShadowRat (seqPrefixFromCoeff (fun m => P.eval (m : ℚ) / Q.eval (m : ℚ))) N 0 =
      bbpAccelShadowRat N 1 - bbpAccelShadowRat N 0) :
    ∀ m : ℕ, P.eval (m : ℚ) / Q.eval (m : ℚ) = bbpCoeffRat m := by
  let numA : Polynomial ℚ := 120 * Polynomial.X ^ 2 + 151 * Polynomial.X + 47
  let denA : Polynomial ℚ :=
    (2 * Polynomial.X + 1) * (4 * Polynomial.X + 3) *
      (8 * Polynomial.X + 1) * (8 * Polynomial.X + 5)
  have hdenA_ne (m : ℕ) : denA.eval (m : ℚ) ≠ 0 := by
    dsimp only [denA]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_one]
    positivity
  have hbbp_eval (m : ℕ) : bbpCoeffRat m = numA.eval (m : ℚ) / denA.eval (m : ℚ) := by
    rw [bbpCoeffRat_eq_positive_fraction]
    dsimp only [numA, denA]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
  let R : Polynomial ℚ := P * denA - Q * numA
  have hR0 : R = 0 := by
    apply poly_eq_zero_of_cofinal_nat_roots
    intro N₀
    rcases hstep0 (max N₀ 1) with ⟨N, hN_max, hN1, hst⟩
    refine ⟨N, le_trans (le_max_left _ _) hN_max, ?_⟩
    have hM := seqAccelShadowRat_step_zero_eq (fun m => P.eval (m : ℚ) / Q.eval (m : ℚ)) N hN1
    have hA := seqAccelShadowRat_step_zero_eq bbpCoeffRat N hN1
    have hfun : seqPrefixFromCoeff bbpCoeffRat = bbpPartialSumRat := rfl
    rw [hfun, seqAccelShadowRat_bbp_eq, seqAccelShadowRat_bbp_eq] at hA
    have heq_div : (P.eval (N : ℚ) / Q.eval (N : ℚ)) / 15 = bbpCoeffRat N / 15 := by
      linarith [hst, hM, hA]
    have heq_M : P.eval (N : ℚ) / Q.eval (N : ℚ) = numA.eval (N : ℚ) / denA.eval (N : ℚ) := by
      rw [← hbbp_eval N]
      linarith
    have hcross := (div_eq_div_iff (hQ N) (hdenA_ne N)).mp heq_M
    dsimp only [R]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul]
    linarith
  intro m
  rw [hbbp_eval m, div_eq_div_iff (hQ m) (hdenA_ne m)]
  have hm0 : R.eval (m : ℚ) = 0 := by rw [hR0, Polynomial.eval_zero]
  dsimp only [R] at hm0
  simp only [Polynomial.eval_sub, Polynomial.eval_mul] at hm0
  linarith

/-! ## Part 2: Common prime-to-`5` prefix envelope `U_N` and PNT-free block modulus `B_L` -/

/-- Fuel-bounded computable helper stripping factors of `5` from a natural number. -/
@[expose] def stripFiveAux : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 5 = 0 then stripFiveAux fuel (n / 5) else n

/-- Computable prime-to-`5` part `no5(n)` of a natural number `n`. -/
@[expose] def stripFiveNat (n : ℕ) : ℕ :=
  stripFiveAux n n

/-- Common prime-to-`5` denominator envelope `U_N = lcm_{0 ≤ m ≤ N}(no5(8m+1), no5(8m+5),
no5(2m+1), no5(4m+3))` across all actual BBP prefixes `S_0^{(A)}, ..., S_N^{(A)}`. -/
@[expose] def bbpCommonPrimeToFiveLcm (N : ℕ) : ℕ :=
  (Finset.range (N + 1)).lcm (fun m =>
    Nat.lcm (Nat.lcm (stripFiveNat (8 * m + 1)) (stripFiveNat (8 * m + 5)))
      (Nat.lcm (stripFiveNat (2 * m + 1)) (stripFiveNat (4 * m + 3))))

/-- Block steering modulus `B_L = lcm_{L ≤ m ≤ 2 L} no5(8 m + 5)` on `[L, 2 * L]`. -/
@[expose] def bbpBlockFiveFiveLcm (L : ℕ) : ℕ :=
  (Finset.Icc L (2 * L)).lcm (fun m => stripFiveNat (8 * m + 5))

private lemma stripFiveAux_pos {fuel n : ℕ} (hn : 0 < n) : 0 < stripFiveAux fuel n := by
  induction fuel generalizing n with
  | zero => exact hn
  | succ fuel ih =>
    unfold stripFiveAux
    split_ifs with hmod
    · have hdvd : 5 ∣ n := Nat.dvd_of_mod_eq_zero hmod
      exact ih (Nat.div_pos (Nat.le_of_dvd hn hdvd) (by norm_num))
    · exact hn

private lemma stripFiveNat_pos {n : ℕ} (hn : 0 < n) : 0 < stripFiveNat n :=
  stripFiveAux_pos hn

private lemma stripFiveAux_dvd (fuel n : ℕ) : stripFiveAux fuel n ∣ n := by
  induction fuel generalizing n with
  | zero => exact dvd_refl n
  | succ fuel ih =>
    unfold stripFiveAux
    split_ifs with hmod
    · exact dvd_trans (ih (n / 5)) ⟨5, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm⟩
    · exact dvd_refl n

private lemma stripFiveNat_dvd (n : ℕ) : stripFiveNat n ∣ n :=
  stripFiveAux_dvd n n

private lemma not_five_dvd_stripFiveAux {fuel n : ℕ} (hn : 0 < n) (hfuel : n ≤ fuel) :
    ¬ 5 ∣ stripFiveAux fuel n := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    unfold stripFiveAux
    split_ifs with hmod
    · have hdvd : 5 ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hpos : 0 < n / 5 := Nat.div_pos (Nat.le_of_dvd hn hdvd) (by norm_num)
      have hlt : n / 5 < n := Nat.div_lt_self hn (by norm_num)
      exact ih hpos (by omega)
    · intro hdvd
      exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

private lemma not_five_dvd_stripFiveNat {n : ℕ} (hn : 0 < n) : ¬ 5 ∣ stripFiveNat n :=
  not_five_dvd_stripFiveAux hn (le_refl n)

private lemma coprime_stripFiveNat_five {n : ℕ} (hn : 0 < n) :
    Nat.Coprime (stripFiveNat n) 5 :=
  ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (not_five_dvd_stripFiveNat hn)).symm

private lemma exists_pow_five_mul_stripFiveAux (fuel n : ℕ) :
    ∃ e : ℕ, n = 5 ^ e * stripFiveAux fuel n := by
  induction fuel generalizing n with
  | zero => exact ⟨0, by simp [stripFiveAux]⟩
  | succ fuel ih =>
    unfold stripFiveAux
    split_ifs with hmod
    · rcases ih (n / 5) with ⟨e, he⟩
      refine ⟨e + 1, ?_⟩
      have hdvd : 5 ∣ n := Nat.dvd_of_mod_eq_zero hmod
      calc
        n = 5 * (n / 5) := (Nat.mul_div_cancel' hdvd).symm
        _ = 5 * (5 ^ e * stripFiveAux fuel (n / 5)) := by rw [← he]
        _ = 5 ^ (e + 1) * stripFiveAux fuel (n / 5) := by rw [pow_succ']; ring
    · exact ⟨0, by simp⟩

private lemma exists_pow_five_mul_stripFiveNat (n : ℕ) :
    ∃ e : ℕ, n = 5 ^ e * stripFiveNat n :=
  exists_pow_five_mul_stripFiveAux n n

private lemma den_div_int_nat_dvd (z : ℤ) {b : ℕ} (hb : b ≠ 0) :
    ((z : ℚ) / (b : ℚ)).den ∣ b := by
  set q : ℚ := (z : ℚ) / (b : ℚ)
  have hb_q : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hq_den : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hnum_den : (q.num : ℚ) / (q.den : ℚ) = (z : ℚ) / (b : ℚ) := q.num_div_den
  have hcross_q : (q.num : ℚ) * (b : ℚ) = (z : ℚ) * (q.den : ℚ) :=
    (div_eq_div_iff hq_den hb_q).mp hnum_den
  have hcross_z : q.num * (b : ℤ) = z * (q.den : ℤ) := by exact_mod_cast hcross_q
  have hdvd_z : (q.den : ℤ) ∣ q.num * (b : ℤ) := ⟨z, by linarith⟩
  have hdvd_nat : q.den ∣ q.num.natAbs * b := by
    have h1 : (q.den : ℕ) ∣ (q.num * (b : ℤ)).natAbs := Int.natCast_dvd.mp hdvd_z
    simpa [Int.natAbs_mul] using h1
  exact q.reduced.symm.dvd_of_dvd_mul_left hdvd_nat

private def FiveClearedBy (M : ℕ) (q : ℚ) : Prop :=
  ∃ (e : ℕ) (z : ℤ), q = (z : ℚ) / ((5 ^ e * M : ℕ) : ℚ)

private lemma fiveClearedBy_iff_stripFiveNat_dvd {M : ℕ} (hM : 0 < M) (q : ℚ) :
    FiveClearedBy M q ↔ stripFiveNat q.den ∣ M := by
  constructor
  · rintro ⟨e, z, hq⟩
    have h5M_pos : 0 < 5 ^ e * M := Nat.mul_pos (by positivity) hM
    have hden_dvd : q.den ∣ 5 ^ e * M := by
      rw [hq]
      exact den_div_int_nat_dvd z h5M_pos.ne'
    have hd1 : stripFiveNat q.den ∣ 5 ^ e * M := dvd_trans (stripFiveNat_dvd q.den) hden_dvd
    exact ((coprime_stripFiveNat_five q.pos).pow_right e).dvd_of_dvd_mul_left hd1
  · rintro ⟨c, hc⟩
    rcases exists_pow_five_mul_stripFiveNat q.den with ⟨e, he⟩
    refine ⟨e, q.num * (c : ℤ), ?_⟩
    have hmul : 5 ^ e * M = q.den * c := by
      rw [hc, ← mul_assoc, ← he]
    rw [hmul]
    push_cast
    by_cases hc0 : c = 0
    · subst hc0
      omega
    · have hc_q : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc0
      rw [mul_div_mul_right (q.num : ℚ) (q.den : ℚ) hc_q]
      exact q.num_div_den.symm

private lemma fiveClearedBy_zero (M : ℕ) : FiveClearedBy M 0 :=
  ⟨0, 0, by simp⟩

private lemma fiveClearedBy_int_mul {M : ℕ} (c : ℤ) {q : ℚ} (hq : FiveClearedBy M q) :
    FiveClearedBy M ((c : ℚ) * q) := by
  rcases hq with ⟨e, z, rfl⟩
  refine ⟨e, c * z, ?_⟩
  push_cast
  ring

private lemma fiveClearedBy_add {M : ℕ} (_hM : 0 < M) {q₁ q₂ : ℚ}
    (hq₁ : FiveClearedBy M q₁) (hq₂ : FiveClearedBy M q₂) :
    FiveClearedBy M (q₁ + q₂) := by
  rcases hq₁ with ⟨e₁, z₁, rfl⟩
  rcases hq₂ with ⟨e₂, z₂, rfl⟩
  by_cases hM0 : M = 0
  · subst hM0
    omega
  · refine ⟨e₁ + e₂, z₁ * (5 : ℤ) ^ e₂ + z₂ * (5 : ℤ) ^ e₁, ?_⟩
    have h1 : (((5 ^ e₁ * M : ℕ) : ℚ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by positivity) hM0)
    have h2 : (((5 ^ e₂ * M : ℕ) : ℚ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by positivity) hM0)
    push_cast
    rw [pow_add]
    field_simp

private lemma fiveClearedBy_sum {M : ℕ} (hM : 0 < M) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, FiveClearedBy M (f i)) :
    FiveClearedBy M (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using fiveClearedBy_zero M
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact fiveClearedBy_add hM (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma fiveClearedBy_mono {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hdvd : M₁ ∣ M₂)
    {q : ℚ} (hq : FiveClearedBy M₁ q) : FiveClearedBy M₂ q := by
  rw [fiveClearedBy_iff_stripFiveNat_dvd hM₂]
  exact dvd_trans ((fiveClearedBy_iff_stripFiveNat_dvd hM₁ q).mp hq) hdvd

private lemma bbpCommonPrimeToFiveLcm_pos (N : ℕ) : 0 < bbpCommonPrimeToFiveLcm N := by
  unfold bbpCommonPrimeToFiveLcm
  apply Nat.pos_of_ne_zero
  intro h0
  rw [Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨m, _, hm0⟩
  have hp1 : 0 < stripFiveNat (8 * m + 1) := stripFiveNat_pos (by omega)
  have hp5 : 0 < stripFiveNat (8 * m + 5) := stripFiveNat_pos (by omega)
  have hp2 : 0 < stripFiveNat (2 * m + 1) := stripFiveNat_pos (by omega)
  have hp4 : 0 < stripFiveNat (4 * m + 3) := stripFiveNat_pos (by omega)
  exact (Nat.lcm_pos (Nat.lcm_pos hp1 hp5) (Nat.lcm_pos hp2 hp4)).ne' hm0

private lemma bbpCommonPrimeToFiveLcm_mono {m N : ℕ} (hmN : m ≤ N) :
    bbpCommonPrimeToFiveLcm m ∣ bbpCommonPrimeToFiveLcm N := by
  unfold bbpCommonPrimeToFiveLcm
  exact Finset.lcm_mono (Finset.range_mono (by omega))

private lemma fiveClearedBy_int_div_nat (z : ℤ) {d M : ℕ} (hd : 0 < d) (hM : 0 < M)
    (hdvd : stripFiveNat d ∣ M) :
    FiveClearedBy M ((z : ℚ) / (d : ℚ)) := by
  rcases exists_pow_five_mul_stripFiveNat d with ⟨e, he⟩
  rcases hdvd with ⟨c, hc⟩
  refine ⟨e, z * (c : ℤ), ?_⟩
  have hmul : 5 ^ e * M = d * c := by
    rw [hc, ← mul_assoc, ← he]
  rw [hmul]
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hc
    omega
  have hc_q : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc0
  have hd_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  push_cast
  exact (mul_div_mul_right (z : ℚ) (d : ℚ) hc_q).symm

private lemma fiveClearedBy_bbpCoeffRat (m : ℕ) :
    FiveClearedBy (bbpCommonPrimeToFiveLcm m) (bbpCoeffRat m) := by
  have hUpos : 0 < bbpCommonPrimeToFiveLcm m := bbpCommonPrimeToFiveLcm_pos m
  let term_m : ℕ :=
    Nat.lcm (Nat.lcm (stripFiveNat (8 * m + 1)) (stripFiveNat (8 * m + 5)))
      (Nat.lcm (stripFiveNat (2 * m + 1)) (stripFiveNat (4 * m + 3)))
  have hterm_dvd : term_m ∣ bbpCommonPrimeToFiveLcm m :=
    Finset.dvd_lcm (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hd1 : stripFiveNat (8 * m + 1) ∣ bbpCommonPrimeToFiveLcm m :=
    dvd_trans (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _)) hterm_dvd
  have hd5 : stripFiveNat (8 * m + 5) ∣ bbpCommonPrimeToFiveLcm m :=
    dvd_trans (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _)) hterm_dvd
  have hd2 : stripFiveNat (2 * m + 1) ∣ bbpCommonPrimeToFiveLcm m :=
    dvd_trans (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)) hterm_dvd
  have hd4 : stripFiveNat (4 * m + 3) ∣ bbpCommonPrimeToFiveLcm m :=
    dvd_trans (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)) hterm_dvd
  have hcop_24 : Nat.Coprime (2 * m + 1) (4 * m + 3) := by
    refine Nat.coprime_of_dvd' (fun p _ hp2 hp4 => ?_)
    have hdiff : p ∣ (4 * m + 3) - 2 * (2 * m + 1) :=
      Nat.dvd_sub hp4 (dvd_mul_of_dvd_right hp2 2)
    simpa [show (4 * m + 3) - 2 * (2 * m + 1) = 1 by omega] using hdiff
  have hcop_strip : Nat.Coprime (stripFiveNat (2 * m + 1)) (stripFiveNat (4 * m + 3)) :=
    hcop_24.coprime_dvd_left (stripFiveNat_dvd _) |>.coprime_dvd_right (stripFiveNat_dvd _)
  have hd24_prod :
      stripFiveNat ((2 * m + 1) * (4 * m + 3)) ∣ bbpCommonPrimeToFiveLcm m := by
    have hmul_dvd :
        stripFiveNat (2 * m + 1) * stripFiveNat (4 * m + 3) ∣ bbpCommonPrimeToFiveLcm m :=
      hcop_strip.mul_dvd_of_dvd_of_dvd hd2 hd4
    rcases exists_pow_five_mul_stripFiveNat (2 * m + 1) with ⟨e₁, he₁⟩
    rcases exists_pow_five_mul_stripFiveNat (4 * m + 3) with ⟨e₂, he₂⟩
    have hp_pos : 0 < (2 * m + 1) * (4 * m + 3) := by positivity
    have h1 :
        stripFiveNat ((2 * m + 1) * (4 * m + 3)) ∣
          5 ^ (e₁ + e₂) * (stripFiveNat (2 * m + 1) * stripFiveNat (4 * m + 3)) := by
      have heq : (2 * m + 1) * (4 * m + 3) =
          5 ^ (e₁ + e₂) * (stripFiveNat (2 * m + 1) * stripFiveNat (4 * m + 3)) := by
        conv_lhs => rw [he₁, he₂]
        rw [pow_add]
        ring
      rw [← heq]
      exact stripFiveNat_dvd _
    exact dvd_trans
      (((coprime_stripFiveNat_five hp_pos).pow_right (e₁ + e₂)).dvd_of_dvd_mul_left h1) hmul_dvd
  have hsplit :
      bbpCoeffRat m =
        ((4 : ℤ) : ℚ) / ((8 * m + 1 : ℕ) : ℚ) +
          ((-(3 * (m : ℤ) + 2) : ℤ) : ℚ) / (((2 * m + 1) * (4 * m + 3) : ℕ) : ℚ) +
          ((-1 : ℤ) : ℚ) / ((8 * m + 5 : ℕ) : ℚ) := by
    unfold bbpCoeffRat
    push_cast
    field_simp
    ring
  rw [hsplit]
  exact fiveClearedBy_add hUpos
    (fiveClearedBy_add hUpos
      (fiveClearedBy_int_div_nat 4 (by omega) hUpos hd1)
      (fiveClearedBy_int_div_nat (-(3 * (m : ℤ) + 2)) (by positivity) hUpos hd24_prod))
    (fiveClearedBy_int_div_nat (-1) (by omega) hUpos hd5)

private lemma fiveClearedBy_bbpPartialSumRat (n : ℕ) :
    FiveClearedBy (bbpCommonPrimeToFiveLcm n) (bbpPartialSumRat n) := by
  have hUpos : 0 < bbpCommonPrimeToFiveLcm n := bbpCommonPrimeToFiveLcm_pos n
  unfold bbpPartialSumRat
  refine fiveClearedBy_sum hUpos (Finset.range (n + 1)) _ (fun j hj => ?_)
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hj_clr : FiveClearedBy (bbpCommonPrimeToFiveLcm n) (bbpCoeffRat j) :=
    fiveClearedBy_mono (bbpCommonPrimeToFiveLcm_pos j) hUpos (bbpCommonPrimeToFiveLcm_mono hjn)
      (fiveClearedBy_bbpCoeffRat j)
  have hcast : ((16 : ℚ) ^ (n - j)) = (((16 : ℤ) ^ (n - j) : ℤ) : ℚ) := by push_cast; rfl
  rw [hcast]
  exact fiveClearedBy_int_mul _ hj_clr

/-- **Kernel-checked common prime-to-`5` odd-cofactor bound (`D_{N, k}^{(A)} ∣ 3^k * U_N`):**
for all `0 ≤ k ≤ N`, the prime-to-`5` part of `(bbpAccelShadowRat N k).den` divides
`3^k * bbpCommonPrimeToFiveLcm N`. -/
theorem bbpAccelShadowRat_oddCofactor_dvd_commonLcm (N k : ℕ) (_hk : k ≤ N) :
    stripFiveNat (bbpAccelShadowRat N k).den ∣ 3 ^ k * bbpCommonPrimeToFiveLcm N := by
  have hUpos : 0 < bbpCommonPrimeToFiveLcm N := bbpCommonPrimeToFiveLcm_pos N
  have h3Upos : 0 < 3 ^ k * bbpCommonPrimeToFiveLcm N := Nat.mul_pos (by positivity) hUpos
  rw [← fiveClearedBy_iff_stripFiveNat_dvd h3Upos]
  have hbd_clr : FiveClearedBy (bbpCommonPrimeToFiveLcm N) (bbpBackwardDiffRat N k) := by
    unfold bbpBackwardDiffRat
    refine fiveClearedBy_sum hUpos (Finset.range (k + 1)) _ (fun j _ => ?_)
    have hj_clr : FiveClearedBy (bbpCommonPrimeToFiveLcm N) (bbpPartialSumRat (N - j)) :=
      fiveClearedBy_mono (bbpCommonPrimeToFiveLcm_pos (N - j)) hUpos
        (bbpCommonPrimeToFiveLcm_mono (Nat.sub_le N j))
        (fiveClearedBy_bbpPartialSumRat (N - j))
    have hcoeff :
        (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) =
          (((-1 : ℤ) ^ j * (Nat.choose k j : ℤ) : ℤ) : ℚ) := by
      push_cast
      rfl
    rw [hcoeff]
    exact fiveClearedBy_int_mul _ hj_clr
  rcases hbd_clr with ⟨e, z, hz⟩
  refine ⟨e + k, (16 : ℤ) ^ k * z, ?_⟩
  unfold bbpAccelShadowRat
  rw [hz]
  have h15 : (16 / 15 : ℚ) ^ k = ((16 : ℚ) ^ k) / ((3 : ℚ) ^ k * (5 : ℚ) ^ k) := by
    rw [div_pow]
    congr 1
    rw [← mul_pow]
    norm_num
  rw [h15, pow_add]
  have hM0 : (bbpCommonPrimeToFiveLcm N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hUpos.ne'
  push_cast
  field_simp

/-- Whenever `2 * L ≤ N`, the block steering modulus `bbpBlockFiveFiveLcm L` divides the common
prime-to-`5` prefix envelope `bbpCommonPrimeToFiveLcm N`. -/
theorem bbpBlockFiveFiveLcm_dvd_commonLcm (L N : ℕ) (hLN : 2 * L ≤ N) :
    bbpBlockFiveFiveLcm L ∣ bbpCommonPrimeToFiveLcm N := by
  unfold bbpBlockFiveFiveLcm
  refine Finset.lcm_dvd (fun m hm => ?_)
  rw [Finset.mem_Icc] at hm
  have hmN : m < N + 1 := by omega
  let term_m : ℕ :=
    Nat.lcm (Nat.lcm (stripFiveNat (8 * m + 1)) (stripFiveNat (8 * m + 5)))
      (Nat.lcm (stripFiveNat (2 * m + 1)) (stripFiveNat (4 * m + 3)))
  have hterm_dvd : term_m ∣ bbpCommonPrimeToFiveLcm N :=
    Finset.dvd_lcm (Finset.mem_range.mpr hmN)
  exact dvd_trans (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _)) hterm_dvd

private lemma ap_partial_fraction_eight (x L : ℕ) (hx : 0 < x) :
    (∑ j ∈ Finset.range (L + 1),
      (-1 : ℚ) ^ j * (Nat.choose L j : ℚ) / ((x + 8 * j : ℕ) : ℚ)) =
    ((8 : ℚ) ^ L * (Nat.factorial L : ℚ)) /
      (∏ j ∈ Finset.range (L + 1), ((x + 8 * j : ℕ) : ℚ)) := by
  induction L generalizing x with
  | zero =>
    simp
  | succ L ih =>
    have hsplit :
        (∑ j ∈ Finset.range (L + 2),
          (-1 : ℚ) ^ j * (Nat.choose (L + 1) j : ℚ) / ((x + 8 * j : ℕ) : ℚ)) =
        (∑ j ∈ Finset.range (L + 1),
          (-1 : ℚ) ^ j * (Nat.choose L j : ℚ) / ((x + 8 * j : ℕ) : ℚ)) -
        (∑ j ∈ Finset.range (L + 1),
          (-1 : ℚ) ^ j * (Nat.choose L j : ℚ) / ((x + 8 + 8 * j : ℕ) : ℚ)) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_zero, add_zero]
      have hsub :
          (∑ j ∈ Finset.range (L + 1),
            (-1 : ℚ) ^ (j + 1) * (Nat.choose (L + 1) (j + 1) : ℚ) /
              ((x + 8 * (j + 1) : ℕ) : ℚ)) =
          (∑ j ∈ Finset.range (L + 1),
            (-1 : ℚ) ^ (j + 1) * (Nat.choose L (j + 1) : ℚ) /
              ((x + 8 * (j + 1) : ℕ) : ℚ)) -
          (∑ j ∈ Finset.range (L + 1),
            (-1 : ℚ) ^ j * (Nat.choose L j : ℚ) / ((x + 8 + 8 * j : ℕ) : ℚ)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        have hidx : x + 8 * (j + 1) = x + 8 + 8 * j := by omega
        rw [hidx, Nat.choose_succ_succ, Nat.cast_add, pow_succ (-1 : ℚ)]
        ring
      rw [hsub]
      have hfirst :
          (1 : ℚ) / (x : ℚ) +
            (∑ j ∈ Finset.range (L + 1),
              (-1 : ℚ) ^ (j + 1) * (Nat.choose L (j + 1) : ℚ) /
                ((x + 8 * (j + 1) : ℕ) : ℚ)) =
          ∑ j ∈ Finset.range (L + 1),
            (-1 : ℚ) ^ j * (Nat.choose L j : ℚ) / ((x + 8 * j : ℕ) : ℚ) := by
        rw [Finset.sum_range_succ]
        simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_div, add_zero]
        symm
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_zero, add_zero]
        ring
      linarith [hfirst]
    rw [hsplit, ih x hx, ih (x + 8) (by omega)]
    have hprod_left :
        (∏ j ∈ Finset.range (L + 2), ((x + 8 * j : ℕ) : ℚ)) =
          (∏ j ∈ Finset.range (L + 1), ((x + 8 * j : ℕ) : ℚ)) *
            ((x + 8 * (L + 1) : ℕ) : ℚ) := Finset.prod_range_succ _ (L + 1)
    have hprod_right :
        (∏ j ∈ Finset.range (L + 2), ((x + 8 * j : ℕ) : ℚ)) =
          (x : ℚ) * ∏ j ∈ Finset.range (L + 1), ((x + 8 + 8 * j : ℕ) : ℚ) := by
      rw [Finset.prod_range_succ', mul_comm]
      simp only [mul_zero, add_zero]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      congr 1
      omega
    have hP0_ne : (∏ j ∈ Finset.range (L + 1), ((x + 8 * j : ℕ) : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => Nat.cast_ne_zero.mpr (by omega))
    have hP1_ne : (∏ j ∈ Finset.range (L + 1), ((x + 8 + 8 * j : ℕ) : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => Nat.cast_ne_zero.mpr (by omega))
    have hPfull_ne : (∏ j ∈ Finset.range (L + 2), ((x + 8 * j : ℕ) : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => Nat.cast_ne_zero.mpr (by omega))
    rw [div_sub_div _ _ hP0_ne hP1_ne, div_eq_div_iff (mul_ne_zero hP0_ne hP1_ne) hPfull_ne]
    rw [Nat.factorial_succ, pow_succ (8 : ℚ) L]
    have h1 := hprod_left
    have h2 := hprod_right
    push_cast at h1 h2 ⊢
    calc
      ((8 : ℚ) ^ L * (Nat.factorial L : ℚ) *
          ∏ x_1 ∈ Finset.range (L + 1), ((x : ℚ) + 8 + 8 * (x_1 : ℚ)) -
        (∏ x_1 ∈ Finset.range (L + 1), ((x : ℚ) + 8 * (x_1 : ℚ))) *
          ((8 : ℚ) ^ L * (Nat.factorial L : ℚ))) *
          ∏ j ∈ Finset.range (L + 2), ((x : ℚ) + 8 * (j : ℚ))
        = (8 : ℚ) ^ L * (Nat.factorial L : ℚ) *
            ((∏ x_1 ∈ Finset.range (L + 1), ((x : ℚ) + 8 + 8 * (x_1 : ℚ))) *
              ((∏ x_1 ∈ Finset.range (L + 1), ((x : ℚ) + 8 * (x_1 : ℚ))) *
                ((x : ℚ) + 8 * ((L : ℚ) + 1))) -
            (∏ x_1 ∈ Finset.range (L + 1), ((x : ℚ) + 8 * (x_1 : ℚ))) *
              ((x : ℚ) * ∏ x_1 ∈ Finset.range (L + 1), ((x : ℚ) + 8 + 8 * (x_1 : ℚ)))) := by
          conv_lhs =>
            rw [sub_mul]
            congr
            · rw [h1]
            · rw [h2]
          ring
      _ = (8 : ℚ) ^ L * 8 * (((L : ℚ) + 1) * (Nat.factorial L : ℚ)) *
            ((∏ j ∈ Finset.range (L + 1), ((x : ℚ) + 8 * (j : ℚ))) *
              ∏ j ∈ Finset.range (L + 1), ((x : ℚ) + 8 + 8 * (j : ℚ))) := by ring

private lemma centralBinom_ge_two_mul_three_pow {L : ℕ} (hL : 1 ≤ L) :
    2 * 3 ^ (L - 1) ≤ Nat.choose (2 * L) L := by
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases h0 : L = 0
    · subst h0
      norm_num
    · have h1 : 1 ≤ L := Nat.pos_of_ne_zero h0
      have hih := ih h1
      have hrec : (L + 1) * Nat.choose (2 * (L + 1)) (L + 1) =
          2 * (2 * L + 1) * Nat.choose (2 * L) L := by
        have h2 : 2 * (L + 1) = (2 * L + 1) + 1 := by omega
        rw [h2]
        have hf1 := Nat.choose_mul_factorial_mul_factorial (by omega : L + 1 ≤ 2 * L + 2)
        have hf2 := Nat.choose_mul_factorial_mul_factorial (by omega : L ≤ 2 * L)
        have hsub1 : 2 * L + 2 - (L + 1) = L + 1 := by omega
        have hsub2 : 2 * L - L = L := by omega
        rw [hsub1] at hf1
        rw [hsub2] at hf2
        have hfact2 : Nat.factorial (2 * L + 2) =
            (2 * L + 2) * (2 * L + 1) * Nat.factorial (2 * L) := by
          rw [show 2 * L + 2 = (2 * L + 1) + 1 by omega, Nat.factorial_succ,
            Nat.factorial_succ]
          ring
        have hfact1 : Nat.factorial (L + 1) = (L + 1) * Nat.factorial L :=
          Nat.factorial_succ L
        have hmul_eq :
            ((L + 1) * Nat.choose (2 * L + 1 + 1) (L + 1)) *
              ((L + 1) * (Nat.factorial L * Nat.factorial L)) =
            (2 * (2 * L + 1) * Nat.choose (2 * L) L) *
              ((L + 1) * (Nat.factorial L * Nat.factorial L)) := by
          have h1' : Nat.choose (2 * L + 1 + 1) (L + 1) *
              ((L + 1) * Nat.factorial L) * ((L + 1) * Nat.factorial L) =
              (2 * L + 2) * (2 * L + 1) * Nat.factorial (2 * L) := by
            simpa [hfact1, hfact2] using hf1
          calc
            ((L + 1) * Nat.choose (2 * L + 1 + 1) (L + 1)) *
                ((L + 1) * (Nat.factorial L * Nat.factorial L))
              = Nat.choose (2 * L + 1 + 1) (L + 1) *
                  ((L + 1) * Nat.factorial L) * ((L + 1) * Nat.factorial L) := by ring
            _ = (2 * L + 2) * (2 * L + 1) * Nat.factorial (2 * L) := h1'
            _ = 2 * (L + 1) * (2 * L + 1) *
                  (Nat.choose (2 * L) L * Nat.factorial L * Nat.factorial L) := by
                rw [← hf2]
                ring
            _ = (2 * (2 * L + 1) * Nat.choose (2 * L) L) *
                  ((L + 1) * (Nat.factorial L * Nat.factorial L)) := by ring
        have hpos : 0 < (L + 1) * (Nat.factorial L * Nat.factorial L) :=
          Nat.mul_pos (by omega) (Nat.mul_pos (Nat.factorial_pos L) (Nat.factorial_pos L))
        exact Nat.eq_of_mul_eq_mul_right hpos hmul_eq
      have hineq : (L + 1) * (2 * 3 ^ L) ≤ (L + 1) * Nat.choose (2 * (L + 1)) (L + 1) := by
        rw [hrec]
        have hpow : 2 * 3 ^ L = 3 * (2 * 3 ^ (L - 1)) := by
          have hL_eq : L = (L - 1) + 1 := by omega
          conv_lhs => rw [hL_eq, pow_succ']
          ring
        rw [hpow]
        have h3 : 3 * (L + 1) ≤ 2 * (2 * L + 1) := by omega
        calc
          (L + 1) * (3 * (2 * 3 ^ (L - 1))) = (3 * (L + 1)) * (2 * 3 ^ (L - 1)) := by ring
          _ ≤ (2 * (2 * L + 1)) * Nat.choose (2 * L) L := Nat.mul_le_mul h3 hih
      simpa using Nat.le_of_mul_le_mul_left hineq (by omega : 0 < L + 1)

private lemma block_raw_lcm_gt {L : ℕ} (hL : 1 ≤ L) :
    (8 * L + 5) * 8 ^ L * Nat.choose (2 * L) L <
      (Finset.range (L + 1)).lcm (fun j => 8 * (L + j) + 5) := by
  let T : ℕ := (Finset.range (L + 1)).lcm (fun j => 8 * (L + j) + 5)
  let P : ℕ := ∏ j ∈ Finset.range (L + 1), (8 * (L + j) + 5)
  have hP_pos : 0 < P := Finset.prod_pos (fun j _ => by omega)
  have hT_pos : 0 < T := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    rcases h0 with ⟨j, _, hj⟩
    omega
  let Z : ℤ :=
    ∑ j ∈ Finset.range (L + 1),
      (-1 : ℤ) ^ j * (Nat.choose L j : ℤ) * ((T / (8 * (L + j) + 5) : ℕ) : ℤ)
  have hZ_cast :
      (Z : ℚ) = (T : ℚ) * (((8 : ℚ) ^ L * (Nat.factorial L : ℚ)) / (P : ℚ)) := by
    have hap := ap_partial_fraction_eight (8 * L + 5) L (by omega)
    have hprod_eq :
        (∏ j ∈ Finset.range (L + 1), ((8 * L + 5 + 8 * j : ℕ) : ℚ)) = (P : ℚ) := by
      dsimp only [P]
      push_cast
      apply Finset.prod_congr rfl
      intro j _
      ring
    rw [hprod_eq] at hap
    rw [← hap, Finset.mul_sum]
    dsimp only [Z]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
    apply Finset.sum_congr rfl
    intro j hj
    have hdvd : 8 * (L + j) + 5 ∣ T := Finset.dvd_lcm hj
    have hdiv_q :
        ((T / (8 * (L + j) + 5) : ℕ) : ℚ) = (T : ℚ) / ((8 * (L + j) + 5 : ℕ) : ℚ) :=
      Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (by omega))
    rw [hdiv_q]
    have hidx : ((8 * L + 5 + 8 * j : ℕ) : ℚ) = ((8 * (L + j) + 5 : ℕ) : ℚ) := by
      exact_mod_cast (show 8 * L + 5 + 8 * j = 8 * (L + j) + 5 by omega)
    rw [hidx]
    ring
  have hZP_q : (Z : ℚ) * (P : ℚ) = ((T * 8 ^ L * Nat.factorial L : ℕ) : ℚ) := by
    have hP_ne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hP_pos.ne'
    rw [hZ_cast]
    push_cast
    field_simp [hP_ne]
  have hZP_z : Z * (P : ℤ) = ((T * 8 ^ L * Nat.factorial L : ℕ) : ℤ) := by
    exact_mod_cast hZP_q
  have hZ_nonneg : 0 ≤ Z := by
    have h1 : (0 : ℤ) < Z * (P : ℤ) := by
      rw [hZP_z]
      exact_mod_cast Nat.mul_pos (Nat.mul_pos hT_pos (by positivity)) (Nat.factorial_pos L)
    exact le_of_lt (pos_of_mul_pos_left h1 (by exact_mod_cast hP_pos.le))
  have hP_dvd_T8F : P ∣ T * 8 ^ L * Nat.factorial L := by
    refine ⟨Z.toNat, ?_⟩
    have hz_eq : ((Z.toNat : ℕ) : ℤ) = Z := Int.toNat_of_nonneg hZ_nonneg
    have hnat : ((P * Z.toNat : ℕ) : ℤ) = ((T * 8 ^ L * Nat.factorial L : ℕ) : ℤ) := by
      push_cast
      rw [hz_eq, mul_comm]
      exact hZP_z
    exact (Int.ofNat.inj hnat).symm
  have hP_odd : Nat.Coprime P 2 := by
    dsimp only [P]
    refine Nat.Coprime.prod_left (fun j _ => ?_)
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two, Nat.two_dvd_ne_zero]
    omega
  have hP_dvd_TF : P ∣ T * Nat.factorial L := by
    have harrange : P ∣ 8 ^ L * (T * Nat.factorial L) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hP_dvd_T8F
    have hcop8 : Nat.Coprime P (8 ^ L) := by
      have h8 : 8 ^ L = 2 ^ (3 * L) := by rw [pow_mul]; norm_num
      rw [h8]
      exact hP_odd.pow_right (3 * L)
    exact hcop8.dvd_of_dvd_mul_left harrange
  have hP_le : P ≤ T * Nat.factorial L :=
    Nat.le_of_dvd (Nat.mul_pos hT_pos (Nat.factorial_pos L)) hP_dvd_TF
  have hshift_fact : ∀ k : ℕ,
      Nat.factorial L * (∏ j ∈ Finset.range k, (L + 1 + j)) = Nat.factorial (L + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih, show L + (k + 1) = (L + k) + 1 by omega,
        Nat.factorial_succ]
      ring
  have hprod_strict :
      (∏ j ∈ Finset.range L, (8 * (L + 1 + j))) <
        ∏ j ∈ Finset.range L, (8 * (L + (j + 1)) + 5) := by
    rcases Nat.exists_eq_add_one.mpr hL with ⟨m, rfl⟩
    rw [Finset.prod_range_succ', Finset.prod_range_succ']
    have htail :
        (∏ k ∈ Finset.range m, (8 * (m + 1 + 1 + (k + 1)))) ≤
          ∏ k ∈ Finset.range m, (8 * (m + 1 + (k + 1 + 1)) + 5) := by
      apply Finset.prod_le_prod
      · intro k _; omega
    have hhead : 8 * (m + 1 + 1 + 0) < 8 * (m + 1 + (0 + 1)) + 5 := by omega
    have hpos_r : 0 < ∏ k ∈ Finset.range m, (8 * (m + 1 + (k + 1 + 1)) + 5) :=
      Finset.prod_pos (fun k _ => by omega)
    calc
      (∏ k ∈ Finset.range m, (8 * (m + 1 + 1 + (k + 1)))) * (8 * (m + 1 + 1 + 0))
        ≤ (∏ k ∈ Finset.range m, (8 * (m + 1 + (k + 1 + 1)) + 5)) *
            (8 * (m + 1 + 1 + 0)) := Nat.mul_le_mul_right _ htail
      _ < (∏ k ∈ Finset.range m, (8 * (m + 1 + (k + 1 + 1)) + 5)) *
            (8 * (m + 1 + (0 + 1)) + 5) := Nat.mul_lt_mul_of_pos_left hhead hpos_r
  have hprod_8 :
      (∏ j ∈ Finset.range L, (8 * (L + 1 + j))) =
        8 ^ L * ∏ j ∈ Finset.range L, (L + 1 + j) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hP_split : P = (8 * L + 5) * ∏ j ∈ Finset.range L, (8 * (L + (j + 1)) + 5) := by
    dsimp only [P]
    rw [Finset.prod_range_succ', mul_comm]
    simp
  have hPF_gt :
      ((8 * L + 5) * 8 ^ L * Nat.choose (2 * L) L) * (Nat.factorial L * Nat.factorial L) <
        P * Nat.factorial L := by
    have hcf := Nat.choose_mul_factorial_mul_factorial (by omega : L ≤ 2 * L)
    rw [show 2 * L - L = L by omega] at hcf
    have h2L : Nat.factorial (2 * L) =
        Nat.factorial L * ∏ j ∈ Finset.range L, (L + 1 + j) := by
      simpa [show L + L = 2 * L by omega] using (hshift_fact L).symm
    have h8_2L :
        (8 * L + 5) * 8 ^ L * Nat.factorial (2 * L) =
          (8 * L + 5) * Nat.factorial L * ∏ j ∈ Finset.range L, (8 * (L + 1 + j)) := by
      rw [h2L, hprod_8]
      ring
    have h1 :
        ((8 * L + 5) * 8 ^ L * Nat.choose (2 * L) L) * (Nat.factorial L * Nat.factorial L) =
          (8 * L + 5) * 8 ^ L * Nat.factorial (2 * L) := by
      calc
        ((8 * L + 5) * 8 ^ L * Nat.choose (2 * L) L) * (Nat.factorial L * Nat.factorial L)
          = (8 * L + 5) * 8 ^ L *
              (Nat.choose (2 * L) L * Nat.factorial L * Nat.factorial L) := by ring
        _ = (8 * L + 5) * 8 ^ L * Nat.factorial (2 * L) := by rw [hcf]
    rw [h1, h8_2L, hP_split]
    have hpos_left : 0 < (8 * L + 5) * Nat.factorial L :=
      Nat.mul_pos (by omega) (Nat.factorial_pos L)
    calc
      (8 * L + 5) * Nat.factorial L * (∏ j ∈ Finset.range L, (8 * (L + 1 + j)))
        < (8 * L + 5) * Nat.factorial L *
            (∏ j ∈ Finset.range L, (8 * (L + (j + 1)) + 5)) :=
          Nat.mul_lt_mul_of_pos_left hprod_strict hpos_left
      _ = (8 * L + 5) * (∏ j ∈ Finset.range L, (8 * (L + (j + 1)) + 5)) *
            Nat.factorial L := by ring
  have hTF_gt :
      ((8 * L + 5) * 8 ^ L * Nat.choose (2 * L) L) * (Nat.factorial L * Nat.factorial L) <
        T * (Nat.factorial L * Nat.factorial L) := by
    refine lt_of_lt_of_le hPF_gt ?_
    calc
      P * Nat.factorial L ≤ (T * Nat.factorial L) * Nat.factorial L :=
        Nat.mul_le_mul_right _ hP_le
      _ = T * (Nat.factorial L * Nat.factorial L) := by ring
  exact Nat.lt_of_mul_lt_mul_right hTF_gt

private lemma block_raw_lcm_le_mul_bbpBlockFiveFiveLcm (L : ℕ) :
    (Finset.range (L + 1)).lcm (fun j => 8 * (L + j) + 5) ≤
      (16 * L + 5) * bbpBlockFiveFiveLcm L := by
  let E : ℕ := Nat.log 5 (16 * L + 5)
  have hB_pos : 0 < bbpBlockFiveFiveLcm L := by
    unfold bbpBlockFiveFiveLcm
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    rcases h0 with ⟨m, _, hm⟩
    exact (stripFiveNat_pos (by omega)).ne' hm
  have hdvd :
      (Finset.range (L + 1)).lcm (fun j => 8 * (L + j) + 5) ∣
        5 ^ E * bbpBlockFiveFiveLcm L := by
    refine Finset.lcm_dvd (fun j hj => ?_)
    have hjL : j ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rcases exists_pow_five_mul_stripFiveNat (8 * (L + j) + 5) with ⟨e, he⟩
    have hs_pos : 0 < stripFiveNat (8 * (L + j) + 5) := stripFiveNat_pos (by omega)
    have h5e_le : 5 ^ e ≤ 16 * L + 5 := by
      have h1 : 5 ^ e ≤ 5 ^ e * stripFiveNat (8 * (L + j) + 5) :=
        Nat.le_mul_of_pos_right _ hs_pos
      rw [← he] at h1
      omega
    have heE : e ≤ E := Nat.le_log_of_pow_le (by norm_num) h5e_le
    have h5_dvd : 5 ^ e ∣ 5 ^ E := Nat.pow_dvd_pow 5 heE
    have hmem : L + j ∈ Finset.Icc L (2 * L) := by
      rw [Finset.mem_Icc]
      omega
    have hs_dvd : stripFiveNat (8 * (L + j) + 5) ∣ bbpBlockFiveFiveLcm L :=
      Finset.dvd_lcm hmem
    rw [he]
    exact Nat.mul_dvd_mul h5_dvd hs_dvd
  have hle1 :
      (Finset.range (L + 1)).lcm (fun j => 8 * (L + j) + 5) ≤
        5 ^ E * bbpBlockFiveFiveLcm L :=
    Nat.le_of_dvd (Nat.mul_pos (by positivity) hB_pos) hdvd
  have h5E_le : 5 ^ E ≤ 16 * L + 5 := Nat.pow_log_le_self 5 (by omega)
  exact le_trans hle1 (Nat.mul_le_mul_right _ h5E_le)

/-- **Elementary PNT-free block modulus bound (`16^L < 2 * B_L`):** for every `L : ℕ`, twice
`bbpBlockFiveFiveLcm L` strictly exceeds `16^L`. -/
theorem sixteen_pow_lt_two_mul_bbpBlockFiveFiveLcm (L : ℕ) :
    16 ^ L < 2 * bbpBlockFiveFiveLcm L := by
  by_cases hL : L = 0
  · subst hL
    have h5 : stripFiveNat 5 = 1 := by decide
    have hB0 : bbpBlockFiveFiveLcm 0 = 1 := by
      unfold bbpBlockFiveFiveLcm
      simp [h5]
    omega
  · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL
    have hcb : 2 ^ L ≤ Nat.choose (2 * L) L := by
      have h1 := centralBinom_ge_two_mul_three_pow hL1
      have h2 : 2 ^ (L - 1) ≤ 3 ^ (L - 1) := Nat.pow_le_pow_left (by norm_num) _
      calc
        2 ^ L = 2 * 2 ^ (L - 1) := by
          have heq : L = (L - 1) + 1 := by omega
          conv_lhs => rw [heq, pow_succ']
        _ ≤ 2 * 3 ^ (L - 1) := Nat.mul_le_mul_left 2 h2
        _ ≤ Nat.choose (2 * L) L := h1
    have h16 : 8 ^ L * 2 ^ L = 16 ^ L := by
      rw [← Nat.mul_pow]
    have hraw := block_raw_lcm_gt hL1
    have hstrip := block_raw_lcm_le_mul_bbpBlockFiveFiveLcm L
    have hchain : (8 * L + 5) * 16 ^ L < (16 * L + 5) * bbpBlockFiveFiveLcm L := by
      calc
        (8 * L + 5) * 16 ^ L = (8 * L + 5) * (8 ^ L * 2 ^ L) := by rw [h16]
        _ ≤ (8 * L + 5) * (8 ^ L * Nat.choose (2 * L) L) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcb)
        _ = (8 * L + 5) * 8 ^ L * Nat.choose (2 * L) L := by ring
        _ < (Finset.range (L + 1)).lcm (fun j => 8 * (L + j) + 5) := hraw
        _ ≤ (16 * L + 5) * bbpBlockFiveFiveLcm L := hstrip
    have hmul : (16 * L + 5) * 16 ^ L < (16 * L + 5) * (2 * bbpBlockFiveFiveLcm L) := by
      have h2 : (16 * L + 5) * 16 ^ L ≤ 2 * ((8 * L + 5) * 16 ^ L) := by
        have : 16 * L + 5 ≤ 2 * (8 * L + 5) := by omega
        calc
          (16 * L + 5) * 16 ^ L ≤ (2 * (8 * L + 5)) * 16 ^ L := Nat.mul_le_mul_right _ this
          _ = 2 * ((8 * L + 5) * 16 ^ L) := by ring
      calc
        (16 * L + 5) * 16 ^ L ≤ 2 * ((8 * L + 5) * 16 ^ L) := h2
        _ < 2 * ((16 * L + 5) * bbpBlockFiveFiveLcm L) :=
          Nat.mul_lt_mul_of_pos_left hchain (by norm_num)
        _ = (16 * L + 5) * (2 * bbpBlockFiveFiveLcm L) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul

private lemma twentyFour_pow_ge_mul_sixteen_pow {L : ℕ} (hL : 15 ≤ L) :
    290 * 16 ^ (L - 1) ≤ 24 ^ (L - 1) ∧ 16 * L * 16 ^ (L - 1) ≤ 24 ^ (L - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hL
  induction d with
  | zero =>
    constructor <;> norm_num
  | succ d ih =>
    rcases ih (by omega) with ⟨ih1, ih2⟩
    have hsub : 15 + (d + 1) - 1 = (15 + d - 1) + 1 := by omega
    rw [hsub, pow_succ', pow_succ']
    constructor
    · calc
        290 * (16 * 16 ^ (15 + d - 1)) = 16 * (290 * 16 ^ (15 + d - 1)) := by ring
        _ ≤ 24 * 24 ^ (15 + d - 1) := Nat.mul_le_mul (by norm_num) ih1
    · have hlin : 16 * (15 + (d + 1)) * 16 ≤ 24 * (16 * (15 + d)) := by omega
      calc
        16 * (15 + (d + 1)) * (16 * 16 ^ (15 + d - 1))
          = (16 * (15 + (d + 1)) * 16) * 16 ^ (15 + d - 1) := by ring
        _ ≤ (24 * (16 * (15 + d))) * 16 ^ (15 + d - 1) := Nat.mul_le_mul_right _ hlin
        _ = 24 * (16 * (15 + d) * 16 ^ (15 + d - 1)) := by ring
        _ ≤ 24 * 24 ^ (15 + d - 1) := Nat.mul_le_mul_left 24 ih2

/-- **Quantitative window-scale block modulus bound (`L ≥ 15`):** for every `L ≥ 15` (covering all
anchors `r ≥ 2`, where `L_r ≥ 15`), `bbpBlockFiveFiveLcm L` strictly exceeds both `145 * 16^L` and
`8 * L * 16^L`. -/
theorem bbpBlockFiveFiveLcm_gt_window_scale (L : ℕ) (hL : 15 ≤ L) :
    145 * 16 ^ L < bbpBlockFiveFiveLcm L ∧ 8 * L * 16 ^ L < bbpBlockFiveFiveLcm L := by
  have hL1 : 1 ≤ L := by omega
  have hcb := centralBinom_ge_two_mul_three_pow hL1
  have h8_24 : 8 ^ L * (2 * 3 ^ (L - 1)) = 16 * 24 ^ (L - 1) := by
    have heq : L = (L - 1) + 1 := by omega
    conv_lhs => rw [heq, pow_succ']
    have hmul : 8 ^ (L - 1) * 3 ^ (L - 1) = 24 ^ (L - 1) := by
      rw [← Nat.mul_pow]
    calc
      8 * 8 ^ (L - 1) * (2 * 3 ^ (L - 1))
        = 16 * (8 ^ (L - 1) * 3 ^ (L - 1)) := by ring
      _ = 16 * 24 ^ (L - 1) := by rw [hmul]
  have hraw := block_raw_lcm_gt hL1
  have hstrip := block_raw_lcm_le_mul_bbpBlockFiveFiveLcm L
  have hbase : (8 * L + 5) * (16 * 24 ^ (L - 1)) < (16 * L + 5) * bbpBlockFiveFiveLcm L := by
    calc
      (8 * L + 5) * (16 * 24 ^ (L - 1))
        = (8 * L + 5) * (8 ^ L * (2 * 3 ^ (L - 1))) := by rw [h8_24]
      _ ≤ (8 * L + 5) * (8 ^ L * Nat.choose (2 * L) L) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcb)
      _ = (8 * L + 5) * 8 ^ L * Nat.choose (2 * L) L := by ring
      _ < (Finset.range (L + 1)).lcm (fun j => 8 * (L + j) + 5) := hraw
      _ ≤ (16 * L + 5) * bbpBlockFiveFiveLcm L := hstrip
  rcases twentyFour_pow_ge_mul_sixteen_pow hL with ⟨h290, h16L⟩
  have h16_split : 16 ^ L = 16 * 16 ^ (L - 1) := by
    have heq : L = (L - 1) + 1 := by omega
    conv_lhs => rw [heq, pow_succ']
  constructor
  · have hmul : (16 * L + 5) * (145 * 16 ^ L) < (16 * L + 5) * bbpBlockFiveFiveLcm L := by
      refine lt_of_le_of_lt ?_ hbase
      rw [h16_split]
      have h1 : 16 * L + 5 ≤ 2 * (8 * L + 5) := by omega
      calc
        (16 * L + 5) * (145 * (16 * 16 ^ (L - 1)))
          ≤ (2 * (8 * L + 5)) * (145 * (16 * 16 ^ (L - 1))) := Nat.mul_le_mul_right _ h1
        _ = (8 * L + 5) * (16 * (290 * 16 ^ (L - 1))) := by ring
        _ ≤ (8 * L + 5) * (16 * 24 ^ (L - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 16 h290)
    exact Nat.lt_of_mul_lt_mul_left hmul
  · have hmul : (16 * L + 5) * (8 * L * 16 ^ L) < (16 * L + 5) * bbpBlockFiveFiveLcm L := by
      refine lt_of_le_of_lt ?_ hbase
      rw [h16_split]
      have h1 : 16 * L + 5 ≤ 2 * (8 * L + 5) := by omega
      calc
        (16 * L + 5) * (8 * L * (16 * 16 ^ (L - 1)))
          ≤ (2 * (8 * L + 5)) * (8 * L * (16 * 16 ^ (L - 1))) := Nat.mul_le_mul_right _ h1
        _ = (8 * L + 5) * (16 * (16 * L * 16 ^ (L - 1))) := by ring
        _ ≤ (8 * L + 5) * (16 * 24 ^ (L - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 16 h16L)
    exact Nat.lt_of_mul_lt_mul_left hmul

/-! ## Part 3: Single-series global multi-anchor block-steering obstruction (`Outcome (b)`) -/

/-- Denominator-cutoff rational prefix `T_r(M)` of an arbitrary coefficient sequence `M : ℕ → ℚ`
at `q_r = 5^(2r), N_r = (q_r - 1) / 8`, agreeing definitionally with `bbpCutoffPrefixRat r` when
`M = bbpCoeffRat`. -/
@[expose] def seqCutoffPrefixRat (M : ℕ → ℚ) (r : ℕ) : ℚ :=
  let N := (5 ^ (2 * r) - 1) / 8
  (∑ m ∈ Finset.range N, (16 : ℚ) ^ (N - m) * M m) + 4 / (5 : ℚ) ^ (2 * r)

/-- Arithmetic `5`-adic primary direction `a_r(M) ∈ {0, ..., 5^(2r) - 1}` of
`seqCutoffPrefixRat M r`, agreeing definitionally with `bbpPrimaryDir r` when `M = bbpCoeffRat`.
Total for all `M, r`, with `5`-adic residue semantics when
`¬ 5 ∣ (((5 : ℚ) ^ (2 * r)) * seqCutoffPrefixRat M r).den` (established for
`globalCrossAnchorCoeff` in `globalCrossAnchor_shadowMeas_congruence_and_primaryDir`). -/
@[expose] def seqPrimaryDir (M : ℕ → ℚ) (r : ℕ) : ℕ :=
  let q := ((5 : ℚ) ^ (2 * r)) * seqCutoffPrefixRat M r
  ((q.num : ZMod (5 ^ (2 * r))) * ((q.den : ZMod (5 ^ (2 * r))))⁻¹).val

private def anchor5 (r : ℕ) : ℕ := (5 ^ (2 * r) - 1) / 8

private def windowLen5 (r : ℕ) : ℕ := anchor5 r / 5

private lemma anchor5_succ (r : ℕ) : anchor5 (r + 1) = 25 * anchor5 r + 3 := by
  have h0 := bbpAnchor5_eq r
  have h1 := bbpAnchor5_eq (r + 1)
  have hpow : 5 ^ (2 * (r + 1)) = 25 * 5 ^ (2 * r) := by
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]
    ring
  unfold anchor5
  omega

private lemma anchor5_eq_five_mul_windowLen5_add_three {r : ℕ} (hr : 1 ≤ r) :
    anchor5 r = 5 * windowLen5 r + 3 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction t with
  | zero =>
    decide
  | succ t _ =>
    rw [show 1 + (t + 1) = (1 + t) + 1 by omega]
    unfold windowLen5
    rw [anchor5_succ (1 + t)]
    omega

private lemma windowLen5_succ {r : ℕ} (hr : 1 ≤ r) :
    windowLen5 (r + 1) = 5 * anchor5 r := by
  have _ := hr
  unfold windowLen5
  rw [anchor5_succ r]
  omega

private lemma anchor5_ge_seventy_eight {r : ℕ} (hr : 2 ≤ r) : 78 ≤ anchor5 r := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 2 + (t + 1) = (2 + t) + 1 by omega, anchor5_succ]
    omega

private lemma windowLen5_ge_fifteen {r : ℕ} (hr : 2 ≤ r) : 15 ≤ windowLen5 r := by
  have hN := anchor5_ge_seventy_eight hr
  unfold windowLen5
  omega

private lemma windowLen5_mono {r₁ r₂ : ℕ} (h1 : 1 ≤ r₁) (hle : r₁ ≤ r₂) :
    windowLen5 r₁ ≤ windowLen5 r₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (by omega)
    rw [show r₁ + (d + 1) = (r₁ + d) + 1 by omega, windowLen5_succ (by omega)]
    have hN := anchor5_eq_five_mul_windowLen5_add_three (r := r₁ + d) (by omega)
    omega

private lemma stage_lt_windowLen5 (t : ℕ) : t < windowLen5 (t + 2) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show t + 1 + 2 = (t + 2) + 1 by omega, windowLen5_succ (by omega)]
    have hN := anchor5_eq_five_mul_windowLen5_add_three (r := t + 2) (by omega)
    rw [hN]
    omega

private lemma two_mul_windowLen5_lt_anchor5_sub_half {r : ℕ} (hr : 2 ≤ r) :
    2 * windowLen5 r < anchor5 r - anchor5 r / 2 ∧
      2 * windowLen5 r < windowLen5 (r + 1) := by
  have hN := anchor5_eq_five_mul_windowLen5_add_three (r := r) (by omega)
  have hL := windowLen5_ge_fifteen hr
  have hnext := windowLen5_succ (r := r) (by omega)
  omega

/-- Recursive prefix LCM `lcm(d 0, ..., d k)` for computable block-residue construction. -/
@[expose] def prefixLcm (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => d 0
  | k + 1 => Nat.lcm (prefixLcm d k) (d (k + 1))

private lemma prefixLcm_pos (d : ℕ → ℕ) (K : ℕ) (hd : ∀ i ≤ K, 0 < d i) :
    0 < prefixLcm d K := by
  induction K with
  | zero => exact hd 0 (le_refl 0)
  | succ k ih =>
    unfold prefixLcm
    exact Nat.lcm_pos (ih (fun i hi => hd i (by omega))) (hd (k + 1) (le_refl _))

private lemma prefixLcm_eq_finset_lcm (d : ℕ → ℕ) (K : ℕ) :
    prefixLcm d K = (Finset.range (K + 1)).lcm d := by
  induction K with
  | zero => simp [prefixLcm]
  | succ k ih =>
    rw [Finset.range_add_one, Finset.lcm_insert]
    change Nat.lcm (prefixLcm d k) (d (k + 1)) = Nat.lcm (d (k + 1)) ((Finset.range (k + 1)).lcm d)
    rw [ih, Nat.lcm_comm]

/-- Computable Bézout grid-residue solver (total for all `d, a, K, z`): when
`∀ i ≤ K, 0 < d i ∧ Nat.Coprime (a i) (d i)` (`solvePrefixLcm_spec`), produces
`u_0 ∈ [d_0, 2 * d_0)` and `u_i ∈ [0, d_i)` (`1 ≤ i ≤ K`) whose weighted fractions
`∑_{i=0}^K (a_i * u_i) / d_i` hit `z / prefixLcm d K` modulo `ℤ`. -/
@[expose] def solvePrefixLcm (d a : ℕ → ℕ) : ℕ → ℤ → (ℕ → ℕ)
  | 0, z => fun i =>
      if i = 0 then d 0 + ((z * Nat.gcdA (a 0) (d 0)) % (d 0 : ℤ)).toNat else 0
  | k + 1, z =>
      let B₀ := prefixLcm d k
      let α := Nat.gcdA B₀ (d (k + 1))
      let β := Nat.gcdB B₀ (d (k + 1))
      let prev := solvePrefixLcm d a k (z * β)
      let uk := (((z * α) * Nat.gcdA (a (k + 1)) (d (k + 1))) % (d (k + 1) : ℤ)).toNat
      fun i => if i = k + 1 then uk else prev i

private lemma mod_toNat_bounds_and_div_int {a d : ℕ} (hd : 0 < d) (hcop : Nat.Coprime a d)
    (w : ℤ) :
    let r := ((w * Nat.gcdA a d) % (d : ℤ)).toNat
    r < d ∧ ∃ q : ℤ, ((a * r : ℕ) : ℚ) / (d : ℚ) - (w : ℚ) / (d : ℚ) = (q : ℚ) := by
  intro r
  have hd_z : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hmod_nonneg : 0 ≤ (w * Nat.gcdA a d) % (d : ℤ) := Int.emod_nonneg _ hd_z.ne'
  have hmod_lt : (w * Nat.gcdA a d) % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos _ hd_z
  have hr_cast : (r : ℤ) = (w * Nat.gcdA a d) % (d : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hr_lt : r < d := by exact_mod_cast (hr_cast.trans_lt hmod_lt)
  refine ⟨hr_lt, ?_⟩
  have hbez := Nat.gcd_eq_gcd_ab a d
  rw [hcop.gcd_eq_one] at hbez
  have hdiv_mod := Int.emod_add_mul_ediv (w * Nat.gcdA a d) (d : ℤ)
  let q_div : ℤ := (w * Nat.gcdA a d) / (d : ℤ)
  have hr_eq : (r : ℤ) = w * Nat.gcdA a d - (d : ℤ) * q_div := by
    dsimp only [q_div]
    linarith [hr_cast, hdiv_mod]
  let m_int : ℤ := -(w * Nat.gcdB a d + (a : ℤ) * q_div)
  refine ⟨m_int, ?_⟩
  have hnum : ((a * r : ℕ) : ℤ) - w = (d : ℤ) * m_int := by
    push_cast
    rw [hr_eq]
    dsimp only [m_int]
    have hw_one : w * 1 = w * ((a : ℤ) * Nat.gcdA a d + (d : ℤ) * Nat.gcdB a d) :=
      congrArg (w * ·) (by simpa using hbez)
    linarith [hw_one]
  have hd_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [← sub_div, div_eq_iff hd_q]
  exact_mod_cast (by linarith [hnum] : ((a * r : ℕ) : ℤ) - w = m_int * (d : ℤ))

private lemma solvePrefixLcm_spec (d a : ℕ → ℕ) (K : ℕ)
    (hd : ∀ i ≤ K, 0 < d i) (hcop : ∀ i ≤ K, Nat.Coprime (a i) (d i)) (z : ℤ) :
    let u := solvePrefixLcm d a K z
    (d 0 ≤ u 0 ∧ u 0 < 2 * d 0) ∧
      (∀ i, 1 ≤ i → i ≤ K → u i < d i) ∧
      ∃ M : ℤ,
        (∑ i ∈ Finset.range (K + 1), ((a i * u i : ℕ) : ℚ) / (d i : ℚ)) -
          (z : ℚ) / (prefixLcm d K : ℚ) = (M : ℚ) := by
  induction K generalizing z with
  | zero =>
    intro u
    rcases mod_toNat_bounds_and_div_int (hd 0 (le_refl 0)) (hcop 0 (le_refl 0)) z with
      ⟨hr_lt, q, hq⟩
    have hu0 : u 0 = d 0 + ((z * Nat.gcdA (a 0) (d 0)) % (d 0 : ℤ)).toNat := by
      simp [u, solvePrefixLcm]
    refine ⟨⟨by omega, by omega⟩, fun i hi1 hi0 => by omega, q + (a 0 : ℤ), ?_⟩
    rw [Finset.sum_range_one]
    simp only [prefixLcm]
    rw [hu0]
    have hd0_q : (d 0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hd 0 (le_refl 0)).ne'
    have hsplit :
        ((a 0 * (d 0 + ((z * Nat.gcdA (a 0) (d 0)) % (d 0 : ℤ)).toNat) : ℕ) : ℚ) / (d 0 : ℚ) =
          (a 0 : ℚ) +
            ((a 0 * ((z * Nat.gcdA (a 0) (d 0)) % (d 0 : ℤ)).toNat : ℕ) : ℚ) / (d 0 : ℚ) := by
      push_cast
      field_simp [hd0_q]
    rw [hsplit]
    push_cast at hq ⊢
    linarith [hq]
  | succ k ih =>
    intro u
    let B₀ := prefixLcm d k
    let d₁ := d (k + 1)
    let α := Nat.gcdA B₀ d₁
    let β := Nat.gcdB B₀ d₁
    have hB₀_pos : 0 < B₀ := prefixLcm_pos d k (fun i hi => hd i (by omega))
    have hd₁_pos : 0 < d₁ := hd (k + 1) (le_refl _)
    rcases ih (fun i hi => hd i (by omega)) (fun i hi => hcop i (by omega)) (z * β) with
      ⟨hprev0, hprev_lt, M₀, hM₀⟩
    rcases mod_toNat_bounds_and_div_int hd₁_pos (hcop (k + 1) (le_refl _)) (z * α) with
      ⟨huk_lt, M₁, hM₁⟩
    let prev := solvePrefixLcm d a k (z * β)
    let uk := (((z * α) * Nat.gcdA (a (k + 1)) d₁) % (d₁ : ℤ)).toNat
    have hu_eq (i : ℕ) : u i = if i = k + 1 then uk else prev i := rfl
    refine ⟨?_, ?_, M₀ + M₁, ?_⟩
    · have hu0 : u 0 = prev 0 := by rw [hu_eq 0]; simp
      rw [hu0]
      exact hprev0
    · intro i hi1 hik
      rw [hu_eq i]
      split_ifs with heq
      · subst heq
        exact huk_lt
      · exact hprev_lt i hi1 (by omega)
    · rw [Finset.sum_range_succ]
      have hsum_prev :
          (∑ i ∈ Finset.range (k + 1), ((a i * u i : ℕ) : ℚ) / (d i : ℚ)) =
            ∑ i ∈ Finset.range (k + 1), ((a i * prev i : ℕ) : ℚ) / (d i : ℚ) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i ≠ k + 1 := by
          have := Finset.mem_range.mp hi
          omega
        rw [hu_eq i]
        simp only [hne, ↓reduceIte]
      have hlast : u (k + 1) = uk := by
        rw [hu_eq (k + 1)]
        simp only [↓reduceIte]
      rw [hsum_prev, hlast]
      let B₁ := prefixLcm d (k + 1)
      have hB₁_def : B₁ = Nat.lcm B₀ d₁ := rfl
      have hB₁_pos : 0 < B₁ := Nat.lcm_pos hB₀_pos hd₁_pos
      have hlcm_split :
          (z : ℚ) / (B₁ : ℚ) =
            ((z * β : ℤ) : ℚ) / (B₀ : ℚ) + ((z * α : ℤ) : ℚ) / (d₁ : ℚ) := by
        let g := Nat.gcd B₀ d₁
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₁ hB₀_pos
        have hbez := Nat.gcd_eq_gcd_ab B₀ d₁
        have hgm : g * B₁ = B₀ * d₁ := Nat.gcd_mul_lcm B₀ d₁
        have hB₀_q : (B₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hB₀_pos.ne'
        have hd₁_q : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁_pos.ne'
        have hB₁_q : (B₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hB₁_pos.ne'
        have hg_q : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
        have hbez_q : (g : ℚ) = (B₀ : ℚ) * (α : ℚ) + (d₁ : ℚ) * (β : ℚ) := by
          exact_mod_cast hbez
        have hgm_q : (g : ℚ) * (B₁ : ℚ) = (B₀ : ℚ) * (d₁ : ℚ) := by
          exact_mod_cast hgm
        rw [div_add_div _ _ hB₀_q hd₁_q, div_eq_div_iff hB₁_q (mul_ne_zero hB₀_q hd₁_q)]
        push_cast
        apply mul_left_cancel₀ hg_q
        calc
          (g : ℚ) * ((z : ℚ) * ((B₀ : ℚ) * (d₁ : ℚ)))
            = (z : ℚ) * (g : ℚ) * ((B₀ : ℚ) * (d₁ : ℚ)) := by ring
          _ = (z : ℚ) * ((B₀ : ℚ) * (α : ℚ) + (d₁ : ℚ) * (β : ℚ)) *
                ((g : ℚ) * (B₁ : ℚ)) := by rw [← hgm_q, hbez_q]
          _ = (g : ℚ) * (((z : ℚ) * (β : ℚ) * (d₁ : ℚ) +
                (B₀ : ℚ) * ((z : ℚ) * (α : ℚ))) * (B₁ : ℚ)) := by ring
      change (∑ i ∈ Finset.range (k + 1), ((a i * prev i : ℕ) : ℚ) / (d i : ℚ)) +
          ((a (k + 1) * uk : ℕ) : ℚ) / (d₁ : ℚ) - (z : ℚ) / (B₁ : ℚ) = ((M₀ + M₁ : ℤ) : ℚ)
      rw [hlcm_split]
      change (∑ i ∈ Finset.range (k + 1), ((a i * prev i : ℕ) : ℚ) / (d i : ℚ)) -
          ((z * β : ℤ) : ℚ) / (B₀ : ℚ) = (M₀ : ℚ) at hM₀
      change ((a (k + 1) * uk : ℕ) : ℚ) / (d₁ : ℚ) - ((z * α : ℤ) : ℚ) / (d₁ : ℚ) = (M₁ : ℚ) at hM₁
      push_cast at hM₀ hM₁ ⊢
      linarith [hM₀, hM₁]

/-- Single-anchor block-steering perturbation supported on `[L_r, 2 * L_r]` (`r ≥ 2`). -/
@[expose] def blockStepPerturb (r : ℕ) (M_prev : ℕ → ℚ) : ℕ → ℚ :=
  let N := (5 ^ (2 * r) - 1) / 8
  let L := N / 5
  let k := N / 2
  let β := seqAccelShadowRat (seqPrefixFromCoeff M_prev) N k
  let B := bbpBlockFiveFiveLcm L
  let m_near : ℤ := ⌊(B : ℚ) * β + 1 / 2⌋
  let d : ℕ → ℕ := fun i => stripFiveNat (8 * (L + i) + 5)
  let a : ℕ → ℕ := fun i => 5 * 16 ^ (N - (L + i))
  let u := solvePrefixLcm d a L (-m_near)
  fun m =>
    if L ≤ m ∧ m ≤ 2 * L then
      ((5 * u (m - L) : ℕ) : ℚ) / (stripFiveNat (8 * m + 5) : ℚ)
    else 0

/-- Cumulative finite-stage perturbation across anchors `2, ..., t + 1`. -/
@[expose] def stagePerturb : ℕ → (ℕ → ℚ)
  | 0 => fun _ => 0
  | t + 1 =>
      let prev := stagePerturb t
      let step := blockStepPerturb (t + 2) (fun m => bbpCoeffRat m + prev m)
      fun m => prev m + step m

/-- **Single global multi-anchor rational coefficient sequence (`Outcome (b)`):**
recursively adds disjoint `[L_r, 2 * L_r]` (`r ≥ 2`) block-steering perturbations to `bbpCoeffRat`,
stabilizing for index `m` by stage `m`. -/
@[expose] def globalCrossAnchorCoeff (m : ℕ) : ℚ :=
  bbpCoeffRat m + stagePerturb m m

private lemma blockStepPerturb_eq_zero_outside (r : ℕ) (M_prev : ℕ → ℚ) {m : ℕ}
    (hm : m < windowLen5 r ∨ 2 * windowLen5 r < m) :
    blockStepPerturb r M_prev m = 0 := by
  have hnot : ¬ (windowLen5 r ≤ m ∧ m ≤ 2 * windowLen5 r) := by omega
  change (if windowLen5 r ≤ m ∧ m ≤ 2 * windowLen5 r then _ else 0) = 0
  simp only [hnot, ↓reduceIte]

private lemma stagePerturb_eq_of_lt_windowLen5 {t m : ℕ} (hm : m < windowLen5 (t + 2)) :
    ∀ s ≥ t, stagePerturb s m = stagePerturb t m := by
  intro s hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (by omega)
    rw [show t + (d + 1) = (t + d) + 1 by omega]
    have hle : windowLen5 (t + 2) ≤ windowLen5 ((t + d) + 2) :=
      windowLen5_mono (by omega) (by omega)
    have hzero : blockStepPerturb ((t + d) + 2)
        (fun x => bbpCoeffRat x + stagePerturb (t + d) x) m = 0 :=
      blockStepPerturb_eq_zero_outside _ _ (Or.inl (lt_of_lt_of_le hm hle))
    change stagePerturb (t + d) m +
      blockStepPerturb ((t + d) + 2) (fun x => bbpCoeffRat x + stagePerturb (t + d) x) m =
      stagePerturb t m
    rw [hzero, add_zero, hprev]

private lemma globalCrossAnchorCoeff_eq_stage (t : ℕ) {m : ℕ} (hm : m < windowLen5 (t + 2)) :
    globalCrossAnchorCoeff m = bbpCoeffRat m + stagePerturb t m := by
  unfold globalCrossAnchorCoeff
  congr 1
  let M := max m t
  have hMm : stagePerturb M m = stagePerturb m m :=
    stagePerturb_eq_of_lt_windowLen5 (stage_lt_windowLen5 m) M (le_max_left m t)
  have hMt : stagePerturb M m = stagePerturb t m :=
    stagePerturb_eq_of_lt_windowLen5 hm M (le_max_right m t)
  exact hMm.symm.trans hMt

private def FiveDivAt (s : ℕ) (x : ℚ) : Prop :=
  ¬ 5 ∣ x.den ∧ ((5 : ℤ) ^ s) ∣ x.num

private lemma fiveDivAt_zero (s : ℕ) : FiveDivAt s 0 :=
  ⟨by norm_num, dvd_zero _⟩

private lemma fiveDivAt_add {s : ℕ} {x y : ℚ} (hx : FiveDivAt s x) (hy : FiveDivAt s y) :
    FiveDivAt s (x + y) := by
  have hp : Nat.Prime 5 := by norm_num
  have hden : ¬ 5 ∣ (x + y).den :=
    fun h => (hp.dvd_mul.mp (dvd_trans h (Rat.add_den_dvd x y))).elim hx.1 hy.1
  refine ⟨hden, ?_⟩
  have hclear :
      (x + y).num * ((x.den * y.den : ℕ) : ℤ) =
        (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)) * ((x + y).den : ℤ) := by
    have hx_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
    have hy_ne : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.pos.ne'
    have hxy_ne : ((x + y).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x + y).pos.ne'
    have hrat :
        (((x + y).num : ℚ) / ((x + y).den : ℚ)) =
          ((x.num : ℚ) / (x.den : ℚ)) + ((y.num : ℚ) / (y.den : ℚ)) := by
      simp only [Rat.num_div_den]
    have hmul_q :
        ((x + y).num : ℚ) * ((x.den : ℚ) * (y.den : ℚ)) =
          ((x.num : ℚ) * (y.den : ℚ) + (y.num : ℚ) * (x.den : ℚ)) * ((x + y).den : ℚ) := by
      field_simp [hx_ne, hy_ne, hxy_ne] at hrat
      linarith
    exact_mod_cast hmul_q
  have hdvd_rhs :
      ((5 : ℤ) ^ s) ∣ (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)) * ((x + y).den : ℤ) :=
    dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left hx.2 _) (dvd_mul_of_dvd_left hy.2 _)) _
  rw [← hclear] at hdvd_rhs
  have hnd_prod : ¬ 5 ∣ x.den * y.den :=
    fun h => (hp.dvd_mul.mp h).elim hx.1 hy.1
  have hcop : IsCoprime ((5 : ℤ) ^ s) ((x.den * y.den : ℕ) : ℤ) := by
    exact_mod_cast ((hp.coprime_iff_not_dvd.mpr hnd_prod).pow_left s)
  exact hcop.dvd_of_dvd_mul_right hdvd_rhs

private lemma fiveDivAt_sum {ι : Type*} (s : ℕ) (S : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ S, FiveDivAt s (f i)) : FiveDivAt s (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using fiveDivAt_zero s
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact fiveDivAt_add (hf a (Finset.mem_insert_self a S))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma fiveDivAt_div_coprime_five (s : ℕ) (a : ℤ) (u : ℕ) (hu0 : 0 < u)
    (hu_nd : ¬ 5 ∣ u) (hdvd : ((5 : ℤ) ^ s) ∣ a) :
    FiveDivAt s ((a : ℚ) / (u : ℚ)) := by
  have hp : Nat.Prime 5 := by norm_num
  have hden_dvd : ((a : ℚ) / (u : ℚ)).den ∣ u := den_div_int_nat_dvd a hu0.ne'
  refine ⟨fun h => hu_nd (dvd_trans h hden_dvd), ?_⟩
  set w : ℚ := (a : ℚ) / (u : ℚ)
  have hu_q : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu0.ne'
  have hw_q : (w.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w.pos.ne'
  have hrat : (w.num : ℚ) / (w.den : ℚ) = (a : ℚ) / (u : ℚ) := Rat.num_div_den w
  have hmul_q : (w.num : ℚ) * (u : ℚ) = (a : ℚ) * (w.den : ℚ) := by
    field_simp [hu_q, hw_q] at hrat
    linarith
  have hclear : w.num * (u : ℤ) = a * (w.den : ℤ) := by exact_mod_cast hmul_q
  have hdvd_prod : ((5 : ℤ) ^ s) ∣ w.num * (u : ℤ) := by
    rw [hclear]
    exact dvd_mul_of_dvd_left hdvd _
  have hcop : IsCoprime ((5 : ℤ) ^ s) (u : ℤ) := by
    exact_mod_cast ((hp.coprime_iff_not_dvd.mpr hu_nd).pow_left s)
  exact hcop.dvd_of_dvd_mul_right hdvd_prod

private lemma coprime_five_mul_sixteen_pow_stripFiveNat (e x : ℕ) (hx_odd : x % 2 = 1) :
    Nat.Coprime (5 * 16 ^ e) (stripFiveNat x) := by
  have hx_pos : 0 < x := by omega
  have hcop5 : Nat.Coprime 5 (stripFiveNat x) := (coprime_stripFiveNat_five hx_pos).symm
  have hs_odd : Odd (stripFiveNat x) := by
    have hx_o : Odd x := Nat.odd_iff.mpr hx_odd
    exact Odd.of_dvd_nat hx_o (stripFiveNat_dvd x)
  have hcop2 : Nat.Coprime 2 (stripFiveNat x) := (Nat.coprime_two_right.mpr hs_odd).symm
  have h16 : 16 ^ e = 2 ^ (4 * e) := by rw [pow_mul]; norm_num
  rw [h16]
  exact hcop5.mul_left (hcop2.pow_left (4 * e))

private lemma blockStepPerturb_spec {r : ℕ} (hr : 2 ≤ r) (M_prev : ℕ → ℚ) :
    let N := anchor5 r
    let L := windowLen5 r
    let k := N / 2
    let B := bbpBlockFiveFiveLcm L
    let β := seqAccelShadowRat (seqPrefixFromCoeff M_prev) N k
    let step := blockStepPerturb r M_prev
    (5 ≤ step L ∧ step L < 10) ∧
      (∀ m, 0 ≤ step m ∧ step m < 10) ∧
      (∀ m, FiveDivAt 1 (step m)) ∧
      (∀ m, FiveClearedBy (bbpCommonPrimeToFiveLcm m) (step m)) ∧
      ∃ J : ℤ,
        |(β + ∑ m ∈ Finset.Icc L (2 * L), (16 : ℚ) ^ (N - m) * step m) - (J : ℚ)| ≤
          1 / (2 * (B : ℚ)) := by
  have _ := hr
  intro N L k B β step
  set m_near : ℤ := ⌊(B : ℚ) * β + 1 / 2⌋
  set d : ℕ → ℕ := fun i => stripFiveNat (8 * (L + i) + 5)
  set a : ℕ → ℕ := fun i => 5 * 16 ^ (N - (L + i))
  set u := solvePrefixLcm d a L (-m_near)
  have hd_pos : ∀ i ≤ L, 0 < d i := fun i _ => stripFiveNat_pos (by omega)
  have ha_cop : ∀ i ≤ L, Nat.Coprime (a i) (d i) := fun i _ =>
    coprime_five_mul_sixteen_pow_stripFiveNat _ _ (by omega)
  rcases solvePrefixLcm_spec d a L hd_pos ha_cop (-m_near) with
    ⟨⟨hu0_lo, hu0_hi⟩, hu_lt, M_int, hM_int⟩
  change d 0 ≤ u 0 at hu0_lo
  change u 0 < 2 * d 0 at hu0_hi
  have hu_lt' : ∀ i, 1 ≤ i → i ≤ L → u i < d i := hu_lt
  change (∑ i ∈ Finset.range (L + 1), ((a i * u i : ℕ) : ℚ) / (d i : ℚ)) -
      ((-m_near : ℤ) : ℚ) / (prefixLcm d L : ℚ) = (M_int : ℚ) at hM_int
  have hstep_def (m : ℕ) :
      step m =
        if L ≤ m ∧ m ≤ 2 * L then ((5 * u (m - L) : ℕ) : ℚ) / (stripFiveNat (8 * m + 5) : ℚ)
        else 0 := rfl
  have hstep_L : step L = ((5 * u 0 : ℕ) : ℚ) / (d 0 : ℚ) := by
    rw [hstep_def L]
    have hcond : L ≤ L ∧ L ≤ 2 * L := ⟨le_refl L, by omega⟩
    simp only [hcond, and_self, ↓reduceIte, Nat.sub_self]
    rfl
  have hd0_q_pos : (0 : ℚ) < (d 0 : ℚ) := by exact_mod_cast hd_pos 0 (Nat.zero_le L)
  have hL_bounds : 5 ≤ step L ∧ step L < 10 := by
    rw [hstep_L]
    constructor
    · rw [le_div_iff₀ hd0_q_pos]
      exact_mod_cast (by omega : 5 * d 0 ≤ 5 * u 0)
    · rw [div_lt_iff₀ hd0_q_pos]
      exact_mod_cast (by omega : 5 * u 0 < 10 * d 0)
  have hall_bounds : ∀ m, 0 ≤ step m ∧ step m < 10 := by
    intro m
    by_cases hmem : L ≤ m ∧ m ≤ 2 * L
    · by_cases hmL : m = L
      · subst hmL
        exact ⟨by linarith [hL_bounds.1], hL_bounds.2⟩
      · have hi1 : 1 ≤ m - L := by omega
        have hiL : m - L ≤ L := by omega
        have hlt : u (m - L) < d (m - L) := hu_lt' (m - L) hi1 hiL
        have hdm_eq : stripFiveNat (8 * m + 5) = d (m - L) := by
          dsimp only [d]
          congr 2
          omega
        have hstep_m : step m = ((5 * u (m - L) : ℕ) : ℚ) / (d (m - L) : ℚ) := by
          rw [hstep_def m, hdm_eq]
          simp [hmem]
        have hdm_pos : (0 : ℚ) < (d (m - L) : ℚ) := by exact_mod_cast hd_pos (m - L) hiL
        rw [hstep_m]
        refine ⟨by positivity, ?_⟩
        rw [div_lt_iff₀ hdm_pos]
        exact_mod_cast (by omega : 5 * u (m - L) < 10 * d (m - L))
    · have h0 : step m = 0 := by
        rw [hstep_def m]
        simp [hmem]
      rw [h0]
      norm_num
  have hfiveDiv : ∀ m, FiveDivAt 1 (step m) := by
    intro m
    by_cases hmem : L ≤ m ∧ m ≤ 2 * L
    · have hstep_m :
          step m = (((5 * (u (m - L) : ℤ) : ℤ) : ℚ)) / (stripFiveNat (8 * m + 5) : ℚ) := by
        rw [hstep_def m]
        simp only [hmem, and_self, ↓reduceIte]
        push_cast
        rfl
      rw [hstep_m]
      refine fiveDivAt_div_coprime_five 1 _ _ (stripFiveNat_pos (by omega))
        (not_five_dvd_stripFiveNat (by omega)) ?_
      rw [pow_one]
      exact ⟨(u (m - L) : ℤ), rfl⟩
    · have h0 : step m = 0 := by
        rw [hstep_def m]
        simp [hmem]
      rw [h0]
      exact fiveDivAt_zero 1
  have hfiveClr : ∀ m, FiveClearedBy (bbpCommonPrimeToFiveLcm m) (step m) := by
    intro m
    by_cases hmem : L ≤ m ∧ m ≤ 2 * L
    · have hstep_m :
          step m = (((5 * u (m - L) : ℕ) : ℤ) : ℚ) / (stripFiveNat (8 * m + 5) : ℚ) := by
        rw [hstep_def m]
        simp only [hmem, and_self, ↓reduceIte]
        push_cast
        rfl
      rw [hstep_m]
      let term_m : ℕ :=
        Nat.lcm (Nat.lcm (stripFiveNat (8 * m + 1)) (stripFiveNat (8 * m + 5)))
          (Nat.lcm (stripFiveNat (2 * m + 1)) (stripFiveNat (4 * m + 3)))
      have hterm_dvd : term_m ∣ bbpCommonPrimeToFiveLcm m :=
        Finset.dvd_lcm (Finset.mem_range.mpr (Nat.lt_succ_self m))
      have hd5 : stripFiveNat (8 * m + 5) ∣ bbpCommonPrimeToFiveLcm m :=
        dvd_trans (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _)) hterm_dvd
      have hstrip_idem : stripFiveNat (stripFiveNat (8 * m + 5)) = stripFiveNat (8 * m + 5) := by
        rcases exists_pow_five_mul_stripFiveNat (stripFiveNat (8 * m + 5)) with ⟨e, he⟩
        by_cases he0 : e = 0
        · subst he0
          simpa using he.symm
        · exfalso
          apply not_five_dvd_stripFiveNat (n := 8 * m + 5) (by omega)
          rw [he]
          exact dvd_mul_of_dvd_left (dvd_pow_self 5 he0) _
      refine fiveClearedBy_int_div_nat _ (stripFiveNat_pos (by omega))
        (bbpCommonPrimeToFiveLcm_pos m) ?_
      rw [hstrip_idem]
      exact hd5
    · have h0 : step m = 0 := by
        rw [hstep_def m]
        simp [hmem]
      rw [h0]
      exact fiveClearedBy_zero _
  refine ⟨hL_bounds, hall_bounds, hfiveDiv, hfiveClr, M_int, ?_⟩
  have hB_eq : prefixLcm d L = B := by
    rw [prefixLcm_eq_finset_lcm]
    dsimp only [B]
    unfold bbpBlockFiveFiveLcm
    have himg : Finset.Icc L (2 * L) = (Finset.range (L + 1)).image (fun i => L + i) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hm
        exact ⟨m - L, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    rw [himg, Finset.lcm_image]
    rfl
  have hsum_eq :
      (∑ m ∈ Finset.Icc L (2 * L), (16 : ℚ) ^ (N - m) * step m) =
        ∑ i ∈ Finset.range (L + 1), ((a i * u i : ℕ) : ℚ) / (d i : ℚ) := by
    have himg : Finset.Icc L (2 * L) = (Finset.range (L + 1)).image (fun i => L + i) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hm
        exact ⟨m - L, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    rw [himg, Finset.sum_image (by intro i₁ _ i₂ _ h; dsimp only at h; omega)]
    apply Finset.sum_congr rfl
    intro i hi
    have hiL : i ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hstep_i : step (L + i) = ((5 * u i : ℕ) : ℚ) / (d i : ℚ) := by
      rw [hstep_def (L + i)]
      have hcond : L ≤ L + i ∧ L + i ≤ 2 * L := ⟨by omega, by omega⟩
      simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
      rfl
    rw [hstep_i]
    dsimp only [a]
    push_cast
    ring
  rw [hsum_eq]
  rw [hB_eq] at hM_int
  have hB_pos : (0 : ℚ) < (B : ℚ) := by
    exact_mod_cast (hB_eq ▸ prefixLcm_pos d L hd_pos)
  have hrew :
      (β + ∑ i ∈ Finset.range (L + 1), ((a i * u i : ℕ) : ℚ) / (d i : ℚ)) - (M_int : ℚ) =
        β - (m_near : ℚ) / (B : ℚ) := by
    push_cast at hM_int ⊢
    rw [neg_div] at hM_int
    linarith [hM_int]
  rw [hrew]
  have hfl_le : (m_near : ℚ) ≤ (B : ℚ) * β + 1 / 2 := Int.floor_le _
  have hfl_gt : (B : ℚ) * β + 1 / 2 < (m_near : ℚ) + 1 := Int.lt_floor_add_one _
  rw [abs_le]
  have h2B_pos : (0 : ℚ) < 2 * (B : ℚ) := by positivity
  constructor
  · rw [← neg_div, div_le_iff₀ h2B_pos]
    have : (β - (m_near : ℚ) / (B : ℚ)) * (2 * (B : ℚ)) =
        2 * ((B : ℚ) * β - (m_near : ℚ)) := by
      field_simp [hB_pos.ne']
    linarith
  · rw [le_div_iff₀ h2B_pos]
    have : (β - (m_near : ℚ) / (B : ℚ)) * (2 * (B : ℚ)) =
        2 * ((B : ℚ) * β - (m_near : ℚ)) := by
      field_simp [hB_pos.ne']
    linarith

private lemma stagePerturb_eq_zero_of_ge (t : ℕ) {m : ℕ} (hm : windowLen5 (t + 2) ≤ m) :
    stagePerturb t m = 0 := by
  induction t with
  | zero => rfl
  | succ s ihs =>
    have hs_lt : 2 * windowLen5 (s + 2) < windowLen5 ((s + 1) + 2) := by
      rw [show (s + 1) + 2 = (s + 2) + 1 by omega]
      exact (two_mul_windowLen5_lt_anchor5_sub_half (r := s + 2) (by omega)).2
    have hout : blockStepPerturb (s + 2) (fun x => bbpCoeffRat x + stagePerturb s x) m = 0 :=
      blockStepPerturb_eq_zero_outside _ _ (Or.inr (by omega))
    change stagePerturb s m + blockStepPerturb (s + 2) _ m = 0
    rw [hout, add_zero]
    exact ihs (le_trans (by omega) hm)

private lemma stagePerturb_properties (T m : ℕ) :
    (0 ≤ stagePerturb T m ∧ stagePerturb T m < 10) ∧
      (m < windowLen5 2 → stagePerturb T m = 0) ∧
      (∀ r, 2 ≤ r → 2 * windowLen5 r < m → m < windowLen5 (r + 1) → stagePerturb T m = 0) ∧
      FiveDivAt 1 (stagePerturb T m) ∧
      FiveClearedBy (bbpCommonPrimeToFiveLcm m) (stagePerturb T m) := by
  induction T with
  | zero =>
    refine ⟨⟨by simp [stagePerturb], by norm_num [stagePerturb]⟩, fun _ => rfl,
      fun _ _ _ _ => rfl, fiveDivAt_zero 1, fiveClearedBy_zero _⟩
  | succ t ih =>
    rcases ih with ⟨hprev_b, hprev_0, hprev_gap, hprev_div, hprev_clr⟩
    let M_prev : ℕ → ℚ := fun x => bbpCoeffRat x + stagePerturb t x
    rcases blockStepPerturb_spec (r := t + 2) (by omega) M_prev with
      ⟨_, hstep_b, hstep_div, hstep_clr, _⟩
    have hcurr_eq :
        stagePerturb (t + 1) m = stagePerturb t m + blockStepPerturb (t + 2) M_prev m := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · by_cases hmem : windowLen5 (t + 2) ≤ m ∧ m ≤ 2 * windowLen5 (t + 2)
      · have hprev_zero_on_block : stagePerturb t m = 0 := stagePerturb_eq_zero_of_ge t hmem.1
        rw [hcurr_eq, hprev_zero_on_block, zero_add]
        exact hstep_b m
      · have hout : blockStepPerturb (t + 2) M_prev m = 0 :=
          blockStepPerturb_eq_zero_outside _ _ (by omega)
        rw [hcurr_eq, hout, add_zero]
        exact hprev_b
    · intro hm_lt2
      have hle : windowLen5 2 ≤ windowLen5 (t + 2) := windowLen5_mono (by omega) (by omega)
      have hout : blockStepPerturb (t + 2) M_prev m = 0 :=
        blockStepPerturb_eq_zero_outside _ _ (Or.inl (lt_of_lt_of_le hm_lt2 hle))
      rw [hcurr_eq, hprev_0 hm_lt2, hout, add_zero]
    · intro r hr hgt hlt
      have hout : blockStepPerturb (t + 2) M_prev m = 0 := by
        by_cases htr : t + 2 ≤ r
        · have hle : windowLen5 (t + 2) ≤ windowLen5 r := windowLen5_mono (by omega) htr
          exact blockStepPerturb_eq_zero_outside _ _ (Or.inr (by omega))
        · have hge : r + 1 ≤ t + 2 := by omega
          have hle : windowLen5 (r + 1) ≤ windowLen5 (t + 2) := windowLen5_mono (by omega) hge
          exact blockStepPerturb_eq_zero_outside _ _ (Or.inl (lt_of_lt_of_le hlt hle))
      rw [hcurr_eq, hprev_gap r hr hgt hlt, hout, add_zero]
    · rw [hcurr_eq]
      exact fiveDivAt_add hprev_div (hstep_div m)
    · rw [hcurr_eq]
      exact fiveClearedBy_add (bbpCommonPrimeToFiveLcm_pos m) hprev_clr (hstep_clr m)

private lemma bbpCoeffRat_lt_four (m : ℕ) : bbpCoeffRat m < 4 := by
  unfold bbpCoeffRat
  have h1 : 4 / (8 * (m : ℚ) + 1) ≤ 4 := by
    have hd : (1 : ℚ) ≤ 8 * (m : ℚ) + 1 := by
      have : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      linarith
    exact div_le_self (by norm_num) hd
  have h4 : (0 : ℚ) < 2 / (8 * (m : ℚ) + 4) := by positivity
  have h5 : (0 : ℚ) < 1 / (8 * (m : ℚ) + 5) := by positivity
  have h6 : (0 : ℚ) < 1 / (8 * (m : ℚ) + 6) := by positivity
  linarith

/-- **Global coefficient positivity, boundedness, initial pinning, and infinite BBP separation:**
the single global sequence `globalCrossAnchorCoeff` satisfies `globalCrossAnchorCoeff 0 =
bbpCoeffRat 0`, `0 < globalCrossAnchorCoeff m < 14` for all `m : ℕ`, strict step-`0` positivity at
every `N ≥ 1`, and `globalCrossAnchorCoeff L_r ≥ bbpCoeffRat L_r + 5` at every anchor `r ≥ 2`. -/
theorem globalCrossAnchorCoeff_bounds_and_ne_bbp :
    globalCrossAnchorCoeff 0 = bbpCoeffRat 0 ∧
      (∀ m : ℕ, 0 < globalCrossAnchorCoeff m ∧ globalCrossAnchorCoeff m < 14) ∧
      (∀ N ≥ 1,
        0 < seqAccelShadowRat (seqPrefixFromCoeff globalCrossAnchorCoeff) N 1 -
          seqAccelShadowRat (seqPrefixFromCoeff globalCrossAnchorCoeff) N 0) ∧
      (∀ r ≥ 2,
        let L := ((5 ^ (2 * r) - 1) / 8) / 5
        bbpCoeffRat L + 5 ≤ globalCrossAnchorCoeff L) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold globalCrossAnchorCoeff stagePerturb
    simp
  · intro m
    unfold globalCrossAnchorCoeff
    rcases (stagePerturb_properties m m).1 with ⟨h0, h10⟩
    exact ⟨by linarith [bbpCoeffRat_pos m], by linarith [bbpCoeffRat_lt_four m]⟩
  · intro N hN
    rw [seqAccelShadowRat_step_zero_eq globalCrossAnchorCoeff N hN]
    unfold globalCrossAnchorCoeff
    rcases (stagePerturb_properties N N).1 with ⟨h0, _⟩
    have hpos : 0 < bbpCoeffRat N + stagePerturb N N := by linarith [bbpCoeffRat_pos N]
    positivity
  · intro r hr L
    have hL_def : L = windowLen5 r := rfl
    rw [hL_def]
    have hlt_next : windowLen5 r < windowLen5 ((r - 1) + 2) := by
      rw [show (r - 1) + 2 = r + 1 by omega]
      exact lt_of_le_of_lt (by omega) (two_mul_windowLen5_lt_anchor5_sub_half hr).2
    rw [globalCrossAnchorCoeff_eq_stage (r - 1) hlt_next]
    have hr_sub : r - 1 = (r - 2) + 1 := by omega
    rw [hr_sub]
    unfold stagePerturb
    dsimp only
    rw [show (r - 2) + 2 = r by omega]
    rcases (stagePerturb_properties (r - 2) (windowLen5 r)).1 with ⟨hprev_nonneg, _⟩
    rcases blockStepPerturb_spec hr (fun x => bbpCoeffRat x + stagePerturb (r - 2) x) with
      ⟨⟨hstep5, _⟩, _, _, _, _⟩
    linarith

private lemma globalCrossAnchor_prefix_hom_on_postBlock {r : ℕ} (hr : 2 ≤ r) :
    let L := windowLen5 r
    let S' := seqPrefixFromCoeff globalCrossAnchorCoeff
    ∀ n, 2 * L ≤ n → n < windowLen5 (r + 1) →
      S' n - bbpPartialSumRat n =
        (16 : ℚ) ^ (n - 2 * L) * (S' (2 * L) - bbpPartialSumRat (2 * L)) := by
  intro L S' n hn_lo hn_hi
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn_lo
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hih := ih (by omega) (by omega)
    have hS'_succ := seqPrefixFromCoeff_succ globalCrossAnchorCoeff (2 * L + d)
    have hSA_succ := seqPrefixFromCoeff_succ bbpCoeffRat (2 * L + d)
    rw [seqPrefixFromCoeff_bbp_eq, seqPrefixFromCoeff_bbp_eq] at hSA_succ
    have hm_zero : globalCrossAnchorCoeff (2 * L + d + 1) = bbpCoeffRat (2 * L + d + 1) := by
      unfold globalCrossAnchorCoeff
      have hgap := (stagePerturb_properties (2 * L + d + 1) (2 * L + d + 1)).2.2.1 r hr
        (by omega) (by omega)
      rw [hgap, add_zero]
    have hsub : 2 * L + (d + 1) - 2 * L = (2 * L + d - 2 * L) + 1 := by omega
    calc
      S' (2 * L + (d + 1)) - bbpPartialSumRat (2 * L + (d + 1))
        = 16 * (S' (2 * L + d) - bbpPartialSumRat (2 * L + d)) +
            (globalCrossAnchorCoeff (2 * L + d + 1) - bbpCoeffRat (2 * L + d + 1)) := by
          dsimp only [S']
          rw [show 2 * L + (d + 1) = (2 * L + d) + 1 by omega]
          linarith [hS'_succ, hSA_succ]
      _ = 16 * ((16 : ℚ) ^ (2 * L + d - 2 * L) * (S' (2 * L) - bbpPartialSumRat (2 * L))) := by
          rw [hih, hm_zero, sub_self, add_zero]
      _ = (16 : ℚ) ^ (2 * L + (d + 1) - 2 * L) * (S' (2 * L) - bbpPartialSumRat (2 * L)) := by
          rw [hsub, pow_succ']
          ring

private lemma globalCrossAnchor_shadow_sub_bbp_eq_prefix_diff {r : ℕ} (hr : 2 ≤ r) {k : ℕ}
    (hk : k ≤ anchor5 r - 2 * windowLen5 r) :
    let N := anchor5 r
    let S' := seqPrefixFromCoeff globalCrossAnchorCoeff
    seqAccelShadowRat S' N k - bbpAccelShadowRat N k = S' N - bbpPartialSumRat N := by
  intro N S'
  let L := windowLen5 r
  have h2L_lt_N : 2 * L < N := by
    have h1 := (two_mul_windowLen5_lt_anchor5_sub_half hr).1
    omega
  have hN_lt_next : N < windowLen5 (r + 1) := by
    rw [windowLen5_succ (by omega)]
    have := anchor5_ge_seventy_eight hr
    omega
  have hhom := globalCrossAnchor_prefix_hom_on_postBlock hr
  let c : ℚ := (1 / 16 : ℚ) ^ (2 * L) * (S' (2 * L) - bbpPartialSumRat (2 * L))
  have hpow_c (n : ℕ) (hn_lo : 2 * L ≤ n) (hn_hi : n < windowLen5 (r + 1)) :
      S' n - bbpPartialSumRat n = (16 : ℚ) ^ n * c := by
    rw [hhom n hn_lo hn_hi]
    dsimp only [c]
    have hsplit : (16 : ℚ) ^ n = (16 : ℚ) ^ (n - 2 * L) * (16 : ℚ) ^ (2 * L) := by
      rw [← pow_add, show n - 2 * L + 2 * L = n by omega]
    have hcanc : (16 : ℚ) ^ (2 * L) * (1 / 16 : ℚ) ^ (2 * L) = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (16 : ℚ) ^ (n - 2 * L) * (S' (2 * L) - bbpPartialSumRat (2 * L))
        = (16 : ℚ) ^ (n - 2 * L) * (((16 : ℚ) ^ (2 * L) * (1 / 16 : ℚ) ^ (2 * L)) *
            (S' (2 * L) - bbpPartialSumRat (2 * L))) := by rw [hcanc, one_mul]
      _ = ((16 : ℚ) ^ (n - 2 * L) * (16 : ℚ) ^ (2 * L)) *
            ((1 / 16 : ℚ) ^ (2 * L) * (S' (2 * L) - bbpPartialSumRat (2 * L))) := by ring
      _ = (16 : ℚ) ^ n * ((1 / 16 : ℚ) ^ (2 * L) * (S' (2 * L) - bbpPartialSumRat (2 * L))) := by
          rw [← hsplit]
  rw [← seqAccelShadowRat_bbp_eq N k, seqAccelShadowRat_sub_seq]
  have hmatch :
      seqAccelShadowRat (fun n => S' n - bbpPartialSumRat n) N k =
        seqAccelShadowRat (fun n => (16 : ℚ) ^ n * c) N k := by
    unfold seqAccelShadowRat
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    dsimp only
    rw [hpow_c (N - j) (by omega) (by omega)]
  rw [hmatch, seqAccelShadowRat_geom_sixteen c (by omega : k ≤ N),
    hpow_c N (by omega) hN_lt_next]

/-- **Exact multi-anchor four-term BBP Pochhammer step agreement (`Outcome (b)`):**
at every anchor `r ≥ 2`, the single global sequence `globalCrossAnchorCoeff` matches actual BBP's
Pochhammer order-step differences identically across all `0 ≤ k < N_r - 2 * L_r` (covering every
admissible order `2 * k ≤ N_r + 1`, including `0, bbpTwoOrderLow r, bbpTwoOrderHigh r, N_r / 2`). -/
theorem globalCrossAnchor_pochhammer_steps_eq (r : ℕ) (hr : 2 ≤ r) :
    let N := (5 ^ (2 * r) - 1) / 8
    let L := N / 5
    let S' := seqPrefixFromCoeff globalCrossAnchorCoeff
    ∀ k < N - 2 * L,
      seqAccelShadowRat S' N (k + 1) - seqAccelShadowRat S' N k =
        bbpAccelShadowRat N (k + 1) - bbpAccelShadowRat N k := by
  intro N L S' k hk
  have h1 := globalCrossAnchor_shadow_sub_bbp_eq_prefix_diff hr (k := k + 1)
    (by dsimp [anchor5, windowLen5]; omega)
  have h0 := globalCrossAnchor_shadow_sub_bbp_eq_prefix_diff hr (k := k)
    (by dsimp [anchor5, windowLen5]; omega)
  dsimp only [anchor5, S'] at h1 h0
  linarith

private lemma fiveDivAt_int_mul {s : ℕ} (c : ℤ) {x : ℚ} (hx : FiveDivAt s x) :
    FiveDivAt s ((c : ℚ) * x) := by
  have hp : Nat.Prime 5 := by norm_num
  by_cases hc : c = 0
  · subst hc
    simpa using fiveDivAt_zero s
  · have hden : ¬ 5 ∣ ((c : ℚ) * x).den := by
      intro h5
      have hdvd := dvd_trans h5 (Rat.mul_den_dvd (c : ℚ) x)
      rw [Rat.den_intCast, one_mul] at hdvd
      exact hx.1 hdvd
    refine ⟨hden, ?_⟩
    set w : ℚ := (c : ℚ) * x
    have hx_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
    have hw_ne : (w.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w.pos.ne'
    have hrat : (w.num : ℚ) / (w.den : ℚ) = (c : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) := by
      simp only [Rat.num_div_den, w]
    have hmul_q : (w.num : ℚ) * (x.den : ℚ) = (c : ℚ) * (x.num : ℚ) * (w.den : ℚ) := by
      field_simp [hx_ne, hw_ne] at hrat
      linarith
    have hclear : w.num * (x.den : ℤ) = c * x.num * (w.den : ℤ) := by exact_mod_cast hmul_q
    have hdvd_rhs : ((5 : ℤ) ^ s) ∣ w.num * (x.den : ℤ) := by
      rw [hclear]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx.2 c) _
    have hcop : IsCoprime ((5 : ℤ) ^ s) (x.den : ℤ) := by
      exact_mod_cast ((hp.coprime_iff_not_dvd.mpr hx.1).pow_left s)
    exact hcop.dvd_of_dvd_mul_right hdvd_rhs

private lemma fiveDivAt_mul_five_pow (e s : ℕ) {x : ℚ} (hx : FiveDivAt s x) :
    FiveDivAt (e + s) (((5 : ℚ) ^ e) * x) := by
  have hp : Nat.Prime 5 := by norm_num
  have hcast : ((5 : ℚ) ^ e) = (((5 : ℤ) ^ e : ℤ) : ℚ) := by push_cast; rfl
  rw [hcast]
  have h0 := fiveDivAt_int_mul ((5 : ℤ) ^ e) hx
  refine ⟨h0.1, ?_⟩
  set w : ℚ := (((5 : ℤ) ^ e : ℤ) : ℚ) * x
  have hx_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
  have hw_ne : (w.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w.pos.ne'
  have hrat :
      (w.num : ℚ) / (w.den : ℚ) = (((5 : ℤ) ^ e : ℤ) : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) := by
    simp only [Rat.num_div_den, w]
  have hmul_q :
      (w.num : ℚ) * (x.den : ℚ) = (((5 : ℤ) ^ e : ℤ) : ℚ) * (x.num : ℚ) * (w.den : ℚ) := by
    field_simp [hx_ne, hw_ne] at hrat
    linarith
  have hclear : w.num * (x.den : ℤ) = (5 : ℤ) ^ e * x.num * (w.den : ℤ) := by
    exact_mod_cast hmul_q
  have hdvd_rhs : ((5 : ℤ) ^ (e + s)) ∣ w.num * (x.den : ℤ) := by
    rw [hclear, pow_add]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left ((5 : ℤ) ^ e) hx.2) _
  have hcop : IsCoprime ((5 : ℤ) ^ (e + s)) (x.den : ℤ) := by
    exact_mod_cast ((hp.coprime_iff_not_dvd.mpr hx.1).pow_left (e + s))
  exact hcop.dvd_of_dvd_mul_right hdvd_rhs

private lemma fiveDivAt_one_global_prefix_sub_bbp (n : ℕ) :
    FiveDivAt 1 (seqPrefixFromCoeff globalCrossAnchorCoeff n - bbpPartialSumRat n) := by
  unfold seqPrefixFromCoeff bbpPartialSumRat
  rw [← Finset.sum_sub_distrib]
  refine fiveDivAt_sum 1 (Finset.range (n + 1)) _ (fun j _ => ?_)
  have hterm :
      (16 : ℚ) ^ (n - j) * globalCrossAnchorCoeff j - (16 : ℚ) ^ (n - j) * bbpCoeffRat j =
        (((16 : ℤ) ^ (n - j) : ℤ) : ℚ) * stagePerturb j j := by
    unfold globalCrossAnchorCoeff
    push_cast
    ring
  rw [hterm]
  exact fiveDivAt_int_mul _ (stagePerturb_properties j j).2.2.2.1

/-- **All-order `mod 5^(2r + 1)` shadow-difference congruence and primary-direction preservation:**
for every `r, k : ℕ`, the difference between the normalized `5`-adic measurement of
`globalCrossAnchorCoeff` and actual BBP's `fiveAdicShadowMeas bbpPartialSumRat r k` is
`5`-integral with reduced numerator divisible by `5^(2r + 1)` (including `r = k = 0`, where each
individual term is `47 / 15` and their difference is `0`), and its cutoff primary direction
`seqPrimaryDir globalCrossAnchorCoeff r` equals `bbpPrimaryDir r`. -/
theorem globalCrossAnchor_shadowMeas_congruence_and_primaryDir (r k : ℕ) :
    (let diff :=
        fiveAdicShadowMeas (seqPrefixFromCoeff globalCrossAnchorCoeff) r k -
          fiveAdicShadowMeas bbpPartialSumRat r k;
      ¬ 5 ∣ diff.den ∧ ((5 : ℤ) ^ (2 * r + 1)) ∣ diff.num) ∧
      seqPrimaryDir globalCrossAnchorCoeff r = bbpPrimaryDir r := by
  constructor
  · suffices h :
        FiveDivAt (2 * r + 1)
          (fiveAdicShadowMeas (seqPrefixFromCoeff globalCrossAnchorCoeff) r k -
            fiveAdicShadowMeas bbpPartialSumRat r k) from h
    unfold fiveAdicShadowMeas
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine fiveDivAt_mul_five_pow (2 * r) 1 ?_
    refine fiveDivAt_sum 1 (Finset.range (k + 1)) _ (fun j _ => ?_)
    have hterm :
        (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) *
            seqPrefixFromCoeff globalCrossAnchorCoeff ((5 ^ (2 * r) - 1) / 8 - j) -
          (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) *
            bbpPartialSumRat ((5 ^ (2 * r) - 1) / 8 - j) =
        (((-1 : ℤ) ^ j * (Nat.choose k j : ℤ) : ℤ) : ℚ) *
          (seqPrefixFromCoeff globalCrossAnchorCoeff ((5 ^ (2 * r) - 1) / 8 - j) -
            bbpPartialSumRat ((5 ^ (2 * r) - 1) / 8 - j)) := by
      push_cast
      ring
    rw [hterm]
    exact fiveDivAt_int_mul _ (fiveDivAt_one_global_prefix_sub_bbp _)
  · have : NeZero (5 ^ (2 * r)) := ⟨by positivity⟩
    have hp : Nat.Prime 5 := by norm_num
    let q' := ((5 : ℚ) ^ (2 * r)) * seqCutoffPrefixRat globalCrossAnchorCoeff r
    let q₀ := ((5 : ℚ) ^ (2 * r)) * bbpCutoffPrefixRat r
    have hdiff_div : FiveDivAt (2 * r + 1) (q' - q₀) := by
      dsimp only [q', q₀]
      unfold seqCutoffPrefixRat bbpCutoffPrefixRat
      dsimp only
      have hsub :
          ((5 : ℚ) ^ (2 * r)) *
              ((∑ m ∈ Finset.range ((5 ^ (2 * r) - 1) / 8),
                  (16 : ℚ) ^ ((5 ^ (2 * r) - 1) / 8 - m) * globalCrossAnchorCoeff m) +
                4 / (5 : ℚ) ^ (2 * r)) -
            ((5 : ℚ) ^ (2 * r)) *
              ((∑ m ∈ Finset.range ((5 ^ (2 * r) - 1) / 8),
                  (16 : ℚ) ^ ((5 ^ (2 * r) - 1) / 8 - m) * bbpCoeffRat m) +
                4 / (5 : ℚ) ^ (2 * r)) =
          ((5 : ℚ) ^ (2 * r)) *
            ∑ m ∈ Finset.range ((5 ^ (2 * r) - 1) / 8),
              (((16 : ℤ) ^ ((5 ^ (2 * r) - 1) / 8 - m) : ℤ) : ℚ) * stagePerturb m m := by
        rw [← mul_sub]
        congr 1
        have hcancel :
            ((∑ m ∈ Finset.range ((5 ^ (2 * r) - 1) / 8),
                (16 : ℚ) ^ ((5 ^ (2 * r) - 1) / 8 - m) * globalCrossAnchorCoeff m) +
              4 / (5 : ℚ) ^ (2 * r)) -
            ((∑ m ∈ Finset.range ((5 ^ (2 * r) - 1) / 8),
                (16 : ℚ) ^ ((5 ^ (2 * r) - 1) / 8 - m) * bbpCoeffRat m) +
              4 / (5 : ℚ) ^ (2 * r)) =
            (∑ m ∈ Finset.range ((5 ^ (2 * r) - 1) / 8),
                (16 : ℚ) ^ ((5 ^ (2 * r) - 1) / 8 - m) * globalCrossAnchorCoeff m) -
            (∑ m ∈ Finset.range ((5 ^ (2 * r) - 1) / 8),
                (16 : ℚ) ^ ((5 ^ (2 * r) - 1) / 8 - m) * bbpCoeffRat m) := by ring
        rw [hcancel, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro m _
        unfold globalCrossAnchorCoeff
        push_cast
        ring
      rw [hsub]
      refine fiveDivAt_mul_five_pow (2 * r) 1 ?_
      refine fiveDivAt_sum 1 _ _ (fun m _ => ?_)
      exact fiveDivAt_int_mul _ (stagePerturb_properties m m).2.2.2.1
    have hnd_q₀ : ¬ 5 ∣ q₀.den := not_five_dvd_mul_bbpCutoffPrefixRat_den r
    have hnd_q' : ¬ 5 ∣ q'.den := by
      have hsum : q' = (q' - q₀) + q₀ := by ring
      rw [hsum]
      intro h5
      rcases hp.dvd_mul.mp (dvd_trans h5 (Rat.add_den_dvd (q' - q₀) q₀)) with hd | h0
      · exact hdiff_div.1 hd
      · exact hnd_q₀ h0
    let d := q' - q₀
    have hdvd_d : ((5 : ℤ) ^ (2 * r)) ∣ d.num :=
      dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : 2 * r ≤ 2 * r + 1)) hdiff_div.2
    have hclear :
        (q'.num * (q₀.den : ℤ) - q₀.num * (q'.den : ℤ)) * (d.den : ℤ) =
          d.num * ((q'.den * q₀.den : ℕ) : ℤ) := by
      have h1_ne : (q'.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q'.pos.ne'
      have h0_ne : (q₀.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₀.pos.ne'
      have hd_ne : (d.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.pos.ne'
      have hrat : (d.num : ℚ) / (d.den : ℚ) =
          (q'.num : ℚ) / (q'.den : ℚ) - (q₀.num : ℚ) / (q₀.den : ℚ) := by
        simp only [Rat.num_div_den, d]
      have hmul_q :
          ((q'.num : ℚ) * (q₀.den : ℚ) - (q₀.num : ℚ) * (q'.den : ℚ)) * (d.den : ℚ) =
            (d.num : ℚ) * ((q'.den : ℚ) * (q₀.den : ℚ)) := by
        field_simp [h1_ne, h0_ne, hd_ne] at hrat
        linarith
      exact_mod_cast hmul_q
    have hcop_d : IsCoprime ((5 : ℤ) ^ (2 * r)) (d.den : ℤ) := by
      exact_mod_cast ((hp.coprime_iff_not_dvd.mpr hdiff_div.1).pow_left (2 * r))
    have hdvd_cross :
        ((5 : ℤ) ^ (2 * r)) ∣ (q'.num * (q₀.den : ℤ) - q₀.num * (q'.den : ℤ)) :=
      hcop_d.dvd_of_dvd_mul_right (by rw [hclear]; exact dvd_mul_of_dvd_left hdvd_d _)
    have hzmod_cross :
        (q'.num : ZMod (5 ^ (2 * r))) * (q₀.den : ZMod (5 ^ (2 * r))) =
          (q₀.num : ZMod (5 ^ (2 * r))) * (q'.den : ZMod (5 ^ (2 * r))) := by
      have hz0 :
          (((q'.num * (q₀.den : ℤ) - q₀.num * (q'.den : ℤ) : ℤ) : ZMod (5 ^ (2 * r)))) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ (5 ^ (2 * r))).mpr (by simpa using hdvd_cross)
      push_cast at hz0
      exact sub_eq_zero.mp hz0
    have hu' : IsUnit (q'.den : ZMod (5 ^ (2 * r))) :=
      (ZMod.isUnit_iff_coprime q'.den (5 ^ (2 * r))).mpr
        (((hp.coprime_iff_not_dvd.mpr hnd_q').pow_left (2 * r)).symm)
    have hu₀ : IsUnit (q₀.den : ZMod (5 ^ (2 * r))) :=
      (ZMod.isUnit_iff_coprime q₀.den (5 ^ (2 * r))).mpr
        (((hp.coprime_iff_not_dvd.mpr hnd_q₀).pow_left (2 * r)).symm)
    unfold seqPrimaryDir bbpPrimaryDir
    dsimp only
    apply congrArg ZMod.val
    calc
      (q'.num : ZMod (5 ^ (2 * r))) * ((q'.den : ZMod (5 ^ (2 * r))))⁻¹
        = (q'.num : ZMod (5 ^ (2 * r))) *
            ((q₀.den : ZMod (5 ^ (2 * r))) * ((q₀.den : ZMod (5 ^ (2 * r))))⁻¹) *
            ((q'.den : ZMod (5 ^ (2 * r))))⁻¹ := by
          rw [ZMod.mul_inv_of_unit _ hu₀, mul_one]
      _ = ((q'.num : ZMod (5 ^ (2 * r))) * (q₀.den : ZMod (5 ^ (2 * r)))) *
            ((q₀.den : ZMod (5 ^ (2 * r))))⁻¹ * ((q'.den : ZMod (5 ^ (2 * r))))⁻¹ := by ring
      _ = (q₀.num : ZMod (5 ^ (2 * r))) *
            ((q'.den : ZMod (5 ^ (2 * r))) * ((q'.den : ZMod (5 ^ (2 * r))))⁻¹) *
            ((q₀.den : ZMod (5 ^ (2 * r))))⁻¹ := by
          rw [hzmod_cross]
          ring
      _ = (q₀.num : ZMod (5 ^ (2 * r))) * ((q₀.den : ZMod (5 ^ (2 * r))))⁻¹ := by
          rw [ZMod.mul_inv_of_unit _ hu', mul_one]

private lemma fiveClearedBy_globalCrossAnchor_prefix (n : ℕ) :
    FiveClearedBy (bbpCommonPrimeToFiveLcm n) (seqPrefixFromCoeff globalCrossAnchorCoeff n) := by
  have hUpos : 0 < bbpCommonPrimeToFiveLcm n := bbpCommonPrimeToFiveLcm_pos n
  unfold seqPrefixFromCoeff
  refine fiveClearedBy_sum hUpos (Finset.range (n + 1)) _ (fun j hj => ?_)
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hcoeff_j : FiveClearedBy (bbpCommonPrimeToFiveLcm j) (globalCrossAnchorCoeff j) := by
    unfold globalCrossAnchorCoeff
    exact fiveClearedBy_add (bbpCommonPrimeToFiveLcm_pos j) (fiveClearedBy_bbpCoeffRat j)
      (stagePerturb_properties j j).2.2.2.2
  have hj_clr : FiveClearedBy (bbpCommonPrimeToFiveLcm n) (globalCrossAnchorCoeff j) :=
    fiveClearedBy_mono (bbpCommonPrimeToFiveLcm_pos j) hUpos (bbpCommonPrimeToFiveLcm_mono hjn)
      hcoeff_j
  have hcast : ((16 : ℚ) ^ (n - j)) = (((16 : ℤ) ^ (n - j) : ℤ) : ℚ) := by push_cast; rfl
  rw [hcast]
  exact fiveClearedBy_int_mul _ hj_clr

private lemma odd_bbpCommonPrimeToFiveLcm (N : ℕ) : Odd (bbpCommonPrimeToFiveLcm N) := by
  let P : ℕ :=
    ∏ m ∈ Finset.range (N + 1),
      ((stripFiveNat (8 * m + 1) * stripFiveNat (8 * m + 5)) *
        (stripFiveNat (2 * m + 1) * stripFiveNat (4 * m + 3)))
  have hP_odd : Odd P := by
    dsimp only [P]
    refine Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one (fun m _ => ?_)
    have ho1 : Odd (stripFiveNat (8 * m + 1)) :=
      Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega)) (stripFiveNat_dvd _)
    have ho5 : Odd (stripFiveNat (8 * m + 5)) :=
      Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega)) (stripFiveNat_dvd _)
    have ho2 : Odd (stripFiveNat (2 * m + 1)) :=
      Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega)) (stripFiveNat_dvd _)
    have ho4 : Odd (stripFiveNat (4 * m + 3)) :=
      Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega)) (stripFiveNat_dvd _)
    exact (ho1.mul ho5).mul (ho2.mul ho4)
  have hdvd : bbpCommonPrimeToFiveLcm N ∣ P := by
    unfold bbpCommonPrimeToFiveLcm
    refine Finset.lcm_dvd (fun m hm => ?_)
    have hterm_dvd :
        Nat.lcm (Nat.lcm (stripFiveNat (8 * m + 1)) (stripFiveNat (8 * m + 5)))
          (Nat.lcm (stripFiveNat (2 * m + 1)) (stripFiveNat (4 * m + 3))) ∣
        (stripFiveNat (8 * m + 1) * stripFiveNat (8 * m + 5)) *
          (stripFiveNat (2 * m + 1) * stripFiveNat (4 * m + 3)) :=
      Nat.lcm_dvd
        (dvd_mul_of_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)) _)
        (dvd_mul_of_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)) _)
    exact dvd_trans hterm_dvd (Finset.dvd_prod_of_mem _ hm)
  exact Odd.of_dvd_nat hP_odd hdvd

/-- **Exact `5^(2r + k)` shadow denominator decomposition and `3^k * U_{N_r}` envelope:**
at every anchor `r ≥ 1` and order `k ≤ N_r`, the reduced denominator of
`seqAccelShadowRat (seqPrefixFromCoeff globalCrossAnchorCoeff) N_r k` equals `5^(2r + k) * D'` with
`D'.Coprime 10` and `D' ∣ 3^k * bbpCommonPrimeToFiveLcm N_r`. -/
theorem globalCrossAnchor_den_decomposition5 (r k : ℕ) (hr : 1 ≤ r)
    (hk : k ≤ (5 ^ (2 * r) - 1) / 8) :
    let N := (5 ^ (2 * r) - 1) / 8
    let R' := seqAccelShadowRat (seqPrefixFromCoeff globalCrossAnchorCoeff) N k
    ∃ D' : ℕ,
      R'.den = 5 ^ (2 * r + k) * D' ∧
        D'.Coprime 10 ∧
        D' ∣ 3 ^ k * bbpCommonPrimeToFiveLcm N := by
  intro N R'
  have hp : Nat.Prime 5 := by norm_num
  have hUpos : 0 < bbpCommonPrimeToFiveLcm N := bbpCommonPrimeToFiveLcm_pos N
  have h3Upos : 0 < 3 ^ k * bbpCommonPrimeToFiveLcm N := Nat.mul_pos (by positivity) hUpos
  have hstrip_dvd : stripFiveNat R'.den ∣ 3 ^ k * bbpCommonPrimeToFiveLcm N := by
    rw [← fiveClearedBy_iff_stripFiveNat_dvd h3Upos]
    have hbd_clr :
        FiveClearedBy (bbpCommonPrimeToFiveLcm N)
          (seqBackDiff (seqPrefixFromCoeff globalCrossAnchorCoeff) N k) := by
      unfold seqBackDiff
      refine fiveClearedBy_sum hUpos (Finset.range (k + 1)) _ (fun j _ => ?_)
      have hj_clr :=
        fiveClearedBy_mono (bbpCommonPrimeToFiveLcm_pos (N - j)) hUpos
          (bbpCommonPrimeToFiveLcm_mono (Nat.sub_le N j))
          (fiveClearedBy_globalCrossAnchor_prefix (N - j))
      have hcoeff :
          (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) =
            (((-1 : ℤ) ^ j * (Nat.choose k j : ℤ) : ℤ) : ℚ) := by
        push_cast
        rfl
      rw [hcoeff]
      exact fiveClearedBy_int_mul _ hj_clr
    rcases hbd_clr with ⟨e, z, hz⟩
    refine ⟨e + k, (16 : ℤ) ^ k * z, ?_⟩
    dsimp only [R']
    rw [seqAccelShadowRat_eq_mul_backDiff, hz]
    have h15 : (16 / 15 : ℚ) ^ k = ((16 : ℚ) ^ k) / ((3 : ℚ) ^ k * (5 : ℚ) ^ k) := by
      rw [div_pow]
      congr 1
      rw [← mul_pow]
      norm_num
    rw [h15, pow_add]
    have hM0 : (bbpCommonPrimeToFiveLcm N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hUpos.ne'
    push_cast
    field_simp
  rcases bbpAccelShadowRat_den_decomposition5 r k hr hk with ⟨DA, hDA_eq, hDA_cop10, _⟩
  let RA := bbpAccelShadowRat N k
  let δ := R' - RA
  have h5k_δ_nd : ¬ 5 ∣ (((5 : ℚ) ^ k) * δ).den := by
    have hrew :
        ((5 : ℚ) ^ k) * δ =
          (((16 : ℤ) ^ k : ℤ) : ℚ) / (((3 ^ k : ℕ) : ℚ)) *
            ∑ j ∈ Finset.range (k + 1),
              (((-1 : ℤ) ^ j * (Nat.choose k j : ℤ) : ℤ) : ℚ) *
                (seqPrefixFromCoeff globalCrossAnchorCoeff (N - j) -
                  bbpPartialSumRat (N - j)) := by
      dsimp only [δ, R', RA]
      rw [← seqAccelShadowRat_bbp_eq N k, seqAccelShadowRat_sub_seq]
      unfold seqAccelShadowRat
      have h5_16_15 : ((5 : ℚ) ^ k) * (16 / 15 : ℚ) ^ k =
          (((16 : ℤ) ^ k : ℤ) : ℚ) / (((3 ^ k : ℕ) : ℚ)) := by
        rw [← mul_pow]
        push_cast
        rw [← div_pow]
        congr 1
        norm_num
      rw [← mul_assoc, h5_16_15]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    let Ssum : ℚ :=
      ∑ j ∈ Finset.range (k + 1),
        (((-1 : ℤ) ^ j * (Nat.choose k j : ℤ) : ℤ) : ℚ) *
          (seqPrefixFromCoeff globalCrossAnchorCoeff (N - j) - bbpPartialSumRat (N - j))
    have hSsum_div : FiveDivAt 1 Ssum :=
      fiveDivAt_sum 1 _ _ (fun j _ =>
        fiveDivAt_int_mul _ (fiveDivAt_one_global_prefix_sub_bbp _))
    change ¬ 5 ∣ (((5 : ℚ) ^ k) * δ).den
    rw [hrew]
    intro h5
    have hd1 := dvd_trans h5
      (Rat.mul_den_dvd ((((16 : ℤ) ^ k : ℤ) : ℚ) / (((3 ^ k : ℕ) : ℚ))) Ssum)
    rcases hp.dvd_mul.mp hd1 with hleft | hright
    · have hd3 : ((((16 : ℤ) ^ k : ℤ) : ℚ) / (((3 ^ k : ℕ) : ℚ))).den ∣ 3 ^ k :=
        den_div_int_nat_dvd ((16 : ℤ) ^ k) (by positivity)
      have h5_3 : 5 ∣ 3 := hp.dvd_of_dvd_pow (dvd_trans hleft hd3)
      omega
    · exact hSsum_div.1 hright
  let w : ℚ := ((5 : ℚ) ^ k) * δ
  have hδ_eq : δ = (w.num : ℚ) / (((5 ^ k * w.den : ℕ) : ℚ)) := by
    have h5k_ne : ((5 : ℚ) ^ k) ≠ 0 := by positivity
    have hw_ne : (w.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w.pos.ne'
    have hw_rat : ((5 : ℚ) ^ k) * δ = (w.num : ℚ) / (w.den : ℚ) := (Rat.num_div_den w).symm
    push_cast
    field_simp [h5k_ne, hw_ne] at hw_rat ⊢
    linarith
  have hR'_sum : R' = RA + δ := by dsimp only [δ]; ring
  have hDA_nd5 : ¬ 5 ∣ DA := by
    intro h5
    have h1 : 5 ∣ 1 := by
      rw [← hDA_cop10.gcd_eq_one]
      exact Nat.dvd_gcd h5 (by norm_num)
    omega
  have hRA_den_eq : RA.den = 5 ^ (2 * r + k) * DA := hDA_eq
  have hRA_num_nd5 : ¬ (5 : ℤ) ∣ RA.num := by
    intro h5z
    have h5n : 5 ∣ RA.num.natAbs := Int.natCast_dvd.mp h5z
    have h5d : 5 ∣ RA.den := by
      rw [hRA_den_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _
    have h1 : 5 ∣ 1 := by
      rw [← RA.reduced.gcd_eq_one]
      exact Nat.dvd_gcd h5n h5d
    omega
  rcases exists_pow_five_mul_stripFiveNat R'.den with ⟨e, he⟩
  have he_eq : e = 2 * r + k := by
    have hclear_q :
        (R'.num : ℚ) / (R'.den : ℚ) =
          (RA.num : ℚ) / (((5 ^ (2 * r + k) * DA : ℕ) : ℚ)) +
            (w.num : ℚ) / (((5 ^ k * w.den : ℕ) : ℚ)) := by
      rw [Rat.num_div_den, ← hRA_den_eq, Rat.num_div_den, ← hδ_eq, hR'_sum]
    let M_odd : ℕ := DA * w.den
    have hM_odd_pos : 0 < M_odd :=
      Nat.mul_pos (by
        by_contra h0
        have : DA = 0 := by omega
        rw [this, mul_zero] at hRA_den_eq
        exact RA.pos.ne' hRA_den_eq) w.pos
    have hM_odd_nd5 : ¬ 5 ∣ M_odd :=
      fun h => (hp.dvd_mul.mp h).elim hDA_nd5 h5k_δ_nd
    let Z_rhs : ℤ := RA.num * (w.den : ℤ) + (5 : ℤ) ^ (2 * r) * w.num * (DA : ℤ)
    have hZ_rhs_nd5 : ¬ (5 : ℤ) ∣ Z_rhs := by
      intro h5Z
      have hterm2 : (5 : ℤ) ∣ (5 : ℤ) ^ (2 * r) * w.num * (DA : ℤ) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self (5 : ℤ) (by omega)) _) _
      have hterm1 : (5 : ℤ) ∣ RA.num * (w.den : ℤ) :=
        (Int.dvd_iff_dvd_of_dvd_add h5Z).mpr hterm2
      have hcop_w : IsCoprime (5 : ℤ) (w.den : ℤ) := by
        have hnd_w : ¬ 5 ∣ w.den := h5k_δ_nd
        exact_mod_cast (hp.coprime_iff_not_dvd.mpr hnd_w)
      exact hRA_num_nd5 (hcop_w.dvd_of_dvd_mul_right hterm1)
    have hrhs_eq :
        (RA.num : ℚ) / (((5 ^ (2 * r + k) * DA : ℕ) : ℚ)) +
            (w.num : ℚ) / (((5 ^ k * w.den : ℕ) : ℚ)) =
          (Z_rhs : ℚ) / (((5 ^ (2 * r + k) * M_odd : ℕ) : ℚ)) := by
      have hDA_pos : 0 < DA := pos_of_mul_pos_left hM_odd_pos (Nat.zero_le w.den)
      have h1 : (((5 ^ (2 * r + k) * DA : ℕ) : ℚ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by positivity) hDA_pos.ne')
      have h2 : (((5 ^ k * w.den : ℕ) : ℚ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by positivity) w.pos.ne')
      have h3 : (((5 ^ (2 * r + k) * M_odd : ℕ) : ℚ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by positivity) hM_odd_pos.ne')
      dsimp only [Z_rhs, M_odd]
      push_cast
      rw [pow_add (5 : ℚ) (2 * r) k]
      field_simp
    rw [hrhs_eq] at hclear_q
    have hR'_den_dvd : R'.den ∣ 5 ^ (2 * r + k) * M_odd := by
      have hR'_eq : R' = (Z_rhs : ℚ) / (((5 ^ (2 * r + k) * M_odd : ℕ) : ℚ)) := by
        rw [← Rat.num_div_den R', hclear_q]
      rw [hR'_eq]
      exact den_div_int_nat_dvd Z_rhs (Nat.mul_ne_zero (by positivity) hM_odd_pos.ne')
    have he_le : e ≤ 2 * r + k := by
      have h5e_dvd : 5 ^ e ∣ 5 ^ (2 * r + k) * M_odd :=
        dvd_trans ⟨stripFiveNat R'.den, he⟩ hR'_den_dvd
      have hcop_e : Nat.Coprime (5 ^ e) M_odd :=
        (hp.coprime_iff_not_dvd.mpr hM_odd_nd5).pow_left e
      have hpow_dvd : 5 ^ e ∣ 5 ^ (2 * r + k) := hcop_e.dvd_of_dvd_mul_right h5e_dvd
      exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp hpow_dvd
    by_contra hne_e
    have he_lt : e < 2 * r + k := by omega
    have hcross_q :
        (R'.num : ℚ) * (((5 ^ (2 * r + k) * M_odd : ℕ) : ℚ)) =
          (Z_rhs : ℚ) * (R'.den : ℚ) :=
      (div_eq_div_iff (Nat.cast_ne_zero.mpr R'.pos.ne')
        (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by positivity) hM_odd_pos.ne'))).mp hclear_q
    have hcross_z :
        R'.num * ((5 ^ (2 * r + k) * M_odd : ℕ) : ℤ) = Z_rhs * (R'.den : ℤ) := by
      exact_mod_cast hcross_q
    rw [he] at hcross_z
    have hsplit_pow : 2 * r + k = e + ((2 * r + k) - e) := by omega
    have hcancel_5e :
        R'.num * ((5 ^ ((2 * r + k) - e) * M_odd : ℕ) : ℤ) =
          Z_rhs * (stripFiveNat R'.den : ℤ) := by
      have h5e_ne : ((5 : ℤ) ^ e) ≠ 0 := by positivity
      apply mul_left_cancel₀ h5e_ne
      calc
        (5 : ℤ) ^ e * (R'.num * ((5 ^ ((2 * r + k) - e) * M_odd : ℕ) : ℤ))
          = R'.num * (((5 ^ e * 5 ^ ((2 * r + k) - e)) * M_odd : ℕ) : ℤ) := by
              push_cast
              ring
        _ = R'.num * ((5 ^ (2 * r + k) * M_odd : ℕ) : ℤ) := by rw [← pow_add, ← hsplit_pow]
        _ = Z_rhs * ((5 ^ e * stripFiveNat R'.den : ℕ) : ℤ) := hcross_z
        _ = (5 : ℤ) ^ e * (Z_rhs * (stripFiveNat R'.den : ℤ)) := by push_cast; ring
    have h5_dvd_lhs : (5 : ℤ) ∣ Z_rhs * (stripFiveNat R'.den : ℤ) := by
      rw [← hcancel_5e]
      push_cast
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self (5 : ℤ) (by omega)) _) _
    have hcop_strip : IsCoprime (5 : ℤ) (stripFiveNat R'.den : ℤ) := by
      exact_mod_cast (coprime_stripFiveNat_five R'.pos).symm
    exact hZ_rhs_nd5 (hcop_strip.dvd_of_dvd_mul_right h5_dvd_lhs)
  refine ⟨stripFiveNat R'.den, ?_, ?_, hstrip_dvd⟩
  · rw [← he_eq]
    exact he
  · have hodd_3U : Odd (3 ^ k * bbpCommonPrimeToFiveLcm N) :=
      (Odd.pow (by decide : Odd 3)).mul (odd_bbpCommonPrimeToFiveLcm N)
    have hodd_D : Odd (stripFiveNat R'.den) := Odd.of_dvd_nat hodd_3U hstrip_dvd
    have hcop2 : Nat.Coprime (stripFiveNat R'.den) 2 := Nat.coprime_two_right.mpr hodd_D
    have hcop5 : Nat.Coprime (stripFiveNat R'.den) 5 := coprime_stripFiveNat_five R'.pos
    simpa using hcop2.mul_right hcop5

private lemma globalCrossAnchor_shadow_near_int {r : ℕ} (hr : 2 ≤ r) :
    let N := anchor5 r
    let L := windowLen5 r
    let k := N / 2
    let B := bbpBlockFiveFiveLcm L
    let R' := seqAccelShadowRat (seqPrefixFromCoeff globalCrossAnchorCoeff) N k
    ∃ J : ℤ, |R' - (J : ℚ)| ≤ 1 / (2 * (B : ℚ)) := by
  intro N L k B R'
  let M_prev : ℕ → ℚ := fun x => bbpCoeffRat x + stagePerturb (r - 2) x
  let step : ℕ → ℚ := blockStepPerturb r M_prev
  let M_curr : ℕ → ℚ := fun x => M_prev x + step x
  rcases blockStepPerturb_spec hr M_prev with ⟨_, _, _, _, J, hJ⟩
  refine ⟨J, ?_⟩
  have hM_eq_global (m : ℕ) (hm : m ≤ N) : globalCrossAnchorCoeff m = M_curr m := by
    have hlt : m < windowLen5 ((r - 1) + 2) := by
      rw [show (r - 1) + 2 = r + 1 by omega, windowLen5_succ (by omega)]
      have hN_ge := anchor5_ge_seventy_eight hr
      dsimp only [N] at hm
      omega
    rw [globalCrossAnchorCoeff_eq_stage (r - 1) hlt]
    have hr_sub : r - 1 = (r - 2) + 1 := by omega
    rw [hr_sub]
    change bbpCoeffRat m +
      (stagePerturb (r - 2) m + blockStepPerturb ((r - 2) + 2) M_prev m) = M_curr m
    rw [show (r - 2) + 2 = r by omega]
    dsimp only [M_curr, M_prev, step]
    ring
  have hS_eq_curr (n : ℕ) (hn : n ≤ N) :
      seqPrefixFromCoeff globalCrossAnchorCoeff n = seqPrefixFromCoeff M_curr n := by
    unfold seqPrefixFromCoeff
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [hM_eq_global j (le_trans hjn hn)]
  have hR'_eq_curr : R' = seqAccelShadowRat (seqPrefixFromCoeff M_curr) N k := by
    dsimp only [R']
    unfold seqAccelShadowRat
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hS_eq_curr (N - j) (Nat.sub_le N j)]
  have h2L_lt_Nk : 2 * L < N - k := (two_mul_windowLen5_lt_anchor5_sub_half hr).1
  let c_step : ℚ := ∑ m ∈ Finset.Icc L (2 * L), (1 / 16 : ℚ) ^ m * step m
  have hprefix_diff (n : ℕ) (hn_lo : 2 * L ≤ n) :
      seqPrefixFromCoeff M_curr n - seqPrefixFromCoeff M_prev n = (16 : ℚ) ^ n * c_step := by
    unfold seqPrefixFromCoeff
    rw [← Finset.sum_sub_distrib]
    have hsub_term (j : ℕ) :
        (16 : ℚ) ^ (n - j) * M_curr j - (16 : ℚ) ^ (n - j) * M_prev j =
          (16 : ℚ) ^ (n - j) * step j := by
      dsimp only [M_curr]
      ring
    simp_rw [hsub_term]
    have hsub_fin : Finset.Icc L (2 * L) ⊆ Finset.range (n + 1) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]
      omega
    have hsum_icc :
        (∑ j ∈ Finset.range (n + 1), (16 : ℚ) ^ (n - j) * step j) =
          ∑ m ∈ Finset.Icc L (2 * L), (16 : ℚ) ^ (n - m) * step m := by
      symm
      refine Finset.sum_subset hsub_fin (fun m _ hm_not => ?_)
      rw [Finset.mem_Icc] at hm_not
      have h0 : step m = 0 :=
        blockStepPerturb_eq_zero_outside r M_prev (by dsimp [L] at hm_not; omega)
      rw [h0, mul_zero]
    rw [hsum_icc]
    dsimp only [c_step]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hmn : m ≤ n := le_trans hm.2 hn_lo
    have hpow : (16 : ℚ) ^ (n - m) = (16 : ℚ) ^ n * (1 / 16 : ℚ) ^ m := by
      rw [pow_sub₀ (16 : ℚ) (by norm_num) hmn]
      simp [one_div]
    rw [hpow, mul_assoc]
  have hshadow_diff :
      seqAccelShadowRat (seqPrefixFromCoeff M_curr) N k -
          seqAccelShadowRat (seqPrefixFromCoeff M_prev) N k =
        ∑ m ∈ Finset.Icc L (2 * L), (16 : ℚ) ^ (N - m) * step m := by
    rw [seqAccelShadowRat_sub_seq]
    have hmatch :
        seqAccelShadowRat (fun n => seqPrefixFromCoeff M_curr n - seqPrefixFromCoeff M_prev n) N k =
          seqAccelShadowRat (fun n => (16 : ℚ) ^ n * c_step) N k := by
      unfold seqAccelShadowRat
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      dsimp only
      rw [hprefix_diff (N - j) (by omega)]
    rw [hmatch, seqAccelShadowRat_geom_sixteen c_step (by dsimp [k]; omega)]
    dsimp only [c_step]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hmN : m ≤ N := by omega
    have hpow : (16 : ℚ) ^ (N - m) = (16 : ℚ) ^ N * (1 / 16 : ℚ) ^ m := by
      rw [pow_sub₀ (16 : ℚ) (by norm_num) hmN]
      simp [one_div]
    rw [hpow, mul_assoc]
  have hsum_R' :
      R' = seqAccelShadowRat (seqPrefixFromCoeff M_prev) N k +
          ∑ m ∈ Finset.Icc L (2 * L), (16 : ℚ) ^ (N - m) * step m := by
    linarith [hR'_eq_curr, hshadow_diff]
  rw [hsum_R']
  exact hJ

private lemma fract_not_mem_Ioo_of_abs_sub_int_lt {x ε : ℝ} (Z : ℤ)
    (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) (hdist : |x - (Z : ℝ)| < ε) :
    Int.fract x ∉ Set.Ioo ε (1 - ε) := by
  rcases abs_lt.mp hdist with ⟨hlo, hhi⟩
  set δ : ℝ := x - (Z : ℝ)
  by_cases hnonneg : 0 ≤ δ
  · have hfr : Int.fract x = δ := by
      have hx : x = δ + (Z : ℝ) := by dsimp only [δ]; ring
      rw [hx, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨hnonneg, by linarith⟩
    rw [hfr]
    intro hmem
    linarith [hmem.1]
  · have hneg : δ < 0 := lt_of_not_ge hnonneg
    have hfr : Int.fract x = 1 + δ := by
      have hx : x = (1 + δ) + ((Z - 1 : ℤ) : ℝ) := by
        dsimp only [δ]
        push_cast
        ring
      rw [hx, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfr]
    intro hmem
    linarith [hmem.2]

private lemma ratCircleNorm_le_of_abs_sub_int_le {q c : ℚ} (Z : ℤ)
    (_hc0 : 0 ≤ c) (hc_half : c ≤ 1 / 2) (hdist : |q - (Z : ℚ)| ≤ c) :
    ratCircleNorm q ≤ c := by
  rcases abs_le.mp hdist with ⟨hlo, hhi⟩
  set δ : ℚ := q - (Z : ℚ)
  unfold ratCircleNorm
  by_cases hnonneg : 0 ≤ δ
  · have hfr : Int.fract q = δ := by
      have hq : q = δ + (Z : ℚ) := by dsimp only [δ]; ring
      rw [hq, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨hnonneg, by linarith⟩
    rw [hfr]
    exact le_trans (min_le_left _ _) hhi
  · have hneg : δ < 0 := lt_of_not_ge hnonneg
    have hfr : Int.fract q = 1 + δ := by
      have hq : q = (1 + δ) + ((Z - 1 : ℤ) : ℚ) := by
        dsimp only [δ]
        push_cast
        ring
      rw [hq, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfr]
    exact le_trans (min_le_right _ _) (by linarith)

private lemma card_fin_lt_pairs (L : ℕ) :
    ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => p.1 < p.2)).card =
      L * (L - 1) / 2 := by
  have hrange : ∀ n : ℕ,
      ((Finset.range n ×ˢ Finset.range n).filter (fun p : ℕ × ℕ => p.1 < p.2)).card =
        n * (n - 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      let S_prev := (Finset.range n ×ˢ Finset.range n).filter (fun p : ℕ × ℕ => p.1 < p.2)
      let S_top := (Finset.range n).image (fun i => (i, n))
      have hunion :
          (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p : ℕ × ℕ => p.1 < p.2) =
            S_prev ∪ S_top := by
        ext ⟨a, b⟩
        simp only [S_prev, S_top, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, hb⟩, hab⟩
          by_cases hbn : b = n
          · subst hbn
            exact Or.inr ⟨a, hab, rfl, rfl⟩
          · exact Or.inl ⟨⟨by omega, by omega⟩, hab⟩
        · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨i, hi, rfl, rfl⟩)
          · exact ⟨⟨by omega, by omega⟩, hab⟩
          · exact ⟨⟨by omega, by omega⟩, hi⟩
      have hdisj : Disjoint S_prev S_top := by
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h1 h2
        simp only [S_prev, S_top, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_image, Prod.mk.injEq] at h1 h2
        rcases h2 with ⟨i, _, _, rfl⟩
        omega
      have hcard_top : S_top.card = n := by
        dsimp only [S_top]
        rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), Finset.card_range]
      rw [hunion, Finset.card_union_of_disjoint hdisj, ih, hcard_top]
      rcases n with _ | m
      · simp
      · rw [Nat.add_sub_cancel, Nat.add_sub_cancel,
          ← Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]
        congr 1
        ring
  rw [← hrange L]
  refine Finset.card_bij (fun p _ => ((p.1 : ℕ), (p.2 : ℕ))) ?_ ?_ ?_
  · intro p hp
    have hlt : (p.1 : ℕ) < (p.2 : ℕ) := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr p.1.isLt, Finset.mem_range.mpr p.2.isLt⟩, hlt⟩
  · intro p₁ _ p₂ _ heq
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_prod, hlt⟩
    rcases Finset.mem_product.mp hq_prod with ⟨hq1, hq2⟩
    refine ⟨(⟨q.1, Finset.mem_range.mp hq1⟩, ⟨q.2, Finset.mem_range.mp hq2⟩), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩

/-- **Simultaneous multi-anchor rational shadow window collapse, maximal near-collisions, and
exceptional-direction membership (`Outcome (b)`):**
for the single global sequence `globalCrossAnchorCoeff` and **every** anchor `r ≥ 2`, the
order-`N_r / 2` accelerated shadow `R'_{N_r, k_r}` avoids `Set.Ioo (1 / 16) (15 / 16)` across the
full window `0 ≤ i < L_r`, attains the maximal collision count
`ratHexNearCollisionCount R'_{N_r, k_r} L_r (16 ^ Nat.log 16 L_r) = L_r * (L_r - 1) / 2`, and
places `bbpPrimaryDir r` inside the `(1 / 4, 3 / 4)`-exceptional direction set of
`Y'_r = R'_{N_r, k_r} - a_r / 5^(2r)`. -/
theorem globalCrossAnchor_shadow_window_avoidance_and_collisions (r : ℕ) (hr : 2 ≤ r) :
    let N := (5 ^ (2 * r) - 1) / 8
    let k := N / 2
    let L := N / 5
    let H := 16 ^ Nat.log 16 L
    let R' := seqAccelShadowRat (seqPrefixFromCoeff globalCrossAnchorCoeff) N k
    let Y' : ℝ := (R' : ℝ) - (bbpPrimaryDir r : ℝ) / (5 : ℝ) ^ (2 * r)
    (∀ i < L, Int.fract ((16 : ℝ) ^ i * (R' : ℝ)) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16)) ∧
      ratHexNearCollisionCount R' L H = L * (L - 1) / 2 ∧
      bbpPrimaryDir r ∈
        (Finset.range (5 ^ (2 * r))).filter
          (fun c : ℕ => ∀ i < L,
            Int.fract ((16 : ℝ) ^ i * (Y' + (c : ℝ) / (5 : ℝ) ^ (2 * r))) ∉
              Set.Ioo (1 / 4 : ℝ) (3 / 4)) := by
  intro N k L H R' Y'
  have hL15 : 15 ≤ L := windowLen5_ge_fifteen hr
  let B := bbpBlockFiveFiveLcm L
  rcases bbpBlockFiveFiveLcm_gt_window_scale L hL15 with ⟨hB_145, hB_8L⟩
  rcases globalCrossAnchor_shadow_near_int hr with ⟨J, hJ⟩
  change |R' - (J : ℚ)| ≤ 1 / (2 * (B : ℚ)) at hJ
  have hB_pos_q : (0 : ℚ) < (B : ℚ) := by
    have : 0 < B := lt_of_le_of_lt (by positivity) hB_145
    exact_mod_cast this
  have hshift_bound (i : ℕ) (hi : i < L) :
      |(16 : ℚ) ^ i * R' - (((16 : ℤ) ^ i * J : ℤ) : ℚ)| ≤
        (16 : ℚ) ^ (L - 1) / (2 * (B : ℚ)) := by
    have hrew :
        (16 : ℚ) ^ i * R' - (((16 : ℤ) ^ i * J : ℤ) : ℚ) =
          (16 : ℚ) ^ i * (R' - (J : ℚ)) := by
      push_cast
      ring
    rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < (16 : ℚ) ^ i)]
    have hpow_le : (16 : ℚ) ^ i ≤ (16 : ℚ) ^ (L - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      (16 : ℚ) ^ i * |R' - (J : ℚ)|
        ≤ (16 : ℚ) ^ (L - 1) * (1 / (2 * (B : ℚ))) :=
          mul_le_mul hpow_le hJ (abs_nonneg _) (by positivity)
      _ = (16 : ℚ) ^ (L - 1) / (2 * (B : ℚ)) := by ring
  have h4640 : (16 : ℚ) ^ (L - 1) / (2 * (B : ℚ)) < 1 / 4640 := by
    have hB_q : (145 : ℚ) * (16 : ℚ) ^ L < (B : ℚ) := by exact_mod_cast hB_145
    have h16_split : (16 : ℚ) ^ L = 16 * (16 : ℚ) ^ (L - 1) := by
      have heq : L = (L - 1) + 1 := by omega
      conv_lhs => rw [heq, pow_succ']
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [hB_q, h16_split]
  have havoid_16 (i : ℕ) (hi : i < L) :
      Int.fract ((16 : ℝ) ^ i * (R' : ℝ)) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16) := by
    have hlt_q : |(16 : ℚ) ^ i * R' - (((16 : ℤ) ^ i * J : ℤ) : ℚ)| < 1 / 16 :=
      lt_of_le_of_lt (hshift_bound i hi) (lt_trans h4640 (by norm_num))
    have hlt_r : |(16 : ℝ) ^ i * (R' : ℝ) - (((16 : ℤ) ^ i * J : ℤ) : ℝ)| < 1 / 16 := by
      have hcast_lt :
          ((|(16 : ℚ) ^ i * R' - (((16 : ℤ) ^ i * J : ℤ) : ℚ)| : ℚ) : ℝ) <
            ((1 / 16 : ℚ) : ℝ) := by
        exact_mod_cast hlt_q
      rw [Rat.cast_abs] at hcast_lt
      have h1 : (((16 : ℚ) ^ i * R' - (((16 : ℤ) ^ i * J : ℤ) : ℚ) : ℚ) : ℝ) =
          (16 : ℝ) ^ i * (R' : ℝ) - (((16 : ℤ) ^ i * J : ℤ) : ℝ) := by
        push_cast
        rfl
      have h2 : ((1 / 16 : ℚ) : ℝ) = (1 / 16 : ℝ) := by norm_num
      rwa [h1, h2] at hcast_lt
    have hnot :=
      fract_not_mem_Ioo_of_abs_sub_int_lt ((16 : ℤ) ^ i * J) (by norm_num) (by norm_num) hlt_r
    rwa [show (1 : ℝ) - 1 / 16 = 15 / 16 by norm_num] at hnot
  refine ⟨havoid_16, ?_, ?_⟩
  · unfold ratHexNearCollisionCount
    have hH_le_L : H ≤ L := Nat.pow_log_le_self 16 (by omega)
    have hH_pos : (0 : ℚ) < (H : ℚ) := by
      have : 0 < H := by dsimp only [H]; positivity
      exact_mod_cast this
    have h16_H : (16 : ℚ) ^ (L - 1) / (B : ℚ) ≤ 1 / (H : ℚ) := by
      have hB_q : (8 : ℚ) * (L : ℚ) * (16 : ℚ) ^ L < (B : ℚ) := by exact_mod_cast hB_8L
      have h16_split : (16 : ℚ) ^ L = 16 * (16 : ℚ) ^ (L - 1) := by
        have heq : L = (L - 1) + 1 := by omega
        conv_lhs => rw [heq, pow_succ']
      have hHL_q : (H : ℚ) ≤ (L : ℚ) := by exact_mod_cast hH_le_L
      have hpow_pos : (0 : ℚ) < (16 : ℚ) ^ (L - 1) := by positivity
      rw [div_le_div_iff₀ hB_pos_q hH_pos]
      have h1 : (16 : ℚ) ^ (L - 1) * (H : ℚ) ≤ (16 : ℚ) ^ (L - 1) * (L : ℚ) :=
        mul_le_mul_of_nonneg_left hHL_q hpow_pos.le
      nlinarith [hB_q, h16_split, h1, hpow_pos]
    have hfilter_eq :
        ((Finset.univ : Finset (Fin L × Fin L)).filter
          (fun p => p.1 < p.2 ∧
            ratCircleNorm ((16 : ℚ) ^ (p.2 : ℕ) * R' - (16 : ℚ) ^ (p.1 : ℕ) * R') ≤
              1 / (H : ℚ))) =
        (Finset.univ : Finset (Fin L × Fin L)).filter (fun p => p.1 < p.2) := by
      refine Finset.filter_congr (fun p _ => ⟨fun h => h.1, fun hlt => ⟨hlt, ?_⟩⟩)
      have hi : (p.1 : ℕ) < L := p.1.isLt
      have hj : (p.2 : ℕ) < L := p.2.isLt
      let Zi : ℤ := (16 : ℤ) ^ (p.1 : ℕ) * J
      let Zj : ℤ := (16 : ℤ) ^ (p.2 : ℕ) * J
      have hdiff_abs :
          |((16 : ℚ) ^ (p.2 : ℕ) * R' - (16 : ℚ) ^ (p.1 : ℕ) * R') - ((Zj - Zi : ℤ) : ℚ)| ≤
            (16 : ℚ) ^ (L - 1) / (B : ℚ) := by
        have hrew :
            ((16 : ℚ) ^ (p.2 : ℕ) * R' - (16 : ℚ) ^ (p.1 : ℕ) * R') - ((Zj - Zi : ℤ) : ℚ) =
              ((16 : ℚ) ^ (p.2 : ℕ) * R' - (Zj : ℚ)) -
                ((16 : ℚ) ^ (p.1 : ℕ) * R' - (Zi : ℚ)) := by
          push_cast
          ring
        rw [hrew]
        calc
          |((16 : ℚ) ^ (p.2 : ℕ) * R' - (Zj : ℚ)) - ((16 : ℚ) ^ (p.1 : ℕ) * R' - (Zi : ℚ))|
            ≤ |(16 : ℚ) ^ (p.2 : ℕ) * R' - (Zj : ℚ)| +
                |(16 : ℚ) ^ (p.1 : ℕ) * R' - (Zi : ℚ)| := abs_sub _ _
          _ ≤ (16 : ℚ) ^ (L - 1) / (2 * (B : ℚ)) + (16 : ℚ) ^ (L - 1) / (2 * (B : ℚ)) :=
              add_le_add (hshift_bound (p.2 : ℕ) hj) (hshift_bound (p.1 : ℕ) hi)
          _ = (16 : ℚ) ^ (L - 1) / (B : ℚ) := by ring
      have hc_half : (16 : ℚ) ^ (L - 1) / (B : ℚ) ≤ 1 / 2 := by
        have : (16 : ℚ) ^ (L - 1) / (B : ℚ) = 2 * ((16 : ℚ) ^ (L - 1) / (2 * (B : ℚ))) := by
          ring
        linarith [this, h4640]
      exact le_trans
        (ratCircleNorm_le_of_abs_sub_int_le (Zj - Zi) (by positivity) hc_half hdiff_abs) h16_H
    rw [hfilter_eq, card_fin_lt_pairs L]
  · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (bbpPrimaryDir_lt r), ?_⟩
    intro i hi
    have hY_add : Y' + (bbpPrimaryDir r : ℝ) / (5 : ℝ) ^ (2 * r) = (R' : ℝ) :=
      sub_add_cancel _ _
    rw [hY_add]
    intro hmem_quarter
    exact havoid_16 i hi ⟨by linarith [hmem_quarter.1], by linarith [hmem_quarter.2]⟩

/-- **Multi-anchor window Fourier coherence (`Outcome (b)`):**
at every anchor `r ≥ 2` and every frequency `h : ℤ`, the normalized length-`L_r` exponential sum
of `globalCrossAnchorCoeff` at `bbpPrimaryDir r` lies within `7 * |h| / (4350 * L_r)` of `1`. -/
theorem globalCrossAnchor_windowExpSum_sub_one_le (r : ℕ) (hr : 2 ≤ r) (h : ℤ) :
    let N := (5 ^ (2 * r) - 1) / 8
    let k := N / 2
    let L := N / 5
    let R' := seqAccelShadowRat (seqPrefixFromCoeff globalCrossAnchorCoeff) N k
    let Y' : ℝ := (R' : ℝ) - (bbpPrimaryDir r : ℝ) / (5 : ℝ) ^ (2 * r)
    ‖fiveAdicWindowExpSum r L h Y' (bbpPrimaryDir r) - 1‖ ≤
      7 * |(h : ℝ)| / (4350 * (L : ℝ)) := by
  intro N k L R' Y'
  have hL15 : 15 ≤ L := windowLen5_ge_fifteen hr
  have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_ne_c : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let B := bbpBlockFiveFiveLcm L
  rcases bbpBlockFiveFiveLcm_gt_window_scale L hL15 with ⟨hB_145, _⟩
  rcases globalCrossAnchor_shadow_near_int hr with ⟨J, hJ⟩
  change |R' - (J : ℚ)| ≤ 1 / (2 * (B : ℚ)) at hJ
  have hJ_r : |(R' : ℝ) - (J : ℝ)| ≤ 1 / (2 * (B : ℝ)) := by
    have hcast : (((R' - (J : ℚ) : ℚ) : ℝ)) = (R' : ℝ) - (J : ℝ) := by push_cast; rfl
    rw [← hcast, ← Rat.cast_abs]
    have h1 : ((1 / (2 * (B : ℚ)) : ℚ) : ℝ) = 1 / (2 * (B : ℝ)) := by push_cast; rfl
    rw [← h1]
    exact_mod_cast hJ
  have hY_add : Y' + (bbpPrimaryDir r : ℝ) / (5 : ℝ) ^ (2 * r) = (R' : ℝ) :=
    sub_add_cancel _ _
  unfold fiveAdicWindowExpSum
  rw [hY_add]
  have h1_sum : (1 : ℂ) = (∑ _i ∈ Finset.range L, (1 : ℂ)) / (L : ℂ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, div_self hL_ne_c]
  conv_lhs => rw [h1_sum, ← sub_div, ← Finset.sum_sub_distrib]
  rw [norm_div, Complex.norm_natCast]
  have hgeom : (∑ i ∈ Finset.range L, (16 : ℝ) ^ i) ≤ (16 : ℝ) ^ L / 15 := by
    have h15 : (∑ i ∈ Finset.range L, (16 : ℝ) ^ i) * 15 = (16 : ℝ) ^ L - 1 := by
      clear * -
      induction L with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
        ring
    linarith
  have hpi7 : 2 * Real.pi ≤ 7 := by
    have hlt := Real.pi_lt_d2
    linarith
  have hsum_norm :
      ‖∑ i ∈ Finset.range L,
          (Stoneham.eCircle ((h : ℝ) * (16 : ℝ) ^ i * (R' : ℝ)) - 1)‖ ≤
        ∑ i ∈ Finset.range L,
          (7 * |(h : ℝ)| * (16 : ℝ) ^ i * (1 / (2 * (B : ℝ)))) := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun i _ => ?_))
    let Zi : ℤ := h * (16 : ℤ) ^ i * J
    have hrew :
        Stoneham.eCircle ((h : ℝ) * (16 : ℝ) ^ i * (R' : ℝ)) - 1 =
          Stoneham.eCircle ((Zi : ℝ) + (h : ℝ) * (16 : ℝ) ^ i * ((R' : ℝ) - (J : ℝ))) -
            Stoneham.eCircle (Zi : ℝ) := by
      rw [Stoneham.eCircle_int Zi]
      congr 2
      dsimp only [Zi]
      push_cast
      ring
    rw [hrew]
    have hlip := Stoneham.norm_eCircle_add_sub_le (Zi : ℝ)
      ((h : ℝ) * (16 : ℝ) ^ i * ((R' : ℝ) - (J : ℝ)))
    have habs_prod :
        |(h : ℝ) * (16 : ℝ) ^ i * ((R' : ℝ) - (J : ℝ))| =
          |(h : ℝ)| * (16 : ℝ) ^ i * |(R' : ℝ) - (J : ℝ)| := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (16 : ℝ) ^ i)]
    rw [habs_prod] at hlip
    calc
      ‖Stoneham.eCircle ((Zi : ℝ) + (h : ℝ) * (16 : ℝ) ^ i * ((R' : ℝ) - (J : ℝ))) -
          Stoneham.eCircle (Zi : ℝ)‖
        ≤ 2 * Real.pi * (|(h : ℝ)| * (16 : ℝ) ^ i * |(R' : ℝ) - (J : ℝ)|) := hlip
      _ ≤ 7 * (|(h : ℝ)| * (16 : ℝ) ^ i * (1 / (2 * (B : ℝ)))) := by
          refine mul_le_mul hpi7 ?_ (by positivity) (by norm_num)
          exact mul_le_mul_of_nonneg_left hJ_r (by positivity)
      _ = 7 * |(h : ℝ)| * (16 : ℝ) ^ i * (1 / (2 * (B : ℝ))) := by ring
  have hB_r : (145 : ℝ) * (16 : ℝ) ^ L < (B : ℝ) := by exact_mod_cast hB_145
  have hB_pos_r : (0 : ℝ) < (B : ℝ) := lt_of_le_of_lt (by positivity) hB_r
  have hsum_factor :
      (∑ i ∈ Finset.range L, (7 * |(h : ℝ)| * (16 : ℝ) ^ i * (1 / (2 * (B : ℝ))))) =
        (7 * |(h : ℝ)| / (2 * (B : ℝ))) * ∑ i ∈ Finset.range L, (16 : ℝ) ^ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hnum_le :
      (7 * |(h : ℝ)| / (2 * (B : ℝ))) * (∑ i ∈ Finset.range L, (16 : ℝ) ^ i) ≤
        7 * |(h : ℝ)| / 4350 := by
    calc
      (7 * |(h : ℝ)| / (2 * (B : ℝ))) * (∑ i ∈ Finset.range L, (16 : ℝ) ^ i)
        ≤ (7 * |(h : ℝ)| / (2 * (B : ℝ))) * ((16 : ℝ) ^ L / 15) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 7 * |(h : ℝ)| * ((16 : ℝ) ^ L / (30 * (B : ℝ))) := by ring
      _ ≤ 7 * |(h : ℝ)| * (1 / 4350 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith [hB_r]
      _ = 7 * |(h : ℝ)| / 4350 := by ring
  calc
    ‖∑ i ∈ Finset.range L, (Stoneham.eCircle ((h : ℝ) * (16 : ℝ) ^ i * (R' : ℝ)) - 1)‖ / (L : ℝ)
      ≤ (7 * |(h : ℝ)| / 4350) / (L : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hL_pos_r.le
          rw [← hsum_factor] at hnum_le
          exact le_trans hsum_norm hnum_le
    _ = 7 * |(h : ℝ)| / (4350 * (L : ℝ)) := by rw [div_div]

/-- **Convergent real limit of the single global multi-anchor rational series (`Outcome (b)`):**
`globalCrossAnchorReal = ∑'_{m=0}^∞ globalCrossAnchorCoeff m / 16^m`. -/
@[expose] noncomputable def globalCrossAnchorReal : ℝ :=
  ∑' m : ℕ, (globalCrossAnchorCoeff m : ℝ) / (16 : ℝ) ^ m

private lemma summable_stagePerturb_series :
    Summable (fun m : ℕ => (stagePerturb m m : ℝ) / (16 : ℝ) ^ m) := by
  have hgeom : Summable (fun m : ℕ => (10 : ℝ) * (1 / 16 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 10
  refine Summable.of_norm_bounded hgeom (fun m => ?_)
  rcases (stagePerturb_properties m m).1 with ⟨h0, h10⟩
  have h0_r : (0 : ℝ) ≤ (stagePerturb m m : ℝ) := by exact_mod_cast h0
  have h10_r : (stagePerturb m m : ℝ) ≤ 10 := by exact_mod_cast h10.le
  rw [Real.norm_of_nonneg (div_nonneg h0_r (by positivity)), div_pow, one_pow]
  calc
    (stagePerturb m m : ℝ) / (16 : ℝ) ^ m ≤ 10 / (16 : ℝ) ^ m :=
      div_le_div_of_nonneg_right h10_r (by positivity)
    _ = 10 * (1 / (16 : ℝ) ^ m) := by ring

/-- The single global positive rational series `globalCrossAnchorCoeff m / 16^m` converges to
`globalCrossAnchorReal`. -/
theorem hasSum_globalCrossAnchorCoeff :
    HasSum (fun m : ℕ => (globalCrossAnchorCoeff m : ℝ) / (16 : ℝ) ^ m) globalCrossAnchorReal := by
  have hbbp : HasSum (fun m : ℕ => (bbpCoeffRat m : ℝ) / (16 : ℝ) ^ m) Real.pi := by
    simpa only [cast_bbpCoeffRat] using hasSum_bbpCoeff
  have hsum : Summable (fun m : ℕ => (globalCrossAnchorCoeff m : ℝ) / (16 : ℝ) ^ m) := by
    have h1 := hbbp.summable.add summable_stagePerturb_series
    convert h1 using 1
    ext m
    unfold globalCrossAnchorCoeff
    push_cast
    ring
  exact hsum.hasSum

/-- **Simultaneous multi-anchor infinite-series window avoidance (`Outcome (b)`):**
for the single real number `globalCrossAnchorReal` and **every** anchor `r ≥ 2`, the base-`16`
fractional orbit `Int.fract ((16 : ℝ)^(N_r + i) * globalCrossAnchorReal)` avoids
`Set.Ioo (1 / 16) (15 / 16)` across the entire window `0 ≤ i < L_r`. -/
theorem globalCrossAnchorReal_window_not_mem_Ioo (r : ℕ) (hr : 2 ≤ r) :
    let N := (5 ^ (2 * r) - 1) / 8
    let L := N / 5
    ∀ i < L,
      Int.fract ((16 : ℝ) ^ (N + i) * globalCrossAnchorReal) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16) := by
  intro N L i hi
  let k := N / 2
  let K := windowLen5 (r + 1)
  have hK_eq : K = 5 * N := windowLen5_succ (by omega)
  have hN78 : 78 ≤ N := anchor5_ge_seventy_eight hr
  have hL15 : 15 ≤ L := windowLen5_ge_fifteen hr
  have hN_5L : N = 5 * L + 3 := anchor5_eq_five_mul_windowLen5_add_three (by omega)
  let R' := seqAccelShadowRat (seqPrefixFromCoeff globalCrossAnchorCoeff) N k
  let B := bbpBlockFiveFiveLcm L
  rcases bbpBlockFiveFiveLcm_gt_window_scale L hL15 with ⟨hB_145, _⟩
  rcases globalCrossAnchor_shadow_near_int hr with ⟨J, hJ⟩
  change |R' - (J : ℚ)| ≤ 1 / (2 * (B : ℚ)) at hJ
  -- Split globalCrossAnchorReal = Real.pi + tsum pert
  let pert (m : ℕ) : ℝ := (stagePerturb m m : ℝ) / (16 : ℝ) ^ m
  have hbbp : HasSum (fun m : ℕ => (bbpCoeffRat m : ℝ) / (16 : ℝ) ^ m) Real.pi := by
    simpa only [cast_bbpCoeffRat] using hasSum_bbpCoeff
  have hpert_hasSum : HasSum pert (∑' m : ℕ, pert m) := summable_stagePerturb_series.hasSum
  have hreal_split : globalCrossAnchorReal = Real.pi + ∑' m : ℕ, pert m := by
    have hadd := hbbp.add hpert_hasSum
    have hconv :
        (fun m : ℕ => (bbpCoeffRat m : ℝ) / (16 : ℝ) ^ m + pert m) =
          fun m : ℕ => (globalCrossAnchorCoeff m : ℝ) / (16 : ℝ) ^ m := by
      ext m
      dsimp only [pert]
      unfold globalCrossAnchorCoeff
      push_cast
      ring
    rw [hconv] at hadd
    exact hasSum_globalCrossAnchorCoeff.unique hadd
  have htsum_split :
      (∑' m : ℕ, pert m) =
        (∑ m ∈ Finset.range K, pert m) + ∑' m : ℕ, pert (m + K) :=
    (summable_stagePerturb_series.sum_add_tsum_nat_add K).symm
  -- Finite perturbation prefix up to K = 5*N equals (S'(N + i) - S_A(N + i)) / 16^(N + i)
  have hfin_eq :
      (16 : ℝ) ^ (N + i) * (∑ m ∈ Finset.range K, pert m) =
        (16 : ℝ) ^ i * ((R' - bbpAccelShadowRat N k : ℚ) : ℝ) := by
    have hsub_fin : Finset.range (N + i + 1) ⊆ Finset.range K :=
      Finset.range_mono (by omega)
    have htrunc :
        (∑ m ∈ Finset.range K, pert m) = ∑ m ∈ Finset.range (N + i + 1), pert m := by
      symm
      refine Finset.sum_subset hsub_fin (fun m hmK hm_not => ?_)
      have hm_hi : m < K := Finset.mem_range.mp hmK
      have hm_lo : 2 * L < m := by
        rw [Finset.mem_range] at hm_not
        omega
      dsimp only [pert]
      have h0 : stagePerturb m m = 0 :=
        (stagePerturb_properties m m).2.2.1 r hr hm_lo hm_hi
      rw [h0, Rat.cast_zero, zero_div]
    rw [htrunc, Finset.mul_sum]
    have hprefix_diff_cast :
        (∑ m ∈ Finset.range (N + i + 1), (16 : ℝ) ^ (N + i) * pert m) =
          ((seqPrefixFromCoeff globalCrossAnchorCoeff (N + i) -
            bbpPartialSumRat (N + i) : ℚ) : ℝ) := by
      unfold seqPrefixFromCoeff bbpPartialSumRat
      rw [← Finset.sum_sub_distrib, Rat.cast_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hmn : m ≤ N + i := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      dsimp only [pert]
      unfold globalCrossAnchorCoeff
      have hpow : (16 : ℝ) ^ (N + i) / (16 : ℝ) ^ m = (16 : ℝ) ^ (N + i - m) :=
        (pow_sub₀ (16 : ℝ) (by norm_num) hmn).symm
      push_cast
      calc
        (16 : ℝ) ^ (N + i) * ((stagePerturb m m : ℝ) / (16 : ℝ) ^ m)
          = ((16 : ℝ) ^ (N + i) / (16 : ℝ) ^ m) * (stagePerturb m m : ℝ) := by ring
        _ = (16 : ℝ) ^ (N + i - m) * (stagePerturb m m : ℝ) := by rw [hpow]
        _ = (16 : ℝ) ^ (N + i - m) * ((bbpCoeffRat m : ℝ) + (stagePerturb m m : ℝ)) -
              (16 : ℝ) ^ (N + i - m) * (bbpCoeffRat m : ℝ) := by ring
    rw [hprefix_diff_cast]
    have hhom := globalCrossAnchor_prefix_hom_on_postBlock hr
    have hNi :
        seqPrefixFromCoeff globalCrossAnchorCoeff (N + i) - bbpPartialSumRat (N + i) =
          (16 : ℚ) ^ i *
            (seqPrefixFromCoeff globalCrossAnchorCoeff N - bbpPartialSumRat N) := by
      have h1 := hhom (N + i) (by dsimp [windowLen5, anchor5]; omega) (by omega)
      have h2 := hhom N (by dsimp [windowLen5, anchor5]; omega) (by omega)
      have hsub_add : N + i - 2 * windowLen5 r = i + (N - 2 * windowLen5 r) := by
        dsimp [windowLen5, anchor5]
        omega
      rw [h1, h2, hsub_add, pow_add]
      ring
    have hR_diff := globalCrossAnchor_shadow_sub_bbp_eq_prefix_diff hr (k := k)
      (by dsimp [anchor5, windowLen5, k]; omega)
    dsimp only [anchor5] at hR_diff
    rw [hNi, ← hR_diff]
    push_cast
    rfl
  -- Bound the three error contributions around (16^i * J : ℤ)
  let Z : ℤ := (16 : ℤ) ^ i * J
  have hident :
      (16 : ℝ) ^ (N + i) * globalCrossAnchorReal - (Z : ℝ) =
        (16 : ℝ) ^ i * ((R' : ℝ) - (J : ℝ)) +
          ((16 : ℝ) ^ (N + i) * Real.pi - (16 : ℝ) ^ i * (bbpAccelShadowRat N k : ℝ)) +
          (16 : ℝ) ^ (N + i) * (∑' m : ℕ, pert (m + K)) := by
    rw [hreal_split, mul_add, htsum_split, mul_add, hfin_eq]
    dsimp only [Z]
    push_cast
    ring
  -- Term 1: < 1 / 4640
  have hterm1 : |(16 : ℝ) ^ i * ((R' : ℝ) - (J : ℝ))| < 1 / 4640 := by
    have hB_r : (145 : ℝ) * (16 : ℝ) ^ L < (B : ℝ) := by exact_mod_cast hB_145
    have hB_pos_r : (0 : ℝ) < (B : ℝ) := lt_of_le_of_lt (by positivity) hB_r
    have hJ_r : |(R' : ℝ) - (J : ℝ)| ≤ 1 / (2 * (B : ℝ)) := by
      have hc1 : (((R' - (J : ℚ) : ℚ) : ℝ)) = (R' : ℝ) - (J : ℝ) := by push_cast; rfl
      have hc2 : ((1 / (2 * (B : ℚ)) : ℚ) : ℝ) = 1 / (2 * (B : ℝ)) := by push_cast; rfl
      rw [← hc1, ← Rat.cast_abs, ← hc2]
      exact_mod_cast hJ
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (16 : ℝ) ^ i)]
    have hpow_le : (16 : ℝ) ^ i ≤ (16 : ℝ) ^ (L - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h16_split : (16 : ℝ) ^ L = 16 * (16 : ℝ) ^ (L - 1) := by
      have heq : L = (L - 1) + 1 := by omega
      conv_lhs => rw [heq, pow_succ']
    calc
      (16 : ℝ) ^ i * |(R' : ℝ) - (J : ℝ)|
        ≤ (16 : ℝ) ^ (L - 1) * (1 / (2 * (B : ℝ))) :=
          mul_le_mul hpow_le hJ_r (abs_nonneg _) (by positivity)
      _ = (16 : ℝ) ^ (L - 1) / (2 * (B : ℝ)) := by ring
      _ < 1 / 4640 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith [hB_r, h16_split]
  -- Term 2: ≤ 1 / 128
  have hterm2 :
      |(16 : ℝ) ^ (N + i) * Real.pi - (16 : ℝ) ^ i * (bbpAccelShadowRat N k : ℝ)| ≤ 1 / 128 := by
    have hsh := abs_shifted_pi_sub_bbpAccelShadow_le N k i (by dsimp [k]; omega)
    refine le_trans hsh ?_
    have hpow_i : (16 : ℝ) ^ i ≤ (16 : ℝ) ^ L :=
      pow_le_pow_right₀ (by norm_num) (le_of_lt hi)
    have h1 : (16 : ℝ) ^ i * (4 / 15 : ℝ) ^ (k + 1) ≤ (16 : ℝ) ^ L * (4 / 15 : ℝ) ^ (k + 1) :=
      mul_le_mul_of_nonneg_right hpow_i (by positivity)
    refine le_trans h1 ?_
    have h5L_le : 5 * L ≤ 2 * (k + 1) := by dsimp [k]; omega
    have hsq_le : ((16 : ℝ) ^ L * (4 / 15 : ℝ) ^ (k + 1)) ^ 2 ≤ (1 / 128 : ℝ) ^ 2 := by
      have hrew_sq :
          ((16 : ℝ) ^ L * (4 / 15 : ℝ) ^ (k + 1)) ^ 2 =
            (256 : ℝ) ^ L * (4 / 15 : ℝ) ^ (2 * (k + 1)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        have h16_2 : ((16 : ℝ) ^ (L * 2)) = (256 : ℝ) ^ L := by
          rw [mul_comm L 2, pow_mul]
          norm_num
        rw [h16_2, mul_comm (k + 1) 2]
      rw [hrew_sq]
      have hdec : (4 / 15 : ℝ) ^ (2 * (k + 1)) ≤ (4 / 15 : ℝ) ^ (5 * L) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h5L_le
      calc
        (256 : ℝ) ^ L * (4 / 15 : ℝ) ^ (2 * (k + 1))
          ≤ (256 : ℝ) ^ L * (4 / 15 : ℝ) ^ (5 * L) :=
            mul_le_mul_of_nonneg_left hdec (by positivity)
        _ = (256 * (4 / 15 : ℝ) ^ 5) ^ L := by
            rw [pow_mul, ← mul_pow]
        _ ≤ (1 / 2 : ℝ) ^ L :=
            pow_le_pow_left₀ (by positivity) (by norm_num) L
        _ ≤ (1 / 2 : ℝ) ^ 15 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hL15
        _ ≤ (1 / 128 : ℝ) ^ 2 := by norm_num
    have hnonneg_lhs : 0 ≤ (16 : ℝ) ^ L * (4 / 15 : ℝ) ^ (k + 1) := by positivity
    nlinarith [hsq_le, hnonneg_lhs]
  -- Term 3: ≤ 1 / 384
  have hterm3 : |(16 : ℝ) ^ (N + i) * (∑' m : ℕ, pert (m + K))| ≤ 1 / 384 := by
    have htail_hasSum :
        HasSum (fun m : ℕ => ((10 : ℝ) / (16 : ℝ) ^ K) * (1 / 16 : ℝ) ^ m)
          ((32 / 3 : ℝ) / (16 : ℝ) ^ K) := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
        (by norm_num : (1 / 16 : ℝ) < 1)).mul_left ((10 : ℝ) / (16 : ℝ) ^ K)
      convert hg using 1
      field_simp
      norm_num
    have htail_le :
        ‖∑' m : ℕ, pert (m + K)‖ ≤ (32 / 3 : ℝ) / (16 : ℝ) ^ K := by
      have hsh_sum : HasSum (fun m : ℕ => pert (m + K)) (∑' m : ℕ, pert (m + K)) :=
        (summable_stagePerturb_series.comp_injective (add_left_injective K)).hasSum
      refine hsh_sum.norm_le_of_bounded htail_hasSum (fun m => ?_)
      dsimp only [pert]
      rcases (stagePerturb_properties (m + K) (m + K)).1 with ⟨h0, h10⟩
      have h0_r : (0 : ℝ) ≤ (stagePerturb (m + K) (m + K) : ℝ) := by exact_mod_cast h0
      have h10_r : (stagePerturb (m + K) (m + K) : ℝ) ≤ 10 := by exact_mod_cast h10.le
      rw [Real.norm_of_nonneg (div_nonneg h0_r (by positivity)), pow_add, div_pow, one_pow]
      calc
        (stagePerturb (m + K) (m + K) : ℝ) / ((16 : ℝ) ^ m * (16 : ℝ) ^ K)
          ≤ 10 / ((16 : ℝ) ^ m * (16 : ℝ) ^ K) :=
            div_le_div_of_nonneg_right h10_r (by positivity)
        _ = 10 / (16 : ℝ) ^ K * (1 / (16 : ℝ) ^ m) := by ring
    rw [Real.norm_eq_abs] at htail_le
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (16 : ℝ) ^ (N + i))]
    have hexp_gap : N + i + 3 ≤ K := by omega
    have hpow_div : (16 : ℝ) ^ (N + i) / (16 : ℝ) ^ K ≤ 1 / (16 : ℝ) ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hexp_gap
    calc
      (16 : ℝ) ^ (N + i) * |∑' m : ℕ, pert (m + K)|
        ≤ (16 : ℝ) ^ (N + i) * ((32 / 3 : ℝ) / (16 : ℝ) ^ K) :=
          mul_le_mul_of_nonneg_left htail_le (by positivity)
      _ = (32 / 3 : ℝ) * ((16 : ℝ) ^ (N + i) / (16 : ℝ) ^ K) := by ring
      _ ≤ (32 / 3 : ℝ) * (1 / (16 : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hpow_div (by norm_num)
      _ = 1 / 384 := by norm_num
  have htot : |(16 : ℝ) ^ (N + i) * globalCrossAnchorReal - (Z : ℝ)| < 1 / 16 := by
    rw [hident]
    have htri1 := abs_add_le
      ((16 : ℝ) ^ i * ((R' : ℝ) - (J : ℝ)) +
        ((16 : ℝ) ^ (N + i) * Real.pi - (16 : ℝ) ^ i * (bbpAccelShadowRat N k : ℝ)))
      ((16 : ℝ) ^ (N + i) * (∑' m : ℕ, pert (m + K)))
    have htri2 := abs_add_le
      ((16 : ℝ) ^ i * ((R' : ℝ) - (J : ℝ)))
      ((16 : ℝ) ^ (N + i) * Real.pi - (16 : ℝ) ^ i * (bbpAccelShadowRat N k : ℝ))
    linarith [htri1, htri2, hterm1, hterm2, hterm3]
  have hnot := fract_not_mem_Ioo_of_abs_sub_int_lt Z (by norm_num) (by norm_num) htot
  rwa [show (1 : ℝ) - 1 / 16 = 15 / 16 by norm_num] at hnot

end PiDisjunctivity
