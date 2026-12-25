/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import Mathlib.NumberTheory.Real.Irrational
public import PiDisjunctivity.BBP.DenominatorGrid
public import PiDisjunctivity.BBP.Tail
public import PiDisjunctivity.Stoneham.Normality

import PiDisjunctivity.BBP.RationalPrefix
import PiDisjunctivity.RationalGridDiscrepancy
import Mathlib.Tactic

/-!
# Weyl-free one-sided BBP disjunctivity and the intermediate-block transfer test

This module develops a one-sided hexadecimal word-forcing mechanism that eliminates both
exponential-sum bounds (`WeylDifferencing`) and equidistribution (`IsNormalInBase`):

1. `quarter_interior_occurs_before_of_discrepancy` and `bbpCover_prefix_quarter_interior_in_period`
   upgrade complete-period rational grid discrepancy (`< 1 / (2 * 16 ^ w)`, already achieved at
   17-adic depth `d = w + 1`) from bare cylinder hits to strict two-sided quarter-interior hits
   `[(blockValue w s + 1 / 4) / 16 ^ w, (blockValue w s + 3 / 4) / 16 ^ w)`.
2. `word_occurs_of_quarter_interior_perturbation` and `pi_word_of_bbpPrefix_block_perturbation`
   transfer any quarter-interior rational-prefix hit under a signed perturbation
   `|δ| < 1 / (4 * 16 ^ w)` to an exact contiguous length-`w` word occurrence at `N + t`,
   isolating the intermediate BBP block `bbpPartialSum (N + t) - 16 ^ t * bbpPartialSum N`
   modulo `ℤ` on `Real.pi`.
3. `dipole17BBPConst` constructs an explicit positive irrational BBP-type series of 17-adic
   cancelling dipoles that satisfies `IsDisjunctive 16 dipole17BBPConst` without Weyl sums while
   violating base-16 normality (`¬ Stoneham.IsNormalInBase 16 dipole17BBPConst`).
-/

public section

namespace PiDisjunctivity

/-- Strict two-sided quarter-interior hit inside a hexadecimal `w`-cylinder from discrepancy
`< 1 / (2 * 16 ^ w)`. -/
theorem quarter_interior_occurs_before_of_discrepancy (x : ℝ)
    (P : ℕ) (hP : 0 < P) (w : ℕ) (epsilon : ℝ)
    (hepsilon : epsilon < 1 / (2 * (16 : ℝ) ^ w))
    (hdisc : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      |(hexadecimalPrefixIcoCount x P u v : ℝ) / (P : ℝ) - (v - u)| ≤ epsilon)
    (s : Fin w → Fin 16) :
    ∃ t < P, Int.fract ((16 : ℝ) ^ t * x) ∈
      Set.Ico (((blockValue w s : ℝ) + 1 / 4) / (16 : ℝ) ^ w)
        (((blockValue w s : ℝ) + 3 / 4) / (16 : ℝ) ^ w) := by
  classical
  let lower : ℝ := ((blockValue w s : ℝ) + 1 / 4) / (16 : ℝ) ^ w
  let upper : ℝ := ((blockValue w s : ℝ) + 3 / 4) / (16 : ℝ) ^ w
  have hpow : 0 < (16 : ℝ) ^ w := by positivity
  have hlower : 0 ≤ lower := by
    dsimp [lower]
    positivity
  have hlt : lower < upper := by
    apply (div_lt_div_iff_of_pos_right hpow).mpr
    linarith
  have hupper : upper ≤ 1 := by
    apply (div_le_iff₀ hpow).mpr
    rw [one_mul]
    have hbv : (blockValue w s : ℝ) + 1 ≤ (16 : ℝ) ^ w := by
      exact_mod_cast Nat.succ_le_of_lt (blockValue_lt w s)
    linarith
  have hwidth : upper - lower = 1 / (2 * (16 : ℝ) ^ w) := by
    dsimp [upper, lower]
    ring
  have hd := (abs_le.mp (hdisc lower upper hlower hlt hupper)).1
  have hcdiv : 0 < (hexadecimalPrefixIcoCount x P lower upper : ℝ) / (P : ℝ) := by
    linarith
  have hPR : 0 < (P : ℝ) := by exact_mod_cast hP
  have hcR : 0 < (hexadecimalPrefixIcoCount x P lower upper : ℝ) := by
    have h := mul_pos hcdiv hPR
    rw [div_mul_cancel₀ _ hPR.ne'] at h
    exact h
  have hc : 0 < hexadecimalPrefixIcoCount x P lower upper := by exact_mod_cast hcR
  unfold hexadecimalPrefixIcoCount at hc
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hc
  obtain ⟨htP, htI⟩ := Finset.mem_filter.mp ht
  exact ⟨t, Finset.mem_range.mp htP, htI⟩

/-- Depth `d = w + 1` already makes the 17-adic grid mesh strictly finer than half a
`w`-cylinder. -/
theorem grid17_mesh_lt_half_cylinder (w : ℕ) :
    1 / (17 : ℝ) ^ (w + 1) < 1 / (2 * (16 : ℝ) ^ w) := by
  apply one_div_lt_one_div_of_lt (by positivity)
  have hpos : (0 : ℝ) < (16 : ℝ) ^ w := by positivity
  have hpow : (16 : ℝ) ^ w ≤ (17 : ℝ) ^ w := pow_le_pow_left₀ (by norm_num) (by norm_num) w
  rw [pow_succ']
  linarith

/-- Actual BBP rational prefixes hit the strict two-sided quarter-interior of every `w`-cylinder
within one complete period at every `17`-cover anchor. -/
theorem bbpCover_prefix_quarter_interior_in_period (w r : ℕ) (hr : 1 < r)
    (hcong : r ≡ 1 [MOD bbpCoverLcm (w + 1)]) (s : Fin w → Fin 16) :
    let N := (17 ^ (r + (w + 1)) - 1) / 8
    ∃ t < orderOf (16 : ZMod (bbpPartialSumRat N).den),
      Int.fract ((16 : ℝ) ^ t * (bbpPartialSumRat N : ℝ)) ∈
        Set.Ico (((blockValue w s : ℝ) + 1 / 4) / (16 : ℝ) ^ w)
          (((blockValue w s : ℝ) + 3 / 4) / (16 : ℝ) ^ w) := by
  dsimp only []
  let N := (17 ^ (r + (w + 1)) - 1) / 8
  apply quarter_interior_occurs_before_of_discrepancy (bbpPartialSumRat N : ℝ)
    (orderOf (16 : ZMod (bbpPartialSumRat N).den))
    (bbpPartialSumRat_period_pos N) w (1 / (17 : ℝ) ^ (w + 1))
    (grid17_mesh_lt_half_cylinder w) _ s
  intro u v hu huv hv
  exact (bbpCover_prefix_discrepancy (w + 1) r (by omega) hr hcong u v hu huv.le hv).le

/-- General one-sided signed perturbation transfer from a quarter-interior rational-prefix hit
to an exact contiguous hexadecimal word occurrence at `N + t`. -/
theorem word_occurs_of_quarter_interior_perturbation (y : ℝ) (hy : 0 ≤ y)
    (N t w : ℕ) (S : ℝ) (s : Fin w → Fin 16)
    (hcell : Int.fract ((16 : ℝ) ^ t * S) ∈
      Set.Ico (((blockValue w s : ℝ) + 1 / 4) / (16 : ℝ) ^ w)
        (((blockValue w s : ℝ) + 3 / 4) / (16 : ℝ) ^ w))
    (z : ℤ) (δ : ℝ)
    (heq : (16 : ℝ) ^ (N + t) * y = (16 : ℝ) ^ t * S + (z : ℝ) + δ)
    (hδ : |δ| < 1 / (4 * (16 : ℝ) ^ w)) :
    ∀ i : Fin w, baseDigit 16 y (N + t + i.val) = (s i).val := by
  have hpow : (0 : ℝ) < (16 : ℝ) ^ w := by positivity
  have hδ' := abs_lt.mp hδ
  have hbv_nonneg : (0 : ℝ) ≤ (blockValue w s : ℝ) := Nat.cast_nonneg _
  have hbv_le : (blockValue w s : ℝ) + 1 ≤ (16 : ℝ) ^ w := by
    exact_mod_cast Nat.succ_le_of_lt (blockValue_lt w s)
  have hlo : (blockValue w s : ℝ) / (16 : ℝ) ^ w ≤ Int.fract ((16 : ℝ) ^ t * S) + δ := by
    have h1 : (blockValue w s : ℝ) / (16 : ℝ) ^ w + 1 / (4 * (16 : ℝ) ^ w) =
        ((blockValue w s : ℝ) + 1 / 4) / (16 : ℝ) ^ w := by field_simp
    linarith [hcell.1, hδ'.1, h1]
  have hhi : Int.fract ((16 : ℝ) ^ t * S) + δ < ((blockValue w s : ℝ) + 1) / (16 : ℝ) ^ w := by
    have h2 : ((blockValue w s : ℝ) + 1) / (16 : ℝ) ^ w - 1 / (4 * (16 : ℝ) ^ w) =
        ((blockValue w s : ℝ) + 3 / 4) / (16 : ℝ) ^ w := by field_simp; ring
    linarith [hcell.2, hδ'.2, h2]
  have h0 : 0 ≤ (blockValue w s : ℝ) / (16 : ℝ) ^ w := div_nonneg hbv_nonneg hpow.le
  have h1 : ((blockValue w s : ℝ) + 1) / (16 : ℝ) ^ w ≤ 1 :=
    (div_le_one hpow).mpr hbv_le
  have hfract : Int.fract ((16 : ℝ) ^ (N + t) * y) = Int.fract ((16 : ℝ) ^ t * S) + δ := by
    rw [heq]
    apply Int.fract_eq_iff.mpr
    refine ⟨by linarith, by linarith, ⌊(16 : ℝ) ^ t * S⌋ + z, ?_⟩
    rw [Int.fract]
    push_cast
    ring
  apply (block_iff_mem_interval y hy (N + t) w s).mpr
  rw [hfract]
  exact ⟨hlo, hhi⟩

/-- Explicit transfer-test reduction on `Real.pi`: at any anchor `N ≥ 16 ^ w`, a quarter-interior
hit of `bbpPartialSumRat N` at shift `t` transfers to an exact length-`w` word occurrence in `π`
at `N + t` whenever the intermediate BBP block `bbpPartialSum (N + t) - 16 ^ t * bbpPartialSum N`
lies within `1 / (8 * 16 ^ w)` of an integer. -/
theorem pi_word_of_bbpPrefix_block_perturbation (N t w : ℕ) (hN : 16 ^ w ≤ N)
    (s : Fin w → Fin 16)
    (hcell : Int.fract ((16 : ℝ) ^ t * (bbpPartialSumRat N : ℝ)) ∈
      Set.Ico (((blockValue w s : ℝ) + 1 / 4) / (16 : ℝ) ^ w)
        (((blockValue w s : ℝ) + 3 / 4) / (16 : ℝ) ^ w))
    (z : ℤ)
    (hblock : |(bbpPartialSum (N + t) - (16 : ℝ) ^ t * bbpPartialSum N) - (z : ℝ)| <
      1 / (8 * (16 : ℝ) ^ w)) :
    ∀ i : Fin w, baseDigit 16 Real.pi (N + t + i.val) = (s i).val := by
  have hpi : (16 : ℝ) ^ (N + t) * Real.pi =
      (16 : ℝ) ^ t * (bbpPartialSumRat N : ℝ) + (z : ℝ) +
        (((bbpPartialSum (N + t) - (16 : ℝ) ^ t * bbpPartialSum N) - (z : ℝ)) +
          bbpTail (N + t)) := by
    rw [cast_bbpPartialSumRat, pow_mul_pi_eq_bbpPartialSum_add_bbpTail (N + t)]
    ring
  have htail : |bbpTail (N + t)| < 1 / (8 * (16 : ℝ) ^ w) := by
    have hle := abs_bbpTail_le (N + t)
    apply hle.trans_lt
    have hpowR : ((16 : ℝ) ^ w) ≤ (N : ℝ) := by exact_mod_cast hN
    have htR : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hpow_pos : (0 : ℝ) < (16 : ℝ) ^ w := by positivity
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  apply word_occurs_of_quarter_interior_perturbation Real.pi Real.pi_pos.le N t w
    (bbpPartialSumRat N : ℝ) s hcell z
    (((bbpPartialSum (N + t) - (16 : ℝ) ^ t * bbpPartialSum N) - (z : ℝ)) + bbpTail (N + t))
    hpi
  have habs := abs_add_le
    ((bbpPartialSum (N + t) - (16 : ℝ) ^ t * bbpPartialSum N) - (z : ℝ)) (bbpTail (N + t))
  have hhalf : 1 / (8 * (16 : ℝ) ^ w) + 1 / (8 * (16 : ℝ) ^ w) = 1 / (4 * (16 : ℝ) ^ w) := by
    ring
  linarith

/-- Every nonnegative hexadecimal-disjunctive real number is irrational. -/
theorem irrational_of_isDisjunctive (x : ℝ) (hx : 0 ≤ x) (h : IsDisjunctive 16 x) :
    Irrational x := by
  rintro ⟨q, rfl⟩
  let D := q.den
  have hD_pos : 0 < D := q.den_pos
  have h1_lt : 1 < 16 ^ (D + 1) := one_lt_pow₀ (by decide) (by omega)
  obtain ⟨s, hs⟩ := exists_blockValue_eq (D + 1) 1 h1_lt
  obtain ⟨n, hn⟩ := h (D + 1) s
  have hmem := (block_iff_mem_interval (q : ℝ) hx n (D + 1) s).mp hn
  rw [hs, Nat.cast_one] at hmem
  let m : ℤ := (16 : ℤ) ^ n * q.num - (D : ℤ) * ⌊(16 : ℝ) ^ n * (q : ℝ)⌋
  have hm_eq : (m : ℝ) = (D : ℝ) * Int.fract ((16 : ℝ) ^ n * (q : ℝ)) := by
    have hDq : (D : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
      rw [Rat.cast_def, mul_div_cancel₀ _ hDR]
    dsimp [m]
    rw [Int.fract]
    push_cast
    calc
      (16 : ℝ) ^ n * (q.num : ℝ) - (D : ℝ) * (⌊(16 : ℝ) ^ n * (q : ℝ)⌋ : ℝ) =
          (16 : ℝ) ^ n * ((D : ℝ) * (q : ℝ)) -
            (D : ℝ) * (⌊(16 : ℝ) ^ n * (q : ℝ)⌋ : ℝ) := by
        rw [hDq]
      _ = (D : ℝ) * ((16 : ℝ) ^ n * (q : ℝ) - (⌊(16 : ℝ) ^ n * (q : ℝ)⌋ : ℝ)) := by ring
  have hDR_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hm_posR : (0 : ℝ) < (m : ℝ) := by
    rw [hm_eq]
    have hfr_pos : (0 : ℝ) < Int.fract ((16 : ℝ) ^ n * (q : ℝ)) :=
      lt_of_lt_of_le (by positivity) hmem.1
    exact mul_pos hDR_pos hfr_pos
  have hm_lt1R : (m : ℝ) < 1 := by
    rw [hm_eq]
    have h2D : 2 * D ≤ 16 ^ (D + 1) := by
      have hpow : D < 16 ^ D := Nat.lt_pow_self (by decide : 1 < 16)
      rw [pow_succ]
      omega
    have h2DR : 2 * (D : ℝ) ≤ (16 : ℝ) ^ (D + 1) := by exact_mod_cast h2D
    have hpow_pos : (0 : ℝ) < (16 : ℝ) ^ (D + 1) := by positivity
    calc
      (D : ℝ) * Int.fract ((16 : ℝ) ^ n * (q : ℝ)) <
          (D : ℝ) * ((1 + 1) / (16 : ℝ) ^ (D + 1)) :=
        mul_lt_mul_of_pos_left hmem.2 hDR_pos
      _ = (2 * (D : ℝ)) / (16 : ℝ) ^ (D + 1) := by ring
      _ ≤ 1 := (div_le_one hpow_pos).mpr h2DR
  have hm_pos : 0 < m := by exact_mod_cast hm_posR
  have hm_lt1 : m < 1 := by exact_mod_cast hm_lt1R
  omega

/-! ### Explicit positive non-normal disjunctive BBP constant (`dipole17BBPConst`) -/

/-- The 17-adic cancelling-dipole span `4 * 17 ^ (k + 1)` of stage `k`, equal to twice the
multiplicative order `2 * 17 ^ (k + 1)` of `16` modulo `17 ^ (k + 2)`. -/
@[expose] def dipole17Span (k : ℕ) : ℕ := 4 * 17 ^ (k + 1)

/-- Well-separated hexadecimal stage anchors leaving a `16×` desert after each dipole completion. -/
@[expose] def dipole17Anchor : ℕ → ℕ
  | 0 => 1
  | k + 1 => 16 * (dipole17Anchor k + dipole17Span k + 2)

/-- Stage-`k` positive 2-pole BBP dipole block with denominator `17 ^ (k + 2)`. -/
@[expose] noncomputable def dipole17Block (k : ℕ) : ℝ :=
  1 / ((17 : ℝ) ^ (k + 2) * (16 : ℝ) ^ dipole17Anchor k) +
    ((17 : ℝ) ^ (k + 2) - 1) /
      ((17 : ℝ) ^ (k + 2) * (16 : ℝ) ^ (dipole17Anchor k + dipole17Span k))

/-- Positive BBP-type constant obtained by summing the 17-adic cancelling-dipole blocks. -/
@[expose] noncomputable def dipole17BBPConst : ℝ :=
  ∑' k : ℕ, dipole17Block k

private theorem dipole17Anchor_pos (k : ℕ) : 1 ≤ dipole17Anchor k := by
  induction k with
  | zero => decide
  | succ k _ =>
    simp only [dipole17Anchor]
    omega

private theorem dipole17Anchor_strictMono (k : ℕ) :
    dipole17Anchor k + dipole17Span k + 2 ≤ dipole17Anchor (k + 1) := by
  simp only [dipole17Anchor]
  have hp := dipole17Anchor_pos k
  omega

private theorem dipole17Anchor_add_le (K j : ℕ) :
    dipole17Anchor K + j ≤ dipole17Anchor (K + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep := dipole17Anchor_strictMono (K + j)
    rw [show K + (j + 1) = (K + j) + 1 by omega]
    omega

private theorem le_dipole17Anchor (k : ℕ) : k ≤ dipole17Anchor k := by
  have h := dipole17Anchor_add_le 0 k
  rw [zero_add] at h
  dsimp only [dipole17Anchor] at h
  omega

private theorem pow16_mul_one_div_pow16 {a b : ℕ} (hab : a ≤ b) :
    (16 : ℝ) ^ a * (1 / (16 : ℝ) ^ b) = 1 / (16 : ℝ) ^ (b - a) := by
  have ha : ((16 : ℝ) ^ a) ≠ 0 := by positivity
  have hb : (16 : ℝ) ^ b = (16 : ℝ) ^ a * (16 : ℝ) ^ (b - a) := by
    rw [← pow_add, Nat.add_sub_of_le hab]
  rw [hb]
  field_simp [ha]

/-- Every stage block of `dipole17BBPConst` is strictly positive. -/
theorem dipole17Block_pos (k : ℕ) : 0 < dipole17Block k := by
  unfold dipole17Block
  have h17 : (1 : ℝ) < (17 : ℝ) ^ (k + 2) :=
    one_lt_pow₀ (by norm_num) (by omega)
  have hsub : (0 : ℝ) < (17 : ℝ) ^ (k + 2) - 1 := by linarith
  positivity

private theorem dipole17Block_le (k : ℕ) :
    dipole17Block k ≤ 1 / (16 : ℝ) ^ dipole17Anchor k := by
  unfold dipole17Block
  have h17 : (1 : ℝ) ≤ (17 : ℝ) ^ (k + 2) :=
    one_le_pow₀ (by norm_num)
  have h17pos : (0 : ℝ) < (17 : ℝ) ^ (k + 2) := by positivity
  have hpow : (16 : ℝ) ^ dipole17Anchor k ≤
      (16 : ℝ) ^ (dipole17Anchor k + dipole17Span k) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  have hterm2 :
      ((17 : ℝ) ^ (k + 2) - 1) /
          ((17 : ℝ) ^ (k + 2) * (16 : ℝ) ^ (dipole17Anchor k + dipole17Span k)) ≤
        ((17 : ℝ) ^ (k + 2) - 1) / ((17 : ℝ) ^ (k + 2) * (16 : ℝ) ^ dipole17Anchor k) := by
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_left hpow h17pos.le
  calc
    _ ≤ 1 / ((17 : ℝ) ^ (k + 2) * (16 : ℝ) ^ dipole17Anchor k) +
          ((17 : ℝ) ^ (k + 2) - 1) / ((17 : ℝ) ^ (k + 2) * (16 : ℝ) ^ dipole17Anchor k) := by
      linarith
    _ = ((17 : ℝ) ^ (k + 2)) / ((17 : ℝ) ^ (k + 2) * (16 : ℝ) ^ dipole17Anchor k) := by ring
    _ = 1 / (16 : ℝ) ^ dipole17Anchor k := by
      field_simp [h17pos.ne']

/-- The stage blocks of `dipole17BBPConst` are summable. -/
theorem summable_dipole17Block : Summable dipole17Block := by
  have hgeom : Summable (fun k : ℕ => (1 / 16 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun k => (dipole17Block_pos k).le) (fun k => ?_) hgeom
  have hk := le_dipole17Anchor k
  calc
    dipole17Block k ≤ 1 / (16 : ℝ) ^ dipole17Anchor k := dipole17Block_le k
    _ ≤ 1 / (16 : ℝ) ^ k :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
    _ = (1 / 16 : ℝ) ^ k := by rw [one_div_pow]

private theorem tsum_pos_of_forall_pos {f : ℕ → ℝ} (hf : Summable f) (hpos : ∀ k, 0 < f k) :
    0 < ∑' k, f k :=
  hf.tsum_pos (fun k => (hpos k).le) 0 (hpos 0)

/-- `dipole17BBPConst` is strictly positive. -/
theorem dipole17BBPConst_pos : 0 < dipole17BBPConst :=
  tsum_pos_of_forall_pos summable_dipole17Block dipole17Block_pos

private theorem dipole17Tail_le (K : ℕ) :
    (∑' j : ℕ, dipole17Block (j + K)) ≤ 16 / (15 * (16 : ℝ) ^ dipole17Anchor K) := by
  have hshift : Summable (fun j : ℕ => dipole17Block (j + K)) :=
    (summable_nat_add_iff K).mpr summable_dipole17Block
  have hgeom : HasSum (fun j : ℕ => (1 / (16 : ℝ) ^ dipole17Anchor K) * (1 / 16 : ℝ) ^ j)
      ((1 / (16 : ℝ) ^ dipole17Anchor K) * (1 - (1 / 16 : ℝ))⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : ∀ j : ℕ, dipole17Block (j + K) ≤
      (1 / (16 : ℝ) ^ dipole17Anchor K) * (1 / 16 : ℝ) ^ j := by
    intro j
    have ha : dipole17Anchor K + j ≤ dipole17Anchor (j + K) := by
      rw [Nat.add_comm j K]
      exact dipole17Anchor_add_le K j
    calc
      dipole17Block (j + K) ≤ 1 / (16 : ℝ) ^ dipole17Anchor (j + K) := dipole17Block_le _
      _ ≤ 1 / (16 : ℝ) ^ (dipole17Anchor K + j) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)
      _ = (1 / (16 : ℝ) ^ dipole17Anchor K) * (1 / 16 : ℝ) ^ j := by
        rw [pow_add, one_div_pow]
        ring
  calc
    (∑' j : ℕ, dipole17Block (j + K)) ≤
        (1 / (16 : ℝ) ^ dipole17Anchor K) * (1 - (1 / 16 : ℝ))⁻¹ :=
      hasSum_le hle hshift.hasSum hgeom
    _ = 16 / (15 * (16 : ℝ) ^ dipole17Anchor K) := by ring

private theorem zmod17_pow_two_mul_eq_one (k : ℕ) :
    (16 : ZMod (17 ^ (k + 2))) ^ (2 * 17 ^ (k + 1)) = 1 := by
  obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq
    (R := ZMod (17 ^ (k + 2))) (p := 17) (u := 17) (v := 17)
    (by norm_num) (dvd_refl _) ⟨17 ^ 14, by norm_num⟩
    (15 : ZMod (17 ^ (k + 2))) (k + 1)
  have hz : (17 : ZMod (17 ^ (k + 2))) ^ (k + 2) = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (17 ^ (k + 2))
  norm_num only [Nat.cast_pow, Nat.cast_ofNat] at hy
  have hpow : (17 : ZMod (17 ^ (k + 2))) ^ (k + 1) * 17 = 0 := by
    rw [← pow_succ, hz]
  rw [hpow, zero_mul, add_zero] at hy
  have h16 : (16 : ZMod (17 ^ (k + 2))) ^ 2 = 256 := by norm_num
  rw [pow_mul, h16, hy]

private theorem orderOf16_zmod17_le (k : ℕ) :
    orderOf (16 : ZMod (17 ^ (k + 2))) ≤ 2 * 17 ^ (k + 1) :=
  Nat.le_of_dvd (by positivity) (orderOf_dvd_of_pow_eq_one (zmod17_pow_two_mul_eq_one k))

private theorem dipole17Block_completed_int (i n : ℕ)
    (hn : dipole17Anchor i + dipole17Span i ≤ n) :
    ∃ z : ℤ, (16 : ℝ) ^ n * dipole17Block i = (z : ℝ) := by
  have hzmod : (16 : ZMod (17 ^ (i + 2))) ^ dipole17Span i = 1 := by
    unfold dipole17Span
    rw [show 4 * 17 ^ (i + 1) = (2 * 17 ^ (i + 1)) * 2 by ring, pow_mul,
      zmod17_pow_two_mul_eq_one i, one_pow]
  have hmod : 16 ^ dipole17Span i ≡ 1 [MOD 17 ^ (i + 2)] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hzmod
  have h17_pos : 1 ≤ 17 ^ (i + 2) := Nat.one_le_pow _ _ (by decide)
  have hdvd : 17 ^ (i + 2) ∣ 16 ^ dipole17Span i + (17 ^ (i + 2) - 1) := by
    have hadd := hmod.add_right (17 ^ (i + 2) - 1)
    have hsum : 1 + (17 ^ (i + 2) - 1) = 17 ^ (i + 2) := by omega
    rw [hsum] at hadd
    exact Nat.dvd_of_mod_eq_zero (by simpa only [Nat.ModEq, Nat.mod_self] using hadd)
  obtain ⟨m, hm⟩ := hdvd
  let e := n - (dipole17Anchor i + dipole17Span i)
  refine ⟨(16 : ℤ) ^ e * (m : ℤ), ?_⟩
  have hn_split : n = e + (dipole17Anchor i + dipole17Span i) := by dsimp [e]; omega
  unfold dipole17Block
  have h17R_ne : ((17 : ℝ) ^ (i + 2)) ≠ 0 := by positivity
  have h16a_ne : ((16 : ℝ) ^ dipole17Anchor i) ≠ 0 := by positivity
  have hmR : (16 : ℝ) ^ dipole17Span i + ((17 : ℝ) ^ (i + 2) - 1) =
      ((17 : ℝ) ^ (i + 2)) * (m : ℝ) := by
    have hc := congrArg (fun x : ℕ => (x : ℝ)) hm
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub h17_pos,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat] at hc
    exact hc
  rw [hn_split, pow_add, pow_add]
  push_cast
  field_simp [h17R_ne, h16a_ne]
  nlinarith [hmR]

private theorem dipole17Prefix_completed_int (K n : ℕ)
    (hn : ∀ i < K, dipole17Anchor i + dipole17Span i ≤ n) :
    ∃ z : ℤ, (16 : ℝ) ^ n * (∑ i ∈ Finset.range K, dipole17Block i) = (z : ℝ) := by
  induction K with
  | zero => exact ⟨0, by simp⟩
  | succ K ih =>
    obtain ⟨z₁, hz₁⟩ := ih (fun i hi => hn i (Nat.lt_succ_of_lt hi))
    obtain ⟨z₂, hz₂⟩ := dipole17Block_completed_int K n (hn K (Nat.lt_succ_self K))
    refine ⟨z₁ + z₂, ?_⟩
    rw [Finset.sum_range_succ, mul_add, hz₁, hz₂]
    push_cast
    ring

private theorem dipole17Anchor_mono {i j : ℕ} (hij : i ≤ j) :
    dipole17Anchor i + dipole17Span i ≤ dipole17Anchor j + dipole17Span j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hstep := dipole17Anchor_strictMono j
    have hpos : 0 ≤ dipole17Span (j + 1) := Nat.zero_le _
    omega

/-- **One-sided BBP disjunctivity without equidistribution or Weyl sums**: every finite hexadecimal
word (including leading zeros) occurs contiguously in `dipole17BBPConst`. -/
theorem isDisjunctive_dipole17BBPConst : IsDisjunctive 16 dipole17BBPConst := by
  intro w s
  let N := dipole17Anchor w
  let q : ℕ := 17 ^ (w + 2)
  have hM : (1 : ℕ).Coprime 34 := by decide
  have hb : ∀ p : ℕ, p.Prime → p ∣ 1 → (p - 1).factorization 17 ≤ 1 - 1 := by
    intro p hp hdvd
    exact absurd hdvd hp.not_dvd_one
  have ha : (1 : ℕ).Coprime (17 ^ ((w + 1) + 1) * 1) := Nat.coprime_one_left _
  have hq_eq : 17 ^ ((w + 1) + 1) * 1 = q := by dsimp [q]; ring
  have hP : 0 < orderOf (16 : ZMod q) :=
    RationalHexOrbit.period_pos q
      (by dsimp [q]; exact (by norm_num : Nat.Coprime 16 17).pow_right (w + 2))
  have hdisc : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      |(hexadecimalPrefixIcoCount ((1 : ℝ) / (q : ℝ)) (orderOf (16 : ZMod q)) u v : ℝ) /
        (orderOf (16 : ZMod q) : ℝ) - (v - u)| ≤ 1 / (17 : ℝ) ^ (w + 1) := by
    intro u v hu huv hv
    have hc := (RationalHexOrbit.rational_period_grid_contract 1 1 (w + 1) 1 hM le_rfl hb ha
      u v hu huv.le hv).2
    rw [hq_eq] at hc
    simpa only [hexadecimalPrefixIcoCount, Nat.cast_one] using hc.le
  obtain ⟨t, htP, hcell⟩ := quarter_interior_occurs_before_of_discrepancy ((1 : ℝ) / (q : ℝ))
    (orderOf (16 : ZMod q)) hP w (1 / (17 : ℝ) ^ (w + 1))
    (grid17_mesh_lt_half_cylinder w) hdisc s
  have ht_le : t < 2 * 17 ^ (w + 1) := lt_of_lt_of_le htP (orderOf16_zmod17_le w)
  have hsplit := summable_dipole17Block.sum_add_tsum_nat_add (w + 1)
  rw [Finset.sum_range_succ] at hsplit
  obtain ⟨z_pre, hz_pre⟩ := dipole17Prefix_completed_int w (N + t) (fun i hi => by
    have hw : 1 ≤ w := by omega
    have h1 := dipole17Anchor_mono (Nat.le_sub_one_of_lt hi)
    have h2 := dipole17Anchor_strictMono (w - 1)
    rw [Nat.sub_add_cancel hw] at h2
    dsimp [N]
    omega)
  let rem_w : ℝ := ((17 : ℝ) ^ (w + 2) - 1) /
    ((17 : ℝ) ^ (w + 2) * (16 : ℝ) ^ (N + dipole17Span w))
  let δ : ℝ := (16 : ℝ) ^ (N + t) * (rem_w + ∑' j : ℕ, dipole17Block (j + (w + 1)))
  have heq : (16 : ℝ) ^ (N + t) * dipole17BBPConst =
      (16 : ℝ) ^ t * ((1 : ℝ) / (q : ℝ)) + (z_pre : ℝ) + δ := by
    unfold dipole17BBPConst
    rw [← hsplit]
    have hbw : dipole17Block w = 1 / ((q : ℝ) * (16 : ℝ) ^ N) + rem_w := by
      dsimp [dipole17Block, q, N, rem_w]
      push_cast
      rfl
    rw [hbw]
    have hmain : (16 : ℝ) ^ (N + t) * (1 / ((q : ℝ) * (16 : ℝ) ^ N)) =
        (16 : ℝ) ^ t * ((1 : ℝ) / (q : ℝ)) := by
      have h16N : ((16 : ℝ) ^ N) ≠ 0 := by positivity
      have hqR : (q : ℝ) ≠ 0 := by dsimp [q]; positivity
      rw [pow_add]
      field_simp [h16N, hqR]
    calc
      (16 : ℝ) ^ (N + t) *
          ((∑ x ∈ Finset.range w, dipole17Block x +
            (1 / ((q : ℝ) * (16 : ℝ) ^ N) + rem_w)) +
            ∑' j : ℕ, dipole17Block (j + (w + 1))) =
          (16 : ℝ) ^ (N + t) * (∑ x ∈ Finset.range w, dipole17Block x) +
            (16 : ℝ) ^ (N + t) * (1 / ((q : ℝ) * (16 : ℝ) ^ N)) +
            (16 : ℝ) ^ (N + t) * (rem_w + ∑' j : ℕ, dipole17Block (j + (w + 1))) := by
        ring
      _ = (16 : ℝ) ^ t * ((1 : ℝ) / (q : ℝ)) + (z_pre : ℝ) + δ := by
        rw [hz_pre, hmain]
        dsimp [δ]
        ring
  have hδ_nonneg : 0 ≤ δ := by
    dsimp [δ, rem_w]
    have h17 : (1 : ℝ) ≤ (17 : ℝ) ^ (w + 2) := one_le_pow₀ (by norm_num)
    have hrw : 0 ≤ ((17 : ℝ) ^ (w + 2) - 1) /
        ((17 : ℝ) ^ (w + 2) * (16 : ℝ) ^ (N + dipole17Span w)) :=
      div_nonneg (by linarith) (by positivity)
    have hts : 0 ≤ ∑' j : ℕ, dipole17Block (j + (w + 1)) :=
      tsum_nonneg fun j => (dipole17Block_pos _).le
    exact mul_nonneg (by positivity) (add_nonneg hrw hts)
  have hδ_lt : δ < 1 / (4 * (16 : ℝ) ^ w) := by
    have hgap1 : w + 2 ≤ dipole17Span w - t := by
      unfold dipole17Span
      have h17pow : w + 1 ≤ 17 ^ (w + 1) := (Nat.lt_pow_self (by decide : 1 < 17)).le
      omega
    have hle_span : N + t ≤ N + dipole17Span w := by
      unfold dipole17Span
      omega
    have hrem_le : (16 : ℝ) ^ (N + t) * rem_w ≤ 1 / (16 : ℝ) ^ (w + 2) := by
      have h17pos : (0 : ℝ) < (17 : ℝ) ^ (w + 2) := by positivity
      have hnum : ((17 : ℝ) ^ (w + 2) - 1) ≤ (17 : ℝ) ^ (w + 2) := by linarith
      have hle1 : rem_w ≤ 1 / (16 : ℝ) ^ (N + dipole17Span w) := by
        dsimp [rem_w]
        calc
          ((17 : ℝ) ^ (w + 2) - 1) /
              ((17 : ℝ) ^ (w + 2) * (16 : ℝ) ^ (N + dipole17Span w)) ≤
              ((17 : ℝ) ^ (w + 2)) /
                ((17 : ℝ) ^ (w + 2) * (16 : ℝ) ^ (N + dipole17Span w)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
          _ = 1 / (16 : ℝ) ^ (N + dipole17Span w) := by field_simp [h17pos.ne']
      calc
        (16 : ℝ) ^ (N + t) * rem_w ≤
            (16 : ℝ) ^ (N + t) * (1 / (16 : ℝ) ^ (N + dipole17Span w)) :=
          mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = 1 / (16 : ℝ) ^ ((N + dipole17Span w) - (N + t)) :=
          pow16_mul_one_div_pow16 hle_span
        _ = 1 / (16 : ℝ) ^ (dipole17Span w - t) := by
          rw [Nat.add_sub_add_left]
        _ ≤ 1 / (16 : ℝ) ^ (w + 2) :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hgap1)
    have hgap2 : w + 2 ≤ dipole17Anchor (w + 1) - (N + t) := by
      have hstep := dipole17Anchor_strictMono w
      dsimp [N]
      unfold dipole17Span at *
      have h17pow : w + 1 ≤ 17 ^ (w + 1) := (Nat.lt_pow_self (by decide : 1 < 17)).le
      omega
    have hle_next : N + t ≤ dipole17Anchor (w + 1) := by
      have hstep := dipole17Anchor_strictMono w
      dsimp [N]
      unfold dipole17Span at *
      omega
    have htail_le : (16 : ℝ) ^ (N + t) * (∑' j : ℕ, dipole17Block (j + (w + 1))) ≤
        (16 / 15) * (1 / (16 : ℝ) ^ (w + 2)) := by
      have ht := mul_le_mul_of_nonneg_left (dipole17Tail_le (w + 1))
        (by positivity : (0 : ℝ) ≤ (16 : ℝ) ^ (N + t))
      apply ht.trans
      have heq_div : (16 : ℝ) ^ (N + t) *
          (16 / (15 * (16 : ℝ) ^ dipole17Anchor (w + 1))) =
          (16 / 15) * ((16 : ℝ) ^ (N + t) * (1 / (16 : ℝ) ^ dipole17Anchor (w + 1))) := by
        ring
      rw [heq_div, pow16_mul_one_div_pow16 hle_next]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hgap2)
    have hsum : 1 / (16 : ℝ) ^ (w + 2) + (16 / 15) * (1 / (16 : ℝ) ^ (w + 2)) <
        1 / (4 * (16 : ℝ) ^ w) := by
      have hpow_pos : (0 : ℝ) < (16 : ℝ) ^ w := by positivity
      rw [show w + 2 = w + 1 + 1 by omega, pow_succ, pow_succ]
      field_simp [hpow_pos.ne']
      norm_num
    dsimp [δ]
    linarith
  refine ⟨N + t, word_occurs_of_quarter_interior_perturbation dipole17BBPConst
    dipole17BBPConst_pos.le N t w ((1 : ℝ) / (q : ℝ)) s hcell z_pre δ heq ?_⟩
  rw [abs_of_nonneg hδ_nonneg]
  exact hδ_lt

/-- `dipole17BBPConst` is irrational. -/
theorem irrational_dipole17BBPConst : Irrational dipole17BBPConst :=
  irrational_of_isDisjunctive dipole17BBPConst dipole17BBPConst_pos.le
    isDisjunctive_dipole17BBPConst

/-- **Failure of base-16 normality (`¬ Stoneham.IsNormalInBase 16 dipole17BBPConst`)**: across the
desert `[B_k, 16 * B_k)` (`B_k = dipole17Anchor k + dipole17Span k`), at least `15 / 16` of the
prefix orbit points lie in `[0, 1 / 2)`, refuting equidistribution while `IsDisjunctive 16`
holds. -/
theorem not_isNormalInBase_dipole17BBPConst :
    ¬ Stoneham.IsNormalInBase 16 dipole17BBPConst := by
  intro hnorm
  have htend := hnorm 0 ((1 : ℝ) / 2) le_rfl (by norm_num) (by norm_num)
  rw [sub_zero] at htend
  have hev := htend.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) / 2 < 3 / 4))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let k : ℕ := N₀
  let B : ℕ := dipole17Anchor k + dipole17Span k
  have hB_pos : 1 ≤ B := by
    dsimp [B]
    have := dipole17Anchor_pos k
    omega
  let M : ℕ := 16 * B
  have hM_ge : N₀ ≤ M := by
    have hk := le_dipole17Anchor k
    dsimp [M, B, k] at *
    omega
  have hlt := hN₀ M hM_ge
  have hdesert : ∀ n : ℕ, B ≤ n → n < M →
      Int.fract ((16 : ℝ) ^ n * dipole17BBPConst) ∈ Set.Ico (0 : ℝ) (1 / 2) := by
    intro n hBn hnM
    have hsplit := summable_dipole17Block.sum_add_tsum_nat_add (k + 1)
    obtain ⟨z, hz⟩ := dipole17Prefix_completed_int (k + 1) n (fun i hi => by
      have h1 := dipole17Anchor_mono (Nat.le_of_lt_succ hi)
      exact le_trans h1 hBn)
    let η : ℝ := (16 : ℝ) ^ n * (∑' j : ℕ, dipole17Block (j + (k + 1)))
    have heq : (16 : ℝ) ^ n * dipole17BBPConst = (z : ℝ) + η := by
      unfold dipole17BBPConst
      rw [← hsplit, mul_add, hz]
    have hη_nonneg : 0 ≤ η :=
      mul_nonneg (by positivity) (tsum_nonneg fun j => (dipole17Block_pos _).le)
    have hη_lt : η < 1 / 2 := by
      have ht := mul_le_mul_of_nonneg_left (dipole17Tail_le (k + 1))
        (by positivity : (0 : ℝ) ≤ (16 : ℝ) ^ n)
      have ha_eq : dipole17Anchor (k + 1) = M + 32 := by
        simp only [dipole17Anchor, M, B]
        ring
      have hgap : 2 ≤ dipole17Anchor (k + 1) - n := by omega
      have hle_next : n ≤ dipole17Anchor (k + 1) := by omega
      have h1 : η ≤ (16 / 15) * (1 / (16 : ℝ) ^ (dipole17Anchor (k + 1) - n)) := by
        apply ht.trans_eq
        have heq_div : (16 : ℝ) ^ n *
            (16 / (15 * (16 : ℝ) ^ dipole17Anchor (k + 1))) =
            (16 / 15) * ((16 : ℝ) ^ n * (1 / (16 : ℝ) ^ dipole17Anchor (k + 1))) := by
          ring
        rw [heq_div, pow16_mul_one_div_pow16 hle_next]
      have h2 : (1 / (16 : ℝ) ^ (dipole17Anchor (k + 1) - n)) ≤ 1 / (16 : ℝ) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hgap)
      linarith
    have hfract : Int.fract ((16 : ℝ) ^ n * dipole17BBPConst) = η := by
      rw [heq, add_comm]
      rw [Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨hη_nonneg, by linarith⟩
    rw [hfract]
    exact ⟨hη_nonneg, hη_lt⟩
  have hsub : Finset.Ico B M ⊆
      (Finset.range M).filter
        (fun n => Int.fract ((16 : ℝ) ^ n * dipole17BBPConst) ∈ Set.Ico (0 : ℝ) (1 / 2)) := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hhi, hdesert n hlo hhi⟩
  have hcard_ge : 15 * B ≤
      ((Finset.range M).filter
        (fun n => Int.fract ((16 : ℝ) ^ n * dipole17BBPConst) ∈ Set.Ico (0 : ℝ) (1 / 2))).card := by
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Ico] at h1
    have h2 : M - B = 15 * B := by dsimp [M]; omega
    rwa [h2] at h1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp [M]; positivity
  have hfreq_ge : (15 : ℝ) / 16 ≤
      (((Finset.range M).filter
        (fun n => Int.fract ((16 : ℝ) ^ n * dipole17BBPConst) ∈
          Set.Ico (0 : ℝ) (1 / 2))).card : ℝ) / (M : ℝ) := by
    have hcardR : (15 : ℝ) * (B : ℝ) ≤
        (((Finset.range M).filter
          (fun n => Int.fract ((16 : ℝ) ^ n * dipole17BBPConst) ∈
            Set.Ico (0 : ℝ) (1 / 2))).card : ℝ) := by
      exact_mod_cast hcard_ge
    have hMR : (M : ℝ) = 16 * (B : ℝ) := by dsimp [M]; push_cast; ring
    rw [div_le_div_iff₀ (by norm_num) hM_pos, hMR]
    have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
    nlinarith
  linarith

end PiDisjunctivity
