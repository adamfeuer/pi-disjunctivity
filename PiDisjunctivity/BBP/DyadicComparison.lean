/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.BBP.DyadicGrid
public import PiDisjunctivity.BBP.DyadicTailShadow
import Mathlib.Tactic

/-! Common dyadic grid/shadow anchors and the exact conditional finite-hit transfer. -/
public section
namespace PiDisjunctivity.BBPAsymptotics

theorem arbitrarily_large_dyadic_grid_shadows (d B : ℕ) (hd : 0 < d) :
    ∃ s : ℕ, B < s ∧ 128 ≤ s ∧
      0 < orderOf (16 : ZMod (bbpPartialSumRat (2 ^ s)).den) ∧
      (∀ m : ℕ, ∃ t < orderOf (16 : ZMod (bbpPartialSumRat (2 ^ s)).den),
        Int.fract ((16 : ℝ) ^ t * (bbpPartialSumRat (2 ^ s) : ℝ)) =
          Int.fract ((bbpPartialSumRat (2 ^ s) : ℝ) + m / (17 : ℝ) ^ d)) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        |(hexadecimalPrefixIcoCount (bbpPartialSumRat (2 ^ s) : ℝ)
            (orderOf (16 : ZMod (bbpPartialSumRat (2 ^ s)).den)) u v : ℝ) /
          (orderOf (16 : ZMod (bbpPartialSumRat (2 ^ s)).den) : ℝ) - (v - u)| <
          1 / (17 : ℝ) ^ d) ∧
      (∀ h v : ℕ, 1 ≤ h →
        h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊ → v ≤ s / 16 →
        ∃ (z : ℤ) (ε : ℝ),
          (16 : ℝ) ^ (h * (s + 3) + v) * bbpTail (2 ^ s) = (z : ℝ) - ε ∧
          0 < ε ∧ ε < (2 : ℝ) ^ (-(s : ℝ) / 4)) := by
  obtain ⟨s, r, hs, hr, hcong, hlo, hhi⟩ := bbpNearby_exists_dyadic_anchor d (max B 127) hd
  have hsB : B < s := lt_of_le_of_lt (le_max_left B 127) hs
  have hs128 : 128 ≤ s := by have := lt_of_le_of_lt (le_max_right B 127) hs; omega
  refine ⟨s, hsB, hs128, bbpPartialSumRat_period_pos _, ?_, ?_, ?_⟩
  · intro m
    exact bbpNearby_prefix_grid_in_period d r (2 ^ s) m hd hr hcong hlo hhi
  · intro u v hu huv hv
    exact bbpNearby_prefix_discrepancy d r (2 ^ s) hd hr hcong hlo hhi u v hu huv hv
  · intro h v hh hsize hv
    exact dyadic_tail_shadow s h v (by omega) hh hsize hv

/-- Total margin for the modular tail error and the later actual BBP tail. -/
@[expose] noncomputable def dyadicShadowError (s : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(s : ℝ) / 4) + 1 / (64 * (((2 ^ s : ℕ) : ℝ) ^ 2))

theorem dyadic_frozen_prefix_hit_transfer (s h v j : ℕ)
    (hs : 32 ≤ s) (hh : 1 ≤ h)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊)
    (hv : v ≤ s / 16) (hj : j = h * (s + 3) + v)
    (a b : ℝ) (ha : 0 ≤ a) (_hab : a < b) (hb : b ≤ 1)
    (hvisit : Int.fract ((16 : ℝ) ^ j * (bbpPartialSumRat (2 ^ s) : ℝ)) ∈
      Set.Ioo (a + dyadicShadowError s) b) :
    bbpRecurrence (2 ^ s + j + 1) ∈ Set.Ioo a b := by
  let N : ℕ := 2 ^ s
  have hN : 0 < N := by dsimp [N]; positivity
  obtain ⟨z, ε, heq, hε, hεb⟩ := dyadic_tail_shadow s h v hs hh hsize hv
  rw [← hj] at heq
  change (16 : ℝ) ^ j * bbpTail N = (z : ℝ) - ε at heq
  have htpos : 0 < bbpTail (N + j) := bbpTail_pos _
  have htb : bbpTail (N + j) ≤ 1 / (64 * (N : ℝ) ^ 2) := by
    apply (bbpTail_le_mass_bound (N + j) (by omega)).trans
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast Nat.le_add_right N j
  let η : ℝ := ε + bbpTail (N + j)
  have hηpos : 0 < η := add_pos hε htpos
  have hηb : η < dyadicShadowError s := by
    dsimp [η, dyadicShadowError, N] at *
    linarith
  have hprefix : bbpPartialSum (N + j) =
      (16 : ℝ) ^ j * bbpPartialSum N + (z : ℝ) - η := by
    calc
      bbpPartialSum (N + j) = (16 : ℝ) ^ (N + j) * Real.pi - bbpTail (N + j) := by
        have h := pow_mul_pi_eq_bbpPartialSum_add_bbpTail (N + j)
        linarith
      _ = (16 : ℝ) ^ j * ((16 : ℝ) ^ N * Real.pi) - bbpTail (N + j) := by
        rw [pow_add]
        ring
      _ = _ := by
        rw [pow_mul_pi_eq_bbpPartialSum_add_bbpTail N, mul_add, heq]
        dsimp [η]
        ring
  rw [cast_bbpPartialSumRat] at hvisit
  change Int.fract ((16 : ℝ) ^ j * bbpPartialSum N) ∈ Set.Ioo (a + dyadicShadowError s) b at hvisit
  have hlo : a < Int.fract ((16 : ℝ) ^ j * bbpPartialSum N) - η := by
    have h := hvisit.1
    linarith
  have hhi : Int.fract ((16 : ℝ) ^ j * bbpPartialSum N) - η < b := by
    have h := hvisit.2
    linarith
  have hfract : Int.fract ((16 : ℝ) ^ j * bbpPartialSum N + (z : ℝ) - η) =
      Int.fract ((16 : ℝ) ^ j * bbpPartialSum N) - η := by
    apply Int.fract_eq_iff.mpr
    refine ⟨by linarith, by linarith, ⌊(16 : ℝ) ^ j * bbpPartialSum N⌋ + z, ?_⟩
    rw [Int.fract]
    push_cast
    ring
  change bbpRecurrence (N + j + 1) ∈ Set.Ioo a b
  rw [bbpRecurrence_succ_eq_fract_bbpPartialSum, hprefix, hfract]
  exact ⟨hlo, hhi⟩

private theorem dyadicShadowError_pos (s : ℕ) : 0 < dyadicShadowError s := by
  unfold dyadicShadowError
  positivity

private theorem dyadicShadowError_le_of_four_mul_le (k s : ℕ) (hks : 4 * k ≤ s) :
    dyadicShadowError s ≤ 2 / ((k : ℝ) + 1) := by
  have hk_lt : (k : ℝ) + 1 ≤ ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_pow_self (by decide : 1 < 2)
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : (2 : ℝ) ^ (-(s : ℝ) / 4) ≤ 1 / ((k : ℝ) + 1) := by
    have hexp : -(s : ℝ) / 4 ≤ -(k : ℝ) := by
      have hsr : (4 : ℝ) * (k : ℝ) ≤ (s : ℝ) := by exact_mod_cast hks
      linarith
    have hrpow : (2 : ℝ) ^ (-(s : ℝ) / 4) ≤ (2 : ℝ) ^ (-(k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hneg : (2 : ℝ) ^ (-(k : ℝ)) = 1 / ((2 ^ k : ℕ) : ℝ) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
      push_cast
      rfl
    rw [hneg] at hrpow
    exact hrpow.trans (one_div_le_one_div_of_le hk_pos hk_lt)
  have h2 : 1 / (64 * (((2 ^ s : ℕ) : ℝ) ^ 2)) ≤ 1 / ((k : ℝ) + 1) := by
    have hks' : k ≤ s := by omega
    have hpow : ((2 ^ k : ℕ) : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hks'
    have h64 : (k : ℝ) + 1 ≤ 64 * (((2 ^ s : ℕ) : ℝ) ^ 2) := by
      have h1le : (1 : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_pow s 2 (by decide)
      nlinarith
    exact one_div_le_one_div_of_le hk_pos h64
  unfold dyadicShadowError
  exact (add_le_add h1 h2).trans_eq (by ring)

private theorem exists_threshold_dyadicShadowError_lt {δ : ℝ} (hδ : 0 < δ) (B : ℕ) :
    ∃ B' : ℕ, ∀ s : ℕ, B' < s → B < s ∧ dyadicShadowError s < δ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / δ)
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hbound_k : 2 / ((k : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ hk_pos]
    have hk' : 2 < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
    linarith
  refine ⟨max B (4 * k), fun s hs => ⟨lt_of_le_of_lt (le_max_left _ _) hs, ?_⟩⟩
  have h4k : 4 * k ≤ s := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hs)
  exact (dyadicShadowError_le_of_four_mul_le k s h4k).trans_lt hbound_k

/-- A frozen-prefix placement at a permitted shift also transfers directly to the pure π orbit. -/
theorem dyadic_pi_orbit_hit_of_frozen_prefix (s h v j : ℕ)
    (hs : 32 ≤ s) (hh : 1 ≤ h)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊)
    (hv : v ≤ s / 16) (hj : j = h * (s + 3) + v)
    (a b : ℝ) (ha : 0 ≤ a) (_hab : a < b) (hb : b ≤ 1)
    (hvisit : Int.fract ((16 : ℝ) ^ j * (bbpPartialSumRat (2 ^ s) : ℝ)) ∈
      Set.Ioo (a + dyadicShadowError s) b) :
    Int.fract ((16 : ℝ) ^ (2 ^ s + j) * Real.pi) ∈ Set.Ioo a b := by
  let N : ℕ := 2 ^ s
  obtain ⟨z, ε, heq, hε, hεb⟩ := dyadic_tail_shadow s h v hs hh hsize hv
  rw [← hj] at heq
  change (16 : ℝ) ^ j * bbpTail N = (z : ℝ) - ε at heq
  have hεerr : ε < dyadicShadowError s := by
    unfold dyadicShadowError
    have hpos : (0 : ℝ) < 1 / (64 * (((2 ^ s : ℕ) : ℝ) ^ 2)) := by positivity
    linarith
  have hpi : (16 : ℝ) ^ (N + j) * Real.pi =
      (16 : ℝ) ^ j * bbpPartialSum N + (z : ℝ) - ε := by
    calc
      (16 : ℝ) ^ (N + j) * Real.pi = (16 : ℝ) ^ j * ((16 : ℝ) ^ N * Real.pi) := by
        rw [pow_add]; ring
      _ = (16 : ℝ) ^ j * (bbpPartialSum N + bbpTail N) := by
        rw [pow_mul_pi_eq_bbpPartialSum_add_bbpTail N]
      _ = _ := by
        rw [mul_add, heq]
        ring
  rw [cast_bbpPartialSumRat] at hvisit
  change Int.fract ((16 : ℝ) ^ j * bbpPartialSum N) ∈ Set.Ioo (a + dyadicShadowError s) b at hvisit
  have hlo : a < Int.fract ((16 : ℝ) ^ j * bbpPartialSum N) - ε := by
    linarith [hvisit.1, hεerr]
  have hhi : Int.fract ((16 : ℝ) ^ j * bbpPartialSum N) - ε < b := by
    linarith [hvisit.2, hε]
  have hfract : Int.fract ((16 : ℝ) ^ j * bbpPartialSum N + (z : ℝ) - ε) =
      Int.fract ((16 : ℝ) ^ j * bbpPartialSum N) - ε := by
    apply Int.fract_eq_iff.mpr
    refine ⟨by linarith [ha, hlo], by linarith [hb, hhi],
      ⌊(16 : ℝ) ^ j * bbpPartialSum N⌋ + z, ?_⟩
    rw [Int.fract]
    push_cast
    ring
  change Int.fract ((16 : ℝ) ^ (N + j) * Real.pi) ∈ Set.Ioo a b
  rw [hpi, hfract]
  exact ⟨hlo, hhi⟩

/-- Reverse pointwise transfer from an interior recurrence hit at a permitted shift back to
frozen-prefix placement with margin `dyadicShadowError s`. -/
theorem dyadic_frozen_prefix_hit_of_recurrence_margin (s h v j : ℕ)
    (hs : 32 ≤ s) (hh : 1 ≤ h)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊)
    (hv : v ≤ s / 16) (hj : j = h * (s + 3) + v)
    (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hrec : bbpRecurrence (2 ^ s + j + 1) ∈
      Set.Ioo (a + dyadicShadowError s) (b - dyadicShadowError s)) :
    Int.fract ((16 : ℝ) ^ j * (bbpPartialSumRat (2 ^ s) : ℝ)) ∈
      Set.Ioo (a + dyadicShadowError s) b := by
  let N : ℕ := 2 ^ s
  have hN : 0 < N := by dsimp [N]; positivity
  obtain ⟨z, ε, heq, hε, hεb⟩ := dyadic_tail_shadow s h v hs hh hsize hv
  rw [← hj] at heq
  change (16 : ℝ) ^ j * bbpTail N = (z : ℝ) - ε at heq
  have htpos : 0 < bbpTail (N + j) := bbpTail_pos _
  have htb : bbpTail (N + j) ≤ 1 / (64 * (N : ℝ) ^ 2) := by
    apply (bbpTail_le_mass_bound (N + j) (by omega)).trans
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast Nat.le_add_right N j
  let η : ℝ := ε + bbpTail (N + j)
  have hηpos : 0 < η := add_pos hε htpos
  have hηb : η < dyadicShadowError s := by
    dsimp [η, dyadicShadowError, N] at *
    linarith
  have hprefix : (16 : ℝ) ^ j * bbpPartialSum N =
      bbpPartialSum (N + j) - (z : ℝ) + η := by
    have h1 := pow_mul_pi_eq_bbpPartialSum_add_bbpTail (N + j)
    have h2 := pow_mul_pi_eq_bbpPartialSum_add_bbpTail N
    have h3 : (16 : ℝ) ^ (N + j) * Real.pi = (16 : ℝ) ^ j * ((16 : ℝ) ^ N * Real.pi) := by
      rw [pow_add]; ring
    rw [h2, mul_add, heq] at h3
    dsimp [η]
    linarith
  change bbpRecurrence (N + j + 1) ∈
    Set.Ioo (a + dyadicShadowError s) (b - dyadicShadowError s) at hrec
  rw [bbpRecurrence_succ_eq_fract_bbpPartialSum] at hrec
  have herr_pos := dyadicShadowError_pos s
  have hlo : a + dyadicShadowError s < Int.fract (bbpPartialSum (N + j)) + η := by
    linarith [hrec.1, hηpos]
  have hhi : Int.fract (bbpPartialSum (N + j)) + η < b := by
    linarith [hrec.2, hηb]
  have hfract : Int.fract (bbpPartialSum (N + j) - (z : ℝ) + η) =
      Int.fract (bbpPartialSum (N + j)) + η := by
    apply Int.fract_eq_iff.mpr
    refine ⟨by linarith [ha, herr_pos, hlo], by linarith [hb, hhi],
      ⌊bbpPartialSum (N + j)⌋ - z, ?_⟩
    rw [Int.fract]
    push_cast
    ring
  rw [cast_bbpPartialSumRat]
  change Int.fract ((16 : ℝ) ^ j * bbpPartialSum N) ∈ Set.Ioo (a + dyadicShadowError s) b
  rw [hprefix, hfract]
  exact ⟨hlo, hhi⟩

/-- Reverse pointwise transfer from an interior pure π-orbit hit at a permitted shift back to
frozen-prefix placement with margin `dyadicShadowError s`. -/
theorem dyadic_frozen_prefix_hit_of_pi_orbit_margin (s h v j : ℕ)
    (hs : 32 ≤ s) (hh : 1 ≤ h)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊)
    (hv : v ≤ s / 16) (hj : j = h * (s + 3) + v)
    (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1)
    (horbit : Int.fract ((16 : ℝ) ^ (2 ^ s + j) * Real.pi) ∈
      Set.Ioo (a + dyadicShadowError s) (b - (2 : ℝ) ^ (-(s : ℝ) / 4))) :
    Int.fract ((16 : ℝ) ^ j * (bbpPartialSumRat (2 ^ s) : ℝ)) ∈
      Set.Ioo (a + dyadicShadowError s) b := by
  let N : ℕ := 2 ^ s
  obtain ⟨z, ε, heq, hε, hεb⟩ := dyadic_tail_shadow s h v hs hh hsize hv
  rw [← hj] at heq
  change (16 : ℝ) ^ j * bbpTail N = (z : ℝ) - ε at heq
  have hprefix : (16 : ℝ) ^ j * bbpPartialSum N =
      (16 : ℝ) ^ (N + j) * Real.pi - (z : ℝ) + ε := by
    have h2 := pow_mul_pi_eq_bbpPartialSum_add_bbpTail N
    have h3 : (16 : ℝ) ^ (N + j) * Real.pi = (16 : ℝ) ^ j * ((16 : ℝ) ^ N * Real.pi) := by
      rw [pow_add]; ring
    rw [h2, mul_add, heq] at h3
    linarith
  change Int.fract ((16 : ℝ) ^ (N + j) * Real.pi) ∈
    Set.Ioo (a + dyadicShadowError s) (b - (2 : ℝ) ^ (-(s : ℝ) / 4)) at horbit
  have herr_pos := dyadicShadowError_pos s
  have hlo : a + dyadicShadowError s < Int.fract ((16 : ℝ) ^ (N + j) * Real.pi) + ε := by
    linarith [horbit.1, hε]
  have hhi : Int.fract ((16 : ℝ) ^ (N + j) * Real.pi) + ε < b := by
    linarith [horbit.2, hεb]
  have hfract : Int.fract ((16 : ℝ) ^ (N + j) * Real.pi - (z : ℝ) + ε) =
      Int.fract ((16 : ℝ) ^ (N + j) * Real.pi) + ε := by
    apply Int.fract_eq_iff.mpr
    refine ⟨by linarith [ha, herr_pos, hlo], by linarith [hb, hhi],
      ⌊(16 : ℝ) ^ (N + j) * Real.pi⌋ - z, ?_⟩
    rw [Int.fract]
    push_cast
    ring
  rw [cast_bbpPartialSumRat]
  change Int.fract ((16 : ℝ) ^ j * bbpPartialSum N) ∈ Set.Ioo (a + dyadicShadowError s) b
  rw [hprefix, hfract]
  exact ⟨hlo, hhi⟩

/-- Cofinal permitted-shift frozen-prefix placement is logically equivalent to cofinal visitation
of `bbpRecurrence` restricted to the permitted dyadic shifts `2 ^ s + (h * (s + 3) + v) + 1`. -/
theorem dyadic_frozen_prefix_placement_iff_sparse_recurrence :
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ B : ℕ, ∃ s h v : ℕ, B < s ∧ 32 ≤ s ∧ 1 ≤ h ∧
        h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊ ∧ v ≤ s / 16 ∧
        Int.fract ((16 : ℝ) ^ (h * (s + 3) + v) * (bbpPartialSumRat (2 ^ s) : ℝ)) ∈
          Set.Ioo (a + dyadicShadowError s) b) ↔
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ B : ℕ, ∃ s h v : ℕ, B < s ∧ 32 ≤ s ∧ 1 ≤ h ∧
        h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊ ∧ v ≤ s / 16 ∧
        bbpRecurrence (2 ^ s + (h * (s + 3) + v) + 1) ∈ Set.Ioo a b) := by
  constructor
  · intro hplace a b ha hab hb B
    obtain ⟨s, h, v, hBs, hs32, hh, hsize, hv, hvisit⟩ := hplace a b ha hab hb B
    exact ⟨s, h, v, hBs, hs32, hh, hsize, hv,
      dyadic_frozen_prefix_hit_transfer s h v (h * (s + 3) + v) hs32 hh hsize hv rfl
        a b ha hab hb hvisit⟩
  · intro hrec a b ha hab hb B
    let δ : ℝ := (b - a) / 3
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨B', hB'⟩ := exists_threshold_dyadicShadowError_lt hδ B
    obtain ⟨s, h, v, hB's, hs32, hh, hsize, hv, hhit⟩ :=
      hrec (a + δ) (b - δ) (by linarith) (by dsimp [δ]; linarith) (by linarith) B'
    obtain ⟨hBs, herr⟩ := hB' s hB's
    refine ⟨s, h, v, hBs, hs32, hh, hsize, hv, ?_⟩
    apply dyadic_frozen_prefix_hit_of_recurrence_margin s h v (h * (s + 3) + v)
      hs32 hh hsize hv rfl a b ha hb
    exact ⟨by linarith [hhit.1, herr], by linarith [hhit.2, herr]⟩

/-- Cofinal permitted-shift frozen-prefix placement is logically equivalent to cofinal visitation
of the pure π hexadecimal orbit restricted to the permitted dyadic shifts
`2 ^ s + (h * (s + 3) + v)`. -/
theorem dyadic_frozen_prefix_placement_iff_sparse_pi_orbit :
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ B : ℕ, ∃ s h v : ℕ, B < s ∧ 32 ≤ s ∧ 1 ≤ h ∧
        h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊ ∧ v ≤ s / 16 ∧
        Int.fract ((16 : ℝ) ^ (h * (s + 3) + v) * (bbpPartialSumRat (2 ^ s) : ℝ)) ∈
          Set.Ioo (a + dyadicShadowError s) b) ↔
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ B : ℕ, ∃ s h v : ℕ, B < s ∧ 32 ≤ s ∧ 1 ≤ h ∧
        h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊ ∧ v ≤ s / 16 ∧
        Int.fract ((16 : ℝ) ^ (2 ^ s + (h * (s + 3) + v)) * Real.pi) ∈ Set.Ioo a b) := by
  constructor
  · intro hplace a b ha hab hb B
    obtain ⟨s, h, v, hBs, hs32, hh, hsize, hv, hvisit⟩ := hplace a b ha hab hb B
    exact ⟨s, h, v, hBs, hs32, hh, hsize, hv,
      dyadic_pi_orbit_hit_of_frozen_prefix s h v (h * (s + 3) + v) hs32 hh hsize hv rfl
        a b ha hab hb hvisit⟩
  · intro horb a b ha hab hb B
    let δ : ℝ := (b - a) / 3
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨B', hB'⟩ := exists_threshold_dyadicShadowError_lt hδ B
    obtain ⟨s, h, v, hB's, hs32, hh, hsize, hv, hhit⟩ :=
      horb (a + δ) (b - δ) (by linarith) (by dsimp [δ]; linarith) (by linarith) B'
    obtain ⟨hBs, herr⟩ := hB' s hB's
    have hrpow : (2 : ℝ) ^ (-(s : ℝ) / 4) < dyadicShadowError s := by
      unfold dyadicShadowError
      have hp : (0 : ℝ) < 1 / (64 * (((2 ^ s : ℕ) : ℝ) ^ 2)) := by positivity
      linarith
    refine ⟨s, h, v, hBs, hs32, hh, hsize, hv, ?_⟩
    apply dyadic_frozen_prefix_hit_of_pi_orbit_margin s h v (h * (s + 3) + v)
      hs32 hh hsize hv rfl a b ha hb
    exact ⟨by linarith [hhit.1, herr], by linarith [hhit.2, herr, hrpow]⟩

/-- Cofinal permitted-shift frozen-prefix placement unconditionally implies the full M4
universal late-visitation contract `V` (while remaining strictly stronger on generic orbits). -/
theorem bbpRecurrence_hitsOpenIntervals_late_of_dyadic_prefix_placement
    (hplace : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ B : ℕ, ∃ s h v : ℕ, B < s ∧ 32 ≤ s ∧ 1 ≤ h ∧
        h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊ ∧ v ≤ s / 16 ∧
        Int.fract ((16 : ℝ) ^ (h * (s + 3) + v) * (bbpPartialSumRat (2 ^ s) : ℝ)) ∈
          Set.Ioo (a + dyadicShadowError s) b) :
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, bbpRecurrence (n + 1) ∈ Set.Ioo a b := by
  intro a b ha hab hb N
  obtain ⟨s, h, v, hNs, hs32, hh, hsize, hv, hvisit⟩ := hplace a b ha hab hb N
  refine ⟨2 ^ s + (h * (s + 3) + v), ?_,
    dyadic_frozen_prefix_hit_transfer s h v (h * (s + 3) + v) hs32 hh hsize hv rfl
      a b ha hab hb hvisit⟩
  have hs_pow : s < 2 ^ s := Nat.lt_pow_self (by decide : 1 < 2)
  omega

end PiDisjunctivity.BBPAsymptotics
