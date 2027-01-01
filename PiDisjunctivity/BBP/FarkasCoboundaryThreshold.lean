/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import PiDisjunctivity.BBP.BinaryAnnularSubshift

import Mathlib.Tactic

/-!
# Universal Farkas coboundary ceilings, Pisot annular SFT dynamics, and `{1, 17}` Weyl threshold

This module formalizes three coupled results on binary-annular avoidance, measure-invariance
coboundary ceilings, and two-mode `{1, 17}` Weyl thresholds:

1. **Exact 16-state to 8-state 4-bit de Bruijn transition pruning and Pisot–Vijayaraghavan
   Perron quartic of `binaryAnnularBand` avoidance (`Σ_ann = Σ_{run ≥ 4}`):**
   - Building on `isShortInteriorRun5` in `BinaryAnnularSubshift.lean`, the 16-state 4-bit de
     Bruijn transition relation `annularTrans4` prunes all `8` non-recurrent states in at most two
     steps (`transientAnnular4_dies_in_two_steps`), leaving the exact `8`-state recurrent core
     `isRecurrentAnnular4` (`{0, 1, 3, 7, 8, 12, 14, 15}`, `card_recurrentAnnular4 = 8`) with
     run-length-`≥ 4` transitions (`recurrentAnnular4_transitions`) and zero non-constant periodic
     sequences of periods `2 ≤ p ≤ 7` (`annular_no_nonconstant_period_two_to_seven`). Along any
     irrational orbit eventually avoiding `binaryAnnularBand`, every 4-bit prefix
     `⌊16 * Int.fract (2 ^ m * x)⌋.toNat` lies in `isRecurrentAnnular4`
     (`irrational_avoid_binaryAnnularBand_four_bit_recurrent`).
   - The Perron–Frobenius quartic `annularPisotQuartic t = t ^ 4 - t ^ 3 - 1` has a unique positive
     real root `lam ∈ (1380277 / 1000000, 1380278 / 1000000)`
     (`existsUnique_pos_root_annularPisotQuartic`, `annularPisotRoot_mem_Ioo`), a unique negative
     real root `r₂ ∈ (-819173 / 1000000, -819172 / 1000000)`
     (`existsUnique_neg_root_annularPisotQuartic`, `annularNegRoot_mem_Ioo`), and satisfies the
     Pisot–Vijayaraghavan property: every complex root `z ≠ (lam : ℂ)` satisfies
     `‖z‖ ^ 2 < 885 / 1000 < 1` (`annularPisotQuartic_complex_root_pisot`).

2. **Universal measure-invariance Farkas coboundary ceiling and Fermat `1/17 + 1/257` dual cap:**
   - For any Borel probability measure `μ` supported on `K ⊆ ℝ`, any measure-preserving map
     `T : ℝ → ℝ` (`MeasureTheory.MeasurePreserving T μ μ`, including non-injective expanding maps
     such as `u ↦ Int.fract (16 * u)`), and any `μ`-integrable coboundary potential `φ : ℝ → ℝ`,
     integrating `a₀ + trigCosSinSum H a b x + φ (T x) - φ x ≤ 0` against `μ` annihilates the
     coboundary identically and forces `a₀ ≤ M * trigAmpSum H a b` whenever every mode `h ∈ H`
     satisfies `√((∫ cos(2π h x) ∂μ)² + (∫ sin(2π h x) ∂μ)²) ≤ M`
     (`farkas_coboundary_measure_ceiling`).
   - Evaluating against the convex `T₁₆`-invariant Fermat cycle mixture
     `(9 / 25) * μ_{1/17} + (16 / 25) * μ_{1/257}` on `{1/17, 16/17, 1/257, 16/257, 241/257,
     256/257} ⊆ E₄ ⊆ [0, 1/16] ∪ [15/16, 1)` proves unconditionally—for *every* arbitrary function
     `φ : ℝ → ℝ` (any coboundary step depth, zero regularity required)—that any `{1, 17}` minorant
     on `[0, 1/16] ∪ [15/16, 1)` (`farkas_two_mode_1_17_ceiling_951481`) or on the 4-step avoidance
     set `E₄` (`farkas_two_mode_1_17_four_step_ceiling_951481`) satisfies
     `a₀ ≤ (951481 / 1000000) * trigAmpSum {1, 17} a b`.

3. **General `k`-step coboundary telescoping and `0.951400` `{1, 17}` certificate:**
   - Any `k`-step trigonometric coboundary minorant on `[0, 1) \ (1/16, 15/16)` converts uniform
     exponential-sum bounds `< a₀ / trigAmpSum H a b` on `H` into cofinal visits to
     `Set.Ioo (1 / 16) (15 / 16)` (`cofinal_mem_Ioo_of_k_step_trig_coboundary`).
   - Alongside the 1-step static `cos(π / 8) > 923879 / 1000000` single-mode minorant
     (`one_step_cos_pi_div_eight_minorant`, `cos_pi_div_eight_gt_923879`), the explicit
     4-step `{1, 17}` minorant with 3-step coboundary `twoModeCoboundary3` is certified strictly
     non-positive across all `4`-step boundary points (`two_mode_four_step_minorant_9514`), closing
     the `{1, 17}` primal–dual sandwich to `[951400 / 1000000, 951481 / 1000000]` (width `0.000081`)
     and reducing cofinal `(1 / 16, 15 / 16)` crossings for any real `x` (and `Real.pi`) to a
     constant-factor `< 9514 / 10000 = 0.9514` two-mode `{1, 17}` Weyl saving
     (`cofinal_mem_Ioo_one_sixteenth_of_two_mode_9514`,
     `pi_cofinal_mem_Ioo_one_sixteenth_of_two_mode_9514`).

Universal base-`16` visitation `V`, `H(Real.pi)`, establishing a `< 0.9514` `{1, 17}` Weyl saving
for `Real.pi`, M4, and `PiHexadecimalDisjunctivity` remain open.
-/

public section

namespace PiDisjunctivity

/-! ## Section 1: `Σ_ann = Σ_{run ≥ 4}` 4-bit de Bruijn pruning and Pisot Perron quartic -/

/-- The 16-state 4-bit de Bruijn transition relation avoiding the 14 forbidden 5-bit windows
`isShortInteriorRun5`: `u → v` is allowed iff the low 3 bits of `u` match the high 3 bits of `v`
and the combined 5-bit word `2 * u + (v % 2)` avoids `isShortInteriorRun5`. -/
@[expose] def annularTrans4 (u v : Fin 16) : Bool :=
  (v.1 / 2 == u.1 % 8) &&
    !isShortInteriorRun5 ⟨2 * u.1 + v.1 % 2, by omega⟩

/-- The `8` recurrent 4-bit binary annular states `{0, 1, 3, 7, 8, 12, 14, 15}`
(`0000, 0001, 0011, 0111, 1000, 1100, 1110, 1111`), encoding the 4-bit suffix of binary sequences
with all interior runs of length at least `4`. -/
@[expose] def isRecurrentAnnular4 (u : Fin 16) : Bool :=
  u.1 == 0 || u.1 == 1 || u.1 == 3 || u.1 == 7 ||
    u.1 == 8 || u.1 == 12 || u.1 == 14 || u.1 == 15

/-- The Perron–Frobenius quartic `t ^ 4 - t ^ 3 - 1` of the 8-state recurrent annular subshift
`Σ_ann = Σ_{run ≥ 4}`. -/
@[expose] def annularPisotQuartic (t : ℝ) : ℝ :=
  t ^ 4 - t ^ 3 - 1

/-- Exactly `8` of the `16` 4-bit states belong to `isRecurrentAnnular4`. -/
theorem card_recurrentAnnular4 :
    (Finset.univ.filter (fun u : Fin 16 => isRecurrentAnnular4 u = true)).card = 8 := by
  decide

/-- Every non-recurrent 4-bit state (`isRecurrentAnnular4 u = false`) dies in at most `2` steps:
it admits no 2-step allowed transition `u → v → w` in `annularTrans4`. -/
theorem transientAnnular4_dies_in_two_steps (u v w : Fin 16)
    (hu : isRecurrentAnnular4 u = false) :
    ¬ (annularTrans4 u v = true ∧ annularTrans4 v w = true) := by
  revert u v w
  decide

/-- Exact run-length-`≥ 4` transition law on the `8` recurrent 4-bit states: `0000` branches to
`{0000, 0001}`, `0001 → 0011 → 0111 → 1111` is forced, `1111` branches to `{1110, 1111}`, and
`1110 → 1100 → 1000 → 0000` is forced. -/
theorem recurrentAnnular4_transitions (u v : Fin 16)
    (hu : isRecurrentAnnular4 u = true) (hv : isRecurrentAnnular4 v = true) :
    annularTrans4 u v = true ↔
      (u.1 = 0 ∧ (v.1 = 0 ∨ v.1 = 1)) ∨
      (u.1 = 1 ∧ v.1 = 3) ∨
      (u.1 = 3 ∧ v.1 = 7) ∨
      (u.1 = 7 ∧ v.1 = 15) ∨
      (u.1 = 15 ∧ (v.1 = 14 ∨ v.1 = 15)) ∨
      (u.1 = 14 ∧ v.1 = 12) ∨
      (u.1 = 12 ∧ v.1 = 8) ∨
      (u.1 = 8 ∧ v.1 = 0) := by
  revert u v
  decide

/-- No non-constant periodic binary word of period `p ∈ {2, 3, 4, 5, 6, 7}` avoids
`isShortInteriorRun5` across all `p` cyclic 5-bit windows. -/
theorem annular_no_nonconstant_period_two_to_seven (p : ℕ) (hp2 : 2 ≤ p) (hp7 : p ≤ 7)
    (mask : Fin 128) (hmask_lt : mask.1 < 2 ^ p) (hpos : 0 < mask.1)
    (hne : mask.1 ≠ 2 ^ p - 1) :
    ∃ i < p,
      isShortInteriorRun5
        ⟨16 * ((mask.1 / 2 ^ (i % p)) % 2) +
          8 * ((mask.1 / 2 ^ ((i + 1) % p)) % 2) +
          4 * ((mask.1 / 2 ^ ((i + 2) % p)) % 2) +
          2 * ((mask.1 / 2 ^ ((i + 3) % p)) % 2) +
          ((mask.1 / 2 ^ ((i + 4) % p)) % 2), by omega⟩ = true := by
  have hp : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · revert mask
      decide

/-- For `u ∈ [0, 1)`, the 4-bit prefix `⌊16 * u⌋.toNat` is strictly less than `16`. -/
theorem floor_sixteen_mul_toNat_lt {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ⌊16 * u⌋.toNat < 16 := by
  have h0 : (0 : ℤ) ≤ ⌊16 * u⌋ := Int.floor_nonneg.mpr (by linarith)
  have hlt : ⌊16 * u⌋ < (16 : ℤ) := Int.floor_lt.mpr (by norm_num; linarith)
  omega

/-- Along any irrational binary orbit eventually avoiding `binaryAnnularBand` from `M₀` onward,
every 4-bit prefix `⌊16 * Int.fract (2 ^ m * x)⌋.toNat` (`m ≥ M₀`) lies in the `8`-state recurrent
core `isRecurrentAnnular4`. -/
theorem irrational_avoid_binaryAnnularBand_four_bit_recurrent {x : ℝ} (hx : Irrational x)
    (M₀ : ℕ) (havoid : ∀ m ≥ M₀, Int.fract ((2 : ℝ) ^ m * x) ∉ binaryAnnularBand) :
    ∀ m ≥ M₀,
      isRecurrentAnnular4
        ⟨⌊16 * Int.fract ((2 : ℝ) ^ m * x)⌋.toNat,
          floor_sixteen_mul_toNat_lt (Int.fract_nonneg _) (Int.fract_lt_one _)⟩ = true := by
  intro m hm
  have hfl4 : ∀ k : ℕ, ⌊16 * Int.fract ((2 : ℝ) ^ k * x)⌋.toNat = binWindow5 x k / 2 := by
    intro k
    have h32 := floor_thirtyTwo_fract_eq_binWindow5 x k
    set u : ℝ := Int.fract ((2 : ℝ) ^ k * x)
    have hu0 : 0 ≤ u := Int.fract_nonneg _
    have ha0 : (0 : ℤ) ≤ ⌊16 * u⌋ := Int.floor_nonneg.mpr (by linarith)
    have hb0 : (0 : ℤ) ≤ ⌊32 * u⌋ := Int.floor_nonneg.mpr (by linarith)
    have hle1 : (2 : ℤ) * ⌊16 * u⌋ ≤ ⌊32 * u⌋ := by
      apply Int.le_floor.mpr
      have h := Int.floor_le (16 * u)
      push_cast
      linarith
    have hlt1 : ⌊32 * u⌋ < (2 : ℤ) * ⌊16 * u⌋ + 2 := by
      apply Int.floor_lt.mpr
      have h := Int.lt_floor_add_one (16 * u)
      push_cast
      linarith
    omega
  let s0 : Fin 16 := ⟨binWindow5 x m / 2, by have := binWindow5_lt x m; omega⟩
  let s1 : Fin 16 := ⟨binWindow5 x (m + 1) / 2, by have := binWindow5_lt x (m + 1); omega⟩
  let s2 : Fin 16 := ⟨binWindow5 x (m + 2) / 2, by have := binWindow5_lt x (m + 2); omega⟩
  have hwin_shift : ∀ k : ℕ,
      2 * (binWindow5 x k / 2) + (binWindow5 x (k + 1) / 2) % 2 = binWindow5 x k ∧
      (binWindow5 x (k + 1) / 2) / 2 = (binWindow5 x k / 2) % 8 := by
    intro k
    unfold binWindow5
    have e2 : k + 1 + 1 = k + 2 := by omega
    have e3 : k + 1 + 2 = k + 3 := by omega
    have e4 : k + 1 + 3 = k + 4 := by omega
    have e5 : k + 1 + 4 = k + 5 := by omega
    rw [e2, e3, e4, e5]
    have b0 := binOrbitBit_lt_two x k
    have b1 := binOrbitBit_lt_two x (k + 1)
    have b2 := binOrbitBit_lt_two x (k + 2)
    have b3 := binOrbitBit_lt_two x (k + 3)
    have b4 := binOrbitBit_lt_two x (k + 4)
    have b5 := binOrbitBit_lt_two x (k + 5)
    omega
  have htr0 : annularTrans4 s0 s1 = true := by
    have hnot0 : isShortInteriorRun5 ⟨binWindow5 x m, binWindow5_lt x m⟩ = false := by
      cases h : isShortInteriorRun5 ⟨binWindow5 x m, binWindow5_lt x m⟩
      · rfl
      · exfalso
        exact havoid m hm ((irrational_mem_binaryAnnularBand_iff_binWindow5 hx m).mpr h)
    obtain ⟨hw0, hsh0⟩ := hwin_shift m
    simp only [annularTrans4, s0, s1, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
    refine ⟨hsh0, ?_⟩
    have hfin : (⟨2 * (binWindow5 x m / 2) + (binWindow5 x (m + 1) / 2) % 2,
        by have := binWindow5_lt x m; have := binWindow5_lt x (m + 1); omega⟩ : Fin 32) =
        ⟨binWindow5 x m, binWindow5_lt x m⟩ := Fin.ext hw0
    rw [hfin]
    exact hnot0
  have htr1 : annularTrans4 s1 s2 = true := by
    have hnot1 : isShortInteriorRun5 ⟨binWindow5 x (m + 1), binWindow5_lt x (m + 1)⟩ = false := by
      cases h : isShortInteriorRun5 ⟨binWindow5 x (m + 1), binWindow5_lt x (m + 1)⟩
      · rfl
      · exfalso
        exact havoid (m + 1) (by omega)
          ((irrational_mem_binaryAnnularBand_iff_binWindow5 hx (m + 1)).mpr h)
    obtain ⟨hw1, hsh1⟩ := hwin_shift (m + 1)
    simp only [annularTrans4, s1, s2, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
    refine ⟨hsh1, ?_⟩
    have hfin : (⟨2 * (binWindow5 x (m + 1) / 2) + (binWindow5 x (m + 2) / 2) % 2,
        by have := binWindow5_lt x (m + 1); have := binWindow5_lt x (m + 2); omega⟩ : Fin 32) =
        ⟨binWindow5 x (m + 1), binWindow5_lt x (m + 1)⟩ := Fin.ext hw1
    rw [hfin]
    exact hnot1
  have hrec : isRecurrentAnnular4 s0 = true := by
    cases hr : isRecurrentAnnular4 s0
    · exfalso
      exact transientAnnular4_dies_in_two_steps s0 s1 s2 hr ⟨htr0, htr1⟩
    · rfl
  have heq : (⟨⌊16 * Int.fract ((2 : ℝ) ^ m * x)⌋.toNat,
      floor_sixteen_mul_toNat_lt (Int.fract_nonneg _) (Int.fract_lt_one _)⟩ : Fin 16) = s0 :=
    Fin.ext (hfl4 m)
  rw [heq]
  exact hrec

private lemma annularPisotQuartic_neg_on_Icc_zero_three_fourths {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4) : annularPisotQuartic t < 0 := by
  unfold annularPisotQuartic
  have h1 : t ^ 3 * (t - 1) ≤ 0 := by
    have hp : 0 ≤ t ^ 3 := pow_nonneg ht0 3
    nlinarith
  linarith

private lemma annularPisotQuartic_strictMonoOn_Ici_three_fourths :
    StrictMonoOn annularPisotQuartic (Set.Ici (3 / 4 : ℝ)) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  unfold annularPisotQuartic
  have hexp : ∀ t : ℝ, t ^ 4 - t ^ 3 - 1 =
      -(283 / 256 : ℝ) + (9 / 8 : ℝ) * (t - 3 / 4) ^ 2 +
        2 * (t - 3 / 4) ^ 3 + (t - 3 / 4) ^ 4 := by
    intro t; ring
  rw [hexp a, hexp b]
  have hu : 0 ≤ a - 3 / 4 := by linarith
  have huv : a - 3 / 4 < b - 3 / 4 := by linarith
  have h2 : (a - 3 / 4) ^ 2 < (b - 3 / 4) ^ 2 := pow_lt_pow_left₀ huv hu (by decide)
  have h3 : (a - 3 / 4) ^ 3 ≤ (b - 3 / 4) ^ 3 := pow_le_pow_left₀ hu huv.le 3
  have h4 : (a - 3 / 4) ^ 4 ≤ (b - 3 / 4) ^ 4 := pow_le_pow_left₀ hu huv.le 4
  linarith

private lemma annularPisotQuartic_strictAntiOn_Iic_zero :
    StrictAntiOn annularPisotQuartic (Set.Iic (0 : ℝ)) := by
  intro a ha b hb hab
  rw [Set.mem_Iic] at ha hb
  unfold annularPisotQuartic
  have hexp : ∀ t : ℝ, t ^ 4 - t ^ 3 - 1 = (-t) ^ 4 + (-t) ^ 3 - 1 := by
    intro t; ring
  rw [hexp a, hexp b]
  have hb0 : 0 ≤ -b := by linarith
  have hba : -b < -a := by linarith
  have h3 : (-b) ^ 3 < (-a) ^ 3 := pow_lt_pow_left₀ hba hb0 (by decide)
  have h4 : (-b) ^ 4 ≤ (-a) ^ 4 := pow_le_pow_left₀ hb0 hba.le 4
  linarith

/-- Every positive real root of `annularPisotQuartic` lies strictly inside
`(1380277 / 1000000, 1380278 / 1000000)`. -/
theorem annularPisotRoot_mem_Ioo {lam : ℝ} (hpos : 0 < lam)
    (hroot : annularPisotQuartic lam = 0) :
    lam ∈ Set.Ioo (1380277 / 1000000 : ℝ) (1380278 / 1000000) := by
  have hge34 : (3 / 4 : ℝ) < lam := by
    by_contra hle
    push Not at hle
    have hneg := annularPisotQuartic_neg_on_Icc_zero_three_fourths hpos.le hle
    linarith
  have hlo_val : annularPisotQuartic (1380277 / 1000000 : ℝ) < 0 := by
    unfold annularPisotQuartic; norm_num
  have hhi_val : 0 < annularPisotQuartic (1380278 / 1000000 : ℝ) := by
    unfold annularPisotQuartic; norm_num
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · have hm := annularPisotQuartic_strictMonoOn_Ici_three_fourths
        (show (3 / 4 : ℝ) ≤ lam by linarith) (by norm_num : (3 / 4 : ℝ) ≤ 1380277 / 1000000) hlt
      linarith
  · by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith
    · have hm := annularPisotQuartic_strictMonoOn_Ici_three_fourths
        (by norm_num : (3 / 4 : ℝ) ≤ 1380278 / 1000000) (show (3 / 4 : ℝ) ≤ lam by linarith) hgt
      linarith

/-- `annularPisotQuartic` has a unique positive real root. -/
theorem existsUnique_pos_root_annularPisotQuartic :
    ∃! lam : ℝ, 0 < lam ∧ annularPisotQuartic lam = 0 := by
  have hcont : ContinuousOn annularPisotQuartic
      (Set.Icc (1380277 / 1000000 : ℝ) (1380278 / 1000000)) := by
    unfold annularPisotQuartic
    fun_prop
  have hlo : annularPisotQuartic (1380277 / 1000000 : ℝ) ≤ 0 := by
    unfold annularPisotQuartic; norm_num
  have hhi : 0 ≤ annularPisotQuartic (1380278 / 1000000 : ℝ) := by
    unfold annularPisotQuartic; norm_num
  obtain ⟨lam, hmem, hroot⟩ :=
    intermediate_value_Icc (by norm_num : (1380277 / 1000000 : ℝ) ≤ 1380278 / 1000000) hcont
      ⟨hlo, hhi⟩
  have hpos : 0 < lam := by linarith [hmem.1]
  refine ⟨lam, ⟨hpos, hroot⟩, ?_⟩
  rintro y ⟨hy_pos, hy_root⟩
  have hlam_ioo := annularPisotRoot_mem_Ioo hpos hroot
  have hy_ioo := annularPisotRoot_mem_Ioo hy_pos hy_root
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm := annularPisotQuartic_strictMonoOn_Ici_three_fourths
      (show (3 / 4 : ℝ) ≤ y by linarith [hy_ioo.1])
      (show (3 / 4 : ℝ) ≤ lam by linarith [hlam_ioo.1]) hlt
    linarith
  · have hm := annularPisotQuartic_strictMonoOn_Ici_three_fourths
      (show (3 / 4 : ℝ) ≤ lam by linarith [hlam_ioo.1])
      (show (3 / 4 : ℝ) ≤ y by linarith [hy_ioo.1]) hgt
    linarith

/-- Every negative real root of `annularPisotQuartic` lies strictly inside
`(-819173 / 1000000, -819172 / 1000000)`. -/
theorem annularNegRoot_mem_Ioo {r₂ : ℝ} (hneg : r₂ < 0)
    (hroot : annularPisotQuartic r₂ = 0) :
    r₂ ∈ Set.Ioo (-819173 / 1000000 : ℝ) (-819172 / 1000000) := by
  have hlo_val : 0 < annularPisotQuartic (-819173 / 1000000 : ℝ) := by
    unfold annularPisotQuartic; norm_num
  have hhi_val : annularPisotQuartic (-819172 / 1000000 : ℝ) < 0 := by
    unfold annularPisotQuartic; norm_num
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · have hm := annularPisotQuartic_strictAntiOn_Iic_zero
        (show r₂ ≤ 0 by linarith) (by norm_num : (-819173 / 1000000 : ℝ) ≤ 0) hlt
      linarith
  · by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith
    · have hm := annularPisotQuartic_strictAntiOn_Iic_zero
        (by norm_num : (-819172 / 1000000 : ℝ) ≤ 0) (show r₂ ≤ 0 by linarith) hgt
      linarith

/-- `annularPisotQuartic` has a unique negative real root. -/
theorem existsUnique_neg_root_annularPisotQuartic :
    ∃! r₂ : ℝ, r₂ < 0 ∧ annularPisotQuartic r₂ = 0 := by
  have hcont : ContinuousOn annularPisotQuartic
      (Set.Icc (-819173 / 1000000 : ℝ) (-819172 / 1000000)) := by
    unfold annularPisotQuartic
    fun_prop
  have hlo : 0 ≤ annularPisotQuartic (-819173 / 1000000 : ℝ) := by
    unfold annularPisotQuartic; norm_num
  have hhi : annularPisotQuartic (-819172 / 1000000 : ℝ) ≤ 0 := by
    unfold annularPisotQuartic; norm_num
  obtain ⟨r₂, hmem, hroot⟩ :=
    intermediate_value_Icc' (by norm_num : (-819173 / 1000000 : ℝ) ≤ -819172 / 1000000) hcont
      ⟨hhi, hlo⟩
  have hneg : r₂ < 0 := by linarith [hmem.2]
  refine ⟨r₂, ⟨hneg, hroot⟩, ?_⟩
  rintro y ⟨hy_neg, hy_root⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm := annularPisotQuartic_strictAntiOn_Iic_zero
      (show y ≤ 0 by linarith) (show r₂ ≤ 0 by linarith) hlt
    linarith
  · have hm := annularPisotQuartic_strictAntiOn_Iic_zero
      (show r₂ ≤ 0 by linarith) (show y ≤ 0 by linarith) hgt
    linarith

/-- **Pisot–Vijayaraghavan theorem for `annularPisotQuartic`:** For the unique positive Perron root
`lam` of `t ^ 4 - t ^ 3 - 1 = 0`, every complex root `z : ℂ` of `z ^ 4 - z ^ 3 - 1 = 0` other than
`(lam : ℂ)` satisfies `‖z‖ ^ 2 < 885 / 1000` (and hence lies strictly inside the open unit disk). -/
theorem annularPisotQuartic_complex_root_pisot {lam : ℝ} (hpos : 0 < lam)
    (hlam : annularPisotQuartic lam = 0) {z : ℂ} (hz : z ^ 4 - z ^ 3 - 1 = 0)
    (hne : z ≠ (lam : ℂ)) :
    ‖z‖ ^ 2 < 885 / 1000 := by
  obtain ⟨r₂, ⟨hr₂_neg, hr₂_root⟩, _⟩ := existsUnique_neg_root_annularPisotQuartic
  have hlam_ioo := annularPisotRoot_mem_Ioo hpos hlam
  have hr₂_ioo := annularNegRoot_mem_Ioo hr₂_neg hr₂_root
  unfold annularPisotQuartic at hlam hr₂_root
  have hr₂_ne_lam : r₂ - lam ≠ 0 := by linarith [hlam_ioo.1, hr₂_ioo.2]
  set p : ℝ := lam + r₂ - 1
  set q : ℝ := r₂ ^ 2 + (lam - 1) * r₂ + lam * (lam - 1)
  have hcub_r₂ : r₂ ^ 3 + (lam - 1) * r₂ ^ 2 + lam * (lam - 1) * r₂ + lam ^ 2 * (lam - 1) = 0 := by
    have h1 : (r₂ - lam) *
        (r₂ ^ 3 + (lam - 1) * r₂ ^ 2 + lam * (lam - 1) * r₂ + lam ^ 2 * (lam - 1)) =
        (r₂ ^ 4 - r₂ ^ 3 - 1) - (lam ^ 4 - lam ^ 3 - 1) := by
      ring
    rw [hr₂_root, hlam, sub_self] at h1
    exact (mul_eq_zero.mp h1).resolve_left hr₂_ne_lam
  have hpoly_fac : ∀ w : ℂ, w ^ 4 - w ^ 3 - 1 =
      (w - (lam : ℂ)) * (w - (r₂ : ℂ)) * (w ^ 2 + (p : ℂ) * w + (q : ℂ)) := by
    intro w
    have hlamC : (lam : ℂ) ^ 4 - (lam : ℂ) ^ 3 - 1 = 0 := by exact_mod_cast hlam
    have hcubC :
        (r₂ : ℂ) ^ 3 + ((lam : ℂ) - 1) * (r₂ : ℂ) ^ 2 +
          (lam : ℂ) * ((lam : ℂ) - 1) * (r₂ : ℂ) + (lam : ℂ) ^ 2 * ((lam : ℂ) - 1) = 0 := by
      exact_mod_cast hcub_r₂
    have hpC : (p : ℂ) = (lam : ℂ) + (r₂ : ℂ) - 1 := by dsimp [p]; push_cast; ring
    have hqC : (q : ℂ) =
        (r₂ : ℂ) ^ 2 + ((lam : ℂ) - 1) * (r₂ : ℂ) + (lam : ℂ) * ((lam : ℂ) - 1) := by
      dsimp [q]; push_cast; ring
    rw [hpC, hqC]
    linear_combination hlamC + (w - (lam : ℂ)) * hcubC
  have hprod_q : lam * (-r₂) * q = 1 := by
    have h0 := hpoly_fac 0
    have hC : (-1 : ℂ) = ((lam * r₂ * q : ℝ) : ℂ) := by
      push_cast
      linear_combination h0
    have hR : (-1 : ℝ) = lam * r₂ * q := by exact_mod_cast hC
    linarith
  rw [hpoly_fac z] at hz
  rcases mul_eq_zero.mp hz with hlin | hquad
  · have hzr₂ : z - (r₂ : ℂ) = 0 := (mul_eq_zero.mp hlin).resolve_left (sub_ne_zero.mpr hne)
    have hz_eq : z = (r₂ : ℂ) := sub_eq_zero.mp hzr₂
    rw [hz_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith [hr₂_ioo.1, hr₂_ioo.2]
  · have hquad' : z * z + (p : ℂ) * z + (q : ℂ) = 0 := by
      simpa only [sq] using hquad
    have him_eq : (2 * z.re + p) * z.im = 0 := by
      have him := congr_arg Complex.im hquad'
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im] at him
      linarith
    have hre_eq : z.re ^ 2 - z.im ^ 2 + p * z.re + q = 0 := by
      have hre := congr_arg Complex.re hquad'
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re] at hre
      linarith
    have hden_pos : 0 < lam * (-r₂) := mul_pos hpos (by linarith)
    have hq_eq : q = 1 / (lam * (-r₂)) := by
      apply (eq_div_iff (ne_of_gt hden_pos)).mpr
      linarith [hprod_q]
    have hq_lt : q < 885 / 1000 := by
      have hden_gt : (1000 / 885 : ℝ) < lam * (-r₂) := by
        nlinarith [hlam_ioo.1, hr₂_ioo.2]
      rw [hq_eq, div_lt_iff₀ hden_pos]
      linarith
    have hdisc_neg : p ^ 2 - 4 * q < 0 := by
      have hp_lo : (-438897 / 1000000 : ℝ) < p := by dsimp [p]; linarith [hlam_ioo.1, hr₂_ioo.1]
      have hp_hi : p < -438893 / 1000000 := by dsimp [p]; linarith [hlam_ioo.2, hr₂_ioo.2]
      have hq_gt : (884 / 1000 : ℝ) < q := by
        have hden_lt : lam * (-r₂) < 1000 / 884 := by
          nlinarith [hlam_ioo.2, hr₂_ioo.1]
        rw [hq_eq, lt_div_iff₀ hden_pos]
        linarith
      nlinarith
    have him_ne : z.im ≠ 0 := by
      intro him0
      rw [him0] at hre_eq
      have hcomp : (z.re + p / 2) ^ 2 = (p ^ 2 - 4 * q) / 4 := by linarith
      have hge0 : 0 ≤ (z.re + p / 2) ^ 2 := sq_nonneg _
      linarith
    have hre_val : z.re = -p / 2 := by
      have h2 := (mul_eq_zero.mp him_eq).resolve_right him_ne
      linarith
    have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hnorm_sq]
    have hsum_q : z.re ^ 2 + z.im ^ 2 = q := by
      rw [hre_val] at hre_eq ⊢
      linarith
    linarith

/-! ## Section 2: Universal Farkas coboundary ceiling and Fermat `1/17 + 1/257` dual mixture -/

/-- Real trigonometric polynomial `∑_{h ∈ H} (a_h cos(2π h x) + b_h sin(2π h x))`. -/
@[expose] noncomputable def trigCosSinSum (H : Finset ℕ) (a b : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ h ∈ H,
    (a h * Real.cos (2 * Real.pi * (h : ℝ) * x) +
      b h * Real.sin (2 * Real.pi * (h : ℝ) * x))

/-- Euclidean amplitude `ℓ¹` sum `∑_{h ∈ H} √(a_h² + b_h²)` of a real trigonometric polynomial. -/
@[expose] noncomputable def trigAmpSum (H : Finset ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ h ∈ H, Real.sqrt ((a h) ^ 2 + (b h) ^ 2)

private lemma abs_add_mul_le_sqrt_mul_sqrt (u v c s : ℝ) :
    -(Real.sqrt (u ^ 2 + v ^ 2) * Real.sqrt (c ^ 2 + s ^ 2)) ≤ u * c + v * s := by
  have hlag : (u * c + v * s) ^ 2 ≤ (u ^ 2 + v ^ 2) * (c ^ 2 + s ^ 2) := by
    have : (u ^ 2 + v ^ 2) * (c ^ 2 + s ^ 2) - (u * c + v * s) ^ 2 = (u * s - v * c) ^ 2 := by
      ring
    nlinarith [sq_nonneg (u * s - v * c)]
  have hsqrt : |u * c + v * s| ≤ Real.sqrt (u ^ 2 + v ^ 2) * Real.sqrt (c ^ 2 + s ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (add_nonneg (sq_nonneg u) (sq_nonneg v))]
    exact Real.sqrt_le_sqrt hlag
  exact (abs_le.mp hsqrt).1

private lemma integrable_finset_sum_real (S : Finset ℕ) (f : ℕ → ℝ → ℝ)
    (μ : MeasureTheory.Measure ℝ)
    (hf : ∀ h ∈ S, MeasureTheory.Integrable (f h) μ) :
    MeasureTheory.Integrable (fun x => ∑ h ∈ S, f h x) μ ∧
      (∫ x, (∑ h ∈ S, f h x) ∂μ) = ∑ h ∈ S, ∫ x, f h x ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      have hfa : MeasureTheory.Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ h ∈ s, MeasureTheory.Integrable (f h) μ :=
        fun h hh => hf h (Finset.mem_insert_of_mem hh)
      obtain ⟨hint_s, heq_s⟩ := ih hfs
      have hfun : (fun x => ∑ h ∈ insert a s, f h x) =
          (fun x => f a x + ∑ h ∈ s, f h x) := by
        ext x
        exact Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha]
      refine ⟨hfa.add hint_s, ?_⟩
      rw [MeasureTheory.integral_add hfa hint_s, heq_s]

/-- **Universal measure-invariance Farkas coboundary ceiling:** Let `μ` be any Borel probability
measure supported on `K ⊆ ℝ` (`μ Kᶜ = 0`), `T : ℝ → ℝ` any `μ`-preserving map
(`MeasureTheory.MeasurePreserving T μ μ`), and `φ : ℝ → ℝ` any `μ`-integrable coboundary potential.
If `a₀ + trigCosSinSum H a b x + φ (T x) - φ x ≤ 0` for all `x ∈ K` and every harmonic `h ∈ H`
satisfies `√((∫ cos(2π h x) ∂μ)² + (∫ sin(2π h x) ∂μ)²) ≤ M`, then
`a₀ ≤ M * trigAmpSum H a b`. -/
theorem farkas_coboundary_measure_ceiling
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
    {T : ℝ → ℝ} (hT : MeasureTheory.MeasurePreserving T μ μ)
    {K : Set ℝ} (hK : μ Kᶜ = 0)
    {φ : ℝ → ℝ} (hφ : MeasureTheory.Integrable φ μ)
    (H : Finset ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (M : ℝ)
    (hminor : ∀ x ∈ K, a₀ + trigCosSinSum H a b x + φ (T x) - φ x ≤ 0)
    (hhat : ∀ h ∈ H,
      Real.sqrt
        ((∫ x, Real.cos (2 * Real.pi * (h : ℝ) * x) ∂μ) ^ 2 +
          (∫ x, Real.sin (2 * Real.pi * (h : ℝ) * x) ∂μ) ^ 2) ≤ M) :
    a₀ ≤ M * trigAmpSum H a b := by
  have hφ_map : MeasureTheory.Integrable φ (MeasureTheory.Measure.map T μ) :=
    hT.map_eq.symm ▸ hφ
  have hφT : MeasureTheory.Integrable (fun x => φ (T x)) μ :=
    (MeasureTheory.integrable_map_measure hφ_map.aestronglyMeasurable
      hT.measurable.aemeasurable).1 hφ_map
  have hint_eq : (∫ x, φ (T x) ∂μ) = ∫ x, φ x ∂μ := by
    have hmap := MeasureTheory.integral_map hT.measurable.aemeasurable hφ_map.aestronglyMeasurable
    rw [hT.map_eq] at hmap
    exact hmap.symm
  have hcos_int : ∀ h : ℕ,
      MeasureTheory.Integrable (fun x : ℝ => Real.cos (2 * Real.pi * (h : ℝ) * x)) μ := by
    intro h
    refine MeasureTheory.Integrable.of_bound ?_ 1
      (Filter.Eventually.of_forall fun x => ?_)
    · exact (Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
  have hsin_int : ∀ h : ℕ,
      MeasureTheory.Integrable (fun x : ℝ => Real.sin (2 * Real.pi * (h : ℝ) * x)) μ := by
    intro h
    refine MeasureTheory.Integrable.of_bound ?_ 1
      (Filter.Eventually.of_forall fun x => ?_)
    · exact (Real.continuous_sin.comp (by fun_prop)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
  have htrig_term_int : ∀ h : ℕ,
      MeasureTheory.Integrable
        (fun x : ℝ => a h * Real.cos (2 * Real.pi * (h : ℝ) * x) +
          b h * Real.sin (2 * Real.pi * (h : ℝ) * x)) μ :=
    fun h => ((hcos_int h).const_mul (a h)).add ((hsin_int h).const_mul (b h))
  obtain ⟨htrig_int, htrig_sum_eq⟩ :=
    integrable_finset_sum_real H
      (fun h x => a h * Real.cos (2 * Real.pi * (h : ℝ) * x) +
        b h * Real.sin (2 * Real.pi * (h : ℝ) * x)) μ (fun h _ => htrig_term_int h)
  have htrig_int' : MeasureTheory.Integrable (trigCosSinSum H a b) μ := htrig_int
  have hconst_int : MeasureTheory.Integrable (fun _ : ℝ => a₀) μ :=
    MeasureTheory.integrable_const a₀
  have h12_int : MeasureTheory.Integrable (fun x : ℝ => a₀ + trigCosSinSum H a b x) μ :=
    hconst_int.add htrig_int'
  have h123_int :
      MeasureTheory.Integrable (fun x : ℝ => (a₀ + trigCosSinSum H a b x) + φ (T x)) μ :=
    h12_int.add hφT
  have htot_int : MeasureTheory.Integrable
      (fun x : ℝ => a₀ + trigCosSinSum H a b x + φ (T x) - φ x) μ :=
    h123_int.sub hφ
  have hae : ∀ᵐ x ∂μ, a₀ + trigCosSinSum H a b x + φ (T x) - φ x ≤ 0 := by
    rw [Filter.eventually_iff, MeasureTheory.mem_ae_iff]
    refine MeasureTheory.measure_mono_null (fun x hx => ?_) hK
    intro hxK
    exact hx (hminor x hxK)
  have hint_nonpos : (∫ x, (a₀ + trigCosSinSum H a b x + φ (T x) - φ x) ∂μ) ≤ 0 := by
    have hle := MeasureTheory.integral_mono_ae htot_int (MeasureTheory.integrable_zero _ _ _) hae
    simpa using hle
  have hint_split :
      (∫ x, (a₀ + trigCosSinSum H a b x + φ (T x) - φ x) ∂μ) =
        a₀ + ∫ x, trigCosSinSum H a b x ∂μ := by
    have hsub := MeasureTheory.integral_sub h123_int hφ
    have hadd1 := MeasureTheory.integral_add h12_int hφT
    have hadd2 := MeasureTheory.integral_add hconst_int htrig_int'
    have ha₀ : (∫ _ : ℝ, a₀ ∂μ) = a₀ := by simp
    linarith [hsub, hadd1, hadd2, hint_eq, ha₀]
  rw [hint_split] at hint_nonpos
  have hsum_int : (∫ x, trigCosSinSum H a b x ∂μ) =
      ∑ h ∈ H,
        (a h * (∫ x, Real.cos (2 * Real.pi * (h : ℝ) * x) ∂μ) +
          b h * (∫ x, Real.sin (2 * Real.pi * (h : ℝ) * x) ∂μ)) := by
    unfold trigCosSinSum
    rw [htrig_sum_eq]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [MeasureTheory.integral_add ((hcos_int h).const_mul (a h)) ((hsin_int h).const_mul (b h)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rw [hsum_int] at hint_nonpos
  have hterm_ge : ∀ h ∈ H,
      -(M * Real.sqrt ((a h) ^ 2 + (b h) ^ 2)) ≤
        a h * (∫ x, Real.cos (2 * Real.pi * (h : ℝ) * x) ∂μ) +
          b h * (∫ x, Real.sin (2 * Real.pi * (h : ℝ) * x) ∂μ) := by
    intro h hh
    have hcs := abs_add_mul_le_sqrt_mul_sqrt (a h) (b h)
      (∫ x, Real.cos (2 * Real.pi * (h : ℝ) * x) ∂μ)
      (∫ x, Real.sin (2 * Real.pi * (h : ℝ) * x) ∂μ)
    have hmul :
        Real.sqrt ((a h) ^ 2 + (b h) ^ 2) *
          Real.sqrt ((∫ x, Real.cos (2 * Real.pi * (h : ℝ) * x) ∂μ) ^ 2 +
            (∫ x, Real.sin (2 * Real.pi * (h : ℝ) * x) ∂μ) ^ 2) ≤
        Real.sqrt ((a h) ^ 2 + (b h) ^ 2) * M :=
      mul_le_mul_of_nonneg_left (hhat h hh) (Real.sqrt_nonneg _)
    linarith
  have hsum_ge :
      -(M * trigAmpSum H a b) ≤
        ∑ h ∈ H,
          (a h * (∫ x, Real.cos (2 * Real.pi * (h : ℝ) * x) ∂μ) +
            b h * (∫ x, Real.sin (2 * Real.pi * (h : ℝ) * x) ∂μ)) := by
    unfold trigAmpSum
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum hterm_ge
  linarith

/-! ### Alternating Taylor bounds and 64-bit integer fixed-point enclosures for `Real.cos` -/

private lemma two_pi_bounds_d7 :
    (62831853 / 10000000 : ℝ) < 2 * Real.pi ∧ 2 * Real.pi < (62831854 / 10000000 : ℝ) := by
  exact ⟨by linarith [Real.pi_gt_d20], by linarith [Real.pi_lt_d20]⟩

private lemma cos_ge_one_sub_sq_div_two (u : ℝ) : 1 - u ^ 2 / 2 ≤ Real.cos u := by
  by_cases hu : u = 0
  · subst hu; norm_num
  · exact (Real.one_sub_sq_div_two_lt_cos hu).le

private lemma cos_le_p4 (u : ℝ) : Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  wlog hu : 0 ≤ u
  · have h := this (-u) (by linarith)
    rw [Real.cos_neg] at h
    have h2 : (-u) ^ 2 = u ^ 2 := by ring
    have h4 : (-u) ^ 4 = u ^ 4 := by ring
    linarith
  let f1 (t : ℝ) : ℝ := Real.sin t - (t - t ^ 3 / 6)
  have hf1 : ∀ t ≥ (0 : ℝ), 0 ≤ f1 t := fun t ht => sub_nonneg.mpr (Real.sin_ge_sub_cube ht)
  let g (t : ℝ) : ℝ := (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hdg : ∀ t : ℝ, HasDerivAt g (f1 t) t := by
    intro t
    dsimp [g, f1]
    have hd1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24) (-t + t ^ 3 / 6) t := by
      have hsub := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)
      have hadd := hsub.add ((hasDerivAt_pow 4 t).div_const 24)
      convert hadd using 1
      ring
    convert hd1.sub (Real.hasDerivAt_cos t) using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hdg t).continuousAt.continuousWithinAt
    · exact fun t _ => (hdg t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [(hdg t).deriv]
      exact hf1 t ht.le
  have h0 : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp [g] at h0
  rw [Real.cos_zero] at h0
  linarith

private lemma sin_le_p5 {u : ℝ} (hu : 0 ≤ u) :
    Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
  let g (t : ℝ) : ℝ := (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hdg : ∀ t : ℝ, HasDerivAt g ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := by
    intro t
    dsimp [g]
    have hd1 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120)
        (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
      have h1 := (hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)
      have h2 := h1.add ((hasDerivAt_pow 5 t).div_const 120)
      convert h2 using 1
      push_cast; ring
    exact hd1.sub (Real.hasDerivAt_sin t)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hdg t).continuousAt.continuousWithinAt
    · exact fun t _ => (hdg t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hdg t).deriv]
      linarith [cos_le_p4 t]
  have h0 : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp [g] at h0
  rw [Real.sin_zero] at h0
  linarith

private lemma cos_ge_p6 (u : ℝ) :
    1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 ≤ Real.cos u := by
  wlog hu : 0 ≤ u
  · have h := this (-u) (by linarith)
    rw [Real.cos_neg] at h
    have h2 : (-u) ^ 2 = u ^ 2 := by ring
    have h4 : (-u) ^ 4 = u ^ 4 := by ring
    have h6 : (-u) ^ 6 = u ^ 6 := by ring
    linarith
  let g (t : ℝ) : ℝ := Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hdg : ∀ t : ℝ, HasDerivAt g ((t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) t := by
    intro t
    dsimp [g]
    have hd1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)
        (-t + t ^ 3 / 6 - t ^ 5 / 120) t := by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)
      have h2 := h1.sub ((hasDerivAt_pow 6 t).div_const 720)
      convert h2 using 1
      push_cast; ring
    convert (Real.hasDerivAt_cos t).sub hd1 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hdg t).continuousAt.continuousWithinAt
    · exact fun t _ => (hdg t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [(hdg t).deriv]
      linarith [sin_le_p5 ht.le]
  have h0 : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp [g] at h0
  rw [Real.cos_zero] at h0
  linarith

private lemma sin_ge_p7 {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 ≤ Real.sin u := by
  let g (t : ℝ) : ℝ := Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)
  have hdg : ∀ t : ℝ, HasDerivAt g (Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) t := by
    intro t
    dsimp [g]
    have hd1 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)
        (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) t := by
      have h1 := ((hasDerivAt_id' t).sub
        ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)
      have h2 := h1.sub ((hasDerivAt_pow 7 t).div_const 5040)
      convert h2 using 1
      push_cast; ring
    exact (Real.hasDerivAt_sin t).sub hd1
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hdg t).continuousAt.continuousWithinAt
    · exact fun t _ => (hdg t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hdg t).deriv]
      linarith [cos_ge_p6 t]
  have h0 : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp [g] at h0
  rw [Real.sin_zero] at h0
  linarith

private lemma cos_le_p8 (u : ℝ) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 := by
  wlog hu : 0 ≤ u
  · have h := this (-u) (by linarith)
    rw [Real.cos_neg] at h
    have h2 : (-u) ^ 2 = u ^ 2 := by ring
    have h4 : (-u) ^ 4 = u ^ 4 := by ring
    have h6 : (-u) ^ 6 = u ^ 6 := by ring
    have h8 : (-u) ^ 8 = u ^ 8 := by ring
    linarith
  let g (t : ℝ) : ℝ := (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t
  have hdg : ∀ t : ℝ,
      HasDerivAt g (Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) t := by
    intro t
    dsimp [g]
    have hd1 : HasDerivAt
        (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320)
        (-t + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040) t := by
      have h1 := (((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
        ((hasDerivAt_pow 6 t).div_const 720)
      have h2 := h1.add ((hasDerivAt_pow 8 t).div_const 40320)
      convert h2 using 1
      push_cast; ring
    convert hd1.sub (Real.hasDerivAt_cos t) using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hdg t).continuousAt.continuousWithinAt
    · exact fun t _ => (hdg t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [(hdg t).deriv]
      linarith [sin_ge_p7 ht.le]
  have h0 : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp [g] at h0
  rw [Real.cos_zero] at h0
  linarith

private lemma sin_le_p9 {u : ℝ} (hu : 0 ≤ u) :
    Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 := by
  let g (t : ℝ) : ℝ := (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t
  have hdg : ∀ t : ℝ, HasDerivAt g
      ((1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t) t := by
    intro t
    dsimp [g]
    have hd1 : HasDerivAt
        (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880)
        (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) t := by
      have h1 := (((hasDerivAt_id' t).sub
        ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
        ((hasDerivAt_pow 7 t).div_const 5040)
      have h2 := h1.add ((hasDerivAt_pow 9 t).div_const 362880)
      convert h2 using 1
      push_cast; ring
    exact hd1.sub (Real.hasDerivAt_sin t)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hdg t).continuousAt.continuousWithinAt
    · exact fun t _ => (hdg t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hdg t).deriv]
      linarith [cos_le_p8 t]
  have h0 : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp [g] at h0
  rw [Real.sin_zero] at h0
  linarith

private lemma cos_ge_p10 (u : ℝ) :
    1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800 ≤ Real.cos u := by
  wlog hu : 0 ≤ u
  · have h := this (-u) (by linarith)
    rw [Real.cos_neg] at h
    have h2 : (-u) ^ 2 = u ^ 2 := by ring
    have h4 : (-u) ^ 4 = u ^ 4 := by ring
    have h6 : (-u) ^ 6 = u ^ 6 := by ring
    have h8 : (-u) ^ 8 = u ^ 8 := by ring
    have h10 : (-u) ^ 10 = u ^ 10 := by ring
    linarith
  let g (t : ℝ) : ℝ :=
    Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800)
  have hdg : ∀ t : ℝ, HasDerivAt g
      ((t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t) t := by
    intro t
    dsimp [g]
    have hd1 : HasDerivAt
        (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320 -
          s ^ 10 / 3628800)
        (-t + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040 - t ^ 9 / 362880) t := by
      have h1 := ((((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
        ((hasDerivAt_pow 6 t).div_const 720)).add ((hasDerivAt_pow 8 t).div_const 40320)
      have h2 := h1.sub ((hasDerivAt_pow 10 t).div_const 3628800)
      convert h2 using 1
      push_cast; ring
    convert (Real.hasDerivAt_cos t).sub hd1 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hdg t).continuousAt.continuousWithinAt
    · exact fun t _ => (hdg t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [(hdg t).deriv]
      linarith [sin_le_p9 ht.le]
  have h0 : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp [g] at h0
  rw [Real.cos_zero] at h0
  linarith

private def cdivInt (a b : ℤ) : ℤ :=
  -((-a) / b)

private lemma ediv_mul_le_real {a b : ℤ} (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have hZ : (a / b) * b ≤ a := Int.ediv_mul_le a (ne_of_gt hb)
  exact_mod_cast hZ

private lemma real_le_cdivInt {a b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((cdivInt a b : ℤ) : ℝ) := by
  unfold cdivInt
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hZ : (-a / b) * b ≤ -a := Int.ediv_mul_le (-a) (ne_of_gt hb)
  have hR : ((-a / b : ℤ) : ℝ) * (b : ℝ) ≤ -(a : ℝ) := by exact_mod_cast hZ
  push_cast
  linarith

private lemma cdivInt_le_of_le_mul {a b c : ℤ} (hb : 0 < b) (h : a ≤ c * b) :
    cdivInt a b ≤ c := by
  unfold cdivInt
  have hmod := Int.emod_lt_of_pos (-a) hb
  have hdiv := Int.emod_add_ediv_mul (-a) b
  have hlt : (-c) * b < ((-a) / b + 1) * b := by linarith
  by_contra hgt
  push Not at hgt
  have hle : ((-a) / b + 1) * b ≤ (-c) * b :=
    mul_le_mul_of_nonneg_right (by omega) hb.le
  linarith

private def p10LoInt (m : ℤ) : ℤ :=
  let s : ℤ := 10000000
  let u2_hi : ℤ := cdivInt (m * m) s
  let u2_lo : ℤ := (m * m) / s
  let u4_lo : ℤ := (u2_lo * u2_lo) / s
  let u6_hi : ℤ := cdivInt (u2_hi * cdivInt (u2_hi * u2_hi) s) s
  let u8_lo : ℤ := (u4_lo * u4_lo) / s
  let u10_hi : ℤ := cdivInt (u6_hi * cdivInt (u2_hi * u2_hi) s) s
  s - cdivInt u2_hi 2 + u4_lo / 24 - cdivInt u6_hi 720 + u8_lo / 40320 - cdivInt u10_hi 3628800

private def p8HiInt (m : ℤ) : ℤ :=
  let s : ℤ := 10000000
  let u2_hi : ℤ := cdivInt (m * m) s
  let u2_lo : ℤ := (m * m) / s
  let u4_hi : ℤ := cdivInt (u2_hi * u2_hi) s
  let u6_lo : ℤ := (u2_lo * ((u2_lo * u2_lo) / s)) / s
  let u8_hi : ℤ := cdivInt (u4_hi * u4_hi) s
  s - u2_lo / 2 + cdivInt u4_hi 24 - u6_lo / 720 + cdivInt u8_hi 40320

private lemma p10LoInt_le_cos {m : ℤ} {u : ℝ} (hu0 : 0 ≤ u)
    (hu_le : u ≤ (m : ℝ) / 10000000) (hm_le : m ≤ 20000000) :
    ((p10LoInt m : ℤ) : ℝ) / 10000000 ≤ Real.cos u := by
  have hm0 : 0 ≤ m := by
    have : (0 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  set uH : ℝ := (m : ℝ) / 10000000
  have huH_le2 : uH ≤ 2 := by
    dsimp [uH]
    have : (m : ℝ) ≤ 20000000 := by exact_mod_cast hm_le
    linarith
  have hpoly_mono :
      1 - uH ^ 2 / 2 + uH ^ 4 / 24 - uH ^ 6 / 720 + uH ^ 8 / 40320 - uH ^ 10 / 3628800 ≤
        Real.cos u := by
    have hge := cos_ge_p10 u
    have hdiff :
        (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800) -
          (1 - uH ^ 2 / 2 + uH ^ 4 / 24 - uH ^ 6 / 720 + uH ^ 8 / 40320 - uH ^ 10 / 3628800) =
        (uH ^ 2 - u ^ 2) *
          ((1 / 2 - (uH ^ 2 + u ^ 2) / 24) +
            ((uH ^ 4 * (56 - uH ^ 2) + uH ^ 2 * u ^ 2 * (56 - uH ^ 2) +
                u ^ 4 * (56 - uH ^ 2 - u ^ 2)) / 40320) +
            (uH ^ 8 + uH ^ 6 * u ^ 2 + uH ^ 4 * u ^ 4 + uH ^ 2 * u ^ 6 + u ^ 8) / 3628800) := by
      ring
    have hu2_le : u ^ 2 ≤ uH ^ 2 := sq_le_sq' (by linarith) hu_le
    have huH2_le4 : uH ^ 2 ≤ 4 := by nlinarith
    have hu2_le4 : u ^ 2 ≤ 4 := by linarith
    have hp1 : 0 ≤ uH ^ 4 := by positivity
    have hp2 : 0 ≤ uH ^ 2 * u ^ 2 := by positivity
    have hp3 : 0 ≤ u ^ 4 := by positivity
    have ht1 : 0 ≤ 1 / 2 - (uH ^ 2 + u ^ 2) / 24 := by linarith
    have ht2 : 0 ≤ (uH ^ 4 * (56 - uH ^ 2) + uH ^ 2 * u ^ 2 * (56 - uH ^ 2) +
        u ^ 4 * (56 - uH ^ 2 - u ^ 2)) / 40320 := by nlinarith
    have ht3 : 0 ≤
        (uH ^ 8 + uH ^ 6 * u ^ 2 + uH ^ 4 * u ^ 4 + uH ^ 2 * u ^ 6 + u ^ 8) / 3628800 := by
      positivity
    have hprod : 0 ≤
        (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800) -
          (1 - uH ^ 2 / 2 + uH ^ 4 / 24 - uH ^ 6 / 720 + uH ^ 8 / 40320 - uH ^ 10 / 3628800) := by
      rw [hdiff]
      exact mul_nonneg (by linarith) (by linarith)
    linarith
  -- Bound integer rounding steps of p10LoInt m against 10^7 * P10(uH):
  let s : ℤ := 10000000
  have hs : 0 < s := by decide
  let u2_hi : ℤ := cdivInt (m * m) s
  let u2_lo : ℤ := (m * m) / s
  let u4_lo : ℤ := (u2_lo * u2_lo) / s
  let u4_hi_aux : ℤ := cdivInt (u2_hi * u2_hi) s
  let u6_hi : ℤ := cdivInt (u2_hi * u4_hi_aux) s
  let u8_lo : ℤ := (u4_lo * u4_lo) / s
  let u10_hi : ℤ := cdivInt (u6_hi * u4_hi_aux) s
  have hu2_lo_0 : 0 ≤ u2_lo := Int.ediv_nonneg (mul_self_nonneg m) (by decide)
  have hu4_lo_0 : 0 ≤ u4_lo := Int.ediv_nonneg (mul_self_nonneg u2_lo) (by decide)
  have hu2_lo_le : (u2_lo : ℝ) ≤ 10000000 * uH ^ 2 := by
    have h := ediv_mul_le_real (a := m * m) hs
    dsimp [u2_lo, s, uH] at h ⊢; push_cast at h ⊢; linarith
  have hu2_hi_ge : 10000000 * uH ^ 2 ≤ (u2_hi : ℝ) := by
    have h := real_le_cdivInt (a := m * m) hs
    dsimp [u2_hi, s, uH] at h ⊢; push_cast at h ⊢; linarith
  have hu2_hi_0 : 0 ≤ (u2_hi : ℝ) := by
    linarith [hu2_hi_ge, show (0 : ℝ) ≤ 10000000 * uH ^ 2 by positivity]
  have hu4_lo_le : (u4_lo : ℝ) ≤ 10000000 * uH ^ 4 := by
    have h := ediv_mul_le_real (a := u2_lo * u2_lo) hs
    have hsq : (u2_lo : ℝ) * (u2_lo : ℝ) ≤ (10000000 * uH ^ 2) * (10000000 * uH ^ 2) :=
      mul_le_mul hu2_lo_le hu2_lo_le (by exact_mod_cast hu2_lo_0) (by positivity)
    dsimp [u4_lo, s] at h ⊢; push_cast at h ⊢; linarith
  have hu4_hi_ge : 10000000 * uH ^ 4 ≤ (u4_hi_aux : ℝ) := by
    have h := real_le_cdivInt (a := u2_hi * u2_hi) hs
    have hsq : (10000000 * uH ^ 2) * (10000000 * uH ^ 2) ≤ (u2_hi : ℝ) * (u2_hi : ℝ) :=
      mul_le_mul hu2_hi_ge hu2_hi_ge (by positivity) hu2_hi_0
    dsimp [u4_hi_aux, s] at h ⊢; push_cast at h ⊢; linarith
  have hu4_hi_0 : 0 ≤ (u4_hi_aux : ℝ) := by linarith [show 0 ≤ uH ^ 4 by positivity]
  have hu6_hi_ge : 10000000 * uH ^ 6 ≤ (u6_hi : ℝ) := by
    have h := real_le_cdivInt (a := u2_hi * u4_hi_aux) hs
    have hmul : (10000000 * uH ^ 2) * (10000000 * uH ^ 4) ≤ (u2_hi : ℝ) * (u4_hi_aux : ℝ) :=
      mul_le_mul hu2_hi_ge hu4_hi_ge (by positivity) hu2_hi_0
    dsimp [u6_hi, s] at h ⊢; push_cast at h ⊢; linarith
  have hu6_hi_0 : 0 ≤ (u6_hi : ℝ) := by linarith [show 0 ≤ uH ^ 6 by positivity]
  have hu8_lo_le : (u8_lo : ℝ) ≤ 10000000 * uH ^ 8 := by
    have h := ediv_mul_le_real (a := u4_lo * u4_lo) hs
    have hsq : (u4_lo : ℝ) * (u4_lo : ℝ) ≤ (10000000 * uH ^ 4) * (10000000 * uH ^ 4) :=
      mul_le_mul hu4_lo_le hu4_lo_le (by exact_mod_cast hu4_lo_0) (by positivity)
    dsimp [u8_lo, s] at h ⊢; push_cast at h ⊢; linarith
  have hu10_hi_ge : 10000000 * uH ^ 10 ≤ (u10_hi : ℝ) := by
    have h := real_le_cdivInt (a := u6_hi * u4_hi_aux) hs
    have hmul : (10000000 * uH ^ 6) * (10000000 * uH ^ 4) ≤ (u6_hi : ℝ) * (u4_hi_aux : ℝ) :=
      mul_le_mul hu6_hi_ge hu4_hi_ge (by positivity) hu6_hi_0
    dsimp [u10_hi, s] at h ⊢; push_cast at h ⊢; linarith
  have hd2 := real_le_cdivInt (a := u2_hi) (b := 2) (by decide)
  have hd4 := ediv_mul_le_real (a := u4_lo) (b := 24) (by decide)
  have hd6 := real_le_cdivInt (a := u6_hi) (b := 720) (by decide)
  have hd8 := ediv_mul_le_real (a := u8_lo) (b := 40320) (by decide)
  have hd10 := real_le_cdivInt (a := u10_hi) (b := 3628800) (by decide)
  have hint_le : ((p10LoInt m : ℤ) : ℝ) ≤
      10000000 * (1 - uH ^ 2 / 2 + uH ^ 4 / 24 - uH ^ 6 / 720 + uH ^ 8 / 40320 -
        uH ^ 10 / 3628800) := by
    unfold p10LoInt
    change (((s - cdivInt u2_hi 2 + u4_lo / 24 - cdivInt u6_hi 720 + u8_lo / 40320 -
        cdivInt u10_hi 3628800 : ℤ)) : ℝ) ≤ _
    dsimp [s] at hd2 hd4 hd6 hd8 hd10 ⊢
    push_cast at hd2 hd4 hd6 hd8 hd10 ⊢
    linarith
  linarith

private lemma cos_le_p8HiInt {m : ℤ} {u : ℝ} (hm0 : 0 ≤ m)
    (hm_le : (m : ℝ) / 10000000 ≤ u) (hu_le2 : u ≤ 2) :
    Real.cos u ≤ ((p8HiInt m : ℤ) : ℝ) / 10000000 := by
  set uL : ℝ := (m : ℝ) / 10000000
  have huL0 : 0 ≤ uL := by
    dsimp [uL]
    have : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
    positivity
  have hpoly_mono :
      Real.cos u ≤ 1 - uL ^ 2 / 2 + uL ^ 4 / 24 - uL ^ 6 / 720 + uL ^ 8 / 40320 := by
    have hle := cos_le_p8 u
    have hdiff :
        (1 - uL ^ 2 / 2 + uL ^ 4 / 24 - uL ^ 6 / 720 + uL ^ 8 / 40320) -
          (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) =
        (u ^ 2 - uL ^ 2) *
          ((1 / 2 - (u ^ 2 + uL ^ 2) / 24) +
            (u ^ 4 * (56 - u ^ 2) + u ^ 2 * uL ^ 2 * (56 - u ^ 2) +
              uL ^ 4 * (56 - u ^ 2 - uL ^ 2)) / 40320) := by
      ring
    have hu2_ge : uL ^ 2 ≤ u ^ 2 := sq_le_sq' (by linarith) hm_le
    have hu2_le4 : u ^ 2 ≤ 4 := by nlinarith
    have huL2_le4 : uL ^ 2 ≤ 4 := by linarith
    have hp1 : 0 ≤ u ^ 4 := by positivity
    have hp2 : 0 ≤ u ^ 2 * uL ^ 2 := by positivity
    have hp3 : 0 ≤ uL ^ 4 := by positivity
    have ht1 : 0 ≤ 1 / 2 - (u ^ 2 + uL ^ 2) / 24 := by linarith
    have ht2 : 0 ≤ (u ^ 4 * (56 - u ^ 2) + u ^ 2 * uL ^ 2 * (56 - u ^ 2) +
        uL ^ 4 * (56 - u ^ 2 - uL ^ 2)) / 40320 := by nlinarith
    have hprod : 0 ≤
        (1 - uL ^ 2 / 2 + uL ^ 4 / 24 - uL ^ 6 / 720 + uL ^ 8 / 40320) -
          (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) := by
      rw [hdiff]
      exact mul_nonneg (by linarith) (by linarith)
    linarith
  let s : ℤ := 10000000
  have hs : 0 < s := by decide
  let u2_hi : ℤ := cdivInt (m * m) s
  let u2_lo : ℤ := (m * m) / s
  let u4_hi : ℤ := cdivInt (u2_hi * u2_hi) s
  let u4_lo_aux : ℤ := (u2_lo * u2_lo) / s
  let u6_lo : ℤ := (u2_lo * u4_lo_aux) / s
  let u8_hi : ℤ := cdivInt (u4_hi * u4_hi) s
  have hu2_lo_0 : 0 ≤ u2_lo := Int.ediv_nonneg (mul_self_nonneg m) (by decide)
  have hu4_lo_0 : 0 ≤ u4_lo_aux := Int.ediv_nonneg (mul_self_nonneg u2_lo) (by decide)
  have hu2_lo_le : (u2_lo : ℝ) ≤ 10000000 * uL ^ 2 := by
    have h := ediv_mul_le_real (a := m * m) hs
    dsimp [u2_lo, s, uL] at h ⊢; push_cast at h ⊢; linarith
  have hu2_hi_ge : 10000000 * uL ^ 2 ≤ (u2_hi : ℝ) := by
    have h := real_le_cdivInt (a := m * m) hs
    dsimp [u2_hi, s, uL] at h ⊢; push_cast at h ⊢; linarith
  have hu2_hi_0 : 0 ≤ (u2_hi : ℝ) := by
    linarith [hu2_hi_ge, show (0 : ℝ) ≤ 10000000 * uL ^ 2 by positivity]
  have hu4_hi_ge : 10000000 * uL ^ 4 ≤ (u4_hi : ℝ) := by
    have h := real_le_cdivInt (a := u2_hi * u2_hi) hs
    have hsq : (10000000 * uL ^ 2) * (10000000 * uL ^ 2) ≤ (u2_hi : ℝ) * (u2_hi : ℝ) :=
      mul_le_mul hu2_hi_ge hu2_hi_ge (by positivity) hu2_hi_0
    dsimp [u4_hi, s] at h ⊢; push_cast at h ⊢; linarith
  have hu4_hi_0 : 0 ≤ (u4_hi : ℝ) := by linarith [show 0 ≤ uL ^ 4 by positivity]
  have hu4_lo_le : (u4_lo_aux : ℝ) ≤ 10000000 * uL ^ 4 := by
    have h := ediv_mul_le_real (a := u2_lo * u2_lo) hs
    have hsq : (u2_lo : ℝ) * (u2_lo : ℝ) ≤ (10000000 * uL ^ 2) * (10000000 * uL ^ 2) :=
      mul_le_mul hu2_lo_le hu2_lo_le (by exact_mod_cast hu2_lo_0) (by positivity)
    dsimp [u4_lo_aux, s] at h ⊢; push_cast at h ⊢; linarith
  have hu6_lo_le : (u6_lo : ℝ) ≤ 10000000 * uL ^ 6 := by
    have h := ediv_mul_le_real (a := u2_lo * u4_lo_aux) hs
    have hmul : (u2_lo : ℝ) * (u4_lo_aux : ℝ) ≤ (10000000 * uL ^ 2) * (10000000 * uL ^ 4) :=
      mul_le_mul hu2_lo_le hu4_lo_le (by exact_mod_cast hu4_lo_0) (by positivity)
    dsimp [u6_lo, s] at h ⊢; push_cast at h ⊢; linarith
  have hu8_hi_ge : 10000000 * uL ^ 8 ≤ (u8_hi : ℝ) := by
    have h := real_le_cdivInt (a := u4_hi * u4_hi) hs
    have hsq : (10000000 * uL ^ 4) * (10000000 * uL ^ 4) ≤ (u4_hi : ℝ) * (u4_hi : ℝ) :=
      mul_le_mul hu4_hi_ge hu4_hi_ge (by positivity) hu4_hi_0
    dsimp [u8_hi, s] at h ⊢; push_cast at h ⊢; linarith
  have hd2 := ediv_mul_le_real (a := u2_lo) (b := 2) (by decide)
  have hd4 := real_le_cdivInt (a := u4_hi) (b := 24) (by decide)
  have hd6 := ediv_mul_le_real (a := u6_lo) (b := 720) (by decide)
  have hd8 := real_le_cdivInt (a := u8_hi) (b := 40320) (by decide)
  have hint_ge :
      10000000 * (1 - uL ^ 2 / 2 + uL ^ 4 / 24 - uL ^ 6 / 720 + uL ^ 8 / 40320) ≤
        ((p8HiInt m : ℤ) : ℝ) := by
    unfold p8HiInt
    change _ ≤ (((s - u2_lo / 2 + cdivInt u4_hi 24 - u6_lo / 720 + cdivInt u8_hi 40320 : ℤ)) : ℝ)
    dsimp [s] at hd2 hd4 hd6 hd8 ⊢
    push_cast at hd2 hd4 hd6 hd8 ⊢
    linarith
  linarith

/-- Fast 64-bit integer fixed-point enclosure `(lo, hi)` (scaled by `10 ^ 7`) of
`cos(2π * (p / q))` for `p : ℤ` and `q : ℤ` (`0 < q`), evaluable instantaneously by `decide`. -/
private def cosTwoPiIntIv (p q : ℤ) : ℤ × ℤ :=
  let k : ℤ := (2 * p + q) / (2 * q)
  let dn : ℤ := |p - k * q|
  if 4 * dn ≤ q then
    (p10LoInt (cdivInt (62831854 * dn) q), p8HiInt ((62831853 * dn) / q))
  else
    let dn2 : ℤ := q - 2 * dn
    (-p8HiInt ((62831853 * dn2) / (2 * q)), -p10LoInt (cdivInt (62831854 * dn2) (2 * q)))

private lemma cosTwoPiIntIv_spec (p q : ℤ) (hq : 0 < q) :
    (((cosTwoPiIntIv p q).1 : ℤ) : ℝ) / 10000000 ≤
      Real.cos (2 * Real.pi * ((p : ℝ) / (q : ℝ))) ∧
    Real.cos (2 * Real.pi * ((p : ℝ) / (q : ℝ))) ≤
      (((cosTwoPiIntIv p q).2 : ℤ) : ℝ) / 10000000 := by
  obtain ⟨h2pi_lo, h2pi_hi⟩ := two_pi_bounds_d7
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set k : ℤ := (2 * p + q) / (2 * q)
  set dn : ℤ := |p - k * q|
  have h2q : 0 < 2 * q := by omega
  have hk_le : k * (2 * q) ≤ 2 * p + q := Int.ediv_mul_le (2 * p + q) (by omega)
  have hk_gt : 2 * p + q < (k + 1) * (2 * q) := by
    have hmod := Int.emod_lt_of_pos (2 * p + q) h2q
    have hdiv := Int.emod_add_ediv_mul (2 * p + q) (2 * q)
    dsimp [k] at *
    linarith
  have hdn0 : 0 ≤ dn := abs_nonneg _
  have hdn_le : 2 * dn ≤ q := by
    dsimp [dn]
    rw [ ← abs_of_pos (by decide : (0 : ℤ) < 2), ← abs_mul ]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcos_shift : Real.cos (2 * Real.pi * ((p : ℝ) / (q : ℝ))) =
      Real.cos (2 * Real.pi * ((dn : ℝ) / (q : ℝ))) := by
    have h1 : 2 * Real.pi * ((p : ℝ) / (q : ℝ)) =
        2 * Real.pi * (((p : ℝ) - (k : ℝ) * (q : ℝ)) / (q : ℝ)) + (k : ℤ) * (2 * Real.pi) := by
      field_simp [ne_of_gt hqR]
      ring
    rw [h1, Real.cos_add_int_mul_two_pi]
    rcases le_or_gt (k * q) p with hge | hlt
    · have hdR : (dn : ℝ) = (p : ℝ) - (k : ℝ) * (q : ℝ) := by
        have hZ : dn = p - k * q := abs_of_nonneg (by omega)
        exact_mod_cast hZ
      rw [hdR]
    · have hdR : (dn : ℝ) = -((p : ℝ) - (k : ℝ) * (q : ℝ)) := by
        have hZ : dn = -(p - k * q) := abs_of_neg (by omega)
        exact_mod_cast hZ
      have : 2 * Real.pi * (((p : ℝ) - (k : ℝ) * (q : ℝ)) / (q : ℝ)) =
          -(2 * Real.pi * ((dn : ℝ) / (q : ℝ))) := by
        rw [hdR]; ring
      rw [this, Real.cos_neg]
  rw [hcos_shift]
  by_cases h4 : 4 * dn ≤ q
  · have hite : cosTwoPiIntIv p q =
        (p10LoInt (cdivInt (62831854 * dn) q), p8HiInt ((62831853 * dn) / q)) := by
      unfold cosTwoPiIntIv
      change (if 4 * dn ≤ q then
          (p10LoInt (cdivInt (62831854 * dn) q), p8HiInt ((62831853 * dn) / q))
        else
          (-p8HiInt ((62831853 * (q - 2 * dn)) / (2 * q)),
            -p10LoInt (cdivInt (62831854 * (q - 2 * dn)) (2 * q)))) = _
      simp only [h4, ↓reduceIte]
    rw [hite]
    set u : ℝ := 2 * Real.pi * ((dn : ℝ) / (q : ℝ))
    have hdnR0 : (0 : ℝ) ≤ (dn : ℝ) := by exact_mod_cast hdn0
    have h4R : 4 * (dn : ℝ) ≤ (q : ℝ) := by exact_mod_cast h4
    have hfrac_le : (dn : ℝ) / (q : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hqR]; linarith
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have hu_le2 : u ≤ 2 := by dsimp [u]; nlinarith
    set mH : ℤ := cdivInt (62831854 * dn) q
    set mL : ℤ := (62831853 * dn) / q
    have hu_le_mH : u ≤ (mH : ℝ) / 10000000 := by
      have hc := real_le_cdivInt (a := 62831854 * dn) hq
      have h1 : u ≤ ((62831854 * (dn : ℝ)) / (q : ℝ)) / 10000000 := by
        dsimp [u]
        have hpos_fr : 0 ≤ (dn : ℝ) / (q : ℝ) := by positivity
        have hm := mul_le_mul_of_nonneg_right h2pi_hi.le hpos_fr
        have hring : (62831854 / 10000000 : ℝ) * ((dn : ℝ) / (q : ℝ)) =
            ((62831854 * (dn : ℝ)) / (q : ℝ)) / 10000000 := by ring
        linarith
      dsimp [mH]; push_cast at hc; linarith
    have hmH_le : mH ≤ 20000000 :=
      cdivInt_le_of_le_mul hq (by omega)
    have hmL0 : 0 ≤ mL := Int.ediv_nonneg (by omega) hq.le
    have hmL_le_u : (mL : ℝ) / 10000000 ≤ u := by
      have hf := ediv_mul_le_real (a := 62831853 * dn) hq
      have h1 : ((62831853 * (dn : ℝ)) / (q : ℝ)) / 10000000 ≤ u := by
        dsimp [u]
        have hpos_fr : 0 ≤ (dn : ℝ) / (q : ℝ) := by positivity
        have hm := mul_le_mul_of_nonneg_right h2pi_lo.le hpos_fr
        have hring : (62831853 / 10000000 : ℝ) * ((dn : ℝ) / (q : ℝ)) =
            ((62831853 * (dn : ℝ)) / (q : ℝ)) / 10000000 := by ring
        linarith
      dsimp [mL]; push_cast at hf; linarith
    exact ⟨p10LoInt_le_cos hu0 hu_le_mH hmH_le, cos_le_p8HiInt hmL0 hmL_le_u hu_le2⟩
  · have hite : cosTwoPiIntIv p q =
        (-p8HiInt ((62831853 * (q - 2 * dn)) / (2 * q)),
          -p10LoInt (cdivInt (62831854 * (q - 2 * dn)) (2 * q))) := by
      unfold cosTwoPiIntIv
      change (if 4 * dn ≤ q then
          (p10LoInt (cdivInt (62831854 * dn) q), p8HiInt ((62831853 * dn) / q))
        else
          (-p8HiInt ((62831853 * (q - 2 * dn)) / (2 * q)),
            -p10LoInt (cdivInt (62831854 * (q - 2 * dn)) (2 * q)))) = _
      simp only [h4, ↓reduceIte]
    rw [hite]
    push Not at h4
    set dn2 : ℤ := q - 2 * dn
    have hdn2_0 : 0 ≤ dn2 := by dsimp [dn2]; omega
    have hdn2_le : 2 * dn2 ≤ q := by dsimp [dn2]; omega
    set u2 : ℝ := 2 * Real.pi * ((dn2 : ℝ) / (2 * (q : ℝ)))
    have hcos_flip : Real.cos (2 * Real.pi * ((dn : ℝ) / (q : ℝ))) = -Real.cos u2 := by
      have : 2 * Real.pi * ((dn : ℝ) / (q : ℝ)) = Real.pi - u2 := by
        dsimp [u2, dn2]; push_cast; field_simp [ne_of_gt hqR]; ring
      rw [this, Real.cos_pi_sub]
    rw [hcos_flip]
    have hdn2R0 : (0 : ℝ) ≤ (dn2 : ℝ) := by exact_mod_cast hdn2_0
    have hdn2R_le : 2 * (dn2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hdn2_le
    have hfrac2_le : (dn2 : ℝ) / (2 * (q : ℝ)) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hu2_0 : 0 ≤ u2 := by dsimp [u2]; positivity
    have hu2_le2 : u2 ≤ 2 := by dsimp [u2]; nlinarith
    set mH2 : ℤ := cdivInt (62831854 * dn2) (2 * q)
    set mL2 : ℤ := (62831853 * dn2) / (2 * q)
    have hu2_le_mH : u2 ≤ (mH2 : ℝ) / 10000000 := by
      have hc := real_le_cdivInt (a := 62831854 * dn2) h2q
      have h1 : u2 ≤ ((62831854 * (dn2 : ℝ)) / (2 * (q : ℝ))) / 10000000 := by
        dsimp [u2]
        have hpos_fr : 0 ≤ (dn2 : ℝ) / (2 * (q : ℝ)) := by positivity
        have hm := mul_le_mul_of_nonneg_right h2pi_hi.le hpos_fr
        have hring : (62831854 / 10000000 : ℝ) * ((dn2 : ℝ) / (2 * (q : ℝ))) =
            ((62831854 * (dn2 : ℝ)) / (2 * (q : ℝ))) / 10000000 := by ring
        linarith
      dsimp [mH2]; push_cast at hc; linarith
    have hmH2_le : mH2 ≤ 20000000 :=
      cdivInt_le_of_le_mul h2q (by omega)
    have hmL2_0 : 0 ≤ mL2 := Int.ediv_nonneg (by omega) h2q.le
    have hmL2_le_u2 : (mL2 : ℝ) / 10000000 ≤ u2 := by
      have hf := ediv_mul_le_real (a := 62831853 * dn2) h2q
      have h1 : ((62831853 * (dn2 : ℝ)) / (2 * (q : ℝ))) / 10000000 ≤ u2 := by
        dsimp [u2]
        have hpos_fr : 0 ≤ (dn2 : ℝ) / (2 * (q : ℝ)) := by positivity
        have hm := mul_le_mul_of_nonneg_right h2pi_lo.le hpos_fr
        have hring : (62831853 / 10000000 : ℝ) * ((dn2 : ℝ) / (2 * (q : ℝ))) =
            ((62831853 * (dn2 : ℝ)) / (2 * (q : ℝ))) / 10000000 := by ring
        linarith
      dsimp [mL2]; push_cast at hf; linarith
    have h1 := p10LoInt_le_cos hu2_0 hu2_le_mH hmH2_le
    have h2 := cos_le_p8HiInt hmL2_0 hmL2_le_u2 hu2_le2
    push_cast
    exact ⟨by linarith, by linarith⟩

private lemma sinTwoPiIntIv_spec (p q : ℤ) (hq : 0 < q) :
    (((cosTwoPiIntIv (4 * p - q) (4 * q)).1 : ℤ) : ℝ) / 10000000 ≤
      Real.sin (2 * Real.pi * ((p : ℝ) / (q : ℝ))) ∧
    Real.sin (2 * Real.pi * ((p : ℝ) / (q : ℝ))) ≤
      (((cosTwoPiIntIv (4 * p - q) (4 * q)).2 : ℤ) : ℝ) / 10000000 := by
  have h4q : 0 < 4 * q := by omega
  have hb := cosTwoPiIntIv_spec (4 * p - q) (4 * q) h4q
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have heq : Real.cos (2 * Real.pi * (((4 * p - q : ℤ) : ℝ) / ((4 * q : ℤ) : ℝ))) =
      Real.sin (2 * Real.pi * ((p : ℝ) / (q : ℝ))) := by
    push_cast
    have : 2 * Real.pi * ((4 * (p : ℝ) - (q : ℝ)) / (4 * (q : ℝ))) =
        -(Real.pi / 2 - 2 * Real.pi * ((p : ℝ) / (q : ℝ))) := by
      field_simp [ne_of_gt hqR]; ring
    rw [this, Real.cos_neg, Real.cos_pi_div_two_sub]
  simpa only [heq] using hb

private lemma fermat_mix_mode_one_abs_le :
    |(9 / 25 : ℝ) * Real.cos (2 * Real.pi * ((1 : ℝ) / 17)) +
      (8 / 25 : ℝ) * (Real.cos (2 * Real.pi * ((1 : ℝ) / 257)) +
        Real.cos (2 * Real.pi * ((16 : ℝ) / 257)))| ≤ 951481 / 1000000 := by
  have c1 := cosTwoPiIntIv_spec 1 17 (by decide)
  have c2 := cosTwoPiIntIv_spec 1 257 (by decide)
  have c3 := cosTwoPiIntIv_spec 16 257 (by decide)
  have hlo_Z : (-237870250 : ℤ) ≤
      9 * (cosTwoPiIntIv 1 17).1 + 8 * ((cosTwoPiIntIv 1 257).1 + (cosTwoPiIntIv 16 257).1) := by
    decide
  have hhi_Z :
      9 * (cosTwoPiIntIv 1 17).2 + 8 * ((cosTwoPiIntIv 1 257).2 + (cosTwoPiIntIv 16 257).2) ≤
      (237870250 : ℤ) := by
    decide
  have hlo_R : (-237870250 : ℝ) ≤
      9 * ((cosTwoPiIntIv 1 17).1 : ℝ) +
        8 * (((cosTwoPiIntIv 1 257).1 : ℝ) + ((cosTwoPiIntIv 16 257).1 : ℝ)) := by
    exact_mod_cast hlo_Z
  have hhi_R :
      9 * ((cosTwoPiIntIv 1 17).2 : ℝ) +
        8 * (((cosTwoPiIntIv 1 257).2 : ℝ) + ((cosTwoPiIntIv 16 257).2 : ℝ)) ≤
      (237870250 : ℝ) := by
    exact_mod_cast hhi_Z
  push_cast at c1 c2 c3
  exact abs_le.mpr ⟨by linarith [c1.1, c2.1, c3.1], by linarith [c1.2, c2.2, c3.2]⟩

private lemma fermat_mix_mode_seventeen_abs_le :
    |(9 / 25 : ℝ) * Real.cos (2 * Real.pi * ((17 : ℝ) / 17)) +
      (8 / 25 : ℝ) * (Real.cos (2 * Real.pi * ((17 : ℝ) / 257)) +
        Real.cos (2 * Real.pi * ((272 : ℝ) / 257)))| ≤ 951481 / 1000000 := by
  have c1 := cosTwoPiIntIv_spec 17 17 (by decide)
  have c2 := cosTwoPiIntIv_spec 17 257 (by decide)
  have c3 := cosTwoPiIntIv_spec 272 257 (by decide)
  have hlo_Z : (-237870250 : ℤ) ≤
      9 * (cosTwoPiIntIv 17 17).1 +
        8 * ((cosTwoPiIntIv 17 257).1 + (cosTwoPiIntIv 272 257).1) := by
    decide
  have hhi_Z :
      9 * (cosTwoPiIntIv 17 17).2 +
        8 * ((cosTwoPiIntIv 17 257).2 + (cosTwoPiIntIv 272 257).2) ≤
      (237870250 : ℤ) := by
    decide
  have hlo_R : (-237870250 : ℝ) ≤
      9 * ((cosTwoPiIntIv 17 17).1 : ℝ) +
        8 * (((cosTwoPiIntIv 17 257).1 : ℝ) + ((cosTwoPiIntIv 272 257).1 : ℝ)) := by
    exact_mod_cast hlo_Z
  have hhi_R :
      9 * ((cosTwoPiIntIv 17 17).2 : ℝ) +
        8 * (((cosTwoPiIntIv 17 257).2 : ℝ) + ((cosTwoPiIntIv 272 257).2 : ℝ)) ≤
      (237870250 : ℝ) := by
    exact_mod_cast hhi_Z
  push_cast at c1 c2 c3
  exact abs_le.mpr ⟨by linarith [c1.1, c2.1, c3.1], by linarith [c1.2, c2.2, c3.2]⟩

private lemma farkas_two_mode_1_17_six_point_ceiling_951481
    (φ : ℝ → ℝ) (a₀ : ℝ) (a b : ℕ → ℝ)
    (hp1 : a₀ + trigCosSinSum ({1, 17} : Finset ℕ) a b (1 / 17) +
      φ (Int.fract (16 * (1 / 17 : ℝ))) - φ (1 / 17) ≤ 0)
    (hp2 : a₀ + trigCosSinSum ({1, 17} : Finset ℕ) a b (16 / 17) +
      φ (Int.fract (16 * (16 / 17 : ℝ))) - φ (16 / 17) ≤ 0)
    (hp3 : a₀ + trigCosSinSum ({1, 17} : Finset ℕ) a b (1 / 257) +
      φ (Int.fract (16 * (1 / 257 : ℝ))) - φ (1 / 257) ≤ 0)
    (hp4 : a₀ + trigCosSinSum ({1, 17} : Finset ℕ) a b (16 / 257) +
      φ (Int.fract (16 * (16 / 257 : ℝ))) - φ (16 / 257) ≤ 0)
    (hp5 : a₀ + trigCosSinSum ({1, 17} : Finset ℕ) a b (256 / 257) +
      φ (Int.fract (16 * (256 / 257 : ℝ))) - φ (256 / 257) ≤ 0)
    (hp6 : a₀ + trigCosSinSum ({1, 17} : Finset ℕ) a b (241 / 257) +
      φ (Int.fract (16 * (241 / 257 : ℝ))) - φ (241 / 257) ≤ 0) :
    a₀ ≤ (951481 / 1000000 : ℝ) * trigAmpSum ({1, 17} : Finset ℕ) a b := by
  have hf1 : Int.fract (16 * (1 / 17 : ℝ)) = 16 / 17 := by norm_num [Int.fract]
  have hf2 : Int.fract (16 * (16 / 17 : ℝ)) = 1 / 17 := by norm_num [Int.fract]
  have hf3 : Int.fract (16 * (1 / 257 : ℝ)) = 16 / 257 := by norm_num [Int.fract]
  have hf4 : Int.fract (16 * (16 / 257 : ℝ)) = 256 / 257 := by norm_num [Int.fract]
  have hf5 : Int.fract (16 * (256 / 257 : ℝ)) = 241 / 257 := by norm_num [Int.fract]
  have hf6 : Int.fract (16 * (241 / 257 : ℝ)) = 1 / 257 := by norm_num [Int.fract]
  rw [hf1] at hp1
  rw [hf2] at hp2
  rw [hf3] at hp3
  rw [hf4] at hp4
  rw [hf5] at hp5
  rw [hf6] at hp6
  have hcomb :
      a₀ +
        ((9 / 50 : ℝ) * (trigCosSinSum ({1, 17} : Finset ℕ) a b (1 / 17) +
            trigCosSinSum ({1, 17} : Finset ℕ) a b (16 / 17)) +
          (4 / 25 : ℝ) * (trigCosSinSum ({1, 17} : Finset ℕ) a b (1 / 257) +
            trigCosSinSum ({1, 17} : Finset ℕ) a b (16 / 257) +
            trigCosSinSum ({1, 17} : Finset ℕ) a b (256 / 257) +
            trigCosSinSum ({1, 17} : Finset ℕ) a b (241 / 257))) ≤ 0 := by
    linarith only [hp1, hp2, hp3, hp4, hp5, hp6]
  have hpair : ∀ (h : ℕ) (r : ℝ),
      (a h * Real.cos (2 * Real.pi * (h : ℝ) * r) +
          b h * Real.sin (2 * Real.pi * (h : ℝ) * r)) +
        (a h * Real.cos (2 * Real.pi * (h : ℝ) * (1 - r)) +
          b h * Real.sin (2 * Real.pi * (h : ℝ) * (1 - r))) =
      2 * a h * Real.cos (2 * Real.pi * (h : ℝ) * r) := by
    intro h r
    have harg : 2 * Real.pi * (h : ℝ) * (1 - r) =
        -(2 * Real.pi * (h : ℝ) * r) + (h : ℤ) * (2 * Real.pi) := by push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      Real.cos_neg, Real.sin_neg]
    ring
  have hne : (1 : ℕ) ≠ 17 := by decide
  have hexpand : ∀ x : ℝ,
      trigCosSinSum ({1, 17} : Finset ℕ) a b x =
        (a 1 * Real.cos (2 * Real.pi * (1 : ℕ) * x) +
          b 1 * Real.sin (2 * Real.pi * (1 : ℕ) * x)) +
        (a 17 * Real.cos (2 * Real.pi * (17 : ℕ) * x) +
          b 17 * Real.sin (2 * Real.pi * (17 : ℕ) * x)) := by
    intro x
    unfold trigCosSinSum
    exact Finset.sum_pair hne
  rw [hexpand (1 / 17), hexpand (16 / 17), hexpand (1 / 257), hexpand (16 / 257),
    hexpand (256 / 257), hexpand (241 / 257)] at hcomb
  have hs17 : (16 / 17 : ℝ) = 1 - 1 / 17 := by norm_num
  have hs257a : (256 / 257 : ℝ) = 1 - 1 / 257 := by norm_num
  have hs257b : (241 / 257 : ℝ) = 1 - 16 / 257 := by norm_num
  rw [hs17, hs257a, hs257b] at hcomb
  have hp1_17 := hpair 1 (1 / 17)
  have hp17_17 := hpair 17 (1 / 17)
  have hp1_257a := hpair 1 (1 / 257)
  have hp17_257a := hpair 17 (1 / 257)
  have hp1_257b := hpair 1 (16 / 257)
  have hp17_257b := hpair 17 (16 / 257)
  set m1 : ℝ := (9 / 25 : ℝ) * Real.cos (2 * Real.pi * ((1 : ℝ) / 17)) +
    (8 / 25 : ℝ) * (Real.cos (2 * Real.pi * ((1 : ℝ) / 257)) +
      Real.cos (2 * Real.pi * ((16 : ℝ) / 257)))
  set m17 : ℝ := (9 / 25 : ℝ) * Real.cos (2 * Real.pi * ((17 : ℝ) / 17)) +
    (8 / 25 : ℝ) * (Real.cos (2 * Real.pi * ((17 : ℝ) / 257)) +
      Real.cos (2 * Real.pi * ((272 : ℝ) / 257)))
  have hcomb2 : a₀ + a 1 * m1 + a 17 * m17 ≤ 0 := by
    have hq1 : 2 * Real.pi * (1 : ℕ) * (1 / 17 : ℝ) = 2 * Real.pi * ((1 : ℝ) / 17) := by
      push_cast; ring
    have hq2 : 2 * Real.pi * (1 : ℕ) * (1 / 257 : ℝ) = 2 * Real.pi * ((1 : ℝ) / 257) := by
      push_cast; ring
    have hq3 : 2 * Real.pi * (1 : ℕ) * (16 / 257 : ℝ) = 2 * Real.pi * ((16 : ℝ) / 257) := by
      push_cast; ring
    have hq4 : 2 * Real.pi * (17 : ℕ) * (1 / 17 : ℝ) = 2 * Real.pi * ((17 : ℝ) / 17) := by
      push_cast; ring
    have hq5 : 2 * Real.pi * (17 : ℕ) * (1 / 257 : ℝ) = 2 * Real.pi * ((17 : ℝ) / 257) := by
      push_cast; ring
    have hq6 : 2 * Real.pi * (17 : ℕ) * (16 / 257 : ℝ) = 2 * Real.pi * ((272 : ℝ) / 257) := by
      push_cast; ring
    dsimp [m1, m17]
    rw [← hq1, ← hq2, ← hq3, ← hq4, ← hq5, ← hq6]
    linarith only [hcomb, hp1_17, hp17_17, hp1_257a, hp17_257a, hp1_257b, hp17_257b]
  have hm1_abs : |m1| ≤ 951481 / 1000000 := fermat_mix_mode_one_abs_le
  have hm17_abs : |m17| ≤ 951481 / 1000000 := fermat_mix_mode_seventeen_abs_le
  have hamp : ∀ h : ℕ, |a h| ≤ Real.sqrt ((a h) ^ 2 + (b h) ^ 2) := by
    intro h
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (b h)))
  have hb1 : -(951481 / 1000000 : ℝ) * Real.sqrt ((a 1) ^ 2 + (b 1) ^ 2) ≤ a 1 * m1 := by
    have h1 : -(a 1 * m1) ≤ |a 1 * m1| := neg_le_abs _
    rw [abs_mul] at h1
    have h2 : |a 1| * |m1| ≤ Real.sqrt ((a 1) ^ 2 + (b 1) ^ 2) * (951481 / 1000000) :=
      mul_le_mul (hamp 1) hm1_abs (abs_nonneg _) (Real.sqrt_nonneg _)
    linarith only [h1, h2]
  have hb17 : -(951481 / 1000000 : ℝ) * Real.sqrt ((a 17) ^ 2 + (b 17) ^ 2) ≤ a 17 * m17 := by
    have h1 : -(a 17 * m17) ≤ |a 17 * m17| := neg_le_abs _
    rw [abs_mul] at h1
    have h2 : |a 17| * |m17| ≤ Real.sqrt ((a 17) ^ 2 + (b 17) ^ 2) * (951481 / 1000000) :=
      mul_le_mul (hamp 17) hm17_abs (abs_nonneg _) (Real.sqrt_nonneg _)
    linarith only [h1, h2]
  have hamp_pair : trigAmpSum ({1, 17} : Finset ℕ) a b =
      Real.sqrt ((a 1) ^ 2 + (b 1) ^ 2) + Real.sqrt ((a 17) ^ 2 + (b 17) ^ 2) := by
    unfold trigAmpSum
    exact Finset.sum_pair hne
  rw [hamp_pair]
  linarith only [hcomb2, hb1, hb17]

/-- **Concrete Fermat `1/17 + 1/257` dual mixture ceiling:** For *every* function
`φ : ℝ → ℝ` (arbitrary coboundary step depth, zero measurability or continuity required), if a
`{1, 17}` trigonometric coboundary minorant
`a₀ + trigCosSinSum {1, 17} a b x + φ (Int.fract (16 * x)) - φ x ≤ 0`
holds on `[0, 1 / 16] ∪ [15 / 16, 1)`, then
`a₀ ≤ (951481 / 1000000) * trigAmpSum {1, 17} a b`. -/
theorem farkas_two_mode_1_17_ceiling_951481 (φ : ℝ → ℝ) (a₀ : ℝ) (a b : ℕ → ℝ)
    (hminor : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 16) ∪ Set.Ico (15 / 16 : ℝ) 1,
      a₀ + trigCosSinSum ({1, 17} : Finset ℕ) a b x + φ (Int.fract (16 * x)) - φ x ≤ 0) :
    a₀ ≤ (951481 / 1000000 : ℝ) * trigAmpSum ({1, 17} : Finset ℕ) a b :=
  farkas_two_mode_1_17_six_point_ceiling_951481 φ a₀ a b
    (hminor _ (Or.inl ⟨by norm_num, by norm_num⟩))
    (hminor _ (Or.inr ⟨by norm_num, by norm_num⟩))
    (hminor _ (Or.inl ⟨by norm_num, by norm_num⟩))
    (hminor _ (Or.inl ⟨by norm_num, by norm_num⟩))
    (hminor _ (Or.inr ⟨by norm_num, by norm_num⟩))
    (hminor _ (Or.inr ⟨by norm_num, by norm_num⟩))

/-- **Common-domain 4-step `E₄` Fermat `1/17 + 1/257` dual mixture ceiling:** Because every point
of `{1/17, 16/17, 1/257, 16/257, 241/257, 256/257}` stays outside `Set.Ioo (1 / 16) (15 / 16)`
across all hexadecimal shifts (in particular for `j < 4`), any `{1, 17}` coboundary minorant on
the 4-step avoidance domain `E₄` (matching `two_mode_four_step_minorant_9514`) satisfies
`a₀ ≤ (951481 / 1000000) * trigAmpSum {1, 17} a b` for *every* `φ : ℝ → ℝ`. -/
theorem farkas_two_mode_1_17_four_step_ceiling_951481 (φ : ℝ → ℝ) (a₀ : ℝ) (a b : ℕ → ℝ)
    (hminor : ∀ u ∈ Set.Ico (0 : ℝ) 1,
      (∀ j < 4, Int.fract ((16 : ℝ) ^ j * u) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16)) →
      a₀ + trigCosSinSum ({1, 17} : Finset ℕ) a b u + φ (Int.fract (16 * u)) - φ u ≤ 0) :
    a₀ ≤ (951481 / 1000000 : ℝ) * trigAmpSum ({1, 17} : Finset ℕ) a b := by
  have he4 : ∀ u : ℝ,
      (u = 1 / 17 ∨ u = 16 / 17 ∨ u = 1 / 257 ∨ u = 16 / 257 ∨ u = 256 / 257 ∨ u = 241 / 257) →
      u ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ j < 4, Int.fract ((16 : ℝ) ^ j * u) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16) := by
    rintro u (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      · refine ⟨⟨by norm_num, by norm_num⟩, fun j hj => ?_⟩
        have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hj4 with rfl | rfl | rfl | rfl <;> norm_num [Int.fract, Set.mem_Ioo]
  exact farkas_two_mode_1_17_six_point_ceiling_951481 φ a₀ a b
    (hminor _ (he4 _ (Or.inl rfl)).1 (he4 _ (Or.inl rfl)).2)
    (hminor _ (he4 _ (Or.inr (Or.inl rfl))).1 (he4 _ (Or.inr (Or.inl rfl))).2)
    (hminor _ (he4 _ (Or.inr (Or.inr (Or.inl rfl)))).1
      (he4 _ (Or.inr (Or.inr (Or.inl rfl)))).2)
    (hminor _ (he4 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).1
      (he4 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2)
    (hminor _ (he4 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).1
      (he4 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2)
    (hminor _ (he4 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).1
      (he4 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).2)

/-! ## Section 3: `k`-step coboundary telescoping and `0.951400` `{1, 17}` certificate -/

/-- Explicit 3-step trigonometric coboundary potential on modes `{1, 16, 256}`. -/
@[expose] noncomputable def twoModeCoboundary3 (x : ℝ) : ℝ :=
  -(3815 / 10000 : ℝ) * Real.cos (2 * Real.pi * x) -
    (614 / 10000 : ℝ) * Real.cos (32 * Real.pi * x) -
    (46 / 10000 : ℝ) * Real.cos (512 * Real.pi * x)

/-- Uniform bound `|twoModeCoboundary3 x| ≤ 4475 / 10000` across all `x : ℝ`. -/
theorem abs_twoModeCoboundary3_le (x : ℝ) : |twoModeCoboundary3 x| ≤ 4475 / 10000 := by
  unfold twoModeCoboundary3
  have hc1 := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * x))
  have hc2 := abs_le.mp (Real.abs_cos_le_one (32 * Real.pi * x))
  have hc3 := abs_le.mp (Real.abs_cos_le_one (512 * Real.pi * x))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **General `k`-step trigonometric coboundary telescoping criterion:** Suppose `|φ u| ≤ B` on
`[0, 1)` and `a₀ + trigCosSinSum H a b u + φ (Int.fract (16 * u)) - φ u ≤ 0` holds for every
`u ∈ [0, 1)` whose first `k` hexadecimal shifts avoid `Set.Ioo (1 / 16) (15 / 16)`. If at
arbitrarily late `N₀` there exists a window length `N ≥ 1` with `ρ * trigAmpSum H a b * N + 2 * B <
a₀ * N` and `‖∑_{n ∈ [N₀, N₀ + N)} exp(2π i h 16^n x)‖ ≤ ρ * N` for all `h ∈ H`, then `x` visits
`Set.Ioo (1 / 16) (15 / 16)` cofinally. -/
theorem cofinal_mem_Ioo_of_k_step_trig_coboundary
    (k : ℕ) (H : Finset ℕ) (a₀ B : ℝ) (a b : ℕ → ℝ) (φ : ℝ → ℝ)
    (hB : ∀ u ∈ Set.Ico (0 : ℝ) 1, |φ u| ≤ B)
    (hminor : ∀ u ∈ Set.Ico (0 : ℝ) 1,
      (∀ j < k, Int.fract ((16 : ℝ) ^ j * u) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16)) →
      a₀ + trigCosSinSum H a b u + φ (Int.fract (16 * u)) - φ u ≤ 0)
    (x : ℝ)
    (hweyl : ∀ M : ℕ, ∃ N₀ ≥ M, ∃ N : ℕ, ∃ ρ : ℝ,
      0 ≤ ρ ∧
      ρ * trigAmpSum H a b * (N : ℝ) + 2 * B < a₀ * (N : ℝ) ∧
      ∀ h ∈ H,
        ‖∑ n ∈ Finset.Ico N₀ (N₀ + N),
          Complex.exp (((2 * Real.pi * (h : ℝ) * ((16 : ℝ) ^ n * x) : ℝ) : ℂ) * Complex.I)‖ ≤
          ρ * (N : ℝ)) :
    ∀ M : ℕ, ∃ n ≥ M, Int.fract ((16 : ℝ) ^ n * x) ∈ Set.Ioo (1 / 16 : ℝ) (15 / 16) := by
  intro M
  obtain ⟨N₀, hN₀, N, ρ, hρ0, hslack, hexp⟩ := hweyl M
  by_contra hnot
  push Not at hnot
  have hfract_step : ∀ n : ℕ,
      Int.fract (16 * Int.fract ((16 : ℝ) ^ n * x)) = Int.fract ((16 : ℝ) ^ (n + 1) * x) := by
    intro n
    have hf := Int.floor_add_fract ((16 : ℝ) ^ n * x)
    have hsplit : (16 : ℝ) ^ (n + 1) * x =
        16 * Int.fract ((16 : ℝ) ^ n * x) +
          ((((16 : ℤ) * ⌊(16 : ℝ) ^ n * x⌋ : ℤ)) : ℝ) := by
      rw [pow_succ']
      push_cast
      linear_combination -(16 : ℝ) * hf
    rw [hsplit, Int.fract_add_intCast]
  have hfract_iter : ∀ n j : ℕ,
      Int.fract ((16 : ℝ) ^ j * Int.fract ((16 : ℝ) ^ n * x)) =
        Int.fract ((16 : ℝ) ^ (n + j) * x) := by
    intro n j
    have hf := Int.floor_add_fract ((16 : ℝ) ^ n * x)
    have hsplit : (16 : ℝ) ^ (n + j) * x =
        (16 : ℝ) ^ j * Int.fract ((16 : ℝ) ^ n * x) +
          (((((16 : ℤ) ^ j) * ⌊(16 : ℝ) ^ n * x⌋ : ℤ)) : ℝ) := by
      rw [pow_add, mul_comm ((16 : ℝ) ^ n)]
      push_cast
      linear_combination -((16 : ℝ) ^ j) * hf
    rw [hsplit, Int.fract_add_intCast]
  have hstep_le : ∀ n ∈ Finset.Ico N₀ (N₀ + N),
      a₀ + trigCosSinSum H a b (Int.fract ((16 : ℝ) ^ n * x)) +
        φ (Int.fract ((16 : ℝ) ^ (n + 1) * x)) -
        φ (Int.fract ((16 : ℝ) ^ n * x)) ≤ 0 := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hu_mem : Int.fract ((16 : ℝ) ^ n * x) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hj_avoid : ∀ j < k,
        Int.fract ((16 : ℝ) ^ j * Int.fract ((16 : ℝ) ^ n * x)) ∉
          Set.Ioo (1 / 16 : ℝ) (15 / 16) := by
      intro j _
      rw [hfract_iter n j]
      exact hnot (n + j) (by omega)
    have hm := hminor _ hu_mem hj_avoid
    rwa [hfract_step n] at hm
  have hsum_nonpos :
      ∑ n ∈ Finset.Ico N₀ (N₀ + N),
        (a₀ + trigCosSinSum H a b (Int.fract ((16 : ℝ) ^ n * x)) +
          φ (Int.fract ((16 : ℝ) ^ (n + 1) * x)) -
          φ (Int.fract ((16 : ℝ) ^ n * x))) ≤ 0 :=
    Finset.sum_nonpos hstep_le
  have htele : ∀ m : ℕ,
      ∑ n ∈ Finset.Ico N₀ (N₀ + m),
        (φ (Int.fract ((16 : ℝ) ^ (n + 1) * x)) - φ (Int.fract ((16 : ℝ) ^ n * x))) =
      φ (Int.fract ((16 : ℝ) ^ (N₀ + m) * x)) - φ (Int.fract ((16 : ℝ) ^ N₀ * x)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
        ring
  have hsum_split :
      ∑ n ∈ Finset.Ico N₀ (N₀ + N),
        (a₀ + trigCosSinSum H a b (Int.fract ((16 : ℝ) ^ n * x)) +
          φ (Int.fract ((16 : ℝ) ^ (n + 1) * x)) -
          φ (Int.fract ((16 : ℝ) ^ n * x))) =
      a₀ * (N : ℝ) +
        (∑ n ∈ Finset.Ico N₀ (N₀ + N), trigCosSinSum H a b (Int.fract ((16 : ℝ) ^ n * x))) +
        (φ (Int.fract ((16 : ℝ) ^ (N₀ + N) * x)) - φ (Int.fract ((16 : ℝ) ^ N₀ * x))) := by
    have h1 : ∀ n : ℕ,
        a₀ + trigCosSinSum H a b (Int.fract ((16 : ℝ) ^ n * x)) +
          φ (Int.fract ((16 : ℝ) ^ (n + 1) * x)) - φ (Int.fract ((16 : ℝ) ^ n * x)) =
        (a₀ + trigCosSinSum H a b (Int.fract ((16 : ℝ) ^ n * x))) +
          (φ (Int.fract ((16 : ℝ) ^ (n + 1) * x)) - φ (Int.fract ((16 : ℝ) ^ n * x))) := by
      intro n; ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, htele N]
    simp [mul_comm]
  rw [hsum_split] at hsum_nonpos
  have hφ_N : -B ≤ φ (Int.fract ((16 : ℝ) ^ (N₀ + N) * x)) :=
    (abs_le.mp (hB _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)).1
  have hφ_0 : φ (Int.fract ((16 : ℝ) ^ N₀ * x)) ≤ B :=
    (abs_le.mp (hB _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)).2
  have htrig_fract : ∀ n : ℕ,
      trigCosSinSum H a b (Int.fract ((16 : ℝ) ^ n * x)) =
        trigCosSinSum H a b ((16 : ℝ) ^ n * x) := by
    intro n
    unfold trigCosSinSum
    refine Finset.sum_congr rfl fun h _ => ?_
    have hf := Int.floor_add_fract ((16 : ℝ) ^ n * x)
    have harg : 2 * Real.pi * (h : ℝ) * ((16 : ℝ) ^ n * x) =
        2 * Real.pi * (h : ℝ) * Int.fract ((16 : ℝ) ^ n * x) +
          ((h : ℤ) * ⌊(16 : ℝ) ^ n * x⌋ : ℤ) * (2 * Real.pi) := by
      push_cast
      linear_combination -(2 * Real.pi * (h : ℝ)) * hf
    rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  simp_rw [htrig_fract] at hsum_nonpos
  have hswap :
      ∑ n ∈ Finset.Ico N₀ (N₀ + N), trigCosSinSum H a b ((16 : ℝ) ^ n * x) =
        ∑ h ∈ H,
          (a h *
              (∑ n ∈ Finset.Ico N₀ (N₀ + N),
                Real.cos (2 * Real.pi * (h : ℝ) * ((16 : ℝ) ^ n * x))) +
            b h *
              (∑ n ∈ Finset.Ico N₀ (N₀ + N),
                Real.sin (2 * Real.pi * (h : ℝ) * ((16 : ℝ) ^ n * x)))) := by
    unfold trigCosSinSum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hswap] at hsum_nonpos
  have hmode_ge : ∀ h ∈ H,
      -(ρ * (N : ℝ) * Real.sqrt ((a h) ^ 2 + (b h) ^ 2)) ≤
        a h *
            (∑ n ∈ Finset.Ico N₀ (N₀ + N),
              Real.cos (2 * Real.pi * (h : ℝ) * ((16 : ℝ) ^ n * x))) +
          b h *
            (∑ n ∈ Finset.Ico N₀ (N₀ + N),
              Real.sin (2 * Real.pi * (h : ℝ) * ((16 : ℝ) ^ n * x))) := by
    intro h hh
    set S_c : ℂ := ∑ n ∈ Finset.Ico N₀ (N₀ + N),
      Complex.exp (((2 * Real.pi * (h : ℝ) * ((16 : ℝ) ^ n * x) : ℝ) : ℂ) * Complex.I)
    have hre : S_c.re =
        ∑ n ∈ Finset.Ico N₀ (N₀ + N), Real.cos (2 * Real.pi * (h : ℝ) * ((16 : ℝ) ^ n * x)) := by
      dsimp [S_c]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Complex.exp_ofReal_mul_I_re]
    have him : S_c.im =
        ∑ n ∈ Finset.Ico N₀ (N₀ + N), Real.sin (2 * Real.pi * (h : ℝ) * ((16 : ℝ) ^ n * x)) := by
      dsimp [S_c]
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Complex.exp_ofReal_mul_I_im]
    rw [← hre, ← him]
    have hcs := abs_add_mul_le_sqrt_mul_sqrt (a h) (b h) S_c.re S_c.im
    have hnorm_eq : Real.sqrt (S_c.re ^ 2 + S_c.im ^ 2) = ‖S_c‖ := by
      have hnsq : S_c.re ^ 2 + S_c.im ^ 2 = ‖S_c‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      rw [hnsq, Real.sqrt_sq (norm_nonneg S_c)]
    rw [hnorm_eq] at hcs
    have hmul : Real.sqrt ((a h) ^ 2 + (b h) ^ 2) * ‖S_c‖ ≤
        Real.sqrt ((a h) ^ 2 + (b h) ^ 2) * (ρ * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (hexp h hh) (Real.sqrt_nonneg _)
    linarith
  have hsum_ge :
      -(ρ * trigAmpSum H a b * (N : ℝ)) ≤
        ∑ h ∈ H,
          (a h *
              (∑ n ∈ Finset.Ico N₀ (N₀ + N),
                Real.cos (2 * Real.pi * (h : ℝ) * ((16 : ℝ) ^ n * x))) +
            b h *
              (∑ n ∈ Finset.Ico N₀ (N₀ + N),
                Real.sin (2 * Real.pi * (h : ℝ) * ((16 : ℝ) ^ n * x)))) := by
    have hrw : ρ * trigAmpSum H a b * (N : ℝ) =
        ∑ h ∈ H, (ρ * (N : ℝ) * Real.sqrt ((a h) ^ 2 + (b h) ^ 2)) := by
      unfold trigAmpSum
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => by ring
    rw [hrw, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum hmode_ge
  linarith

/-- Certified rational lower bound `923879 / 1000000 < cos(π / 8)`. -/
theorem cos_pi_div_eight_gt_923879 : (923879 / 1000000 : ℝ) < Real.cos (Real.pi / 8) := by
  have hb := (cosTwoPiIntIv_spec 1 16 (by decide)).1
  have harg : 2 * Real.pi * ((1 : ℝ) / 16) = Real.pi / 8 := by ring
  push_cast at hb
  rw [harg] at hb
  have hZ : (9238790 : ℤ) < (cosTwoPiIntIv 1 16).1 := by decide
  have hR : (9238790 : ℝ) < ((cosTwoPiIntIv 1 16).1 : ℝ) := by exact_mod_cast hZ
  linarith

/-- 1-step static cosine minorant on `[0, 1 / 16] ∪ [15 / 16, 1]`:
`cos(π / 8) - cos(2π u) ≤ 0`. -/
theorem one_step_cos_pi_div_eight_minorant {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) (1 / 16) ∪ Set.Icc (15 / 16 : ℝ) 1) :
    Real.cos (Real.pi / 8) - Real.cos (2 * Real.pi * u) ≤ 0 := by
  have hpi := Real.pi_pos
  rcases hu with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hle : Real.cos (Real.pi / 8) ≤ Real.cos (2 * Real.pi * u) := by
      apply Real.cos_le_cos_of_nonneg_of_le_pi
      · positivity
      · linarith
      · nlinarith
    linarith
  · have hsym : Real.cos (2 * Real.pi * u) = Real.cos (2 * Real.pi * (1 - u)) := by
      have : 2 * Real.pi * u = -(2 * Real.pi * (1 - u)) + (1 : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [this, Real.cos_add_int_mul_two_pi, Real.cos_neg]
    rw [hsym]
    have hle : Real.cos (Real.pi / 8) ≤ Real.cos (2 * Real.pi * (1 - u)) := by
      apply Real.cos_le_cos_of_nonneg_of_le_pi
      · nlinarith
      · linarith
      · nlinarith
    linarith

private def twoModeBoxScoreInt (num : ℤ) : ℤ :=
  let p0 : ℤ := 2 * num + 1
  let q0 : ℤ := 131072
  let val_lb : ℤ :=
    3375 * (cosTwoPiIntIv (1 * p0) q0).1 +
      3201 * (cosTwoPiIntIv (16 * p0) q0).1 +
      2810 * (cosTwoPiIntIv (17 * p0) q0).1 +
      568 * (cosTwoPiIntIv (256 * p0) q0).1 +
      46 * (cosTwoPiIntIv (4096 * p0) q0).1
  let s_lo : ℤ :=
    3375 * 1 * (cosTwoPiIntIv (4 * (1 * p0) - q0) (4 * q0)).1 +
      3201 * 16 * (cosTwoPiIntIv (4 * (16 * p0) - q0) (4 * q0)).1 +
      2810 * 17 * (cosTwoPiIntIv (4 * (17 * p0) - q0) (4 * q0)).1 +
      568 * 256 * (cosTwoPiIntIv (4 * (256 * p0) - q0) (4 * q0)).1 +
      46 * 4096 * (cosTwoPiIntIv (4 * (4096 * p0) - q0) (4 * q0)).1
  let s_hi : ℤ :=
    3375 * 1 * (cosTwoPiIntIv (4 * (1 * p0) - q0) (4 * q0)).2 +
      3201 * 16 * (cosTwoPiIntIv (4 * (16 * p0) - q0) (4 * q0)).2 +
      2810 * 17 * (cosTwoPiIntIv (4 * (17 * p0) - q0) (4 * q0)).2 +
      568 * 256 * (cosTwoPiIntIv (4 * (256 * p0) - q0) (4 * q0)).2 +
      46 * 4096 * (cosTwoPiIntIv (4 * (4096 * p0) - q0) (4 * q0)).2
  let s_m : ℤ := max (-s_lo) s_hi
  val_lb - cdivInt (62831854 * s_m) (10000000 * 131072) - 9895820

private lemma two_mode_effective_sum_gt_on_box (num : ℕ)
    (hnum : num = 0 ∨ num = 15 ∨ num = 240 ∨ num = 255 ∨
      num = 3840 ∨ num = 3855 ∨ num = 4080 ∨ num = 4095)
    {u : ℝ} (hu_lo : (num : ℝ) / 65536 ≤ u) (hu_hi : u ≤ ((num : ℝ) + 1) / 65536) :
    (9514 / 10000 : ℝ) <
      (3375 / 10000 : ℝ) * Real.cos (2 * Real.pi * u) +
        (3201 / 10000 : ℝ) * Real.cos (32 * Real.pi * u) +
        (2810 / 10000 : ℝ) * Real.cos (34 * Real.pi * u) +
        (568 / 10000 : ℝ) * Real.cos (512 * Real.pi * u) +
        (46 / 10000 : ℝ) * Real.cos (8192 * Real.pi * u) := by
  obtain ⟨_, h2pi_hi⟩ := two_pi_bounds_d7
  let p0 : ℤ := 2 * (num : ℤ) + 1
  let q0 : ℤ := 131072
  let hw : ℝ := (1 / 131072 : ℝ)
  set midR : ℝ := (p0 : ℝ) / (q0 : ℝ)
  set δ : ℝ := u - midR
  have hδ_abs : |δ| ≤ hw := by
    dsimp [δ, midR, p0, q0, hw]
    push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsplit : ∀ h : ℤ,
      Real.cos (2 * Real.pi * (h : ℝ) * u) =
        Real.cos (2 * Real.pi * (((h * p0 : ℤ) : ℝ) / (q0 : ℝ))) *
            Real.cos (2 * Real.pi * (h : ℝ) * δ) -
          Real.sin (2 * Real.pi * (((h * p0 : ℤ) : ℝ) / (q0 : ℝ))) *
            Real.sin (2 * Real.pi * (h : ℝ) * δ) := by
    intro h
    have harg : 2 * Real.pi * (h : ℝ) * u =
        2 * Real.pi * (((h * p0 : ℤ) : ℝ) / (q0 : ℝ)) + 2 * Real.pi * (h : ℝ) * δ := by
      dsimp [δ, midR]; push_cast; ring
    rw [harg, Real.cos_add]
  have hcos_quad : ∀ (h : ℤ) (w : ℝ), 0 ≤ h → 0 ≤ w →
      w * Real.cos (2 * Real.pi * (((h * p0 : ℤ) : ℝ) / (q0 : ℝ))) -
        w * (((62831854 / 10000000 : ℝ) * (h : ℝ) * hw) ^ 2 / 2) ≤
      w * (Real.cos (2 * Real.pi * (((h * p0 : ℤ) : ℝ) / (q0 : ℝ))) *
        Real.cos (2 * Real.pi * (h : ℝ) * δ)) := by
    intro h w hh0 hw0
    have hhR0 : (0 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh0
    set c : ℝ := Real.cos (2 * Real.pi * (((h * p0 : ℤ) : ℝ) / (q0 : ℝ)))
    set θ : ℝ := 2 * Real.pi * (h : ℝ) * δ
    have hc_le : |c| ≤ 1 := Real.abs_cos_le_one _
    have h1_sub : 0 ≤ 1 - Real.cos θ := by linarith [(abs_le.mp (Real.abs_cos_le_one θ)).2]
    have h1_le : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by linarith [cos_ge_one_sub_sq_div_two θ]
    have hθ_abs : |θ| ≤ (62831854 / 10000000 : ℝ) * (h : ℝ) * hw := by
      dsimp [θ]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        abs_of_nonneg hhR0]
      have h2 : 2 * Real.pi * (h : ℝ) ≤ (62831854 / 10000000 : ℝ) * (h : ℝ) :=
        mul_le_mul_of_nonneg_right h2pi_hi.le hhR0
      exact mul_le_mul h2 hδ_abs (abs_nonneg δ) (by positivity)
    have hθ_sq : θ ^ 2 ≤ ((62831854 / 10000000 : ℝ) * (h : ℝ) * hw) ^ 2 := by
      rw [← sq_abs θ]
      exact pow_le_pow_left₀ (abs_nonneg θ) hθ_abs 2
    have hprod : c * (1 - Real.cos θ) ≤
        ((62831854 / 10000000 : ℝ) * (h : ℝ) * hw) ^ 2 / 2 := by
      calc
        c * (1 - Real.cos θ) ≤ |c| * (1 - Real.cos θ) :=
          mul_le_mul_of_nonneg_right (le_abs_self c) h1_sub
        _ ≤ 1 * (1 - Real.cos θ) := mul_le_mul_of_nonneg_right hc_le h1_sub
        _ ≤ ((62831854 / 10000000 : ℝ) * (h : ℝ) * hw) ^ 2 / 2 := by linarith
    have hid : w * (c * Real.cos θ) = w * c - w * (c * (1 - Real.cos θ)) := by ring
    rw [hid]
    nlinarith
  have hsin_cub : ∀ (h : ℤ) (w : ℝ), 0 ≤ h → 0 ≤ w →
      -(w * Real.sin (2 * Real.pi * (((h * p0 : ℤ) : ℝ) / (q0 : ℝ))) *
          (2 * Real.pi * (h : ℝ) * δ)) -
        w * (((62831854 / 10000000 : ℝ) * (h : ℝ) * hw) ^ 3 / 6) ≤
      -(w * (Real.sin (2 * Real.pi * (((h * p0 : ℤ) : ℝ) / (q0 : ℝ))) *
        Real.sin (2 * Real.pi * (h : ℝ) * δ))) := by
    intro h w hh0 hw0
    have hhR0 : (0 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh0
    set s : ℝ := Real.sin (2 * Real.pi * (((h * p0 : ℤ) : ℝ) / (q0 : ℝ)))
    set θ : ℝ := 2 * Real.pi * (h : ℝ) * δ
    have hs_le : |s| ≤ 1 := Real.abs_sin_le_one _
    have hrem : |θ - Real.sin θ| ≤ |θ| ^ 3 / 6 := Real.abs_sub_sin_le θ
    have hθ_abs : |θ| ≤ (62831854 / 10000000 : ℝ) * (h : ℝ) * hw := by
      dsimp [θ]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        abs_of_nonneg hhR0]
      have h2 : 2 * Real.pi * (h : ℝ) ≤ (62831854 / 10000000 : ℝ) * (h : ℝ) :=
        mul_le_mul_of_nonneg_right h2pi_hi.le hhR0
      exact mul_le_mul h2 hδ_abs (abs_nonneg δ) (by positivity)
    have hθ_cub : |θ| ^ 3 ≤ ((62831854 / 10000000 : ℝ) * (h : ℝ) * hw) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg θ) hθ_abs 3
    have hprod : |s * (Real.sin θ - θ)| ≤
        ((62831854 / 10000000 : ℝ) * (h : ℝ) * hw) ^ 3 / 6 := by
      rw [abs_mul, abs_sub_comm]
      calc
        |s| * |θ - Real.sin θ| ≤ 1 * (|θ| ^ 3 / 6) :=
          mul_le_mul hs_le hrem (abs_nonneg _) zero_le_one
        _ ≤ ((62831854 / 10000000 : ℝ) * (h : ℝ) * hw) ^ 3 / 6 := by linarith
    have hid : -(w * (s * Real.sin θ)) = -(w * s * θ) - w * (s * (Real.sin θ - θ)) := by ring
    rw [hid]
    have hle_abs : s * (Real.sin θ - θ) ≤ |s * (Real.sin θ - θ)| := le_abs_self _
    nlinarith
  have hrw1 : 2 * Real.pi * u = 2 * Real.pi * ((1 : ℤ) : ℝ) * u := by push_cast; ring
  have hrw16 : 32 * Real.pi * u = 2 * Real.pi * ((16 : ℤ) : ℝ) * u := by push_cast; ring
  have hrw17 : 34 * Real.pi * u = 2 * Real.pi * ((17 : ℤ) : ℝ) * u := by push_cast; ring
  have hrw256 : 512 * Real.pi * u = 2 * Real.pi * ((256 : ℤ) : ℝ) * u := by push_cast; ring
  have hrw4096 : 8192 * Real.pi * u = 2 * Real.pi * ((4096 : ℤ) : ℝ) * u := by push_cast; ring
  rw [hrw1, hrw16, hrw17, hrw256, hrw4096,
    hsplit 1, hsplit 16, hsplit 17, hsplit 256, hsplit 4096]
  have hq1 := hcos_quad 1 3375 (by decide) (by norm_num)
  have hq16 := hcos_quad 16 3201 (by decide) (by norm_num)
  have hq17 := hcos_quad 17 2810 (by decide) (by norm_num)
  have hq256 := hcos_quad 256 568 (by decide) (by norm_num)
  have hq4096 := hcos_quad 4096 46 (by decide) (by norm_num)
  have hc1 := hsin_cub 1 3375 (by decide) (by norm_num)
  have hc16 := hsin_cub 16 3201 (by decide) (by norm_num)
  have hc17 := hsin_cub 17 2810 (by decide) (by norm_num)
  have hc256 := hsin_cub 256 568 (by decide) (by norm_num)
  have hc4096 := hsin_cub 4096 46 (by decide) (by norm_num)
  set D_sin : ℝ :=
    3375 * 1 * Real.sin (2 * Real.pi * (((1 * p0 : ℤ) : ℝ) / (q0 : ℝ))) +
      3201 * 16 * Real.sin (2 * Real.pi * (((16 * p0 : ℤ) : ℝ) / (q0 : ℝ))) +
      2810 * 17 * Real.sin (2 * Real.pi * (((17 * p0 : ℤ) : ℝ) / (q0 : ℝ))) +
      568 * 256 * Real.sin (2 * Real.pi * (((256 * p0 : ℤ) : ℝ) / (q0 : ℝ))) +
      46 * 4096 * Real.sin (2 * Real.pi * (((4096 * p0 : ℤ) : ℝ) / (q0 : ℝ)))
  have hcos1 := (cosTwoPiIntIv_spec (1 * p0) q0 (by decide)).1
  have hcos16 := (cosTwoPiIntIv_spec (16 * p0) q0 (by decide)).1
  have hcos17 := (cosTwoPiIntIv_spec (17 * p0) q0 (by decide)).1
  have hcos256 := (cosTwoPiIntIv_spec (256 * p0) q0 (by decide)).1
  have hcos4096 := (cosTwoPiIntIv_spec (4096 * p0) q0 (by decide)).1
  have hsin1 := sinTwoPiIntIv_spec (1 * p0) q0 (by decide)
  have hsin16 := sinTwoPiIntIv_spec (16 * p0) q0 (by decide)
  have hsin17 := sinTwoPiIntIv_spec (17 * p0) q0 (by decide)
  have hsin256 := sinTwoPiIntIv_spec (256 * p0) q0 (by decide)
  have hsin4096 := sinTwoPiIntIv_spec (4096 * p0) q0 (by decide)
  let s_lo : ℤ :=
    3375 * 1 * (cosTwoPiIntIv (4 * (1 * p0) - q0) (4 * q0)).1 +
      3201 * 16 * (cosTwoPiIntIv (4 * (16 * p0) - q0) (4 * q0)).1 +
      2810 * 17 * (cosTwoPiIntIv (4 * (17 * p0) - q0) (4 * q0)).1 +
      568 * 256 * (cosTwoPiIntIv (4 * (256 * p0) - q0) (4 * q0)).1 +
      46 * 4096 * (cosTwoPiIntIv (4 * (4096 * p0) - q0) (4 * q0)).1
  let s_hi : ℤ :=
    3375 * 1 * (cosTwoPiIntIv (4 * (1 * p0) - q0) (4 * q0)).2 +
      3201 * 16 * (cosTwoPiIntIv (4 * (16 * p0) - q0) (4 * q0)).2 +
      2810 * 17 * (cosTwoPiIntIv (4 * (17 * p0) - q0) (4 * q0)).2 +
      568 * 256 * (cosTwoPiIntIv (4 * (256 * p0) - q0) (4 * q0)).2 +
      46 * 4096 * (cosTwoPiIntIv (4 * (4096 * p0) - q0) (4 * q0)).2
  let s_m : ℤ := max (-s_lo) s_hi
  have hsL_le : (s_lo : ℝ) / 10000000 ≤ D_sin := by
    have hZ : (s_lo : ℝ) =
        3375 * 1 * ((cosTwoPiIntIv (4 * (1 * p0) - q0) (4 * q0)).1 : ℝ) +
          3201 * 16 * ((cosTwoPiIntIv (4 * (16 * p0) - q0) (4 * q0)).1 : ℝ) +
          2810 * 17 * ((cosTwoPiIntIv (4 * (17 * p0) - q0) (4 * q0)).1 : ℝ) +
          568 * 256 * ((cosTwoPiIntIv (4 * (256 * p0) - q0) (4 * q0)).1 : ℝ) +
          46 * 4096 * ((cosTwoPiIntIv (4 * (4096 * p0) - q0) (4 * q0)).1 : ℝ) := by
      dsimp [s_lo]; push_cast; ring
    rw [hZ]
    dsimp only [D_sin]
    linarith [hsin1.1, hsin16.1, hsin17.1, hsin256.1, hsin4096.1]
  have hsH_ge : D_sin ≤ (s_hi : ℝ) / 10000000 := by
    have hZ : (s_hi : ℝ) =
        3375 * 1 * ((cosTwoPiIntIv (4 * (1 * p0) - q0) (4 * q0)).2 : ℝ) +
          3201 * 16 * ((cosTwoPiIntIv (4 * (16 * p0) - q0) (4 * q0)).2 : ℝ) +
          2810 * 17 * ((cosTwoPiIntIv (4 * (17 * p0) - q0) (4 * q0)).2 : ℝ) +
          568 * 256 * ((cosTwoPiIntIv (4 * (256 * p0) - q0) (4 * q0)).2 : ℝ) +
          46 * 4096 * ((cosTwoPiIntIv (4 * (4096 * p0) - q0) (4 * q0)).2 : ℝ) := by
      dsimp [s_hi]; push_cast; ring
    rw [hZ]
    dsimp only [D_sin]
    linarith [hsin1.2, hsin16.2, hsin17.2, hsin256.2, hsin4096.2]
  have hD_abs : |D_sin| ≤ (s_m : ℝ) / 10000000 := by
    have h1 : -s_lo ≤ s_m := le_max_left _ _
    have h2 : s_hi ≤ s_m := le_max_right _ _
    have h1R : -(s_lo : ℝ) ≤ (s_m : ℝ) := by exact_mod_cast h1
    have h2R : (s_hi : ℝ) ≤ (s_m : ℝ) := by exact_mod_cast h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlin_ge :
      -((cdivInt (62831854 * s_m) (10000000 * 131072) : ℤ) : ℝ) / 10000000 ≤
        -(2 * Real.pi * δ * D_sin) := by
    have h1 : -(2 * Real.pi * δ * D_sin) ≥ -|2 * Real.pi * δ * D_sin| :=
      neg_le_neg (le_abs_self _)
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
    have h2 : 2 * Real.pi * |δ| ≤ (62831854 / 10000000 : ℝ) * hw :=
      mul_le_mul h2pi_hi.le hδ_abs (abs_nonneg δ) (by positivity)
    have h3 : 2 * Real.pi * |δ| * |D_sin| ≤
        (62831854 / 10000000 : ℝ) * hw * ((s_m : ℝ) / 10000000) :=
      mul_le_mul h2 hD_abs (abs_nonneg D_sin) (by positivity)
    have hc := real_le_cdivInt (a := 62831854 * s_m) (b := 10000000 * 131072) (by decide)
    have hring : (62831854 / 10000000 : ℝ) * hw * ((s_m : ℝ) / 10000000) =
        ((62831854 * (s_m : ℝ)) / (10000000 * 131072)) / 10000000 := by
      dsimp [hw]; ring
    push_cast at hc
    linarith
  have hqc_pen :
      (3375 * (((62831854 / 10000000 : ℝ) * ((1 : ℤ) : ℝ) * hw) ^ 2 / 2) +
        3201 * (((62831854 / 10000000 : ℝ) * ((16 : ℤ) : ℝ) * hw) ^ 2 / 2) +
        2810 * (((62831854 / 10000000 : ℝ) * ((17 : ℤ) : ℝ) * hw) ^ 2 / 2) +
        568 * (((62831854 / 10000000 : ℝ) * ((256 : ℤ) : ℝ) * hw) ^ 2 / 2) +
        46 * (((62831854 / 10000000 : ℝ) * ((4096 : ℤ) : ℝ) * hw) ^ 2 / 2)) +
      (3375 * (((62831854 / 10000000 : ℝ) * ((1 : ℤ) : ℝ) * hw) ^ 3 / 6) +
        3201 * (((62831854 / 10000000 : ℝ) * ((16 : ℤ) : ℝ) * hw) ^ 3 / 6) +
        2810 * (((62831854 / 10000000 : ℝ) * ((17 : ℤ) : ℝ) * hw) ^ 3 / 6) +
        568 * (((62831854 / 10000000 : ℝ) * ((256 : ℤ) : ℝ) * hw) ^ 3 / 6) +
        46 * (((62831854 / 10000000 : ℝ) * ((4096 : ℤ) : ℝ) * hw) ^ 3 / 6)) ≤
      (9895820 : ℝ) / 10000000 := by
    dsimp [hw]
    norm_num
  have hscore_Z : (95140000000 : ℤ) < twoModeBoxScoreInt (num : ℤ) := by
    rcases hnum with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hscore_R : (95140000000 : ℝ) < ((twoModeBoxScoreInt (num : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast hscore_Z
  have hscore_eq : ((twoModeBoxScoreInt (num : ℤ) : ℤ) : ℝ) / 10000000 =
      (3375 * (((cosTwoPiIntIv (1 * p0) q0).1 : ℤ) : ℝ) / 10000000 +
        3201 * (((cosTwoPiIntIv (16 * p0) q0).1 : ℤ) : ℝ) / 10000000 +
        2810 * (((cosTwoPiIntIv (17 * p0) q0).1 : ℤ) : ℝ) / 10000000 +
        568 * (((cosTwoPiIntIv (256 * p0) q0).1 : ℤ) : ℝ) / 10000000 +
        46 * (((cosTwoPiIntIv (4096 * p0) q0).1 : ℤ) : ℝ) / 10000000) -
      ((cdivInt (62831854 * s_m) (10000000 * 131072) : ℤ) : ℝ) / 10000000 -
      (9895820 : ℝ) / 10000000 := by
    have hZ : twoModeBoxScoreInt (num : ℤ) =
        (3375 * (cosTwoPiIntIv (1 * p0) q0).1 +
          3201 * (cosTwoPiIntIv (16 * p0) q0).1 +
          2810 * (cosTwoPiIntIv (17 * p0) q0).1 +
          568 * (cosTwoPiIntIv (256 * p0) q0).1 +
          46 * (cosTwoPiIntIv (4096 * p0) q0).1) -
        cdivInt (62831854 * s_m) (10000000 * 131072) - 9895820 := rfl
    rw [hZ]
    push_cast
    ring
  have hlin_comb :
      -(3375 * Real.sin (2 * Real.pi * (((1 * p0 : ℤ) : ℝ) / (q0 : ℝ))) *
          (2 * Real.pi * ((1 : ℤ) : ℝ) * δ)) -
        (3201 * Real.sin (2 * Real.pi * (((16 * p0 : ℤ) : ℝ) / (q0 : ℝ))) *
          (2 * Real.pi * ((16 : ℤ) : ℝ) * δ)) -
        (2810 * Real.sin (2 * Real.pi * (((17 * p0 : ℤ) : ℝ) / (q0 : ℝ))) *
          (2 * Real.pi * ((17 : ℤ) : ℝ) * δ)) -
        (568 * Real.sin (2 * Real.pi * (((256 * p0 : ℤ) : ℝ) / (q0 : ℝ))) *
          (2 * Real.pi * ((256 : ℤ) : ℝ) * δ)) -
        (46 * Real.sin (2 * Real.pi * (((4096 * p0 : ℤ) : ℝ) / (q0 : ℝ))) *
          (2 * Real.pi * ((4096 : ℤ) : ℝ) * δ)) =
      -(2 * Real.pi * δ * D_sin) := by
    dsimp only [D_sin]
    norm_num
    ring
  have h10000 :
      (9514 : ℝ) <
        3375 *
            (Real.cos (2 * Real.pi * (((1 * p0 : ℤ) : ℝ) / (q0 : ℝ))) *
                Real.cos (2 * Real.pi * ((1 : ℤ) : ℝ) * δ) -
              Real.sin (2 * Real.pi * (((1 * p0 : ℤ) : ℝ) / (q0 : ℝ))) *
                Real.sin (2 * Real.pi * ((1 : ℤ) : ℝ) * δ)) +
          3201 *
            (Real.cos (2 * Real.pi * (((16 * p0 : ℤ) : ℝ) / (q0 : ℝ))) *
                Real.cos (2 * Real.pi * ((16 : ℤ) : ℝ) * δ) -
              Real.sin (2 * Real.pi * (((16 * p0 : ℤ) : ℝ) / (q0 : ℝ))) *
                Real.sin (2 * Real.pi * ((16 : ℤ) : ℝ) * δ)) +
          2810 *
            (Real.cos (2 * Real.pi * (((17 * p0 : ℤ) : ℝ) / (q0 : ℝ))) *
                Real.cos (2 * Real.pi * ((17 : ℤ) : ℝ) * δ) -
              Real.sin (2 * Real.pi * (((17 * p0 : ℤ) : ℝ) / (q0 : ℝ))) *
                Real.sin (2 * Real.pi * ((17 : ℤ) : ℝ) * δ)) +
          568 *
            (Real.cos (2 * Real.pi * (((256 * p0 : ℤ) : ℝ) / (q0 : ℝ))) *
                Real.cos (2 * Real.pi * ((256 : ℤ) : ℝ) * δ) -
              Real.sin (2 * Real.pi * (((256 * p0 : ℤ) : ℝ) / (q0 : ℝ))) *
                Real.sin (2 * Real.pi * ((256 : ℤ) : ℝ) * δ)) +
          46 *
            (Real.cos (2 * Real.pi * (((4096 * p0 : ℤ) : ℝ) / (q0 : ℝ))) *
                Real.cos (2 * Real.pi * ((4096 : ℤ) : ℝ) * δ) -
              Real.sin (2 * Real.pi * (((4096 * p0 : ℤ) : ℝ) / (q0 : ℝ))) *
                Real.sin (2 * Real.pi * ((4096 : ℤ) : ℝ) * δ)) := by
    linarith [hscore_R, hscore_eq, hcos1, hcos16, hcos17, hcos256, hcos4096,
      hq1, hq16, hq17, hq256, hq4096, hc1, hc16, hc17, hc256, hc4096,
      hlin_comb, hlin_ge, hqc_pen]
  linarith

private lemma mem_e4_box_of_four_step_avoid {u : ℝ} (hu0 : 0 ≤ u) (huh : u ≤ 1 / 2)
    (havoid : ∀ j < 4, Int.fract ((16 : ℝ) ^ j * u) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16)) :
    ∃ num : ℕ,
      (num = 0 ∨ num = 15 ∨ num = 240 ∨ num = 255 ∨
        num = 3840 ∨ num = 3855 ∨ num = 4080 ∨ num = 4095) ∧
      (num : ℝ) / 65536 ≤ u ∧ u ≤ ((num : ℝ) + 1) / 65536 := by
  have hj0 : u ≤ 1 / 16 := by
    have h0 := havoid 0 (by decide)
    have hfr : Int.fract ((16 : ℝ) ^ 0 * u) = u := by
      simp [Int.fract_eq_self.mpr ⟨hu0, by linarith⟩]
    rw [hfr] at h0
    by_contra hgt
    push Not at hgt
    exact h0 ⟨hgt, by linarith⟩
  have hstep : ∀ (v : ℝ), 0 ≤ v → v ≤ 1 / 16 →
      Int.fract (16 * v) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16) →
      (16 * v ≤ 1 / 16 ∨ (15 / 16 ≤ 16 * v ∧ 16 * v ≤ 1)) := by
    intro v hv0 hv16 hnot
    by_cases hv1 : 16 * v = 1
    · right; exact ⟨by linarith, by linarith⟩
    · have h16_lt : 16 * v < 1 := lt_of_le_of_ne (by linarith) hv1
      have hfr : Int.fract (16 * v) = 16 * v := Int.fract_eq_self.mpr ⟨by linarith, h16_lt⟩
      rw [hfr] at hnot
      by_cases hlo : 16 * v ≤ 1 / 16
      · exact Or.inl hlo
      · right
        push Not at hlo
        refine ⟨?_, by linarith⟩
        by_contra hlt15
        push Not at hlt15
        exact hnot ⟨hlo, hlt15⟩
  have hs1 := hstep u hu0 hj0 (by simpa using havoid 1 (by decide))
  rcases hs1 with h1_0 | ⟨h1_lo, h1_hi⟩
  · have hs2 := hstep (16 * u) (by linarith) h1_0 (by
      have h2 := havoid 2 (by decide)
      have heq : (16 : ℝ) ^ 2 * u = 16 * (16 * u) := by ring
      rwa [heq] at h2)
    rcases hs2 with h2_0 | ⟨h2_lo, h2_hi⟩
    · have hs3 := hstep (16 * (16 * u)) (by linarith) h2_0 (by
        have h3 := havoid 3 (by decide)
        have heq : (16 : ℝ) ^ 3 * u = 16 * (16 * (16 * u)) := by ring
        rwa [heq] at h3)
      rcases hs3 with h3_0 | ⟨h3_lo, h3_hi⟩
      · exact ⟨0, Or.inl rfl, by norm_num; linarith, by norm_num; linarith⟩
      · exact ⟨15, Or.inr (Or.inl rfl), by norm_num; linarith, by norm_num; linarith⟩
    · set v3 : ℝ := 16 * (16 * u) - 15 / 16
      have hs3 := hstep v3 (by dsimp [v3]; linarith) (by dsimp [v3]; linarith) (by
        have h3 := havoid 3 (by decide)
        have hsh : (16 : ℝ) ^ 3 * u = 16 * v3 + ((15 : ℤ) : ℝ) := by
          dsimp [v3]; push_cast; ring
        rwa [hsh, Int.fract_add_intCast] at h3)
      rcases hs3 with h3_0 | ⟨h3_lo, h3_hi⟩
      · exact ⟨240, Or.inr (Or.inr (Or.inl rfl)),
          by dsimp [v3] at *; norm_num; linarith, by dsimp [v3] at *; norm_num; linarith⟩
      · exact ⟨255, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
          by dsimp [v3] at *; norm_num; linarith, by dsimp [v3] at *; norm_num; linarith⟩
  · set v2 : ℝ := 16 * u - 15 / 16
    have hs2 := hstep v2 (by dsimp [v2]; linarith) (by dsimp [v2]; linarith) (by
      have h2 := havoid 2 (by decide)
      have hsh : (16 : ℝ) ^ 2 * u = 16 * v2 + ((15 : ℤ) : ℝ) := by
        dsimp [v2]; push_cast; ring
      rwa [hsh, Int.fract_add_intCast] at h2)
    rcases hs2 with h2_0 | ⟨h2_lo, h2_hi⟩
    · have hs3 := hstep (16 * v2) (by dsimp [v2] at *; linarith) h2_0 (by
        have h3 := havoid 3 (by decide)
        have hsh : (16 : ℝ) ^ 3 * u = 16 * (16 * v2) + ((240 : ℤ) : ℝ) := by
          dsimp [v2]; push_cast; ring
        rwa [hsh, Int.fract_add_intCast] at h3)
      rcases hs3 with h3_0 | ⟨h3_lo, h3_hi⟩
      · exact ⟨3840, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
          by dsimp [v2] at *; norm_num; linarith, by dsimp [v2] at *; norm_num; linarith⟩
      · exact ⟨3855, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
          by dsimp [v2] at *; norm_num; linarith, by dsimp [v2] at *; norm_num; linarith⟩
    · set v3 : ℝ := 16 * v2 - 15 / 16
      have hs3 := hstep v3 (by dsimp [v3]; linarith) (by dsimp [v3]; linarith) (by
        have h3 := havoid 3 (by decide)
        have hsh : (16 : ℝ) ^ 3 * u = 16 * v3 + ((255 : ℤ) : ℝ) := by
          dsimp [v3, v2]; push_cast; ring
        rwa [hsh, Int.fract_add_intCast] at h3)
      rcases hs3 with h3_0 | ⟨h3_lo, h3_hi⟩
      · exact ⟨4080, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
          by dsimp [v3, v2] at *; norm_num; linarith,
          by dsimp [v3, v2] at *; norm_num; linarith⟩
      · exact ⟨4095, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))),
          by dsimp [v3, v2] at *; norm_num; linarith,
          by dsimp [v3, v2] at *; norm_num; linarith⟩

/-- **Exact 4-step `0.951400` `{1, 17}` coboundary minorant certificate:** For every
`u ∈ [0, 1)` whose first `4` hexadecimal shifts avoid `Set.Ioo (1 / 16) (15 / 16)`,
`9514 / 10000 - (7190 / 10000) cos(2π u) - (2810 / 10000) cos(34π u)`
`+ twoModeCoboundary3 (Int.fract (16 * u)) - twoModeCoboundary3 u ≤ 0`. -/
theorem two_mode_four_step_minorant_9514 {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    (havoid : ∀ j < 4, Int.fract ((16 : ℝ) ^ j * u) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16)) :
    (9514 / 10000 : ℝ) -
        (7190 / 10000 : ℝ) * Real.cos (2 * Real.pi * u) -
        (2810 / 10000 : ℝ) * Real.cos (34 * Real.pi * u) +
        twoModeCoboundary3 (Int.fract (16 * u)) - twoModeCoboundary3 u ≤ 0 := by
  have hc_fract : twoModeCoboundary3 (Int.fract (16 * u)) = twoModeCoboundary3 (16 * u) := by
    unfold twoModeCoboundary3
    have hf := Int.floor_add_fract (16 * u)
    have h1 : 2 * Real.pi * (16 * u) =
        2 * Real.pi * Int.fract (16 * u) + (⌊16 * u⌋ : ℤ) * (2 * Real.pi) := by
      linear_combination -(2 * Real.pi) * hf
    have h2 : 32 * Real.pi * (16 * u) =
        32 * Real.pi * Int.fract (16 * u) + ((16 : ℤ) * ⌊16 * u⌋ : ℤ) * (2 * Real.pi) := by
      push_cast; linear_combination -(32 * Real.pi) * hf
    have h3 : 512 * Real.pi * (16 * u) =
        512 * Real.pi * Int.fract (16 * u) + ((256 : ℤ) * ⌊16 * u⌋ : ℤ) * (2 * Real.pi) := by
      push_cast; linear_combination -(512 * Real.pi) * hf
    rw [h1, h2, h3, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi,
      Real.cos_add_int_mul_two_pi]
  rw [hc_fract]
  have heff : ∀ v : ℝ,
      (9514 / 10000 : ℝ) -
          (7190 / 10000 : ℝ) * Real.cos (2 * Real.pi * v) -
          (2810 / 10000 : ℝ) * Real.cos (34 * Real.pi * v) +
          twoModeCoboundary3 (16 * v) - twoModeCoboundary3 v =
      (9514 / 10000 : ℝ) -
        ((3375 / 10000 : ℝ) * Real.cos (2 * Real.pi * v) +
          (3201 / 10000 : ℝ) * Real.cos (32 * Real.pi * v) +
          (2810 / 10000 : ℝ) * Real.cos (34 * Real.pi * v) +
          (568 / 10000 : ℝ) * Real.cos (512 * Real.pi * v) +
          (46 / 10000 : ℝ) * Real.cos (8192 * Real.pi * v)) := by
    intro v
    unfold twoModeCoboundary3
    have a1 : 2 * Real.pi * (16 * v) = 32 * Real.pi * v := by ring
    have a2 : 32 * Real.pi * (16 * v) = 512 * Real.pi * v := by ring
    have a3 : 512 * Real.pi * (16 * v) = 8192 * Real.pi * v := by ring
    rw [a1, a2, a3]
    ring
  by_cases huh : u ≤ 1 / 2
  · obtain ⟨num, hnum, hlo, hhi⟩ := mem_e4_box_of_four_step_avoid hu.1 huh havoid
    rw [heff u]
    linarith [two_mode_effective_sum_gt_on_box num hnum hlo hhi]
  · push Not at huh
    set w : ℝ := 1 - u
    have hw0 : 0 ≤ w := by dsimp [w]; linarith [hu.2]
    have hwh : w ≤ 1 / 2 := by dsimp [w]; linarith
    have hw_avoid : ∀ j < 4,
        Int.fract ((16 : ℝ) ^ j * w) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16) := by
      intro j hj hmem
      apply havoid j hj
      have hpow_sum : (16 : ℝ) ^ j * u + (16 : ℝ) ^ j * w = (((16 : ℤ) ^ j : ℤ) : ℝ) := by
        dsimp [w]; push_cast; ring
      by_cases hint : Int.fract ((16 : ℝ) ^ j * w) = 0
      · rw [hint] at hmem
        norm_num [Set.mem_Ioo] at hmem
      · have hw_pos : 0 < Int.fract ((16 : ℝ) ^ j * w) :=
          lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hint)
        have hw_lt1 : Int.fract ((16 : ℝ) ^ j * w) < 1 := Int.fract_lt_one _
        have hu_fr : Int.fract ((16 : ℝ) ^ j * u) = 1 - Int.fract ((16 : ℝ) ^ j * w) := by
          have hfw := Int.floor_add_fract ((16 : ℝ) ^ j * w)
          have hsh : (16 : ℝ) ^ j * u =
              (1 - Int.fract ((16 : ℝ) ^ j * w)) +
                ((((16 : ℤ) ^ j - 1 - ⌊(16 : ℝ) ^ j * w⌋ : ℤ)) : ℝ) := by
            push_cast
            linarith [hpow_sum, hfw]
          rw [hsh, Int.fract_add_intCast]
          exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        rw [hu_fr]
        rw [Set.mem_Ioo] at hmem ⊢
        exact ⟨by linarith, by linarith⟩
    obtain ⟨num, hnum, hlo, hhi⟩ := mem_e4_box_of_four_step_avoid hw0 hwh hw_avoid
    have hsym_cos : ∀ m : ℕ, Real.cos ((2 * (m : ℝ)) * Real.pi * u) =
        Real.cos ((2 * (m : ℝ)) * Real.pi * w) := by
      intro m
      have : (2 * (m : ℝ)) * Real.pi * u =
          -((2 * (m : ℝ)) * Real.pi * w) + (m : ℤ) * (2 * Real.pi) := by
        dsimp [w]; push_cast; ring
      rw [this, Real.cos_add_int_mul_two_pi, Real.cos_neg]
    rw [heff u]
    have c1 : Real.cos (2 * Real.pi * u) = Real.cos (2 * Real.pi * w) := by
      simpa using hsym_cos 1
    have c16 : Real.cos (32 * Real.pi * u) = Real.cos (32 * Real.pi * w) := by
      convert hsym_cos 16 using 2 <;> norm_num
    have c17 : Real.cos (34 * Real.pi * u) = Real.cos (34 * Real.pi * w) := by
      convert hsym_cos 17 using 2 <;> norm_num
    have c256 : Real.cos (512 * Real.pi * u) = Real.cos (512 * Real.pi * w) := by
      convert hsym_cos 256 using 2 <;> norm_num
    have c4096 : Real.cos (8192 * Real.pi * u) = Real.cos (8192 * Real.pi * w) := by
      convert hsym_cos 4096 using 2 <;> norm_num
    rw [c1, c16, c17, c256, c4096]
    linarith [two_mode_effective_sum_gt_on_box num hnum hlo hhi]

/-- **Two-mode `{1, 17}` `< 0.9514` Weyl-saving criterion for cofinal `(1 / 16, 15 / 16)` visits:**
If `0 ≤ ρ < 9514 / 10000` and for every `M, N_min : ℕ` there exist `N₀ ≥ M` and `N ≥ N_min` such
that both mode-`1` and mode-`17` hexadecimal exponential sums on `[N₀, N₀ + N)` have norm at most
`ρ * N`, then `x` visits `Set.Ioo (1 / 16) (15 / 16)` cofinally. -/
theorem cofinal_mem_Ioo_one_sixteenth_of_two_mode_9514 (x : ℝ) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 9514 / 10000)
    (hweyl : ∀ M N_min : ℕ, ∃ N₀ ≥ M, ∃ N ≥ N_min,
      ‖∑ n ∈ Finset.Ico N₀ (N₀ + N),
        Complex.exp (((2 * Real.pi * ((16 : ℝ) ^ n * x) : ℝ) : ℂ) * Complex.I)‖ ≤ ρ * (N : ℝ) ∧
      ‖∑ n ∈ Finset.Ico N₀ (N₀ + N),
        Complex.exp (((2 * Real.pi * 17 * ((16 : ℝ) ^ n * x) : ℝ) : ℂ) * Complex.I)‖ ≤
          ρ * (N : ℝ)) :
    ∀ M : ℕ, ∃ n ≥ M, Int.fract ((16 : ℝ) ^ n * x) ∈ Set.Ioo (1 / 16 : ℝ) (15 / 16) := by
  let a : ℕ → ℝ := fun h =>
    if h = 1 then -(7190 / 10000) else if h = 17 then -(2810 / 10000) else 0
  let b : ℕ → ℝ := fun _ => 0
  have hne : (1 : ℕ) ≠ 17 := by decide
  have hamp : trigAmpSum ({1, 17} : Finset ℕ) a b = 1 := by
    unfold trigAmpSum
    rw [Finset.sum_pair hne]
    dsimp [a, b]
    norm_num
  apply cofinal_mem_Ioo_of_k_step_trig_coboundary 4 ({1, 17} : Finset ℕ)
    (9514 / 10000) (4475 / 10000) a b twoModeCoboundary3
  · exact fun u _ => abs_twoModeCoboundary3_le u
  · intro u hu havoid
    have htrig : trigCosSinSum ({1, 17} : Finset ℕ) a b u =
        -(7190 / 10000 : ℝ) * Real.cos (2 * Real.pi * u) -
          (2810 / 10000 : ℝ) * Real.cos (34 * Real.pi * u) := by
      unfold trigCosSinSum
      rw [Finset.sum_pair hne]
      simp only [a, b, ↓reduceIte]
      norm_num
      have h17 : 2 * Real.pi * 17 * u = 34 * Real.pi * u := by ring
      rw [h17]
      ring
    have hmin := two_mode_four_step_minorant_9514 hu havoid
    linarith
  · intro M
    have hgap : 0 < (9514 / 10000 : ℝ) - ρ := by linarith
    obtain ⟨N_min, hN_min⟩ := exists_nat_gt ((8950 / 10000 : ℝ) / ((9514 / 10000 : ℝ) - ρ))
    obtain ⟨N₀, hN₀, N, hN_ge, h1, h17⟩ := hweyl M N_min
    refine ⟨N₀, hN₀, N, ρ, hρ0, ?_, ?_⟩
    · rw [hamp, mul_one]
      have hN_gt : (8950 / 10000 : ℝ) / ((9514 / 10000 : ℝ) - ρ) < (N : ℝ) :=
        lt_of_lt_of_le hN_min (by exact_mod_cast hN_ge)
      have hmul := (div_lt_iff₀ hgap).mp hN_gt
      linarith
    · intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl
      · simpa using h1
      · push_cast; simpa using h17

/-- Conditional `Real.pi` instantiation of `cofinal_mem_Ioo_one_sixteenth_of_two_mode_9514`. -/
theorem pi_cofinal_mem_Ioo_one_sixteenth_of_two_mode_9514 {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 9514 / 10000)
    (hweyl : ∀ M N_min : ℕ, ∃ N₀ ≥ M, ∃ N ≥ N_min,
      ‖∑ n ∈ Finset.Ico N₀ (N₀ + N),
        Complex.exp (((2 * Real.pi * ((16 : ℝ) ^ n * Real.pi) : ℝ) : ℂ) * Complex.I)‖ ≤
          ρ * (N : ℝ) ∧
      ‖∑ n ∈ Finset.Ico N₀ (N₀ + N),
        Complex.exp (((2 * Real.pi * 17 * ((16 : ℝ) ^ n * Real.pi) : ℝ) : ℂ) * Complex.I)‖ ≤
          ρ * (N : ℝ)) :
    ∀ M : ℕ, ∃ n ≥ M,
      Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo (1 / 16 : ℝ) (15 / 16) :=
  cofinal_mem_Ioo_one_sixteenth_of_two_mode_9514 Real.pi hρ0 hρ hweyl

end PiDisjunctivity
