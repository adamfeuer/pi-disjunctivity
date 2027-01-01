/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import PiDisjunctivity.BBP.ThueMorseSubshift
public import PiDisjunctivity.Cylinders

import Mathlib.Tactic

/-!
# Arbitrary-depth supercritical Thue–Morse reduction and binary annular sufficiency

This module formalizes the all-depth supercritical Thue–Morse threshold hierarchy `δ_j`, its
Cantor survivor reduction `C^{(j)}`, the sharp permanent-avoidance converse `C^{(j + 1)} ⊆ K(δ_j)`,
and binary-to-hexadecimal annular visitation transfer, using only Mathlib and public
`PiDisjunctivity` modules:

1. **Supercritical threshold ladder (`supercritDelta`):**
   For `j ≥ 1`, `supercritDelta j = H(μ^{j-1}(0110101) 0^∞)` satisfies the strict monotone ladder
   `thueMorseHexConst < supercritDelta (j + 1) < supercritDelta j ≤ supercritDelta 1`
   and `supercritDelta 1 < 271 / 4352 < 1 / 16` with explicit quantitative gaps
   `≥ 14 / 16 ^ (6 * 2 ^ (j - 1) + 1)` and `supercritDelta j → thueMorseHexConst` as `j → ∞`
   (`supercritDelta_one`, `supercritDelta_two`, `supercritDelta_strict_chain`,
   `tendsto_supercritDelta_thueMorse`).
2. **Arbitrary fixed-depth alignment onto `C^{(j)}` (`supercritCantorSet`):**
   For every `j ≥ 1`, every irrational `x`, and every `δ < supercritDelta j`, eventual avoidance of
   `Set.Ioo δ (1 - δ)` by `Int.fract (16 ^ n * x)` forces an aligned onset `M ≥ N₀` such that:
   - `Int.fract (16 ^ N * x) ∈ supercritCantorSet j` for all `N ≥ M` with `N ≡ M [MOD 2 ^ j]`
     (`irrational_avoid_supercritDelta_mem_cantorSet`), and
   - when `0 ≤ x`, every aligned `2 ^ j`-hex-digit block starting at `M` takes only the two values
     `μ^j(0)` or `μ^j(1)` encoded in `{0, F}`
     (`irrational_avoid_supercritDelta_two_block_values`).
3. **Cylinder covering and vanishing Hausdorff dimension (`dimH_supercritCantorSet_le`,
   `tendsto_dimH_supercritCantorSet_zero`):**
   `supercritCantorSet j` is covered at every depth `k` by `2 ^ k` closed intervals of length
   `16 ^ (-(k * 2 ^ j))`, yielding `μH[1 / (4 * 2 ^ j)] (supercritCantorSet j) ≤ 1`,
   `dimH (supercritCantorSet j) ≤ ENNReal.ofReal (1 / (4 * 2 ^ j))`, and
   `dimH (supercritCantorSet j) → 0` as `j → ∞`.
4. **Sharp permanent-avoidance converse (`mem_cantorSet_succ_orbit_not_mem_Ioo_supercritDelta`):**
   For every `j ≥ 1`, every `y ∈ supercritCantorSet (j + 1)` permanently avoids
   `Set.Ioo (supercritDelta j) (1 - supercritDelta j)` at every hexadecimal shift `n : ℕ`.
5. **Binary annular sufficiency (`cofinal_mem_Ioo_one_sixteenth_of_binary_annular`):**
   Cofinal binary hits `Int.fract (2 ^ m * x) ∈ (4 * δ, 1 / 2 - δ / 2) ∪ (1 / 2 + δ / 2, 1 - 4 * δ)`
   (`0 < δ ≤ 1 / 16`) force cofinal hexadecimal hits `Int.fract (16 ^ n * x) ∈ (δ, 1 - δ)` without
   tracking `m mod 4`; at `δ = 1 / 16`, `(1 / 4, 15 / 32) ∪ (17 / 32, 3 / 4)` forces
   `(1 / 16, 15 / 16)`.

`V`, `H(Real.pi)`, supercritical `Real.pi` crossings, M4, and `PiHexadecimalDisjunctivity` remain
open.
-/

public section

namespace PiDisjunctivity

open MeasureTheory
open scoped ENNReal NNReal Topology

/-! ## Section 1: Core definitions for depth-`j` supercritical thresholds and Cantor sets -/

/-- The Thue–Morse doubling substitution `μ(0) = 01`, `μ(1) = 10` on infinite binary words. -/
@[expose] def supercritMu (w : ℕ → ℕ) : ℕ → ℕ :=
  fun i => if i % 2 = 0 then w (i / 2) else 1 - w (i / 2)

/-- The 7-bit forbidden-word seed `0110101` padded with zeros (`0110101 0^∞`). -/
@[expose] def supercritSeedWord : ℕ → ℕ
  | 1 => 1
  | 2 => 1
  | 4 => 1
  | 6 => 1
  | _ => 0

/-- The binary word `μ^{j - 1}(0110101) 0^∞` defining `δ_j` for `j ≥ 1`. -/
@[expose] def supercritDeltaWord (j : ℕ) : ℕ → ℕ :=
  fun i => if i < 7 * 2 ^ (j - 1) then (supercritMu^[j - 1] supercritSeedWord) i else 0

/-- The depth-`j` supercritical threshold `δ_j = H(μ^{j - 1}(0110101) 0^∞)` (`j ≥ 1`). -/
@[expose] noncomputable def supercritDelta (j : ℕ) : ℝ :=
  tmHexVal (supercritDeltaWord j)

/-- Integer base-`16 ^ (2 ^ j)` digit `H_{2^j}(μ^j(b))` for `b ∈ {0, 1}` (`α_j` and `β_j`). -/
@[expose] def supercritBlockDigit (j b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 ^ j),
    15 * (supercritMu^[j] (fun _ => b)) i * 16 ^ (2 ^ j - 1 - i)

/-- The depth-`j` two-block Cantor set `C^{(j)} ⊆ [0, 1]` in base `B_j = 16 ^ (2 ^ j)`. -/
@[expose] def supercritCantorSet (j : ℕ) : Set ℝ :=
  { y : ℝ | ∃ d : ℕ → ℕ,
      (∀ t : ℕ, d t = supercritBlockDigit j 0 ∨ d t = supercritBlockDigit j 1) ∧
      y = ∑' t : ℕ, (d t : ℝ) / ((16 : ℝ) ^ (2 ^ j)) ^ (t + 1) }

/-- The length-`2 ^ j` hexadecimal block encoding `μ^j(b)` (taking values in `{0, F}` for
binary inputs `b ∈ {0, 1}`). -/
@[expose] def supercritMuHexBlock (j b : ℕ) : Fin (2 ^ j) → Fin 16 :=
  fun r => ⟨(15 * (supercritMu^[j] (fun _ => b)) r.val) % 16, Nat.mod_lt _ (by decide)⟩

/-! ## Section 2: Binary-word, substitution, and hexadecimal valuation helpers -/

private def scShift (k : ℕ) (w : ℕ → ℕ) : ℕ → ℕ :=
  fun i => w (k + i)

private def scComp (w : ℕ → ℕ) : ℕ → ℕ :=
  fun i => 1 - w i

private def scIsBin (w : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, w i ≤ 1

private def scIsAperiodic (w : ℕ → ℕ) : Prop :=
  ¬ ∃ K P : ℕ, 0 < P ∧ ∀ i ≥ K, w (i + P) = w i

private noncomputable def scHexTerm (w : ℕ → ℕ) (i : ℕ) : ℝ :=
  (15 * (w i : ℝ)) / (16 : ℝ) ^ (i + 1)

private lemma tmHexVal_eq_tsum_scHexTerm (w : ℕ → ℕ) :
    tmHexVal w = ∑' i : ℕ, scHexTerm w i := rfl

private lemma scIsBin_shift {w : ℕ → ℕ} (hw : scIsBin w) (k : ℕ) :
    scIsBin (scShift k w) :=
  fun i => hw (k + i)

private lemma scIsBin_comp (w : ℕ → ℕ) : scIsBin (scComp w) := by
  intro i
  unfold scComp
  omega

private lemma scShift_comp (a b : ℕ) (w : ℕ → ℕ) :
    scShift b (scShift a w) = scShift (a + b) w := by
  funext i
  unfold scShift
  congr 1
  omega

private lemma supercritMu_two_mul (w : ℕ → ℕ) (i : ℕ) :
    supercritMu w (2 * i) = w i := by
  unfold supercritMu
  have hmod : (2 * i) % 2 = 0 := by omega
  have hdiv : (2 * i) / 2 = i := by omega
  simp [hmod, hdiv]

private lemma supercritMu_two_mul_add_one (w : ℕ → ℕ) (i : ℕ) :
    supercritMu w (2 * i + 1) = 1 - w i := by
  unfold supercritMu
  have hmod : (2 * i + 1) % 2 = 1 := by omega
  have hdiv : (2 * i + 1) / 2 = i := by omega
  simp [hmod, hdiv]

private lemma scIsBin_mu {w : ℕ → ℕ} (hw : scIsBin w) :
    scIsBin (supercritMu w) := by
  intro i
  unfold supercritMu
  have := hw (i / 2)
  split_ifs <;> omega

private lemma scIsBin_mu_iter {w : ℕ → ℕ} (hw : scIsBin w) :
    ∀ k : ℕ, scIsBin (supercritMu^[k] w)
  | 0 => hw
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact scIsBin_mu (scIsBin_mu_iter hw k)

private lemma scIsBin_seed : scIsBin supercritSeedWord := by
  intro i
  unfold supercritSeedWord
  split <;> decide

private lemma scIsBin_deltaWord (j : ℕ) : scIsBin (supercritDeltaWord j) := by
  intro i
  unfold supercritDeltaWord
  split_ifs
  · exact scIsBin_mu_iter scIsBin_seed (j - 1) i
  · decide

private lemma supercritMu_thueMorseBit :
    supercritMu thueMorseBit = thueMorseBit := by
  funext i
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · rw [supercritMu_two_mul, thueMorseBit_two_mul]
  · rw [supercritMu_two_mul_add_one, thueMorseBit_two_mul_add_one]

private lemma supercritMu_iter_thueMorseBit :
    ∀ k : ℕ, supercritMu^[k] thueMorseBit = thueMorseBit
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', supercritMu_iter_thueMorseBit k, supercritMu_thueMorseBit]

private lemma scComp_mu (w : ℕ → ℕ) :
    scComp (supercritMu w) = supercritMu (scComp w) := by
  funext i
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · simp [scComp, supercritMu_two_mul]
  · simp only [scComp, supercritMu_two_mul_add_one]

private lemma scComp_mu_iter :
    ∀ (k : ℕ) (w : ℕ → ℕ), scComp (supercritMu^[k] w) = supercritMu^[k] (scComp w)
  | 0, _ => rfl
  | k + 1, w => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', scComp_mu, scComp_mu_iter k w]

private lemma scShift_two_mul_mu (k : ℕ) (w : ℕ → ℕ) :
    scShift (2 * k) (supercritMu w) = supercritMu (scShift k w) := by
  funext i
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · unfold scShift
    rw [show 2 * k + 2 * m = 2 * (k + m) by omega, supercritMu_two_mul, supercritMu_two_mul]
  · unfold scShift
    rw [show 2 * k + (2 * m + 1) = 2 * (k + m) + 1 by omega,
      supercritMu_two_mul_add_one, supercritMu_two_mul_add_one]

private lemma scShift_pow_two_mu_iter :
    ∀ (k q : ℕ) (w : ℕ → ℕ),
      scShift (q * 2 ^ k) (supercritMu^[k] w) = supercritMu^[k] (scShift q w)
  | 0, q, w => by simp
  | k + 1, q, w => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show q * 2 ^ (k + 1) = 2 * (q * 2 ^ k) by ring,
      scShift_two_mul_mu, scShift_pow_two_mu_iter k q w]

private lemma supercritMu_iter_mul_pow :
    ∀ (k m : ℕ) (w : ℕ → ℕ), (supercritMu^[k] w) (m * 2 ^ k) = w m
  | 0, m, w => by simp
  | k + 1, m, w => by
    rw [Function.iterate_succ_apply', show m * 2 ^ (k + 1) = 2 * (m * 2 ^ k) by ring,
      supercritMu_two_mul, supercritMu_iter_mul_pow k m w]

private lemma supercritMu_iter_prefix_eq :
    ∀ (k m : ℕ) (u v : ℕ → ℕ), (∀ i < m, u i = v i) →
      ∀ i < m * 2 ^ k, (supercritMu^[k] u) i = (supercritMu^[k] v) i
  | 0, m, u, v, h, i, hi => h i (by simpa using hi)
  | k + 1, m, u, v, h, i, hi => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hprev := supercritMu_iter_prefix_eq k m u v h
    rcases Nat.even_or_odd' i with ⟨q, rfl | rfl⟩
    · rw [supercritMu_two_mul, supercritMu_two_mul]
      exact hprev q (by rw [pow_succ, ← Nat.mul_assoc] at hi; omega)
    · rw [supercritMu_two_mul_add_one, supercritMu_two_mul_add_one,
        hprev q (by rw [pow_succ, ← Nat.mul_assoc] at hi; omega)]

private lemma hasSum_fifteen_div_sixteen_pow :
    HasSum (fun i : ℕ => (15 : ℝ) / (16 : ℝ) ^ (i + 1)) 1 := by
  have hgeom := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (by norm_num : (1 : ℝ) / 16 < 1)
  have hmul := hgeom.mul_left ((15 : ℝ) / 16)
  have hfun : (fun n : ℕ => (15 : ℝ) / 16 * ((1 : ℝ) / 16) ^ n) =
      (fun i : ℕ => (15 : ℝ) / (16 : ℝ) ^ (i + 1)) := by
    funext i
    rw [one_div_pow, pow_succ]
    ring
  have hval : (15 : ℝ) / 16 * (1 - (1 : ℝ) / 16)⁻¹ = 1 := by norm_num
  rwa [hfun, hval] at hmul

private lemma summable_fifteen_div_sixteen_pow :
    Summable (fun i : ℕ => (15 : ℝ) / (16 : ℝ) ^ (i + 1)) :=
  hasSum_fifteen_div_sixteen_pow.summable

private lemma tsum_fifteen_div_sixteen_pow :
    (∑' i : ℕ, (15 : ℝ) / (16 : ℝ) ^ (i + 1)) = 1 :=
  hasSum_fifteen_div_sixteen_pow.tsum_eq

private lemma scHexTerm_nonneg (w : ℕ → ℕ) (i : ℕ) : 0 ≤ scHexTerm w i := by
  unfold scHexTerm
  positivity

private lemma scHexTerm_le {w : ℕ → ℕ} (hw : scIsBin w) (i : ℕ) :
    scHexTerm w i ≤ (15 : ℝ) / (16 : ℝ) ^ (i + 1) := by
  unfold scHexTerm
  have hwi : (w i : ℝ) ≤ 1 := by exact_mod_cast hw i
  have hden : (0 : ℝ) < (16 : ℝ) ^ (i + 1) := by positivity
  apply div_le_div_of_nonneg_right _ hden.le
  linarith

private lemma summable_scHexTerm {w : ℕ → ℕ} (hw : scIsBin w) :
    Summable (scHexTerm w) :=
  Summable.of_nonneg_of_le (scHexTerm_nonneg w) (scHexTerm_le hw)
    summable_fifteen_div_sixteen_pow

private lemma sc_tmHexVal_nonneg (w : ℕ → ℕ) : 0 ≤ tmHexVal w :=
  tsum_nonneg (scHexTerm_nonneg w)

private lemma sc_tmHexVal_le_one {w : ℕ → ℕ} (hw : scIsBin w) : tmHexVal w ≤ 1 := by
  rw [tmHexVal_eq_tsum_scHexTerm, ← tsum_fifteen_div_sixteen_pow]
  exact (summable_scHexTerm hw).tsum_le_tsum (scHexTerm_le hw)
    summable_fifteen_div_sixteen_pow

private lemma sc_tmHexVal_comp {w : ℕ → ℕ} (hw : scIsBin w) :
    tmHexVal (scComp w) = 1 - tmHexVal w := by
  have hpoint : ∀ i : ℕ,
      scHexTerm w i + scHexTerm (scComp w) i = (15 : ℝ) / (16 : ℝ) ^ (i + 1) := by
    intro i
    have hwi := hw i
    have hcast : ((1 - w i : ℕ) : ℝ) = 1 - (w i : ℝ) := by
      rcases (show w i = 0 ∨ w i = 1 by omega) with h0 | h1
      · simp [h0]
      · simp [h1]
    unfold scHexTerm scComp
    rw [hcast]
    ring
  have hsum : (∑' i : ℕ, scHexTerm w i) + (∑' i : ℕ, scHexTerm (scComp w) i) = 1 := by
    rw [← (summable_scHexTerm hw).tsum_add (summable_scHexTerm (scIsBin_comp w))]
    simp_rw [hpoint]
    exact tsum_fifteen_div_sixteen_pow
  rw [tmHexVal_eq_tsum_scHexTerm, tmHexVal_eq_tsum_scHexTerm]
  linarith

private lemma sc_tmHexVal_split {w : ℕ → ℕ} (hw : scIsBin w) (m : ℕ) :
    tmHexVal w = (∑ i ∈ Finset.range m, scHexTerm w i) +
      tmHexVal (scShift m w) / (16 : ℝ) ^ m := by
  rw [tmHexVal_eq_tsum_scHexTerm, ← (summable_scHexTerm hw).sum_add_tsum_nat_add m]
  congr 1
  have hterm : (fun i : ℕ => scHexTerm w (i + m)) =
      (fun i : ℕ => scHexTerm (scShift m w) i / (16 : ℝ) ^ m) := by
    funext i
    unfold scHexTerm scShift
    rw [Nat.add_comm i m, Nat.add_assoc, pow_add]
    ring
  rw [hterm, tsum_div_const, ← tmHexVal_eq_tsum_scHexTerm]

private lemma sc_tmHexVal_eq_sum_of_zero_after {w : ℕ → ℕ} (hw : scIsBin w) (m : ℕ)
    (hzero : ∀ i ≥ m, w i = 0) :
    tmHexVal w = ∑ i ∈ Finset.range m, scHexTerm w i := by
  rw [sc_tmHexVal_split hw m]
  have htail : tmHexVal (scShift m w) = 0 := by
    rw [tmHexVal_eq_tsum_scHexTerm]
    convert tsum_zero with i
    unfold scHexTerm scShift
    rw [hzero (m + i) (Nat.le_add_right m i)]
    simp
  rw [htail, zero_div, add_zero]

private lemma sc_tmHexVal_gap_of_prefix_lt {u v : ℕ → ℕ} (hu : scIsBin u) (hv : scIsBin v)
    (m : ℕ) (hpre : ∀ i < m, u i = v i) (hu0 : u m = 0) (hv1 : v m = 1) :
    14 / (16 : ℝ) ^ (m + 1) ≤ tmHexVal v - tmHexVal u := by
  rw [sc_tmHexVal_split hu (m + 1), sc_tmHexVal_split hv (m + 1),
    Finset.sum_range_succ, Finset.sum_range_succ]
  have hsum_eq : (∑ i ∈ Finset.range m, scHexTerm u i) =
      ∑ i ∈ Finset.range m, scHexTerm v i := by
    apply Finset.sum_congr rfl
    intro i hi
    unfold scHexTerm
    rw [hpre i (Finset.mem_range.mp hi)]
  rw [hsum_eq]
  have htu : scHexTerm u m = 0 := by simp [scHexTerm, hu0]
  have htv : scHexTerm v m = (15 : ℝ) / (16 : ℝ) ^ (m + 1) := by simp [scHexTerm, hv1]
  have htail_u : tmHexVal (scShift (m + 1) u) / (16 : ℝ) ^ (m + 1) ≤
      1 / (16 : ℝ) ^ (m + 1) :=
    div_le_div_of_nonneg_right (sc_tmHexVal_le_one (scIsBin_shift hu (m + 1))) (by positivity)
  have htail_v : 0 ≤ tmHexVal (scShift (m + 1) v) / (16 : ℝ) ^ (m + 1) :=
    div_nonneg (sc_tmHexVal_nonneg _) (by positivity)
  have hdiff : (15 : ℝ) / (16 : ℝ) ^ (m + 1) - 1 / (16 : ℝ) ^ (m + 1) =
      14 / (16 : ℝ) ^ (m + 1) := by ring
  linarith

private lemma sc_abs_tmHexVal_sub_le_of_prefix_eq {u v : ℕ → ℕ}
    (hu : scIsBin u) (hv : scIsBin v) (m : ℕ) (hpre : ∀ i < m, u i = v i) :
    |tmHexVal u - tmHexVal v| ≤ 1 / (16 : ℝ) ^ m := by
  rw [sc_tmHexVal_split hu m, sc_tmHexVal_split hv m]
  have hsum_eq : (∑ i ∈ Finset.range m, scHexTerm u i) =
      ∑ i ∈ Finset.range m, scHexTerm v i := by
    apply Finset.sum_congr rfl
    intro i hi
    unfold scHexTerm
    rw [hpre i (Finset.mem_range.mp hi)]
  rw [hsum_eq]
  have hu_nn : 0 ≤ tmHexVal (scShift m u) / (16 : ℝ) ^ m :=
    div_nonneg (sc_tmHexVal_nonneg _) (by positivity)
  have hu_le : tmHexVal (scShift m u) / (16 : ℝ) ^ m ≤ 1 / (16 : ℝ) ^ m :=
    div_le_div_of_nonneg_right (sc_tmHexVal_le_one (scIsBin_shift hu m)) (by positivity)
  have hv_nn : 0 ≤ tmHexVal (scShift m v) / (16 : ℝ) ^ m :=
    div_nonneg (sc_tmHexVal_nonneg _) (by positivity)
  have hv_le : tmHexVal (scShift m v) / (16 : ℝ) ^ m ≤ 1 / (16 : ℝ) ^ m :=
    div_le_div_of_nonneg_right (sc_tmHexVal_le_one (scIsBin_shift hv m)) (by positivity)
  rw [abs_le]
  constructor <;> linarith

private lemma sc_tmHexVal_gt_prefix_of_exists_one {w : ℕ → ℕ} (hw : scIsBin w) (L : ℕ)
    (h1 : ∃ r ≥ L, w r = 1) :
    (∑ i ∈ Finset.range L, scHexTerm w i) < tmHexVal w := by
  rw [sc_tmHexVal_split hw L]
  obtain ⟨r, hrL, hwr⟩ := h1
  have hpos_term : 0 < scHexTerm (scShift L w) (r - L) := by
    unfold scHexTerm scShift
    rw [show L + (r - L) = r by omega, hwr]
    positivity
  have hpos_val : 0 < tmHexVal (scShift L w) := by
    rw [tmHexVal_eq_tsum_scHexTerm]
    exact lt_of_lt_of_le hpos_term
      ((summable_scHexTerm (scIsBin_shift hw L)).le_tsum (r - L)
        (fun i _ => scHexTerm_nonneg _ i))
  have hpos_div : 0 < tmHexVal (scShift L w) / (16 : ℝ) ^ L :=
    div_pos hpos_val (by positivity)
  linarith

private lemma sc_tmHexVal_lt_inv_sixteen_of_zero_exists_zero {w : ℕ → ℕ} (hw : scIsBin w)
    (h0 : w 0 = 0) (hz : ∃ r ≥ 1, w r = 0) :
    tmHexVal w < 1 / 16 := by
  rw [sc_tmHexVal_split hw 1, Finset.sum_range_one]
  have ht0 : scHexTerm w 0 = 0 := by simp [scHexTerm, h0]
  rw [ht0, zero_add, pow_one]
  obtain ⟨r, hr1, hwr⟩ := hz
  have hlt1 : tmHexVal (scShift 1 w) < 1 := by
    have hsplit1 := (summable_scHexTerm (scIsBin_shift hw 1)).sum_add_tsum_nat_add r
    have hsplit2 := summable_fifteen_div_sixteen_pow.sum_add_tsum_nat_add r
    rw [tmHexVal_eq_tsum_scHexTerm, ← tsum_fifteen_div_sixteen_pow, ← hsplit1, ← hsplit2]
    have htail : (∑' i : ℕ, scHexTerm (scShift 1 w) (i + r)) ≤
        ∑' i : ℕ, (15 : ℝ) / (16 : ℝ) ^ (i + r + 1) :=
      ((summable_scHexTerm (scIsBin_shift hw 1)).comp_injective
        (add_left_injective r)).tsum_le_tsum
        (fun i => scHexTerm_le (scIsBin_shift hw 1) (i + r))
        (summable_fifteen_div_sixteen_pow.comp_injective (add_left_injective r))
    have hhead : (∑ i ∈ Finset.range r, scHexTerm (scShift 1 w) i) <
        ∑ i ∈ Finset.range r, (15 : ℝ) / (16 : ℝ) ^ (i + 1) := by
      have hmem : r - 1 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
      refine Finset.sum_lt_sum (fun i _ => scHexTerm_le (scIsBin_shift hw 1) i) ⟨r - 1, hmem, ?_⟩
      unfold scHexTerm scShift
      rw [show 1 + (r - 1) = r by omega, hwr]
      simp only [Nat.cast_zero, mul_zero, zero_div]
      positivity
    linarith
  linarith

/-! ## Section 3: Exact evaluations and strict supercritical threshold ladder -/

/-- Exact rational value `δ_1 = H(0110101 0^∞) = 16715535 / 268435456`. -/
theorem supercritDelta_one :
    supercritDelta 1 = 16715535 / 268435456 := by
  unfold supercritDelta
  rw [sc_tmHexVal_eq_sum_of_zero_after (scIsBin_deltaWord 1) 7]
  · simp [Finset.sum_range_succ, scHexTerm, supercritDeltaWord, supercritSeedWord]
    norm_num
  · intro i hi
    unfold supercritDeltaWord
    have hnot : ¬ i < 7 * 2 ^ (1 - 1) := by omega
    simp only [hnot, ↓reduceIte]

/-- Exact rational value `δ_2 = H(μ(0110101) 0^∞) = 280439906304255 / 4503599627370496`. -/
theorem supercritDelta_two :
    supercritDelta 2 = 280439906304255 / 4503599627370496 := by
  unfold supercritDelta
  rw [sc_tmHexVal_eq_sum_of_zero_after (scIsBin_deltaWord 2) 14]
  · simp [Finset.sum_range_succ, scHexTerm, supercritDeltaWord, supercritMu, supercritSeedWord]
    norm_num
  · intro i hi
    unfold supercritDeltaWord
    have hnot : ¬ i < 7 * 2 ^ (2 - 1) := by omega
    simp only [hnot, ↓reduceIte]

/-- Concrete depth-1 digits `α_1 = 15`, `β_1 = 240`. -/
theorem supercritBlockDigit_one :
    supercritBlockDigit 1 0 = 15 ∧ supercritBlockDigit 1 1 = 240 := by
  constructor <;> decide

/-- Concrete depth-2 digits `α_2 = 4080` (`0FF0`), `β_2 = 61455` (`F00F`). -/
theorem supercritBlockDigit_two :
    supercritBlockDigit 2 0 = 4080 ∧ supercritBlockDigit 2 1 = 61455 := by
  constructor <;> decide

/-- Exact complement symmetry `α_j + β_j = 16 ^ (2 ^ j) - 1`. -/
theorem supercritBlockDigit_add_symm (j : ℕ) :
    supercritBlockDigit j 0 + supercritBlockDigit j 1 = 16 ^ (2 ^ j) - 1 := by
  unfold supercritBlockDigit
  rw [← Finset.sum_add_distrib]
  have hcomp : supercritMu^[j] (fun _ => 1) = scComp (supercritMu^[j] (fun _ => 0)) := by
    rw [scComp_mu_iter]
    rfl
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, 15 * 16 ^ (n - 1 - i) = 16 ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hpre : ∑ i ∈ Finset.range n, 15 * 16 ^ (n + 1 - 1 - i) =
          16 * ∑ i ∈ Finset.range n, 15 * 16 ^ (n - 1 - i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i < n := Finset.mem_range.mp hi
        have hexp : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hpre, ih]
      have hpos : 1 ≤ 16 ^ n := Nat.one_le_pow n 16 (by decide)
      have hsub : n + 1 - 1 - n = 0 := by omega
      rw [hsub, pow_zero, mul_one, pow_succ]
      omega
  rw [← hsum (2 ^ j)]
  apply Finset.sum_congr rfl
  intro i _
  have hbin : (supercritMu^[j] (fun _ => 0)) i ≤ 1 :=
    scIsBin_mu_iter (fun _ => by decide) j i
  rw [hcomp]
  unfold scComp
  rcases (show (supercritMu^[j] (fun _ => 0)) i = 0 ∨
      (supercritMu^[j] (fun _ => 0)) i = 1 by omega) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Quantitative lower gap `δ_j - τ_TM ≥ 14 / 16 ^ (6 * 2 ^ (j - 1) + 1)` for all `j ≥ 1`. -/
theorem supercritDelta_sub_thueMorse_ge (j : ℕ) (_hj : 1 ≤ j) :
    14 / (16 : ℝ) ^ (6 * 2 ^ (j - 1) + 1) ≤ supercritDelta j - thueMorseHexConst := by
  let k : ℕ := j - 1
  have hpre6 : ∀ i < 6, thueMorseBit i = supercritSeedWord i := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hpre : ∀ i < 6 * 2 ^ k, thueMorseBit i = supercritDeltaWord j i := by
    intro i hi
    have hi7 : i < 7 * 2 ^ k := by
      have : 0 < 2 ^ k := by positivity
      omega
    unfold supercritDeltaWord
    have hi7' : i < 7 * 2 ^ (j - 1) := hi7
    simp only [hi7', ↓reduceIte]
    rw [← supercritMu_iter_thueMorseBit k]
    exact supercritMu_iter_prefix_eq k 6 thueMorseBit supercritSeedWord hpre6 i hi
  have htm6 : thueMorseBit (6 * 2 ^ k) = 0 := by
    rw [← supercritMu_iter_thueMorseBit k, supercritMu_iter_mul_pow]
    decide
  have hd6 : supercritDeltaWord j (6 * 2 ^ k) = 1 := by
    unfold supercritDeltaWord
    have hi7 : 6 * 2 ^ k < 7 * 2 ^ (j - 1) := by
      have : 0 < 2 ^ (j - 1) := by positivity
      change 6 * 2 ^ (j - 1) < 7 * 2 ^ (j - 1)
      omega
    simp only [hi7, ↓reduceIte]
    change (supercritMu^[k] supercritSeedWord) (6 * 2 ^ k) = 1
    rw [supercritMu_iter_mul_pow]
    decide
  simpa only [supercritDelta, tmHexVal_thueMorseBit] using
    sc_tmHexVal_gap_of_prefix_lt thueMorseBit_le_one (scIsBin_deltaWord j)
      (6 * 2 ^ k) hpre htm6 hd6

/-- Quantitative step gap `δ_j - δ_{j + 1} ≥ 14 / 16 ^ (6 * 2 ^ (j - 1) + 1)` for all `j ≥ 1`. -/
theorem supercritDelta_sub_succ_ge (j : ℕ) (hj : 1 ≤ j) :
    14 / (16 : ℝ) ^ (6 * 2 ^ (j - 1) + 1) ≤ supercritDelta j - supercritDelta (j + 1) := by
  let k : ℕ := j - 1
  have hpre6 : ∀ i < 6, supercritMu supercritSeedWord i = supercritSeedWord i := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hk1 : (j + 1) - 1 = k + 1 := by dsimp [k]; omega
  have hpre : ∀ i < 6 * 2 ^ k, supercritDeltaWord (j + 1) i = supercritDeltaWord j i := by
    intro i hi
    have hi7 : i < 7 * 2 ^ k := by
      have : 0 < 2 ^ k := by positivity
      omega
    have hi7' : i < 7 * 2 ^ (k + 1) := by
      rw [pow_succ]
      omega
    unfold supercritDeltaWord
    have hi7_j : i < 7 * 2 ^ (j - 1) := hi7
    rw [hk1]
    simp only [hi7', hi7_j, ↓reduceIte, Function.iterate_succ_apply]
    exact supercritMu_iter_prefix_eq k 6 (supercritMu supercritSeedWord)
      supercritSeedWord hpre6 i hi
  have hd1_6 : supercritDeltaWord (j + 1) (6 * 2 ^ k) = 0 := by
    unfold supercritDeltaWord
    have hi7' : 6 * 2 ^ k < 7 * 2 ^ (k + 1) := by
      have : 0 < 2 ^ k := by positivity
      rw [pow_succ]
      omega
    rw [hk1]
    simp only [hi7', ↓reduceIte, Function.iterate_succ_apply, supercritMu_iter_mul_pow]
    decide
  have hd_6 : supercritDeltaWord j (6 * 2 ^ k) = 1 := by
    unfold supercritDeltaWord
    have hi7 : 6 * 2 ^ k < 7 * 2 ^ (j - 1) := by
      have : 0 < 2 ^ (j - 1) := by positivity
      change 6 * 2 ^ (j - 1) < 7 * 2 ^ (j - 1)
      omega
    simp only [hi7, ↓reduceIte]
    change (supercritMu^[k] supercritSeedWord) (6 * 2 ^ k) = 1
    rw [supercritMu_iter_mul_pow]
    decide
  exact sc_tmHexVal_gap_of_prefix_lt (scIsBin_deltaWord (j + 1)) (scIsBin_deltaWord j)
    (6 * 2 ^ k) hpre hd1_6 hd_6

/-- Strict monotone descending supercritical chain for every `j ≥ 1`. -/
theorem supercritDelta_strict_chain (j : ℕ) (hj : 1 ≤ j) :
    thueMorseHexConst < supercritDelta (j + 1) ∧
      supercritDelta (j + 1) < supercritDelta j ∧
      supercritDelta j ≤ supercritDelta 1 ∧
      supercritDelta 1 < 271 / 4352 ∧
      (271 : ℝ) / 4352 < 1 / 16 := by
  have hlt1 : thueMorseHexConst < supercritDelta (j + 1) := by
    have hgap := supercritDelta_sub_thueMorse_ge (j + 1) (by omega)
    have hpos : (0 : ℝ) < 14 / (16 : ℝ) ^ (6 * 2 ^ ((j + 1) - 1) + 1) := by positivity
    linarith
  have hlt2 : supercritDelta (j + 1) < supercritDelta j := by
    have hgap := supercritDelta_sub_succ_ge j hj
    have hpos : (0 : ℝ) < 14 / (16 : ℝ) ^ (6 * 2 ^ (j - 1) + 1) := by positivity
    linarith
  have hle1_all : ∀ m : ℕ, supercritDelta (1 + m) ≤ supercritDelta 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := supercritDelta_sub_succ_ge (1 + m) (by omega)
      have hpos : (0 : ℝ) < 14 / (16 : ℝ) ^ (6 * 2 ^ (1 + m - 1) + 1) := by positivity
      rw [show 1 + (m + 1) = (1 + m) + 1 by omega]
      linarith
  have hle1 : supercritDelta j ≤ supercritDelta 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact hle1_all m
  have hd1_lt : supercritDelta 1 < 271 / 4352 := by
    rw [supercritDelta_one]
    norm_num
  exact ⟨hlt1, hlt2, hle1, hd1_lt, by norm_num⟩

/-- Monotonicity: `supercritDelta j₂ ≤ supercritDelta j₁` whenever `1 ≤ j₁ ≤ j₂`. -/
theorem supercritDelta_antitone {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hle : j₁ ≤ j₂) :
    supercritDelta j₂ ≤ supercritDelta j₁ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := (supercritDelta_strict_chain (j₁ + m) (by omega)).2.1
    rw [show j₁ + (m + 1) = (j₁ + m) + 1 by omega]
    linarith [ih (by omega)]

/-- The supercritical thresholds converge down to `thueMorseHexConst` as `j → ∞`. -/
theorem tendsto_supercritDelta_thueMorse :
    Filter.Tendsto supercritDelta Filter.atTop (nhds thueMorseHexConst) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (1 / ε) (by norm_num : (1 : ℝ) < 16)
  refine ⟨M + 1, fun j hj => ?_⟩
  rw [Real.dist_eq]
  let k : ℕ := j - 1
  have hpre6 : ∀ i < 6, supercritSeedWord i = thueMorseBit i := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hpre : ∀ i < 6 * 2 ^ k, supercritDeltaWord j i = thueMorseBit i := by
    intro i hi
    have hi7 : i < 7 * 2 ^ k := by
      have : 0 < 2 ^ k := by positivity
      omega
    unfold supercritDeltaWord
    have hi7' : i < 7 * 2 ^ (j - 1) := hi7
    simp only [hi7', ↓reduceIte]
    rw [← supercritMu_iter_thueMorseBit k]
    exact supercritMu_iter_prefix_eq k 6 supercritSeedWord thueMorseBit hpre6 i hi
  have hclose : |supercritDelta j - thueMorseHexConst| ≤ 1 / (16 : ℝ) ^ (6 * 2 ^ k) := by
    simpa only [supercritDelta, tmHexVal_thueMorseBit] using
      sc_abs_tmHexVal_sub_le_of_prefix_eq (scIsBin_deltaWord j) thueMorseBit_le_one (6 * 2 ^ k) hpre
  have hM_le : M ≤ 6 * 2 ^ k := by
    have hk : M ≤ k := by dsimp [k]; omega
    have h2 : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    omega
  have hpow_le : (16 : ℝ) ^ M ≤ (16 : ℝ) ^ (6 * 2 ^ k) :=
    pow_le_pow_right₀ (by norm_num) hM_le
  have hinv_le : 1 / (16 : ℝ) ^ (6 * 2 ^ k) ≤ 1 / (16 : ℝ) ^ M :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_le
  have hinv_lt : 1 / (16 : ℝ) ^ M < ε := by
    have h1 : 1 < ε * (16 : ℝ) ^ M := by
      have := (div_lt_iff₀ hε).mp hM
      linarith
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  exact lt_of_le_of_lt (le_trans hclose hinv_le) hinv_lt

/-! ## Section 4: Forbidden-word hierarchy and finite-automaton doublet-parity lock -/

private def scForbiddenF1 : ℕ → ℕ
  | 1 | 2 | 3 => 1
  | _ => 0

private def scForbiddenF2 : ℕ → ℕ
  | 1 | 2 | 4 | 5 => 1
  | _ => 0

private lemma scIsBin_F1 : scIsBin scForbiddenF1 := by
  intro i; unfold scForbiddenF1; split <;> decide

private lemma scIsBin_F2 : scIsBin scForbiddenF2 := by
  intro i; unfold scForbiddenF2; split <;> decide

private def MatchesPrefix (w target : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ i < L, w i = target i

private def AvoidsPosMuLevel (l : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ k : ℕ,
    ¬ MatchesPrefix (scShift k w) (supercritMu^[l] scForbiddenF1) (4 * 2 ^ l) ∧
    ¬ MatchesPrefix (scShift k w) (supercritMu^[l] scForbiddenF2) (6 * 2 ^ l) ∧
    ¬ MatchesPrefix (scShift k w) (supercritMu^[l] supercritSeedWord) (7 * 2 ^ l)

private def AvoidsMuLevel (l : ℕ) (w : ℕ → ℕ) : Prop :=
  AvoidsPosMuLevel l w ∧ AvoidsPosMuLevel l (scComp w)

private lemma avoidsMuLevel_comp {l : ℕ} {w : ℕ → ℕ} (hw : scIsBin w)
    (h : AvoidsMuLevel l w) : AvoidsMuLevel l (scComp w) := by
  refine ⟨h.2, ?_⟩
  have hcc : scComp (scComp w) = w := by
    funext i
    have := hw i
    unfold scComp
    omega
  rw [hcc]
  exact h.1

private lemma avoidsPos0_no0111 {w : ℕ → ℕ} (hw : scIsBin w) (h : AvoidsPosMuLevel 0 w)
    (q : ℕ) (h0 : w q = 0) (h1 : w (q + 1) = 1) (h2 : w (q + 2) = 1) : w (q + 3) = 0 := by
  by_contra hne
  have h3 : w (q + 3) = 1 := by have := hw (q + 3); omega
  apply (h q).1
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · simpa [scShift, scForbiddenF1] using h0
  · simpa [scShift, scForbiddenF1] using h1
  · simpa [scShift, scForbiddenF1] using h2
  · simpa [scShift, scForbiddenF1] using h3

private lemma avoidsPos0_doublet_cont {w : ℕ → ℕ} (hw : scIsBin w) (h : AvoidsPosMuLevel 0 w)
    (q : ℕ) (h0 : w q = 0) (h1 : w (q + 1) = 1) (h2 : w (q + 2) = 1)
    (h3 : w (q + 3) = 0) (h4 : w (q + 4) = 1) : w (q + 5) = 0 ∧ w (q + 6) = 0 := by
  have h5 : w (q + 5) = 0 := by
    by_contra hne
    have hw5 : w (q + 5) = 1 := by have := hw (q + 5); omega
    apply (h q).2.1
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [scShift, scForbiddenF2] using h0
    · simpa [scShift, scForbiddenF2] using h1
    · simpa [scShift, scForbiddenF2] using h2
    · simpa [scShift, scForbiddenF2] using h3
    · simpa [scShift, scForbiddenF2] using h4
    · simpa [scShift, scForbiddenF2] using hw5
  have h6 : w (q + 6) = 0 := by
    by_contra hne
    have hw6 : w (q + 6) = 1 := by have := hw (q + 6); omega
    apply (h q).2.2
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [scShift, supercritSeedWord] using h0
    · simpa [scShift, supercritSeedWord] using h1
    · simpa [scShift, supercritSeedWord] using h2
    · simpa [scShift, supercritSeedWord] using h3
    · simpa [scShift, supercritSeedWord] using h4
    · simpa [scShift, supercritSeedWord] using h5
    · simpa [scShift, supercritSeedWord] using hw6
  exact ⟨h5, h6⟩

private lemma sc_no_triple_after_transition {w : ℕ → ℕ} (hw : scIsBin w)
    (h0 : AvoidsMuLevel 0 w) (t₀ : ℕ) (htrans : w (t₀ + 1) ≠ w t₀) :
    ∀ d : ℕ, ¬ (w (t₀ + 1 + d) = w (t₀ + 1 + d + 1) ∧
      w (t₀ + 1 + d + 1) = w (t₀ + 1 + d + 2)) := by
  have hno0111 : ∀ q : ℕ, w q = 0 → w (q + 1) = 1 → w (q + 2) = 1 → w (q + 3) = 0 :=
    avoidsPos0_no0111 hw h0.1
  have hno1000 : ∀ q : ℕ, w q = 1 → w (q + 1) = 0 → w (q + 2) = 0 → w (q + 3) = 1 := by
    intro q ha hb hc
    have h3 := avoidsPos0_no0111 (scIsBin_comp w) h0.2 q
      (by simp [scComp, ha]) (by simp [scComp, hb]) (by simp [scComp, hc])
    unfold scComp at h3
    have := hw (q + 3)
    omega
  intro d
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    rintro ⟨heq1, heq2⟩
    have hwt0 := hw t₀
    have hwt1 := hw (t₀ + 1)
    rcases (show w t₀ = 0 ∨ w t₀ = 1 by omega) with ha | hb
    · have hw1 : w (t₀ + 1) = 1 := by omega
      have h3 := hno0111 t₀ ha hw1 (by rw [← heq1]; exact hw1)
      rw [show t₀ + 3 = t₀ + 1 + 2 by omega] at h3
      omega
    · have hw0 : w (t₀ + 1) = 0 := by omega
      have h3 := hno1000 t₀ hb hw0 (by rw [← heq1]; exact hw0)
      rw [show t₀ + 3 = t₀ + 1 + 2 by omega] at h3
      omega
  | succ d ih =>
    rintro ⟨heq1, heq2⟩
    let q : ℕ := t₀ + 1 + d
    have hprev_ne : w q ≠ w (q + 1) := by
      intro hsame
      exact ih ⟨hsame, by simpa [q, Nat.add_assoc] using heq1⟩
    have hwq := hw q
    have hwq1 := hw (q + 1)
    have hq1_eq : w (q + 1) = w (q + 2) := by
      simpa [q, show t₀ + 1 + (d + 1) = t₀ + 1 + d + 1 by omega,
        show t₀ + 1 + d + 1 + 1 = t₀ + 1 + d + 2 by omega] using heq1
    have hq2_eq : w (q + 2) = w (q + 3) := by
      simpa [q, show t₀ + 1 + (d + 1) + 1 = t₀ + 1 + d + 2 by omega,
        show t₀ + 1 + (d + 1) + 2 = t₀ + 1 + d + 3 by omega] using heq2
    rcases (show w q = 0 ∨ w q = 1 by omega) with ha | hb
    · have hw1 : w (q + 1) = 1 := by omega
      have h3 := hno0111 q ha hw1 (by rw [← hq1_eq]; exact hw1)
      omega
    · have hw0 : w (q + 1) = 0 := by omega
      have h3 := hno1000 q hb hw0 (by rw [← hq1_eq]; exact hw0)
      omega

private lemma sc_doublet_step_dichotomy {w : ℕ → ℕ} (hw : scIsBin w)
    (h0 : AvoidsMuLevel 0 w) (t₀ : ℕ) (htrans : w (t₀ + 1) ≠ w t₀)
    (p : ℕ) (hp : t₀ + 1 ≤ p) (hdoub : w p = w (p + 1)) :
    w (p + 1) ≠ w (p + 2) ∧
      (w (p + 2) = w (p + 3) ∨
        (w (p + 3) ≠ w (p + 4) ∧ w (p + 4) = w (p + 5))) := by
  have hnot3 : ¬ (w p = w (p + 1) ∧ w (p + 1) = w (p + 2)) := by
    have hp_eq : p = t₀ + 1 + (p - (t₀ + 1)) := by omega
    have h := sc_no_triple_after_transition hw h0 t₀ htrans (p - (t₀ + 1))
    rwa [← hp_eq] at h
  have hne12 : w (p + 1) ≠ w (p + 2) := fun h => hnot3 ⟨hdoub, h⟩
  have hprev_ne : w (p - 1) ≠ w p := by
    rcases eq_or_lt_of_le hp with hpeq | hplt
    · rw [← hpeq]; exact htrans.symm
    · intro hsame
      have hpred : p - 1 = t₀ + 1 + (p - 1 - (t₀ + 1)) := by omega
      have h := sc_no_triple_after_transition hw h0 t₀ htrans (p - 1 - (t₀ + 1))
      rw [← hpred] at h
      exact h ⟨by simpa [show p - 1 + 1 = p by omega] using hsame,
        by simpa [show p - 1 + 1 = p by omega, show p - 1 + 2 = p + 1 by omega] using hdoub⟩
  refine ⟨hne12, ?_⟩
  by_cases h23 : w (p + 2) = w (p + 3)
  · exact Or.inl h23
  · right
    have hwp := hw p
    have hwp_prev := hw (p - 1)
    have hwp2 := hw (p + 2)
    have hwp3 := hw (p + 3)
    have idx1 : p - 1 + 1 = p := by omega
    have idx2 : p - 1 + 2 = p + 1 := by omega
    have idx3 : p - 1 + 3 = p + 2 := by omega
    have idx4 : p - 1 + 4 = p + 3 := by omega
    have idx5 : p - 1 + 5 = p + 4 := by omega
    have idx6 : p - 1 + 6 = p + 5 := by omega
    rcases (show w p = 1 ∨ w p = 0 by omega) with hp_one | hp_zero
    · obtain ⟨h5, h6⟩ := avoidsPos0_doublet_cont hw h0.1 (p - 1)
        (by omega) (by rw [idx1]; exact hp_one) (by rw [idx2]; omega)
        (by rw [idx3]; omega) (by rw [idx4]; omega)
      rw [idx5] at h5
      rw [idx6] at h6
      exact ⟨by omega, by omega⟩
    · obtain ⟨h5, h6⟩ := avoidsPos0_doublet_cont (scIsBin_comp w) h0.2 (p - 1)
        (by unfold scComp; omega)
        (by unfold scComp; rw [idx1, hp_zero])
        (by unfold scComp; rw [idx2]; omega)
        (by unfold scComp; rw [idx3]; omega)
        (by unfold scComp; rw [idx4]; omega)
      unfold scComp at h5 h6
      rw [idx5] at h5
      rw [idx6] at h6
      have hwp4 := hw (p + 4)
      have hwp5 := hw (p + 5)
      exact ⟨by omega, by omega⟩

private lemma sc_aligned_pairs_opposite_after_doublet {w : ℕ → ℕ} (hw : scIsBin w)
    (h0 : AvoidsMuLevel 0 w) (t₀ : ℕ) (htrans : w (t₀ + 1) ≠ w t₀) :
    ∀ q p : ℕ, t₀ + 1 ≤ p → w p = w (p + 1) →
      w (p + 1 + 2 * q) ≠ w (p + 1 + 2 * q + 1) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro p hp hdoub
    obtain ⟨hne12, hstep⟩ := sc_doublet_step_dichotomy hw h0 t₀ htrans p hp hdoub
    rcases q with _ | q₁
    · simpa using hne12
    · rcases hstep with hdoub2 | ⟨hne34, hdoub4⟩
      · have h := ih q₁ (Nat.lt_succ_self q₁) (p + 2) (by omega) hdoub2
        convert h using 2 <;> omega
      · rcases q₁ with _ | q₂
        · simpa [show p + 1 + 2 * 1 = p + 3 by omega,
            show p + 1 + 2 * 1 + 1 = p + 4 by omega] using hne34
        · have h := ih q₂ (by omega) (p + 4) (by omega) hdoub4
          convert h using 2 <;> omega

/-- Finite-automaton one-step `μ`-desubstitution from `AvoidsMuLevel 0`. -/
private lemma desubst_one_step_of_avoids_F {w : ℕ → ℕ} (hw : scIsBin w)
    (hap : scIsAperiodic w) (h0 : AvoidsMuLevel 0 w) :
    ∃ (s : ℕ) (y : ℕ → ℕ),
      scIsBin y ∧ scIsAperiodic y ∧ scShift s w = supercritMu y := by
  classical
  have hex_trans : ∃ t : ℕ, w (t + 1) ≠ w t := by
    by_contra hconst
    push Not at hconst
    exact hap ⟨0, 1, by decide, fun i _ => hconst i⟩
  let t₀ : ℕ := Nat.find hex_trans
  have htrans : w (t₀ + 1) ≠ w t₀ := Nat.find_spec hex_trans
  have hex_doub : ∃ p : ℕ, t₀ + 1 ≤ p ∧ w p = w (p + 1) := by
    by_contra hnodoub
    push Not at hnodoub
    refine hap ⟨t₀ + 1, 2, by decide, ?_⟩
    intro i hi
    have h1 := hnodoub i hi
    have h2 := hnodoub (i + 1) (by omega)
    rw [show i + 1 + 1 = i + 2 by omega] at h2
    have hwi := hw i
    have hwi1 := hw (i + 1)
    have hwi2 := hw (i + 2)
    omega
  let d₀ : ℕ := Nat.find hex_doub
  obtain ⟨hd₀, hdoub₀⟩ := Nat.find_spec hex_doub
  let s : ℕ := d₀ + 1
  let y : ℕ → ℕ := fun q => w (s + 2 * q)
  have hy_bin : scIsBin y := fun q => hw (s + 2 * q)
  have hmu : scShift s w = supercritMu y := by
    funext idx
    rcases Nat.even_or_odd' idx with ⟨q, rfl | rfl⟩
    · rw [supercritMu_two_mul]
      rfl
    · rw [supercritMu_two_mul_add_one]
      have hne := sc_aligned_pairs_opposite_after_doublet hw h0 t₀ htrans q d₀ hd₀ hdoub₀
      have h1 := hw (s + 2 * q)
      have h2 := hw (s + (2 * q + 1))
      dsimp only [scShift, y, s] at h1 h2 ⊢
      rw [show d₀ + 1 + (2 * q + 1) = d₀ + 1 + 2 * q + 1 by omega] at h2 ⊢
      omega
  have hy_ap : scIsAperiodic y := by
    rintro ⟨K, P, hP0, hy_per⟩
    refine hap ⟨s + 2 * K, 2 * P, by omega, ?_⟩
    intro idx hidx
    have h1 : idx = s + (idx - s) := by omega
    have h2 : idx + 2 * P = s + ((idx - s) + 2 * P) := by omega
    have heq_mu : scShift s w ((idx - s) + 2 * P) = scShift s w (idx - s) := by
      rw [hmu]
      rcases Nat.even_or_odd' (idx - s) with ⟨q, hq | hq⟩
      · rw [hq, show 2 * q + 2 * P = 2 * (q + P) by omega,
          supercritMu_two_mul, supercritMu_two_mul]
        exact hy_per q (by omega)
      · rw [hq, show 2 * q + 1 + 2 * P = 2 * (q + P) + 1 by omega,
          supercritMu_two_mul_add_one, supercritMu_two_mul_add_one, hy_per q (by omega)]
    unfold scShift at heq_mu
    rwa [← h1, ← h2] at heq_mu
  exact ⟨s, y, hy_bin, hy_ap, hmu⟩

private lemma avoidsPosMuLevel_descend {l s : ℕ} {w y : ℕ → ℕ}
    (hmu : scShift s w = supercritMu y) (h : AvoidsPosMuLevel (l + 1) w) :
    AvoidsPosMuLevel l y := by
  intro k
  have hsh : scShift (s + 2 * k) w = supercritMu (scShift k y) := by
    rw [← scShift_comp, hmu, scShift_two_mul_mu]
  have hlift : ∀ (f : ℕ → ℕ) (L : ℕ),
      MatchesPrefix (scShift k y) (supercritMu^[l] f) (L * 2 ^ l) →
      MatchesPrefix (scShift (s + 2 * k) w) (supercritMu^[l + 1] f) (L * 2 ^ (l + 1)) := by
    intro f L hmatch i hi
    rw [hsh, Function.iterate_succ_apply']
    rcases Nat.even_or_odd' i with ⟨q, rfl | rfl⟩
    · rw [supercritMu_two_mul, supercritMu_two_mul]
      exact hmatch q (by rw [pow_succ, ← Nat.mul_assoc] at hi; omega)
    · rw [supercritMu_two_mul_add_one, supercritMu_two_mul_add_one,
        hmatch q (by rw [pow_succ, ← Nat.mul_assoc] at hi; omega)]
  refine ⟨fun hm => (h (s + 2 * k)).1 (hlift scForbiddenF1 4 hm),
    fun hm => (h (s + 2 * k)).2.1 (hlift scForbiddenF2 6 hm),
    fun hm => (h (s + 2 * k)).2.2 (hlift supercritSeedWord 7 hm)⟩

private lemma avoidsMuLevel_descend {l s : ℕ} {w y : ℕ → ℕ}
    (hmu : scShift s w = supercritMu y) (h : AvoidsMuLevel (l + 1) w) :
    AvoidsMuLevel l y := by
  refine ⟨avoidsPosMuLevel_descend hmu h.1, ?_⟩
  have hmu_comp : scShift s (scComp w) = supercritMu (scComp y) := by
    rw [← scComp_mu, ← hmu]
    rfl
  exact avoidsPosMuLevel_descend hmu_comp h.2

/-- Iterated `j`-step `μ`-desubstitution from `∀ l < j, AvoidsMuLevel l w`. -/
private lemma desubst_iter_of_avoids_levels :
    ∀ (j : ℕ) (w : ℕ → ℕ), scIsBin w → scIsAperiodic w →
      (∀ l < j, AvoidsMuLevel l w) →
      ∃ (S : ℕ) (z : ℕ → ℕ), scIsBin z ∧ scIsAperiodic z ∧ scShift S w = supercritMu^[j] z
  | 0, w, hw, hap, _ => ⟨0, w, hw, hap, by funext i; simp [scShift]⟩
  | j + 1, w, hw, hap, hav => by
    obtain ⟨s, y, hy_bin, hy_ap, hmu⟩ :=
      desubst_one_step_of_avoids_F hw hap (hav 0 (Nat.zero_lt_succ j))
    have hy_av : ∀ l < j, AvoidsMuLevel l y :=
      fun l hl => avoidsMuLevel_descend hmu (hav (l + 1) (Nat.succ_lt_succ hl))
    obtain ⟨S', z, hz_bin, hz_ap, hiter⟩ := desubst_iter_of_avoids_levels j y hy_bin hy_ap hy_av
    refine ⟨s + 2 * S', z, hz_bin, hz_ap, ?_⟩
    rw [← scShift_comp, hmu, scShift_two_mul_mu, hiter, Function.iterate_succ_apply']

/-! ## Section 5: Orbit encoding and supercritical `δ_j → C^{(j)}` alignment -/

private lemma sc_fract_sixteen_mul_fract (y : ℝ) :
    Int.fract (16 * y) = Int.fract (16 * Int.fract y) := by
  have hy : 16 * y = 16 * Int.fract y + (((16 : ℤ) * ⌊y⌋ : ℤ) : ℝ) := by
    have hf := Int.floor_add_fract y
    push_cast
    linarith
  rw [hy, Int.fract_add_intCast]

private lemma sc_fract_pow_succ_mul (x : ℝ) (n : ℕ) :
    Int.fract ((16 : ℝ) ^ (n + 1) * x) = Int.fract (16 * Int.fract ((16 : ℝ) ^ n * x)) := by
  rw [pow_succ', mul_assoc, sc_fract_sixteen_mul_fract]

private lemma sc_exists_zero_of_aperiodic {w : ℕ → ℕ} (hw : scIsBin w)
    (hap : scIsAperiodic w) (N : ℕ) : ∃ r ≥ N, w r = 0 := by
  by_contra hnone
  push Not at hnone
  refine hap ⟨N, 1, by decide, ?_⟩
  intro i hi
  have h1 := hw i
  have h2 := hw (i + 1)
  have h3 := hnone i hi
  have h4 := hnone (i + 1) (by omega)
  omega

private lemma sc_exists_one_of_aperiodic {w : ℕ → ℕ} (hw : scIsBin w)
    (hap : scIsAperiodic w) (N : ℕ) : ∃ r ≥ N, w r = 1 := by
  by_contra hnone
  push Not at hnone
  refine hap ⟨N, 1, by decide, ?_⟩
  intro i hi
  have h1 := hw i
  have h2 := hw (i + 1)
  have h3 := hnone i hi
  have h4 := hnone (i + 1) (by omega)
  omega

private lemma sc_irrational_word_of_avoid_lt_sixteenth (x : ℝ) (hx : Irrational x)
    (δ : ℝ) (hδ16 : δ < 1 / 16) (N₀ : ℕ)
    (havoid : ∀ n ≥ N₀, Int.fract ((16 : ℝ) ^ n * x) ∉ Set.Ioo δ (1 - δ)) :
    ∃ w : ℕ → ℕ, scIsBin w ∧ scIsAperiodic w ∧
      (∀ k : ℕ, Int.fract ((16 : ℝ) ^ (N₀ + k) * x) = tmHexVal (scShift k w)) ∧
      (∀ k : ℕ,
        (w k = 0 → Int.fract ((16 : ℝ) ^ (N₀ + k) * x) ∈ Set.Ioc 0 (1 / 16)) ∧
        (w k = 1 → Int.fract ((16 : ℝ) ^ (N₀ + k) * x) ∈ Set.Ico (15 / 16) 1)) := by
  let y : ℕ → ℝ := fun k => Int.fract ((16 : ℝ) ^ (N₀ + k) * x)
  have hy_step : ∀ k : ℕ, y (k + 1) = Int.fract (16 * y k) := by
    intro k
    dsimp only [y]
    rw [show N₀ + (k + 1) = (N₀ + k) + 1 by omega, sc_fract_pow_succ_mul]
  have hy_not_int_16 : ∀ k : ℕ, ∀ z : ℤ, 16 * y k ≠ (z : ℝ) := by
    intro k z hz
    have hpow_ne : ((16 : ℝ) ^ (N₀ + k + 1)) ≠ 0 := by positivity
    apply hx
    refine ⟨((16 * ⌊(16 : ℝ) ^ (N₀ + k) * x⌋ + z : ℤ) : ℚ) / (16 : ℚ) ^ (N₀ + k + 1), ?_⟩
    push_cast
    apply (div_eq_iff hpow_ne).mpr
    have hfl := Int.floor_add_fract ((16 : ℝ) ^ (N₀ + k) * x)
    dsimp only [y] at hz
    rw [pow_succ']
    linarith
  have hy_dichot : ∀ k : ℕ, (0 < y k ∧ y k < 1 / 16) ∨ (15 / 16 < y k ∧ y k < 1) := by
    intro k
    have hout := havoid (N₀ + k) (Nat.le_add_right N₀ k)
    dsimp only [y] at hout ⊢
    have h0 : 0 < Int.fract ((16 : ℝ) ^ (N₀ + k) * x) := by
      rcases eq_or_lt_of_le (Int.fract_nonneg ((16 : ℝ) ^ (N₀ + k) * x)) with heq | hlt
      · exfalso
        apply hy_not_int_16 k 0
        dsimp only [y]
        rw [← heq]
        norm_num
      · exact hlt
    have h1 := Int.fract_lt_one ((16 : ℝ) ^ (N₀ + k) * x)
    by_cases hlo : Int.fract ((16 : ℝ) ^ (N₀ + k) * x) ≤ δ
    · exact Or.inl ⟨h0, lt_of_le_of_lt hlo hδ16⟩
    · right
      have hhi : 1 - δ ≤ Int.fract ((16 : ℝ) ^ (N₀ + k) * x) := by
        by_contra hlt_hi
        push Not at hlo hlt_hi
        exact hout ⟨hlo, hlt_hi⟩
      exact ⟨by linarith, h1⟩
  let w : ℕ → ℕ := fun k => if y k < 1 / 16 then 0 else 1
  have hw_bin : scIsBin w := by
    intro k; dsimp only [w]; split_ifs <;> omega
  have hw_sides : ∀ k : ℕ,
      (w k = 0 → y k ∈ Set.Ioc 0 (1 / 16)) ∧ (w k = 1 → y k ∈ Set.Ico (15 / 16) 1) := by
    intro k
    rcases hy_dichot k with ⟨hpos, hlt16⟩ | ⟨hgt15, hlt1⟩
    · have hwk : w k = 0 := by simp only [w, hlt16, ↓reduceIte]
      exact ⟨fun _ => ⟨hpos, hlt16.le⟩, fun h1 => by omega⟩
    · have hnot : ¬ y k < 1 / 16 := by linarith
      have hwk : w k = 1 := by simp only [w, hnot, ↓reduceIte]
      exact ⟨fun h0 => by omega, fun _ => ⟨hgt15.le, hlt1⟩⟩
  have hy_rec : ∀ k : ℕ, y k = scHexTerm w k * (16 : ℝ) ^ k + y (k + 1) / 16 := by
    intro k
    rcases hy_dichot k with ⟨hpos, hlt16⟩ | ⟨hgt15, hlt1⟩
    · have hwk : w k = 0 := by simp only [w, hlt16, ↓reduceIte]
      have h16y : y (k + 1) = 16 * y k := by
        rw [hy_step k]
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      unfold scHexTerm
      rw [hwk, h16y]
      simp
    · have hnot : ¬ y k < 1 / 16 := by linarith
      have hwk : w k = 1 := by simp only [w, hnot, ↓reduceIte]
      have h16y : y (k + 1) = 16 * y k - 15 := by
        rw [hy_step k]
        apply Int.fract_eq_iff.mpr
        refine ⟨by linarith, by linarith, 15, ?_⟩
        push_cast
        ring
      unfold scHexTerm
      rw [hwk, h16y]
      have hpow : (16 : ℝ) ^ (k + 1) = (16 : ℝ) ^ k * 16 := by rw [pow_succ]
      have h16k : ((16 : ℝ) ^ k) ≠ 0 := by positivity
      rw [hpow]
      field_simp
      ring
  have hy_finite : ∀ k m : ℕ,
      y k = (∑ i ∈ Finset.range m, scHexTerm (scShift k w) i) + y (k + m) / (16 : ℝ) ^ m := by
    intro k m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ih, Finset.sum_range_succ]
      have hrec := hy_rec (k + m)
      have hterm : scHexTerm (scShift k w) m = scHexTerm w (k + m) * (16 : ℝ) ^ k := by
        unfold scHexTerm scShift
        have hpow : (16 : ℝ) ^ (k + m + 1) = (16 : ℝ) ^ k * (16 : ℝ) ^ (m + 1) := by
          rw [← pow_add, Nat.add_assoc]
        have h16k : ((16 : ℝ) ^ k) ≠ 0 := by positivity
        rw [hpow]
        field_simp
      have hstep : y (k + m) / (16 : ℝ) ^ m =
          scHexTerm (scShift k w) m + y (k + (m + 1)) / (16 : ℝ) ^ (m + 1) := by
        rw [hterm, show k + (m + 1) = k + m + 1 by omega, hrec, pow_succ]
        have h16m : ((16 : ℝ) ^ m) ≠ 0 := by positivity
        unfold scHexTerm
        have hpow2 : (16 : ℝ) ^ (k + m + 1) = (16 : ℝ) ^ k * (16 : ℝ) ^ m * 16 := by
          rw [← pow_add, pow_succ]
        have h16k : ((16 : ℝ) ^ k) ≠ 0 := by positivity
        rw [hpow2]
        field_simp
        ring
      linarith
  have hy_eq_val : ∀ k : ℕ, y k = tmHexVal (scShift k w) := by
    intro k
    by_contra hne
    have hpos : 0 < |y k - tmHexVal (scShift k w)| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt
      (1 / |y k - tmHexVal (scShift k w)|) (by norm_num : (1 : ℝ) < 16)
    have hlt_pow : 1 / (16 : ℝ) ^ m < |y k - tmHexVal (scShift k w)| := by
      have hp : 0 < (16 : ℝ) ^ m := by positivity
      exact (div_lt_iff₀ hp).mpr (by have := (div_lt_iff₀ hpos).mp hm; linarith)
    have hdiff_le : |y k - tmHexVal (scShift k w)| ≤ 1 / (16 : ℝ) ^ m := by
      have hf := hy_finite k m
      have hs := sc_tmHexVal_split (scIsBin_shift hw_bin k) m
      have hy_nn : 0 ≤ y (k + m) / (16 : ℝ) ^ m :=
        div_nonneg (Int.fract_nonneg _) (by positivity)
      have hy_le : y (k + m) / (16 : ℝ) ^ m ≤ 1 / (16 : ℝ) ^ m :=
        div_le_div_of_nonneg_right (Int.fract_lt_one _).le (by positivity)
      have hw_nn : 0 ≤ tmHexVal (scShift m (scShift k w)) / (16 : ℝ) ^ m :=
        div_nonneg (sc_tmHexVal_nonneg _) (by positivity)
      have hw_le : tmHexVal (scShift m (scShift k w)) / (16 : ℝ) ^ m ≤ 1 / (16 : ℝ) ^ m :=
        div_le_div_of_nonneg_right
          (sc_tmHexVal_le_one (scIsBin_shift (scIsBin_shift hw_bin k) m)) (by positivity)
      rw [abs_le]
      constructor <;> linarith
    linarith
  have hw_ap : scIsAperiodic w := by
    rintro ⟨K, P, hP0, hper⟩
    have hshift_eq : scShift (K + P) w = scShift K w := by
      funext i
      unfold scShift
      rw [show K + P + i = (K + i) + P by omega]
      exact hper (K + i) (Nat.le_add_right K i)
    have hy_same : y (K + P) = y K := by
      rw [hy_eq_val (K + P), hy_eq_val K, hshift_eq]
    dsimp only [y] at hy_same
    have hfl1 := Int.floor_add_fract ((16 : ℝ) ^ (N₀ + (K + P)) * x)
    have hfl2 := Int.floor_add_fract ((16 : ℝ) ^ (N₀ + K) * x)
    have hpow_lt : (16 : ℝ) ^ (N₀ + K) < (16 : ℝ) ^ (N₀ + (K + P)) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    have hdiff_ne : ((16 : ℝ) ^ (N₀ + (K + P)) - (16 : ℝ) ^ (N₀ + K)) ≠ 0 := by linarith
    apply hx
    refine ⟨((⌊(16 : ℝ) ^ (N₀ + (K + P)) * x⌋ - ⌊(16 : ℝ) ^ (N₀ + K) * x⌋ : ℤ) : ℚ) /
        ((16 : ℚ) ^ (N₀ + (K + P)) - (16 : ℚ) ^ (N₀ + K)), ?_⟩
    push_cast
    apply (div_eq_iff hdiff_ne).mpr
    linarith
  exact ⟨w, hw_bin, hw_ap, hy_eq_val, hw_sides⟩

private lemma sc_avoidsPosMuLevel_of_avoid_delta {w : ℕ → ℕ} (hw : scIsBin w)
    (hap : scIsAperiodic w) {j l : ℕ} (hl : l < j) {δ : ℝ} (hδ : δ < supercritDelta j)
    (havoid : ∀ k : ℕ, tmHexVal (scShift k w) ∉ Set.Ioo δ (1 - δ)) :
    AvoidsPosMuLevel l w := by
  have hj1 : 1 ≤ j := by omega
  have hdl : supercritDelta j ≤ supercritDelta (l + 1) :=
    supercritDelta_antitone (by omega) (by omega)
  have hδ16 : δ < 1 / 16 := by
    have hc := supercritDelta_strict_chain j hj1
    linarith
  have hcontra : ∀ (k L : ℕ) (f : ℕ → ℕ),
      f 0 = 0 →
      MatchesPrefix (scShift k w) (supercritMu^[l] f) (L * 2 ^ l) →
      supercritDelta (l + 1) ≤ ∑ i ∈ Finset.range (L * 2 ^ l), scHexTerm (supercritMu^[l] f) i →
      False := by
    intro k L f hf0 hmatch hge
    have hsh_bin := scIsBin_shift hw k
    have hsh_ap : scIsAperiodic (scShift k w) := by
      rintro ⟨K, P, hP0, hper⟩
      exact hap ⟨k + K, P, hP0, fun i hi => by
        have h := hper (i - k) (by omega)
        unfold scShift at h
        rwa [show k + (i - k + P) = i + P by omega, show k + (i - k) = i by omega] at h⟩
    have h0_val : scShift k w 0 = 0 := by
      have h0_lt : 0 < L * 2 ^ l := by
        by_contra hle
        push Not at hle
        have hL0 : L * 2 ^ l = 0 := by omega
        rw [hL0, Finset.range_zero, Finset.sum_empty] at hge
        have hd_pos : 0 < supercritDelta (l + 1) := by
          have := (supercritDelta_strict_chain (l + 1) (by omega)).1
          have htm_pos : 0 < thueMorseHexConst := by
            have := thueMorseHexConst_rational_brackets
            linarith
          have hstep := (supercritDelta_strict_chain (l + 1) (by omega)).2.1
          linarith
        linarith
      rw [hmatch 0 h0_lt]
      simpa using (supercritMu_iter_mul_pow l 0 f).trans hf0
    have hlt16 : tmHexVal (scShift k w) < 1 / 16 :=
      sc_tmHexVal_lt_inv_sixteen_of_zero_exists_zero hsh_bin h0_val
        (sc_exists_zero_of_aperiodic hsh_bin hsh_ap 1)
    have hsum_eq : (∑ i ∈ Finset.range (L * 2 ^ l), scHexTerm (scShift k w) i) =
        ∑ i ∈ Finset.range (L * 2 ^ l), scHexTerm (supercritMu^[l] f) i := by
      apply Finset.sum_congr rfl
      intro i hi
      unfold scHexTerm
      rw [hmatch i (Finset.mem_range.mp hi)]
    have hgt : (∑ i ∈ Finset.range (L * 2 ^ l), scHexTerm (scShift k w) i) <
        tmHexVal (scShift k w) :=
      sc_tmHexVal_gt_prefix_of_exists_one hsh_bin (L * 2 ^ l)
        (sc_exists_one_of_aperiodic hsh_bin hsh_ap (L * 2 ^ l))
    apply havoid k
    exact ⟨by linarith, by linarith⟩
  intro k
  refine ⟨fun hm => hcontra k 4 scForbiddenF1 rfl hm ?_,
    fun hm => hcontra k 6 scForbiddenF2 rfl hm ?_,
    fun hm => hcontra k 7 supercritSeedWord rfl hm ?_⟩
  · -- `F1 = 0111` exceeds `0110101` at position `3 * 2^l < 4 * 2^l`
    let u : ℕ → ℕ := fun i => if i < 4 * 2 ^ l then (supercritMu^[l] scForbiddenF1) i else 0
    have hu_bin : scIsBin u := fun i => by
      dsimp only [u]; split_ifs
      · exact scIsBin_mu_iter scIsBin_F1 l i
      · decide
    have hu_eq : tmHexVal u =
        ∑ i ∈ Finset.range (4 * 2 ^ l), scHexTerm (supercritMu^[l] scForbiddenF1) i := by
      rw [sc_tmHexVal_eq_sum_of_zero_after hu_bin (4 * 2 ^ l)
        (fun i hi => by simp [u, show ¬ i < 4 * 2 ^ l by omega])]
      apply Finset.sum_congr rfl
      intro i hi
      unfold scHexTerm
      simp [u, Finset.mem_range.mp hi]
    rw [← hu_eq]
    have hpre3 : ∀ i < 3, supercritSeedWord i = scForbiddenF1 i := by
      intro i hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide
    have hpre : ∀ i < 3 * 2 ^ l, supercritDeltaWord (l + 1) i = u i := by
      intro i hi
      have h2pos : 0 < 2 ^ l := by positivity
      have hi7 : i < 7 * 2 ^ l := by omega
      have hi4 : i < 4 * 2 ^ l := by omega
      unfold supercritDeltaWord
      dsimp only [u]
      rw [Nat.add_sub_cancel]
      simp only [hi7, hi4, ↓reduceIte]
      exact supercritMu_iter_prefix_eq l 3 supercritSeedWord scForbiddenF1 hpre3 i hi
    have hgap := sc_tmHexVal_gap_of_prefix_lt (scIsBin_deltaWord (l + 1)) hu_bin (3 * 2 ^ l) hpre
      (by
        unfold supercritDeltaWord
        have h2pos : 0 < 2 ^ l := by positivity
        have hi7 : 3 * 2 ^ l < 7 * 2 ^ l := by omega
        rw [Nat.add_sub_cancel]
        simp only [hi7, ↓reduceIte, supercritMu_iter_mul_pow]
        decide)
      (by
        dsimp only [u]
        have h2pos : 0 < 2 ^ l := by positivity
        have hi4 : 3 * 2 ^ l < 4 * 2 ^ l := by omega
        simp only [hi4, ↓reduceIte, supercritMu_iter_mul_pow]
        decide)
    have hpos : (0 : ℝ) < 14 / (16 : ℝ) ^ (3 * 2 ^ l + 1) := by positivity
    unfold supercritDelta
    linarith
  · -- `F2 = 011011` exceeds `0110101` at position `5 * 2^l < 6 * 2^l`
    let u : ℕ → ℕ := fun i => if i < 6 * 2 ^ l then (supercritMu^[l] scForbiddenF2) i else 0
    have hu_bin : scIsBin u := fun i => by
      dsimp only [u]; split_ifs
      · exact scIsBin_mu_iter scIsBin_F2 l i
      · decide
    have hu_eq : tmHexVal u =
        ∑ i ∈ Finset.range (6 * 2 ^ l), scHexTerm (supercritMu^[l] scForbiddenF2) i := by
      rw [sc_tmHexVal_eq_sum_of_zero_after hu_bin (6 * 2 ^ l)
        (fun i hi => by simp [u, show ¬ i < 6 * 2 ^ l by omega])]
      apply Finset.sum_congr rfl
      intro i hi
      unfold scHexTerm
      simp [u, Finset.mem_range.mp hi]
    rw [← hu_eq]
    have hpre5 : ∀ i < 5, supercritSeedWord i = scForbiddenF2 i := by
      intro i hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> decide
    have hpre : ∀ i < 5 * 2 ^ l, supercritDeltaWord (l + 1) i = u i := by
      intro i hi
      have h2pos : 0 < 2 ^ l := by positivity
      have hi7 : i < 7 * 2 ^ l := by omega
      have hi6 : i < 6 * 2 ^ l := by omega
      unfold supercritDeltaWord
      dsimp only [u]
      rw [Nat.add_sub_cancel]
      simp only [hi7, hi6, ↓reduceIte]
      exact supercritMu_iter_prefix_eq l 5 supercritSeedWord scForbiddenF2 hpre5 i hi
    have hgap := sc_tmHexVal_gap_of_prefix_lt (scIsBin_deltaWord (l + 1)) hu_bin (5 * 2 ^ l) hpre
      (by
        unfold supercritDeltaWord
        have h2pos : 0 < 2 ^ l := by positivity
        have hi7 : 5 * 2 ^ l < 7 * 2 ^ l := by omega
        rw [Nat.add_sub_cancel]
        simp only [hi7, ↓reduceIte, supercritMu_iter_mul_pow]
        decide)
      (by
        dsimp only [u]
        have h2pos : 0 < 2 ^ l := by positivity
        have hi6 : 5 * 2 ^ l < 6 * 2 ^ l := by omega
        simp only [hi6, ↓reduceIte, supercritMu_iter_mul_pow]
        decide)
    have hpos : (0 : ℝ) < 14 / (16 : ℝ) ^ (5 * 2 ^ l + 1) := by positivity
    unfold supercritDelta
    linarith
  · -- `F3 = 0110101` equals `supercritDeltaWord (l + 1)` identically on `< 7 * 2^l`
    unfold supercritDelta
    rw [sc_tmHexVal_eq_sum_of_zero_after (scIsBin_deltaWord (l + 1)) (7 * 2 ^ l)]
    · apply le_of_eq
      apply Finset.sum_congr rfl
      intro i hi
      have hilt : i < 7 * 2 ^ l := Finset.mem_range.mp hi
      unfold scHexTerm supercritDeltaWord
      rw [Nat.add_sub_cancel]
      simp only [hilt, ↓reduceIte]
    · intro i hi
      have hnot : ¬ i < 7 * 2 ^ l := by omega
      unfold supercritDeltaWord
      rw [Nat.add_sub_cancel]
      simp only [hnot, ↓reduceIte]

private lemma tmHexVal_mu_iter_eq_tsum_blockDigit (j : ℕ) {z : ℕ → ℕ} (hz : scIsBin z) :
    tmHexVal (supercritMu^[j] z) =
      ∑' t : ℕ, (supercritBlockDigit j (z t) : ℝ) / ((16 : ℝ) ^ (2 ^ j)) ^ (t + 1) := by
  let B : ℕ := 2 ^ j
  have hB : 0 < B := by positivity
  let d : ℕ → ℕ := fun t => supercritBlockDigit j (z t)
  have hd_two : ∀ t : ℕ, d t = supercritBlockDigit j 0 ∨ d t = supercritBlockDigit j 1 := by
    intro t
    have hzt := hz t
    rcases (show z t = 0 ∨ z t = 1 by omega) with h0 | h1
    · exact Or.inl (by dsimp [d]; rw [h0])
    · exact Or.inr (by dsimp [d]; rw [h1])
  have hblock_sum : ∀ t : ℕ,
      (∑ i ∈ Finset.range B, scHexTerm (supercritMu^[j] z) (t * B + i)) =
        (d t : ℝ) / ((16 : ℝ) ^ B) ^ (t + 1) := by
    intro t
    have hpre : ∀ i < B, (supercritMu^[j] z) (t * B + i) =
        (supercritMu^[j] (fun _ => z t)) i := by
      intro i hi
      have hsh : (supercritMu^[j] z) (t * B + i) =
          (scShift (t * 2 ^ j) (supercritMu^[j] z)) i := rfl
      rw [hsh, scShift_pow_two_mu_iter]
      exact supercritMu_iter_prefix_eq j 1 (scShift t z) (fun _ => z t)
        (fun r hr => by
          have hr0 : r = 0 := by omega
          subst hr0; simp [scShift]) i (by simpa [B] using hi)
    dsimp only [d]
    unfold supercritBlockDigit
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have hiB : i < B := Finset.mem_range.mp hi
    unfold scHexTerm
    rw [hpre i hiB]
    have hden_ne : ((16 : ℝ) ^ (t * B + i + 1)) ≠ 0 := by positivity
    have hden2_ne : (((16 : ℝ) ^ B) ^ (t + 1)) ≠ 0 := by positivity
    rw [div_eq_div_iff hden_ne hden2_ne, ← pow_mul]
    have hexp : (2 ^ j - 1 - i) + (t * B + i + 1) = B * (t + 1) := by
      dsimp only [B] at hiB ⊢
      have h1 : (2 ^ j - 1 - i) + (i + 1) = 2 ^ j := by omega
      calc
        (2 ^ j - 1 - i) + (t * 2 ^ j + i + 1) = ((2 ^ j - 1 - i) + (i + 1)) + t * 2 ^ j := by ring
        _ = 2 ^ j + t * 2 ^ j := by rw [h1]
        _ = 2 ^ j * (t + 1) := by ring
    rw [mul_assoc (15 * ((supercritMu^[j] (fun _ => z t) i : ℕ) : ℝ)), ← pow_add, hexp]
  have hsum_word := summable_scHexTerm (scIsBin_mu_iter hz j)
  have hd_le : ∀ t : ℕ, (d t : ℝ) / ((16 : ℝ) ^ B) ^ (t + 1) ≤
      1 / ((16 : ℝ) ^ B) ^ t := by
    intro t
    have hdt_lt : d t < 16 ^ B := by
      have hsym := supercritBlockDigit_add_symm j
      have h1 : 1 ≤ 16 ^ (2 ^ j) := Nat.one_le_pow _ 16 (by decide)
      dsimp only [B]
      rcases hd_two t with h0 | h1'
      · rw [h0]; omega
      · rw [h1']; omega
    have hdt_le : (d t : ℝ) ≤ (16 : ℝ) ^ B := by exact_mod_cast hdt_lt.le
    have hden : (0 : ℝ) < ((16 : ℝ) ^ B) ^ (t + 1) := by positivity
    rw [pow_succ]
    have h1 : (d t : ℝ) / (((16 : ℝ) ^ B) ^ t * (16 : ℝ) ^ B) ≤
        ((16 : ℝ) ^ B) / (((16 : ℝ) ^ B) ^ t * (16 : ℝ) ^ B) :=
      div_le_div_of_nonneg_right hdt_le (by positivity)
    have h2 : ((16 : ℝ) ^ B) / (((16 : ℝ) ^ B) ^ t * (16 : ℝ) ^ B) =
        1 / ((16 : ℝ) ^ B) ^ t := by
      have hne : ((16 : ℝ) ^ B) ≠ 0 := by positivity
      field_simp
    linarith
  have hsum_d : Summable (fun t : ℕ => (d t : ℝ) / ((16 : ℝ) ^ B) ^ (t + 1)) := by
    have hgeom : Summable (fun t : ℕ => ((1 : ℝ) / (16 : ℝ) ^ B) ^ t) :=
      summable_geometric_of_lt_one (by positivity) (by
        rw [div_lt_one (by positivity)]
        exact one_lt_pow₀ (by norm_num) hB.ne')
    refine Summable.of_nonneg_of_le (fun t => by positivity) (fun t => ?_) hgeom
    rw [one_div_pow]
    exact hd_le t
  have hpartial : ∀ N : ℕ,
      (∑ i ∈ Finset.range (N * B), scHexTerm (supercritMu^[j] z) i) =
        ∑ t ∈ Finset.range N, (d t : ℝ) / ((16 : ℝ) ^ B) ^ (t + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih, ← hblock_sum N, show (N + 1) * B = N * B + B by ring,
        Finset.sum_range_add]
  have ht1 : Filter.Tendsto
      (fun N : ℕ => ∑ i ∈ Finset.range (N * B), scHexTerm (supercritMu^[j] z) i)
      Filter.atTop (nhds (tmHexVal (supercritMu^[j] z))) := by
    have hmul_tend : Filter.Tendsto (fun N : ℕ => N * B) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr (fun M => ⟨M, fun n hn =>
        le_trans hn (Nat.le_mul_of_pos_right n hB)⟩)
    exact hsum_word.hasSum.tendsto_sum_nat.comp hmul_tend
  have ht2 : Filter.Tendsto
      (fun N : ℕ => ∑ t ∈ Finset.range N, (d t : ℝ) / ((16 : ℝ) ^ B) ^ (t + 1))
      Filter.atTop (nhds (∑' t : ℕ, (d t : ℝ) / ((16 : ℝ) ^ B) ^ (t + 1))) :=
    hsum_d.hasSum.tendsto_sum_nat
  simp_rw [hpartial] at ht1
  exact tendsto_nhds_unique ht1 ht2

private lemma tmHexVal_mu_iter_mem_cantorSet (j : ℕ) {z : ℕ → ℕ} (hz : scIsBin z) :
    tmHexVal (supercritMu^[j] z) ∈ supercritCantorSet j := by
  refine ⟨fun t => supercritBlockDigit j (z t), fun t => ?_,
    tmHexVal_mu_iter_eq_tsum_blockDigit j hz⟩
  have hzt := hz t
  rcases (show z t = 0 ∨ z t = 1 by omega) with h0 | h1
  · exact Or.inl (by dsimp only; rw [h0])
  · exact Or.inr (by dsimp only; rw [h1])

/-- **Supercritical Cantor-set alignment:** For every depth `j ≥ 1`, every irrational `x`,
and every `δ < supercritDelta j`, eventual avoidance of `Set.Ioo δ (1 - δ)` forces an aligned
onset `M ≥ N₀` such that `Int.fract (16 ^ N * x) ∈ supercritCantorSet j` for all `N ≥ M` with
`N ≡ M [MOD 2 ^ j]`. -/
theorem irrational_avoid_supercritDelta_mem_cantorSet
    (j : ℕ) (hj : 1 ≤ j) (x : ℝ) (hx : Irrational x)
    (δ : ℝ) (hδ : δ < supercritDelta j) (N₀ : ℕ)
    (havoid : ∀ n ≥ N₀, Int.fract ((16 : ℝ) ^ n * x) ∉ Set.Ioo δ (1 - δ)) :
    ∃ M ≥ N₀, ∀ N ≥ M, N ≡ M [MOD 2 ^ j] →
      Int.fract ((16 : ℝ) ^ N * x) ∈ supercritCantorSet j := by
  have hδ16 : δ < 1 / 16 := by
    have hc := supercritDelta_strict_chain j hj
    linarith
  obtain ⟨w, hw_bin, hw_ap, hy_val, -⟩ :=
    sc_irrational_word_of_avoid_lt_sixteenth x hx δ hδ16 N₀ havoid
  have hw_avoid : ∀ k : ℕ, tmHexVal (scShift k w) ∉ Set.Ioo δ (1 - δ) := by
    intro k
    rw [← hy_val k]
    exact havoid (N₀ + k) (Nat.le_add_right N₀ k)
  have hcomp_avoid : ∀ k : ℕ, tmHexVal (scShift k (scComp w)) ∉ Set.Ioo δ (1 - δ) := by
    intro k hmem
    have hEq : tmHexVal (scShift k (scComp w)) = 1 - tmHexVal (scShift k w) :=
      sc_tmHexVal_comp (scIsBin_shift hw_bin k)
    rw [hEq] at hmem
    exact hw_avoid k ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have hcomp_ap : scIsAperiodic (scComp w) := by
    rintro ⟨K, P, hP0, hper⟩
    refine hw_ap ⟨K, P, hP0, fun i hi => ?_⟩
    have h := hper i hi
    unfold scComp at h
    have h1 := hw_bin (i + P)
    have h2 := hw_bin i
    omega
  have hav_levels : ∀ l < j, AvoidsMuLevel l w := fun l hl =>
    ⟨sc_avoidsPosMuLevel_of_avoid_delta hw_bin hw_ap hl hδ hw_avoid,
      sc_avoidsPosMuLevel_of_avoid_delta (scIsBin_comp w) hcomp_ap hl hδ hcomp_avoid⟩
  obtain ⟨S, z, hz_bin, -, hmu⟩ := desubst_iter_of_avoids_levels j w hw_bin hw_ap hav_levels
  refine ⟨N₀ + S, Nat.le_add_right N₀ S, ?_⟩
  intro N hNM hmod
  have hdvd : 2 ^ j ∣ (N - (N₀ + S)) := (Nat.modEq_iff_dvd' hNM).mp hmod.symm
  obtain ⟨q, hq⟩ := hdvd
  have hN_eq : N = N₀ + (S + q * 2 ^ j) := by
    have : N - (N₀ + S) = q * 2 ^ j := by rw [hq, mul_comm]
    omega
  rw [hN_eq, hy_val (S + q * 2 ^ j), ← scShift_comp, hmu, scShift_pow_two_mu_iter]
  exact tmHexVal_mu_iter_mem_cantorSet j (scIsBin_shift hz_bin q)

/-- **Two-block hexadecimal alignment corollary:** For `0 ≤ x` irrational and
`δ < supercritDelta j`, eventual avoidance of `Set.Ioo δ (1 - δ)` yields an onset `M ≥ N₀` where
aligned `2 ^ j`-step shifts lie in `supercritCantorSet j` and every aligned length-`2 ^ j`
hexadecimal digit block takes only the two `{0, F}` values `μ^j(0)` or `μ^j(1)`. -/
theorem irrational_avoid_supercritDelta_two_block_values
    (j : ℕ) (hj : 1 ≤ j) (x : ℝ) (hx0 : 0 ≤ x) (hx : Irrational x)
    (δ : ℝ) (hδ : δ < supercritDelta j) (N₀ : ℕ)
    (havoid : ∀ n ≥ N₀, Int.fract ((16 : ℝ) ^ n * x) ∉ Set.Ioo δ (1 - δ)) :
    ∃ M ≥ N₀,
      (∀ N ≥ M, N ≡ M [MOD 2 ^ j] →
        Int.fract ((16 : ℝ) ^ N * x) ∈ supercritCantorSet j) ∧
      (∀ t : ℕ,
        (fun r : Fin (2 ^ j) =>
          (⟨baseDigit 16 x (M + t * 2 ^ j + r.val),
            baseDigit_lt 16 (by decide) x _⟩ : Fin 16)) = supercritMuHexBlock j 0 ∨
        (fun r : Fin (2 ^ j) =>
          (⟨baseDigit 16 x (M + t * 2 ^ j + r.val),
            baseDigit_lt 16 (by decide) x _⟩ : Fin 16)) = supercritMuHexBlock j 1) := by
  have hδ16 : δ < 1 / 16 := by
    have hc := supercritDelta_strict_chain j hj
    linarith
  obtain ⟨w, hw_bin, hw_ap, hy_val, hw_sides⟩ :=
    sc_irrational_word_of_avoid_lt_sixteenth x hx δ hδ16 N₀ havoid
  have hw_avoid : ∀ k : ℕ, tmHexVal (scShift k w) ∉ Set.Ioo δ (1 - δ) := by
    intro k
    rw [← hy_val k]
    exact havoid (N₀ + k) (Nat.le_add_right N₀ k)
  have hcomp_avoid : ∀ k : ℕ, tmHexVal (scShift k (scComp w)) ∉ Set.Ioo δ (1 - δ) := by
    intro k hmem
    have hEq : tmHexVal (scShift k (scComp w)) = 1 - tmHexVal (scShift k w) :=
      sc_tmHexVal_comp (scIsBin_shift hw_bin k)
    rw [hEq] at hmem
    exact hw_avoid k ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have hcomp_ap : scIsAperiodic (scComp w) := by
    rintro ⟨K, P, hP0, hper⟩
    refine hw_ap ⟨K, P, hP0, fun i hi => ?_⟩
    have h := hper i hi
    unfold scComp at h
    have h1 := hw_bin (i + P)
    have h2 := hw_bin i
    omega
  have hav_levels : ∀ l < j, AvoidsMuLevel l w := fun l hl =>
    ⟨sc_avoidsPosMuLevel_of_avoid_delta hw_bin hw_ap hl hδ hw_avoid,
      sc_avoidsPosMuLevel_of_avoid_delta (scIsBin_comp w) hcomp_ap hl hδ hcomp_avoid⟩
  obtain ⟨S, z, hz_bin, -, hmu⟩ := desubst_iter_of_avoids_levels j w hw_bin hw_ap hav_levels
  have hdigits : ∀ k : ℕ, baseDigit 16 x (N₀ + k) = 15 * w k := by
    intro k
    have hshift := (baseDigit_fract_pow x hx0 (N₀ + k) 0).symm
    rw [Nat.add_zero] at hshift
    rw [hshift]
    let y : ℝ := Int.fract ((16 : ℝ) ^ (N₀ + k) * x)
    change baseDigit 16 y 0 = 15 * w k
    unfold baseDigit
    simp only [Nat.cast_ofNat, Nat.zero_add, pow_one]
    have hwk := hw_bin k
    rcases (show w k = 0 ∨ w k = 1 by omega) with h0 | h1
    · have hy := (hw_sides k).1 h0
      have hlt : 16 * y < 1 := by
        have hout := havoid (N₀ + k) (Nat.le_add_right N₀ k)
        have hle : y ≤ δ := by
          by_contra hgt
          push Not at hgt
          exact hout ⟨hgt, by linarith [hy.2]⟩
        linarith
      have hfl : Nat.floor (16 * y) = 0 := Nat.floor_eq_zero.mpr hlt
      simp [hfl, h0]
    · have hy := (hw_sides k).2 h1
      have hfl : Nat.floor (16 * y) = 15 := by
        rw [Nat.floor_eq_iff (by linarith [hy.1])]
        refine ⟨?_, ?_⟩
        · push_cast; linarith [hy.1]
        · push_cast; linarith [hy.2]
      simp [hfl, h1]
  refine ⟨N₀ + S, Nat.le_add_right N₀ S, ?_, ?_⟩
  · intro N hNM hmod
    have hdvd : 2 ^ j ∣ (N - (N₀ + S)) := (Nat.modEq_iff_dvd' hNM).mp hmod.symm
    obtain ⟨q, hq⟩ := hdvd
    have hN_eq : N = N₀ + (S + q * 2 ^ j) := by
      have : N - (N₀ + S) = q * 2 ^ j := by rw [hq, mul_comm]
      omega
    rw [hN_eq, hy_val (S + q * 2 ^ j), ← scShift_comp, hmu, scShift_pow_two_mu_iter]
    exact tmHexVal_mu_iter_mem_cantorSet j (scIsBin_shift hz_bin q)
  · intro t
    have hzt := hz_bin t
    have hblock :
        (fun r : Fin (2 ^ j) =>
          (⟨baseDigit 16 x (N₀ + S + t * 2 ^ j + r.val),
            baseDigit_lt 16 (by decide) x _⟩ : Fin 16)) =
          supercritMuHexBlock j (z t) := by
      funext r
      apply Fin.ext
      unfold supercritMuHexBlock
      dsimp only
      rw [show N₀ + S + t * 2 ^ j + r.val = N₀ + (S + (t * 2 ^ j + r.val)) by omega, hdigits]
      have hsh1 : w (S + (t * 2 ^ j + r.val)) = (scShift (t * 2 ^ j) (scShift S w)) r.val := rfl
      rw [hsh1, hmu, scShift_pow_two_mu_iter]
      have hpre := supercritMu_iter_prefix_eq j 1 (scShift t z) (fun _ => z t)
        (fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0
          simp [scShift])
        r.val (by simp)
      rw [hpre]
      have hbit : (supercritMu^[j] (fun _ => z t)) r.val ≤ 1 :=
        scIsBin_mu_iter (fun _ => hz_bin t) j r.val
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rcases (show z t = 0 ∨ z t = 1 by omega) with h0 | h1
    · exact Or.inl (by rw [hblock, h0])
    · exact Or.inr (by rw [hblock, h1])

/-! ## Section 6: Cylinder covering and `dimH(C^{(j)}) ≤ (4 * 2^j)^{-1}` -/

private noncomputable def supercritCylinder (j k : ℕ) (bits : Fin k → Bool) : Set ℝ :=
  let B : ℝ := (16 : ℝ) ^ (2 ^ j)
  let left : ℝ := ∑ t : Fin k,
    ((if bits t then supercritBlockDigit j 1 else supercritBlockDigit j 0 : ℕ) : ℝ) /
      B ^ (t.val + 1)
  Set.Icc left (left + 1 / B ^ k)

private lemma supercritCantorSet_subset_cylinders (j k : ℕ) :
    supercritCantorSet j ⊆ ⋃ bits : Fin k → Bool, supercritCylinder j k bits := by
  intro y hy
  rcases hy with ⟨d, hd, rfl⟩
  let B : ℝ := (16 : ℝ) ^ (2 ^ j)
  have hB_pos : 0 < B := by positivity
  let bits : Fin k → Bool := fun t => decide (d t.val = supercritBlockDigit j 1)
  refine Set.mem_iUnion.mpr ⟨bits, ?_⟩
  have hsym := supercritBlockDigit_add_symm j
  have hne : supercritBlockDigit j 0 ≠ supercritBlockDigit j 1 := by
    have h0_lt : supercritBlockDigit j 0 < 16 ^ (2 ^ j) / 16 := by
      unfold supercritBlockDigit
      have hbit0 : (supercritMu^[j] (fun _ => 0)) 0 = 0 := by
        simpa using supercritMu_iter_mul_pow j 0 (fun _ => 0)
      have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
      have hsum_tail : ∑ i ∈ Finset.range (2 ^ j),
          15 * (supercritMu^[j] (fun _ => 0)) i * 16 ^ (2 ^ j - 1 - i) ≤
          ∑ i ∈ Finset.Ico 1 (2 ^ j), 15 * 16 ^ (2 ^ j - 1 - i) := by
        have hsplit : Finset.range (2 ^ j) = insert 0 (Finset.Ico 1 (2 ^ j)) := by
          ext i
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [hsplit, Finset.sum_insert (by simp), hbit0]
        simp only [mul_zero, zero_mul, zero_add]
        apply Finset.sum_le_sum
        intro i _
        have hb : (supercritMu^[j] (fun _ => 0)) i ≤ 1 :=
          scIsBin_mu_iter (w := fun _ => 0) (fun _ => Nat.zero_le 1) j i
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 hb)
      have hgeom : ∑ i ∈ Finset.Ico 1 (2 ^ j), 15 * 16 ^ (2 ^ j - 1 - i) =
          16 ^ (2 ^ j - 1) - 1 := by
        have hbi : ∑ i ∈ Finset.Ico 1 (2 ^ j), 15 * 16 ^ (2 ^ j - 1 - i) =
            ∑ m ∈ Finset.range (2 ^ j - 1), 15 * 16 ^ (2 ^ j - 1 - 1 - m) := by
          refine Finset.sum_bij (fun i _ => i - 1)
            (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega))
            (fun i₁ hi₁ i₂ hi₂ h => by
              have := Finset.mem_Ico.mp hi₁
              have := Finset.mem_Ico.mp hi₂
              omega)
            (fun m hm =>
              ⟨m + 1,
                Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩,
                by omega⟩)
            (fun i hi => by
              have := Finset.mem_Ico.mp hi
              congr 2; omega)
        rw [hbi]
        have hsum_n : ∀ n : ℕ, ∑ m ∈ Finset.range n, 15 * 16 ^ (n - 1 - m) = 16 ^ n - 1 := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ]
            have hpre : ∑ m ∈ Finset.range n, 15 * 16 ^ (n + 1 - 1 - m) =
                16 * ∑ m ∈ Finset.range n, 15 * 16 ^ (n - 1 - m) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro m hm
              have hm' := Finset.mem_range.mp hm
              have hexp : n + 1 - 1 - m = (n - 1 - m) + 1 := by omega
              rw [hexp, pow_succ]; ring
            rw [hpre, ih]
            have h1 := Nat.one_le_pow n 16 (by decide)
            have hsub : n + 1 - 1 - n = 0 := by omega
            rw [hsub, pow_zero, mul_one, pow_succ]; omega
        exact hsum_n (2 ^ j - 1)
      have hdiv : 16 ^ (2 ^ j) / 16 = 16 ^ (2 ^ j - 1) := by
        have : 16 ^ (2 ^ j) = 16 ^ (2 ^ j - 1) * 16 := by
          rw [← pow_succ, Nat.sub_add_cancel hpow]
        rw [this, Nat.mul_div_cancel _ (by decide)]
      have hpos16 : 1 ≤ 16 ^ (2 ^ j - 1) := Nat.one_le_pow _ 16 (by decide)
      omega
    have hpow : 1 ≤ 16 ^ (2 ^ j) := Nat.one_le_pow _ 16 (by decide)
    omega
  have hd_match : ∀ t : Fin k,
      (if bits t then supercritBlockDigit j 1 else supercritBlockDigit j 0) = d t.val := by
    intro t
    rcases hd t.val with h0 | h1
    · simp [bits, h0, hne]
    · simp [bits, h1]
  have hd_le_B : ∀ t : ℕ, (d t : ℝ) ≤ B - 1 := by
    intro t
    have hdt : d t ≤ 16 ^ (2 ^ j) - 1 := by
      rcases hd t with h0 | h1
      · rw [h0]; omega
      · rw [h1]; omega
    have h1 : (1 : ℕ) ≤ 16 ^ (2 ^ j) := Nat.one_le_pow _ 16 (by decide)
    have hcast : ((16 ^ (2 ^ j) - 1 : ℕ) : ℝ) = B - 1 := by
      dsimp only [B]
      rw [Nat.cast_sub h1]
      push_cast
      rfl
    rw [← hcast]
    exact_mod_cast hdt
  have hgeom_sum : HasSum (fun t : ℕ => (B - 1) / B ^ (t + 1)) 1 := by
    have hB1 : (1 : ℝ) < B := by
      dsimp only [B]
      exact one_lt_pow₀ (by norm_num) (by positivity)
    have hg := hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / B)
      (by rw [div_lt_one hB_pos]; exact hB1)
    have hmul := hg.mul_left ((B - 1) / B)
    have hfun : (fun n : ℕ => (B - 1) / B * (1 / B) ^ n) =
        (fun t : ℕ => (B - 1) / B ^ (t + 1)) := by
      funext t
      rw [one_div_pow, pow_succ]
      ring
    have hval : (B - 1) / B * (1 - 1 / B)⁻¹ = 1 := by
      have hB_ne : B ≠ 0 := hB_pos.ne'
      have hBm1_ne : B - 1 ≠ 0 := by linarith
      field_simp
    rwa [hfun, hval] at hmul
  have hsum_d : Summable (fun t : ℕ => (d t : ℝ) / B ^ (t + 1)) :=
    Summable.of_nonneg_of_le (fun t => by positivity)
      (fun t => div_le_div_of_nonneg_right (hd_le_B t) (by positivity))
      hgeom_sum.summable
  have hsplit := hsum_d.sum_add_tsum_nat_add k
  have hleft_eq : (∑ t : Fin k,
      ((if bits t then supercritBlockDigit j 1 else supercritBlockDigit j 0 : ℕ) : ℝ) /
        B ^ (t.val + 1)) = ∑ t ∈ Finset.range k, (d t : ℝ) / B ^ (t + 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => (d t : ℝ) / B ^ (t + 1))]
    apply Finset.sum_congr rfl
    intro t _
    rw [hd_match t]
  have htail_nn : 0 ≤ ∑' t : ℕ, (d (t + k) : ℝ) / B ^ (t + k + 1) :=
    tsum_nonneg (fun t => by positivity)
  have htail_le : (∑' t : ℕ, (d (t + k) : ℝ) / B ^ (t + k + 1)) ≤ 1 / B ^ k := by
    have hrew : (fun t : ℕ => (B - 1) / B ^ (t + k + 1)) =
        (fun t : ℕ => ((B - 1) / B ^ (t + 1)) / B ^ k) := by
      funext t
      rw [show t + k + 1 = (t + 1) + k by omega, pow_add, div_div]
    have htail_geom : (∑' t : ℕ, (B - 1) / B ^ (t + k + 1)) = 1 / B ^ k := by
      rw [hrew, tsum_div_const, hgeom_sum.tsum_eq]
    rw [← htail_geom]
    exact (hsum_d.comp_injective (add_left_injective k)).tsum_le_tsum
      (fun t => div_le_div_of_nonneg_right (hd_le_B (t + k)) (by positivity))
      (hgeom_sum.summable.comp_injective (add_left_injective k))
  unfold supercritCylinder
  dsimp only [B] at hleft_eq hsplit htail_nn htail_le ⊢
  rw [Set.mem_Icc, hleft_eq, ← hsplit]
  exact ⟨by linarith, by linarith⟩

/-- At critical exponent `d_j = 1 / (4 * 2 ^ j)`, the Hausdorff measure of `supercritCantorSet j`
is at most `1`. -/
theorem hausdorffMeasure_supercritCantorSet_le_one (j : ℕ) :
    μH[(1 : ℝ) / (4 * (2 : ℝ) ^ j)] (supercritCantorSet j) ≤ 1 := by
  let B : ℝ := (16 : ℝ) ^ (2 ^ j)
  let d : ℝ := 1 / (4 * (2 : ℝ) ^ j)
  have hB1 : (1 : ℝ) < B := one_lt_pow₀ (by norm_num) (by positivity)
  have hBpos : 0 < B := by positivity
  have hd_pos : 0 < d := by positivity
  have hBr : B ^ d = 2 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    calc
      B ^ d = ((16 : ℝ) ^ ((2 ^ j : ℕ) : ℝ)) ^ d := by
        dsimp only [B]
        rw [Real.rpow_natCast]
      _ = (((2 : ℝ) ^ (4 : ℝ)) ^ ((2 ^ j : ℕ) : ℝ)) ^ d := by rw [h16]
      _ = (2 : ℝ) ^ ((4 : ℝ) * ((2 ^ j : ℕ) : ℝ) * d) := by
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_assoc]
      _ = (2 : ℝ) ^ (1 : ℝ) := by
        congr 1
        dsimp only [d]
        push_cast
        have hne : (4 : ℝ) * (2 : ℝ) ^ j ≠ 0 := by positivity
        field_simp
      _ = 2 := Real.rpow_one 2
  let r : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (1 / B ^ k)
  have hr : Filter.Tendsto r Filter.atTop (nhds 0) := by
    have ht0 : Filter.Tendsto (fun k : ℕ => 1 / B ^ k) Filter.atTop (nhds 0) := by
      simpa only [one_div_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / B)
          (by rw [div_lt_one hBpos]; exact hB1)
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp ht0
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using hcomp
  have hdiam : ∀ k : ℕ, ∀ bits : Fin k → Bool,
      Metric.ediam (supercritCylinder j k bits) = r k := by
    intro k bits
    unfold supercritCylinder
    rw [Real.ediam_Icc]
    simp [r, B]
  have hle := Measure.hausdorffMeasure_le_liminf_sum d (supercritCantorSet j) r hr
    (supercritCylinder j)
    (Filter.Eventually.of_forall fun k bits => (hdiam k bits).le)
    (Filter.Eventually.of_forall fun k => supercritCantorSet_subset_cylinders j k)
  have hsum_one : ∀ k : ℕ,
      (∑ bits : Fin k → Bool, Metric.ediam (supercritCylinder j k bits) ^ d) = 1 := by
    intro k
    simp_rw [hdiam k]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    dsimp only [r]
    rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
    have hpow_eq : (1 / B ^ k) ^ d = 1 / (2 : ℝ) ^ k := by
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast B k,
        ← Real.rpow_mul hBpos.le, mul_comm (k : ℝ) d, Real.rpow_mul hBpos.le, hBr,
        Real.rpow_natCast, one_div]
    rw [hpow_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    have hprod : ((2 ^ k : ℕ) : ℝ) * (1 / (2 : ℝ) ^ k) = 1 := by
      push_cast
      have hne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
      field_simp
    rw [hprod, ENNReal.ofReal_one]
  simpa only [hsum_one, Filter.liminf_const] using hle

/-- Hausdorff dimension upper bound `dimH(C^{(j)}) ≤ (4 * 2 ^ j)^{-1}`. -/
theorem dimH_supercritCantorSet_le (j : ℕ) :
    dimH (supercritCantorSet j) ≤ ENNReal.ofReal (1 / (4 * (2 : ℝ) ^ j)) := by
  let d : ℝ≥0 := ⟨1 / (4 * (2 : ℝ) ^ j), by positivity⟩
  have hne : μH[(d : ℝ)] (supercritCantorSet j) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hausdorffMeasure_supercritCantorSet_le_one j)
  have hle : dimH (supercritCantorSet j) ≤ (d : ℝ≥0∞) :=
    dimH_le_of_hausdorffMeasure_ne_top hne
  have hcoe : ENNReal.ofReal (1 / (4 * (2 : ℝ) ^ j)) = (d : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    rfl
  rwa [hcoe]

/-- As depth `j → ∞`, the Hausdorff dimension of `C^{(j)}` converges to `0`. -/
theorem tendsto_dimH_supercritCantorSet_zero :
    Filter.Tendsto (fun j : ℕ => dimH (supercritCantorSet j)) Filter.atTop (nhds 0) := by
  have hbound : Filter.Tendsto
      (fun j : ℕ => ENNReal.ofReal (1 / (4 * (2 : ℝ) ^ j))) Filter.atTop (nhds 0) := by
    have ht0 : Filter.Tendsto (fun j : ℕ => 1 / (4 * (2 : ℝ) ^ j)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun j : ℕ => (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ j))
          Filter.atTop (nhds ((1 / 4 : ℝ) * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (1 / 4 : ℝ)
      rw [mul_zero] at h1
      refine h1.congr fun j => ?_
      rw [one_div_pow]
      ring
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp ht0
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using hcomp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ => zero_le) dimH_supercritCantorSet_le

/-! ## Section 7: Sharp permanent-avoidance converse `C^{(j + 1)} ⊆ K(δ_j)` -/

private lemma sc_pow_mul_tmHexVal_eq_nat_add {w : ℕ → ℕ} (hw : scIsBin w) (n : ℕ) :
    ∃ M : ℕ, (16 : ℝ) ^ n * tmHexVal w = (M : ℝ) + tmHexVal (scShift n w) := by
  rw [sc_tmHexVal_split hw n]
  have hpow_ne : ((16 : ℝ) ^ n) ≠ 0 := by positivity
  rw [mul_add, mul_div_cancel₀ _ hpow_ne]
  refine ⟨∑ i ∈ Finset.range n, 15 * w i * 16 ^ (n - 1 - i), ?_⟩
  congr 1
  rw [Finset.mul_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi_lt : i < n := Finset.mem_range.mp hi
  unfold scHexTerm
  push_cast
  have hexp : (16 : ℝ) ^ n = (16 : ℝ) ^ (n - 1 - i) * (16 : ℝ) ^ (i + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hden_ne : ((16 : ℝ) ^ (i + 1)) ≠ 0 := by positivity
  rw [hexp]
  field_simp

private lemma sc_tmHexVal_lt_one_of_exists_zero {w : ℕ → ℕ} (hw : scIsBin w)
    (hz : ∃ m : ℕ, w m = 0) : tmHexVal w < 1 := by
  obtain ⟨m, hm⟩ := hz
  rw [tmHexVal_eq_tsum_scHexTerm, ← tsum_fifteen_div_sixteen_pow]
  have hsplit1 := (summable_scHexTerm hw).sum_add_tsum_nat_add (m + 1)
  have hsplit2 := summable_fifteen_div_sixteen_pow.sum_add_tsum_nat_add (m + 1)
  rw [← hsplit1, ← hsplit2]
  have htail : (∑' i : ℕ, scHexTerm w (i + (m + 1))) ≤
      ∑' i : ℕ, (15 : ℝ) / (16 : ℝ) ^ (i + (m + 1) + 1) :=
    ((summable_scHexTerm hw).comp_injective (add_left_injective (m + 1))).tsum_le_tsum
      (fun i => scHexTerm_le hw (i + (m + 1)))
      (summable_fifteen_div_sixteen_pow.comp_injective (add_left_injective (m + 1)))
  have hhead : (∑ i ∈ Finset.range (m + 1), scHexTerm w i) <
      ∑ i ∈ Finset.range (m + 1), (15 : ℝ) / (16 : ℝ) ^ (i + 1) := by
    refine Finset.sum_lt_sum (fun i _ => scHexTerm_le hw i)
      ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), ?_⟩
    unfold scHexTerm
    rw [hm]
    simp only [Nat.cast_zero, mul_zero, zero_div]
    positivity
  linarith

private lemma sc_mu_has_zero_after {u : ℕ → ℕ} (hu : scIsBin u) (n : ℕ) :
    ∃ m : ℕ, scShift n (supercritMu u) m = 0 := by
  have hbin := hu (n + 1)
  rcases (show u (n + 1) = 0 ∨ u (n + 1) = 1 by omega) with h0 | h1
  · refine ⟨2 * (n + 1) - n, ?_⟩
    unfold scShift
    rw [show n + (2 * (n + 1) - n) = 2 * (n + 1) by omega, supercritMu_two_mul, h0]
  · refine ⟨2 * (n + 1) + 1 - n, ?_⟩
    unfold scShift
    rw [show n + (2 * (n + 1) + 1 - n) = 2 * (n + 1) + 1 by omega,
      supercritMu_two_mul_add_one, h1]

private lemma sc_odd_shift_mu_lt_thueMorse {u : ℕ → ℕ} (hu : scIsBin u) (m : ℕ)
    (h0 : scShift (2 * m + 1) (supercritMu u) 0 = 0) :
    ∀ k : ℕ, tmHexVal (supercritMu^[k] (scShift (2 * m + 1) (supercritMu u))) <
      thueMorseHexConst := by
  intro k
  let w : ℕ → ℕ := scShift (2 * m + 1) (supercritMu u)
  have hw_bin : scIsBin w := scIsBin_shift (scIsBin_mu hu) (2 * m + 1)
  have hw0 : w 0 = 0 := h0
  have hw1 : w 1 = u (m + 1) := by
    dsimp only [w, scShift]
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, supercritMu_two_mul]
  have hw2 : w 2 = 1 - u (m + 1) := by
    dsimp only [w, scShift]
    rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, supercritMu_two_mul_add_one]
  have hum1 := hu (m + 1)
  rw [← tmHexVal_thueMorseBit, ← supercritMu_iter_thueMorseBit k]
  rcases (show u (m + 1) = 0 ∨ u (m + 1) = 1 by omega) with ha | hb
  · have hpre1 : ∀ i < 1, w i = thueMorseBit i := by
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      rw [hw0]; decide
    have hgap := sc_tmHexVal_gap_of_prefix_lt (scIsBin_mu_iter hw_bin k)
      (scIsBin_mu_iter thueMorseBit_le_one k) (1 * 2 ^ k)
      (supercritMu_iter_prefix_eq k 1 w thueMorseBit hpre1)
      (by rw [supercritMu_iter_mul_pow, hw1, ha])
      (by rw [supercritMu_iter_mul_pow]; decide)
    have hpos : (0 : ℝ) < 14 / (16 : ℝ) ^ (1 * 2 ^ k + 1) := by positivity
    linarith
  · have hpre2 : ∀ i < 2, w i = thueMorseBit i := by
      intro i hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · rw [hw0]; decide
      · rw [hw1, hb]; decide
    have hgap := sc_tmHexVal_gap_of_prefix_lt (scIsBin_mu_iter hw_bin k)
      (scIsBin_mu_iter thueMorseBit_le_one k) (2 * 2 ^ k)
      (supercritMu_iter_prefix_eq k 2 w thueMorseBit hpre2)
      (by rw [supercritMu_iter_mul_pow, hw2, hb])
      (by rw [supercritMu_iter_mul_pow]; decide)
    have hpos : (0 : ℝ) < 14 / (16 : ℝ) ^ (2 * 2 ^ k + 1) := by positivity
    linarith

private lemma sc_mu_two_lt_delta {u : ℕ → ℕ} (hu : scIsBin u) (h0 : u 0 = 0)
    (j : ℕ) (_hj : 1 ≤ j) :
    tmHexVal (supercritMu^[j - 1] (supercritMu^[2] u)) < supercritDelta j := by
  let v : ℕ → ℕ := supercritMu^[2] u
  have hv_bin : scIsBin v := scIsBin_mu_iter hu 2
  have hv_at : ∀ i : ℕ, v i = supercritMu (supercritMu u) i := fun _ => rfl
  have hv0 : v 0 = 0 := by rw [hv_at]; simp [supercritMu, h0]
  have hv1 : v 1 = 1 := by rw [hv_at]; simp [supercritMu, h0]
  have hv2 : v 2 = 1 := by rw [hv_at]; simp [supercritMu, h0]
  have hv3 : v 3 = 0 := by rw [hv_at]; simp [supercritMu, h0]
  have hv4 : v 4 = u 1 := by rw [hv_at]; simp [supercritMu]
  have hv5 : v 5 = 1 - u 1 := by rw [hv_at]; simp [supercritMu]
  have hv6 : v 6 = 1 - u 1 := by rw [hv_at]; simp [supercritMu]
  have hu1 := hu 1
  unfold supercritDelta
  rcases (show u 1 = 0 ∨ u 1 = 1 by omega) with ha | hb
  · have hpre4 : ∀ i < 4, v i = supercritSeedWord i := by
      intro i hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp [hv0, hv1, hv2, hv3, supercritSeedWord]
    have hpre : ∀ i < 4 * 2 ^ (j - 1), (supercritMu^[j - 1] v) i = supercritDeltaWord j i := by
      intro i hi
      have h2pos : 0 < 2 ^ (j - 1) := by positivity
      have hi7 : i < 7 * 2 ^ (j - 1) := by omega
      unfold supercritDeltaWord
      simp only [hi7, ↓reduceIte]
      exact supercritMu_iter_prefix_eq (j - 1) 4 v supercritSeedWord hpre4 i hi
    have hgap := sc_tmHexVal_gap_of_prefix_lt (scIsBin_mu_iter hv_bin (j - 1))
      (scIsBin_deltaWord j) (4 * 2 ^ (j - 1)) hpre
      (by rw [supercritMu_iter_mul_pow, hv4, ha])
      (by
        unfold supercritDeltaWord
        have h2pos : 0 < 2 ^ (j - 1) := by positivity
        have hi7 : 4 * 2 ^ (j - 1) < 7 * 2 ^ (j - 1) := by omega
        simp only [hi7, ↓reduceIte, supercritMu_iter_mul_pow]
        decide)
    have hpos : (0 : ℝ) < 14 / (16 : ℝ) ^ (4 * 2 ^ (j - 1) + 1) := by positivity
    linarith
  · have hpre6 : ∀ i < 6, v i = supercritSeedWord i := by
      intro i hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hv0, hv1, hv2, hv3, hv4, hv5, hb, supercritSeedWord]
    have hpre : ∀ i < 6 * 2 ^ (j - 1), (supercritMu^[j - 1] v) i = supercritDeltaWord j i := by
      intro i hi
      have h2pos : 0 < 2 ^ (j - 1) := by positivity
      have hi7 : i < 7 * 2 ^ (j - 1) := by omega
      unfold supercritDeltaWord
      simp only [hi7, ↓reduceIte]
      exact supercritMu_iter_prefix_eq (j - 1) 6 v supercritSeedWord hpre6 i hi
    have hgap := sc_tmHexVal_gap_of_prefix_lt (scIsBin_mu_iter hv_bin (j - 1))
      (scIsBin_deltaWord j) (6 * 2 ^ (j - 1)) hpre
      (by rw [supercritMu_iter_mul_pow, hv6, hb])
      (by
        unfold supercritDeltaWord
        have h2pos : 0 < 2 ^ (j - 1) := by positivity
        have hi7 : 6 * 2 ^ (j - 1) < 7 * 2 ^ (j - 1) := by omega
        simp only [hi7, ↓reduceIte, supercritMu_iter_mul_pow]
        decide)
    have hpos : (0 : ℝ) < 14 / (16 : ℝ) ^ (6 * 2 ^ (j - 1) + 1) := by positivity
    linarith

private lemma sc_shift_decomp (k n : ℕ) :
    (∃ q : ℕ, n = q * 2 ^ k) ∨ ∃ r < k, ∃ m : ℕ, n = (2 * m + 1) * 2 ^ r := by
  induction k generalizing n with
  | zero => exact Or.inl ⟨n, by simp⟩
  | succ k ih =>
    rcases Nat.even_or_odd' n with ⟨n', rfl | rfl⟩
    · rcases ih n' with ⟨q, rfl⟩ | ⟨r, hr, m, rfl⟩
      · exact Or.inl ⟨q, by rw [pow_succ]; ring⟩
      · exact Or.inr ⟨r + 1, Nat.succ_lt_succ hr, m, by rw [pow_succ]; ring⟩
    · exact Or.inr ⟨0, Nat.zero_lt_succ k, n', by simp⟩

/-- **Sharp permanent-avoidance converse (`C^{(j + 1)} ⊆ K(δ_j)`):**
For every depth `j ≥ 1`, every point `y ∈ supercritCantorSet (j + 1)` permanently avoids the
supercritical open central interval `Set.Ioo (supercritDelta j) (1 - supercritDelta j)` at
**every** hexadecimal shift `n : ℕ`. -/
theorem mem_cantorSet_succ_orbit_not_mem_Ioo_supercritDelta
    (j : ℕ) (hj : 1 ≤ j) {y : ℝ} (hy : y ∈ supercritCantorSet (j + 1)) (n : ℕ) :
    Int.fract ((16 : ℝ) ^ n * y) ∉ Set.Ioo (supercritDelta j) (1 - supercritDelta j) := by
  rcases hy with ⟨d, hd, rfl⟩
  let z : ℕ → ℕ := fun t => if d t = supercritBlockDigit (j + 1) 0 then 0 else 1
  have hz_bin : scIsBin z := fun t => by dsimp only [z]; split_ifs <;> decide
  have hd_eq : ∀ t : ℕ, d t = supercritBlockDigit (j + 1) (z t) := by
    intro t
    dsimp only [z]
    rcases hd t with h0 | h1
    · simp [h0]
    · by_cases h01 : supercritBlockDigit (j + 1) 0 = supercritBlockDigit (j + 1) 1
      · simp [h1, h01]
      · simp [h1, Ne.symm h01]
  have hy_eq : (∑' t : ℕ, (d t : ℝ) / ((16 : ℝ) ^ (2 ^ (j + 1))) ^ (t + 1)) =
      tmHexVal (supercritMu^[j + 1] z) := by
    rw [tmHexVal_mu_iter_eq_tsum_blockDigit (j + 1) hz_bin]
    congr 1
    funext t
    rw [hd_eq t]
  rw [hy_eq]
  have hw_bin : scIsBin (supercritMu^[j + 1] z) := scIsBin_mu_iter hz_bin (j + 1)
  have hfract : Int.fract ((16 : ℝ) ^ n * tmHexVal (supercritMu^[j + 1] z)) =
      tmHexVal (scShift n (supercritMu^[j + 1] z)) := by
    obtain ⟨M, hM⟩ := sc_pow_mul_tmHexVal_eq_nat_add hw_bin n
    have hadd : (16 : ℝ) ^ n * tmHexVal (supercritMu^[j + 1] z) =
        tmHexVal (scShift n (supercritMu^[j + 1] z)) + ((M : ℤ) : ℝ) := by
      rw [hM, Int.cast_natCast, add_comm]
    rw [hadd, Int.fract_add_intCast]
    refine Int.fract_eq_self.mpr ⟨sc_tmHexVal_nonneg _,
      sc_tmHexVal_lt_one_of_exists_zero (scIsBin_shift hw_bin n) ?_⟩
    rw [Function.iterate_succ_apply']
    exact sc_mu_has_zero_after (scIsBin_mu_iter hz_bin j) n
  rw [hfract]
  have htm_lt_dj : thueMorseHexConst < supercritDelta j := by
    have hgap := supercritDelta_sub_thueMorse_ge j hj
    have hpos : (0 : ℝ) < 14 / (16 : ℝ) ^ (6 * 2 ^ (j - 1) + 1) := by positivity
    linarith
  rcases sc_shift_decomp (j + 1) n with ⟨q, rfl⟩ | ⟨r, hr, m, rfl⟩
  · -- Aligned shift `n = q * 2^(j + 1)`
    rw [scShift_pow_two_mu_iter]
    let u : ℕ → ℕ := scShift q z
    have hu_bin : scIsBin u := scIsBin_shift hz_bin q
    have hiter_split : supercritMu^[j + 1] u = supercritMu^[j - 1] (supercritMu^[2] u) := by
      rw [← Function.iterate_add_apply, show j - 1 + 2 = j + 1 by omega]
    rw [hiter_split]
    have hu0 := hu_bin 0
    rcases (show u 0 = 0 ∨ u 0 = 1 by omega) with h0 | h1
    · have hlt := sc_mu_two_lt_delta hu_bin h0 j hj
      intro hmem
      linarith [hmem.1]
    · have hcomp0 : scComp u 0 = 0 := by unfold scComp; omega
      have hlt := sc_mu_two_lt_delta (scIsBin_comp u) hcomp0 j hj
      rw [← scComp_mu_iter 2 u, ← scComp_mu_iter (j - 1),
        sc_tmHexVal_comp (scIsBin_mu_iter (scIsBin_mu_iter hu_bin 2) (j - 1))] at hlt
      intro hmem
      linarith [hmem.2]
  · -- Unaligned shift `n = (2 * m + 1) * 2^r` with `r ≤ j`
    have hiter_split : supercritMu^[j + 1] z =
        supercritMu^[r] (supercritMu (supercritMu^[j - r] z)) := by
      rw [← Function.iterate_succ_apply' supercritMu (j - r),
        ← Function.iterate_add_apply, show r + (j - r + 1) = j + 1 by omega]
    rw [hiter_split, scShift_pow_two_mu_iter]
    let u : ℕ → ℕ := supercritMu^[j - r] z
    have hu_bin : scIsBin u := scIsBin_mu_iter hz_bin (j - r)
    have hbin0 := scIsBin_shift (scIsBin_mu hu_bin) (2 * m + 1) 0
    rcases (show scShift (2 * m + 1) (supercritMu u) 0 = 0 ∨
        scShift (2 * m + 1) (supercritMu u) 0 = 1 by omega) with h0 | h1
    · have hlt := sc_odd_shift_mu_lt_thueMorse hu_bin m h0 r
      intro hmem
      linarith [hmem.1]
    · have hcomp0 : scShift (2 * m + 1) (supercritMu (scComp u)) 0 = 0 := by
        rw [← scComp_mu]
        change 1 - scShift (2 * m + 1) (supercritMu u) 0 = 0
        omega
      have hlt := sc_odd_shift_mu_lt_thueMorse (scIsBin_comp u) m hcomp0 r
      have hrew : supercritMu^[r] (scShift (2 * m + 1) (supercritMu (scComp u))) =
          scComp (supercritMu^[r] (scShift (2 * m + 1) (supercritMu u))) := by
        rw [← scComp_mu, scComp_mu_iter]
        rfl
      rw [hrew, sc_tmHexVal_comp (scIsBin_mu_iter (scIsBin_shift (scIsBin_mu hu_bin) _) r)] at hlt
      intro hmem
      linarith [hmem.2]

/-! ## Section 8: Binary annular sufficiency for hexadecimal central-interval visitation -/

private lemma sc_fract_two_pow_mul_eq (x : ℝ) (n r : ℕ) :
    Int.fract ((2 : ℝ) ^ (4 * n + r) * x) =
      Int.fract ((2 : ℝ) ^ r * Int.fract ((16 : ℝ) ^ n * x)) := by
  have h16 : (2 : ℝ) ^ (4 * n + r) = (2 : ℝ) ^ r * (16 : ℝ) ^ n := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  rw [h16, mul_assoc]
  have hf := Int.floor_add_fract ((16 : ℝ) ^ n * x)
  have hsplit : (2 : ℝ) ^ r * ((16 : ℝ) ^ n * x) =
      (2 : ℝ) ^ r * Int.fract ((16 : ℝ) ^ n * x) +
        ((((2 : ℤ) ^ r * ⌊(16 : ℝ) ^ n * x⌋ : ℤ)) : ℝ) := by
    push_cast
    linear_combination -(2 : ℝ) ^ r * hf
  rw [hsplit, Int.fract_add_intCast]

private lemma sc_fract_two_mul_fract (u : ℝ) :
    Int.fract (2 * Int.fract u) = Int.fract (2 * u) := by
  have hf := Int.floor_add_fract u
  have hsplit : 2 * u = 2 * Int.fract u + (((2 : ℤ) * ⌊u⌋ : ℤ) : ℝ) := by
    push_cast
    linarith
  rw [hsplit, Int.fract_add_intCast]

/-- **Two-step binary-to-hexadecimal annular localization:** For any `0 < δ ≤ 1 / 16` and any
`m : ℕ`, if the binary shift `Int.fract (2 ^ m * x)` lands in the annular band
`Set.Ioo (4 * δ) (1 / 2 - δ / 2) ∪ Set.Ioo (1 / 2 + δ / 2) (1 - 4 * δ)`, then at least one of the
two adjacent hexadecimal shifts `m / 4` or `m / 4 + 1` enters `Set.Ioo δ (1 - δ)`. -/
theorem mem_Ioo_of_binary_annular_hit (x : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16) (m : ℕ)
    (hmem : Int.fract ((2 : ℝ) ^ m * x) ∈
      Set.Ioo (4 * δ) (1 / 2 - δ / 2) ∪ Set.Ioo (1 / 2 + δ / 2) (1 - 4 * δ)) :
    Int.fract ((16 : ℝ) ^ (m / 4) * x) ∈ Set.Ioo δ (1 - δ) ∨
      Int.fract ((16 : ℝ) ^ (m / 4 + 1) * x) ∈ Set.Ioo δ (1 - δ) := by
  let n : ℕ := m / 4
  let r : ℕ := m % 4
  have hm : m = 4 * n + r := by dsimp [n, r]; omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by dsimp [r]; omega
  let y : ℝ := Int.fract ((16 : ℝ) ^ n * x)
  have hy0 : 0 ≤ y := Int.fract_nonneg _
  have hy1 : y < 1 := Int.fract_lt_one _
  have hfr : Int.fract ((2 : ℝ) ^ m * x) = Int.fract ((2 : ℝ) ^ r * y) := by
    rw [hm, sc_fract_two_pow_mul_eq]
  have hlow_hi : ∀ u : ℝ,
      u ∈ Set.Ioo (4 * δ) (1 / 2 - δ / 2) ∪ Set.Ioo (1 / 2 + δ / 2) (1 - 4 * δ) →
      4 * δ < u ∧ u < 1 - 4 * δ := by
    intro u hu
    rcases hu with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
  have hnot_out : ∀ (k : ℕ), 1 ≤ k → k ≤ 4 →
      y ≤ δ ∨ 1 - δ ≤ y →
      Int.fract ((k : ℝ) * y) ≤ (k : ℝ) * δ ∨ 1 - (k : ℝ) * δ ≤ Int.fract ((k : ℝ) * y) := by
    intro k hk1 hk4 hy_out
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hkR4 : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
    rcases hy_out with hlo | hhi
    · left
      have hky0 : 0 ≤ (k : ℝ) * y := by positivity
      have hky_le : (k : ℝ) * y ≤ (k : ℝ) * δ := mul_le_mul_of_nonneg_left hlo (by positivity)
      have hky1 : (k : ℝ) * y < 1 := by nlinarith
      rw [Int.fract_eq_self.mpr ⟨hky0, hky1⟩]
      exact hky_le
    · right
      have hky_lo : (k : ℝ) - (k : ℝ) * δ ≤ (k : ℝ) * y := by nlinarith
      have hky_hi : (k : ℝ) * y < (k : ℝ) := by nlinarith
      have hfr_eq : Int.fract ((k : ℝ) * y) = (k : ℝ) * y - ((k - 1 : ℕ) : ℝ) := by
        have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk1, Nat.cast_one]
        have hkd : (k : ℝ) * δ ≤ 1 / 4 := by nlinarith
        apply Int.fract_eq_iff.mpr
        refine ⟨by linarith, by linarith, (k - 1 : ℕ), ?_⟩
        push_cast
        linarith
      have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk1, Nat.cast_one]
      rw [hfr_eq, hksub]
      linarith
  rcases hr with hr0 | hr1 | hr2 | hr3
  · left
    rw [hfr, hr0, pow_zero, one_mul, Int.fract_eq_self.mpr ⟨hy0, hy1⟩] at hmem
    obtain ⟨h1, h2⟩ := hlow_hi y hmem
    exact ⟨by linarith, by linarith⟩
  · left
    rw [hfr, hr1, pow_one] at hmem
    obtain ⟨h1, h2⟩ := hlow_hi (Int.fract (2 * y)) hmem
    by_contra hout
    have hy_out : y ≤ δ ∨ 1 - δ ≤ y := by
      by_cases hle : y ≤ δ
      · exact Or.inl hle
      · right; by_contra hlt; push Not at hle hlt; exact hout ⟨hle, hlt⟩
    rcases hnot_out 2 (by decide) (by decide) hy_out with ha | hb
    · norm_num at ha; linarith
    · norm_num at hb; linarith
  · left
    rw [hfr, hr2] at hmem
    norm_num at hmem
    obtain ⟨h1, h2⟩ := hlow_hi (Int.fract (4 * y)) hmem
    by_contra hout
    have hy_out : y ≤ δ ∨ 1 - δ ≤ y := by
      by_cases hle : y ≤ δ
      · exact Or.inl hle
      · right; by_contra hlt; push Not at hle hlt; exact hout ⟨hle, hlt⟩
    rcases hnot_out 4 (by decide) (by decide) hy_out with ha | hb
    · norm_num at ha; linarith
    · norm_num at hb; linarith
  · right
    have hnext : Int.fract ((16 : ℝ) ^ (n + 1) * x) =
        Int.fract (2 * Int.fract ((2 : ℝ) ^ m * x)) := by
      rw [sc_fract_two_mul_fract, hm, hr3]
      have hpow : (16 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ (4 * n + 3) := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← pow_mul, ← pow_succ']
        congr 1
      rw [hpow, mul_assoc]
    rw [hnext]
    let u : ℝ := Int.fract ((2 : ℝ) ^ m * x)
    change Int.fract (2 * u) ∈ Set.Ioo δ (1 - δ)
    rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h2u_eq : Int.fract (2 * u) = 2 * u :=
        Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      rw [h2u_eq]
      exact ⟨by linarith, by linarith⟩
    · have h2u_eq : Int.fract (2 * u) = 2 * u - 1 := by
        apply Int.fract_eq_iff.mpr
        refine ⟨by linarith, by linarith, 1, ?_⟩
        push_cast
        ring
      rw [h2u_eq]
      exact ⟨by linarith, by linarith⟩

/-- Cofinal binary hits in the annular band
`Set.Ioo (4 * δ) (1 / 2 - δ / 2) ∪ Set.Ioo (1 / 2 + δ / 2) (1 - 4 * δ)` (`0 < δ ≤ 1 / 16`)
unconditionally force cofinal hexadecimal visits to `Set.Ioo δ (1 - δ)`. -/
theorem cofinal_mem_Ioo_of_binary_annular_hits (x : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (hhits : ∀ M : ℕ, ∃ m ≥ M,
      Int.fract ((2 : ℝ) ^ m * x) ∈
        Set.Ioo (4 * δ) (1 / 2 - δ / 2) ∪ Set.Ioo (1 / 2 + δ / 2) (1 - 4 * δ)) :
    ∀ N : ℕ, ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * x) ∈ Set.Ioo δ (1 - δ) := by
  intro N
  obtain ⟨m, hm, hmem⟩ := hhits (4 * N)
  have hdiv : N ≤ m / 4 := by omega
  rcases mem_Ioo_of_binary_annular_hit x hδ0 hδ16 m hmem with h0 | h1
  · exact ⟨m / 4, hdiv, h0⟩
  · exact ⟨m / 4 + 1, by omega, h1⟩

/-- Specialized to `δ = 1 / 16`: cofinal binary hits in the measure-`7 / 16` annular band
`Set.Ioo (1 / 4) (15 / 32) ∪ Set.Ioo (17 / 32) (3 / 4)` unconditionally force cofinal hexadecimal
visits to `Set.Ioo (1 / 16) (15 / 16)` without tracking `m mod 4`. -/
theorem cofinal_mem_Ioo_one_sixteenth_of_binary_annular (x : ℝ)
    (hhits : ∀ M : ℕ, ∃ m ≥ M,
      Int.fract ((2 : ℝ) ^ m * x) ∈
        Set.Ioo (1 / 4 : ℝ) (15 / 32) ∪ Set.Ioo (17 / 32 : ℝ) (3 / 4)) :
    ∀ N : ℕ, ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * x) ∈ Set.Ioo (1 / 16 : ℝ) (15 / 16) := by
  have hnorm : Set.Ioo (4 * (1 / 16 : ℝ)) (1 / 2 - (1 / 16 : ℝ) / 2) ∪
      Set.Ioo (1 / 2 + (1 / 16 : ℝ) / 2) (1 - 4 * (1 / 16 : ℝ)) =
      Set.Ioo (1 / 4 : ℝ) (15 / 32) ∪ Set.Ioo (17 / 32 : ℝ) (3 / 4) := by
    norm_num
  have h15 : (1 : ℝ) - 1 / 16 = 15 / 16 := by norm_num
  rw [← h15]
  refine cofinal_mem_Ioo_of_binary_annular_hits x (by norm_num) le_rfl ?_
  rwa [hnorm]

/-- Contrapositive supercritical reduction for `Real.pi` at arbitrary fixed depth `j ≥ 1`:
if along every aligned arithmetic progression `N ≡ M [MOD 2 ^ j]` (`N ≥ M`) the fractional orbit
`Int.fract (16 ^ N * Real.pi)` eventually escapes `supercritCantorSet j`, then for every
`δ < supercritDelta j`, `Int.fract (16 ^ n * Real.pi)` visits `Set.Ioo δ (1 - δ)` cofinally. -/
theorem pi_orbit_cofinal_mem_Ioo_supercritDelta_of_not_mem_cantorSet
    (j : ℕ) (hj : 1 ≤ j)
    (hescape : ∀ M : ℕ, ∃ N ≥ M, N ≡ M [MOD 2 ^ j] ∧
      Int.fract ((16 : ℝ) ^ N * Real.pi) ∉ supercritCantorSet j)
    (δ : ℝ) (hδ : δ < supercritDelta j) (N₀ : ℕ) :
    ∃ n ≥ N₀, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo δ (1 - δ) := by
  by_contra hnot
  have havoid : ∀ n ≥ N₀, Int.fract ((16 : ℝ) ^ n * Real.pi) ∉ Set.Ioo δ (1 - δ) :=
    fun n hn hmem => hnot ⟨n, hn, hmem⟩
  obtain ⟨M, _, hmem⟩ :=
    irrational_avoid_supercritDelta_mem_cantorSet j hj Real.pi irrational_pi δ hδ N₀ havoid
  obtain ⟨N, hNM, hmod, hnot_mem⟩ := hescape M
  exact hnot_mem (hmem N hNM hmod)

/-- Conditional `Real.pi` instantiation of `cofinal_mem_Ioo_one_sixteenth_of_binary_annular`:
cofinal binary hits of `Int.fract (2 ^ m * Real.pi)` in
`Set.Ioo (1 / 4) (15 / 32) ∪ Set.Ioo (17 / 32) (3 / 4)` force cofinal hexadecimal visits of
`Int.fract (16 ^ n * Real.pi)` to `Set.Ioo (1 / 16) (15 / 16)`. -/
theorem pi_orbit_cofinal_mem_Ioo_one_sixteenth_of_binary_annular
    (hhits : ∀ M : ℕ, ∃ m ≥ M,
      Int.fract ((2 : ℝ) ^ m * Real.pi) ∈
        Set.Ioo (1 / 4 : ℝ) (15 / 32) ∪ Set.Ioo (17 / 32 : ℝ) (3 / 4)) :
    ∀ N : ℕ, ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo (1 / 16 : ℝ) (15 / 16) :=
  cofinal_mem_Ioo_one_sixteenth_of_binary_annular Real.pi hhits

end PiDisjunctivity
