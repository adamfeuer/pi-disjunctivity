/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.Stoneham.GrowingSmoothBBPNormal
import PiDisjunctivity.Stoneham.PlateauHelpers
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

/-!
# Unconditional base-`b` normality of two-tier squarefree-prime BBP constants (Toy A1)

This module proves unconditional base-`b` normality (and hence disjunctivity) of two-tier BBP
constants obtained by adding infinitely many squarefree (`e_p = 1`) rough prime terms
`roughSquarefreeBBP b p n = ∑' j, 1 / (p j * b ^ (n j))` onto either `smoothBBP b S` or
`growSmoothBBP b y`, under the universal `|S|`-independent growth threshold
`(∏ i ∈ Finset.range (j + 1), p i) ^ (3 + ε) ≤ n j`:

1. `roughSquarefreeBBP`, `twoTierSmoothBBP`, and `twoTierGrowBBP`: definitions, summability,
   and nonnegativity.
2. `roughCount`, `roughPartialRat`, `roughMod`, `roughPeriod`, and
   `roughSquarefreeBBP_plateau_decomp`: exact plateau splitting and periodicity modulo
   `T = orderOf (b : ZMod Q)` of the rough phase.
3. `weyl_avg_twoTier_le`: unified single-scale Weyl average bound combining additive rational
   splitting (`h * q_sm + h * q_rg`), smooth non-cancellation (`smallest_prime_no_cancellation` /
   `growSmooth_no_cancellation`), and `incomplete_geom_expSum_two_tier_adaptive`.
4. `isNormalInBase_twoTierSmoothBBP` & `isDisjunctive_twoTierSmoothBBP`: unconditional normality
   and disjunctivity for fixed finite `S` and arbitrary primes `p j` coprime to `b`.
5. `exists_twoTierGrowBBP_isNormalInBase`: unconditional normality and disjunctivity for growing
   smoothness threshold `y → ∞` with `∀ j, y (n j) < p j`, so every rough prime `p j` enters
   genuinely squarefree outside `S(n j)`.
-/

public section

namespace PiDisjunctivity.Stoneham

open scoped Real

/-! ### Two-tier squarefree-prime BBP definitions and summability -/

/-- The squarefree rough-prime BBP series `∑' j, 1 / (p j * b ^ (n j))`. -/
@[expose] noncomputable def roughSquarefreeBBP (b : ℕ) (p n : ℕ → ℕ) : ℝ :=
  ∑' j : ℕ, (1 : ℝ) / ((p j : ℝ) * (b : ℝ) ^ (n j))

/-- Two-tier BBP constant combining fixed-`S` smooth BBP terms with squarefree rough primes. -/
@[expose] noncomputable def twoTierSmoothBBP (b : ℕ) (S : Finset ℕ) (p n : ℕ → ℕ) : ℝ :=
  smoothBBP b S + roughSquarefreeBBP b p n

/-- Two-tier BBP constant combining growing-smoothness BBP terms with squarefree rough primes. -/
@[expose] noncomputable def twoTierGrowBBP (b : ℕ) (y p n : ℕ → ℕ) : ℝ :=
  growSmoothBBP b y + roughSquarefreeBBP b p n

/-- The defining series of `roughSquarefreeBBP b p n` is summable for `b ≥ 2`, `p j ≥ 1`, and
strictly increasing exponents `n`. -/
theorem summable_roughSquarefreeBBP (b : ℕ) (hb : 2 ≤ b) (p n : ℕ → ℕ)
    (hp : ∀ j, 1 ≤ p j) (hn_mono : StrictMono n) :
    Summable (fun j : ℕ => (1 : ℝ) / ((p j : ℝ) * (b : ℝ) ^ (n j))) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hbinv_lt : (b : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < b by omega))
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    (summable_geometric_of_lt_one (by positivity) hbinv_lt)
  have hp1 : (1 : ℝ) ≤ (p j : ℝ) := by exact_mod_cast hp j
  have hbn : (0 : ℝ) < (b : ℝ) ^ (n j) := pow_pos hbpos _
  have hstep1 : (1 : ℝ) / ((p j : ℝ) * (b : ℝ) ^ (n j)) ≤ ((b : ℝ)⁻¹) ^ (n j) := by
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le hbn (le_mul_of_one_le_left hbn.le hp1)
  have hstep2 : ((b : ℝ)⁻¹) ^ (n j) ≤ ((b : ℝ)⁻¹) ^ j :=
    pow_le_pow_of_le_one (by positivity) hbinv_lt.le (hn_mono.id_le j)
  exact hstep1.trans hstep2

/-- `roughSquarefreeBBP b p n` is nonnegative. -/
theorem roughSquarefreeBBP_nonneg (b : ℕ) (p n : ℕ → ℕ) : 0 ≤ roughSquarefreeBBP b p n :=
  tsum_nonneg fun _ => by positivity

/-- `twoTierSmoothBBP b S p n` is nonnegative. -/
theorem twoTierSmoothBBP_nonneg (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ) (p n : ℕ → ℕ) :
    0 ≤ twoTierSmoothBBP b S p n :=
  add_nonneg (smoothBBP_nonneg b hb S) (roughSquarefreeBBP_nonneg b p n)

/-- `twoTierGrowBBP b y p n` is nonnegative. -/
theorem twoTierGrowBBP_nonneg (b : ℕ) (hb : 2 ≤ b) (y p n : ℕ → ℕ) :
    0 ≤ twoTierGrowBBP b y p n :=
  add_nonneg (growSmoothBBP_nonneg b hb y) (roughSquarefreeBBP_nonneg b p n)

/-! ### Rough index count, partial rational sum, modulus, period, and plateau splitting -/

/-- Number of rough indices `j` with `n j ≤ n₀` (for strictly increasing `n`). -/
@[expose] def roughCount (n : ℕ → ℕ) (n₀ : ℕ) : ℕ :=
  ((Finset.range (n₀ + 1)).filter (fun j => n j ≤ n₀)).card

/-- For strictly increasing `n`, `j < roughCount n n₀ ↔ n j ≤ n₀`. -/
theorem lt_roughCount_iff {n : ℕ → ℕ} (hn_mono : StrictMono n) (n₀ j : ℕ) :
    j < roughCount n n₀ ↔ n j ≤ n₀ := by
  set A : Finset ℕ := (Finset.range (n₀ + 1)).filter (fun i => n i ≤ n₀)
  have hmem : ∀ i, i ∈ A ↔ n i ≤ n₀ := by
    intro i
    simp only [A, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro hle
      have hid : i ≤ n i := hn_mono.id_le i
      exact ⟨by omega, hle⟩
  have hA_eq : A = Finset.range A.card := by
    rcases A.eq_empty_or_nonempty with hEmp | hNe
    · simp [hEmp]
    · set m : ℕ := A.max' hNe
      have hm_mem : m ∈ A := Finset.max'_mem A hNe
      have hsub : A = Finset.range (m + 1) := by
        ext i
        rw [Finset.mem_range]
        constructor
        · intro hi
          have := Finset.le_max' A i hi
          omega
        · intro hilt
          have hle : n i ≤ n m := hn_mono.monotone (by omega)
          exact (hmem i).mpr (hle.trans ((hmem m).mp hm_mem))
      rw [hsub, Finset.card_range]
  change j < A.card ↔ n j ≤ n₀
  rw [← Finset.mem_range, ← hA_eq, hmem]

/-- Partial rational orbit sum of the rough squarefree terms up to `n₀`. -/
@[expose] noncomputable def roughPartialRat (b : ℕ) (p n : ℕ → ℕ) (n₀ : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (roughCount n n₀), ((b : ℚ) ^ (n₀ - n j)) / (p j : ℚ)

/-- Product `Q(n₀) = ∏_{n j ≤ n₀} p j` of rough primes active up to `n₀`. -/
@[expose] def roughMod (p n : ℕ → ℕ) (n₀ : ℕ) : ℕ :=
  ∏ j ∈ Finset.range (roughCount n n₀), p j

/-- Multiplicative order `T(n₀) = ord_{Q(n₀)}(b)` of `b` modulo `roughMod p n n₀`. -/
@[expose] noncomputable def roughPeriod (b : ℕ) (p n : ℕ → ℕ) (n₀ : ℕ) : ℕ :=
  orderOf (b : ZMod (roughMod p n n₀))

private lemma roughMod_pos {p n : ℕ → ℕ} (hp : ∀ j, 1 ≤ p j) (n₀ : ℕ) :
    1 ≤ roughMod p n n₀ :=
  Nat.succ_le_of_lt (Finset.prod_pos fun j _ => hp j)

private lemma roughMod_coprime {b : ℕ} {p n : ℕ → ℕ} (hp : ∀ j, (p j).Coprime b) (n₀ : ℕ) :
    (roughMod p n n₀).Coprime b :=
  Nat.Coprime.prod_left fun j _ => hp j

private lemma roughPartialRat_den_dvd_roughMod (b : ℕ) {p n : ℕ → ℕ} (hp : ∀ j, 1 ≤ p j)
    (n₀ : ℕ) : (roughPartialRat b p n n₀).den ∣ roughMod p n n₀ := by
  unfold roughPartialRat roughMod
  refine rat_sum_den_dvd _ _ _ fun j hj => ?_
  have hcast : ((b : ℚ) ^ (n₀ - n j)) / (p j : ℚ) =
      (((b ^ (n₀ - n j) : ℕ) : ℤ) : ℚ) / (p j : ℚ) := by
    push_cast
    rfl
  rw [hcast]
  exact dvd_trans (rat_div_nat_den_dvd _ (by have := hp j; omega))
    (Finset.dvd_prod_of_mem p hj)

private lemma roughPeriod_props (b : ℕ) (hb : 2 ≤ b) {p n : ℕ → ℕ}
    (hp : ∀ j, (p j).Prime ∧ (p j).Coprime b) (n₀ : ℕ) :
    1 ≤ roughPeriod b p n n₀ ∧
      roughPeriod b p n n₀ ≤ roughMod p n n₀ ∧
      roughMod p n n₀ ∣ b ^ roughPeriod b p n n₀ - 1 := by
  set Q : ℕ := roughMod p n n₀
  have hQ_pos : 1 ≤ Q := roughMod_pos (fun j => (hp j).1.pos) n₀
  have hQ_cop : Q.Coprime b := roughMod_coprime (fun j => (hp j).2) n₀
  have : NeZero Q := ⟨by omega⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime b Q).mpr hQ_cop.symm
  have hord_eq : roughPeriod b p n n₀ = orderOf u := by
    change orderOf (b : ZMod Q) = orderOf u
    rw [← hu, orderOf_units]
  have hord_pos : 0 < orderOf u := orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
  have hcard_pos : 0 < Fintype.card (ZMod Q)ˣ := Fintype.card_pos_iff.mpr ⟨1⟩
  have hord_le_card : orderOf u ≤ Fintype.card (ZMod Q)ˣ :=
    Nat.le_of_dvd hcard_pos orderOf_dvd_card
  have hcard_le_Q : Fintype.card (ZMod Q)ˣ ≤ Q := by
    have h1 := Fintype.card_le_of_injective (Units.val : (ZMod Q)ˣ → ZMod Q) Units.val_injective
    rwa [ZMod.card Q] at h1
  have hpow_one : ((b : ZMod Q) ^ roughPeriod b p n n₀) = 1 := by
    rw [hord_eq, ← hu, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  have hmod : b ^ roughPeriod b p n n₀ ≡ 1 [MOD Q] := by
    refine (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_
    simpa only [Nat.cast_pow, Nat.cast_one] using hpow_one
  have h1le : 1 ≤ b ^ roughPeriod b p n n₀ := Nat.one_le_pow _ _ (by omega)
  exact ⟨by omega, by omega, (Nat.modEq_iff_dvd' h1le).mp hmod.symm⟩

private lemma roughPhase_periodic (b : ℕ) (hb : 2 ≤ b) {p n : ℕ → ℕ}
    (hp : ∀ j, (p j).Prime ∧ (p j).Coprime b) (n₀ h : ℕ) :
    ∀ k : ℕ,
      eCircle ((h : ℝ) * ((b : ℝ) ^ (k + roughPeriod b p n n₀) *
          (roughPartialRat b p n n₀ : ℝ))) =
        eCircle ((h : ℝ) * ((b : ℝ) ^ k * (roughPartialRat b p n n₀ : ℝ))) := by
  intro k
  set T : ℕ := roughPeriod b p n n₀
  set q : ℚ := roughPartialRat b p n n₀
  obtain ⟨_, _, hQ_dvd⟩ := roughPeriod_props b hb hp n₀
  have hden_dvd : q.den ∣ b ^ T - 1 :=
    dvd_trans (roughPartialRat_den_dvd_roughMod b (fun j => (hp j).1.pos) n₀) hQ_dvd
  obtain ⟨c, hc⟩ := hden_dvd
  have h1le : 1 ≤ b ^ T := Nat.one_le_pow _ _ (by omega)
  have hq_mul : ((b ^ T - 1 : ℕ) : ℝ) * (q : ℝ) = ((c : ℤ) * q.num : ℤ) := by
    have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    rw [Rat.cast_def, hc]
    push_cast
    field_simp [hden_ne]
  have hdiff : (b : ℝ) ^ (k + T) = (b : ℝ) ^ k + (b : ℝ) ^ k * ((b ^ T - 1 : ℕ) : ℝ) := by
    have hbT : ((b ^ T - 1 : ℕ) : ℝ) = (b : ℝ) ^ T - 1 := by
      rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one]
    rw [hbT, pow_add]
    ring
  let K : ℤ := (h : ℤ) * (b : ℤ) ^ k * ((c : ℤ) * q.num)
  have hstep :
      (h : ℝ) * ((b : ℝ) ^ (k + T) * (q : ℝ)) =
        (h : ℝ) * ((b : ℝ) ^ k * (q : ℝ)) + (K : ℝ) := by
    rw [hdiff]
    have hK_real : (K : ℝ) = (h : ℝ) * ((b : ℝ) ^ k * (((b ^ T - 1 : ℕ) : ℝ) * (q : ℝ))) := by
      rw [hq_mul]
      simp only [K]
      push_cast
      ring
    rw [hK_real]
    ring
  rw [hstep, eCircle_add_int]

private lemma rough_idx_lt_log_add_one {p n : ℕ → ℕ} (hp : ∀ j, (p j).Prime)
    {ε : ℝ} (hε : 0 < ε)
    (hgrowth : ∀ j, (∏ i ∈ Finset.range (j + 1), (p i : ℝ)) ^ (3 + ε) ≤ (n j : ℝ))
    {N j : ℕ} (hnj : n j ≤ N) : j < Nat.log 2 N + 1 := by
  have hprod_ge : (2 : ℝ) ^ (j + 1) ≤ ∏ i ∈ Finset.range (j + 1), (p i : ℝ) := by
    have hnat : 2 ^ (j + 1) ≤ ∏ i ∈ Finset.range (j + 1), p i := by
      calc
        2 ^ (j + 1) = ∏ _i ∈ Finset.range (j + 1), 2 := by
          rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ i ∈ Finset.range (j + 1), p i :=
          Finset.prod_le_prod fun i _ => (hp i).two_le
    exact_mod_cast hnat
  have h1le : (1 : ℝ) ≤ ∏ i ∈ Finset.range (j + 1), (p i : ℝ) := by
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
    linarith
  have hrpow_ge : ∏ i ∈ Finset.range (j + 1), (p i : ℝ) ≤
      (∏ i ∈ Finset.range (j + 1), (p i : ℝ)) ^ (3 + ε) := by
    conv_lhs => rw [← Real.rpow_one (∏ i ∈ Finset.range (j + 1), (p i : ℝ))]
    exact Real.rpow_le_rpow_of_exponent_le h1le (by linarith)
  have hpow_le_N : 2 ^ (j + 1) ≤ N := by
    have hR : ((2 ^ (j + 1) : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      exact hprod_ge.trans (hrpow_ge.trans ((hgrowth j).trans (by exact_mod_cast hnj)))
    exact_mod_cast hR
  have hle_log : j + 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hpow_le_N
  omega

private lemma roughPeriod_le_rpow (b : ℕ) (hb : 2 ≤ b) {p n : ℕ → ℕ}
    (hp : ∀ j, (p j).Prime ∧ (p j).Coprime b) (hn_mono : StrictMono n)
    {ε : ℝ} (hε : 0 < ε)
    (hgrowth : ∀ j, (∏ i ∈ Finset.range (j + 1), (p i : ℝ)) ^ (3 + ε) ≤ (n j : ℝ))
    {n₀ N : ℕ} (hn₀N : n₀ ≤ N) (hN : 1 ≤ N) :
    (roughPeriod b p n n₀ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (3 + ε)) := by
  have hle_Q : (roughPeriod b p n n₀ : ℝ) ≤ (roughMod p n n₀ : ℝ) := by
    exact_mod_cast (roughPeriod_props b hb hp n₀).2.1
  refine hle_Q.trans ?_
  cases hJ : roughCount n n₀ with
  | zero =>
    have hQ1 : roughMod p n n₀ = 1 := by simp [roughMod, hJ]
    rw [hQ1, Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
  | succ j =>
    have hj_lt : j < roughCount n n₀ := by omega
    have hnj_le : n j ≤ N := ((lt_roughCount_iff hn_mono n₀ j).mp hj_lt).trans hn₀N
    have hQ_eq : (roughMod p n n₀ : ℝ) = ∏ i ∈ Finset.range (j + 1), (p i : ℝ) := by
      simp [roughMod, hJ, Nat.cast_prod]
    have hpow : (roughMod p n n₀ : ℝ) ^ (3 + ε) ≤ (N : ℝ) := by
      rw [hQ_eq]
      exact (hgrowth j).trans (by exact_mod_cast hnj_le)
    have h3ε : (0 : ℝ) < 3 + ε := by linarith
    calc
      (roughMod p n n₀ : ℝ)
        = ((roughMod p n n₀ : ℝ) ^ (3 + ε)) ^ ((1 : ℝ) / (3 + ε)) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel h3ε.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / (3 + ε)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hpow (by positivity)

private lemma strictMono_add_le {n : ℕ → ℕ} (hn_mono : StrictMono n) (j t : ℕ) :
    n j + t ≤ n (j + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hlt : n (j + t) < n (j + t + 1) := hn_mono (Nat.lt_succ_self _)
    rw [show j + (t + 1) = j + t + 1 by omega]
    omega

private lemma roughSquarefreeBBP_plateau_decomp (b : ℕ) (hb : 2 ≤ b) (p n : ℕ → ℕ)
    (hp : ∀ j, 1 ≤ p j) (hn_mono : StrictMono n)
    {n₀ n₁ k : ℕ} (hkn₀ : n₀ ≤ k) (hkn₁ : k < n₁)
    (hkick : ∀ j, n₀ < n j → n₁ ≤ n j) :
    ∃ T : ℝ, 0 ≤ T ∧
      T ≤ 2 * ((b : ℝ)⁻¹) ^ (n₁ - k) ∧
      (b : ℝ) ^ k * roughSquarefreeBBP b p n =
        (b : ℝ) ^ (k - n₀) * (roughPartialRat b p n n₀ : ℝ) + T := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hbinv_lt : (b : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < b by omega))
  let f : ℕ → ℝ := fun j => (1 : ℝ) / ((p j : ℝ) * (b : ℝ) ^ (n j))
  have hf_sum : Summable f := summable_roughSquarefreeBBP b hb p n hp hn_mono
  set J : ℕ := roughCount n n₀
  have hsplit : roughSquarefreeBBP b p n = (∑ j ∈ Finset.range J, f j) + ∑' t : ℕ, f (t + J) := by
    unfold roughSquarefreeBBP
    exact (hf_sum.sum_add_tsum_nat_add J).symm
  have hhead_mul :
      (b : ℝ) ^ k * ∑ j ∈ Finset.range J, f j =
        (b : ℝ) ^ (k - n₀) * (roughPartialRat b p n n₀ : ℝ) := by
    rw [Finset.mul_sum]
    have hcast : (roughPartialRat b p n n₀ : ℝ) =
        ∑ j ∈ Finset.range J, ((b : ℝ) ^ (n₀ - n j)) / (p j : ℝ) := by
      unfold roughPartialRat
      push_cast
      rfl
    rw [hcast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hnj_le : n j ≤ n₀ := (lt_roughCount_iff hn_mono n₀ j).mp (Finset.mem_range.mp hj)
    have hexp : k = (k - n₀) + (n₀ - n j) + n j := by omega
    have hbn_ne : (b : ℝ) ^ (n j) ≠ 0 := pow_ne_zero _ hbpos.ne'
    have hp_ne : (p j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hp j; omega)
    dsimp only [f]
    conv_lhs => rw [hexp, pow_add, pow_add]
    field_simp [hbn_ne, hp_ne]
  refine ⟨(b : ℝ) ^ k * ∑' t : ℕ, f (t + J),
    mul_nonneg (pow_nonneg hbpos.le k) (tsum_nonneg fun _ => by positivity), ?_, ?_⟩
  · have htail_sum : Summable (fun t : ℕ => ((b : ℝ)⁻¹) ^ (t + n₁)) := by
      have hgeom : Summable (fun t : ℕ => ((b : ℝ)⁻¹) ^ t) :=
        summable_geometric_of_lt_one (by positivity) hbinv_lt
      simpa only [pow_add] using hgeom.mul_right (((b : ℝ)⁻¹) ^ n₁)
    have htail_le : (∑' t : ℕ, f (t + J)) ≤ ∑' t : ℕ, ((b : ℝ)⁻¹) ^ (t + n₁) := by
      refine Summable.tsum_le_tsum (fun t => ?_) (hf_sum.comp_injective (add_left_injective J))
        htail_sum
      have hJ_gt : n₀ < n J := by
        by_contra hle
        have hlt := (lt_roughCount_iff hn_mono n₀ J).mpr (Nat.le_of_not_lt hle)
        omega
      have hnJ_ge : n₁ ≤ n J := hkick J hJ_gt
      have hnt_ge : t + n₁ ≤ n (t + J) := by
        rw [add_comm t J]
        have := strictMono_add_le hn_mono J t
        omega
      have hp1 : (1 : ℝ) ≤ (p (t + J) : ℝ) := by exact_mod_cast hp (t + J)
      have hbn : (0 : ℝ) < (b : ℝ) ^ (n (t + J)) := pow_pos hbpos _
      have h1 : f (t + J) ≤ ((b : ℝ)⁻¹) ^ (n (t + J)) := by
        dsimp only [f]
        rw [inv_pow, ← one_div]
        exact one_div_le_one_div_of_le hbn (le_mul_of_one_le_left hbn.le hp1)
      exact h1.trans (pow_le_pow_of_le_one (by positivity) hbinv_lt.le hnt_ge)
    have hgeom_val : (∑' t : ℕ, ((b : ℝ)⁻¹) ^ (t + n₁)) =
        ((b : ℝ)⁻¹) ^ n₁ * (1 - (b : ℝ)⁻¹)⁻¹ := by
      have heq : (fun t : ℕ => ((b : ℝ)⁻¹) ^ (t + n₁)) =
          fun t : ℕ => ((b : ℝ)⁻¹) ^ n₁ * ((b : ℝ)⁻¹) ^ t := by
        ext t
        rw [pow_add, mul_comm]
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hbinv_lt]
    have hinv_le2 : (1 - (b : ℝ)⁻¹)⁻¹ ≤ 2 := by
      have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      have hbinv_le : (b : ℝ)⁻¹ ≤ (1 : ℝ) / 2 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hb2
      have hpos : (0 : ℝ) < 1 - (b : ℝ)⁻¹ := by linarith
      rw [inv_le_comm₀ hpos (by norm_num)]
      linarith
    have hpow_cancel : (b : ℝ) ^ k * ((b : ℝ)⁻¹) ^ n₁ = ((b : ℝ)⁻¹) ^ (n₁ - k) := by
      have h1 : n₁ = k + (n₁ - k) := by omega
      conv_lhs => rw [h1, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hbpos.ne', one_pow,
        one_mul]
    calc
      (b : ℝ) ^ k * ∑' t : ℕ, f (t + J)
        ≤ (b : ℝ) ^ k * ∑' t : ℕ, ((b : ℝ)⁻¹) ^ (t + n₁) :=
          mul_le_mul_of_nonneg_left htail_le (pow_nonneg hbpos.le k)
      _ = ((b : ℝ) ^ k * ((b : ℝ)⁻¹) ^ n₁) * (1 - (b : ℝ)⁻¹)⁻¹ := by rw [hgeom_val]; ring
      _ = ((b : ℝ)⁻¹) ^ (n₁ - k) * (1 - (b : ℝ)⁻¹)⁻¹ := by rw [hpow_cancel]
      _ ≤ ((b : ℝ)⁻¹) ^ (n₁ - k) * 2 := mul_le_mul_of_nonneg_left hinv_le2 (by positivity)
      _ = 2 * ((b : ℝ)⁻¹) ^ (n₁ - k) := mul_comm _ _
  · rw [hsplit, mul_add, hhead_mul]

/-! ### Shared plateau decomposition and logarithmic decay helpers -/

private lemma predBBP_plateau_decomp (b : ℕ) (hb : 2 ≤ b) (P : ℕ → Prop)
    (hP1 : ∀ m, P m → 1 ≤ m) {n₀ n₁ k : ℕ} (hkn₀ : n₀ ≤ k) (hkn₁ : k < n₁)
    (hkick : ∀ m, n₀ < m → m < n₁ → ¬ P m) :
    open scoped Classical in
    ∃ T : ℝ, 0 ≤ T ∧
      T ≤ 2 * ((b : ℝ)⁻¹) ^ (n₁ - k) ∧
      (b : ℝ) ^ k * (∑' m : ℕ, if P m then (1 : ℝ) / ((m : ℝ) * (b : ℝ) ^ m) else 0) =
        (b : ℝ) ^ (k - n₀) *
          ((∑ m ∈ (Finset.Icc 1 n₀).filter P, ((b : ℚ) ^ (n₀ - m)) / (m : ℚ) : ℚ) : ℝ) + T := by
  classical
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hbinv_lt : (b : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < b by omega))
  let f : ℕ → ℝ := fun m => if P m then (1 : ℝ) / ((m : ℝ) * (b : ℝ) ^ m) else 0
  have hf_sum : Summable f := by
    refine Summable.of_nonneg_of_le (fun m => by dsimp only [f]; split_ifs <;> positivity)
      (fun m => ?_) (summable_geometric_of_lt_one (by positivity) hbinv_lt)
    dsimp only [f]
    split_ifs with hm
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hP1 m hm
      have hbm : (0 : ℝ) < (b : ℝ) ^ m := pow_pos hbpos m
      rw [inv_pow, ← one_div]
      exact one_div_le_one_div_of_le hbm (le_mul_of_one_le_left hbm.le hm1)
    · positivity
  have hsplit : (∑' m : ℕ, f m) = (∑ m ∈ Finset.range n₁, f m) + ∑' t : ℕ, f (t + n₁) :=
    (hf_sum.sum_add_tsum_nat_add n₁).symm
  have hhead : ∑ m ∈ Finset.range n₁, f m =
      ∑ m ∈ (Finset.Icc 1 n₀).filter P, (1 : ℝ) / ((m : ℝ) * (b : ℝ) ^ m) := by
    have hsub : Finset.Icc 1 n₀ ⊆ Finset.range n₁ := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]
      omega
    have h1 : ∑ m ∈ Finset.range n₁, f m = ∑ m ∈ Finset.Icc 1 n₀, f m := by
      symm
      refine Finset.sum_subset hsub fun m hm hmnot => ?_
      rw [Finset.mem_range] at hm
      rw [Finset.mem_Icc] at hmnot
      have hnot : ¬ P m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · intro hpm; exact absurd (hP1 0 hpm) (by omega)
        · exact hkick m (by omega) hm
      simp only [f, hnot, ↓reduceIte]
    rw [h1, Finset.sum_filter]
  have hhead_mul :
      (b : ℝ) ^ k * ∑ m ∈ Finset.range n₁, f m =
        (b : ℝ) ^ (k - n₀) *
          ((∑ m ∈ (Finset.Icc 1 n₀).filter P, ((b : ℚ) ^ (n₀ - m)) / (m : ℚ) : ℚ) : ℝ) := by
    rw [hhead, Finset.mul_sum]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have hexp : k = (k - n₀) + (n₀ - m) + m := by omega
    have hbm_ne : (b : ℝ) ^ m ≠ 0 := pow_ne_zero m hbpos.ne'
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    conv_lhs => rw [hexp, pow_add, pow_add]
    field_simp [hbm_ne, hm_ne]
  refine ⟨(b : ℝ) ^ k * ∑' t : ℕ, f (t + n₁), ?_, ?_, ?_⟩
  · refine mul_nonneg (pow_nonneg hbpos.le k) (tsum_nonneg fun t => ?_)
    dsimp only [f]
    split_ifs <;> positivity
  · have htail_sum : Summable (fun t : ℕ => ((b : ℝ)⁻¹) ^ (t + n₁)) := by
      have hgeom : Summable (fun t : ℕ => ((b : ℝ)⁻¹) ^ t) :=
        summable_geometric_of_lt_one (by positivity) hbinv_lt
      simpa only [pow_add] using hgeom.mul_right (((b : ℝ)⁻¹) ^ n₁)
    have htail_le : (∑' t : ℕ, f (t + n₁)) ≤ ∑' t : ℕ, ((b : ℝ)⁻¹) ^ (t + n₁) := by
      refine Summable.tsum_le_tsum (fun t => ?_) (hf_sum.comp_injective (add_left_injective n₁))
        htail_sum
      dsimp only [f]
      split_ifs with hm
      · have hm1 : (1 : ℝ) ≤ ((t + n₁ : ℕ) : ℝ) := by exact_mod_cast hP1 _ hm
        have hbm : (0 : ℝ) < (b : ℝ) ^ (t + n₁) := pow_pos hbpos _
        rw [inv_pow, ← one_div]
        exact one_div_le_one_div_of_le hbm (le_mul_of_one_le_left hbm.le hm1)
      · positivity
    have hgeom_val : (∑' t : ℕ, ((b : ℝ)⁻¹) ^ (t + n₁)) =
        ((b : ℝ)⁻¹) ^ n₁ * (1 - (b : ℝ)⁻¹)⁻¹ := by
      have heq : (fun t : ℕ => ((b : ℝ)⁻¹) ^ (t + n₁)) =
          fun t : ℕ => ((b : ℝ)⁻¹) ^ n₁ * ((b : ℝ)⁻¹) ^ t := by
        ext t
        rw [pow_add, mul_comm]
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hbinv_lt]
    have hinv_le2 : (1 - (b : ℝ)⁻¹)⁻¹ ≤ 2 := by
      have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      have hbinv_le : (b : ℝ)⁻¹ ≤ (1 : ℝ) / 2 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hb2
      have hpos : (0 : ℝ) < 1 - (b : ℝ)⁻¹ := by linarith
      rw [inv_le_comm₀ hpos (by norm_num)]
      linarith
    have hpow_cancel : (b : ℝ) ^ k * ((b : ℝ)⁻¹) ^ n₁ = ((b : ℝ)⁻¹) ^ (n₁ - k) := by
      have h1 : n₁ = k + (n₁ - k) := by omega
      conv_lhs => rw [h1, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hbpos.ne', one_pow,
        one_mul]
    calc
      (b : ℝ) ^ k * ∑' t : ℕ, f (t + n₁)
        ≤ (b : ℝ) ^ k * ∑' t : ℕ, ((b : ℝ)⁻¹) ^ (t + n₁) :=
          mul_le_mul_of_nonneg_left htail_le (pow_nonneg hbpos.le k)
      _ = ((b : ℝ) ^ k * ((b : ℝ)⁻¹) ^ n₁) * (1 - (b : ℝ)⁻¹)⁻¹ := by rw [hgeom_val]; ring
      _ = ((b : ℝ)⁻¹) ^ (n₁ - k) * (1 - (b : ℝ)⁻¹)⁻¹ := by rw [hpow_cancel]
      _ ≤ ((b : ℝ)⁻¹) ^ (n₁ - k) * 2 := mul_le_mul_of_nonneg_left hinv_le2 (by positivity)
      _ = 2 * ((b : ℝ)⁻¹) ^ (n₁ - k) := mul_comm _ _
  · rw [hsplit, mul_add, hhead_mul]

private lemma twoTier_tendsto_nat_log_pow_mul_rpow_neg {m : ℕ} (hm : 2 ≤ m) (k : ℕ)
    {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto
      (fun N : ℕ => (((Nat.log m N : ℕ) : ℝ) + 1) ^ k * (N : ℝ) ^ (-β))
      Filter.atTop (nhds 0) := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  let α : ℝ := β / (2 * ((k : ℝ) + 1))
  have hα : 0 < α := by positivity
  let C : ℝ := 1 / (α * Real.log (m : ℝ)) + 1
  have hC : 0 < C := by positivity
  have hzero : Filter.Tendsto (fun N : ℕ => C ^ k * (N : ℝ) ^ (-(β / 2)))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < β / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul (C ^ k)
  refine squeeze_zero' (Filter.Eventually.of_forall fun N => by positivity) ?_ hzero
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_le : ((Nat.log m N : ℕ) : ℝ) + 1 ≤ C * (N : ℝ) ^ α := by
    have hpow : ((m : ℝ) ^ Nat.log m N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self m (by omega)
    have hlog1 : ((Nat.log m N : ℕ) : ℝ) * Real.log (m : ℝ) ≤ Real.log (N : ℝ) := by
      have h := Real.log_le_log (pow_pos (by linarith) _) hpow
      rwa [Real.log_pow] at h
    have hlog2 : Real.log (N : ℝ) * α ≤ (N : ℝ) ^ α := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos α)
      rw [Real.log_rpow hNpos α] at h
      linarith
    have hlog3 : ((Nat.log m N : ℕ) : ℝ) ≤ (1 / (α * Real.log (m : ℝ))) * (N : ℝ) ^ α := by
      rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos hα hlogm_pos)]
      nlinarith
    have h1le_rpow : (1 : ℝ) ≤ (N : ℝ) ^ α := Real.one_le_rpow hNge1 hα.le
    dsimp only [C]
    linarith
  have hpow_le : (((Nat.log m N : ℕ) : ℝ) + 1) ^ k ≤ C ^ k * (N : ℝ) ^ ((k : ℝ) * α) := by
    calc
      (((Nat.log m N : ℕ) : ℝ) + 1) ^ k
        ≤ (C * (N : ℝ) ^ α) ^ k := pow_le_pow_left₀ (by positivity) hlog_le k
      _ = C ^ k * ((N : ℝ) ^ α) ^ k := mul_pow _ _ _
      _ = C ^ k * (N : ℝ) ^ ((k : ℝ) * α) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ α) k, ← Real.rpow_mul hNpos.le, mul_comm α (k : ℝ)]
  have hexp_le : (k : ℝ) * α + (-β) ≤ -(β / 2) := by
    have hka : (k : ℝ) * α ≤ β / 2 := by
      dsimp only [α]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      calc
        (k : ℝ) * (β / (2 * ((k : ℝ) + 1)))
          ≤ ((k : ℝ) + 1) * (β / (2 * ((k : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = β / 2 := by field_simp [hk1.ne']
    linarith
  calc
    (((Nat.log m N : ℕ) : ℝ) + 1) ^ k * (N : ℝ) ^ (-β)
      ≤ (C ^ k * (N : ℝ) ^ ((k : ℝ) * α)) * (N : ℝ) ^ (-β) :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity)
    _ = C ^ k * (N : ℝ) ^ ((k : ℝ) * α + (-β)) := by rw [mul_assoc, ← Real.rpow_add hNpos]
    _ ≤ C ^ k * (N : ℝ) ^ (-(β / 2)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hNge1 hexp_le) (by positivity)

private lemma twoTier_eventually_trim (b : ℕ) (hb : 2 ≤ b) {α : ℝ}
    (hα : 0 < α) (hα_le : α ≤ 1 / 4) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ((2 * Nat.log b N + 2 : ℕ) : ℝ) + 1 + (N : ℝ) ^ (1 - α) ≤ (N : ℝ) ^ (1 - α / 2) := by
  have hpos1 : (0 : ℝ) < 1 - α / 2 := by linarith
  have hlim : Filter.Tendsto
      (fun N : ℕ =>
        2 * (((Nat.log b N : ℕ) : ℝ) + 1) * (N : ℝ) ^ (-(1 - α / 2)) +
          (N : ℝ) ^ (-(1 - α / 2)) + (N : ℝ) ^ (-(α / 2)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto
        (fun N : ℕ => 2 * ((((Nat.log b N : ℕ) : ℝ) + 1) ^ 1 * (N : ℝ) ^ (-(1 - α / 2))))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        (twoTier_tendsto_nat_log_pow_mul_rpow_neg hb 1 hpos1).const_mul 2
    have h2 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 - α / 2)))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def] using
        (tendsto_rpow_neg_atTop hpos1).comp tendsto_natCast_atTop_atTop
    have h3 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(α / 2)))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def] using
        (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < α / 2)).comp tendsto_natCast_atTop_atTop
    have h1' : Filter.Tendsto
        (fun N : ℕ => 2 * (((Nat.log b N : ℕ) : ℝ) + 1) * (N : ℝ) ^ (-(1 - α / 2)))
        Filter.atTop (nhds 0) :=
      h1.congr fun N => by rw [pow_one]; ring
    simpa only [add_zero] using (h1'.add h2).add h3
  filter_upwards [hlim.eventually (Iio_mem_nhds zero_lt_one),
    Filter.eventually_ge_atTop 1] with N hlt hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ (1 - α / 2) := Real.rpow_pos_of_pos hNpos _
  have hmul := mul_le_mul_of_nonneg_right hlt.le hNpow_pos.le
  rw [one_mul] at hmul
  have hc1 : (N : ℝ) ^ (-(1 - α / 2)) * (N : ℝ) ^ (1 - α / 2) = 1 := by
    rw [← Real.rpow_add hNpos, neg_add_cancel, Real.rpow_zero]
  have hc2 : (N : ℝ) ^ (-(α / 2)) * (N : ℝ) ^ (1 - α / 2) = (N : ℝ) ^ (1 - α) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have hsimp :
      (2 * (((Nat.log b N : ℕ) : ℝ) + 1) * (N : ℝ) ^ (-(1 - α / 2)) +
        (N : ℝ) ^ (-(1 - α / 2)) + (N : ℝ) ^ (-(α / 2))) * (N : ℝ) ^ (1 - α / 2) =
      ((2 * Nat.log b N + 2 : ℕ) : ℝ) + 1 + (N : ℝ) ^ (1 - α) := by
    push_cast
    calc
      (2 * ((Nat.log b N : ℝ) + 1) * (N : ℝ) ^ (-(1 - α / 2)) +
          (N : ℝ) ^ (-(1 - α / 2)) + (N : ℝ) ^ (-(α / 2))) * (N : ℝ) ^ (1 - α / 2)
        = 2 * ((Nat.log b N : ℝ) + 1) * ((N : ℝ) ^ (-(1 - α / 2)) * (N : ℝ) ^ (1 - α / 2)) +
            (N : ℝ) ^ (-(1 - α / 2)) * (N : ℝ) ^ (1 - α / 2) +
            (N : ℝ) ^ (-(α / 2)) * (N : ℝ) ^ (1 - α / 2) := by ring
      _ = 2 * ((Nat.log b N : ℝ) + 1) * 1 + 1 + (N : ℝ) ^ (1 - α) := by rw [hc1, hc2]
      _ = 2 * (Nat.log b N : ℝ) + 2 + 1 + (N : ℝ) ^ (1 - α) := by ring
  linarith

/-! ### Unified single-scale Weyl average bound for two-tier BBP series -/

/-- Universal plateau margin `α(ε) = min (1 / 4) (ε / (6 * (3 + ε)))` ensuring
`1 / ((3 + ε) * (1 - α)) < (1 - 2 * α) / 3` independently of `|S|`. -/
private noncomputable def twoTierMargin (ε : ℝ) : ℝ :=
  min ((1 : ℝ) / 4) (ε / (6 * (3 + ε)))

private lemma twoTierMargin_props {ε : ℝ} (hε : 0 < ε) :
    let α := twoTierMargin ε
    0 < α ∧ α ≤ (1 : ℝ) / 4 ∧
      (1 : ℝ) / ((3 + ε) * (1 - α)) < (1 - 2 * α) / 3 := by
  intro α
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le4 : α ≤ (1 : ℝ) / 4 := min_le_left _ _
  have hα_leε : α ≤ ε / (6 * (3 + ε)) := min_le_right _ _
  have h3ε : (0 : ℝ) < 3 + ε := by linarith
  have h1mα : (0 : ℝ) < 1 - α := by linarith
  have hprod : 3 < (3 + ε) * (1 - α) * (1 - 2 * α) := by
    have h6 : 6 * (3 + ε) * α ≤ ε := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * (3 + ε))).mp hα_leε
      linarith
    have hsq : 0 ≤ 2 * (3 + ε) * α ^ 2 := by positivity
    nlinarith
  refine ⟨hα_pos, hα_le4, ?_⟩
  rw [div_lt_div_iff₀ (mul_pos h3ε h1mα) (by norm_num)]
  linarith

private lemma weyl_avg_twoTier_le (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ) (hS_ne : S.Nonempty)
    (p n : ℕ → ℕ) (hp : ∀ j, (p j).Prime ∧ (p j).Coprime b) (hn_mono : StrictMono n)
    {ε : ℝ} (hε : 0 < ε)
    (hgrowth : ∀ j, (∏ i ∈ Finset.range (j + 1), (p i : ℝ)) ^ (3 + ε) ≤ (n j : ℝ))
    (θ_sm : ℝ) (P_sm : ℕ → Prop) (q_sm : ℕ → ℚ) (P_h : ℝ) (hPh_pos : 0 < P_h)
    {h : ℕ} {N : ℕ} (hN16 : 16 ≤ N)
    (htrim :
      ((2 * Nat.log b N + 2 : ℕ) : ℝ) + 1 + (N : ℝ) ^ (1 - twoTierMargin ε) ≤
        (N : ℝ) ^ (1 - twoTierMargin ε / 2))
    (hN_alpha : (4 : ℝ) ≤ (N : ℝ) ^ (1 - twoTierMargin ε))
    (hPh_le : 2 * P_h ≤ (N : ℝ) ^ (twoTierMargin ε))
    (hcount_sm :
      open scoped Classical in
      ((Finset.Ioo (Nat.floor ((N : ℝ) ^ (1 - twoTierMargin ε))) N).filter P_sm).card ≤
        (Nat.log 2 N + 1) ^ S.card)
    (hdecomp_sm : ∀ n₀ n₁ k : ℕ, 1 ≤ n₀ → n₀ ≤ k → k < n₁ →
      (∀ m, n₀ < m → m < n₁ → ¬ P_sm m) →
      ∃ T : ℝ, 0 ≤ T ∧ T ≤ 2 * ((b : ℝ)⁻¹) ^ (n₁ - k) ∧
        (b : ℝ) ^ k * θ_sm = (b : ℝ) ^ (k - n₀) * (q_sm n₀ : ℝ) + T)
    (hnc_sm : ∀ n₀ : ℕ, 1 ≤ n₀ → n₀ ≤ N →
      let q_h : ℚ := (h : ℚ) * q_sm n₀
      1 ≤ q_h.den ∧ Nat.Coprime q_h.num.natAbs q_h.den ∧
        (∀ q, q.Prime → q ∣ q_h.den → q ∈ S) ∧
        q_h.den ≤ n₀ ^ S.card ∧ (n₀ : ℝ) / P_h ≤ (q_h.den : ℝ))
    {σ C : ℝ} (hσ_pos : 0 < σ) (hC_pos : 0 < C)
    (hAD :
      ∀ (M : ℕ), 1 ≤ M → (∀ q, q.Prime → q ∣ M → q ∈ S) →
      ∀ (a : ℤ), Nat.Coprime a.natAbs M →
      ∀ (T : ℕ), 1 ≤ T →
      ∀ (φ : ℕ → ℝ), (∀ k, eCircle (φ (k + T)) = eCircle (φ k)) →
      ∀ (L : ℕ), 1 ≤ L →
        (L : ℝ) ^ (1 - 2 * twoTierMargin ε) ≤ (M : ℝ) →
        (M : ℝ) ≤ (L : ℝ) ^ (2 * (S.card : ℝ)) →
        (T : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / ((3 + ε) * (1 - twoTierMargin ε))) →
        ‖∑ k ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ k / (M : ℝ) + φ k)‖ ≤
          C * (L : ℝ) * (L : ℝ) ^ (-σ)) :
    ‖(∑ k ∈ Finset.range N,
        Complex.exp
          (2 * Real.pi * Complex.I * (h : ℂ) *
            (((b : ℝ) ^ k * (θ_sm + roughSquarefreeBBP b p n) : ℝ) : ℂ))) / (N : ℂ)‖ ≤
      (N : ℝ) ^ (-twoTierMargin ε) +
        2 * ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ S.card + ((Nat.log 2 N : ℕ) : ℝ) + 2) *
          (N : ℝ) ^ (-(twoTierMargin ε / 2)) +
        8 * Real.pi * (h : ℝ) * (N : ℝ) ^ (-(2 : ℝ)) +
        C * (N : ℝ) ^ (-(σ / 2)) := by
  classical
  set α : ℝ := twoTierMargin ε
  obtain ⟨hα_pos, hα_le4, _⟩ := twoTierMargin_props hε
  let s : ℕ := S.card
  have hs_pos : 0 < s := Finset.card_pos.mpr hS_ne
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  let N₀ : ℕ := Nat.floor ((N : ℝ) ^ (1 - α))
  let T_short : ℕ := Nat.ceil ((N : ℝ) ^ (1 - α / 2))
  let Δ : ℕ := 2 * Nat.log b N + 2
  have hN0_le_rpow : (N₀ : ℝ) ≤ (N : ℝ) ^ (1 - α) := Nat.floor_le (by positivity)
  have hN0_ge_half : (N : ℝ) ^ (1 - α) / 2 ≤ (N₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (1 - α))
    linarith
  have hN0_ge1 : 1 ≤ N₀ := by
    have : (1 : ℝ) ≤ (N₀ : ℝ) := by linarith
    exact_mod_cast this
  have hN0_lt_N : N₀ < N := by
    have hlt : (N : ℝ) ^ (1 - α) < (N : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt hNgt1 (by linarith)
    have : (N₀ : ℝ) < (N : ℝ) := lt_of_le_of_lt hN0_le_rpow hlt
    exact_mod_cast this
  let F : ℕ → ℂ := fun k => eCircle ((h : ℝ) * ((b : ℝ) ^ k * (θ_sm + roughSquarefreeBBP b p n)))
  have hsum_eq :
      ‖(∑ k ∈ Finset.range N,
          Complex.exp
            (2 * Real.pi * Complex.I * (h : ℂ) *
              (((b : ℝ) ^ k * (θ_sm + roughSquarefreeBBP b p n) : ℝ) : ℂ))) / (N : ℂ)‖ =
        ‖∑ k ∈ Finset.range N, F k‖ / (N : ℝ) := by
    rw [norm_div, Complex.norm_natCast]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [F, eCircle, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  rw [hsum_eq]
  have hrange_split :
      ∑ k ∈ Finset.range N, F k =
        (∑ k ∈ Finset.range N₀, F k) + ∑ k ∈ Finset.Ico N₀ N, F k :=
    (Finset.sum_range_add_sum_Ico F hN0_lt_N.le).symm
  have hprefix_le : ‖∑ k ∈ Finset.range N₀, F k‖ ≤ (N : ℝ) ^ (1 - α) := by
    calc
      ‖∑ k ∈ Finset.range N₀, F k‖
        ≤ ∑ k ∈ Finset.range N₀, ‖F k‖ := norm_sum_le _ _
      _ = (N₀ : ℝ) := by simp [F, norm_eCircle]
      _ ≤ (N : ℝ) ^ (1 - α) := hN0_le_rpow
  -- Partition `[N₀, N)` along the combined smooth + rough kicks in `(N₀, N)`.
  let K_sm : Finset ℕ := (Finset.Ioo N₀ N).filter P_sm
  let K_rg : Finset ℕ :=
    ((Finset.range (Nat.log 2 N + 1)).image n).filter (fun m => N₀ < m ∧ m < N)
  let K_in : Finset ℕ := K_sm ∪ K_rg
  let L_kicks : List ℕ := K_in.sort (· ≤ ·)
  have hL_sorted : L_kicks.Pairwise (· < ·) := by
    have hle : L_kicks.Pairwise (· ≤ ·) := K_in.pairwise_sort (· ≤ ·)
    have hnd : L_kicks.Pairwise (· ≠ ·) := K_in.sort_nodup (· ≤ ·)
    exact (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2
  have hL_mem : ∀ x ∈ L_kicks, N₀ < x ∧ x < N := by
    intro x hx
    rw [Finset.mem_sort] at hx
    rcases Finset.mem_union.mp hx with hsm | hrg
    · exact Finset.mem_Ioo.mp (Finset.mem_filter.mp hsm).1
    · exact (Finset.mem_filter.mp hrg).2
  have hL_len_le : L_kicks.length ≤ (Nat.log 2 N + 1) ^ s + (Nat.log 2 N + 1) := by
    rw [Finset.length_sort]
    have hrg_le : K_rg.card ≤ Nat.log 2 N + 1 := by
      calc
        K_rg.card ≤ ((Finset.range (Nat.log 2 N + 1)).image n).card := Finset.card_filter_le _ _
        _ ≤ (Finset.range (Nat.log 2 N + 1)).card := Finset.card_image_le
        _ = Nat.log 2 N + 1 := Finset.card_range _
    exact (Finset.card_union_le K_sm K_rg).trans (Nat.add_le_add hcount_sm hrg_le)
  let A_const : ℝ := 2 * (N : ℝ) ^ (1 - α / 2)
  let B_rate : ℝ := 8 * Real.pi * (h : ℝ) / (N : ℝ) ^ 2 + C * (N : ℝ) ^ (-(σ / 2))
  have hplateau : ∀ pair ∈ splitIntervals N₀ L_kicks N,
      ‖∑ k ∈ Finset.Ico pair.1 pair.2, F k‖ ≤ A_const + B_rate * ((pair.2 - pair.1 : ℕ) : ℝ) := by
    intro pair hpair
    obtain ⟨hn0_ge, hn0_le, hn1_le, hno_kick⟩ :=
      splitIntervals_mem_props hN0_lt_N.le L_kicks hL_sorted hL_mem hpair
    set n₀ : ℕ := pair.1
    set n₁ : ℕ := pair.2
    have hkick_sm : ∀ m, n₀ < m → m < n₁ → ¬ P_sm m := by
      intro m hm1 hm2 hpm
      have hmem : m ∈ K_in :=
        Finset.mem_union_left K_rg
          (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hpm⟩)
      exact hno_kick m hm1 hm2 ((Finset.mem_sort (· ≤ ·)).mpr hmem)
    have hkick_rg : ∀ j, n₀ < n j → n₁ ≤ n j := by
      intro j hgt
      by_contra hlt
      have hnj_lt : n j < n₁ := Nat.lt_of_not_ge hlt
      have hj_lt : j < Nat.log 2 N + 1 :=
        rough_idx_lt_log_add_one (fun i => (hp i).1) hε hgrowth (by omega : n j ≤ N)
      have hmem_rg : n j ∈ K_rg := Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, rfl⟩, by omega, by omega⟩
      exact hno_kick (n j) hgt hnj_lt
        ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_right K_sm hmem_rg))
    by_cases hshort : n₁ - n₀ < T_short
    · have htriv : ‖∑ k ∈ Finset.Ico n₀ n₁, F k‖ ≤ ((n₁ - n₀ : ℕ) : ℝ) := by
        calc
          ‖∑ k ∈ Finset.Ico n₀ n₁, F k‖
            ≤ ∑ k ∈ Finset.Ico n₀ n₁, ‖F k‖ := norm_sum_le _ _
          _ = ((n₁ - n₀ : ℕ) : ℝ) := by simp [F, norm_eCircle, Nat.card_Ico]
      have hT_le : (T_short : ℝ) ≤ (N : ℝ) ^ (1 - α / 2) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hle_A : ((n₁ - n₀ : ℕ) : ℝ) ≤ A_const := by
        have h1 : ((n₁ - n₀ : ℕ) : ℝ) ≤ (T_short : ℝ) := by exact_mod_cast hshort.le
        dsimp only [A_const]
        have hΔnn : (0 : ℝ) ≤ ((2 * Nat.log b N + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hNnn : (0 : ℝ) ≤ (N : ℝ) ^ (1 - α) := by positivity
        linarith
      have hBnn : 0 ≤ B_rate * ((n₁ - n₀ : ℕ) : ℝ) := by positivity
      linarith
    · have hlong : T_short ≤ n₁ - n₀ := Nat.le_of_not_lt hshort
      have hlen_ge : (N : ℝ) ^ (1 - α / 2) ≤ ((n₁ - n₀ : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hlong)
      have hΔ_le_len : Δ ≤ n₁ - n₀ := by
        have h1 : (Δ : ℝ) ≤ ((n₁ - n₀ : ℕ) : ℝ) := by
          dsimp only [Δ]
          have hNnn : (0 : ℝ) ≤ (N : ℝ) ^ (1 - α) := by positivity
          linarith
        exact_mod_cast h1
      have hn0_le_trim : n₀ ≤ n₁ - Δ := by omega
      have htrim_le_n1 : n₁ - Δ ≤ n₁ := Nat.sub_le n₁ Δ
      set L_p : ℕ := (n₁ - Δ) - n₀
      have hLp_eq : (L_p : ℝ) = ((n₁ - n₀ : ℕ) : ℝ) - (Δ : ℝ) := by
        have hnat : L_p + Δ = n₁ - n₀ := by omega
        have hR : (L_p : ℝ) + (Δ : ℝ) = ((n₁ - n₀ : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hLp_ge : (N : ℝ) ^ (1 - α) ≤ (L_p : ℝ) := by
        dsimp only [Δ] at hLp_eq
        linarith
      have hLp_ge1 : 1 ≤ L_p := by
        have : (1 : ℝ) ≤ (L_p : ℝ) := by linarith
        exact_mod_cast this
      have hLp_le_len : (L_p : ℝ) ≤ ((n₁ - n₀ : ℕ) : ℝ) := by
        exact_mod_cast (show L_p ≤ n₁ - n₀ by omega)
      have hLp_le_N : (L_p : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show L_p ≤ N by omega)
      rw [← Finset.sum_Ico_consecutive F hn0_le_trim htrim_le_n1]
      have htail_norm : ‖∑ k ∈ Finset.Ico (n₁ - Δ) n₁, F k‖ ≤ (Δ : ℝ) := by
        calc
          ‖∑ k ∈ Finset.Ico (n₁ - Δ) n₁, F k‖
            ≤ ∑ k ∈ Finset.Ico (n₁ - Δ) n₁, ‖F k‖ := norm_sum_le _ _
          _ = ((n₁ - (n₁ - Δ) : ℕ) : ℝ) := by simp [F, norm_eCircle, Nat.card_Ico]
          _ = (Δ : ℝ) := by
            have : n₁ - (n₁ - Δ) = Δ := by omega
            rw [this]
      -- Additive smooth + rough rational approximation on `[n₀, n₁ - Δ)`.
      let q_h : ℚ := (h : ℚ) * q_sm n₀
      let a : ℤ := q_h.num
      let M : ℕ := q_h.den
      obtain ⟨hM_ge1, hM_cop, hM_smooth, hM_le_n0, hM_lo_n0⟩ :=
        hnc_sm n₀ (by omega) (by omega)
      let φ : ℕ → ℝ := fun r => (h : ℝ) * ((b : ℝ) ^ r * (roughPartialRat b p n n₀ : ℝ))
      let G : ℕ → ℂ := fun k =>
        eCircle ((a : ℝ) * (b : ℝ) ^ (k - n₀) / (M : ℝ) + φ (k - n₀))
      have hpert : ∀ k ∈ Finset.Ico n₀ (n₁ - Δ),
          ‖F k - G k‖ ≤ 8 * Real.pi * (h : ℝ) / (N : ℝ) ^ 2 := by
        intro k hk
        have hk_ge : n₀ ≤ k := (Finset.mem_Ico.mp hk).1
        have hk_lt : k < n₁ - Δ := (Finset.mem_Ico.mp hk).2
        have hΔ_le_diff : Δ ≤ n₁ - k := by omega
        obtain ⟨T₁, hT1_nn, hT1_le, hdec1⟩ :=
          hdecomp_sm n₀ n₁ k (by omega) hk_ge (by omega) hkick_sm
        obtain ⟨T₂, hT2_nn, hT2_le, hdec2⟩ :=
          roughSquarefreeBBP_plateau_decomp b hb p n (fun j => (hp j).1.pos) hn_mono
            hk_ge (by omega) hkick_rg
        have harg : (h : ℝ) * ((b : ℝ) ^ k * (θ_sm + roughSquarefreeBBP b p n)) =
            ((a : ℝ) * (b : ℝ) ^ (k - n₀) / (M : ℝ) + φ (k - n₀)) + (h : ℝ) * (T₁ + T₂) := by
          have hqh_real : (q_h : ℝ) = (a : ℝ) / (M : ℝ) := Rat.cast_def q_h
          have hqh_mul : (h : ℝ) * (q_sm n₀ : ℝ) = (q_h : ℝ) := by
            simp only [q_h, Rat.cast_mul, Rat.cast_natCast]
          have hsm_part :
              (h : ℝ) * ((b : ℝ) ^ (k - n₀) * (q_sm n₀ : ℝ)) =
                (a : ℝ) * (b : ℝ) ^ (k - n₀) / (M : ℝ) := by
            calc
              (h : ℝ) * ((b : ℝ) ^ (k - n₀) * (q_sm n₀ : ℝ))
                = (b : ℝ) ^ (k - n₀) * ((h : ℝ) * (q_sm n₀ : ℝ)) := by ring
              _ = (b : ℝ) ^ (k - n₀) * ((a : ℝ) / (M : ℝ)) := by rw [hqh_mul, hqh_real]
              _ = (a : ℝ) * (b : ℝ) ^ (k - n₀) / (M : ℝ) := by ring
          rw [mul_add, hdec1, hdec2]
          dsimp only [φ]
          linarith
        have hT_N2 : T₁ + T₂ ≤ 4 / (N : ℝ) ^ 2 := by
          have hbinv_le1 : (b : ℝ)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ b by omega))
          have hpow_mono : ((b : ℝ)⁻¹) ^ (n₁ - k) ≤ ((b : ℝ)⁻¹) ^ Δ :=
            pow_le_pow_of_le_one (by positivity) hbinv_le1 hΔ_le_diff
          have hN_lt_b : N < b ^ (Nat.log b N + 1) :=
            Nat.lt_pow_succ_log_self (by omega : 1 < b) N
          have hN2_le : (N : ℝ) ^ 2 ≤ (b : ℝ) ^ Δ := by
            have hnat : N ^ 2 ≤ b ^ Δ := by
              calc
                N ^ 2 ≤ (b ^ (Nat.log b N + 1)) ^ 2 := Nat.pow_le_pow_left hN_lt_b.le 2
                _ = b ^ ((Nat.log b N + 1) * 2) := (pow_mul b _ 2).symm
                _ = b ^ Δ := by congr 1; dsimp only [Δ]; omega
            exact_mod_cast hnat
          have hinv_le : ((b : ℝ)⁻¹) ^ Δ ≤ 1 / (N : ℝ) ^ 2 := by
            rw [inv_pow, ← one_div]
            exact one_div_le_one_div_of_le (pow_pos hNpos 2) hN2_le
          have h4eq : 4 * (1 / (N : ℝ) ^ 2) = 4 / (N : ℝ) ^ 2 := by ring
          linarith
        calc
          ‖F k - G k‖
            = ‖eCircle (((a : ℝ) * (b : ℝ) ^ (k - n₀) / (M : ℝ) + φ (k - n₀)) +
                  (h : ℝ) * (T₁ + T₂)) -
                eCircle ((a : ℝ) * (b : ℝ) ^ (k - n₀) / (M : ℝ) + φ (k - n₀))‖ := by
              simp only [F, G, harg]
          _ ≤ 2 * Real.pi * |(h : ℝ) * (T₁ + T₂)| := norm_eCircle_add_sub_le _ _
          _ = 2 * Real.pi * ((h : ℝ) * (T₁ + T₂)) := by rw [abs_of_nonneg (by positivity)]
          _ ≤ 2 * Real.pi * ((h : ℝ) * (4 / (N : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hT_N2 (Nat.cast_nonneg h)) (by positivity)
          _ = 8 * Real.pi * (h : ℝ) / (N : ℝ) ^ 2 := by ring
      have hpert_sum :
          ‖(∑ k ∈ Finset.Ico n₀ (n₁ - Δ), F k) - ∑ k ∈ Finset.Ico n₀ (n₁ - Δ), G k‖ ≤
            (8 * Real.pi * (h : ℝ) / (N : ℝ) ^ 2) * (L_p : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        calc
          ‖∑ k ∈ Finset.Ico n₀ (n₁ - Δ), (F k - G k)‖
            ≤ ∑ k ∈ Finset.Ico n₀ (n₁ - Δ), ‖F k - G k‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.Ico n₀ (n₁ - Δ), (8 * Real.pi * (h : ℝ) / (N : ℝ) ^ 2) :=
              Finset.sum_le_sum hpert
          _ = (8 * Real.pi * (h : ℝ) / (N : ℝ) ^ 2) * (L_p : ℝ) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
      -- Verify hypotheses of `hAD` and bound the main exponential sum.
      have hG_eq : ∑ k ∈ Finset.Ico n₀ (n₁ - Δ), G k =
          ∑ r ∈ Finset.range L_p, eCircle ((a : ℝ) * (b : ℝ) ^ r / (M : ℝ) + φ r) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [G, Nat.add_sub_cancel_left]
      set T_rg : ℕ := roughPeriod b p n n₀
      have hTrg_pos : 1 ≤ T_rg := (roughPeriod_props b hb hp n₀).1
      have hLp_ge_sqrt : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (L_p : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)).trans hLp_ge
      have hM_lo : (L_p : ℝ) ^ (1 - 2 * α) ≤ (M : ℝ) := by
        have hn0_R : (N : ℝ) ^ (1 - α) / 2 ≤ (n₀ : ℝ) :=
          hN0_ge_half.trans (by exact_mod_cast hn0_ge)
        have h1 : (N : ℝ) ^ (1 - 2 * α) ≤ (N : ℝ) ^ (1 - α) / (2 * P_h) := by
          have hdiv : (N : ℝ) ^ (1 - α) / (N : ℝ) ^ α ≤ (N : ℝ) ^ (1 - α) / (2 * P_h) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hPh_le
          rwa [← Real.rpow_sub hNpos, show (1 - α) - α = 1 - 2 * α by ring] at hdiv
        have h2 : (N : ℝ) ^ (1 - α) / (2 * P_h) ≤ (n₀ : ℝ) / P_h := by
          rw [show (N : ℝ) ^ (1 - α) / (2 * P_h) = ((N : ℝ) ^ (1 - α) / 2) / P_h by ring]
          exact div_le_div_of_nonneg_right hn0_R hPh_pos.le
        have h3 : (L_p : ℝ) ^ (1 - 2 * α) ≤ (N : ℝ) ^ (1 - 2 * α) :=
          Real.rpow_le_rpow (Nat.cast_nonneg L_p) hLp_le_N (by linarith)
        exact h3.trans (h1.trans (h2.trans hM_lo_n0))
      have hM_hi : (M : ℝ) ≤ (L_p : ℝ) ^ (2 * (s : ℝ)) := by
        have hN_le_Lp2 : (N : ℝ) ≤ (L_p : ℝ) ^ (2 : ℕ) := by
          have hsq : ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) ≤ (L_p : ℝ) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (by positivity) hLp_ge_sqrt 2
          rwa [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
            show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hsq
        have hM_le_Ns : (M : ℝ) ≤ (N : ℝ) ^ s := by
          exact_mod_cast hM_le_n0.trans (Nat.pow_le_pow_left (by omega : n₀ ≤ N) s)
        calc
          (M : ℝ) ≤ (N : ℝ) ^ s := hM_le_Ns
          _ ≤ ((L_p : ℝ) ^ (2 : ℕ)) ^ s := pow_le_pow_left₀ hNpos.le hN_le_Lp2 s
          _ = (L_p : ℝ) ^ (2 * (s : ℝ)) := by
              rw [← pow_mul, ← Real.rpow_natCast]
              push_cast
              rfl
      have hT_hi : (T_rg : ℝ) ≤ (L_p : ℝ) ^ ((1 : ℝ) / ((3 + ε) * (1 - α))) := by
        have hT_N : (T_rg : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (3 + ε)) :=
          roughPeriod_le_rpow b hb hp hn_mono hε hgrowth (by omega : n₀ ≤ N) (by omega : 1 ≤ N)
        have hN_Lp : (N : ℝ) ≤ (L_p : ℝ) ^ ((1 : ℝ) / (1 - α)) := by
          have h1mα : (0 : ℝ) < 1 - α := by linarith
          calc
            (N : ℝ) = ((N : ℝ) ^ (1 - α)) ^ ((1 : ℝ) / (1 - α)) := by
              rw [← Real.rpow_mul hNpos.le, mul_one_div_cancel h1mα.ne', Real.rpow_one]
            _ ≤ (L_p : ℝ) ^ ((1 : ℝ) / (1 - α)) :=
              Real.rpow_le_rpow (by positivity) hLp_ge (by positivity)
        calc
          (T_rg : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (3 + ε)) := hT_N
          _ ≤ ((L_p : ℝ) ^ ((1 : ℝ) / (1 - α))) ^ ((1 : ℝ) / (3 + ε)) :=
              Real.rpow_le_rpow hNpos.le hN_Lp (by positivity)
          _ = (L_p : ℝ) ^ ((1 : ℝ) / ((3 + ε) * (1 - α))) := by
              rw [← Real.rpow_mul (Nat.cast_nonneg L_p)]
              congr 1
              have h3ε : (3 : ℝ) + ε ≠ 0 := by linarith
              have h1mα : (1 : ℝ) - α ≠ 0 := by linarith
              field_simp [h3ε, h1mα]
      have hLp_neg : (L_p : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (-(σ / 2)) := by
        calc
          (L_p : ℝ) ^ (-σ) ≤ ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ (-σ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hLp_ge_sqrt (by linarith)
          _ = (N : ℝ) ^ (-(σ / 2)) := by
            rw [← Real.rpow_mul hNpos.le]
            congr 1
            ring
      have hG_bound : ‖∑ k ∈ Finset.Ico n₀ (n₁ - Δ), G k‖ ≤
          (C * (N : ℝ) ^ (-(σ / 2))) * (L_p : ℝ) := by
        rw [hG_eq]
        calc
          ‖∑ r ∈ Finset.range L_p, eCircle ((a : ℝ) * (b : ℝ) ^ r / (M : ℝ) + φ r)‖
            ≤ C * (L_p : ℝ) * (L_p : ℝ) ^ (-σ) :=
              hAD M hM_ge1 hM_smooth a hM_cop T_rg hTrg_pos φ
                (roughPhase_periodic b hb hp n₀ h) L_p hLp_ge1 hM_lo hM_hi hT_hi
          _ ≤ C * (L_p : ℝ) * (N : ℝ) ^ (-(σ / 2)) :=
              mul_le_mul_of_nonneg_left hLp_neg (by positivity)
          _ = (C * (N : ℝ) ^ (-(σ / 2))) * (L_p : ℝ) := by ring
      have hmain_bound : ‖∑ k ∈ Finset.Ico n₀ (n₁ - Δ), F k‖ ≤ B_rate * ((n₁ - n₀ : ℕ) : ℝ) := by
        have htri : ‖∑ k ∈ Finset.Ico n₀ (n₁ - Δ), F k‖ ≤
            ‖(∑ k ∈ Finset.Ico n₀ (n₁ - Δ), F k) - ∑ k ∈ Finset.Ico n₀ (n₁ - Δ), G k‖ +
              ‖∑ k ∈ Finset.Ico n₀ (n₁ - Δ), G k‖ := by
          have := norm_add_le
            ((∑ k ∈ Finset.Ico n₀ (n₁ - Δ), F k) - ∑ k ∈ Finset.Ico n₀ (n₁ - Δ), G k)
            (∑ k ∈ Finset.Ico n₀ (n₁ - Δ), G k)
          simpa only [sub_add_cancel] using this
        have hB_Lp : ‖∑ k ∈ Finset.Ico n₀ (n₁ - Δ), F k‖ ≤ B_rate * (L_p : ℝ) := by
          dsimp only [B_rate]
          linarith
        exact hB_Lp.trans (mul_le_mul_of_nonneg_left hLp_le_len (by positivity))
      have hΔ_le_A : (Δ : ℝ) ≤ A_const := by
        dsimp only [Δ, A_const]
        have hNnn : (0 : ℝ) ≤ (N : ℝ) ^ (1 - α) := by positivity
        linarith
      calc
        ‖(∑ k ∈ Finset.Ico n₀ (n₁ - Δ), F k) + ∑ k ∈ Finset.Ico (n₁ - Δ) n₁, F k‖
          ≤ ‖∑ k ∈ Finset.Ico n₀ (n₁ - Δ), F k‖ + ‖∑ k ∈ Finset.Ico (n₁ - Δ) n₁, F k‖ :=
            norm_add_le _ _
        _ ≤ B_rate * ((n₁ - n₀ : ℕ) : ℝ) + (Δ : ℝ) := add_le_add hmain_bound htail_norm
        _ ≤ A_const + B_rate * ((n₁ - n₀ : ℕ) : ℝ) := by linarith
  -- Sum the plateau bounds across all intervals in `splitIntervals N₀ L_kicks N`.
  have hIco_bound :
      ‖∑ k ∈ Finset.Ico N₀ N, F k‖ ≤
        ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ s + ((Nat.log 2 N : ℕ) : ℝ) + 2) * A_const +
          B_rate * (N : ℝ) := by
    rw [sum_Ico_partition_by_list F hN0_lt_N.le L_kicks hL_sorted hL_mem]
    have h1 := norm_list_sum_le
      ((splitIntervals N₀ L_kicks N).map fun pair => ∑ k ∈ Finset.Ico pair.1 pair.2, F k)
    rw [List.map_map] at h1
    have h2 :
        ((splitIntervals N₀ L_kicks N).map fun pair => ‖∑ k ∈ Finset.Ico pair.1 pair.2, F k‖).sum ≤
          ((splitIntervals N₀ L_kicks N).map
            fun pair => A_const + B_rate * ((pair.2 - pair.1 : ℕ) : ℝ)).sum :=
      list_sum_map_le _ _ _ hplateau
    rw [list_sum_map_add, list_sum_map_const, list_sum_map_mul_left,
      splitIntervals_length, splitIntervals_sum_len hN0_lt_N.le L_kicks hL_sorted hL_mem] at h2
    have hlen_R : ((L_kicks.length + 1 : ℕ) : ℝ) ≤
        (((Nat.log 2 N : ℕ) : ℝ) + 1) ^ s + ((Nat.log 2 N : ℕ) : ℝ) + 2 := by
      have h1 : L_kicks.length + 1 ≤ (Nat.log 2 N + 1) ^ s + (Nat.log 2 N + 1) + 1 :=
        Nat.add_le_add_right hL_len_le 1
      have h2 : ((L_kicks.length + 1 : ℕ) : ℝ) ≤
          (((Nat.log 2 N + 1) ^ s + (Nat.log 2 N + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2 ⊢
      linarith
    have hsub_le : ((N - N₀ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N N₀
    calc
      ‖((splitIntervals N₀ L_kicks N).map fun pair => ∑ k ∈ Finset.Ico pair.1 pair.2, F k).sum‖
        ≤ ((L_kicks.length + 1 : ℕ) : ℝ) * A_const + B_rate * ((N - N₀ : ℕ) : ℝ) := h1.trans h2
      _ ≤ ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ s + ((Nat.log 2 N : ℕ) : ℝ) + 2) * A_const +
            B_rate * (N : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_right hlen_R (by positivity))
            (mul_le_mul_of_nonneg_left hsub_le (by positivity))
  have htotal :
      ‖∑ k ∈ Finset.range N, F k‖ ≤
        (N : ℝ) ^ (1 - α) +
          ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ s + ((Nat.log 2 N : ℕ) : ℝ) + 2) * A_const +
          B_rate * (N : ℝ) := by
    rw [hrange_split]
    exact (norm_add_le _ _).trans (by linarith [hprefix_le, hIco_bound])
  have hdiv : ‖∑ k ∈ Finset.range N, F k‖ / (N : ℝ) ≤
      (N : ℝ) ^ (1 - α) / (N : ℝ) +
        ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ s + ((Nat.log 2 N : ℕ) : ℝ) + 2) * (A_const / (N : ℝ)) +
        B_rate := by
    calc
      ‖∑ k ∈ Finset.range N, F k‖ / (N : ℝ)
        ≤ ((N : ℝ) ^ (1 - α) +
            ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ s + ((Nat.log 2 N : ℕ) : ℝ) + 2) * A_const +
            B_rate * (N : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right htotal hNpos.le
      _ = (N : ℝ) ^ (1 - α) / (N : ℝ) +
            ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ s + ((Nat.log 2 N : ℕ) : ℝ) + 2) *
              (A_const / (N : ℝ)) +
            B_rate := by
          field_simp [hNpos.ne']
  have heq1 : (N : ℝ) ^ (1 - α) / (N : ℝ) = (N : ℝ) ^ (-α) := by
    conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_sub hNpos]
    congr 1
    ring
  have heq2 : A_const / (N : ℝ) = 2 * (N : ℝ) ^ (-(α / 2)) := by
    dsimp only [A_const]
    rw [mul_div_assoc]
    congr 1
    conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_sub hNpos]
    congr 1
    ring
  have heq3 : (N : ℝ) ^ (-(2 : ℝ)) = 1 / (N : ℝ) ^ 2 := by
    rw [Real.rpow_neg hNpos.le, ← one_div]
    norm_cast
  have hB_eq : B_rate =
      8 * Real.pi * (h : ℝ) * (N : ℝ) ^ (-(2 : ℝ)) + C * (N : ℝ) ^ (-(σ / 2)) := by
    dsimp only [B_rate]
    rw [heq3]
    ring
  rw [heq1, heq2, hB_eq] at hdiv
  linarith

/-! ### Headline Theorem 1: Fixed-`S` two-tier squarefree-prime normality and disjunctivity -/

/-- Every positive-frequency Weyl average of the base-`b` orbit of `twoTierSmoothBBP b S p n`
vanishes under the universal `|S|`-independent threshold `Q_j ^ (3 + ε) ≤ n j`. -/
theorem tendsto_weyl_twoTierSmoothBBP (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ) (hS_ne : S.Nonempty)
    (hS : ∀ q ∈ S, q.Prime ∧ q.Coprime b) (p n : ℕ → ℕ)
    (hp : ∀ j, (p j).Prime ∧ (p j).Coprime b) (hn_mono : StrictMono n)
    {ε : ℝ} (hε : 0 < ε)
    (hgrowth : ∀ j, (∏ i ∈ Finset.range (j + 1), (p i : ℝ)) ^ (3 + ε) ≤ (n j : ℝ))
    (h : ℕ) (hh : 0 < h) :
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ k ∈ Finset.range N,
          Complex.exp
            (2 * Real.pi * Complex.I * (h : ℂ) *
              (((b : ℝ) ^ k * twoTierSmoothBBP b S p n : ℝ) : ℂ))) / (N : ℂ))
      Filter.atTop (nhds 0) := by
  classical
  set α : ℝ := twoTierMargin ε
  obtain ⟨hα_pos, hα_le4, hτ_lt⟩ := twoTierMargin_props hε
  let p₁ : ℕ := S.min' hS_ne
  have hp1_prime : p₁.Prime := (hS p₁ (Finset.min'_mem S hS_ne)).1
  let P_h : ℝ := (p₁ : ℝ) ^ (h.factorization p₁ + 1)
  have hPh_pos : 0 < P_h := pow_pos (Nat.cast_pos.mpr hp1_prime.pos) _
  obtain ⟨σ, hσ_pos, _, C, hC_pos, hAD⟩ :=
    incomplete_geom_expSum_two_tier_adaptive b hb S hS
      (1 - 2 * α) (2 * (S.card : ℝ)) ((1 : ℝ) / ((3 + ε) * (1 - α)))
      (by linarith) (by linarith) hτ_lt
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let g : ℕ → ℝ := fun N =>
    (N : ℝ) ^ (-α) +
      2 * ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ S.card + ((Nat.log 2 N : ℕ) : ℝ) + 2) *
        (N : ℝ) ^ (-(α / 2)) +
      8 * Real.pi * (h : ℝ) * (N : ℝ) ^ (-(2 : ℝ)) +
      C * (N : ℝ) ^ (-(σ / 2))
  have hg_zero : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have ht1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-α)) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def] using
        (tendsto_rpow_neg_atTop hα_pos).comp tendsto_natCast_atTop_atTop
    have ht2a : Filter.Tendsto
        (fun N : ℕ => (((Nat.log 2 N : ℕ) : ℝ) + 1) ^ S.card * (N : ℝ) ^ (-(α / 2)))
        Filter.atTop (nhds 0) :=
      twoTier_tendsto_nat_log_pow_mul_rpow_neg (le_refl 2) S.card (by linarith)
    have ht2b : Filter.Tendsto
        (fun N : ℕ => (((Nat.log 2 N : ℕ) : ℝ) + 1) ^ 1 * (N : ℝ) ^ (-(α / 2)))
        Filter.atTop (nhds 0) :=
      twoTier_tendsto_nat_log_pow_mul_rpow_neg (le_refl 2) 1 (by linarith)
    have ht2c : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(α / 2))) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def] using
        (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < α / 2)).comp tendsto_natCast_atTop_atTop
    have ht2 : Filter.Tendsto
        (fun N : ℕ =>
          2 * ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ S.card + ((Nat.log 2 N : ℕ) : ℝ) + 2) *
            (N : ℝ) ^ (-(α / 2)))
        Filter.atTop (nhds 0) := by
      have hsum := ((ht2a.add ht2b).add ht2c).const_mul 2
      simp only [add_zero, mul_zero] at hsum
      exact hsum.congr fun N => by rw [pow_one]; ring
    have ht3 : Filter.Tendsto (fun N : ℕ => 8 * Real.pi * (h : ℝ) * (N : ℝ) ^ (-(2 : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
          tendsto_natCast_atTop_atTop).const_mul (8 * Real.pi * (h : ℝ))
    have ht4 : Filter.Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(σ / 2))) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < σ / 2)).comp
          tendsto_natCast_atTop_atTop).const_mul C
    simpa only [add_zero] using ((ht1.add ht2).add ht3).add ht4
  have hev_alpha : ∀ᶠ N : ℕ in Filter.atTop, (4 : ℝ) ≤ (N : ℝ) ^ (1 - α) :=
    ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - α)).comp
      tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop 4)
  have hev_Ph : ∀ᶠ N : ℕ in Filter.atTop, 2 * P_h ≤ (N : ℝ) ^ α :=
    ((tendsto_rpow_atTop hα_pos).comp
      tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop (2 * P_h))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hg_zero
  filter_upwards [twoTier_eventually_trim b hb hα_pos hα_le4, hev_alpha, hev_Ph,
    Filter.eventually_ge_atTop 16] with N htrim hNα hPh hN16
  refine weyl_avg_twoTier_le b hb S hS_ne p n hp hn_mono hε hgrowth
    (smoothBBP b S) (IsSmooth S) (smoothPartialRat b S) P_h hPh_pos hN16 htrim hNα hPh ?_ ?_ ?_
    hσ_pos hC_pos hAD
  · have hsub : (Finset.Ioo (Nat.floor ((N : ℝ) ^ (1 - α))) N).filter (IsSmooth S) ⊆
        (Finset.Icc 1 N).filter (IsSmooth S) := by
      intro m hm
      have hm' := Finset.mem_filter.mp hm
      have hIoo := Finset.mem_Ioo.mp hm'.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm'.2.1, hIoo.2.le⟩, hm'.2⟩
    exact (Finset.card_le_card hsub).trans
      (smooth_count_le_log_pow S (fun q hq => (hS q hq).1) N)
  · intro n₀ n₁ k _ hkn₀ hkn₁ hkick
    exact predBBP_plateau_decomp b hb (IsSmooth S) (fun _ hm => hm.1) hkn₀ hkn₁ hkick
  · intro n₀ hn₀ _
    obtain ⟨h1, h2, h3, h4, h5⟩ := smallest_prime_no_cancellation b S hS_ne hS hn₀ hh
    exact ⟨h1, h2, h3.2, h4, h5⟩

/-- **Unconditional base-`b` normality of fixed-`S` two-tier squarefree-prime BBP constants
(Toy A1, fixed-`S` case)**:
for any base `b ≥ 2`, finite nonempty set `S` of primes coprime to `b`, primes `p j` coprime to `b`,
strictly increasing exponents `n j`, and `ε > 0` with
`(∏ i ∈ Finset.range (j + 1), p i) ^ (3 + ε) ≤ n j`, `twoTierSmoothBBP b S p n` is normal in
base `b` (in particular for any strictly increasing sequence of rough primes `p j ∉ S`). -/
theorem isNormalInBase_twoTierSmoothBBP (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ) (hS_ne : S.Nonempty)
    (hS : ∀ q ∈ S, q.Prime ∧ q.Coprime b) (p n : ℕ → ℕ)
    (hp : ∀ j, (p j).Prime ∧ (p j).Coprime b) (hn_mono : StrictMono n)
    {ε : ℝ} (hε : 0 < ε)
    (hgrowth : ∀ j, (∏ i ∈ Finset.range (j + 1), (p i : ℝ)) ^ (3 + ε) ≤ (n j : ℝ)) :
    IsNormalInBase b (twoTierSmoothBBP b S p n) :=
  isEquidistributed_of_weyl_criterion_pos (fun k : ℕ => (b : ℝ) ^ k * twoTierSmoothBBP b S p n)
    fun h hh => tendsto_weyl_twoTierSmoothBBP b hb S hS_ne hS p n hp hn_mono hε hgrowth h hh

/-- **Unconditional base-`b` disjunctivity of fixed-`S` two-tier squarefree-prime BBP constants**:
under the hypotheses of `isNormalInBase_twoTierSmoothBBP`, `twoTierSmoothBBP b S p n` is
disjunctive in base `b`. -/
theorem isDisjunctive_twoTierSmoothBBP (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ) (hS_ne : S.Nonempty)
    (hS : ∀ q ∈ S, q.Prime ∧ q.Coprime b) (p n : ℕ → ℕ)
    (hp : ∀ j, (p j).Prime ∧ (p j).Coprime b) (hn_mono : StrictMono n)
    {ε : ℝ} (hε : 0 < ε)
    (hgrowth : ∀ j, (∏ i ∈ Finset.range (j + 1), (p i : ℝ)) ^ (3 + ε) ≤ (n j : ℝ)) :
    IsDisjunctive b (twoTierSmoothBBP b S p n) :=
  isDisjunctive_of_isNormalInBase b hb (twoTierSmoothBBP b S p n)
    (twoTierSmoothBBP_nonneg b hb S p n)
    (isNormalInBase_twoTierSmoothBBP b hb S hS_ne hS p n hp hn_mono hε hgrowth)

/-! ### Headline Theorem 2: Growing-smoothness two-tier squarefree-prime normality -/

/-- Strictly increasing rough exponents satisfying
`(∏ i ∈ Finset.range (j + 1), p i) ^ (3 + ε) ≤ roughExponents p ε j`. -/
private noncomputable def roughExponents (p : ℕ → ℕ) (ε : ℝ) : ℕ → ℕ
  | 0 => Nat.ceil ((p 0 : ℝ) ^ (3 + ε))
  | j + 1 =>
      max (roughExponents p ε j + 1)
        (Nat.ceil ((∏ i ∈ Finset.range (j + 2), (p i : ℝ)) ^ (3 + ε)))

private lemma roughExponents_strictMono (p : ℕ → ℕ) (ε : ℝ) :
    StrictMono (roughExponents p ε) :=
  strictMono_nat_of_lt_succ fun j => by
    simp only [roughExponents]
    omega

private lemma roughExponents_growth (p : ℕ → ℕ) (ε : ℝ) (j : ℕ) :
    (∏ i ∈ Finset.range (j + 1), (p i : ℝ)) ^ (3 + ε) ≤ (roughExponents p ε j : ℝ) := by
  cases j with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.prod_singleton, roughExponents]
    exact Nat.le_ceil ((p 0 : ℝ) ^ (3 + ε))
  | succ j =>
    have h1 : (∏ i ∈ Finset.range (j + 2), (p i : ℝ)) ^ (3 + ε) ≤
        (Nat.ceil ((∏ i ∈ Finset.range (j + 2), (p i : ℝ)) ^ (3 + ε)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((∏ i ∈ Finset.range (j + 2), (p i : ℝ)) ^ (3 + ε)) : ℝ) ≤
        (roughExponents p ε (j + 1) : ℝ) := by
      change (Nat.ceil ((∏ i ∈ Finset.range (j + 2), (p i : ℝ)) ^ (3 + ε)) : ℝ) ≤
        ((max (roughExponents p ε j + 1)
          (Nat.ceil ((∏ i ∈ Finset.range (j + 2), (p i : ℝ)) ^ (3 + ε))) : ℕ) : ℝ)
      exact_mod_cast le_max_right (roughExponents p ε j + 1)
        (Nat.ceil ((∏ i ∈ Finset.range (j + 2), (p i : ℝ)) ^ (3 + ε)))
    exact h1.trans h2

private lemma exists_twoTier_stage_threshold (b : ℕ) (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    let α : ℝ := twoTierMargin ε
    let S_k : Finset ℕ := coprimePrimesUpTo b (smallestCoprimePrime b (by omega) + k)
    ∃ M_k : ℕ, ∃ σ C : ℝ,
      0 < σ ∧ 0 < C ∧
      (∀ (M : ℕ), 1 ≤ M → (∀ q, q.Prime → q ∣ M → q ∈ S_k) →
        ∀ (a : ℤ), Nat.Coprime a.natAbs M →
        ∀ (T : ℕ), 1 ≤ T →
        ∀ (φ : ℕ → ℝ), (∀ r, eCircle (φ (r + T)) = eCircle (φ r)) →
        ∀ (L : ℕ), 1 ≤ L →
          (L : ℝ) ^ (1 - 2 * α) ≤ (M : ℝ) →
          (M : ℝ) ≤ (L : ℝ) ^ (2 * (S_k.card : ℝ)) →
          (T : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / ((3 + ε) * (1 - α))) →
          ‖∑ r ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ r / (M : ℝ) + φ r)‖ ≤
            C * (L : ℝ) * (L : ℝ) ^ (-σ)) ∧
      (∀ N : ℕ, M_k ≤ N →
        2 * ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ S_k.card + ((Nat.log 2 N : ℕ) : ℝ) + 2) *
            (N : ℝ) ^ (-(α / 2)) +
          C * (N : ℝ) ^ (-(σ / 2)) ≤ 1 / ((k : ℝ) + 1)) := by
  intro α S_k
  obtain ⟨hα_pos, hα_le4, hτ_lt⟩ := twoTierMargin_props hε
  have hS : ∀ q ∈ S_k, q.Prime ∧ q.Coprime b := coprimePrimesUpTo_props b _
  obtain ⟨σ, hσ_pos, _, C, hC_pos, hAD⟩ :=
    incomplete_geom_expSum_two_tier_adaptive b hb S_k hS
      (1 - 2 * α) (2 * (S_k.card : ℝ)) ((1 : ℝ) / ((3 + ε) * (1 - α)))
      (by linarith) (by linarith) hτ_lt
  have herr_zero :
      Filter.Tendsto
        (fun N : ℕ =>
          2 * ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ S_k.card + ((Nat.log 2 N : ℕ) : ℝ) + 2) *
              (N : ℝ) ^ (-(α / 2)) +
            C * (N : ℝ) ^ (-(σ / 2)))
        Filter.atTop (nhds 0) := by
    have ht1a : Filter.Tendsto
        (fun N : ℕ => (((Nat.log 2 N : ℕ) : ℝ) + 1) ^ S_k.card * (N : ℝ) ^ (-(α / 2)))
        Filter.atTop (nhds 0) :=
      twoTier_tendsto_nat_log_pow_mul_rpow_neg (le_refl 2) S_k.card (by linarith)
    have ht1b : Filter.Tendsto
        (fun N : ℕ => (((Nat.log 2 N : ℕ) : ℝ) + 1) ^ 1 * (N : ℝ) ^ (-(α / 2)))
        Filter.atTop (nhds 0) :=
      twoTier_tendsto_nat_log_pow_mul_rpow_neg (le_refl 2) 1 (by linarith)
    have ht1c : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(α / 2))) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def] using
        (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < α / 2)).comp tendsto_natCast_atTop_atTop
    have ht1 : Filter.Tendsto
        (fun N : ℕ =>
          2 * ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ S_k.card + ((Nat.log 2 N : ℕ) : ℝ) + 2) *
            (N : ℝ) ^ (-(α / 2)))
        Filter.atTop (nhds 0) := by
      have hsum := ((ht1a.add ht1b).add ht1c).const_mul 2
      simp only [add_zero, mul_zero] at hsum
      exact hsum.congr fun N => by rw [pow_one]; ring
    have ht2 : Filter.Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(σ / 2))) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < σ / 2)).comp
          tendsto_natCast_atTop_atTop).const_mul C
    simpa only [add_zero] using ht1.add ht2
  have hev := herr_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M_k, hMk⟩ := hev
  exact ⟨M_k, σ, C, hσ_pos, hC_pos, hAD, fun N hN => (hMk N hN).le⟩

/-- Strictly increasing adaptive threshold sequence `T : ℕ → ℕ` dominating both the stage-`k`
Weyl error threshold `M_k` and `roughExponents p ε (k - 1) + 1` (ensuring `y (n j) < p j`). -/
private noncomputable def twoTierThreshold (b : ℕ) (hb : 2 ≤ b) (p : ℕ → ℕ)
    {ε : ℝ} (hε : 0 < ε) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      max (max (twoTierThreshold b hb p hε k + 1)
          (Classical.choose (exists_twoTier_stage_threshold b hb hε (k + 1))))
        (roughExponents p ε k + 1)

private lemma twoTierThreshold_strictMono (b : ℕ) (hb : 2 ≤ b) (p : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    StrictMono (twoTierThreshold b hb p hε) :=
  strictMono_nat_of_lt_succ fun k => by
    simp only [twoTierThreshold]
    omega

private lemma exists_lt_twoTierThreshold_succ (b : ℕ) (hb : 2 ≤ b) (p : ℕ → ℕ)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ k : ℕ, m < twoTierThreshold b hb p hε (k + 1) :=
  ⟨m, lt_of_lt_of_le (Nat.lt_succ_self m) ((twoTierThreshold_strictMono b hb p hε).id_le (m + 1))⟩

private noncomputable def twoTierStage (b : ℕ) (hb : 2 ≤ b) (p : ℕ → ℕ)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) : ℕ :=
  Nat.find (exists_lt_twoTierThreshold_succ b hb p hε m)

private noncomputable def twoTierSmoothBound (b : ℕ) (hb : 2 ≤ b) (p : ℕ → ℕ)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) : ℕ :=
  smallestCoprimePrime b (by omega) + twoTierStage b hb p hε m

private lemma twoTierThreshold_stage_le (b : ℕ) (hb : 2 ≤ b) (p : ℕ → ℕ)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    twoTierThreshold b hb p hε (twoTierStage b hb p hε m) ≤ m := by
  cases h : twoTierStage b hb p hε m with
  | zero => simp [twoTierThreshold]
  | succ j =>
    have hlt : j < twoTierStage b hb p hε m := by omega
    have hnot : ¬ m < twoTierThreshold b hb p hε (j + 1) :=
      Nat.find_min (exists_lt_twoTierThreshold_succ b hb p hε m) hlt
    omega

private lemma le_twoTierStage_of_threshold_le (b : ℕ) (hb : 2 ≤ b) (p : ℕ → ℕ)
    {ε : ℝ} (hε : 0 < ε) {k m : ℕ} (hm : twoTierThreshold b hb p hε k ≤ m) :
    k ≤ twoTierStage b hb p hε m := by
  by_contra hlt
  have h1 : twoTierStage b hb p hε m + 1 ≤ k := by omega
  have h2 : m < twoTierThreshold b hb p hε (twoTierStage b hb p hε m + 1) :=
    Nat.find_spec (exists_lt_twoTierThreshold_succ b hb p hε m)
  have h3 := (twoTierThreshold_strictMono b hb p hε).monotone h1
  omega

private lemma twoTierStage_monotone (b : ℕ) (hb : 2 ≤ b) (p : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    Monotone (twoTierStage b hb p hε) := fun m₁ m₂ hle =>
  Nat.find_min' (exists_lt_twoTierThreshold_succ b hb p hε m₁)
    (lt_of_le_of_lt hle (Nat.find_spec (exists_lt_twoTierThreshold_succ b hb p hε m₂)))

private lemma twoTierStage_tendsto (b : ℕ) (hb : 2 ≤ b) (p : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (twoTierStage b hb p hε) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro k
  exact ⟨twoTierThreshold b hb p hε k, fun m hm => le_twoTierStage_of_threshold_le b hb p hε hm⟩

private lemma twoTierSmoothBound_lt_prime (b : ℕ) (hb : 2 ≤ b) (p : ℕ → ℕ)
    (hp_mono : StrictMono p) (hp_gt : ∀ j, smallestCoprimePrime b (by omega) < p j)
    {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    twoTierSmoothBound b hb p hε (roughExponents p ε j) < p j := by
  have hp_add : smallestCoprimePrime b (by omega) + j < p j := by
    induction j with
    | zero => simpa using hp_gt 0
    | succ k ih =>
      have hlt : p k < p (k + 1) := hp_mono (Nat.lt_succ_self k)
      omega
  have hstage_le : twoTierStage b hb p hε (roughExponents p ε j) ≤ j := by
    refine Nat.find_min' (exists_lt_twoTierThreshold_succ b hb p hε (roughExponents p ε j)) ?_
    simp only [twoTierThreshold]
    omega
  unfold twoTierSmoothBound
  omega

private lemma tendsto_weyl_twoTierGrowBBP (b : ℕ) (hb : 2 ≤ b) (p : ℕ → ℕ)
    (hp : ∀ j, (p j).Prime ∧ (p j).Coprime b) {ε : ℝ} (hε : 0 < ε) (h : ℕ) (hh : 0 < h) :
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ k ∈ Finset.range N,
          Complex.exp
            (2 * Real.pi * Complex.I * (h : ℂ) *
              (((b : ℝ) ^ k *
                twoTierGrowBBP b (twoTierSmoothBound b hb p hε) p (roughExponents p ε) : ℝ) : ℂ))) /
          (N : ℂ))
      Filter.atTop (nhds 0) := by
  classical
  set α : ℝ := twoTierMargin ε
  obtain ⟨hα_pos, hα_le4, _⟩ := twoTierMargin_props hε
  let y : ℕ → ℕ := twoTierSmoothBound b hb p hε
  let n : ℕ → ℕ := roughExponents p ε
  have hy_mono : Monotone y := fun _ _ hle =>
    Nat.add_le_add_left (twoTierStage_monotone b hb p hε hle) _
  let p₁ : ℕ := smallestCoprimePrime b (by omega)
  have hp1_prime : p₁.Prime := smallestCoprimePrime_prime b (by omega)
  let P_h : ℝ := (p₁ : ℝ) ^ (h.factorization p₁ + 1)
  have hPh_pos : 0 < P_h := pow_pos (Nat.cast_pos.mpr hp1_prime.pos) _
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let g : ℕ → ℝ := fun N =>
    (N : ℝ) ^ (-α) +
      8 * Real.pi * (h : ℝ) * (N : ℝ) ^ (-(2 : ℝ)) +
      1 / ((twoTierStage b hb p hε N : ℝ) + 1)
  have hg_zero : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have ht1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-α)) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def] using
        (tendsto_rpow_neg_atTop hα_pos).comp tendsto_natCast_atTop_atTop
    have ht2 : Filter.Tendsto (fun N : ℕ => 8 * Real.pi * (h : ℝ) * (N : ℝ) ^ (-(2 : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
          tendsto_natCast_atTop_atTop).const_mul (8 * Real.pi * (h : ℝ))
    have hstage_R :
        Filter.Tendsto (fun N : ℕ => (twoTierStage b hb p hε N : ℝ) + 1)
          Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.comp (twoTierStage_tendsto b hb p hε)).atTop_add
        tendsto_const_nhds
    have ht3 : Filter.Tendsto (fun N : ℕ => 1 / ((twoTierStage b hb p hε N : ℝ) + 1))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hstage_R
    simpa only [add_zero] using (ht1.add ht2).add ht3
  have hev_alpha : ∀ᶠ N : ℕ in Filter.atTop, (4 : ℝ) ≤ (N : ℝ) ^ (1 - α) :=
    ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - α)).comp
      tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop 4)
  have hev_Ph : ∀ᶠ N : ℕ in Filter.atTop, 2 * P_h ≤ (N : ℝ) ^ α :=
    ((tendsto_rpow_atTop hα_pos).comp
      tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop (2 * P_h))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hg_zero
  filter_upwards [twoTier_eventually_trim b hb hα_pos hα_le4, hev_alpha, hev_Ph,
    Filter.eventually_ge_atTop 16,
    Filter.eventually_ge_atTop (twoTierThreshold b hb p hε 1)] with N htrim hNα hPh hN16 hNT1
  set k : ℕ := twoTierStage b hb p hε N
  have hk_ge1 : 1 ≤ k := le_twoTierStage_of_threshold_le b hb p hε hNT1
  have hMk_le_N : Classical.choose (exists_twoTier_stage_threshold b hb hε k) ≤ N := by
    have hstage : ∀ m : ℕ, 1 ≤ m →
        Classical.choose (exists_twoTier_stage_threshold b hb hε m) ≤
          twoTierThreshold b hb p hε m := by
      rintro (_ | j) hm
      · omega
      · simp only [twoTierThreshold]
        exact (le_max_right _ _).trans (le_max_left _ _)
    exact (hstage k hk_ge1).trans (twoTierThreshold_stage_le b hb p hε N)
  obtain ⟨σ, C, hσ_pos, hC_pos, hAD, herr⟩ :=
    Classical.choose_spec (exists_twoTier_stage_threshold b hb hε k)
  let S_k : Finset ℕ := coprimePrimesUpTo b (p₁ + k)
  have hS_ne : S_k.Nonempty := coprimePrimesUpTo_nonempty b (by omega) (Nat.le_add_right p₁ k)
  have hy1 : p₁ ≤ y 1 := Nat.le_add_right p₁ _
  have hbound :=
    weyl_avg_twoTier_le b hb S_k hS_ne p n hp (roughExponents_strictMono p ε) hε
      (roughExponents_growth p ε) (growSmoothBBP b y) (IsGrowSmooth y b)
      (growSmoothPartialRat b y) P_h hPh_pos hN16 htrim hNα hPh
      (by
        have hsub : (Finset.Ioo (Nat.floor ((N : ℝ) ^ (1 - α))) N).filter (IsGrowSmooth y b) ⊆
            (Finset.Icc 1 N).filter (IsGrowSmooth y b) := by
          intro m hm
          have hm' := Finset.mem_filter.mp hm
          have hIoo := Finset.mem_Ioo.mp hm'.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm'.2.1, hIoo.2.le⟩, hm'.2⟩
        exact (Finset.card_le_card hsub).trans (growSmooth_count_le_log_pow b hy_mono N))
      (fun n₀ n₁ r _ hrn₀ hrn₁ hkick =>
        predBBP_plateau_decomp b hb (IsGrowSmooth y b) (fun _ hm => hm.1) hrn₀ hrn₁ hkick)
      (fun n₀ hn₀ hn₀N => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := growSmooth_no_cancellation b (by omega) y hy_mono hy1 hn₀ hh
        have hsub : coprimePrimesUpTo b (y n₀) ⊆ S_k :=
          coprimePrimesUpTo_mono b (hy_mono hn₀N)
        have hcard_le : (coprimePrimesUpTo b (y n₀)).card ≤ S_k.card := Finset.card_le_card hsub
        exact ⟨h1, h2, fun q hq hqd => hsub (h3.2 q hq hqd),
          h4.trans (Nat.pow_le_pow_right (by omega) hcard_le), h5⟩)
      hσ_pos hC_pos hAD
  have herr_N := herr N hMk_le_N
  change ‖(∑ r ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) *
        (((b : ℝ) ^ r * (growSmoothBBP b y + roughSquarefreeBBP b p n) : ℝ) : ℂ))) / (N : ℂ)‖ ≤
    g N
  dsimp only [g, α, S_k, p₁, k] at hbound herr_N ⊢
  linarith

/-- **Unconditional base-`b` normality and disjunctivity of growing-smoothness two-tier
squarefree-prime BBP constants (Toy A1, growing-`y` case)**:
for every base `b ≥ 2`, every strictly increasing sequence `p` of primes coprime to `b` with
`smallestCoprimePrime b (by omega) < p j`, and every `ε > 0`, there exist a monotone threshold
`y → ∞` and strictly increasing exponents `n` such that:
1. `∀ j, y (n j) < p j` (so every rough prime `p j` enters genuinely squarefree outside `S(n j)`),
2. `∀ j, (∏ i ∈ Finset.range (j + 1), p i) ^ (3 + ε) ≤ n j`,
3. every prime coprime to `b` divides infinitely many active smooth terms of `growSmoothBBP b y`,
4. `twoTierGrowBBP b y p n` is both normal and disjunctive in base `b`. -/
theorem exists_twoTierGrowBBP_isNormalInBase (b : ℕ) (hb : 2 ≤ b) (p : ℕ → ℕ)
    (hp_mono : StrictMono p) (hp : ∀ j, (p j).Prime ∧ (p j).Coprime b)
    (hp_gt : ∀ j, smallestCoprimePrime b (by omega) < p j) {ε : ℝ} (hε : 0 < ε) :
    ∃ y n : ℕ → ℕ,
      Monotone y ∧
      Filter.Tendsto y Filter.atTop Filter.atTop ∧
      StrictMono n ∧
      (∀ j, y (n j) < p j) ∧
      (∀ j, (∏ i ∈ Finset.range (j + 1), (p i : ℝ)) ^ (3 + ε) ≤ (n j : ℝ)) ∧
      (∀ q : ℕ, q.Prime → Nat.Coprime q b → ∀ N : ℕ, ∃ m ≥ N, IsGrowSmooth y b m ∧ q ∣ m) ∧
      IsNormalInBase b (twoTierGrowBBP b y p n) ∧
      IsDisjunctive b (twoTierGrowBBP b y p n) := by
  let y : ℕ → ℕ := twoTierSmoothBound b hb p hε
  let n : ℕ → ℕ := roughExponents p ε
  have hy_mono : Monotone y := fun _ _ hle =>
    Nat.add_le_add_left (twoTierStage_monotone b hb p hε hle) _
  have hy_tendsto : Filter.Tendsto y Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp (twoTierStage_tendsto b hb p hε)) B
    refine ⟨N, fun m hm => ?_⟩
    have h1 := hN m hm
    unfold y twoTierSmoothBound
    omega
  have hinf : ∀ q : ℕ, q.Prime → Nat.Coprime q b → ∀ N : ℕ,
      ∃ m ≥ N, IsGrowSmooth y b m ∧ q ∣ m := by
    intro q hq hcop N
    let p₁ : ℕ := smallestCoprimePrime b (by omega)
    have hp1_le_q : p₁ ≤ q := smallestCoprimePrime_le b (by omega) hq hcop
    let k : ℕ := q - p₁
    let e : ℕ := max N (twoTierThreshold b hb p hε k) + 1
    refine ⟨q ^ e, ?_, ?_, dvd_pow_self q (by omega)⟩
    · have hlt : e < q ^ e := Nat.lt_pow_self hq.one_lt
      omega
    · refine ⟨Nat.one_le_pow _ _ hq.pos, hcop.pow_left e, fun r hr hrdvd => ?_⟩
      have hrq : r = q := ((hq.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow hrdvd)).symm
      have hTk_le : twoTierThreshold b hb p hε k ≤ q ^ e := by
        have hlt : e < q ^ e := Nat.lt_pow_self hq.one_lt
        omega
      have hk_le : k ≤ twoTierStage b hb p hε (q ^ e) :=
        le_twoTierStage_of_threshold_le b hb p hε hTk_le
      rw [hrq]
      unfold y twoTierSmoothBound
      change q ≤ p₁ + twoTierStage b hb p hε (q ^ e)
      omega
  have hnorm : IsNormalInBase b (twoTierGrowBBP b y p n) :=
    isEquidistributed_of_weyl_criterion_pos (fun k : ℕ => (b : ℝ) ^ k * twoTierGrowBBP b y p n)
      fun h hh => tendsto_weyl_twoTierGrowBBP b hb p hp hε h hh
  have hdisj : IsDisjunctive b (twoTierGrowBBP b y p n) :=
    isDisjunctive_of_isNormalInBase b hb (twoTierGrowBBP b y p n)
      (twoTierGrowBBP_nonneg b hb y p n) hnorm
  exact ⟨y, n, hy_mono, hy_tendsto, roughExponents_strictMono p ε,
    twoTierSmoothBound_lt_prime b hb p hp_mono hp_gt hε,
    roughExponents_growth p ε, hinf, hnorm, hdisj⟩

end PiDisjunctivity.Stoneham
