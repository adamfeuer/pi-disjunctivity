/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.Stoneham.WeylDifferencing
public import PiDisjunctivity.Stoneham.SimultaneousLTE
import Mathlib.Tactic

/-!
# Multi-prime incomplete geometric exponential-sum bounds

This module combines the exact-rational Weyl inequality (`weyl_inequality_exact_rat`) with the
simultaneous Lifting-the-Exponent polynomialization engine (`SimultaneousLTE`) to establish
uniform incomplete exponential-sum bounds for geometric progressions modulo arbitrary `S`-smooth
moduli `M`:

1. `coprime_mul_pow_of_smooth`: multiplying a coprime numerator by `b ^ k` preserves coprimality
   to any `S`-smooth modulus `M` when every `p ∈ S` is coprime to `b`.
2. `incomplete_geom_expSum_bound`: explicit degree-`d` incomplete Weyl bound for
   `∑_{n < L} e(a * b ^ n / M)` valid for all `L ≥ 1` and all `S`-smooth `M ≥ 1`.
3. `incomplete_geom_expSum_power_saving`: uniform power-saving bound `C * L * M ^ (-σ)` for all
   `L ≥ M ^ δ` (including the long-range regime `L > M` via block decomposition).
4. `incomplete_geom_expSum_power_saving_Ico`: shifted-interval version over `Finset.Ico N₁ N₂`.
-/

public section

namespace PiDisjunctivity.Stoneham

open scoped Real

/-! ### Congruence-class and block splitting of `Finset.range` -/

private lemma mul_add_lt_iff_lt_div {q L w z : ℕ} (hw : w < q) :
    q * z + w < L ↔ z < (L + q - 1 - w) / q := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le w) hw
  have hstep : z < (L + q - 1 - w) / q ↔ q * (z + 1) ≤ L + q - 1 - w := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hq, mul_comm]
  rw [hstep, mul_add, mul_one]
  omega

private lemma sum_range_mod_split {α : Type*} [AddCommMonoid α] (f : ℕ → α)
    {q : ℕ} (hq : 0 < q) (L : ℕ) :
    ∑ n ∈ Finset.range L, f n =
      ∑ w ∈ Finset.range q, ∑ z ∈ Finset.range ((L + q - 1 - w) / q), f (q * z + w) := by
  symm
  rw [Finset.sum_sigma' (Finset.range q) (fun w => Finset.range ((L + q - 1 - w) / q))
    (fun w z => f (q * z + w))]
  refine Finset.sum_nbij (fun p => q * p.2 + p.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    simp only [Finset.mem_range]
    exact (mul_add_lt_iff_lt_div hp.1).mpr hp.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    dsimp only at heq
    have hw : p₁.1 = p₂.1 := by
      have h1 : (q * p₁.2 + p₁.1) % q = p₁.1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp₁.1]
      have h2 : (q * p₂.2 + p₂.1) % q = p₂.1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp₂.1]
      rw [← h1, heq, h2]
    have hz : p₁.2 = p₂.2 := by
      have hmul : q * p₁.2 = q * p₂.2 := by omega
      exact Nat.eq_of_mul_eq_mul_left hq hmul
    cases p₁
    cases p₂
    simp only at hw hz
    subst hw hz
    rfl
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_range] at hn
    refine ⟨⟨n % q, n / q⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
      refine ⟨Nat.mod_lt n hq, ?_⟩
      rw [← mul_add_lt_iff_lt_div (Nat.mod_lt n hq), Nat.div_add_mod]
      exact hn
    · exact Nat.div_add_mod n q

private lemma sum_range_mod_split_card {q : ℕ} (hq : 0 < q) (L : ℕ) :
    ∑ w ∈ Finset.range q, (((L + q - 1 - w) / q : ℕ) : ℝ) = (L : ℝ) := by
  have h := sum_range_mod_split (fun _ : ℕ => (1 : ℝ)) hq L
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using h.symm

private lemma class_len_bounds {q L w : ℕ} (hw : w < q) (hL : 2 * q ≤ L) :
    1 ≤ (L + q - 1 - w) / q ∧
      (L + q - 1 - w) / q ≤ L ∧
      (L : ℝ) / (2 * (q : ℝ)) ≤ (((L + q - 1 - w) / q : ℕ) : ℝ) := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le w) hw
  set Z : ℕ := (L + q - 1 - w) / q
  have hZ_ge1 : 1 ≤ Z := by
    rw [Nat.le_div_iff_mul_le hq]
    omega
  have hZ_leL : Z ≤ L := by
    have hlt : Z < L + 1 := by
      rw [Nat.div_lt_iff_lt_mul hq]
      have hqL : L ≤ L * q := Nat.le_mul_of_pos_right L hq
      rw [add_mul, one_mul]
      omega
    omega
  have hZ_lower_nat : L ≤ 2 * q * Z := by
    have hdm : q * Z + (L + q - 1 - w) % q = L + q - 1 - w :=
      Nat.div_add_mod (L + q - 1 - w) q
    have hmod : (L + q - 1 - w) % q < q := Nat.mod_lt _ hq
    have hassoc : 2 * q * Z = 2 * (q * Z) := by ring
    omega
  have hZ_lower : (L : ℝ) / (2 * (q : ℝ)) ≤ (Z : ℝ) := by
    have hqR : (0 : ℝ) < 2 * (q : ℝ) := by
      have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      linarith
    rw [div_le_iff₀ hqR]
    have hR : (L : ℝ) ≤ 2 * (q : ℝ) * (Z : ℝ) := by exact_mod_cast hZ_lower_nat
    linarith
  exact ⟨hZ_ge1, hZ_leL, hZ_lower⟩

private lemma sum_range_mul_blocks {α : Type*} [AddCommMonoid α] (f : ℕ → α) (M q : ℕ) :
    ∑ n ∈ Finset.range (q * M), f n =
      ∑ k ∈ Finset.range q, ∑ j ∈ Finset.range M, f (k * M + j) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma sum_range_block_split {α : Type*} [AddCommMonoid α] (f : ℕ → α) (M q R : ℕ) :
    ∑ n ∈ Finset.range (q * M + R), f n =
      (∑ k ∈ Finset.range q, ∑ j ∈ Finset.range M, f (k * M + j)) +
        ∑ j ∈ Finset.range R, f (q * M + j) := by
  rw [Finset.sum_range_add, sum_range_mul_blocks]

/-! ### Coprimality preservation for `S`-smooth moduli -/

/-- Multiplying an integer `a` coprime to an `S`-smooth modulus `M` by `b ^ k` preserves
coprimality to `M`, provided every prime `p ∈ S` is coprime to `b`. -/
theorem coprime_mul_pow_of_smooth (b : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) {M : ℕ}
    (hM_smooth : ∀ p, p.Prime → p ∣ M → p ∈ S) {a : ℤ}
    (ha : Nat.Coprime a.natAbs M) (k : ℕ) :
    Nat.Coprime (a * (b : ℤ) ^ k).natAbs M := by
  have hbM : Nat.Coprime b M := by
    by_contra hnc
    rw [Nat.coprime_iff_gcd_eq_one] at hnc
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hnc
    have hpb : p ∣ b := dvd_trans hpdvd (Nat.gcd_dvd_left b M)
    have hpM : p ∣ M := dvd_trans hpdvd (Nat.gcd_dvd_right b M)
    have hcop : p.Coprime b := (hS p (hM_smooth p hp hpM)).2
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hpb)
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  exact ha.mul_left (hbM.pow_left k)

/-! ### Degree-`d` incomplete geometric exponential-sum bound -/

/-- Explicit constant `C(b, S, d, ε)` in `incomplete_geom_expSum_bound_explicit`. -/
@[expose] noncomputable def incompleteGeomBoundConst (b : ℕ) (S : Finset ℕ) (d : ℕ) (ε : ℝ) : ℝ :=
  let t₀ : ℕ := basePeriod b S
  let D_fac : ℕ := leadingDenLowerFactor b S d
  let C_W : ℝ := weylConst d ε
  let θ : ℝ := (1 : ℝ) / (2 : ℝ) ^ (d - 1)
  let K_D : ℝ := max (D_fac : ℝ) ((2 * (t₀ : ℝ)) ^ d)
  max ((2 * (t₀ : ℝ)) ^ θ) (C_W * K_D ^ θ)

/-- The explicit constant `incompleteGeomBoundConst b S d ε` is strictly positive. -/
theorem incompleteGeomBoundConst_pos (b : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (d : ℕ) (ε : ℝ) :
    0 < incompleteGeomBoundConst b S d ε := by
  unfold incompleteGeomBoundConst
  have ht0_pos : (0 : ℝ) < (basePeriod b S : ℝ) := Nat.cast_pos.mpr (basePeriod_pos b S hS)
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) (le_max_left _ _)

/-- Explicit upper bound on `incompleteGeomBoundConst b S d ε` for `d ≥ 2` and `ε > 0`. -/
theorem incompleteGeomBoundConst_le (b : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (d : ℕ) (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    incompleteGeomBoundConst b S d ε ≤
      weylConst d ε *
        max (leadingDenLowerFactor b S d : ℝ) ((2 * (basePeriod b S : ℝ)) ^ d) := by
  unfold incompleteGeomBoundConst
  dsimp only
  set t₀ : ℕ := basePeriod b S
  set D_fac : ℕ := leadingDenLowerFactor b S d
  set C_W : ℝ := weylConst d ε
  set θ : ℝ := (1 : ℝ) / (2 : ℝ) ^ (d - 1)
  set K_D : ℝ := max (D_fac : ℝ) ((2 * (t₀ : ℝ)) ^ d)
  have ht0_ge1 : (1 : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast basePeriod_pos b S hS
  have h2t0_ge1 : (1 : ℝ) ≤ 2 * (t₀ : ℝ) := by linarith
  have h2t0_le_KD : 2 * (t₀ : ℝ) ≤ K_D := by
    have hpow : 2 * (t₀ : ℝ) ≤ (2 * (t₀ : ℝ)) ^ d := by
      conv_lhs => rw [← pow_one (2 * (t₀ : ℝ))]
      exact pow_le_pow_right₀ h2t0_ge1 (by omega)
    exact hpow.trans (le_max_right _ _)
  have hKD_ge1 : 1 ≤ K_D := h2t0_ge1.trans h2t0_le_KD
  have hCW_ge1 : 1 ≤ C_W := one_le_weylConst d hd hε
  have hθ_le1 : θ ≤ 1 := by
    dsimp only [θ]
    have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := one_le_pow₀ (by norm_num)
    exact div_le_one_of_le₀ h2pow (by positivity)
  apply max_le
  · have h1 : (2 * (t₀ : ℝ)) ^ θ ≤ 2 * (t₀ : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (2 * (t₀ : ℝ))]
      exact Real.rpow_le_rpow_of_exponent_le h2t0_ge1 hθ_le1
    have h2 : 2 * (t₀ : ℝ) ≤ C_W * K_D := by nlinarith
    exact h1.trans h2
  · have h1 : K_D ^ θ ≤ K_D := by
      conv_rhs => rw [← Real.rpow_one K_D]
      exact Real.rpow_le_rpow_of_exponent_le hKD_ge1 hθ_le1
    exact mul_le_mul_of_nonneg_left h1 (by linarith)

/-- **Explicit multi-prime incomplete geometric exponential-sum bound**:
same bound as `incomplete_geom_expSum_bound`, with explicit constant
`incompleteGeomBoundConst b S d ε`. -/
theorem incomplete_geom_expSum_bound_explicit (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ (M : ℕ), 1 ≤ M → (∀ p, p.Prime → p ∣ M → p ∈ S) →
    ∀ (a : ℤ), Nat.Coprime a.natAbs M →
    ∀ (L : ℕ), 1 ≤ L →
      ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ))‖ ≤
        incompleteGeomBoundConst b S d ε * (L : ℝ) ^ (1 + ε) *
          ((M : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) +
            (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (L : ℝ) +
            (M : ℝ) / (L : ℝ) ^ d) ^ ((1 : ℝ) / (2 : ℝ) ^ (d - 1)) := by
  intro M hM hM_smooth a ha L hL
  let t₀ : ℕ := basePeriod b S
  have ht0_pos : 0 < t₀ := basePeriod_pos b S hS
  have ht0R_pos : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr ht0_pos
  have h2t0_ge1 : (1 : ℝ) ≤ 2 * (t₀ : ℝ) := by
    have : (1 : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast ht0_pos
    linarith
  let D_fac : ℕ := leadingDenLowerFactor b S d
  have hD_fac_pos : 0 < D_fac := leadingDenLowerFactor_pos b S (fun p hp => (hS p hp).1) d
  have hD_facR_pos : (0 : ℝ) < (D_fac : ℝ) := Nat.cast_pos.mpr hD_fac_pos
  let C_W : ℝ := weylConst d ε
  have hC_W_pos : 0 < C_W := weylConst_pos d hd hε
  have hWeyl := weyl_inequality_exact_rat_explicit d hd ε hε
  let θ : ℝ := (1 : ℝ) / (2 : ℝ) ^ (d - 1)
  have hθ_pos : 0 < θ := by positivity
  let K_D : ℝ := max (D_fac : ℝ) ((2 * (t₀ : ℝ)) ^ d)
  have hK_D_pos : 0 < K_D := lt_of_lt_of_le hD_facR_pos (le_max_left _ _)
  let C : ℝ := max ((2 * (t₀ : ℝ)) ^ θ) (C_W * K_D ^ θ)
  change ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ))‖ ≤
    C * (L : ℝ) ^ (1 + ε) *
      ((M : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) +
        (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (L : ℝ) +
        (M : ℝ) / (L : ℝ) ^ d) ^ ((1 : ℝ) / (2 : ℝ) ^ (d - 1))
  let P : ℕ := simultaneousStep b S d M
  have hP_pos : 0 < P := simultaneousStep_pos b S (fun p hp => (hS p hp).1) d M
  have hPR_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
  have hP_le : (P : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) :=
    simultaneousStep_le_rpow b hb S hS d hM hM_smooth
  let q : ℕ := t₀ * P
  have hq_pos : 0 < q := mul_pos ht0_pos hP_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  let B : ℝ :=
    (M : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) +
      (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (L : ℝ) +
      (M : ℝ) / (L : ℝ) ^ d
  have hB_pos : 0 < B := by positivity
  by_cases hLsmall : L < 2 * q
  · have hL_le_2q : (L : ℝ) ≤ 2 * (t₀ : ℝ) * (P : ℝ) := by
      have : (L : ℝ) ≤ (2 * q : ℕ) := by exact_mod_cast hLsmall.le
      simpa only [q, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using this
    have hL_le_M : (L : ℝ) ≤ 2 * (t₀ : ℝ) * (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) :=
      hL_le_2q.trans (mul_le_mul_of_nonneg_left hP_le (by positivity))
    have hinv_le_B : (2 * (t₀ : ℝ))⁻¹ ≤ B := by
      have h1 : (2 * (t₀ : ℝ))⁻¹ ≤ (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (L : ℝ) := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hLpos]
        linarith
      have ha1 : 0 ≤ (M : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by positivity
      have ha2 : 0 ≤ (M : ℝ) / (L : ℝ) ^ d := by positivity
      linarith
    have hCB_ge1 : 1 ≤ C * B ^ θ := by
      have h1 : ((2 * (t₀ : ℝ))⁻¹) ^ θ ≤ B ^ θ :=
        Real.rpow_le_rpow (by positivity) hinv_le_B hθ_pos.le
      have h2 : (2 * (t₀ : ℝ)) ^ θ * ((2 * (t₀ : ℝ))⁻¹) ^ θ = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          mul_inv_cancel₀ (by linarith), Real.one_rpow]
      calc
        1 = (2 * (t₀ : ℝ)) ^ θ * ((2 * (t₀ : ℝ))⁻¹) ^ θ := h2.symm
        _ ≤ (2 * (t₀ : ℝ)) ^ θ * B ^ θ :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by positivity) _)
        _ ≤ C * B ^ θ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hB_pos.le _)
    have htriv : ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ))‖ ≤ (L : ℝ) := by
      calc
        ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ))‖
          ≤ ∑ n ∈ Finset.range L, ‖eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ))‖ :=
            norm_sum_le _ _
        _ = (L : ℝ) := by simp [norm_eCircle]
    have hL_rpow : (L : ℝ) ≤ (L : ℝ) ^ (1 + ε) := by
      conv_lhs => rw [← Real.rpow_one (L : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hLge1 (by linarith)
    calc
      ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ))‖
        ≤ (L : ℝ) ^ (1 + ε) := htriv.trans hL_rpow
      _ = (L : ℝ) ^ (1 + ε) * 1 := (mul_one _).symm
      _ ≤ (L : ℝ) ^ (1 + ε) * (C * B ^ θ) :=
          mul_le_mul_of_nonneg_left hCB_ge1 (Real.rpow_nonneg hLpos.le _)
      _ = C * (L : ℝ) ^ (1 + ε) * B ^ θ := by ring
  · have hL_ge_2q : 2 * q ≤ L := Nat.le_of_not_lt hLsmall
    rw [sum_range_mod_split (fun n => eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ))) hq_pos L]
    have hclass : ∀ w ∈ Finset.range q,
        ‖∑ z ∈ Finset.range ((L + q - 1 - w) / q),
            eCircle ((a : ℝ) * (b : ℝ) ^ (q * z + w) / (M : ℝ))‖ ≤
          (C_W * K_D ^ θ * (L : ℝ) ^ ε * B ^ θ) * (((L + q - 1 - w) / q : ℕ) : ℝ) := by
      intro w hw_mem
      have hw : w < q := Finset.mem_range.mp hw_mem
      obtain ⟨hZw_ge1, hZw_leL, hZw_lo⟩ := class_len_bounds hw hL_ge_2q
      set Z_w : ℕ := (L + q - 1 - w) / q
      have hZw_pos : (0 : ℝ) < (Z_w : ℝ) := Nat.cast_pos.mpr (by omega)
      set P_Q : Polynomial ℚ := polyTrunc b S d M a w
      set P_R : Polynomial ℝ := P_Q.map (Rat.castHom ℝ)
      have hPR_deg : P_R.natDegree ≤ d :=
        Polynomial.natDegree_map_le.trans (polyTrunc_natDegree_le b S d M a w)
      have hsum_eq :
          ∑ z ∈ Finset.range Z_w, eCircle ((a : ℝ) * (b : ℝ) ^ (q * z + w) / (M : ℝ)) =
            ∑ z ∈ Finset.range Z_w, eCircle (P_R.eval (z : ℝ)) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        obtain ⟨K, hK⟩ := simultaneous_poly_truncation b hb S hS d hM hM_smooth a w z
        have hK_real :
            (a : ℝ) * (b : ℝ) ^ (q * z + w) / (M : ℝ) = P_R.eval (z : ℝ) + (K : ℝ) := by
          have hcast := congrArg (Rat.cast : ℚ → ℝ) hK
          simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow,
            Rat.cast_natCast, Rat.cast_add] at hcast
          have heval : ((P_Q.eval (z : ℚ) : ℚ) : ℝ) = P_R.eval (z : ℝ) := by
            have hmap := Polynomial.eval_map_apply (f := Rat.castHom ℝ) (p := P_Q) (x := (z : ℚ))
            simpa only [P_R, Rat.coe_castHom, Rat.cast_natCast] using hmap.symm
          rw [← heval]
          exact hcast
        rw [hK_real, eCircle_add_int]
      set qScaled : ℚ := (Nat.factorial d : ℚ) * P_Q.coeff d
      set A' : ℤ := qScaled.num
      set Q' : ℕ := qScaled.den
      have hQ'_ge1 : 1 ≤ Q' := Rat.pos qScaled
      have hQ'_pos : (0 : ℝ) < (Q' : ℝ) := Nat.cast_pos.mpr hQ'_ge1
      have hQ'_cop : Nat.Coprime A'.natAbs Q' := qScaled.reduced
      have hlead : (Nat.factorial d : ℝ) * P_R.coeff d = (A' : ℝ) / (Q' : ℝ) := by
        have hcoeff : P_R.coeff d = ((P_Q.coeff d : ℚ) : ℝ) := by
          simp only [P_R, Polynomial.coeff_map, Rat.coe_castHom]
        have hscaled : (Nat.factorial d : ℝ) * ((P_Q.coeff d : ℚ) : ℝ) = (qScaled : ℝ) := by
          simp only [qScaled, Rat.cast_mul, Rat.cast_natCast]
        rw [hcoeff, hscaled, Rat.cast_def]
      have hweyl_w := hWeyl Z_w hZw_ge1 P_R hPR_deg A' Q' hQ'_ge1 hQ'_cop hlead
      obtain ⟨hQ'_lo, hQ'_hi⟩ := scaled_leading_den_bounds b hb S hS d hM hM_smooth a ha w
      set D_w : ℝ := 1 / (Q' : ℝ) + 1 / (Z_w : ℝ) + (Q' : ℝ) / (Z_w : ℝ) ^ d
      have hDw_pos : 0 < D_w := by positivity
      have ht1 : 1 / (Q' : ℝ) ≤ K_D * (M : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by
        have hneg : (M : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) =
            ((M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)))⁻¹ := by
          rw [neg_div, Real.rpow_neg hMpos.le]
        have h1 : 1 / (Q' : ℝ) ≤ (D_fac : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by
          rw [hneg, one_div, ← inv_inv (D_fac : ℝ), ← mul_inv]
          exact inv_anti₀ (by positivity) hQ'_lo
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      have ht2 : 1 / (Z_w : ℝ) ≤ K_D * ((M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (L : ℝ)) := by
        have h2t0_le_pow : 2 * (t₀ : ℝ) ≤ (2 * (t₀ : ℝ)) ^ d := by
          conv_lhs => rw [← pow_one (2 * (t₀ : ℝ))]
          exact pow_le_pow_right₀ h2t0_ge1 (by omega)
        have h1 : 1 / (Z_w : ℝ) ≤ 2 * (q : ℝ) / (L : ℝ) := by
          rw [div_le_div_iff₀ hZw_pos hLpos, one_mul]
          have hqR : (0 : ℝ) < 2 * (q : ℝ) := by
            have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
            linarith
          linarith [(div_le_iff₀ hqR).mp hZw_lo]
        have h2 : 2 * (q : ℝ) / (L : ℝ) ≤
            (2 * (t₀ : ℝ)) * ((M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (L : ℝ)) := by
          have hqeq : 2 * (q : ℝ) / (L : ℝ) = (2 * (t₀ : ℝ)) * ((P : ℝ) / (L : ℝ)) := by
            simp only [q, Nat.cast_mul]
            ring
          rw [hqeq]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hP_le hLpos.le) (by positivity)
        exact (h1.trans h2).trans
          (mul_le_mul_of_nonneg_right (h2t0_le_pow.trans (le_max_right _ _)) (by positivity))
      have ht3 : (Q' : ℝ) / (Z_w : ℝ) ^ d ≤ K_D * ((M : ℝ) / (L : ℝ) ^ d) := by
        have hQP_le_M : (Q' : ℝ) * (P : ℝ) ^ d ≤ (M : ℝ) := by
          have hPd : (P : ℝ) ^ d ≤ (M : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
            calc
              (P : ℝ) ^ d ≤ ((M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1))) ^ d :=
                pow_le_pow_left₀ hPR_pos.le hP_le d
              _ = (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1) * (d : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
              _ = (M : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
                congr 1
                ring
          calc
            (Q' : ℝ) * (P : ℝ) ^ d
              ≤ (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) * (M : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)) :=
                mul_le_mul hQ'_hi hPd (pow_nonneg hPR_pos.le d) (by positivity)
            _ = (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1) + (d : ℝ) / ((d : ℝ) + 1)) :=
                (Real.rpow_add hMpos _ _).symm
            _ = (M : ℝ) := by
                have hexp : (1 : ℝ) / ((d : ℝ) + 1) + (d : ℝ) / ((d : ℝ) + 1) = 1 := by
                  field_simp [hd1_pos.ne']
                  ring
                rw [hexp, Real.rpow_one]
        have hZpow : ((L : ℝ) / (2 * (q : ℝ))) ^ d ≤ (Z_w : ℝ) ^ d :=
          pow_le_pow_left₀ (by positivity) hZw_lo d
        have h1 : (Q' : ℝ) / (Z_w : ℝ) ^ d ≤ (Q' : ℝ) / ((L : ℝ) / (2 * (q : ℝ))) ^ d :=
          div_le_div_of_nonneg_left hQ'_pos.le (by positivity) hZpow
        have h2 : (Q' : ℝ) / ((L : ℝ) / (2 * (q : ℝ))) ^ d =
            (2 * (t₀ : ℝ)) ^ d * (((Q' : ℝ) * (P : ℝ) ^ d) / (L : ℝ) ^ d) := by
          rw [div_pow, div_div_eq_mul_div]
          have hqcast : (2 * (q : ℝ)) ^ d = (2 * (t₀ : ℝ)) ^ d * (P : ℝ) ^ d := by
            simp only [q, Nat.cast_mul, ← mul_assoc, mul_pow]
          rw [hqcast]
          ring
        have h3 : (2 * (t₀ : ℝ)) ^ d * (((Q' : ℝ) * (P : ℝ) ^ d) / (L : ℝ) ^ d) ≤
            (2 * (t₀ : ℝ)) ^ d * ((M : ℝ) / (L : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hQP_le_M (by positivity))
            (by positivity)
        exact ((h1.trans_eq h2).trans h3).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      have hDw_le : D_w ≤ K_D * B := by
        simp only [D_w, B]
        linarith
      have hDw_rpow : D_w ^ θ ≤ K_D ^ θ * B ^ θ := by
        calc
          D_w ^ θ ≤ (K_D * B) ^ θ := Real.rpow_le_rpow hDw_pos.le hDw_le hθ_pos.le
          _ = K_D ^ θ * B ^ θ := Real.mul_rpow hK_D_pos.le hB_pos.le
      have hZw_rpow : (Z_w : ℝ) ^ (1 + ε) ≤ (L : ℝ) ^ ε * (Z_w : ℝ) := by
        have hZw_leLR : (Z_w : ℝ) ≤ (L : ℝ) := by exact_mod_cast hZw_leL
        calc
          (Z_w : ℝ) ^ (1 + ε) = (Z_w : ℝ) ^ (1 : ℝ) * (Z_w : ℝ) ^ ε :=
            Real.rpow_add hZw_pos 1 ε
          _ = (Z_w : ℝ) * (Z_w : ℝ) ^ ε := by rw [Real.rpow_one]
          _ ≤ (Z_w : ℝ) * (L : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hZw_pos.le hZw_leLR hε.le) hZw_pos.le
          _ = (L : ℝ) ^ ε * (Z_w : ℝ) := mul_comm _ _
      rw [hsum_eq]
      calc
        ‖∑ z ∈ Finset.range Z_w, eCircle (P_R.eval (z : ℝ))‖
          ≤ C_W * (Z_w : ℝ) ^ (1 + ε) * D_w ^ θ := hweyl_w
        _ ≤ C_W * ((L : ℝ) ^ ε * (Z_w : ℝ)) * (K_D ^ θ * B ^ θ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hZw_rpow hC_W_pos.le)
              hDw_rpow (Real.rpow_nonneg hDw_pos.le _) (by positivity)
        _ = (C_W * K_D ^ θ * (L : ℝ) ^ ε * B ^ θ) * (Z_w : ℝ) := by ring
    calc
      ‖∑ w ∈ Finset.range q, ∑ z ∈ Finset.range ((L + q - 1 - w) / q),
          eCircle ((a : ℝ) * (b : ℝ) ^ (q * z + w) / (M : ℝ))‖
        ≤ ∑ w ∈ Finset.range q,
            ‖∑ z ∈ Finset.range ((L + q - 1 - w) / q),
              eCircle ((a : ℝ) * (b : ℝ) ^ (q * z + w) / (M : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ w ∈ Finset.range q,
            (C_W * K_D ^ θ * (L : ℝ) ^ ε * B ^ θ) * (((L + q - 1 - w) / q : ℕ) : ℝ) :=
          Finset.sum_le_sum hclass
      _ = (C_W * K_D ^ θ * (L : ℝ) ^ ε * B ^ θ) *
            ∑ w ∈ Finset.range q, (((L + q - 1 - w) / q : ℕ) : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ = (C_W * K_D ^ θ * (L : ℝ) ^ ε * B ^ θ) * (L : ℝ) := by
          rw [sum_range_mod_split_card hq_pos L]
      _ = (C_W * K_D ^ θ) * (L : ℝ) ^ (1 + ε) * B ^ θ := by
          have hLsplit : (L : ℝ) ^ (1 + ε) = (L : ℝ) * (L : ℝ) ^ ε := by
            rw [Real.rpow_add hLpos 1 ε, Real.rpow_one]
          rw [hLsplit]
          ring
      _ ≤ C * (L : ℝ) ^ (1 + ε) * B ^ θ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hLpos.le _))
            (Real.rpow_nonneg hB_pos.le _)

/-- **Multi-prime incomplete geometric exponential-sum bound**:
For every base `b ≥ 2`, finite set `S` of primes coprime to `b`, degree `d ≥ 2`, and `ε > 0`,
there exists a constant `C > 0` (depending only on `b`, `S`, `d`, `ε`) such that for every
`S`-smooth modulus `M ≥ 1`, every `a` coprime to `M`, and every length `L ≥ 1`,
`‖∑_{n < L} e(a * b ^ n / M)‖ ≤`
`C * L ^ (1 + ε) * (M ^ (-1/(d+1)) + M ^ (1/(d+1)) / L + M / L ^ d) ^ (1 / 2 ^ (d - 1))`. -/
theorem incomplete_geom_expSum_bound (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : ℕ), 1 ≤ M → (∀ p, p.Prime → p ∣ M → p ∈ S) →
      ∀ (a : ℤ), Nat.Coprime a.natAbs M →
      ∀ (L : ℕ), 1 ≤ L →
        ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ))‖ ≤
          C * (L : ℝ) ^ (1 + ε) *
            ((M : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) +
              (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (L : ℝ) +
              (M : ℝ) / (L : ℝ) ^ d) ^ ((1 : ℝ) / (2 : ℝ) ^ (d - 1)) :=
  ⟨incompleteGeomBoundConst b S d ε, incompleteGeomBoundConst_pos b S hS d ε,
    incomplete_geom_expSum_bound_explicit b hb S hS d hd ε hε⟩

/-! ### Power-saving corollary for all `L ≥ M ^ δ` -/

/-- Explicit degree `d = max 2 (⌊1 / min δ 1⌋ + 1)` used in the power-saving bound. -/
@[expose] noncomputable def incompleteGeomDegree (δ : ℝ) : ℕ :=
  max 2 (Nat.floor (1 / min δ 1) + 1)

/-- The chosen degree satisfies `2 ≤ incompleteGeomDegree δ`. -/
theorem two_le_incompleteGeomDegree (δ : ℝ) : 2 ≤ incompleteGeomDegree δ :=
  le_max_left _ _

/-- Explicit pre-clamp Weyl saving exponent `σ₁(δ)` for `L ≤ M`. -/
@[expose] noncomputable def incompleteGeomRawExp (δ : ℝ) : ℝ :=
  let δ' : ℝ := min δ 1
  let d : ℕ := incompleteGeomDegree δ
  let η : ℝ := min ((1 : ℝ) / ((d : ℝ) + 1))
    (min (δ' - (1 : ℝ) / ((d : ℝ) + 1)) ((d : ℝ) * δ' - 1))
  let θ : ℝ := (1 : ℝ) / (2 : ℝ) ^ (d - 1)
  η * θ / 2

/-- Explicit power-saving exponent `σ(δ) = min (incompleteGeomRawExp δ) (1 / 8)` valid for all
lengths `L ≥ M ^ δ` (including `L > M`). -/
@[expose] noncomputable def incompleteGeomExp (δ : ℝ) : ℝ :=
  min (incompleteGeomRawExp δ) ((1 : ℝ) / 8)

/-- Explicit power-saving constant `C(b, S, δ) = C_blk + C_rem` valid for all lengths
`L ≥ M ^ δ` (including the `L > M` remainder block). -/
@[expose] noncomputable def incompleteGeomConst (b : ℕ) (S : Finset ℕ) (δ : ℝ) : ℝ :=
  let d : ℕ := incompleteGeomDegree δ
  let σ₁ : ℝ := incompleteGeomRawExp δ
  let θ : ℝ := (1 : ℝ) / (2 : ℝ) ^ (d - 1)
  incompleteGeomBoundConst b S d σ₁ * (3 : ℝ) ^ θ +
    incompleteGeomBoundConst b S 2 ((1 : ℝ) / 24) * (3 : ℝ) ^ ((1 : ℝ) / 2)

/-- For every `δ > 0`, `0 < incompleteGeomRawExp δ`. -/
theorem incompleteGeomRawExp_pos {δ : ℝ} (hδ : 0 < δ) : 0 < incompleteGeomRawExp δ := by
  unfold incompleteGeomRawExp incompleteGeomDegree
  dsimp only
  set δ' : ℝ := min δ 1
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  set d : ℕ := max 2 (Nat.floor (1 / δ') + 1)
  have hd : 2 ≤ d := le_max_left _ _
  have hd_gt : 1 / δ' < (d : ℝ) := by
    have h1 : 1 / δ' < (Nat.floor (1 / δ') : ℝ) + 1 := Nat.lt_floor_add_one (1 / δ')
    have h2 : ((Nat.floor (1 / δ') + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast le_max_right 2 (Nat.floor (1 / δ') + 1)
    push_cast at h2
    linarith
  have hdδ_gt1 : 1 < (d : ℝ) * δ' := by rwa [div_lt_iff₀ hδ'] at hd_gt
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hinv_lt_δ' : (1 : ℝ) / ((d : ℝ) + 1) < δ' := by
    have h1 : (1 : ℝ) / ((d : ℝ) + 1) < (1 : ℝ) / (d : ℝ) :=
      one_div_lt_one_div_of_lt hd_pos (by linarith)
    have h2 : (1 : ℝ) / (d : ℝ) < δ' := by
      rw [div_lt_iff₀ hd_pos]
      linarith
    exact h1.trans h2
  have hη : 0 < min ((1 : ℝ) / ((d : ℝ) + 1))
      (min (δ' - (1 : ℝ) / ((d : ℝ) + 1)) ((d : ℝ) * δ' - 1)) :=
    lt_min (by positivity) (lt_min (by linarith) (by linarith))
  positivity

/-- For every `δ > 0`, `0 < incompleteGeomExp δ`. -/
theorem incompleteGeomExp_pos {δ : ℝ} (hδ : 0 < δ) : 0 < incompleteGeomExp δ :=
  lt_min (incompleteGeomRawExp_pos hδ) (by norm_num)

/-- The power-saving exponent satisfies `incompleteGeomExp δ ≤ 1 / 8`. -/
theorem incompleteGeomExp_le_eighth (δ : ℝ) : incompleteGeomExp δ ≤ (1 : ℝ) / 8 :=
  min_le_right _ _

/-- The explicit constant `incompleteGeomConst b S δ` is strictly positive. -/
theorem incompleteGeomConst_pos (b : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (δ : ℝ) :
    0 < incompleteGeomConst b S δ := by
  unfold incompleteGeomConst
  have h1 := incompleteGeomBoundConst_pos b S hS (incompleteGeomDegree δ) (incompleteGeomRawExp δ)
  have h2 := incompleteGeomBoundConst_pos b S hS 2 ((1 : ℝ) / 24)
  positivity

/-- Explicit upper bound on `incompleteGeomConst b S δ` in terms of `b`, `S`, `δ`, and
`d = incompleteGeomDegree δ`. -/
theorem incompleteGeomConst_le (b : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) {δ : ℝ} (hδ : 0 < δ) :
    let d : ℕ := incompleteGeomDegree δ
    let σ₁ : ℝ := incompleteGeomRawExp δ
    incompleteGeomConst b S δ ≤
      3 * (weylConst d σ₁ *
          max (leadingDenLowerFactor b S d : ℝ) ((2 * (basePeriod b S : ℝ)) ^ d) +
        weylConst 2 ((1 : ℝ) / 24) *
          max (leadingDenLowerFactor b S 2 : ℝ) ((2 * (basePeriod b S : ℝ)) ^ 2)) := by
  intro d σ₁
  unfold incompleteGeomConst
  dsimp only
  have hd : 2 ≤ d := two_le_incompleteGeomDegree δ
  have hσ₁ : 0 < σ₁ := incompleteGeomRawExp_pos hδ
  have h1 := incompleteGeomBoundConst_le b S hS d hd hσ₁
  have h2 := incompleteGeomBoundConst_le b S hS 2 le_rfl (by norm_num : (0 : ℝ) < (1 : ℝ) / 24)
  have hθ_le1 : (1 : ℝ) / (2 : ℝ) ^ (d - 1) ≤ 1 := by
    have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := one_le_pow₀ (by norm_num)
    exact div_le_one_of_le₀ h2pow (by positivity)
  have h3θ : (3 : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ (d - 1)) ≤ 3 := by
    conv_rhs => rw [← Real.rpow_one (3 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ_le1
  have h3half : (3 : ℝ) ^ ((1 : ℝ) / 2) ≤ 3 := by
    conv_rhs => rw [← Real.rpow_one (3 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hb1 : incompleteGeomBoundConst b S d σ₁ * (3 : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ (d - 1)) ≤
      3 * (weylConst d σ₁ *
        max (leadingDenLowerFactor b S d : ℝ) ((2 * (basePeriod b S : ℝ)) ^ d)) := by
    have hmul := mul_le_mul h1 h3θ (by positivity)
      (mul_nonneg (weylConst_pos d hd hσ₁).le
        (le_trans (Nat.cast_nonneg _) (le_max_left _ _)))
    linarith
  have hb2 : incompleteGeomBoundConst b S 2 ((1 : ℝ) / 24) * (3 : ℝ) ^ ((1 : ℝ) / 2) ≤
      3 * (weylConst 2 ((1 : ℝ) / 24) *
        max (leadingDenLowerFactor b S 2 : ℝ) ((2 * (basePeriod b S : ℝ)) ^ 2)) := by
    have hmul := mul_le_mul h2 h3half (by positivity)
      (mul_nonneg (weylConst_pos 2 le_rfl (by norm_num)).le
        (le_trans (Nat.cast_nonneg _) (le_max_left _ _)))
    linarith
  linarith

private lemma incomplete_geom_expSum_power_saving_le_mod_explicit (b : ℕ) (hb : 2 ≤ b)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (δ : ℝ) (hδ : 0 < δ) :
    let d : ℕ := incompleteGeomDegree δ
    let σ₁ : ℝ := incompleteGeomRawExp δ
    let θ : ℝ := (1 : ℝ) / (2 : ℝ) ^ (d - 1)
    ∀ (M : ℕ), 1 ≤ M → (∀ p, p.Prime → p ∣ M → p ∈ S) →
    ∀ (a : ℤ), Nat.Coprime a.natAbs M →
    ∀ (L : ℕ), (M : ℝ) ^ (min δ 1) ≤ (L : ℝ) → L ≤ M →
      ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ))‖ ≤
        (incompleteGeomBoundConst b S d σ₁ * (3 : ℝ) ^ θ) * (L : ℝ) * (M : ℝ) ^ (-σ₁) := by
  intro d σ₁ θ M hM hM_smooth a ha L hLlo hLhi
  let δ' : ℝ := min δ 1
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  have hd : 2 ≤ d := two_le_incompleteGeomDegree δ
  have hd_gt : 1 / δ' < (d : ℝ) := by
    have h1 : 1 / δ' < (Nat.floor (1 / δ') : ℝ) + 1 := Nat.lt_floor_add_one (1 / δ')
    have h2 : ((Nat.floor (1 / δ') + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast le_max_right 2 (Nat.floor (1 / δ') + 1)
    push_cast at h2
    linarith
  have hdδ_gt1 : 1 < (d : ℝ) * δ' := by
    rwa [div_lt_iff₀ hδ'] at hd_gt
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hinv_lt_δ' : (1 : ℝ) / ((d : ℝ) + 1) < δ' := by
    have h1 : (1 : ℝ) / ((d : ℝ) + 1) < (1 : ℝ) / (d : ℝ) :=
      one_div_lt_one_div_of_lt hd_pos (by linarith)
    have h2 : (1 : ℝ) / (d : ℝ) < δ' := by
      rw [div_lt_iff₀ hd_pos]
      linarith
    exact h1.trans h2
  let η : ℝ := min ((1 : ℝ) / ((d : ℝ) + 1))
    (min (δ' - (1 : ℝ) / ((d : ℝ) + 1)) ((d : ℝ) * δ' - 1))
  have hη_pos : 0 < η := by
    simp only [η]
    exact lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hθ_pos : 0 < θ := by positivity
  have hσ₁_pos : 0 < σ₁ := incompleteGeomRawExp_pos hδ
  have hσ₁_eq : σ₁ = η * θ / 2 := rfl
  set C₁ : ℝ := incompleteGeomBoundConst b S d σ₁
  have hC₁_pos : 0 < C₁ := incompleteGeomBoundConst_pos b S hS d σ₁
  have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hLge1_R : (1 : ℝ) ≤ (L : ℝ) := (Real.one_le_rpow hMge1 hδ'.le).trans hLlo
  have hLge1 : 1 ≤ L := by exact_mod_cast hLge1_R
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hLleM_R : (L : ℝ) ≤ (M : ℝ) := by exact_mod_cast hLhi
  have hbound :=
    incomplete_geom_expSum_bound_explicit b hb S hS d hd σ₁ hσ₁_pos M hM hM_smooth a ha L hLge1
  set B : ℝ :=
    (M : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) +
      (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (L : ℝ) +
      (M : ℝ) / (L : ℝ) ^ d
  have hB_pos : 0 < B := by positivity
  have hη1 : η ≤ (1 : ℝ) / ((d : ℝ) + 1) := min_le_left _ _
  have hη2 : η ≤ δ' - (1 : ℝ) / ((d : ℝ) + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ (d : ℝ) * δ' - 1 := (min_le_right _ _).trans (min_le_right _ _)
  have ht1 : (M : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) ≤ (M : ℝ) ^ (-η) :=
    Real.rpow_le_rpow_of_exponent_le hMge1 (by rw [neg_div]; linarith)
  have ht2 : (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (L : ℝ) ≤ (M : ℝ) ^ (-η) := by
    calc
      (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (L : ℝ)
        ≤ (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (M : ℝ) ^ δ' :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hLlo
      _ = (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1) - δ') := (Real.rpow_sub hMpos _ _).symm
      _ ≤ (M : ℝ) ^ (-η) := Real.rpow_le_rpow_of_exponent_le hMge1 (by linarith)
  have ht3 : (M : ℝ) / (L : ℝ) ^ d ≤ (M : ℝ) ^ (-η) := by
    have hLdpow : (M : ℝ) ^ ((d : ℝ) * δ') ≤ (L : ℝ) ^ d := by
      calc
        (M : ℝ) ^ ((d : ℝ) * δ') = ((M : ℝ) ^ δ') ^ (d : ℝ) := by
          rw [← Real.rpow_mul hMpos.le, mul_comm]
        _ = ((M : ℝ) ^ δ') ^ d := Real.rpow_natCast _ d
        _ ≤ (L : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hLlo d
    calc
      (M : ℝ) / (L : ℝ) ^ d
        ≤ (M : ℝ) / (M : ℝ) ^ ((d : ℝ) * δ') :=
          div_le_div_of_nonneg_left hMpos.le (by positivity) hLdpow
      _ = (M : ℝ) ^ (1 - (d : ℝ) * δ') := by
          rw [Real.rpow_sub hMpos, Real.rpow_one]
      _ ≤ (M : ℝ) ^ (-η) := Real.rpow_le_rpow_of_exponent_le hMge1 (by linarith)
  have hB_le : B ≤ 3 * (M : ℝ) ^ (-η) := by
    simp only [B]
    linarith
  have hB_rpow : B ^ θ ≤ (3 : ℝ) ^ θ * (M : ℝ) ^ (-η * θ) := by
    calc
      B ^ θ ≤ (3 * (M : ℝ) ^ (-η)) ^ θ := Real.rpow_le_rpow hB_pos.le hB_le hθ_pos.le
      _ = (3 : ℝ) ^ θ * ((M : ℝ) ^ (-η)) ^ θ := Real.mul_rpow (by norm_num) (by positivity)
      _ = (3 : ℝ) ^ θ * (M : ℝ) ^ (-η * θ) := by rw [← Real.rpow_mul hMpos.le]
  have hL_rpow : (L : ℝ) ^ (1 + σ₁) ≤ (L : ℝ) * (M : ℝ) ^ σ₁ := by
    rw [Real.rpow_add hLpos 1 σ₁, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hLpos.le hLleM_R hσ₁_pos.le) hLpos.le
  calc
    ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ))‖
      ≤ C₁ * (L : ℝ) ^ (1 + σ₁) * B ^ θ := hbound
    _ ≤ C₁ * ((L : ℝ) * (M : ℝ) ^ σ₁) * ((3 : ℝ) ^ θ * (M : ℝ) ^ (-η * θ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hL_rpow hC₁_pos.le)
          hB_rpow (Real.rpow_nonneg hB_pos.le _) (by positivity)
    _ = (C₁ * (3 : ℝ) ^ θ) * (L : ℝ) * ((M : ℝ) ^ σ₁ * (M : ℝ) ^ (-η * θ)) := by ring
    _ = (C₁ * (3 : ℝ) ^ θ) * (L : ℝ) * (M : ℝ) ^ (-σ₁) := by
        rw [← Real.rpow_add hMpos]
        congr 2
        rw [hσ₁_eq]
        ring

private lemma remainder_geom_expSum_bound_explicit (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) :
    ∀ (M : ℕ), 1 ≤ M → (∀ p, p.Prime → p ∣ M → p ∈ S) →
    ∀ (a : ℤ), Nat.Coprime a.natAbs M →
    ∀ (R : ℕ), R ≤ M →
      ‖∑ n ∈ Finset.range R, eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ))‖ ≤
        (incompleteGeomBoundConst b S 2 ((1 : ℝ) / 24) * (3 : ℝ) ^ ((1 : ℝ) / 2)) *
          (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 8) := by
  intro M hM hM_smooth a ha R hRM
  set C₂ : ℝ := incompleteGeomBoundConst b S 2 ((1 : ℝ) / 24)
  have hC₂_pos : 0 < C₂ := incompleteGeomBoundConst_pos b S hS 2 ((1 : ℝ) / 24)
  have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  rcases Nat.eq_zero_or_pos R with rfl | hRpos_nat
  · simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    positivity
  · have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hRpos_nat
    have hRleM : (R : ℝ) ≤ (M : ℝ) := by exact_mod_cast hRM
    have hbound :=
      incomplete_geom_expSum_bound_explicit b hb S hS 2 (le_refl 2) ((1 : ℝ) / 24) (by norm_num)
        M hM hM_smooth a ha R hRpos_nat
    set B₂ : ℝ :=
      (M : ℝ) ^ (-(1 : ℝ) / ((2 : ℕ) + (1 : ℝ))) +
        (M : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) + (1 : ℝ))) / (R : ℝ) +
        (M : ℝ) / (R : ℝ) ^ (2 : ℕ)
    have hB₂_pos : 0 < B₂ := by positivity
    have hB₂_eq : B₂ = (M : ℝ) ^ (-(1 : ℝ) / 3) + (M : ℝ) ^ ((1 : ℝ) / 3) / (R : ℝ) +
        (M : ℝ) / (R : ℝ) ^ 2 := by
      simp only [B₂, Nat.cast_ofNat]
      norm_num
    have hR2B₂ : (R : ℝ) ^ 2 * B₂ ≤ 3 * (M : ℝ) ^ ((5 : ℝ) / 3) := by
      have hexpand : (R : ℝ) ^ 2 * B₂ =
          (R : ℝ) ^ 2 * (M : ℝ) ^ (-(1 : ℝ) / 3) +
            (R : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 3) + (M : ℝ) := by
        rw [hB₂_eq]
        field_simp [hRpos.ne']
      have ht1 : (R : ℝ) ^ 2 * (M : ℝ) ^ (-(1 : ℝ) / 3) ≤ (M : ℝ) ^ ((5 : ℝ) / 3) := by
        calc
          (R : ℝ) ^ 2 * (M : ℝ) ^ (-(1 : ℝ) / 3)
            ≤ (M : ℝ) ^ 2 * (M : ℝ) ^ (-(1 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hRpos.le hRleM 2) (by positivity)
          _ = (M : ℝ) ^ ((2 : ℝ) + (-(1 : ℝ) / 3)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_add hMpos]
              norm_num
          _ = (M : ℝ) ^ ((5 : ℝ) / 3) := by congr 1; norm_num
      have ht2 : (R : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 3) ≤ (M : ℝ) ^ ((5 : ℝ) / 3) := by
        calc
          (R : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 3)
            ≤ (M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right hRleM (by positivity)
          _ = (M : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 3) := by
              rw [Real.rpow_add hMpos, Real.rpow_one]
          _ ≤ (M : ℝ) ^ ((5 : ℝ) / 3) :=
              Real.rpow_le_rpow_of_exponent_le hMge1 (by norm_num)
      have ht3 : (M : ℝ) ≤ (M : ℝ) ^ ((5 : ℝ) / 3) := by
        conv_lhs => rw [← Real.rpow_one (M : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hMge1 (by norm_num)
      linarith
    have hRB₂_half : (R : ℝ) * B₂ ^ ((1 : ℝ) / 2) ≤
        (3 : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((5 : ℝ) / 6) := by
      have hlhs : ((R : ℝ) ^ 2 * B₂) ^ ((1 : ℝ) / 2) = (R : ℝ) * B₂ ^ ((1 : ℝ) / 2) := by
        rw [Real.mul_rpow (pow_nonneg hRpos.le 2) hB₂_pos.le, ← Real.rpow_natCast,
          ← Real.rpow_mul hRpos.le]
        norm_num
      calc
        (R : ℝ) * B₂ ^ ((1 : ℝ) / 2) = ((R : ℝ) ^ 2 * B₂) ^ ((1 : ℝ) / 2) := hlhs.symm
        _ ≤ (3 * (M : ℝ) ^ ((5 : ℝ) / 3)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hR2B₂ (by norm_num)
        _ = (3 : ℝ) ^ ((1 : ℝ) / 2) * ((M : ℝ) ^ ((5 : ℝ) / 3)) ^ ((1 : ℝ) / 2) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (3 : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((5 : ℝ) / 6) := by
            rw [← Real.rpow_mul hMpos.le]
            norm_num
    have hexp_half : (1 : ℝ) / (2 : ℝ) ^ (2 - 1) = (1 : ℝ) / 2 := by norm_num
    rw [hexp_half] at hbound
    have hR_split : (R : ℝ) ^ (1 + (1 : ℝ) / 24) * B₂ ^ ((1 : ℝ) / 2) =
        (R : ℝ) ^ ((1 : ℝ) / 24) * ((R : ℝ) * B₂ ^ ((1 : ℝ) / 2)) := by
      rw [Real.rpow_add hRpos 1 ((1 : ℝ) / 24), Real.rpow_one]
      ring
    have hR24 : (R : ℝ) ^ ((1 : ℝ) / 24) ≤ (M : ℝ) ^ ((1 : ℝ) / 24) :=
      Real.rpow_le_rpow hRpos.le hRleM (by norm_num)
    have hM_comb : (M : ℝ) ^ ((1 : ℝ) / 24) * (M : ℝ) ^ ((5 : ℝ) / 6) =
        (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 8) := by
      rw [← Real.rpow_add hMpos,
        show (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 8) = (M : ℝ) ^ ((1 : ℝ) + (-(1 : ℝ) / 8)) by
          rw [Real.rpow_add hMpos, Real.rpow_one]]
      congr 1
      norm_num
    calc
      ‖∑ n ∈ Finset.range R, eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ))‖
        ≤ C₂ * (R : ℝ) ^ (1 + (1 : ℝ) / 24) * B₂ ^ ((1 : ℝ) / 2) := hbound
      _ = C₂ * ((R : ℝ) ^ ((1 : ℝ) / 24) * ((R : ℝ) * B₂ ^ ((1 : ℝ) / 2))) := by
          rw [mul_assoc, hR_split]
      _ ≤ C₂ * ((M : ℝ) ^ ((1 : ℝ) / 24) *
            ((3 : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((5 : ℝ) / 6))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hR24 hRB₂_half (by positivity) (by positivity)) hC₂_pos.le
      _ = (C₂ * (3 : ℝ) ^ ((1 : ℝ) / 2)) *
            ((M : ℝ) ^ ((1 : ℝ) / 24) * (M : ℝ) ^ ((5 : ℝ) / 6)) := by
          ring
      _ = (C₂ * (3 : ℝ) ^ ((1 : ℝ) / 2)) * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 8) := by
          rw [hM_comb]
          ring

/-- **Explicit multi-prime incomplete exponential-sum power-saving bound
(all lengths `L ≥ M ^ δ`)**:
same bound as `incomplete_geom_expSum_power_saving`, with explicit exponent `incompleteGeomExp δ`
and explicit constant `incompleteGeomConst b S δ` (covering both `L ≤ M` and the `L > M` remainder
block). -/
theorem incomplete_geom_expSum_power_saving_explicit (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (δ : ℝ) (hδ : 0 < δ) :
    ∀ (M : ℕ), 1 ≤ M → (∀ p, p.Prime → p ∣ M → p ∈ S) →
    ∀ (a : ℤ), Nat.Coprime a.natAbs M →
    ∀ (L : ℕ), (M : ℝ) ^ δ ≤ (L : ℝ) →
      ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ))‖ ≤
        incompleteGeomConst b S δ * (L : ℝ) * (M : ℝ) ^ (-incompleteGeomExp δ) := by
  intro M hM hM_smooth a ha L hL
  let δ' : ℝ := min δ 1
  let d : ℕ := incompleteGeomDegree δ
  let σ₁ : ℝ := incompleteGeomRawExp δ
  let θ : ℝ := (1 : ℝ) / (2 : ℝ) ^ (d - 1)
  let σ : ℝ := incompleteGeomExp δ
  let C_blk : ℝ := incompleteGeomBoundConst b S d σ₁ * (3 : ℝ) ^ θ
  let C_rem : ℝ := incompleteGeomBoundConst b S 2 ((1 : ℝ) / 24) * (3 : ℝ) ^ ((1 : ℝ) / 2)
  have hC_blk_pos : 0 < C_blk := by
    have := incompleteGeomBoundConst_pos b S hS d σ₁
    positivity
  have hC_rem_pos : 0 < C_rem := by
    have := incompleteGeomBoundConst_pos b S hS 2 ((1 : ℝ) / 24)
    positivity
  have hBlk := incomplete_geom_expSum_power_saving_le_mod_explicit b hb S hS δ hδ
  have hRem := remainder_geom_expSum_bound_explicit b hb S hS
  change ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ))‖ ≤
    (C_blk + C_rem) * (L : ℝ) * (M : ℝ) ^ (-σ)
  have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hL_δ' : (M : ℝ) ^ δ' ≤ (L : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hMge1 (min_le_left δ 1)).trans hL
  have hM_δ' : (M : ℝ) ^ δ' ≤ (M : ℝ) := by
    conv_rhs => rw [← Real.rpow_one (M : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hMge1 (min_le_right δ 1)
  have hpow1 : (M : ℝ) ^ (-σ₁) ≤ (M : ℝ) ^ (-σ) :=
    Real.rpow_le_rpow_of_exponent_le hMge1 (neg_le_neg (min_le_left _ _))
  have hpow2 : (M : ℝ) ^ (-(1 : ℝ) / 8) ≤ (M : ℝ) ^ (-σ) :=
    Real.rpow_le_rpow_of_exponent_le hMge1 (by rw [neg_div]; exact neg_le_neg (min_le_right _ _))
  by_cases hLM : L ≤ M
  · calc
      ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ))‖
        ≤ C_blk * (L : ℝ) * (M : ℝ) ^ (-σ₁) := hBlk M hM hM_smooth a ha L hL_δ' hLM
      _ ≤ C_blk * (L : ℝ) * (M : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_left hpow1 (by positivity)
      _ ≤ (C_blk + C_rem) * (L : ℝ) * (M : ℝ) ^ (-σ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg L)) (by positivity)
  · have hMleL : M ≤ L := Nat.le_of_not_ge hLM
    have hMleL_R : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hMleL
    set q : ℕ := L / M
    set R : ℕ := L % M
    have hL_decomp : q * M + R = L := by
      simpa only [q, R, mul_comm M] using Nat.div_add_mod L M
    have hRleM : R ≤ M := (Nat.mod_lt L (by omega)).le
    have hqM_leL : ((q * M : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (show q * M ≤ L by omega)
    conv_lhs => rw [← hL_decomp, sum_range_block_split]
    have hfull_block : ∀ k ∈ Finset.range q,
        ‖∑ j ∈ Finset.range M, eCircle ((a : ℝ) * (b : ℝ) ^ (k * M + j) / (M : ℝ))‖ ≤
          C_blk * (M : ℝ) * (M : ℝ) ^ (-σ) := by
      intro k _
      have hshift :
          ∑ j ∈ Finset.range M, eCircle ((a : ℝ) * (b : ℝ) ^ (k * M + j) / (M : ℝ)) =
            ∑ j ∈ Finset.range M,
              eCircle (((a * (b : ℤ) ^ (k * M) : ℤ) : ℝ) * (b : ℝ) ^ j / (M : ℝ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        push_cast
        rw [pow_add]
        ring
      rw [hshift]
      have hcop_k := coprime_mul_pow_of_smooth b S hS hM_smooth ha (k * M)
      exact (hBlk M hM hM_smooth _ hcop_k M hM_δ' (le_refl M)).trans
        (mul_le_mul_of_nonneg_left hpow1 (by positivity))
    have hrem_block :
        ‖∑ j ∈ Finset.range R, eCircle ((a : ℝ) * (b : ℝ) ^ (q * M + j) / (M : ℝ))‖ ≤
          C_rem * (L : ℝ) * (M : ℝ) ^ (-σ) := by
      have hshift :
          ∑ j ∈ Finset.range R, eCircle ((a : ℝ) * (b : ℝ) ^ (q * M + j) / (M : ℝ)) =
            ∑ j ∈ Finset.range R,
              eCircle (((a * (b : ℤ) ^ (q * M) : ℤ) : ℝ) * (b : ℝ) ^ j / (M : ℝ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        push_cast
        rw [pow_add]
        ring
      rw [hshift]
      have hcop_q := coprime_mul_pow_of_smooth b S hS hM_smooth ha (q * M)
      calc
        ‖∑ j ∈ Finset.range R,
            eCircle (((a * (b : ℤ) ^ (q * M) : ℤ) : ℝ) * (b : ℝ) ^ j / (M : ℝ))‖
          ≤ C_rem * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 8) :=
            hRem M hM hM_smooth _ hcop_q R hRleM
        _ ≤ C_rem * (L : ℝ) * (M : ℝ) ^ (-σ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hMleL_R hC_rem_pos.le)
              hpow2 (by positivity) (by positivity)
    have hfull_sum :
        ‖∑ k ∈ Finset.range q,
            ∑ j ∈ Finset.range M, eCircle ((a : ℝ) * (b : ℝ) ^ (k * M + j) / (M : ℝ))‖ ≤
          C_blk * (L : ℝ) * (M : ℝ) ^ (-σ) := by
      calc
        ‖∑ k ∈ Finset.range q,
            ∑ j ∈ Finset.range M, eCircle ((a : ℝ) * (b : ℝ) ^ (k * M + j) / (M : ℝ))‖
          ≤ ∑ k ∈ Finset.range q,
              ‖∑ j ∈ Finset.range M, eCircle ((a : ℝ) * (b : ℝ) ^ (k * M + j) / (M : ℝ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range q, (C_blk * (M : ℝ) * (M : ℝ) ^ (-σ)) :=
            Finset.sum_le_sum hfull_block
        _ = C_blk * ((q * M : ℕ) : ℝ) * (M : ℝ) ^ (-σ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
            ring
        _ ≤ C_blk * (L : ℝ) * (M : ℝ) ^ (-σ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hqM_leL hC_blk_pos.le) (by positivity)
    calc
      ‖(∑ k ∈ Finset.range q,
          ∑ j ∈ Finset.range M, eCircle ((a : ℝ) * (b : ℝ) ^ (k * M + j) / (M : ℝ))) +
          ∑ j ∈ Finset.range R, eCircle ((a : ℝ) * (b : ℝ) ^ (q * M + j) / (M : ℝ))‖
        ≤ ‖∑ k ∈ Finset.range q,
            ∑ j ∈ Finset.range M, eCircle ((a : ℝ) * (b : ℝ) ^ (k * M + j) / (M : ℝ))‖ +
          ‖∑ j ∈ Finset.range R, eCircle ((a : ℝ) * (b : ℝ) ^ (q * M + j) / (M : ℝ))‖ :=
          norm_add_le _ _
      _ ≤ C_blk * (L : ℝ) * (M : ℝ) ^ (-σ) + C_rem * (L : ℝ) * (M : ℝ) ^ (-σ) :=
          add_le_add hfull_sum hrem_block
      _ = (C_blk + C_rem) * (L : ℝ) * (M : ℝ) ^ (-σ) := by ring

/-- **Multi-prime incomplete exponential-sum power-saving bound (all lengths `L ≥ M ^ δ`)**:
For every base `b ≥ 2`, finite set `S` of primes coprime to `b`, and exponent `δ > 0`, there exist
`σ > 0` and `C > 0` (depending only on `b`, `S`, `δ`) such that for every `S`-smooth `M ≥ 1`,
every `a` coprime to `M`, and every `L` with `M ^ δ ≤ L` (including `L > M`),
`‖∑_{n < L} e(a * b ^ n / M)‖ ≤ C * L * M ^ (-σ)`. -/
theorem incomplete_geom_expSum_power_saving (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (δ : ℝ) (hδ : 0 < δ) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (M : ℕ), 1 ≤ M → (∀ p, p.Prime → p ∣ M → p ∈ S) →
      ∀ (a : ℤ), Nat.Coprime a.natAbs M →
      ∀ (L : ℕ), (M : ℝ) ^ δ ≤ (L : ℝ) →
        ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ))‖ ≤
          C * (L : ℝ) * (M : ℝ) ^ (-σ) :=
  ⟨incompleteGeomExp δ, incompleteGeomExp_pos hδ, incompleteGeomConst b S δ,
    incompleteGeomConst_pos b S hS δ,
    incomplete_geom_expSum_power_saving_explicit b hb S hS δ hδ⟩

/-- Shifted-interval version of `incomplete_geom_expSum_power_saving` over `Finset.Ico N₁ N₂`. -/
theorem incomplete_geom_expSum_power_saving_Ico (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (δ : ℝ) (hδ : 0 < δ) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (M : ℕ), 1 ≤ M → (∀ p, p.Prime → p ∣ M → p ∈ S) →
      ∀ (a : ℤ), Nat.Coprime a.natAbs M →
      ∀ (N₁ N₂ : ℕ), (M : ℝ) ^ δ ≤ ((N₂ - N₁ : ℕ) : ℝ) →
        ‖∑ n ∈ Finset.Ico N₁ N₂, eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ))‖ ≤
          C * ((N₂ - N₁ : ℕ) : ℝ) * (M : ℝ) ^ (-σ) := by
  obtain ⟨σ, hσ_pos, C, hC_pos, hPS⟩ :=
    incomplete_geom_expSum_power_saving b hb S hS δ hδ
  refine ⟨σ, hσ_pos, C, hC_pos, fun M hM hM_smooth a ha N₁ N₂ hlen => ?_⟩
  rw [Finset.sum_Ico_eq_sum_range]
  have hshift :
      ∑ k ∈ Finset.range (N₂ - N₁), eCircle ((a : ℝ) * (b : ℝ) ^ (N₁ + k) / (M : ℝ)) =
        ∑ k ∈ Finset.range (N₂ - N₁),
          eCircle (((a * (b : ℤ) ^ N₁ : ℤ) : ℝ) * (b : ℝ) ^ k / (M : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    push_cast
    rw [pow_add]
    ring
  rw [hshift]
  exact hPS M hM hM_smooth _ (coprime_mul_pow_of_smooth b S hS hM_smooth ha N₁) (N₂ - N₁) hlen

/-! ### Power-base bound and two-tier AP-splitting adaptive-degree bound -/

/-- **Power-base incomplete geometric exponential-sum bound**:
For every base `b ≥ 2`, finite set `S` of primes coprime to `b`, degree `d ≥ 2`, `ε > 0`, and
power `T ≥ 1`, replacing base `b` by `b ^ T` preserves `incompleteGeomBoundConst b S d ε` and
introduces a factor of `T` only in the first term `M ^ (-1 / (d + 1))`. -/
theorem incomplete_geom_expSum_bound_pow_base (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    {T : ℕ} (hT : 1 ≤ T) :
    ∀ (M : ℕ), 1 ≤ M → (∀ p, p.Prime → p ∣ M → p ∈ S) →
    ∀ (a : ℤ), Nat.Coprime a.natAbs M →
    ∀ (L : ℕ), 1 ≤ L →
      ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * ((b ^ T : ℕ) : ℝ) ^ n / (M : ℝ))‖ ≤
        incompleteGeomBoundConst b S d ε * (L : ℝ) ^ (1 + ε) *
          ((T : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) +
            (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (L : ℝ) +
            (M : ℝ) / (L : ℝ) ^ d) ^ ((1 : ℝ) / (2 : ℝ) ^ (d - 1)) := by
  intro M hM hM_smooth a ha L hL
  have hbT : 2 ≤ b ^ T := by
    calc
      2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ T := Nat.pow_le_pow_right (by omega) hT
  have hST : ∀ p ∈ S, p.Prime ∧ p.Coprime (b ^ T) :=
    fun p hp => ⟨(hS p hp).1, (hS p hp).2.pow_right T⟩
  let t₀ : ℕ := basePeriod b S
  let t₀' : ℕ := basePeriod (b ^ T) S
  have ht0_pos : 0 < t₀ := basePeriod_pos b S hS
  have ht0'_pos : 0 < t₀' := basePeriod_pos (b ^ T) S hST
  have ht0'_le : (t₀' : ℝ) ≤ (t₀ : ℝ) := by
    exact_mod_cast Nat.le_of_dvd ht0_pos (basePeriod_pow_dvd b S T)
  have ht0R_pos : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr ht0_pos
  have h2t0_ge1 : (1 : ℝ) ≤ 2 * (t₀ : ℝ) := by
    have : (1 : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast ht0_pos
    linarith
  let D_fac : ℕ := leadingDenLowerFactor b S d
  let D_fac' : ℕ := leadingDenLowerFactor (b ^ T) S d
  have hD_fac_pos : 0 < D_fac := leadingDenLowerFactor_pos b S (fun p hp => (hS p hp).1) d
  have hD_facR_pos : (0 : ℝ) < (D_fac : ℝ) := Nat.cast_pos.mpr hD_fac_pos
  have hD_fac'_le : (D_fac' : ℝ) ≤ (D_fac : ℝ) * (T : ℝ) := by
    exact_mod_cast leadingDenLowerFactor_pow_le b hb S hS d hT
  let C_W : ℝ := weylConst d ε
  have hC_W_pos : 0 < C_W := weylConst_pos d hd hε
  have hWeyl := weyl_inequality_exact_rat_explicit d hd ε hε
  let θ : ℝ := (1 : ℝ) / (2 : ℝ) ^ (d - 1)
  have hθ_pos : 0 < θ := by positivity
  let K_D : ℝ := max (D_fac : ℝ) ((2 * (t₀ : ℝ)) ^ d)
  have hK_D_pos : 0 < K_D := lt_of_lt_of_le hD_facR_pos (le_max_left _ _)
  let C : ℝ := max ((2 * (t₀ : ℝ)) ^ θ) (C_W * K_D ^ θ)
  change ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * ((b ^ T : ℕ) : ℝ) ^ n / (M : ℝ))‖ ≤
    C * (L : ℝ) ^ (1 + ε) *
      ((T : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) +
        (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (L : ℝ) +
        (M : ℝ) / (L : ℝ) ^ d) ^ ((1 : ℝ) / (2 : ℝ) ^ (d - 1))
  let P' : ℕ := simultaneousStep (b ^ T) S d M
  have hP'_pos : 0 < P' := simultaneousStep_pos (b ^ T) S (fun p hp => (hS p hp).1) d M
  have hP'R_pos : (0 : ℝ) < (P' : ℝ) := Nat.cast_pos.mpr hP'_pos
  have hP'_le : (P' : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) :=
    simultaneousStep_le_rpow (b ^ T) hbT S hST d hM hM_smooth
  let q' : ℕ := t₀' * P'
  have hq'_pos : 0 < q' := mul_pos ht0'_pos hP'_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  let B : ℝ :=
    (T : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) +
      (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (L : ℝ) +
      (M : ℝ) / (L : ℝ) ^ d
  have hB_pos : 0 < B := by positivity
  by_cases hLsmall : L < 2 * q'
  · have hL_le_2q' : (L : ℝ) ≤ 2 * (t₀ : ℝ) * (P' : ℝ) := by
      have h1 : (L : ℝ) ≤ (2 * q' : ℕ) := by exact_mod_cast hLsmall.le
      have h2 : ((2 * q' : ℕ) : ℝ) = 2 * (t₀' : ℝ) * (P' : ℝ) := by
        simp only [q', Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
      have h3 : 2 * (t₀' : ℝ) * (P' : ℝ) ≤ 2 * (t₀ : ℝ) * (P' : ℝ) := by nlinarith
      linarith
    have hL_le_M : (L : ℝ) ≤ 2 * (t₀ : ℝ) * (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) :=
      hL_le_2q'.trans (mul_le_mul_of_nonneg_left hP'_le (by positivity))
    have hinv_le_B : (2 * (t₀ : ℝ))⁻¹ ≤ B := by
      have h1 : (2 * (t₀ : ℝ))⁻¹ ≤ (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (L : ℝ) := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hLpos]
        linarith
      have ha1 : 0 ≤ (T : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by positivity
      have ha2 : 0 ≤ (M : ℝ) / (L : ℝ) ^ d := by positivity
      linarith
    have hCB_ge1 : 1 ≤ C * B ^ θ := by
      have h1 : ((2 * (t₀ : ℝ))⁻¹) ^ θ ≤ B ^ θ :=
        Real.rpow_le_rpow (by positivity) hinv_le_B hθ_pos.le
      have h2 : (2 * (t₀ : ℝ)) ^ θ * ((2 * (t₀ : ℝ))⁻¹) ^ θ = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          mul_inv_cancel₀ (by linarith), Real.one_rpow]
      calc
        1 = (2 * (t₀ : ℝ)) ^ θ * ((2 * (t₀ : ℝ))⁻¹) ^ θ := h2.symm
        _ ≤ (2 * (t₀ : ℝ)) ^ θ * B ^ θ :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by positivity) _)
        _ ≤ C * B ^ θ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hB_pos.le _)
    have htriv :
        ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * ((b ^ T : ℕ) : ℝ) ^ n / (M : ℝ))‖ ≤ (L : ℝ) := by
      calc
        ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * ((b ^ T : ℕ) : ℝ) ^ n / (M : ℝ))‖
          ≤ ∑ n ∈ Finset.range L, ‖eCircle ((a : ℝ) * ((b ^ T : ℕ) : ℝ) ^ n / (M : ℝ))‖ :=
            norm_sum_le _ _
        _ = (L : ℝ) := by simp [norm_eCircle]
    have hL_rpow : (L : ℝ) ≤ (L : ℝ) ^ (1 + ε) := by
      conv_lhs => rw [← Real.rpow_one (L : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hLge1 (by linarith)
    calc
      ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * ((b ^ T : ℕ) : ℝ) ^ n / (M : ℝ))‖
        ≤ (L : ℝ) ^ (1 + ε) := htriv.trans hL_rpow
      _ = (L : ℝ) ^ (1 + ε) * 1 := (mul_one _).symm
      _ ≤ (L : ℝ) ^ (1 + ε) * (C * B ^ θ) :=
          mul_le_mul_of_nonneg_left hCB_ge1 (Real.rpow_nonneg hLpos.le _)
      _ = C * (L : ℝ) ^ (1 + ε) * B ^ θ := by ring
  · have hL_ge_2q' : 2 * q' ≤ L := Nat.le_of_not_lt hLsmall
    rw [sum_range_mod_split
      (fun n => eCircle ((a : ℝ) * ((b ^ T : ℕ) : ℝ) ^ n / (M : ℝ))) hq'_pos L]
    have hclass : ∀ w ∈ Finset.range q',
        ‖∑ z ∈ Finset.range ((L + q' - 1 - w) / q'),
            eCircle ((a : ℝ) * ((b ^ T : ℕ) : ℝ) ^ (q' * z + w) / (M : ℝ))‖ ≤
          (C_W * K_D ^ θ * (L : ℝ) ^ ε * B ^ θ) * (((L + q' - 1 - w) / q' : ℕ) : ℝ) := by
      intro w hw_mem
      have hw : w < q' := Finset.mem_range.mp hw_mem
      obtain ⟨hZw_ge1, hZw_leL, hZw_lo⟩ := class_len_bounds hw hL_ge_2q'
      set Z_w : ℕ := (L + q' - 1 - w) / q'
      have hZw_pos : (0 : ℝ) < (Z_w : ℝ) := Nat.cast_pos.mpr (by omega)
      set P_Q : Polynomial ℚ := polyTrunc (b ^ T) S d M a w
      set P_R : Polynomial ℝ := P_Q.map (Rat.castHom ℝ)
      have hPR_deg : P_R.natDegree ≤ d :=
        Polynomial.natDegree_map_le.trans (polyTrunc_natDegree_le (b ^ T) S d M a w)
      have hsum_eq :
          ∑ z ∈ Finset.range Z_w,
              eCircle ((a : ℝ) * ((b ^ T : ℕ) : ℝ) ^ (q' * z + w) / (M : ℝ)) =
            ∑ z ∈ Finset.range Z_w, eCircle (P_R.eval (z : ℝ)) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        obtain ⟨K, hK⟩ := simultaneous_poly_truncation (b ^ T) hbT S hST d hM hM_smooth a w z
        have hK_real :
            (a : ℝ) * ((b ^ T : ℕ) : ℝ) ^ (q' * z + w) / (M : ℝ) =
              P_R.eval (z : ℝ) + (K : ℝ) := by
          have hcast := congrArg (Rat.cast : ℚ → ℝ) hK
          simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow,
            Rat.cast_natCast, Rat.cast_add] at hcast
          have heval : ((P_Q.eval (z : ℚ) : ℚ) : ℝ) = P_R.eval (z : ℝ) := by
            have hmap :=
              Polynomial.eval_map_apply (f := Rat.castHom ℝ) (p := P_Q) (x := (z : ℚ))
            simpa only [P_R, Rat.coe_castHom, Rat.cast_natCast] using hmap.symm
          rw [← heval]
          exact hcast
        rw [hK_real, eCircle_add_int]
      set qScaled : ℚ := (Nat.factorial d : ℚ) * P_Q.coeff d
      set A' : ℤ := qScaled.num
      set Q' : ℕ := qScaled.den
      have hQ'_ge1 : 1 ≤ Q' := Rat.pos qScaled
      have hQ'_pos : (0 : ℝ) < (Q' : ℝ) := Nat.cast_pos.mpr hQ'_ge1
      have hQ'_cop : Nat.Coprime A'.natAbs Q' := qScaled.reduced
      have hlead : (Nat.factorial d : ℝ) * P_R.coeff d = (A' : ℝ) / (Q' : ℝ) := by
        have hcoeff : P_R.coeff d = ((P_Q.coeff d : ℚ) : ℝ) := by
          simp only [P_R, Polynomial.coeff_map, Rat.coe_castHom]
        have hscaled : (Nat.factorial d : ℝ) * ((P_Q.coeff d : ℚ) : ℝ) = (qScaled : ℝ) := by
          simp only [qScaled, Rat.cast_mul, Rat.cast_natCast]
        rw [hcoeff, hscaled, Rat.cast_def]
      have hweyl_w := hWeyl Z_w hZw_ge1 P_R hPR_deg A' Q' hQ'_ge1 hQ'_cop hlead
      obtain ⟨hQ'_lo, hQ'_hi⟩ :=
        scaled_leading_den_bounds (b ^ T) hbT S hST d hM hM_smooth a ha w
      set D_w : ℝ := 1 / (Q' : ℝ) + 1 / (Z_w : ℝ) + (Q' : ℝ) / (Z_w : ℝ) ^ d
      have hDw_pos : 0 < D_w := by positivity
      have ht1 : 1 / (Q' : ℝ) ≤ K_D * ((T : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) := by
        have hneg : (M : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) =
            ((M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)))⁻¹ := by
          rw [neg_div, Real.rpow_neg hMpos.le]
        have hD_fac'_pos : (0 : ℝ) < (D_fac' : ℝ) :=
          Nat.cast_pos.mpr (leadingDenLowerFactor_pos (b ^ T) S (fun p hp => (hS p hp).1) d)
        have h1 : 1 / (Q' : ℝ) ≤ (D_fac' : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by
          rw [hneg, one_div, ← inv_inv (D_fac' : ℝ), ← mul_inv]
          exact inv_anti₀ (by positivity) hQ'_lo
        have h2 : (D_fac' : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) ≤
            (D_fac : ℝ) * ((T : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) := by
          have := mul_le_mul_of_nonneg_right hD_fac'_le
            (Real.rpow_nonneg hMpos.le (-(1 : ℝ) / ((d : ℝ) + 1)))
          linarith
        exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      have ht2 : 1 / (Z_w : ℝ) ≤ K_D * ((M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (L : ℝ)) := by
        have h2t0_le_pow : 2 * (t₀ : ℝ) ≤ (2 * (t₀ : ℝ)) ^ d := by
          conv_lhs => rw [← pow_one (2 * (t₀ : ℝ))]
          exact pow_le_pow_right₀ h2t0_ge1 (by omega)
        have h1 : 1 / (Z_w : ℝ) ≤ 2 * (q' : ℝ) / (L : ℝ) := by
          rw [div_le_div_iff₀ hZw_pos hLpos, one_mul]
          have hqR : (0 : ℝ) < 2 * (q' : ℝ) := by
            have : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'_pos
            linarith
          linarith [(div_le_iff₀ hqR).mp hZw_lo]
        have h2 : 2 * (q' : ℝ) / (L : ℝ) ≤
            (2 * (t₀ : ℝ)) * ((M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (L : ℝ)) := by
          have hqeq : 2 * (q' : ℝ) / (L : ℝ) = (2 * (t₀' : ℝ)) * ((P' : ℝ) / (L : ℝ)) := by
            simp only [q', Nat.cast_mul]
            ring
          rw [hqeq]
          have h3 : (2 * (t₀' : ℝ)) * ((P' : ℝ) / (L : ℝ)) ≤
              (2 * (t₀ : ℝ)) * ((P' : ℝ) / (L : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          exact h3.trans (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hP'_le hLpos.le) (by positivity))
        exact (h1.trans h2).trans
          (mul_le_mul_of_nonneg_right (h2t0_le_pow.trans (le_max_right _ _)) (by positivity))
      have ht3 : (Q' : ℝ) / (Z_w : ℝ) ^ d ≤ K_D * ((M : ℝ) / (L : ℝ) ^ d) := by
        have hQP_le_M : (Q' : ℝ) * (P' : ℝ) ^ d ≤ (M : ℝ) := by
          have hPd : (P' : ℝ) ^ d ≤ (M : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
            calc
              (P' : ℝ) ^ d ≤ ((M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1))) ^ d :=
                pow_le_pow_left₀ hP'R_pos.le hP'_le d
              _ = (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1) * (d : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
              _ = (M : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
                congr 1
                ring
          calc
            (Q' : ℝ) * (P' : ℝ) ^ d
              ≤ (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) * (M : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)) :=
                mul_le_mul hQ'_hi hPd (pow_nonneg hP'R_pos.le d) (by positivity)
            _ = (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1) + (d : ℝ) / ((d : ℝ) + 1)) :=
                (Real.rpow_add hMpos _ _).symm
            _ = (M : ℝ) := by
                have hexp : (1 : ℝ) / ((d : ℝ) + 1) + (d : ℝ) / ((d : ℝ) + 1) = 1 := by
                  field_simp [hd1_pos.ne']
                  ring
                rw [hexp, Real.rpow_one]
        have hZpow : ((L : ℝ) / (2 * (q' : ℝ))) ^ d ≤ (Z_w : ℝ) ^ d :=
          pow_le_pow_left₀ (by positivity) hZw_lo d
        have h1 : (Q' : ℝ) / (Z_w : ℝ) ^ d ≤ (Q' : ℝ) / ((L : ℝ) / (2 * (q' : ℝ))) ^ d :=
          div_le_div_of_nonneg_left hQ'_pos.le (by positivity) hZpow
        have h2 : (Q' : ℝ) / ((L : ℝ) / (2 * (q' : ℝ))) ^ d =
            (2 * (t₀' : ℝ)) ^ d * (((Q' : ℝ) * (P' : ℝ) ^ d) / (L : ℝ) ^ d) := by
          rw [div_pow, div_div_eq_mul_div]
          have hqcast : (2 * (q' : ℝ)) ^ d = (2 * (t₀' : ℝ)) ^ d * (P' : ℝ) ^ d := by
            simp only [q', Nat.cast_mul, ← mul_assoc, mul_pow]
          rw [hqcast]
          ring
        have hpow_t0 : (2 * (t₀' : ℝ)) ^ d ≤ (2 * (t₀ : ℝ)) ^ d :=
          pow_le_pow_left₀ (by positivity) (by linarith) d
        have h3 : (2 * (t₀' : ℝ)) ^ d * (((Q' : ℝ) * (P' : ℝ) ^ d) / (L : ℝ) ^ d) ≤
            (2 * (t₀ : ℝ)) ^ d * ((M : ℝ) / (L : ℝ) ^ d) :=
          mul_le_mul hpow_t0 (div_le_div_of_nonneg_right hQP_le_M (by positivity))
            (by positivity) (by positivity)
        exact ((h1.trans_eq h2).trans h3).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      have hDw_le : D_w ≤ K_D * B := by
        simp only [D_w, B]
        linarith
      have hDw_rpow : D_w ^ θ ≤ K_D ^ θ * B ^ θ := by
        calc
          D_w ^ θ ≤ (K_D * B) ^ θ := Real.rpow_le_rpow hDw_pos.le hDw_le hθ_pos.le
          _ = K_D ^ θ * B ^ θ := Real.mul_rpow hK_D_pos.le hB_pos.le
      have hZw_rpow : (Z_w : ℝ) ^ (1 + ε) ≤ (L : ℝ) ^ ε * (Z_w : ℝ) := by
        have hZw_leLR : (Z_w : ℝ) ≤ (L : ℝ) := by exact_mod_cast hZw_leL
        calc
          (Z_w : ℝ) ^ (1 + ε) = (Z_w : ℝ) ^ (1 : ℝ) * (Z_w : ℝ) ^ ε :=
            Real.rpow_add hZw_pos 1 ε
          _ = (Z_w : ℝ) * (Z_w : ℝ) ^ ε := by rw [Real.rpow_one]
          _ ≤ (Z_w : ℝ) * (L : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hZw_pos.le hZw_leLR hε.le) hZw_pos.le
          _ = (L : ℝ) ^ ε * (Z_w : ℝ) := mul_comm _ _
      rw [hsum_eq]
      calc
        ‖∑ z ∈ Finset.range Z_w, eCircle (P_R.eval (z : ℝ))‖
          ≤ C_W * (Z_w : ℝ) ^ (1 + ε) * D_w ^ θ := hweyl_w
        _ ≤ C_W * ((L : ℝ) ^ ε * (Z_w : ℝ)) * (K_D ^ θ * B ^ θ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hZw_rpow hC_W_pos.le)
              hDw_rpow (Real.rpow_nonneg hDw_pos.le _) (by positivity)
        _ = (C_W * K_D ^ θ * (L : ℝ) ^ ε * B ^ θ) * (Z_w : ℝ) := by ring
    calc
      ‖∑ w ∈ Finset.range q', ∑ z ∈ Finset.range ((L + q' - 1 - w) / q'),
          eCircle ((a : ℝ) * ((b ^ T : ℕ) : ℝ) ^ (q' * z + w) / (M : ℝ))‖
        ≤ ∑ w ∈ Finset.range q',
            ‖∑ z ∈ Finset.range ((L + q' - 1 - w) / q'),
              eCircle ((a : ℝ) * ((b ^ T : ℕ) : ℝ) ^ (q' * z + w) / (M : ℝ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ w ∈ Finset.range q',
            (C_W * K_D ^ θ * (L : ℝ) ^ ε * B ^ θ) * (((L + q' - 1 - w) / q' : ℕ) : ℝ) :=
          Finset.sum_le_sum hclass
      _ = (C_W * K_D ^ θ * (L : ℝ) ^ ε * B ^ θ) *
            ∑ w ∈ Finset.range q', (((L + q' - 1 - w) / q' : ℕ) : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ = (C_W * K_D ^ θ * (L : ℝ) ^ ε * B ^ θ) * (L : ℝ) := by
          rw [sum_range_mod_split_card hq'_pos L]
      _ = (C_W * K_D ^ θ) * (L : ℝ) ^ (1 + ε) * B ^ θ := by
          have hLsplit : (L : ℝ) ^ (1 + ε) = (L : ℝ) * (L : ℝ) ^ ε := by
            rw [Real.rpow_add hLpos 1 ε, Real.rpow_one]
          rw [hLsplit]
          ring
      _ ≤ C * (L : ℝ) ^ (1 + ε) * B ^ θ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hLpos.le _))
            (Real.rpow_nonneg hB_pos.le _)

private lemma eCircle_add_eq_mul (x y : ℝ) : eCircle (x + y) = eCircle x * eCircle y := by
  simp only [eCircle, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma eCircle_periodic_mul_add {φ : ℕ → ℝ} {T : ℕ}
    (hφ : ∀ n, eCircle (φ (n + T)) = eCircle (φ n)) (m r : ℕ) :
    eCircle (φ (T * m + r)) = eCircle (φ r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : T * (m + 1) + r = (T * m + r) + T := by ring
    rw [heq, hφ, ih]

/-- **Two-tier AP-splitting adaptive-degree incomplete exponential-sum bound**:
For every base `b ≥ 2`, finite set `S` of primes coprime to `b`, exponent range
`0 < α_min ≤ 1`, `α_max : ℝ`, and period exponent `τ < α_min / 3` (independent of `|S|`),
there exist `0 < σ ≤ 1` and `C > 0` such that for every `S`-smooth `M ≥ 1`, every `a` coprime to
`M`, every period `T ≥ 1`, every `T`-periodic (mod `1`) rough phase `φ`, and every length `L ≥ 1`
with `L ^ α_min ≤ M ≤ L ^ α_max` and `T ≤ L ^ τ`,
`‖∑_{n < L} e(a * b ^ n / M + φ n)‖ ≤ C * L * L ^ (-σ)`. -/
theorem incomplete_geom_expSum_two_tier_adaptive (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b)
    (α_min α_max τ : ℝ) (hα_min : 0 < α_min) (hα_min_le : α_min ≤ 1)
    (hτ_lt : τ < α_min / 3) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (M : ℕ), 1 ≤ M → (∀ p, p.Prime → p ∣ M → p ∈ S) →
      ∀ (a : ℤ), Nat.Coprime a.natAbs M →
      ∀ (T : ℕ), 1 ≤ T →
      ∀ (φ : ℕ → ℝ), (∀ n, eCircle (φ (n + T)) = eCircle (φ n)) →
      ∀ (L : ℕ), 1 ≤ L →
        (L : ℝ) ^ α_min ≤ (M : ℝ) → (M : ℝ) ≤ (L : ℝ) ^ α_max → (T : ℝ) ≤ (L : ℝ) ^ τ →
        ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ) + φ n)‖ ≤
          C * (L : ℝ) * (L : ℝ) ^ (-σ) := by
  let η : ℝ := α_min / 3 - τ
  have hη : 0 < η := sub_pos.mpr hτ_lt
  let d_max : ℕ := max 2 (Nat.floor (3 * α_max / α_min))
  let σ : ℝ := min (η / (2 : ℝ) ^ d_max) ((1 : ℝ) / 2)
  have hσ_pos : 0 < σ := lt_min (by positivity) (by norm_num)
  have hσ_le1 : σ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hσ_le_half : σ ≤ (1 : ℝ) / 2 := min_le_right _ _
  let C_deg : ℕ → ℝ := fun d =>
    incompleteGeomBoundConst b S d (η / (2 : ℝ) ^ d) *
      (3 + (2 : ℝ) ^ d) ^ ((1 : ℝ) / (2 : ℝ) ^ (d - 1))
  let C : ℝ := max 2 (∑ d ∈ Finset.Icc 2 d_max, C_deg d)
  have hC_ge2 : (2 : ℝ) ≤ C := le_max_left _ _
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) hC_ge2
  refine ⟨σ, hσ_pos, hσ_le1, C, hC_pos,
    fun M hM hM_smooth a ha T hT φ hφ L hL hM_lo hM_hi hT_hi => ?_⟩
  have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le zero_lt_one hLge1
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have htriv :
      ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ) + φ n)‖ ≤ (L : ℝ) := by
    calc
      ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ) + φ n)‖
        ≤ ∑ n ∈ Finset.range L, ‖eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ) + φ n)‖ :=
          norm_sum_le _ _
      _ = (L : ℝ) := by simp [norm_eCircle]
  by_cases hL1 : L = 1
  · subst hL1
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at htriv ⊢
    linarith only [htriv, hC_ge2]
  · have hLge2 : 2 ≤ L := by omega
    by_cases hLsmall : L < 2 * T
    · have h1_le : (1 : ℝ) ≤ 2 * (L : ℝ) ^ (-σ) := by
        have hL_le_2T : (L : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast hLsmall.le
        have hL_le_pow : (L : ℝ) ≤ 2 * (L : ℝ) ^ τ := hL_le_2T.trans (by linarith only [hT_hi])
        have hdiv : (1 : ℝ) ≤ 2 * (L : ℝ) ^ (τ - 1) := by
          have := div_le_div_of_nonneg_right hL_le_pow hLpos.le
          rw [div_self hLpos.ne', mul_div_assoc,
            show (L : ℝ) ^ τ / (L : ℝ) = (L : ℝ) ^ (τ - 1) by
              conv_lhs => arg 2; rw [← Real.rpow_one (L : ℝ)]
              exact (Real.rpow_sub hLpos τ 1).symm] at this
          exact this
        have hexp : τ - 1 ≤ -σ := by linarith only [hτ_lt, hα_min_le, hσ_le_half]
        have hmono : (L : ℝ) ^ (τ - 1) ≤ (L : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_exponent_le hLge1 hexp
        linarith only [hdiv, hmono]
      calc
        ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ) + φ n)‖
          ≤ (L : ℝ) * 1 := by linarith only [htriv]
        _ ≤ (L : ℝ) * (2 * (L : ℝ) ^ (-σ)) := mul_le_mul_of_nonneg_left h1_le hLpos.le
        _ = 2 * (L : ℝ) * (L : ℝ) ^ (-σ) := by ring
        _ ≤ C * (L : ℝ) * (L : ℝ) ^ (-σ) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_ge2 hLpos.le) (by positivity)
    · have hL_ge_2T : 2 * T ≤ L := Nat.le_of_not_lt hLsmall
      have hlogL_pos : 0 < Real.log (L : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < L by omega))
      set μ : ℝ := Real.log (M : ℝ) / Real.log (L : ℝ)
      have hM_eq : (M : ℝ) = (L : ℝ) ^ μ := by
        rw [Real.rpow_def_of_pos hLpos, mul_div_cancel₀ _ hlogL_pos.ne', Real.exp_log hMpos]
      have hμ_lo : α_min ≤ μ := by
        have hlog := Real.log_le_log (Real.rpow_pos_of_pos hLpos _) hM_lo
        rw [Real.log_rpow hLpos] at hlog
        exact (le_div_iff₀ hlogL_pos).mpr hlog
      have hμ_hi : μ ≤ α_max := by
        have hlog := Real.log_le_log hMpos hM_hi
        rw [Real.log_rpow hLpos] at hlog
        exact (div_le_iff₀ hlogL_pos).mpr hlog
      -- Adaptive degree `d = ⌊3 * μ / α_min - 1⌋ ∈ [2, d_max]`.
      set d : ℕ := Nat.floor (3 * μ / α_min - 1)
      have h3μ_ge3 : (3 : ℝ) ≤ 3 * μ / α_min := by
        rw [le_div_iff₀ hα_min]
        linarith only [hμ_lo]
      have hd_ge2 : 2 ≤ d := Nat.le_floor (by norm_cast; linarith only [h3μ_ge3])
      have hd_le_dmax : d ≤ d_max := by
        have h1 : 3 * μ / α_min - 1 ≤ 3 * α_max / α_min := by
          have : 3 * μ / α_min ≤ 3 * α_max / α_min :=
            div_le_div_of_nonneg_right (by linarith only [hμ_hi]) hα_min.le
          linarith only [this]
        exact (Nat.floor_mono h1).trans (le_max_right 2 _)
      have hd_mem : d ∈ Finset.Icc 2 d_max := Finset.mem_Icc.mpr ⟨hd_ge2, hd_le_dmax⟩
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      have hd_le_real : (d : ℝ) ≤ 3 * μ / α_min - 1 := Nat.floor_le (by linarith only [h3μ_ge3])
      have hd_lt_real : 3 * μ / α_min - 1 < (d : ℝ) + 1 := Nat.lt_floor_add_one _
      have hterm1_exp : α_min / 3 ≤ μ / ((d : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by norm_num) hd1_pos]
        have hmul : ((d : ℝ) + 1) * α_min ≤ 3 * μ := by
          have h := (le_div_iff₀ hα_min).mp
            (by linarith only [hd_le_real] : (d : ℝ) + 1 ≤ 3 * μ / α_min)
          linarith only [h]
        linarith only [hmul]
      have hμ_div_d_le : μ / (d : ℝ) ≤ 2 / 3 := by
        rw [div_le_div_iff₀ hd_pos (by norm_num)]
        by_cases hd2 : d = 2
        · have hlt : 3 * μ / α_min < 4 := by
            rw [hd2] at hd_lt_real
            norm_num at hd_lt_real
            linarith only [hd_lt_real]
          have h3μ : 3 * μ < 4 * α_min := (div_lt_iff₀ hα_min).mp hlt
          rw [hd2]
          norm_num
          linarith only [h3μ, hα_min_le, hα_min]
        · have hd3 : 3 ≤ d := by omega
          have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
          have h4α : 4 * α_min ≤ 3 * μ :=
            (le_div_iff₀ hα_min).mp (by linarith only [hd3R, hd_le_real])
          have h2d : 3 * μ - 2 * α_min < (d : ℝ) * α_min := by
            have := (div_lt_iff₀ hα_min).mp
              (by linarith only [hd_lt_real] : 3 * μ / α_min < (d : ℝ) + 2)
            linarith only [this]
          have hμ_nn : 0 ≤ μ := by linarith only [hα_min, h4α]
          have h1m : 0 ≤ 3 * μ * (1 - α_min) :=
            mul_nonneg (by linarith only [hμ_nn]) (sub_nonneg.mpr hα_min_le)
          have h1m_eq : 3 * μ * (1 - α_min) = 3 * μ - (μ * 3) * α_min := by ring
          have h2d_eq : 2 * ((d : ℝ) * α_min) = (2 * (d : ℝ)) * α_min := by ring
          have hkey : (μ * 3) * α_min ≤ (2 * (d : ℝ)) * α_min := by
            linarith only [h4α, h1m, h1m_eq, h2d, h2d_eq]
          exact le_of_mul_le_mul_right hkey hα_min
      have hterm3_exp : α_min / 3 ≤ 1 - μ / (d : ℝ) := by
        linarith only [hα_min_le, hμ_div_d_le]
      have hterm2_exp : μ / ((d : ℝ) + 1) ≤ 2 / 3 := by
        have hle : μ / ((d : ℝ) + 1) ≤ μ / (d : ℝ) :=
          div_le_div_of_nonneg_left (by linarith only [hα_min, hμ_lo]) hd_pos (by linarith only [])
        exact hle.trans hμ_div_d_le
      -- Apply AP splitting mod `T` and `incomplete_geom_expSum_bound_pow_base` at degree `d`.
      let ε_d : ℝ := η / (2 : ℝ) ^ d
      have hε_d : 0 < ε_d := by positivity
      let θ_d : ℝ := (1 : ℝ) / (2 : ℝ) ^ (d - 1)
      have hθ_d_pos : 0 < θ_d := by positivity
      have h2ε_eq : η * θ_d = 2 * ε_d := by
        dsimp only [ε_d, θ_d]
        have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow]
        field_simp
      have hσ_le_εd : σ ≤ ε_d := by
        refine (min_le_left _ _).trans ?_
        dsimp only [ε_d]
        exact div_le_div_of_nonneg_left hη.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) hd_le_dmax)
      have hCdeg_le_C : C_deg d ≤ C := by
        refine (Finset.single_le_sum (f := C_deg) (fun k _ => ?_) hd_mem).trans (le_max_right _ _)
        dsimp only [C_deg]
        exact mul_nonneg (incompleteGeomBoundConst_pos b S hS k _).le (by positivity)
      rw [sum_range_mod_split
        (fun n => eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ) + φ n)) (by omega : 0 < T) L]
      have hclass : ∀ r ∈ Finset.range T,
          ‖∑ m ∈ Finset.range ((L + T - 1 - r) / T),
              eCircle ((a : ℝ) * (b : ℝ) ^ (T * m + r) / (M : ℝ) + φ (T * m + r))‖ ≤
            (C_deg d * (L : ℝ) ^ (-σ)) * (((L + T - 1 - r) / T : ℕ) : ℝ) := by
        intro r hr_mem
        have hr : r < T := Finset.mem_range.mp hr_mem
        obtain ⟨hZr_ge1, hZr_leL, hZr_lo⟩ := class_len_bounds hr hL_ge_2T
        set Z_r : ℕ := (L + T - 1 - r) / T
        have hZr_pos : (0 : ℝ) < (Z_r : ℝ) := Nat.cast_pos.mpr (by omega)
        have hZr_leLR : (Z_r : ℝ) ≤ (L : ℝ) := by exact_mod_cast hZr_leL
        -- Pull out the constant rough phase `eCircle (φ r)`.
        have hfreeze :
            ∑ m ∈ Finset.range Z_r,
                eCircle ((a : ℝ) * (b : ℝ) ^ (T * m + r) / (M : ℝ) + φ (T * m + r)) =
              eCircle (φ r) *
                ∑ m ∈ Finset.range Z_r,
                  eCircle (((a * (b : ℤ) ^ r : ℤ) : ℝ) * ((b ^ T : ℕ) : ℝ) ^ m / (M : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [eCircle_add_eq_mul, eCircle_periodic_mul_add hφ m r, mul_comm]
          congr 2
          push_cast
          rw [pow_add, pow_mul]
          ring
        rw [hfreeze, norm_mul, norm_eCircle, one_mul]
        have ha_r : Nat.Coprime (a * (b : ℤ) ^ r).natAbs M :=
          coprime_mul_pow_of_smooth b S hS hM_smooth ha r
        have hpow_bd :=
          incomplete_geom_expSum_bound_pow_base b hb S hS d hd_ge2 ε_d hε_d hT
            M hM hM_smooth (a * (b : ℤ) ^ r) ha_r Z_r hZr_ge1
        set B_r : ℝ :=
          (T : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) +
            (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (Z_r : ℝ) +
            (M : ℝ) / (Z_r : ℝ) ^ d
        have hBr_pos : 0 < B_r := by positivity
        have ht1 : (T : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) ≤ (L : ℝ) ^ (-η) := by
          calc
            (T : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1))
              ≤ (L : ℝ) ^ τ * ((L : ℝ) ^ μ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by
                rw [← hM_eq]
                exact mul_le_mul_of_nonneg_right hT_hi (by positivity)
            _ = (L : ℝ) ^ (τ + μ * (-(1 : ℝ) / ((d : ℝ) + 1))) := by
                rw [← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
            _ ≤ (L : ℝ) ^ (-η) := by
                refine Real.rpow_le_rpow_of_exponent_le hLge1 ?_
                have hmul : μ * (-(1 : ℝ) / ((d : ℝ) + 1)) = -(μ / ((d : ℝ) + 1)) := by ring
                rw [hmul]
                dsimp only [η]
                linarith only [hterm1_exp]
        have ht2 : (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (Z_r : ℝ) ≤ 2 * (L : ℝ) ^ (-η) := by
          have h1 : (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (Z_r : ℝ) ≤
              (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / ((L : ℝ) / (2 * (T : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hZr_lo
          have h2 : (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / ((L : ℝ) / (2 * (T : ℝ))) =
              2 * ((T : ℝ) * (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (L : ℝ)) := by
            field_simp [hLpos.ne', hTpos.ne']
          have h3 : (T : ℝ) * (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (L : ℝ) ≤ (L : ℝ) ^ (-η) := by
            calc
              (T : ℝ) * (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (L : ℝ)
                ≤ (L : ℝ) ^ τ * ((L : ℝ) ^ μ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) / (L : ℝ) := by
                  rw [← hM_eq]
                  exact div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hT_hi (by positivity)) hLpos.le
              _ = (L : ℝ) ^ (τ + μ / ((d : ℝ) + 1) - 1) := by
                  rw [← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
                  conv_lhs => arg 2; rw [← Real.rpow_one (L : ℝ)]
                  rw [← Real.rpow_sub hLpos]
                  congr 1
                  ring
              _ ≤ (L : ℝ) ^ (-η) := by
                  refine Real.rpow_le_rpow_of_exponent_le hLge1 ?_
                  dsimp only [η]
                  linarith only [hterm2_exp, hα_min_le]
          linarith only [h1, h2, h3]
        have ht3 : (M : ℝ) / (Z_r : ℝ) ^ d ≤ (2 : ℝ) ^ d * (L : ℝ) ^ (-η) := by
          have hZpow : ((L : ℝ) / (2 * (T : ℝ))) ^ d ≤ (Z_r : ℝ) ^ d :=
            pow_le_pow_left₀ (by positivity) hZr_lo d
          have h1 : (M : ℝ) / (Z_r : ℝ) ^ d ≤ (M : ℝ) / ((L : ℝ) / (2 * (T : ℝ))) ^ d :=
            div_le_div_of_nonneg_left hMpos.le (by positivity) hZpow
          have h2 : (M : ℝ) / ((L : ℝ) / (2 * (T : ℝ))) ^ d =
              (2 : ℝ) ^ d * ((T : ℝ) ^ d * (M : ℝ) / (L : ℝ) ^ d) := by
            rw [div_pow, mul_pow, div_div_eq_mul_div]
            ring
          have hTd : (T : ℝ) ^ d ≤ (L : ℝ) ^ ((d : ℝ) * τ) := by
            calc
              (T : ℝ) ^ d ≤ ((L : ℝ) ^ τ) ^ d := pow_le_pow_left₀ hTpos.le hT_hi d
              _ = (L : ℝ) ^ ((d : ℝ) * τ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, mul_comm]
          have h3 : (T : ℝ) ^ d * (M : ℝ) / (L : ℝ) ^ d ≤ (L : ℝ) ^ (-η) := by
            calc
              (T : ℝ) ^ d * (M : ℝ) / (L : ℝ) ^ d
                ≤ (L : ℝ) ^ ((d : ℝ) * τ) * (L : ℝ) ^ μ / (L : ℝ) ^ (d : ℝ) := by
                  rw [← hM_eq, Real.rpow_natCast]
                  exact div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hTd hMpos.le) (by positivity)
              _ = (L : ℝ) ^ ((d : ℝ) * τ + μ - (d : ℝ)) := by
                  rw [← Real.rpow_add hLpos, ← Real.rpow_sub hLpos]
              _ ≤ (L : ℝ) ^ (-η) := by
                  refine Real.rpow_le_rpow_of_exponent_le hLge1 ?_
                  have h1' : (d : ℝ) * (α_min / 3) ≤ (d : ℝ) - μ := by
                    have := mul_le_mul_of_nonneg_left hterm3_exp hd_pos.le
                    have hmul : (d : ℝ) * (1 - μ / (d : ℝ)) = (d : ℝ) - μ := by
                      field_simp [hd_pos.ne']
                    linarith only [this, hmul]
                  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
                  have hdη : η ≤ (d : ℝ) * η := le_mul_of_one_le_left hη.le hd_ge1
                  have hdη_eq : (d : ℝ) * η = (d : ℝ) * (α_min / 3) - (d : ℝ) * τ := by
                    dsimp only [η]
                    ring
                  linarith only [h1', hdη, hdη_eq]
          exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        have hBr_le : B_r ≤ (3 + (2 : ℝ) ^ d) * (L : ℝ) ^ (-η) := by
          have hsum : (3 + (2 : ℝ) ^ d) * (L : ℝ) ^ (-η) =
              3 * (L : ℝ) ^ (-η) + (2 : ℝ) ^ d * (L : ℝ) ^ (-η) :=
            add_mul 3 ((2 : ℝ) ^ d) ((L : ℝ) ^ (-η))
          dsimp only [B_r]
          linarith only [ht1, ht2, ht3, hsum]
        have hBr_rpow : B_r ^ θ_d ≤ (3 + (2 : ℝ) ^ d) ^ θ_d * (L : ℝ) ^ (-(2 * ε_d)) := by
          calc
            B_r ^ θ_d ≤ ((3 + (2 : ℝ) ^ d) * (L : ℝ) ^ (-η)) ^ θ_d :=
              Real.rpow_le_rpow hBr_pos.le hBr_le hθ_d_pos.le
            _ = (3 + (2 : ℝ) ^ d) ^ θ_d * ((L : ℝ) ^ (-η)) ^ θ_d :=
              Real.mul_rpow (by positivity) (by positivity)
            _ = (3 + (2 : ℝ) ^ d) ^ θ_d * (L : ℝ) ^ (-(2 * ε_d)) := by
              rw [← Real.rpow_mul hLpos.le, neg_mul, h2ε_eq]
        have hZr_rpow : (Z_r : ℝ) ^ (1 + ε_d) ≤ (L : ℝ) ^ ε_d * (Z_r : ℝ) := by
          calc
            (Z_r : ℝ) ^ (1 + ε_d) = (Z_r : ℝ) * (Z_r : ℝ) ^ ε_d := by
              rw [Real.rpow_add hZr_pos 1 ε_d, Real.rpow_one]
            _ ≤ (Z_r : ℝ) * (L : ℝ) ^ ε_d :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hZr_pos.le hZr_leLR hε_d.le) hZr_pos.le
            _ = (L : ℝ) ^ ε_d * (Z_r : ℝ) := mul_comm _ _
        have hL_comb : (L : ℝ) ^ ε_d * (L : ℝ) ^ (-(2 * ε_d)) ≤ (L : ℝ) ^ (-σ) := by
          rw [← Real.rpow_add hLpos]
          exact Real.rpow_le_rpow_of_exponent_le hLge1 (by linarith only [hσ_le_εd])
        calc
          ‖∑ m ∈ Finset.range Z_r,
              eCircle (((a * (b : ℤ) ^ r : ℤ) : ℝ) * ((b ^ T : ℕ) : ℝ) ^ m / (M : ℝ))‖
            ≤ incompleteGeomBoundConst b S d ε_d * (Z_r : ℝ) ^ (1 + ε_d) * B_r ^ θ_d := hpow_bd
          _ ≤ incompleteGeomBoundConst b S d ε_d * ((L : ℝ) ^ ε_d * (Z_r : ℝ)) *
                ((3 + (2 : ℝ) ^ d) ^ θ_d * (L : ℝ) ^ (-(2 * ε_d))) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left hZr_rpow
                  (incompleteGeomBoundConst_pos b S hS d ε_d).le)
                hBr_rpow (Real.rpow_nonneg hBr_pos.le _)
                (mul_nonneg (incompleteGeomBoundConst_pos b S hS d ε_d).le (by positivity))
          _ = C_deg d * ((L : ℝ) ^ ε_d * (L : ℝ) ^ (-(2 * ε_d))) * (Z_r : ℝ) := by
              dsimp only [C_deg, ε_d, θ_d]
              ring
          _ ≤ C_deg d * (L : ℝ) ^ (-σ) * (Z_r : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hL_comb
                  (mul_nonneg (incompleteGeomBoundConst_pos b S hS d _).le (by positivity)))
                hZr_pos.le
      calc
        ‖∑ r ∈ Finset.range T, ∑ m ∈ Finset.range ((L + T - 1 - r) / T),
            eCircle ((a : ℝ) * (b : ℝ) ^ (T * m + r) / (M : ℝ) + φ (T * m + r))‖
          ≤ ∑ r ∈ Finset.range T,
              ‖∑ m ∈ Finset.range ((L + T - 1 - r) / T),
                eCircle ((a : ℝ) * (b : ℝ) ^ (T * m + r) / (M : ℝ) + φ (T * m + r))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ r ∈ Finset.range T,
              (C_deg d * (L : ℝ) ^ (-σ)) * (((L + T - 1 - r) / T : ℕ) : ℝ) :=
            Finset.sum_le_sum hclass
        _ = (C_deg d * (L : ℝ) ^ (-σ)) *
              ∑ r ∈ Finset.range T, (((L + T - 1 - r) / T : ℕ) : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ = C_deg d * (L : ℝ) * (L : ℝ) ^ (-σ) := by
            rw [sum_range_mod_split_card (by omega : 0 < T) L]
            ring
        _ ≤ C * (L : ℝ) * (L : ℝ) ^ (-σ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCdeg_le_C hLpos.le) (by positivity)

end PiDisjunctivity.Stoneham
