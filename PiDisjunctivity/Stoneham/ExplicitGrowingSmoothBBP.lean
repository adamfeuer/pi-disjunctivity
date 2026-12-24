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
# Explicit computable infinite-prime growing-smoothness BBP normality

This module establishes unconditional base-`b` normality and disjunctivity for the
growing-smoothness BBP constant `growSmoothBBP b (explicitSmoothBound b)` using the explicit, 100%
computable infinite-prime threshold function
`explicitSmoothBound b m = max (Nat.minFac (b + 1)) (Nat.log 2 (Nat.log 2 (Nat.log 2 m)))`.

Main results:
1. `explicitSmoothBound`, `explicitSmoothBound_monotone`, `explicitSmoothBound_tendsto`, and
   `explicitSmoothBound_infinitely_many_multiples`: computability, monotonicity, divergence to `∞`,
   and infinite-prime non-vacuity for every prime coprime to `b ≥ 2`.
2. Explicit upper bounds on `basePeriod`, `leadingDenLowerFactor`, `incompleteGeomConst`, and
   lower bounds on `incompleteGeomExp` for `S(N) = coprimePrimesUpTo b (explicitSmoothBound b N)`.
3. Asymptotic domination showing both the kick-count error and the explicit multi-prime
   exponential-sum error vanish as `N → ∞`.
4. `tendsto_weyl_explicitGrowSmoothBBP`, `isNormalInBase_explicitGrowSmoothBBP`, and
   `isDisjunctive_explicitGrowSmoothBBP`: unconditional base-`b` normality and disjunctivity for
   every base `b ≥ 2`.
-/

public section

namespace PiDisjunctivity.Stoneham

open scoped Real

/-! ### Explicit computable growing smoothness threshold -/

/-- Explicit computable infinite-prime growing smoothness threshold
`y(m) = max (Nat.minFac (b + 1)) (Nat.log 2 (Nat.log 2 (Nat.log 2 m)))`. -/
@[expose] def explicitSmoothBound (b m : ℕ) : ℕ :=
  max (Nat.minFac (b + 1)) (Nat.log 2 (Nat.log 2 (Nat.log 2 m)))

/-- `explicitSmoothBound b` is monotone. -/
theorem explicitSmoothBound_monotone (b : ℕ) : Monotone (explicitSmoothBound b) := by
  intro m₁ m₂ hle
  unfold explicitSmoothBound
  exact max_le_max_left _
    (Nat.log_mono_right (Nat.log_mono_right (Nat.log_mono_right hle)))

/-- `explicitSmoothBound b` diverges to `∞`. -/
theorem explicitSmoothBound_tendsto (b : ℕ) :
    Filter.Tendsto (explicitSmoothBound b) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨2 ^ (2 ^ (2 ^ B)), fun m hm => ?_⟩
  have h1 : 2 ^ (2 ^ B) ≤ Nat.log 2 m :=
    Nat.le_log_of_pow_le (by omega) hm
  have h2 : 2 ^ B ≤ Nat.log 2 (Nat.log 2 m) :=
    Nat.le_log_of_pow_le (by omega) h1
  have h3 : B ≤ Nat.log 2 (Nat.log 2 (Nat.log 2 m)) :=
    Nat.le_log_of_pow_le (by omega) h2
  exact h3.trans (le_max_right _ _)

/-- For every `b ≥ 2` and `m : ℕ`, `smallestCoprimePrime b ≤ explicitSmoothBound b m`. -/
theorem smallestCoprimePrime_le_explicitSmoothBound (b : ℕ) (hb : 2 ≤ b) (m : ℕ) :
    smallestCoprimePrime b (by omega) ≤ explicitSmoothBound b m := by
  have hp : (Nat.minFac (b + 1)).Prime := Nat.minFac_prime (by omega)
  have hdvd : Nat.minFac (b + 1) ∣ b + 1 := Nat.minFac_dvd (b + 1)
  have hcop_succ : Nat.Coprime (b + 1) b := by
    simpa only [add_comm] using Nat.coprime_self_add_left.mpr (Nat.coprime_one_left b)
  have hcop : (Nat.minFac (b + 1)).Coprime b := hcop_succ.coprime_dvd_left hdvd
  exact (smallestCoprimePrime_le b (by omega) hp hcop).trans (le_max_left _ _)

/-- Every prime coprime to `b ≥ 2` divides infinitely many active terms of
`growSmoothBBP b (explicitSmoothBound b)`. -/
theorem explicitSmoothBound_infinitely_many_multiples (b : ℕ) (_hb : 2 ≤ b)
    (p : ℕ) (hp : p.Prime) (hcop : Nat.Coprime p b) (N : ℕ) :
    ∃ m ≥ N, IsGrowSmooth (explicitSmoothBound b) b m ∧ p ∣ m := by
  obtain ⟨M, hM⟩ := (Filter.tendsto_atTop_atTop.mp (explicitSmoothBound_tendsto b)) p
  let e : ℕ := max N M + 1
  refine ⟨p ^ e, ?_, ?_, dvd_pow_self p (by omega)⟩
  · have hlt : e < p ^ e := Nat.lt_pow_self hp.one_lt
    omega
  · refine ⟨Nat.one_le_pow _ _ hp.pos, hcop.pow_left e, fun q hq hqdvd => ?_⟩
    have hqp : q = p := ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqdvd)).symm
    have hlt : e < p ^ e := Nat.lt_pow_self hp.one_lt
    rw [hqp]
    exact hM (p ^ e) (by omega)

/-! ### Explicit bounds on `basePeriod`, `leadingDenLowerFactor`, and exponential-sum constants -/

private lemma card_coprimePrimesUpTo_le (b y : ℕ) :
    (coprimePrimesUpTo b y).card ≤ y := by
  have hsub : coprimePrimesUpTo b y ⊆ Finset.Icc 2 y := by
    intro p hp
    have hp' := mem_coprimePrimesUpTo.mp hp
    exact Finset.mem_Icc.mpr ⟨hp'.2.1.two_le, hp'.1⟩
  have hcard : (Finset.Icc 2 y).card ≤ y := by
    rw [Nat.card_Icc]
    omega
  exact (Finset.card_le_card hsub).trans hcard

private lemma primeBasePeriod_le_self (b p : ℕ) (hp : p.Prime) (hcop : p.Coprime b) :
    primeBasePeriod b p ≤ p := by
  unfold primeBasePeriod
  split_ifs with hp2
  · subst hp2
    exact le_rfl
  · have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime b p).mpr hcop.symm
    rw [← hu, orderOf_units]
    have hord_dvd : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
    have hcard_pos : 0 < Fintype.card (ZMod p)ˣ := Fintype.card_pos
    have hcard_le : Fintype.card (ZMod p)ˣ ≤ p := by
      calc
        Fintype.card (ZMod p)ˣ ≤ Fintype.card (ZMod p) :=
          Fintype.card_le_of_injective Units.val (fun _ _ => Units.ext)
        _ = p := ZMod.card p
    exact (Nat.le_of_dvd hcard_pos hord_dvd).trans hcard_le

private lemma finset_lcm_dvd_prod {ι : Type*} (S : Finset ι) (f : ι → ℕ) :
    S.lcm f ∣ ∏ i ∈ S, f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.lcm_insert, Finset.prod_insert ha]
    exact lcm_dvd (dvd_mul_right _ _) (dvd_trans ih (dvd_mul_left _ _))

private lemma basePeriod_coprimePrimesUpTo_le (b y : ℕ) (hy : 1 ≤ y) :
    basePeriod b (coprimePrimesUpTo b y) ≤ y ^ y := by
  set S : Finset ℕ := coprimePrimesUpTo b y
  have hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b := coprimePrimesUpTo_props b y
  have hprod_pos : 0 < ∏ p ∈ S, primeBasePeriod b p :=
    Finset.prod_pos fun p hp => primeBasePeriod_pos b p (hS p hp).1 (hS p hp).2
  have hdvd : basePeriod b S ∣ ∏ p ∈ S, primeBasePeriod b p :=
    finset_lcm_dvd_prod S (primeBasePeriod b)
  calc
    basePeriod b S ≤ ∏ p ∈ S, primeBasePeriod b p := Nat.le_of_dvd hprod_pos hdvd
    _ ≤ ∏ _p ∈ S, y := by
        refine Finset.prod_le_prod fun p hp => ?_
        exact (primeBasePeriod_le_self b p (hS p hp).1 (hS p hp).2).trans
          (mem_coprimePrimesUpTo.mp hp).1
    _ = y ^ S.card := Finset.prod_const y
    _ ≤ y ^ y := Nat.pow_le_pow_right hy (card_coprimePrimesUpTo_le b y)

private lemma leadingDenLowerFactor_coprimePrimesUpTo_le (b : ℕ) (hb : 2 ≤ b) (y d : ℕ)
    (hy : 1 ≤ y) :
    leadingDenLowerFactor b (coprimePrimesUpTo b y) d ≤
      (b ^ basePeriod b (coprimePrimesUpTo b y) * y ^ d) ^ y := by
  set S : Finset ℕ := coprimePrimesUpTo b y
  set t₀ : ℕ := basePeriod b S
  have hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b := coprimePrimesUpTo_props b y
  have ht0_pos : 0 < t₀ := basePeriod_pos b S hS
  have hbt0_gt1 : 1 < b ^ t₀ := one_lt_pow₀ (by omega : 1 < b) ht0_pos.ne'
  have hbt0_sub_pos : 0 < b ^ t₀ - 1 := by omega
  have hbase_ge1 : 1 ≤ b ^ t₀ * y ^ d :=
    Nat.mul_pos (by omega) (Nat.one_le_pow d y hy)
  calc
    leadingDenLowerFactor b S d
      = ∏ p ∈ S, p ^ max (multiplicity p (b ^ t₀ - 1)) d := rfl
    _ ≤ ∏ _p ∈ S, (b ^ t₀ * y ^ d) := by
        refine Finset.prod_le_prod fun p hp => ?_
        have hp_le : p ≤ y := (mem_coprimePrimesUpTo.mp hp).1
        have hmult_le : p ^ multiplicity p (b ^ t₀ - 1) ≤ b ^ t₀ := by
          have hdvd : p ^ multiplicity p (b ^ t₀ - 1) ∣ b ^ t₀ - 1 := pow_multiplicity_dvd _ _
          exact (Nat.le_of_dvd hbt0_sub_pos hdvd).trans (Nat.sub_le _ 1)
        have hpd_le : p ^ d ≤ y ^ d := Nat.pow_le_pow_left hp_le d
        rcases le_total (multiplicity p (b ^ t₀ - 1)) d with hle | hle
        · rw [max_eq_right hle]
          calc
            p ^ d ≤ y ^ d := hpd_le
            _ ≤ b ^ t₀ * y ^ d := Nat.le_mul_of_pos_left _ (by omega)
        · rw [max_eq_left hle]
          calc
            p ^ multiplicity p (b ^ t₀ - 1) ≤ b ^ t₀ := hmult_le
            _ ≤ b ^ t₀ * y ^ d := Nat.le_mul_of_pos_right _ (Nat.one_le_pow d y hy)
    _ = (b ^ t₀ * y ^ d) ^ S.card := Finset.prod_const _
    _ ≤ (b ^ t₀ * y ^ d) ^ y := Nat.pow_le_pow_right hbase_ge1 (card_coprimePrimesUpTo_le b y)

private lemma max_den_period_le_exp_exp (b : ℕ) (hb : 2 ≤ b) (y d : ℕ)
    (hy : 2 ≤ y) (hd : d ≤ 2 * y + 1) :
    max (leadingDenLowerFactor b (coprimePrimesUpTo b y) d : ℝ)
        ((2 * (basePeriod b (coprimePrimesUpTo b y) : ℝ)) ^ d) ≤
      Real.exp (Real.exp ((b : ℝ) + 2 * (y : ℝ) ^ 2 + 6)) := by
  set S : Finset ℕ := coprimePrimesUpTo b y
  set t₀ : ℕ := basePeriod b S
  have hy_ge1 : 1 ≤ y := by omega
  have hyR_ge2 : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hbR_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hdR_le : (d : ℝ) ≤ 2 * (y : ℝ) + 1 := by exact_mod_cast hd
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have ht0_le_exp : (t₀ : ℝ) ≤ Real.exp ((y : ℝ) ^ 2) := by
    have h1 : (t₀ : ℝ) ≤ (y : ℝ) ^ y := by
      exact_mod_cast basePeriod_coprimePrimesUpTo_le b y hy_ge1
    have hy_exp : (y : ℝ) ≤ Real.exp (y : ℝ) := by linarith [Real.add_one_le_exp (y : ℝ)]
    calc
      (t₀ : ℝ) ≤ (y : ℝ) ^ y := h1
      _ ≤ (Real.exp (y : ℝ)) ^ y := pow_le_pow_left₀ (by linarith) hy_exp y
      _ = Real.exp ((y : ℝ) * (y : ℝ)) := (Real.exp_natCast_mul y (y : ℝ)).symm
      _ = Real.exp ((y : ℝ) ^ 2) := by ring_nf
  apply max_le
  · have hD_nat : (leadingDenLowerFactor b S d : ℝ) ≤
        ((b : ℝ) ^ t₀ * (y : ℝ) ^ d) ^ y := by
      exact_mod_cast leadingDenLowerFactor_coprimePrimesUpTo_le b hb y d hy_ge1
    have hbt0_le : (b : ℝ) ^ t₀ ≤ Real.exp ((b : ℝ) * Real.exp ((y : ℝ) ^ 2)) := by
      have hb_exp : (b : ℝ) ≤ Real.exp (b : ℝ) := by linarith [Real.add_one_le_exp (b : ℝ)]
      calc
        (b : ℝ) ^ t₀ ≤ (Real.exp (b : ℝ)) ^ t₀ := pow_le_pow_left₀ hbR_nn hb_exp t₀
        _ = Real.exp ((t₀ : ℝ) * (b : ℝ)) := (Real.exp_natCast_mul t₀ (b : ℝ)).symm
        _ ≤ Real.exp ((b : ℝ) * Real.exp ((y : ℝ) ^ 2)) := by
            apply Real.exp_le_exp.mpr
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left ht0_le_exp hbR_nn
    have hyd_le : (y : ℝ) ^ d ≤ Real.exp ((d : ℝ) * (y : ℝ)) := by
      have hy_exp : (y : ℝ) ≤ Real.exp (y : ℝ) := by linarith [Real.add_one_le_exp (y : ℝ)]
      calc
        (y : ℝ) ^ d ≤ (Real.exp (y : ℝ)) ^ d := pow_le_pow_left₀ (by linarith) hy_exp d
        _ = Real.exp ((d : ℝ) * (y : ℝ)) := (Real.exp_natCast_mul d (y : ℝ)).symm
    have hprod_le : (b : ℝ) ^ t₀ * (y : ℝ) ^ d ≤
        Real.exp ((b : ℝ) * Real.exp ((y : ℝ) ^ 2) + (d : ℝ) * (y : ℝ)) := by
      rw [Real.exp_add]
      exact mul_le_mul hbt0_le hyd_le (by positivity) (Real.exp_pos _).le
    have hpow_le : ((b : ℝ) ^ t₀ * (y : ℝ) ^ d) ^ y ≤
        Real.exp ((y : ℝ) * ((b : ℝ) * Real.exp ((y : ℝ) ^ 2) + (d : ℝ) * (y : ℝ))) := by
      calc
        ((b : ℝ) ^ t₀ * (y : ℝ) ^ d) ^ y
          ≤ (Real.exp ((b : ℝ) * Real.exp ((y : ℝ) ^ 2) + (d : ℝ) * (y : ℝ))) ^ y :=
            pow_le_pow_left₀ (by positivity) hprod_le y
        _ = Real.exp ((y : ℝ) * ((b : ℝ) * Real.exp ((y : ℝ) ^ 2) + (d : ℝ) * (y : ℝ))) :=
            (Real.exp_natCast_mul y _).symm
    have hexp_le : (y : ℝ) * ((b : ℝ) * Real.exp ((y : ℝ) ^ 2) + (d : ℝ) * (y : ℝ)) ≤
        Real.exp ((b : ℝ) + 2 * (y : ℝ) ^ 2 + 6) := by
      have hy_exp : (y : ℝ) ≤ Real.exp (y : ℝ) := by linarith [Real.add_one_le_exp (y : ℝ)]
      have hb_exp : (b : ℝ) ≤ Real.exp (b : ℝ) := by linarith [Real.add_one_le_exp (b : ℝ)]
      have hd_exp : (d : ℝ) ≤ Real.exp (2 * (y : ℝ) + 1) :=
        hdR_le.trans (by linarith [Real.add_one_le_exp (2 * (y : ℝ) + 1)])
      have ht1 : (y : ℝ) * ((b : ℝ) * Real.exp ((y : ℝ) ^ 2)) ≤
          Real.exp ((b : ℝ) + 2 * (y : ℝ) ^ 2 + 4) := by
        calc
          (y : ℝ) * ((b : ℝ) * Real.exp ((y : ℝ) ^ 2))
            ≤ Real.exp (y : ℝ) * (Real.exp (b : ℝ) * Real.exp ((y : ℝ) ^ 2)) :=
              mul_le_mul hy_exp
                (mul_le_mul_of_nonneg_right hb_exp (Real.exp_pos _).le)
                (by positivity) (Real.exp_pos _).le
          _ = Real.exp ((y : ℝ) + (b : ℝ) + (y : ℝ) ^ 2) := by
              rw [← Real.exp_add, ← Real.exp_add, add_assoc]
          _ ≤ Real.exp ((b : ℝ) + 2 * (y : ℝ) ^ 2 + 4) := by
              apply Real.exp_le_exp.mpr
              nlinarith
      have ht2 : (y : ℝ) * ((d : ℝ) * (y : ℝ)) ≤
          Real.exp ((b : ℝ) + 2 * (y : ℝ) ^ 2 + 4) := by
        calc
          (y : ℝ) * ((d : ℝ) * (y : ℝ))
            ≤ Real.exp (y : ℝ) * (Real.exp (2 * (y : ℝ) + 1) * Real.exp (y : ℝ)) :=
              mul_le_mul hy_exp
                (mul_le_mul hd_exp hy_exp (by linarith) (Real.exp_pos _).le)
                (by positivity) (Real.exp_pos _).le
          _ = Real.exp (4 * (y : ℝ) + 1) := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 1
              ring
          _ ≤ Real.exp ((b : ℝ) + 2 * (y : ℝ) ^ 2 + 4) := by
              apply Real.exp_le_exp.mpr
              have hsq : 0 ≤ 2 * ((y : ℝ) - 1) ^ 2 := by positivity
              nlinarith
      calc
        (y : ℝ) * ((b : ℝ) * Real.exp ((y : ℝ) ^ 2) + (d : ℝ) * (y : ℝ))
          = (y : ℝ) * ((b : ℝ) * Real.exp ((y : ℝ) ^ 2)) + (y : ℝ) * ((d : ℝ) * (y : ℝ)) := by
            ring
        _ ≤ 2 * Real.exp ((b : ℝ) + 2 * (y : ℝ) ^ 2 + 4) := by linarith
        _ ≤ Real.exp 1 * Real.exp ((b : ℝ) + 2 * (y : ℝ) ^ 2 + 4) :=
            mul_le_mul_of_nonneg_right h2_le_e (Real.exp_pos _).le
        _ = Real.exp ((b : ℝ) + 2 * (y : ℝ) ^ 2 + 5) := by
            rw [← Real.exp_add]
            congr 1
            ring
        _ ≤ Real.exp ((b : ℝ) + 2 * (y : ℝ) ^ 2 + 6) :=
            Real.exp_le_exp.mpr (by linarith)
    exact (hD_nat.trans hpow_le).trans (Real.exp_le_exp.mpr hexp_le)
  · have h2t0_le : 2 * (t₀ : ℝ) ≤ Real.exp (1 + (y : ℝ) ^ 2) := by
      rw [Real.exp_add]
      exact mul_le_mul h2_le_e ht0_le_exp (Nat.cast_nonneg _) (Real.exp_pos _).le
    have hpow_le : (2 * (t₀ : ℝ)) ^ d ≤ Real.exp ((d : ℝ) * (1 + (y : ℝ) ^ 2)) := by
      calc
        (2 * (t₀ : ℝ)) ^ d ≤ (Real.exp (1 + (y : ℝ) ^ 2)) ^ d :=
          pow_le_pow_left₀ (by positivity) h2t0_le d
        _ = Real.exp ((d : ℝ) * (1 + (y : ℝ) ^ 2)) := (Real.exp_natCast_mul d _).symm
    have hexp_le : (d : ℝ) * (1 + (y : ℝ) ^ 2) ≤
        Real.exp ((b : ℝ) + 2 * (y : ℝ) ^ 2 + 6) := by
      have hd_exp : (d : ℝ) ≤ Real.exp (2 * (y : ℝ) + 1) :=
        hdR_le.trans (by linarith [Real.add_one_le_exp (2 * (y : ℝ) + 1)])
      have hy2_exp : 1 + (y : ℝ) ^ 2 ≤ Real.exp (1 + (y : ℝ) ^ 2) := by
        linarith [Real.add_one_le_exp (1 + (y : ℝ) ^ 2)]
      calc
        (d : ℝ) * (1 + (y : ℝ) ^ 2)
          ≤ Real.exp (2 * (y : ℝ) + 1) * Real.exp (1 + (y : ℝ) ^ 2) :=
            mul_le_mul hd_exp hy2_exp (by positivity) (Real.exp_pos _).le
        _ = Real.exp (2 * (y : ℝ) + (y : ℝ) ^ 2 + 2) := by
            rw [← Real.exp_add]
            congr 1
            ring
        _ ≤ Real.exp ((b : ℝ) + 2 * (y : ℝ) ^ 2 + 6) := by
            apply Real.exp_le_exp.mpr
            nlinarith
    exact hpow_le.trans (Real.exp_le_exp.mpr hexp_le)

private lemma incompleteGeomDegree_inv_two_mul {s : ℕ} (hs : 1 ≤ s) :
    incompleteGeomDegree ((1 : ℝ) / (2 * (s : ℝ))) = 2 * s + 1 := by
  unfold incompleteGeomDegree
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hδ_le1 : (1 : ℝ) / (2 * (s : ℝ)) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  rw [min_eq_left hδ_le1]
  have hinv : (1 : ℝ) / ((1 : ℝ) / (2 * (s : ℝ))) = ((2 * s : ℕ) : ℝ) := by
    push_cast
    field_simp [show (s : ℝ) ≠ 0 by linarith]
  rw [hinv, Nat.floor_natCast]
  omega

private lemma incompleteGeomRawExp_inv_two_mul {s : ℕ} (hs : 1 ≤ s) :
    incompleteGeomRawExp ((1 : ℝ) / (2 * (s : ℝ))) =
      1 / (4 * (s : ℝ) * ((s : ℝ) + 1) * (4 : ℝ) ^ s) := by
  unfold incompleteGeomRawExp
  dsimp only
  rw [incompleteGeomDegree_inv_two_mul hs]
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs_ne : (s : ℝ) ≠ 0 := by linarith
  have hs1_ne : (s : ℝ) + 1 ≠ 0 := by linarith
  have hδ_le1 : (1 : ℝ) / (2 * (s : ℝ)) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  rw [min_eq_left hδ_le1]
  have hterm1 : (1 : ℝ) / (((2 * s + 1 : ℕ) : ℝ) + 1) = 1 / (2 * ((s : ℝ) + 1)) := by
    push_cast
    ring_nf
  have hterm2 : (1 : ℝ) / (2 * (s : ℝ)) - (1 : ℝ) / (((2 * s + 1 : ℕ) : ℝ) + 1) =
      1 / (2 * (s : ℝ) * ((s : ℝ) + 1)) := by
    rw [hterm1]
    field_simp [hs_ne, hs1_ne]
    ring
  have hterm3 : ((2 * s + 1 : ℕ) : ℝ) * ((1 : ℝ) / (2 * (s : ℝ))) - 1 = 1 / (2 * (s : ℝ)) := by
    push_cast
    field_simp [hs_ne]
    ring
  have hmin1 : min (1 / (2 * (s : ℝ) * ((s : ℝ) + 1))) (1 / (2 * (s : ℝ))) =
      1 / (2 * (s : ℝ) * ((s : ℝ) + 1)) := by
    apply min_eq_left
    exact one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have hmin2 : min (1 / (2 * ((s : ℝ) + 1))) (1 / (2 * (s : ℝ) * ((s : ℝ) + 1))) =
      1 / (2 * (s : ℝ) * ((s : ℝ) + 1)) := by
    apply min_eq_right
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hpow4 : (2 : ℝ) ^ (2 * s + 1 - 1) = (4 : ℝ) ^ s := by
    rw [Nat.add_sub_cancel, pow_mul]
    norm_num
  rw [hterm2, hterm1, hterm3, hmin1, hmin2, hpow4]
  field_simp
  ring

private lemma incompleteGeomExp_inv_two_mul {s : ℕ} (hs : 1 ≤ s) :
    incompleteGeomExp ((1 : ℝ) / (2 * (s : ℝ))) =
      1 / (4 * (s : ℝ) * ((s : ℝ) + 1) * (4 : ℝ) ^ s) := by
  unfold incompleteGeomExp
  rw [incompleteGeomRawExp_inv_two_mul hs]
  apply min_eq_left
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h4s : (4 : ℝ) ≤ (4 : ℝ) ^ s := by
    conv_lhs => rw [← pow_one (4 : ℝ)]
    exact pow_le_pow_right₀ (by norm_num) hs
  have hpoly : (8 : ℝ) ≤ 4 * (s : ℝ) * ((s : ℝ) + 1) := by nlinarith
  have hden : (8 : ℝ) ≤ 4 * (s : ℝ) * ((s : ℝ) + 1) * (4 : ℝ) ^ s := by nlinarith
  exact one_div_le_one_div_of_le (by norm_num) hden

private lemma exp_le_incompleteGeomExp_inv_two_mul {s y : ℕ} (hs : 1 ≤ s) (hsy : s ≤ y) :
    Real.exp (-(3 + 4 * (y : ℝ))) ≤ incompleteGeomExp ((1 : ℝ) / (2 * (s : ℝ))) := by
  rw [incompleteGeomExp_inv_two_mul hs, Real.exp_neg, ← one_div]
  have hsR_le : (s : ℝ) ≤ (y : ℝ) := by exact_mod_cast hsy
  have hyR_ge1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show 1 ≤ y by omega)
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h8_le : (8 : ℝ) ≤ Real.exp 3 := by
    have h := pow_le_pow_left₀ (by norm_num) h2_le_e 3
    rw [← Real.exp_natCast_mul] at h
    norm_num at h
    exact h
  have hy2_le : (y : ℝ) ^ 2 ≤ Real.exp (2 * (y : ℝ)) := by
    have hy_exp : (y : ℝ) ≤ Real.exp (y : ℝ) := by linarith [Real.add_one_le_exp (y : ℝ)]
    have h := pow_le_pow_left₀ (by linarith) hy_exp 2
    rw [← Real.exp_natCast_mul] at h
    simpa only [Nat.cast_ofNat] using h
  have h4s_le : (4 : ℝ) ^ s ≤ Real.exp (2 * (y : ℝ)) := by
    have h4e : (4 : ℝ) ≤ Real.exp 2 := by
      have h := pow_le_pow_left₀ (by norm_num) h2_le_e 2
      rw [← Real.exp_natCast_mul] at h
      norm_num at h
      exact h
    calc
      (4 : ℝ) ^ s ≤ (4 : ℝ) ^ y := pow_le_pow_right₀ (by norm_num) hsy
      _ ≤ (Real.exp 2) ^ y := pow_le_pow_left₀ (by norm_num) h4e y
      _ = Real.exp ((y : ℝ) * 2) := (Real.exp_natCast_mul y 2).symm
      _ = Real.exp (2 * (y : ℝ)) := by ring_nf
  have hden_le : 4 * (s : ℝ) * ((s : ℝ) + 1) * (4 : ℝ) ^ s ≤ Real.exp (3 + 4 * (y : ℝ)) := by
    have hpoly : 4 * (s : ℝ) * ((s : ℝ) + 1) ≤ 8 * (y : ℝ) ^ 2 := by nlinarith
    calc
      4 * (s : ℝ) * ((s : ℝ) + 1) * (4 : ℝ) ^ s
        ≤ 8 * (y : ℝ) ^ 2 * (4 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ ≤ Real.exp 3 * Real.exp (2 * (y : ℝ)) * Real.exp (2 * (y : ℝ)) :=
          mul_le_mul (mul_le_mul h8_le hy2_le (by positivity) (Real.exp_pos _).le)
            h4s_le (by positivity) (by positivity)
      _ = Real.exp (3 + 4 * (y : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
  exact one_div_le_one_div_of_le (by positivity) hden_le

private lemma incompleteGeomConst_coprimePrimesUpTo_le (b : ℕ) (hb : 2 ≤ b) (y : ℕ)
    (hy : 2 ≤ y) (hS_ne : (coprimePrimesUpTo b y).Nonempty) :
    let S : Finset ℕ := coprimePrimesUpTo b y
    let δ : ℝ := (1 : ℝ) / (2 * (S.card : ℝ))
    incompleteGeomConst b S δ ≤
      Real.exp (Real.exp ((b : ℝ) + 450 * (y : ℝ) ^ 4 + 313)) := by
  intro S δ
  set s : ℕ := S.card
  have hs : 1 ≤ s := Finset.card_pos.mpr hS_ne
  have hsy : s ≤ y := card_coprimePrimesUpTo_le b y
  have hsR_le : (s : ℝ) ≤ (y : ℝ) := by exact_mod_cast hsy
  have hyR_ge2 : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hbR_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hδ : 0 < δ := by positivity
  have hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b := coprimePrimesUpTo_props b y
  have hconst_le := incompleteGeomConst_le b S hS hδ
  dsimp only at hconst_le
  have hd_eq : incompleteGeomDegree δ = 2 * s + 1 := incompleteGeomDegree_inv_two_mul hs
  have hσ₁_eq : incompleteGeomRawExp δ = 1 / (4 * (s : ℝ) * ((s : ℝ) + 1) * (4 : ℝ) ^ s) :=
    incompleteGeomRawExp_inv_two_mul hs
  set M_y : ℝ := (b : ℝ) + 450 * (y : ℝ) ^ 4 + 310
  have hMy_nn : 0 ≤ M_y := by positivity
  have hy2_ge4 : (4 : ℝ) ≤ (y : ℝ) ^ 2 := by nlinarith
  have hy4_ge : (y : ℝ) ^ 2 ≤ (y : ℝ) ^ 4 := by
    have hsq : (y : ℝ) ^ 4 = ((y : ℝ) ^ 2) ^ 2 := by ring
    nlinarith
  have hK_d : max (leadingDenLowerFactor b S (incompleteGeomDegree δ) : ℝ)
      ((2 * (basePeriod b S : ℝ)) ^ incompleteGeomDegree δ) ≤ Real.exp (Real.exp M_y) := by
    have h1 := max_den_period_le_exp_exp b hb y (incompleteGeomDegree δ) hy (by omega)
    have h2 : (b : ℝ) + 2 * (y : ℝ) ^ 2 + 6 ≤ M_y := by
      dsimp only [M_y]
      nlinarith
    exact h1.trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr h2))
  have hK_2 : max (leadingDenLowerFactor b S 2 : ℝ) ((2 * (basePeriod b S : ℝ)) ^ 2) ≤
      Real.exp (Real.exp M_y) := by
    have h1 := max_den_period_le_exp_exp b hb y 2 hy (by omega)
    have h2 : (b : ℝ) + 2 * (y : ℝ) ^ 2 + 6 ≤ M_y := by
      dsimp only [M_y]
      nlinarith
    exact h1.trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr h2))
  have hW_d : weylConst (incompleteGeomDegree δ) (incompleteGeomRawExp δ) ≤
      Real.exp (Real.exp M_y) := by
    have h1 := weylConst_le_exp_exp (incompleteGeomDegree δ) (two_le_incompleteGeomDegree δ)
      (incompleteGeomRawExp_pos hδ)
    have hprod_eq : (2 : ℝ) ^ (incompleteGeomDegree δ - 1) * incompleteGeomRawExp δ =
        1 / (4 * (s : ℝ) * ((s : ℝ) + 1)) := by
      rw [hd_eq, hσ₁_eq, Nat.add_sub_cancel, pow_mul]
      have h4s_ne : (4 : ℝ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
      have h22 : ((2 : ℝ) ^ 2) ^ s = (4 : ℝ) ^ s := by norm_num
      rw [h22]
      field_simp [h4s_ne]
    have harg : (incompleteGeomDegree δ : ℝ) + 8 +
        6 * (incompleteGeomDegree δ : ℝ) ^ 2 /
          ((2 : ℝ) ^ (incompleteGeomDegree δ - 1) * incompleteGeomRawExp δ) ≤ M_y := by
      rw [hprod_eq, hd_eq]
      have hdiv_eq : 6 * (((2 * s + 1 : ℕ) : ℝ) ^ 2) / (1 / (4 * (s : ℝ) * ((s : ℝ) + 1))) =
          24 * (2 * (s : ℝ) + 1) ^ 2 * (s : ℝ) * ((s : ℝ) + 1) := by
        push_cast
        field_simp
        ring
      rw [hdiv_eq]
      have h1_le : 2 * (s : ℝ) + 1 ≤ 3 * (y : ℝ) := by linarith
      have h2_le : (s : ℝ) + 1 ≤ 2 * (y : ℝ) := by linarith
      have hpow_le : 24 * (2 * (s : ℝ) + 1) ^ 2 * (s : ℝ) * ((s : ℝ) + 1) ≤
          432 * (y : ℝ) ^ 4 := by
        have hsq : (2 * (s : ℝ) + 1) ^ 2 ≤ (3 * (y : ℝ)) ^ 2 := by nlinarith
        have hmul1 : (s : ℝ) * ((s : ℝ) + 1) ≤ (y : ℝ) * (2 * (y : ℝ)) := by nlinarith
        nlinarith
      push_cast
      dsimp only [M_y]
      nlinarith
    exact h1.trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr harg))
  have hW_2 : weylConst 2 ((1 : ℝ) / 24) ≤ Real.exp (Real.exp M_y) := by
    have h1 := weylConst_le_exp_exp 2 le_rfl (by norm_num : (0 : ℝ) < (1 : ℝ) / 24)
    have h2 : ((2 : ℕ) : ℝ) + 8 + 6 * ((2 : ℕ) : ℝ) ^ 2 /
        ((2 : ℝ) ^ (2 - 1) * ((1 : ℝ) / 24)) ≤ M_y := by
      norm_num
      dsimp only [M_y]
      nlinarith
    exact h1.trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr h2))
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h6_le_e3 : (6 : ℝ) ≤ Real.exp 3 := by
    have h3 : (8 : ℝ) ≤ Real.exp 3 := by
      have := pow_le_pow_left₀ (by norm_num) h2_le_e 3
      rw [← Real.exp_natCast_mul] at this
      norm_num at this
      exact this
    linarith
  have hsum_le :
      weylConst (incompleteGeomDegree δ) (incompleteGeomRawExp δ) *
          max (leadingDenLowerFactor b S (incompleteGeomDegree δ) : ℝ)
            ((2 * (basePeriod b S : ℝ)) ^ incompleteGeomDegree δ) +
        weylConst 2 ((1 : ℝ) / 24) *
          max (leadingDenLowerFactor b S 2 : ℝ) ((2 * (basePeriod b S : ℝ)) ^ 2) ≤
        2 * Real.exp (2 * Real.exp M_y) := by
    have ht1 : weylConst (incompleteGeomDegree δ) (incompleteGeomRawExp δ) *
        max (leadingDenLowerFactor b S (incompleteGeomDegree δ) : ℝ)
          ((2 * (basePeriod b S : ℝ)) ^ incompleteGeomDegree δ) ≤
        Real.exp (2 * Real.exp M_y) := by
      calc
        _ ≤ Real.exp (Real.exp M_y) * Real.exp (Real.exp M_y) :=
            mul_le_mul hW_d hK_d (le_trans (Nat.cast_nonneg _) (le_max_left _ _))
              (Real.exp_pos _).le
        _ = Real.exp (2 * Real.exp M_y) := by rw [← Real.exp_add]; congr 1; ring
    have ht2 : weylConst 2 ((1 : ℝ) / 24) *
        max (leadingDenLowerFactor b S 2 : ℝ) ((2 * (basePeriod b S : ℝ)) ^ 2) ≤
        Real.exp (2 * Real.exp M_y) := by
      calc
        _ ≤ Real.exp (Real.exp M_y) * Real.exp (Real.exp M_y) :=
            mul_le_mul hW_2 hK_2 (le_trans (Nat.cast_nonneg _) (le_max_left _ _))
              (Real.exp_pos _).le
        _ = Real.exp (2 * Real.exp M_y) := by rw [← Real.exp_add]; congr 1; ring
    linarith
  have h1_le_expM : (1 : ℝ) ≤ Real.exp M_y := Real.one_le_exp hMy_nn
  calc
    incompleteGeomConst b S δ
      ≤ 3 * (2 * Real.exp (2 * Real.exp M_y)) :=
        hconst_le.trans (mul_le_mul_of_nonneg_left hsum_le (by norm_num))
    _ = 6 * Real.exp (2 * Real.exp M_y) := by ring
    _ ≤ Real.exp 3 * Real.exp (2 * Real.exp M_y) :=
        mul_le_mul_of_nonneg_right h6_le_e3 (Real.exp_pos _).le
    _ = Real.exp (3 + 2 * Real.exp M_y) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (5 * Real.exp M_y) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ Real.exp (Real.exp 3 * Real.exp M_y) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    _ = Real.exp (Real.exp (M_y + 3)) := by rw [← Real.exp_add, add_comm]
    _ = Real.exp (Real.exp ((b : ℝ) + 450 * (y : ℝ) ^ 4 + 313)) := by
        dsimp only [M_y]
        ring_nf

/-! ### Asymptotic domination of kick-count and exponential-sum errors -/

private lemma log_two_ge_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
    have := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) hpos).mp h1
    linarith
  have h3 := Real.log_le_log (Real.exp_pos _) h2
  rwa [Real.log_exp] at h3

private lemma log_le_four_rpow_quarter {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 4 * u ^ ((1 : ℝ) / 4) := by
  have h1 : Real.log (u ^ ((1 : ℝ) / 4)) ≤ u ^ ((1 : ℝ) / 4) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu _)
  rw [Real.log_rpow hu] at h1
  linarith

private lemma explicitSmoothBound_eventually_eq_log3 (b : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      explicitSmoothBound b N = Nat.log 2 (Nat.log 2 (Nat.log 2 N)) ∧
        2 ≤ explicitSmoothBound b N := by
  let B : ℕ := max (Nat.minFac (b + 1)) 2
  filter_upwards [Filter.eventually_ge_atTop (2 ^ (2 ^ (2 ^ B)))] with N hN
  have h1 : 2 ^ (2 ^ B) ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by omega) hN
  have h2 : 2 ^ B ≤ Nat.log 2 (Nat.log 2 N) := Nat.le_log_of_pow_le (by omega) h1
  have h3 : B ≤ Nat.log 2 (Nat.log 2 (Nat.log 2 N)) := Nat.le_log_of_pow_le (by omega) h2
  have hmin : Nat.minFac (b + 1) ≤ Nat.log 2 (Nat.log 2 (Nat.log 2 N)) :=
    (le_max_left _ _).trans h3
  have hge2 : 2 ≤ Nat.log 2 (Nat.log 2 (Nat.log 2 N)) := (le_max_right _ _).trans h3
  have heq : explicitSmoothBound b N = Nat.log 2 (Nat.log 2 (Nat.log 2 N)) :=
    max_eq_right hmin
  exact ⟨heq, heq ▸ hge2⟩

private lemma pow_tower_le_of_eq_log3 {N y : ℕ}
    (hy : y = Nat.log 2 (Nat.log 2 (Nat.log 2 N))) (hy2 : 2 ≤ y) :
    2 ^ (2 ^ y) ≤ Nat.log 2 N ∧ 2 ^ (2 ^ (2 ^ y)) ≤ N := by
  set L₁ : ℕ := Nat.log 2 N
  set L₂ : ℕ := Nat.log 2 L₁
  have hL₂_ne : L₂ ≠ 0 := by
    intro h0
    rw [h0] at hy
    simp at hy
    omega
  have h1 : 2 ^ y ≤ L₂ := by
    rw [hy]
    exact Nat.pow_log_le_self 2 hL₂_ne
  have hL₁_ne : L₁ ≠ 0 := by
    intro h0
    have : L₂ = 0 := by simp [L₂, h0]
    exact hL₂_ne this
  have h2 : 2 ^ (2 ^ y) ≤ L₁ :=
    (Nat.pow_le_pow_right (by omega) h1).trans (Nat.pow_log_le_self 2 hL₁_ne)
  have hN_ne : N ≠ 0 := by
    intro h0
    have : L₁ = 0 := by simp [L₁, h0]
    exact hL₁_ne this
  have h3 : 2 ^ (2 ^ (2 ^ y)) ≤ N :=
    (Nat.pow_le_pow_right (by omega) h2).trans (Nat.pow_log_le_self 2 hN_ne)
  exact ⟨h2, h3⟩

private lemma tendsto_explicit_expSum_error (b : ℕ) (hb : 2 ≤ b) :
    Filter.Tendsto
      (fun N : ℕ =>
        let S := coprimePrimesUpTo b (explicitSmoothBound b N)
        let δ := (1 : ℝ) / (2 * (S.card : ℝ))
        incompleteGeomConst b S δ * (N : ℝ) ^ (-(incompleteGeomExp δ / 2)))
      Filter.atTop (nhds 0) := by
  have hzero : Filter.Tendsto (fun N : ℕ => Real.exp (-(explicitSmoothBound b N : ℝ)))
      Filter.atTop (nhds 0) := by
    have hneg : Filter.Tendsto (fun N : ℕ => -(explicitSmoothBound b N : ℝ))
        Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.comp (explicitSmoothBound_tendsto b))
    exact Real.tendsto_exp_atBot.comp hneg
  have hpoly_div_pow :
      Filter.Tendsto (fun y : ℕ => ((b : ℝ) + 450 * (y : ℝ) ^ 4 + 320 + 4 * (y : ℝ)) / (2 : ℝ) ^ y)
        Filter.atTop (nhds 0) := by
    have ht0 : Filter.Tendsto (fun y : ℕ => (b : ℝ) / (2 : ℝ) ^ y) Filter.atTop (nhds 0) := by
      have h := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 2)
      simpa only [pow_zero, mul_zero, mul_one_div] using h.const_mul (b : ℝ)
    have ht4 : Filter.Tendsto (fun y : ℕ => 450 * (y : ℝ) ^ 4 / (2 : ℝ) ^ y)
        Filter.atTop (nhds 0) := by
      have h := tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1 : ℝ) < 2)
      simpa only [mul_zero, mul_div_assoc] using h.const_mul (450 : ℝ)
    have ht320 : Filter.Tendsto (fun y : ℕ => (320 : ℝ) / (2 : ℝ) ^ y) Filter.atTop (nhds 0) := by
      have h := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 2)
      simpa only [pow_zero, mul_zero, mul_one_div] using h.const_mul (320 : ℝ)
    have ht1 : Filter.Tendsto (fun y : ℕ => 4 * (y : ℝ) / (2 : ℝ) ^ y) Filter.atTop (nhds 0) := by
      have h := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
      simpa only [pow_one, mul_zero, mul_div_assoc] using h.const_mul (4 : ℝ)
    have hsum := ((ht0.add ht4).add ht320).add ht1
    simp only [add_zero] at hsum
    exact hsum.congr fun y => by ring
  have hev_dom : ∀ᶠ N : ℕ in Filter.atTop,
      (b : ℝ) + 450 * (explicitSmoothBound b N : ℝ) ^ 4 + 320 + 4 * (explicitSmoothBound b N : ℝ) ≤
        (1 : ℝ) / 2 * (2 : ℝ) ^ (explicitSmoothBound b N) := by
    have hev_y := (hpoly_div_pow.comp (explicitSmoothBound_tendsto b)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hev_y] with N hlt
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (explicitSmoothBound b N) := by positivity
    have hle := (div_lt_iff₀ h2pos).mp hlt
    linarith
  refine squeeze_zero' ?_ ?_ hzero
  · filter_upwards with N
    set S := coprimePrimesUpTo b (explicitSmoothBound b N)
    set δ := (1 : ℝ) / (2 * (S.card : ℝ))
    have hCpos := incompleteGeomConst_pos b S (coprimePrimesUpTo_props b _) δ
    exact mul_nonneg hCpos.le (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  · filter_upwards [explicitSmoothBound_eventually_eq_log3 b, hev_dom] with N ⟨heq, hy2⟩ hdom
    set y : ℕ := explicitSmoothBound b N
    set S : Finset ℕ := coprimePrimesUpTo b y
    set δ : ℝ := (1 : ℝ) / (2 * (S.card : ℝ))
    have hS_ne : S.Nonempty :=
      coprimePrimesUpTo_nonempty b (by omega)
        (smallestCoprimePrime_le_explicitSmoothBound b hb N)
    have hs : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
    have hsy : S.card ≤ y := card_coprimePrimesUpTo_le b y
    have hC_le := incompleteGeomConst_coprimePrimesUpTo_le b hb y hy2 hS_ne
    have hσ_ge := exp_le_incompleteGeomExp_inv_two_mul hs hsy
    obtain ⟨_, hpowN⟩ := pow_tower_le_of_eq_log3 heq hy2
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ 2 ^ (2 ^ (2 ^ y)) := Nat.one_le_pow _ _ (by omega)
      exact_mod_cast this.trans hpowN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hlogN_ge : (1 : ℝ) / 2 * Real.exp ((1 : ℝ) / 2 * (2 : ℝ) ^ y) ≤ Real.log (N : ℝ) := by
      have hpowR : ((2 : ℝ) ^ (2 ^ (2 ^ y))) ≤ (N : ℝ) := by exact_mod_cast hpowN
      have hlog1 : ((2 ^ (2 ^ y) : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
        have h := Real.log_le_log (by positivity) hpowR
        rwa [Real.log_pow] at h
      have h2_ge : Real.exp ((1 : ℝ) / 2 * (2 : ℝ) ^ y) ≤ ((2 ^ (2 ^ y) : ℕ) : ℝ) := by
        have heq2 : ((2 ^ (2 ^ y) : ℕ) : ℝ) = Real.exp (((2 ^ y : ℕ) : ℝ) * Real.log 2) := by
          rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          push_cast
          rfl
        rw [heq2]
        apply Real.exp_le_exp.mpr
        push_cast
        have h2y_nn : (0 : ℝ) ≤ (2 : ℝ) ^ y := by positivity
        nlinarith [log_two_ge_half]
      nlinarith [log_two_ge_half, Real.exp_pos ((1 : ℝ) / 2 * (2 : ℝ) ^ y)]
    set A_y : ℝ := (b : ℝ) + 450 * (y : ℝ) ^ 4 + 313
    set B_y : ℝ := (1 : ℝ) / 2 * (2 : ℝ) ^ y - 3 - 4 * (y : ℝ)
    have hAB : A_y + 4 ≤ B_y := by
      dsimp only [A_y, B_y]
      linarith
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h8_le_e4 : (8 : ℝ) ≤ Real.exp 4 := by
      have h := pow_le_pow_left₀ (by norm_num) h2_le_e 4
      rw [← Real.exp_natCast_mul] at h
      norm_num at h
      linarith
    have hterm_ge : 2 * Real.exp A_y ≤ (incompleteGeomExp δ / 2) * Real.log (N : ℝ) := by
      calc
        2 * Real.exp A_y = (1 : ℝ) / 4 * (8 * Real.exp A_y) := by ring
        _ ≤ (1 : ℝ) / 4 * (Real.exp 4 * Real.exp A_y) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h8_le_e4 (Real.exp_pos _).le) (by norm_num)
        _ = (1 : ℝ) / 4 * Real.exp (A_y + 4) := by rw [← Real.exp_add, add_comm]
        _ ≤ (1 : ℝ) / 4 * Real.exp B_y :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hAB) (by norm_num)
        _ = (Real.exp (-(3 + 4 * (y : ℝ))) / 2) *
              ((1 : ℝ) / 2 * Real.exp ((1 : ℝ) / 2 * (2 : ℝ) ^ y)) := by
            dsimp only [B_y]
            have hexp : Real.exp (-(3 + 4 * (y : ℝ))) * Real.exp ((1 : ℝ) / 2 * (2 : ℝ) ^ y) =
                Real.exp ((1 : ℝ) / 2 * (2 : ℝ) ^ y - 3 - 4 * (y : ℝ)) := by
              rw [← Real.exp_add]
              congr 1
              ring
            linarith [hexp]
        _ ≤ (incompleteGeomExp δ / 2) * Real.log (N : ℝ) :=
            mul_le_mul (by linarith) hlogN_ge (by positivity)
              (by linarith [incompleteGeomExp_pos (by positivity : (0 : ℝ) < δ)])
    have hy_le_expA : (y : ℝ) ≤ Real.exp A_y := by
      have h1 : (y : ℝ) ≤ A_y := by
        dsimp only [A_y]
        have hyR : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy2
        have hy2_ge : (4 : ℝ) ≤ (y : ℝ) ^ 2 := by nlinarith
        have hy4_ge : (y : ℝ) ^ 2 ≤ (y : ℝ) ^ 4 := by
          have : (y : ℝ) ^ 4 = ((y : ℝ) ^ 2) ^ 2 := by ring
          nlinarith
        have hbnn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
        nlinarith
      exact h1.trans (by linarith [Real.add_one_le_exp A_y])
    have hNrpow : (N : ℝ) ^ (-(incompleteGeomExp δ / 2)) =
        Real.exp (-((incompleteGeomExp δ / 2) * Real.log (N : ℝ))) := by
      rw [Real.rpow_def_of_pos hN_pos]
      congr 1
      ring
    dsimp only
    rw [hNrpow]
    calc
      incompleteGeomConst b S δ * Real.exp (-((incompleteGeomExp δ / 2) * Real.log (N : ℝ)))
        ≤ Real.exp (Real.exp A_y) * Real.exp (-(2 * Real.exp A_y)) :=
          mul_le_mul hC_le (Real.exp_le_exp.mpr (neg_le_neg hterm_ge))
            (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-(Real.exp A_y)) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (-(y : ℝ)) := Real.exp_le_exp.mpr (neg_le_neg hy_le_expA)

private lemma tendsto_explicit_kick_error (b : ℕ) :
    Filter.Tendsto
      (fun N : ℕ =>
        2 * ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ (coprimePrimesUpTo b (explicitSmoothBound b N)).card +
          1) * (N : ℝ) ^ (-(1 : ℝ) / 4))
      Filter.atTop (nhds 0) := by
  have hzero : Filter.Tendsto (fun N : ℕ => 4 * (N : ℝ) ^ (-(1 : ℝ) / 8))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, neg_div, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 8)).comp
        tendsto_natCast_atTop_atTop).const_mul 4
  have hev_logN : ∀ᶠ N : ℕ in Filter.atTop, (1000000 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop 1000000)
  refine squeeze_zero' (Filter.Eventually.of_forall fun N => by positivity) ?_ hzero
  filter_upwards [explicitSmoothBound_eventually_eq_log3 b, hev_logN] with N ⟨heq, hy2⟩ hlogN
  set y : ℕ := explicitSmoothBound b N
  set s : ℕ := (coprimePrimesUpTo b y).card
  set X : ℝ := Real.log (N : ℝ)
  have hX_ge : (1000000 : ℝ) ≤ X := hlogN
  have hX_pos : 0 < X := by linarith
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hN0 : N = 0 := by
      have : (N : ℝ) < 1 := hlt
      exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast this)
    subst hN0
    simp [X] at hX_ge
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog2N_le : ((Nat.log 2 N : ℕ) : ℝ) + 1 ≤ 5 * X := by
    have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by intro h0; subst h0; norm_num at hN_ge1)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have h1 : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * X := by nlinarith [log_two_ge_half]
    linarith
  obtain ⟨h22y, _⟩ := pow_tower_le_of_eq_log3 heq hy2
  have hy_le : (y : ℝ) ≤ 8 * (2 * X) ^ ((1 : ℝ) / 4) := by
    have h2y_le : (2 : ℝ) ^ (2 ^ y) ≤ 2 * X := by
      have h1 : ((2 ^ (2 ^ y) : ℕ) : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := by exact_mod_cast h22y
      have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by intro h0; subst h0; norm_num at hN_ge1)
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog
      have h2 : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * X := by nlinarith [log_two_ge_half]
      push_cast at h1
      linarith
    have hlog2y : (2 : ℝ) ^ y * Real.log 2 ≤ Real.log (2 * X) := by
      have h := Real.log_le_log (by positivity) h2y_le
      rw [Real.log_pow] at h
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
    have hy_lt_2y : (y : ℝ) ≤ (2 : ℝ) ^ y := by
      have : y < 2 ^ y := Nat.lt_two_pow_self
      exact_mod_cast this.le
    have h2y_le_log : (2 : ℝ) ^ y ≤ 2 * Real.log (2 * X) := by nlinarith [log_two_ge_half]
    have hlog_q := log_le_four_rpow_quarter (by linarith : 0 < 2 * X)
    linarith
  have hlog5X_le : Real.log (5 * X) ≤ 4 * (5 * X) ^ ((1 : ℝ) / 4) :=
    log_le_four_rpow_quarter (by linarith)
  have hprod_le : (y : ℝ) * Real.log (5 * X) ≤ (1 : ℝ) / 8 * X := by
    have h10_le : (10 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
      have h1 : (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
      calc
        (10 : ℝ) ^ ((1 : ℝ) / 4) ≤ ((2 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
        _ = (2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
    have hmul_rpow : (2 * X) ^ ((1 : ℝ) / 4) * (5 * X) ^ ((1 : ℝ) / 4) =
        (10 : ℝ) ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 2) := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        show 2 * X * (5 * X) = 10 * X ^ (2 : ℕ) by ring,
        Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul hX_pos.le]
      norm_num
    have hXhalf_le : 64 * X ^ ((1 : ℝ) / 2) ≤ (1 : ℝ) / 8 * X := by
      have hsqrt : (1000 : ℝ) ≤ X ^ ((1 : ℝ) / 2) := by
        have h1 : (1000 : ℝ) = (1000000 : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [show (1000000 : ℝ) = (1000 : ℝ) ^ (2 : ℕ) by norm_num,
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h1]
        exact Real.rpow_le_rpow (by norm_num) hX_ge (by norm_num)
      have hsq : X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) = X := by
        rw [← Real.rpow_add hX_pos]
        norm_num
      nlinarith
    have hlog5_nn : 0 ≤ Real.log (5 * X) := Real.log_nonneg (by linarith)
    calc
      (y : ℝ) * Real.log (5 * X)
        ≤ (8 * (2 * X) ^ ((1 : ℝ) / 4)) * (4 * (5 * X) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul hy_le hlog5X_le hlog5_nn (by positivity)
      _ = 32 * ((2 * X) ^ ((1 : ℝ) / 4) * (5 * X) ^ ((1 : ℝ) / 4)) := by ring
      _ = 32 * ((10 : ℝ) ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 2)) := by rw [hmul_rpow]
      _ ≤ 32 * (2 * X ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h10_le (by positivity)) (by norm_num)
      _ = 64 * X ^ ((1 : ℝ) / 2) := by ring
      _ ≤ (1 : ℝ) / 8 * X := hXhalf_le
  have hpow_le_N8 : (((Nat.log 2 N : ℕ) : ℝ) + 1) ^ s ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by
    have hsy : s ≤ y := card_coprimePrimesUpTo_le b y
    calc
      (((Nat.log 2 N : ℕ) : ℝ) + 1) ^ s ≤ (5 * X) ^ s :=
        pow_le_pow_left₀ (by positivity) hlog2N_le s
      _ ≤ (5 * X) ^ y := pow_le_pow_right₀ (by linarith) hsy
      _ = Real.exp ((y : ℝ) * Real.log (5 * X)) := by
          rw [Real.exp_natCast_mul, Real.exp_log (by linarith)]
      _ ≤ Real.exp ((1 : ℝ) / 8 * X) := Real.exp_le_exp.mpr hprod_le
      _ = (N : ℝ) ^ ((1 : ℝ) / 8) := by
          rw [Real.rpow_def_of_pos hN_pos]
          congr 1
          dsimp only [X]
          ring
  have h1_le_N8 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) :=
    Real.one_le_rpow hN_ge1 (by norm_num)
  have hcomb : (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ (-(1 : ℝ) / 4) =
      (N : ℝ) ^ (-(1 : ℝ) / 8) := by
    rw [← Real.rpow_add hN_pos]
    congr 1
    norm_num
  calc
    2 * ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ s + 1) * (N : ℝ) ^ (-(1 : ℝ) / 4)
      ≤ 2 * ((N : ℝ) ^ ((1 : ℝ) / 8) + (N : ℝ) ^ ((1 : ℝ) / 8)) * (N : ℝ) ^ (-(1 : ℝ) / 4) := by
        gcongr
    _ = 4 * ((N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ (-(1 : ℝ) / 4)) := by ring
    _ = 4 * (N : ℝ) ^ (-(1 : ℝ) / 8) := by rw [hcomb]

/-! ### Series splitting on a kick-free plateau and single-scale Weyl bound -/

private lemma explicitGrowSmoothBBP_plateau_decomp (b : ℕ) (hb : 2 ≤ b) (y : ℕ → ℕ)
    {n₀ n₁ n : ℕ} (hnn₀ : n₀ ≤ n) (hnn₁ : n < n₁)
    (hkick : ∀ m, n₀ < m → m < n₁ → ¬ IsGrowSmooth y b m) :
    ∃ T : ℝ, 0 ≤ T ∧
      T ≤ 2 * ((b : ℝ)⁻¹) ^ (n₁ - n) ∧
      (b : ℝ) ^ n * growSmoothBBP b y =
        (b : ℝ) ^ (n - n₀) * (growSmoothPartialRat b y n₀ : ℝ) + T := by
  classical
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hbinv_lt : (b : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < b by omega))
  let f : ℕ → ℝ := fun m => if IsGrowSmooth y b m then (1 : ℝ) / ((m : ℝ) * (b : ℝ) ^ m) else 0
  have hf_sum : Summable f := summable_growSmoothBBP b hb y
  have hsplit : growSmoothBBP b y = (∑ m ∈ Finset.range n₁, f m) + ∑' k : ℕ, f (k + n₁) := by
    unfold growSmoothBBP
    exact (hf_sum.sum_add_tsum_nat_add n₁).symm
  have hhead : ∑ m ∈ Finset.range n₁, f m =
      ∑ m ∈ (Finset.Icc 1 n₀).filter (IsGrowSmooth y b), (1 : ℝ) / ((m : ℝ) * (b : ℝ) ^ m) := by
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
      have hnot : ¬ IsGrowSmooth y b m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · intro hgm; exact absurd hgm.1 (by omega)
        · exact hkick m (by omega) hm
      simp only [f, hnot, ↓reduceIte]
    rw [h1, Finset.sum_filter]
  have hhead_mul :
      (b : ℝ) ^ n * ∑ m ∈ Finset.range n₁, f m =
        (b : ℝ) ^ (n - n₀) * (growSmoothPartialRat b y n₀ : ℝ) := by
    rw [hhead, Finset.mul_sum]
    have hcast : (growSmoothPartialRat b y n₀ : ℝ) =
        ∑ m ∈ (Finset.Icc 1 n₀).filter (IsGrowSmooth y b), ((b : ℝ) ^ (n₀ - m)) / (m : ℝ) := by
      unfold growSmoothPartialRat
      push_cast
      rfl
    rw [hcast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have hexp : n = (n - n₀) + (n₀ - m) + m := by omega
    have hbm_ne : (b : ℝ) ^ m ≠ 0 := pow_ne_zero m hbpos.ne'
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    conv_lhs => rw [hexp, pow_add, pow_add]
    field_simp [hbm_ne, hm_ne]
  refine ⟨(b : ℝ) ^ n * ∑' k : ℕ, f (k + n₁), ?_, ?_, ?_⟩
  · refine mul_nonneg (pow_nonneg hbpos.le n) (tsum_nonneg fun k => ?_)
    dsimp only [f]
    split_ifs <;> positivity
  · have htail_sum : Summable (fun k : ℕ => ((b : ℝ)⁻¹) ^ (k + n₁)) := by
      have hgeom : Summable (fun k : ℕ => ((b : ℝ)⁻¹) ^ k) :=
        summable_geometric_of_lt_one (by positivity) hbinv_lt
      simpa only [pow_add] using hgeom.mul_right (((b : ℝ)⁻¹) ^ n₁)
    have htail_le : (∑' k : ℕ, f (k + n₁)) ≤ ∑' k : ℕ, ((b : ℝ)⁻¹) ^ (k + n₁) := by
      refine Summable.tsum_le_tsum (fun k => ?_) (hf_sum.comp_injective (add_left_injective n₁))
        htail_sum
      dsimp only [f]
      split_ifs with hm
      · have hm1 : (1 : ℝ) ≤ ((k + n₁ : ℕ) : ℝ) := by exact_mod_cast hm.1
        have hbm : (0 : ℝ) < (b : ℝ) ^ (k + n₁) := pow_pos hbpos _
        rw [inv_pow, ← one_div]
        exact one_div_le_one_div_of_le hbm (le_mul_of_one_le_left hbm.le hm1)
      · positivity
    have hgeom_val : (∑' k : ℕ, ((b : ℝ)⁻¹) ^ (k + n₁)) =
        ((b : ℝ)⁻¹) ^ n₁ * (1 - (b : ℝ)⁻¹)⁻¹ := by
      have heq : (fun k : ℕ => ((b : ℝ)⁻¹) ^ (k + n₁)) =
          fun k : ℕ => ((b : ℝ)⁻¹) ^ n₁ * ((b : ℝ)⁻¹) ^ k := by
        ext k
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
    have hpow_cancel : (b : ℝ) ^ n * ((b : ℝ)⁻¹) ^ n₁ = ((b : ℝ)⁻¹) ^ (n₁ - n) := by
      have h1 : n₁ = n + (n₁ - n) := by omega
      conv_lhs => rw [h1, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hbpos.ne', one_pow,
        one_mul]
    calc
      (b : ℝ) ^ n * ∑' k : ℕ, f (k + n₁)
        ≤ (b : ℝ) ^ n * ∑' k : ℕ, ((b : ℝ)⁻¹) ^ (k + n₁) :=
          mul_le_mul_of_nonneg_left htail_le (pow_nonneg hbpos.le n)
      _ = ((b : ℝ) ^ n * ((b : ℝ)⁻¹) ^ n₁) * (1 - (b : ℝ)⁻¹)⁻¹ := by
          rw [hgeom_val]
          ring
      _ = ((b : ℝ)⁻¹) ^ (n₁ - n) * (1 - (b : ℝ)⁻¹)⁻¹ := by rw [hpow_cancel]
      _ ≤ ((b : ℝ)⁻¹) ^ (n₁ - n) * 2 :=
          mul_le_mul_of_nonneg_left hinv_le2 (by positivity)
      _ = 2 * ((b : ℝ)⁻¹) ^ (n₁ - n) := mul_comm _ _
  · rw [hsplit, mul_add, hhead_mul]

private lemma weyl_avg_explicitGrowSmoothBBP_le (b : ℕ) (hb : 2 ≤ b)
    {h : ℕ} (hh : 0 < h) {N : ℕ} (hN16 : 16 ≤ N)
    (htrim :
      ((2 * Nat.log b N + 2 : ℕ) : ℝ) + 1 + (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((3 : ℝ) / 4)) :
    let y : ℕ → ℕ := explicitSmoothBound b
    let S : Finset ℕ := coprimePrimesUpTo b (y N)
    let δ : ℝ := (1 : ℝ) / (2 * (S.card : ℝ))
    let p₁ : ℕ := smallestCoprimePrime b (by omega)
    let P_h : ℝ := (p₁ : ℝ) ^ (h.factorization p₁ + 1)
    ‖(∑ n ∈ Finset.range N,
        Complex.exp
          (2 * Real.pi * Complex.I * (h : ℂ) *
            (((b : ℝ) ^ n * growSmoothBBP b y : ℝ) : ℂ))) / (N : ℂ)‖ ≤
      (N : ℝ) ^ (-(1 : ℝ) / 2) +
        2 * ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ S.card + 1) * (N : ℝ) ^ (-(1 : ℝ) / 4) +
        4 * Real.pi * (h : ℝ) * (N : ℝ) ^ (-(2 : ℝ)) +
        incompleteGeomConst b S δ * (2 * P_h) * (N : ℝ) ^ (-(incompleteGeomExp δ / 2)) := by
  classical
  intro y S δ p₁ P_h
  have hy_mono : Monotone y := explicitSmoothBound_monotone b
  have hy1 : p₁ ≤ y 1 := smallestCoprimePrime_le_explicitSmoothBound b hb 1
  have hS_ne : S.Nonempty :=
    coprimePrimesUpTo_nonempty b (by omega) (smallestCoprimePrime_le_explicitSmoothBound b hb N)
  have hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b := coprimePrimesUpTo_props b (y N)
  let s : ℕ := S.card
  have hs_pos : 0 < s := Finset.card_pos.mpr hS_ne
  have hsR_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hδ : 0 < δ := by positivity
  set σ : ℝ := incompleteGeomExp δ
  set C : ℝ := incompleteGeomConst b S δ
  have hσ_pos : 0 < σ := incompleteGeomExp_pos hδ
  have hσ_le1 : σ ≤ 1 := (incompleteGeomExp_le_eighth δ).trans (by norm_num)
  have hC_pos : 0 < C := incompleteGeomConst_pos b S hS δ
  have hPS := incomplete_geom_expSum_power_saving_explicit b hb S hS δ hδ
  have hp1_prime : p₁.Prime := smallestCoprimePrime_prime b (by omega)
  have hPh_ge1 : (1 : ℝ) ≤ P_h := by
    have hp1_ge1 : (1 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp1_prime.pos
    exact one_le_pow₀ hp1_ge1
  have hPh_pos : 0 < P_h := by linarith
  have h2Ph_ge1 : (1 : ℝ) ≤ 2 * P_h := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNge16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hN12_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h4 : (4 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h4]
    exact Real.rpow_le_rpow (by norm_num) hNge16 (by norm_num)
  let N₀ : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 2))
  let T_short : ℕ := Nat.ceil ((N : ℝ) ^ ((3 : ℝ) / 4))
  let Δ : ℕ := 2 * Nat.log b N + 2
  have hN0_le_rpow : (N₀ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Nat.floor_le (by positivity)
  have hN0_ge_half : (N : ℝ) ^ ((1 : ℝ) / 2) / 2 ≤ (N₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ ((1 : ℝ) / 2))
    linarith
  have hN0_ge1 : 1 ≤ N₀ := by
    have : (1 : ℝ) ≤ (N₀ : ℝ) := by linarith
    exact_mod_cast this
  have hN0_lt_N : N₀ < N := by
    have hlt : (N : ℝ) ^ ((1 : ℝ) / 2) < (N : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
    have : (N₀ : ℝ) < (N : ℝ) := lt_of_le_of_lt hN0_le_rpow hlt
    exact_mod_cast this
  let F : ℕ → ℂ := fun n => eCircle ((h : ℝ) * ((b : ℝ) ^ n * growSmoothBBP b y))
  have hsum_eq :
      ‖(∑ n ∈ Finset.range N,
          Complex.exp
            (2 * Real.pi * Complex.I * (h : ℂ) *
              (((b : ℝ) ^ n * growSmoothBBP b y : ℝ) : ℂ))) / (N : ℂ)‖ =
        ‖∑ n ∈ Finset.range N, F n‖ / (N : ℝ) := by
    rw [norm_div, Complex.norm_natCast]
    congr 2
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [F, eCircle, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  rw [hsum_eq]
  have hrange_split :
      ∑ n ∈ Finset.range N, F n =
        (∑ n ∈ Finset.range N₀, F n) + ∑ n ∈ Finset.Ico N₀ N, F n :=
    (Finset.sum_range_add_sum_Ico F hN0_lt_N.le).symm
  have hprefix_le : ‖∑ n ∈ Finset.range N₀, F n‖ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    calc
      ‖∑ n ∈ Finset.range N₀, F n‖
        ≤ ∑ n ∈ Finset.range N₀, ‖F n‖ := norm_sum_le _ _
      _ = (N₀ : ℝ) := by simp [F, norm_eCircle]
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := hN0_le_rpow
  let K_in : Finset ℕ := (Finset.Ioo N₀ N).filter (IsGrowSmooth y b)
  let L_kicks : List ℕ := K_in.sort (· ≤ ·)
  have hL_sorted : L_kicks.Pairwise (· < ·) := by
    have hle : L_kicks.Pairwise (· ≤ ·) := K_in.pairwise_sort (· ≤ ·)
    have hnd : L_kicks.Pairwise (· ≠ ·) := K_in.sort_nodup (· ≤ ·)
    exact (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2
  have hL_mem : ∀ x ∈ L_kicks, N₀ < x ∧ x < N := by
    intro x hx
    rw [Finset.mem_sort] at hx
    exact Finset.mem_Ioo.mp (Finset.mem_filter.mp hx).1
  have hL_len_le : L_kicks.length ≤ (Nat.log 2 N + 1) ^ s := by
    rw [Finset.length_sort]
    have hsub : K_in ⊆ (Finset.Icc 1 N).filter (IsGrowSmooth y b) := by
      intro m hm
      have hm' := Finset.mem_filter.mp hm
      have hIoo := Finset.mem_Ioo.mp hm'.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hIoo.2.le⟩, hm'.2⟩
    exact (Finset.card_le_card hsub).trans (growSmooth_count_le_log_pow b hy_mono N)
  let A_const : ℝ := 2 * (N : ℝ) ^ ((3 : ℝ) / 4)
  let B_rate : ℝ :=
    4 * Real.pi * (h : ℝ) / (N : ℝ) ^ 2 + C * (2 * P_h) * (N : ℝ) ^ (-(σ / 2))
  have hplateau : ∀ p ∈ splitIntervals N₀ L_kicks N,
      ‖∑ n ∈ Finset.Ico p.1 p.2, F n‖ ≤ A_const + B_rate * ((p.2 - p.1 : ℕ) : ℝ) := by
    intro p hp
    obtain ⟨hn0_ge, hn0_le, hn1_le, hno_kick⟩ :=
      splitIntervals_mem_props hN0_lt_N.le L_kicks hL_sorted hL_mem hp
    set n₀ : ℕ := p.1
    set n₁ : ℕ := p.2
    have hkick_free : ∀ m, n₀ < m → m < n₁ → ¬ IsGrowSmooth y b m := by
      intro m hm1 hm2 hgm
      have hmem : m ∈ K_in :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hgm⟩
      exact hno_kick m hm1 hm2 ((Finset.mem_sort (· ≤ ·)).mpr hmem)
    by_cases hshort : n₁ - n₀ < T_short
    · have htriv : ‖∑ n ∈ Finset.Ico n₀ n₁, F n‖ ≤ ((n₁ - n₀ : ℕ) : ℝ) := by
        calc
          ‖∑ n ∈ Finset.Ico n₀ n₁, F n‖
            ≤ ∑ n ∈ Finset.Ico n₀ n₁, ‖F n‖ := norm_sum_le _ _
          _ = ((n₁ - n₀ : ℕ) : ℝ) := by simp [F, norm_eCircle, Nat.card_Ico]
      have hT_le : (T_short : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hle_A : ((n₁ - n₀ : ℕ) : ℝ) ≤ A_const := by
        have h1 : ((n₁ - n₀ : ℕ) : ℝ) ≤ (T_short : ℝ) := by exact_mod_cast hshort.le
        dsimp only [A_const]
        have hΔnn : (0 : ℝ) ≤ ((2 * Nat.log b N + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hN12nn : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by positivity
        linarith
      have hBnn : 0 ≤ B_rate * ((n₁ - n₀ : ℕ) : ℝ) := by positivity
      linarith
    · have hlong : T_short ≤ n₁ - n₀ := Nat.le_of_not_lt hshort
      have hlen_ge : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ ((n₁ - n₀ : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hlong)
      have hΔ_le_len : Δ ≤ n₁ - n₀ := by
        have h1 : (Δ : ℝ) ≤ ((n₁ - n₀ : ℕ) : ℝ) := by
          dsimp only [Δ]
          have hN12nn : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by positivity
          linarith
        exact_mod_cast h1
      have hn0_le_trim : n₀ ≤ n₁ - Δ := by omega
      have htrim_le_n1 : n₁ - Δ ≤ n₁ := Nat.sub_le n₁ Δ
      set L_p : ℕ := (n₁ - Δ) - n₀
      have hLp_eq : (L_p : ℝ) = ((n₁ - n₀ : ℕ) : ℝ) - (Δ : ℝ) := by
        have hnat : L_p + Δ = n₁ - n₀ := by omega
        have hR : (L_p : ℝ) + (Δ : ℝ) = ((n₁ - n₀ : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hLp_ge_sqrt : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (L_p : ℝ) := by
        dsimp only [Δ] at hLp_eq
        linarith
      have hLp_le : (L_p : ℝ) ≤ ((n₁ - n₀ : ℕ) : ℝ) := by
        exact_mod_cast (show L_p ≤ n₁ - n₀ by omega)
      rw [← Finset.sum_Ico_consecutive F hn0_le_trim htrim_le_n1]
      have htail_norm : ‖∑ n ∈ Finset.Ico (n₁ - Δ) n₁, F n‖ ≤ (Δ : ℝ) := by
        calc
          ‖∑ n ∈ Finset.Ico (n₁ - Δ) n₁, F n‖
            ≤ ∑ n ∈ Finset.Ico (n₁ - Δ) n₁, ‖F n‖ := norm_sum_le _ _
          _ = ((n₁ - (n₁ - Δ) : ℕ) : ℝ) := by simp [F, norm_eCircle, Nat.card_Ico]
          _ = (Δ : ℝ) := by
            have : n₁ - (n₁ - Δ) = Δ := by omega
            rw [this]
      let q_h : ℚ := (h : ℚ) * growSmoothPartialRat b y n₀
      let a : ℤ := q_h.num
      let M : ℕ := q_h.den
      obtain ⟨hM_ge1, hM_cop, hM_smooth_n0, hM_le_n0, hM_lo_n0⟩ :=
        growSmooth_no_cancellation b (by omega) y hy_mono hy1 (by omega : 1 ≤ n₀) hh
      have hSn0_sub_S : coprimePrimesUpTo b (y n₀) ⊆ S :=
        coprimePrimesUpTo_mono b (hy_mono (by omega : n₀ ≤ N))
      have hM_smooth_S : ∀ q, q.Prime → q ∣ M → q ∈ S := fun q hq hqM =>
        hSn0_sub_S (hM_smooth_n0.2 q hq hqM)
      let G : ℕ → ℂ := fun n => eCircle ((a : ℝ) * (b : ℝ) ^ (n - n₀) / (M : ℝ))
      have hpert : ∀ n ∈ Finset.Ico n₀ (n₁ - Δ),
          ‖F n - G n‖ ≤ 4 * Real.pi * (h : ℝ) / (N : ℝ) ^ 2 := by
        intro n hn
        have hn_ge : n₀ ≤ n := (Finset.mem_Ico.mp hn).1
        have hn_lt : n < n₁ - Δ := (Finset.mem_Ico.mp hn).2
        have hΔ_le_diff : Δ ≤ n₁ - n := by omega
        obtain ⟨T, hT_nn, hT_le, hdecomp⟩ :=
          explicitGrowSmoothBBP_plateau_decomp b hb y hn_ge (by omega : n < n₁) hkick_free
        have harg : (h : ℝ) * ((b : ℝ) ^ n * growSmoothBBP b y) =
            (a : ℝ) * (b : ℝ) ^ (n - n₀) / (M : ℝ) + (h : ℝ) * T := by
          rw [hdecomp, mul_add]
          congr 1
          have hqh_real : (q_h : ℝ) = (a : ℝ) / (M : ℝ) := Rat.cast_def q_h
          have hqh_mul : (h : ℝ) * (growSmoothPartialRat b y n₀ : ℝ) = (q_h : ℝ) := by
            simp only [q_h, Rat.cast_mul, Rat.cast_natCast]
          calc
            (h : ℝ) * ((b : ℝ) ^ (n - n₀) * (growSmoothPartialRat b y n₀ : ℝ))
              = (b : ℝ) ^ (n - n₀) * ((h : ℝ) * (growSmoothPartialRat b y n₀ : ℝ)) := by ring
            _ = (b : ℝ) ^ (n - n₀) * ((a : ℝ) / (M : ℝ)) := by rw [hqh_mul, hqh_real]
            _ = (a : ℝ) * (b : ℝ) ^ (n - n₀) / (M : ℝ) := by ring
        have hT_N2 : T ≤ 2 / (N : ℝ) ^ 2 := by
          have hbinv_le1 : (b : ℝ)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ b by omega))
          have hpow_mono : ((b : ℝ)⁻¹) ^ (n₁ - n) ≤ ((b : ℝ)⁻¹) ^ Δ :=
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
          calc
            T ≤ 2 * ((b : ℝ)⁻¹) ^ (n₁ - n) := hT_le
            _ ≤ 2 * ((b : ℝ)⁻¹) ^ Δ := mul_le_mul_of_nonneg_left hpow_mono (by norm_num)
            _ ≤ 2 * (1 / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hinv_le (by norm_num)
            _ = 2 / (N : ℝ) ^ 2 := by ring
        calc
          ‖F n - G n‖
            = ‖eCircle ((a : ℝ) * (b : ℝ) ^ (n - n₀) / (M : ℝ) + (h : ℝ) * T) -
                eCircle ((a : ℝ) * (b : ℝ) ^ (n - n₀) / (M : ℝ))‖ := by
              simp only [F, G, harg]
          _ ≤ 2 * Real.pi * |(h : ℝ) * T| := norm_eCircle_add_sub_le _ _
          _ = 2 * Real.pi * ((h : ℝ) * T) := by rw [abs_of_nonneg (by positivity)]
          _ ≤ 2 * Real.pi * ((h : ℝ) * (2 / (N : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hT_N2 (Nat.cast_nonneg h)) (by positivity)
          _ = 4 * Real.pi * (h : ℝ) / (N : ℝ) ^ 2 := by ring
      have hpert_sum :
          ‖(∑ n ∈ Finset.Ico n₀ (n₁ - Δ), F n) - ∑ n ∈ Finset.Ico n₀ (n₁ - Δ), G n‖ ≤
            (4 * Real.pi * (h : ℝ) / (N : ℝ) ^ 2) * (L_p : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        calc
          ‖∑ n ∈ Finset.Ico n₀ (n₁ - Δ), (F n - G n)‖
            ≤ ∑ n ∈ Finset.Ico n₀ (n₁ - Δ), ‖F n - G n‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Ico n₀ (n₁ - Δ), (4 * Real.pi * (h : ℝ) / (N : ℝ) ^ 2) :=
              Finset.sum_le_sum hpert
          _ = (4 * Real.pi * (h : ℝ) / (N : ℝ) ^ 2) * (L_p : ℝ) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
      have hG_eq : ∑ n ∈ Finset.Ico n₀ (n₁ - Δ), G n =
          ∑ k ∈ Finset.range L_p, eCircle ((a : ℝ) * (b : ℝ) ^ k / (M : ℝ)) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [G, Nat.add_sub_cancel_left]
      have hM_le_Ns : (M : ℝ) ≤ (N : ℝ) ^ s := by
        have hcard_le : (coprimePrimesUpTo b (y n₀)).card ≤ s := Finset.card_le_card hSn0_sub_S
        have hnat : M ≤ N ^ s := by
          calc
            M ≤ n₀ ^ (coprimePrimesUpTo b (y n₀)).card := hM_le_n0
            _ ≤ N ^ (coprimePrimesUpTo b (y n₀)).card := Nat.pow_le_pow_left (by omega) _
            _ ≤ N ^ s := Nat.pow_le_pow_right (by omega) hcard_le
        exact_mod_cast hnat
      have hM_delta : (M : ℝ) ^ δ ≤ (L_p : ℝ) := by
        calc
          (M : ℝ) ^ δ ≤ ((N : ℝ) ^ s) ^ δ :=
            Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_Ns hδ.le
          _ = (N : ℝ) ^ ((s : ℝ) * δ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
          _ = (N : ℝ) ^ ((1 : ℝ) / 2) := by
              congr 1
              dsimp only [δ, s]
              field_simp [hsR_pos.ne']
          _ ≤ (L_p : ℝ) := hLp_ge_sqrt
      have hM_lo : (N : ℝ) ^ ((1 : ℝ) / 2) / (2 * P_h) ≤ (M : ℝ) := by
        have hn0_R : (N : ℝ) ^ ((1 : ℝ) / 2) / 2 ≤ (n₀ : ℝ) :=
          hN0_ge_half.trans (by exact_mod_cast hn0_ge)
        calc
          (N : ℝ) ^ ((1 : ℝ) / 2) / (2 * P_h) = ((N : ℝ) ^ ((1 : ℝ) / 2) / 2) / P_h := by ring
          _ ≤ (n₀ : ℝ) / P_h := div_le_div_of_nonneg_right hn0_R hPh_pos.le
          _ ≤ (M : ℝ) := hM_lo_n0
      have hM_neg_sig : (M : ℝ) ^ (-σ) ≤ (2 * P_h) * (N : ℝ) ^ (-(σ / 2)) := by
        have hlo_pos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 2) / (2 * P_h) := by positivity
        have h2Ph_rpow : (2 * P_h) ^ σ ≤ 2 * P_h := by
          conv_rhs => rw [← Real.rpow_one (2 * P_h)]
          exact Real.rpow_le_rpow_of_exponent_le h2Ph_ge1 hσ_le1
        calc
          (M : ℝ) ^ (-σ)
            ≤ ((N : ℝ) ^ ((1 : ℝ) / 2) / (2 * P_h)) ^ (-σ) :=
              Real.rpow_le_rpow_of_nonpos hlo_pos hM_lo (by linarith)
          _ = ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ (-σ) / (2 * P_h) ^ (-σ) :=
              Real.div_rpow (by positivity) (by positivity) (-σ)
          _ = (2 * P_h) ^ σ * (N : ℝ) ^ (-(σ / 2)) := by
              rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * P_h), div_inv_eq_mul,
                ← Real.rpow_mul hNpos.le, mul_comm]
              congr 2
              ring
          _ ≤ (2 * P_h) * (N : ℝ) ^ (-(σ / 2)) :=
              mul_le_mul_of_nonneg_right h2Ph_rpow (by positivity)
      have hG_bound : ‖∑ n ∈ Finset.Ico n₀ (n₁ - Δ), G n‖ ≤
          (C * (2 * P_h) * (N : ℝ) ^ (-(σ / 2))) * (L_p : ℝ) := by
        rw [hG_eq]
        calc
          ‖∑ k ∈ Finset.range L_p, eCircle ((a : ℝ) * (b : ℝ) ^ k / (M : ℝ))‖
            ≤ C * (L_p : ℝ) * (M : ℝ) ^ (-σ) :=
              hPS M hM_ge1 hM_smooth_S a hM_cop L_p hM_delta
          _ ≤ C * (L_p : ℝ) * ((2 * P_h) * (N : ℝ) ^ (-(σ / 2))) :=
              mul_le_mul_of_nonneg_left hM_neg_sig (by positivity)
          _ = (C * (2 * P_h) * (N : ℝ) ^ (-(σ / 2))) * (L_p : ℝ) := by ring
      have hmain_bound : ‖∑ n ∈ Finset.Ico n₀ (n₁ - Δ), F n‖ ≤ B_rate * ((n₁ - n₀ : ℕ) : ℝ) := by
        have htri : ‖∑ n ∈ Finset.Ico n₀ (n₁ - Δ), F n‖ ≤
            ‖(∑ n ∈ Finset.Ico n₀ (n₁ - Δ), F n) - ∑ n ∈ Finset.Ico n₀ (n₁ - Δ), G n‖ +
              ‖∑ n ∈ Finset.Ico n₀ (n₁ - Δ), G n‖ := by
          have := norm_add_le
            ((∑ n ∈ Finset.Ico n₀ (n₁ - Δ), F n) - ∑ n ∈ Finset.Ico n₀ (n₁ - Δ), G n)
            (∑ n ∈ Finset.Ico n₀ (n₁ - Δ), G n)
          simpa only [sub_add_cancel] using this
        have hB_Lp : ‖∑ n ∈ Finset.Ico n₀ (n₁ - Δ), F n‖ ≤ B_rate * (L_p : ℝ) := by
          dsimp only [B_rate]
          linarith
        exact hB_Lp.trans (mul_le_mul_of_nonneg_left hLp_le (by positivity))
      have hΔ_le_A : (Δ : ℝ) ≤ A_const := by
        dsimp only [Δ, A_const]
        have hN12nn : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by positivity
        linarith
      calc
        ‖(∑ n ∈ Finset.Ico n₀ (n₁ - Δ), F n) + ∑ n ∈ Finset.Ico (n₁ - Δ) n₁, F n‖
          ≤ ‖∑ n ∈ Finset.Ico n₀ (n₁ - Δ), F n‖ + ‖∑ n ∈ Finset.Ico (n₁ - Δ) n₁, F n‖ :=
            norm_add_le _ _
        _ ≤ B_rate * ((n₁ - n₀ : ℕ) : ℝ) + (Δ : ℝ) := add_le_add hmain_bound htail_norm
        _ ≤ A_const + B_rate * ((n₁ - n₀ : ℕ) : ℝ) := by linarith
  have hIco_bound :
      ‖∑ n ∈ Finset.Ico N₀ N, F n‖ ≤
        ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ s + 1) * A_const + B_rate * (N : ℝ) := by
    rw [sum_Ico_partition_by_list F hN0_lt_N.le L_kicks hL_sorted hL_mem]
    have h1 := norm_list_sum_le
      ((splitIntervals N₀ L_kicks N).map fun p => ∑ n ∈ Finset.Ico p.1 p.2, F n)
    rw [List.map_map] at h1
    have h2 :
        ((splitIntervals N₀ L_kicks N).map fun p => ‖∑ n ∈ Finset.Ico p.1 p.2, F n‖).sum ≤
          ((splitIntervals N₀ L_kicks N).map
            fun p => A_const + B_rate * ((p.2 - p.1 : ℕ) : ℝ)).sum :=
      list_sum_map_le _ _ _ hplateau
    rw [list_sum_map_add, list_sum_map_const, list_sum_map_mul_left,
      splitIntervals_length, splitIntervals_sum_len hN0_lt_N.le L_kicks hL_sorted hL_mem] at h2
    have hlen_R : ((L_kicks.length + 1 : ℕ) : ℝ) ≤ (((Nat.log 2 N : ℕ) : ℝ) + 1) ^ s + 1 := by
      have h1 : L_kicks.length + 1 ≤ (Nat.log 2 N + 1) ^ s + 1 := Nat.add_le_add_right hL_len_le 1
      exact_mod_cast h1
    have hsub_le : ((N - N₀ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N N₀
    calc
      ‖((splitIntervals N₀ L_kicks N).map fun p => ∑ n ∈ Finset.Ico p.1 p.2, F n).sum‖
        ≤ ((L_kicks.length + 1 : ℕ) : ℝ) * A_const + B_rate * ((N - N₀ : ℕ) : ℝ) := h1.trans h2
      _ ≤ ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ s + 1) * A_const + B_rate * (N : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_right hlen_R (by positivity))
            (mul_le_mul_of_nonneg_left hsub_le (by positivity))
  have htotal :
      ‖∑ n ∈ Finset.range N, F n‖ ≤
        (N : ℝ) ^ ((1 : ℝ) / 2) +
          ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ s + 1) * A_const + B_rate * (N : ℝ) := by
    rw [hrange_split]
    exact (norm_add_le _ _).trans (by linarith [hprefix_le, hIco_bound])
  have hdiv : ‖∑ n ∈ Finset.range N, F n‖ / (N : ℝ) ≤
      (N : ℝ) ^ ((1 : ℝ) / 2) / (N : ℝ) +
        ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ s + 1) * (A_const / (N : ℝ)) + B_rate := by
    calc
      ‖∑ n ∈ Finset.range N, F n‖ / (N : ℝ)
        ≤ ((N : ℝ) ^ ((1 : ℝ) / 2) +
            ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ s + 1) * A_const + B_rate * (N : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right htotal hNpos.le
      _ = (N : ℝ) ^ ((1 : ℝ) / 2) / (N : ℝ) +
            ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ s + 1) * (A_const / (N : ℝ)) + B_rate := by
          field_simp [hNpos.ne']
  have heq1 : (N : ℝ) ^ ((1 : ℝ) / 2) / (N : ℝ) = (N : ℝ) ^ (-(1 : ℝ) / 2) := by
    conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_sub hNpos]
    congr 1
    norm_num
  have heq2 : A_const / (N : ℝ) = 2 * (N : ℝ) ^ (-(1 : ℝ) / 4) := by
    dsimp only [A_const]
    rw [mul_div_assoc]
    congr 1
    conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_sub hNpos]
    congr 1
    norm_num
  have heq3 : (N : ℝ) ^ (-(2 : ℝ)) = 1 / (N : ℝ) ^ 2 := by
    rw [Real.rpow_neg hNpos.le, ← one_div]
    norm_cast
  have hB_eq : B_rate =
      4 * Real.pi * (h : ℝ) * (N : ℝ) ^ (-(2 : ℝ)) +
        C * (2 * P_h) * (N : ℝ) ^ (-(σ / 2)) := by
    dsimp only [B_rate]
    rw [heq3]
    ring
  rw [heq1, heq2, hB_eq] at hdiv
  linarith

/-! ### Weyl convergence, normality, and disjunctivity for `explicitSmoothBound` -/

private lemma eventually_trim_explicit (b : ℕ) (hb : 2 ≤ b) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ((2 * Nat.log b N + 2 : ℕ) : ℝ) + 1 + (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have hlim : Filter.Tendsto
      (fun N : ℕ =>
        (8 / Real.log (b : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) / 2) +
          3 * (N : ℝ) ^ (-(3 : ℝ) / 4) + (N : ℝ) ^ (-(1 : ℝ) / 4))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto
        (fun N : ℕ => (8 / Real.log (b : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) / 2))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, neg_div, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          tendsto_natCast_atTop_atTop).const_mul (8 / Real.log (b : ℝ))
    have h2 : Filter.Tendsto (fun N : ℕ => 3 * (N : ℝ) ^ (-(3 : ℝ) / 4))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, neg_div, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
          tendsto_natCast_atTop_atTop).const_mul 3
    have h3 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 4))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, neg_div] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
          tendsto_natCast_atTop_atTop
    simpa only [add_zero] using (h1.add h2).add h3
  filter_upwards [hlim.eventually (Iio_mem_nhds zero_lt_one),
    Filter.eventually_ge_atTop 1] with N hlt hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN34_pos : (0 : ℝ) < (N : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hNpos _
  have hlogbN : ((Nat.log b N : ℕ) : ℝ) ≤ 4 / Real.log (b : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have hpow : ((b : ℝ) ^ Nat.log b N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self b (by omega)
    have hlog := Real.log_le_log (pow_pos (by linarith) _) hpow
    rw [Real.log_pow] at hlog
    have hq := log_le_four_rpow_quarter hNpos
    rw [show 4 / Real.log (b : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) =
        (4 * (N : ℝ) ^ ((1 : ℝ) / 4)) / Real.log (b : ℝ) by ring,
      le_div_iff₀ hlogb_pos]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hlt.le hN34_pos.le
  rw [one_mul] at hmul
  have hc1 : (N : ℝ) ^ (-(1 : ℝ) / 2) * (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    norm_num
  have hc2 : (N : ℝ) ^ (-(3 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add hNpos, show -(3 : ℝ) / 4 + (3 : ℝ) / 4 = 0 by norm_num, Real.rpow_zero]
  have hc3 : (N : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    norm_num
  have hsimp :
      ((8 / Real.log (b : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) / 2) +
          3 * (N : ℝ) ^ (-(3 : ℝ) / 4) + (N : ℝ) ^ (-(1 : ℝ) / 4)) * (N : ℝ) ^ ((3 : ℝ) / 4) =
        (8 / Real.log (b : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 4) + 3 + (N : ℝ) ^ ((1 : ℝ) / 2) := by
    calc
      ((8 / Real.log (b : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) / 2) +
          3 * (N : ℝ) ^ (-(3 : ℝ) / 4) + (N : ℝ) ^ (-(1 : ℝ) / 4)) * (N : ℝ) ^ ((3 : ℝ) / 4)
        = (8 / Real.log (b : ℝ)) * ((N : ℝ) ^ (-(1 : ℝ) / 2) * (N : ℝ) ^ ((3 : ℝ) / 4)) +
            3 * ((N : ℝ) ^ (-(3 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4)) +
            (N : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) := by ring
      _ = (8 / Real.log (b : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 4) + 3 + (N : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [hc1, hc2, hc3, mul_one]
  push_cast
  have h2log : 2 * ((Nat.log b N : ℕ) : ℝ) ≤ (8 / Real.log (b : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    calc
      2 * ((Nat.log b N : ℕ) : ℝ) ≤ 2 * (4 / Real.log (b : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hlogbN (by norm_num)
      _ = (8 / Real.log (b : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 4) := by ring
  linarith

/-- Every positive-frequency Weyl average of the base-`b` orbit of
`growSmoothBBP b (explicitSmoothBound b)` vanishes. -/
theorem tendsto_weyl_explicitGrowSmoothBBP (b : ℕ) (hb : 2 ≤ b) (h : ℕ) (hh : 0 < h) :
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ n ∈ Finset.range N,
          Complex.exp
            (2 * Real.pi * Complex.I * (h : ℂ) *
              (((b : ℝ) ^ n * growSmoothBBP b (explicitSmoothBound b) : ℝ) : ℂ))) /
          (N : ℂ))
      Filter.atTop (nhds 0) := by
  let p₁ : ℕ := smallestCoprimePrime b (by omega)
  let P_h : ℝ := (p₁ : ℝ) ^ (h.factorization p₁ + 1)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let g : ℕ → ℝ := fun N =>
    let S := coprimePrimesUpTo b (explicitSmoothBound b N)
    let δ := (1 : ℝ) / (2 * (S.card : ℝ))
    (N : ℝ) ^ (-(1 : ℝ) / 2) +
      2 * ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ S.card + 1) * (N : ℝ) ^ (-(1 : ℝ) / 4) +
      4 * Real.pi * (h : ℝ) * (N : ℝ) ^ (-(2 : ℝ)) +
      (2 * P_h) * (incompleteGeomConst b S δ * (N : ℝ) ^ (-(incompleteGeomExp δ / 2)))
  have hg_zero : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have ht1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, neg_div] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)).comp
          tendsto_natCast_atTop_atTop
    have ht2 := tendsto_explicit_kick_error b
    have ht3 : Filter.Tendsto (fun N : ℕ => 4 * Real.pi * (h : ℝ) * (N : ℝ) ^ (-(2 : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
          tendsto_natCast_atTop_atTop).const_mul (4 * Real.pi * (h : ℝ))
    have ht4 :
        Filter.Tendsto
          (fun N : ℕ =>
            let S := coprimePrimesUpTo b (explicitSmoothBound b N)
            let δ := (1 : ℝ) / (2 * (S.card : ℝ))
            (2 * P_h) * (incompleteGeomConst b S δ * (N : ℝ) ^ (-(incompleteGeomExp δ / 2))))
          Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_explicit_expSum_error b hb).const_mul (2 * P_h)
    simpa only [add_zero] using ((ht1.add ht2).add ht3).add ht4
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hg_zero
  filter_upwards [eventually_trim_explicit b hb, Filter.eventually_ge_atTop 16] with N htrim hN16
  have hbound := weyl_avg_explicitGrowSmoothBBP_le b hb hh hN16 htrim
  dsimp only [g]
  linarith

/-- **Unconditional base-`b` normality of the explicit computable infinite-prime growing-smoothness
BBP constant `growSmoothBBP b (explicitSmoothBound b)`**. -/
theorem isNormalInBase_explicitGrowSmoothBBP (b : ℕ) (hb : 2 ≤ b) :
    IsNormalInBase b (growSmoothBBP b (explicitSmoothBound b)) :=
  isEquidistributed_of_weyl_criterion_pos
    (fun n : ℕ => (b : ℝ) ^ n * growSmoothBBP b (explicitSmoothBound b))
    fun h hh => tendsto_weyl_explicitGrowSmoothBBP b hb h hh

/-- **Unconditional base-`b` disjunctivity of the explicit computable infinite-prime
growing-smoothness BBP constant `growSmoothBBP b (explicitSmoothBound b)`**. -/
theorem isDisjunctive_explicitGrowSmoothBBP (b : ℕ) (hb : 2 ≤ b) :
    IsDisjunctive b (growSmoothBBP b (explicitSmoothBound b)) :=
  isDisjunctive_of_isNormalInBase b hb (growSmoothBBP b (explicitSmoothBound b))
    (growSmoothBBP_nonneg b hb (explicitSmoothBound b))
    (isNormalInBase_explicitGrowSmoothBBP b hb)

end PiDisjunctivity.Stoneham
