/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Elementary divisor bound and multiplicative tuple counting

This module proves the elementary divisor bound `d(m) ≤ C_ε * m ^ ε` for all `m ≥ 1`, defines
the count `prodTupleCount k m` of `k`-tuples of positive integers multiplying to `m`, bounds
`prodTupleCount k m ≤ d(m) ^ (k - 1)`, and deduces `prodTupleCount k m ≤ C_{k,ε} * m ^ ε`.
-/

public section

namespace PiDisjunctivity.Stoneham

/-! ### Elementary divisor bound -/

/-- Elementary exponential lower bound `e + 1 ≤ 2 ^ e` for all `e : ℕ`. -/
theorem nat_add_one_le_two_pow (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ]
    omega

private lemma factor_le_rpow_of_large {ε : ℝ} (hε : 0 < ε) {p : ℕ}
    (hp : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ)) (e : ℕ) :
    ((e + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ ((e : ℝ) * ε) := by
  have h2le : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hp hε.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one] at hpow
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  calc
    ((e + 1 : ℕ) : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by exact_mod_cast nat_add_one_le_two_pow e
    _ = (2 : ℝ) ^ e := by push_cast; rfl
    _ ≤ ((p : ℝ) ^ ε) ^ e := pow_le_pow_left₀ (by positivity) h2le e
    _ = (p : ℝ) ^ (ε * (e : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]
    _ = (p : ℝ) ^ ((e : ℝ) * ε) := by ring_nf

private lemma one_add_mul_le_pow_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (e : ℕ) :
    1 + (e : ℝ) * δ ≤ (1 + δ) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.cast_succ]
    have he : 0 ≤ (e : ℝ) * δ ^ 2 := mul_nonneg (Nat.cast_nonneg e) (sq_nonneg δ)
    calc
      1 + ((e : ℝ) + 1) * δ ≤ (1 + (e : ℝ) * δ) * (1 + δ) := by linarith
      _ ≤ (1 + δ) ^ e * (1 + δ) := mul_le_mul_of_nonneg_right ih (by linarith)

private lemma factor_le_const_mul_rpow {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    ((e + 1 : ℕ) : ℝ) ≤ max 1 (1 / ((2 : ℝ) ^ ε - 1)) * (p : ℝ) ^ ((e : ℝ) * ε) := by
  set δ : ℝ := (2 : ℝ) ^ ε - 1
  have h1lt : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hδ : 0 < δ := sub_pos.mpr h1lt
  set K : ℝ := max 1 (1 / δ)
  have hK1 : (1 : ℝ) ≤ K := le_max_left _ _
  have hKδ : 1 ≤ K * δ := by
    have hdiv : 1 / δ ≤ K := le_max_right _ _
    have := mul_le_mul_of_nonneg_right hdiv hδ.le
    rwa [one_div_mul_cancel hδ.ne'] at this
  have hbern : 1 + (e : ℝ) * δ ≤ (1 + δ) ^ e :=
    one_add_mul_le_pow_nonneg hδ.le e
  have h2pow : (1 + δ) ^ e = (2 : ℝ) ^ ((e : ℝ) * ε) := by
    have h1d : 1 + δ = (2 : ℝ) ^ ε := by ring
    rw [h1d, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    ring_nf
  have hple : (2 : ℝ) ^ ((e : ℝ) * ε) ≤ (p : ℝ) ^ ((e : ℝ) * ε) := by
    apply Real.rpow_le_rpow (by positivity)
    · exact_mod_cast hp
    · positivity
  have hKnn : 0 ≤ K := le_trans zero_le_one hK1
  calc
    ((e + 1 : ℕ) : ℝ) = (e : ℝ) + 1 := by push_cast; rfl
    _ ≤ K + (e : ℝ) * (K * δ) := by nlinarith [Nat.cast_nonneg (α := ℝ) e]
    _ = K * (1 + (e : ℝ) * δ) := by ring
    _ ≤ K * (1 + δ) ^ e := mul_le_mul_of_nonneg_left hbern hKnn
    _ = K * (2 : ℝ) ^ ((e : ℝ) * ε) := by rw [h2pow]
    _ ≤ K * (p : ℝ) ^ ((e : ℝ) * ε) := mul_le_mul_of_nonneg_left hple hKnn

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (ε : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ ε = ∏ i ∈ s, (f i) ^ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    rw [Real.mul_rpow (hf a (Finset.mem_insert_self a s))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma real_rpow_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) (ε : ℝ) :
    (m : ℝ) ^ ε = ∏ p ∈ m.primeFactors, (p : ℝ) ^ ((m.factorization p : ℝ) * ε) := by
  have hfac : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hm
  have hcast : (m : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) ^ m.factorization p) := by
    conv_lhs => rw [← hfac]
    push_cast
    rfl
  rw [hcast, finset_prod_rpow _ _ _ (fun p _ => by positivity)]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]

/-- Explicit divisor-bound constant `C_ε = (max 1 (1 / (2 ^ ε - 1))) ^ ⌈2 ^ (1 / ε)⌉`. -/
@[expose] noncomputable def divisorBoundConst (ε : ℝ) : ℝ :=
  (max 1 (1 / ((2 : ℝ) ^ ε - 1))) ^ Nat.ceil ((2 : ℝ) ^ (1 / ε))

/-- The explicit divisor-bound constant satisfies `1 ≤ divisorBoundConst ε`. -/
theorem one_le_divisorBoundConst (ε : ℝ) : 1 ≤ divisorBoundConst ε :=
  one_le_pow₀ (le_max_left _ _)

/-- The explicit divisor-bound constant is strictly positive. -/
theorem divisorBoundConst_pos (ε : ℝ) : 0 < divisorBoundConst ε :=
  lt_of_lt_of_le zero_lt_one (one_le_divisorBoundConst ε)

/-- Explicit elementary divisor bound: for every `ε > 0` and `m ≥ 1`,
`m.divisors.card ≤ divisorBoundConst ε * m ^ ε`. -/
theorem card_divisors_le_divisorBoundConst_mul_rpow {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    ((m.divisors.card : ℝ)) ≤ divisorBoundConst ε * (m : ℝ) ^ ε := by
  set P₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε))
  set K : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1))
  have hK1 : (1 : ℝ) ≤ K := le_max_left _ _
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hm0 : m ≠ 0 := by omega
  have hcard : (m.divisors.card : ℝ) =
      ∏ p ∈ m.primeFactors, ((m.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hm0]
    push_cast
    rfl
  rw [divisorBoundConst, hcard, real_rpow_eq_prod_primeFactors hm0 ε]
  let S_small := m.primeFactors.filter (· < P₀)
  let S_large := m.primeFactors.filter (fun p => ¬ p < P₀)
  have hsplit_lhs :
      ∏ p ∈ m.primeFactors, ((m.factorization p + 1 : ℕ) : ℝ) =
        (∏ p ∈ S_small, ((m.factorization p + 1 : ℕ) : ℝ)) *
        (∏ p ∈ S_large, ((m.factorization p + 1 : ℕ) : ℝ)) :=
    (Finset.prod_filter_mul_prod_filter_not m.primeFactors (· < P₀) _).symm
  have hsplit_rhs :
      ∏ p ∈ m.primeFactors, (p : ℝ) ^ ((m.factorization p : ℝ) * ε) =
        (∏ p ∈ S_small, (p : ℝ) ^ ((m.factorization p : ℝ) * ε)) *
        (∏ p ∈ S_large, (p : ℝ) ^ ((m.factorization p : ℝ) * ε)) :=
    (Finset.prod_filter_mul_prod_filter_not m.primeFactors (· < P₀) _).symm
  have hsmall :
      ∏ p ∈ S_small, ((m.factorization p + 1 : ℕ) : ℝ) ≤
        K ^ P₀ * ∏ p ∈ S_small, (p : ℝ) ^ ((m.factorization p : ℝ) * ε) := by
    have hprod :
        ∏ p ∈ S_small, ((m.factorization p + 1 : ℕ) : ℝ) ≤
          ∏ p ∈ S_small, (K * (p : ℝ) ^ ((m.factorization p : ℝ) * ε)) := by
      gcongr with p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      exact factor_le_const_mul_rpow hε hp_prime.two_le (m.factorization p)
    rw [Finset.prod_mul_distrib, Finset.prod_const] at hprod
    have hcard_le : S_small.card ≤ P₀ := by
      calc
        S_small.card ≤ (Finset.range P₀).card := Finset.card_le_card fun p hp =>
          Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
        _ = P₀ := Finset.card_range P₀
    have hKpow : K ^ S_small.card ≤ K ^ P₀ := pow_le_pow_right₀ hK1 hcard_le
    exact hprod.trans (mul_le_mul_of_nonneg_right hKpow
      (Finset.prod_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _))
  have hlarge :
      ∏ p ∈ S_large, ((m.factorization p + 1 : ℕ) : ℝ) ≤
        ∏ p ∈ S_large, (p : ℝ) ^ ((m.factorization p : ℝ) * ε) := by
    gcongr with p hp
    have hpge : P₀ ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
    have hpr : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hpge)
    exact factor_le_rpow_of_large hε hpr (m.factorization p)
  rw [hsplit_lhs, hsplit_rhs, ← mul_assoc]
  exact mul_le_mul hsmall hlarge
    (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    (mul_nonneg (pow_nonneg hKpos.le P₀)
      (Finset.prod_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _))

/-- Explicit doubly-exponential upper bound on `divisorBoundConst ε` for all `ε > 0`. -/
theorem divisorBoundConst_le_exp_exp {ε : ℝ} (hε : 0 < ε) :
    divisorBoundConst ε ≤ Real.exp (Real.exp (2 + 3 / ε)) := by
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 2 : ℝ))
      linarith
    have h2 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
      rw [Real.exp_neg] at h1
      have hpos : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
      have := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) hpos).mp h1
      linarith
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at h3
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h3 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2
    rwa [Real.log_exp] at h3
  have h2eps_sub : ε / 2 ≤ (2 : ℝ) ^ ε - 1 := by
    have h1 : 1 + ε * Real.log 2 ≤ (2 : ℝ) ^ ε := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2) ε]
      linarith [Real.add_one_le_exp (ε * Real.log 2)]
    nlinarith
  have hinv_le : 1 / ((2 : ℝ) ^ ε - 1) ≤ 2 / ε := by
    have hden_pos : 0 < (2 : ℝ) ^ ε - 1 := by linarith
    rw [div_le_div_iff₀ hden_pos hε]
    linarith
  set K : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1))
  have hK_le : K ≤ Real.exp (1 + 2 / ε) := by
    have h1 : K ≤ 1 + 2 / ε := by
      apply max_le
      · linarith [div_pos (by norm_num : (0 : ℝ) < 2) hε]
      · linarith
    exact h1.trans (by linarith [Real.add_one_le_exp (1 + 2 / ε)])
  set P₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε))
  have h2inv_le : (2 : ℝ) ^ (1 / ε) ≤ Real.exp (1 / ε) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hinv_pos : 0 < 1 / ε := one_div_pos.mpr hε
    nlinarith
  have hP0_le : (P₀ : ℝ) ≤ Real.exp (1 + 1 / ε) := by
    have h1 : (P₀ : ℝ) ≤ (2 : ℝ) ^ (1 / ε) + 1 :=
      (Nat.ceil_lt_add_one (Real.rpow_nonneg (by norm_num) _)).le
    have h2 : (1 : ℝ) ≤ Real.exp (1 / ε) := Real.one_le_exp (one_div_nonneg.mpr hε.le)
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      (P₀ : ℝ) ≤ Real.exp (1 / ε) + 1 := by linarith
      _ ≤ 2 * Real.exp (1 / ε) := by linarith
      _ ≤ Real.exp 1 * Real.exp (1 / ε) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Real.exp (1 + 1 / ε) := (Real.exp_add 1 (1 / ε)).symm
  have hKnn : 0 ≤ K := le_trans zero_le_one (le_max_left _ _)
  calc
    divisorBoundConst ε = K ^ P₀ := rfl
    _ ≤ (Real.exp (1 + 2 / ε)) ^ P₀ := pow_le_pow_left₀ hKnn hK_le P₀
    _ = Real.exp ((P₀ : ℝ) * (1 + 2 / ε)) := (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp (Real.exp (1 + 1 / ε) * Real.exp (1 + 2 / ε)) := by
        apply Real.exp_le_exp.mpr
        have h12 : 1 + 2 / ε ≤ Real.exp (1 + 2 / ε) := by
          linarith [Real.add_one_le_exp (1 + 2 / ε)]
        exact mul_le_mul hP0_le h12 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (Real.exp (2 + 3 / ε)) := by
        rw [← Real.exp_add]
        congr 2
        ring

/-- Elementary divisor bound: for every `ε > 0`, there is a constant `C > 0` such that
`m.divisors.card ≤ C * m ^ ε` for all `m ≥ 1`. -/
theorem card_divisors_le_const_mul_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ((m.divisors.card : ℝ)) ≤ C * (m : ℝ) ^ ε :=
  ⟨divisorBoundConst ε, divisorBoundConst_pos ε,
    fun _ hm => card_divisors_le_divisorBoundConst_mul_rpow hε hm⟩

/-! ### Multiplicative tuple counting -/

/-- The finset of `k`-tuples of integers in `[1, m]` whose product equals `m`. -/
@[expose] def prodTuples (k m : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 m).filter (fun h => ∏ i, h i = m)

/-- The number of `k`-tuples of positive integers whose product equals `m`. -/
@[expose] def prodTupleCount (k m : ℕ) : ℕ :=
  (prodTuples k m).card

/-- Any tuple of positive integers multiplying to `m ≥ 1` belongs to `prodTuples k m`. -/
theorem mem_prodTuples_of_prod_eq {k m : ℕ} (hm : 1 ≤ m) {h : Fin k → ℕ}
    (hpos : ∀ i, 1 ≤ h i) (hprod : ∏ i, h i = m) :
    h ∈ prodTuples k m := by
  simp only [prodTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun i => ⟨hpos i, ?_⟩, hprod⟩
  have hdvd : h i ∣ m := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem h (Finset.mem_univ i)
  exact Nat.le_of_dvd (by omega) hdvd

/-- The number of `k`-tuples of positive integers multiplying to `m ≥ 1` is at most
`m.divisors.card ^ (k - 1)`. -/
theorem prodTupleCount_le_card_divisors_pow (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    prodTupleCount k m ≤ m.divisors.card ^ (k - 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  clear hk
  simp only [Nat.add_sub_cancel]
  induction k' generalizing m with
  | zero =>
    simp only [pow_zero, prodTupleCount]
    have hsub : prodTuples 1 m ⊆ {fun _ : Fin 1 => m} := by
      intro h hh
      simp only [Finset.mem_singleton]
      simp only [prodTuples, Finset.mem_filter, Fin.prod_univ_one] at hh
      funext i
      rw [Fin.eq_zero i]
      exact hh.2
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ k' ih =>
    simp only [prodTupleCount]
    let f : (Fin (k' + 2) → ℕ) → Σ _ : ℕ, (Fin (k' + 1) → ℕ) :=
      fun h => ⟨h 0, fun i => h i.succ⟩
    have hf_inj : Set.InjOn f (prodTuples (k' + 2) m : Set (Fin (k' + 2) → ℕ)) := by
      intro h₁ _ h₂ _ heq
      have h0 : h₁ 0 = h₂ 0 := congrArg Sigma.fst heq
      have htail : (fun i : Fin (k' + 1) => h₁ i.succ) = (fun i : Fin (k' + 1) => h₂ i.succ) := by
        have := (Sigma.mk.inj_iff.mp heq).2
        simpa using this
      funext i
      exact Fin.cases h0 (fun j => congrFun htail j) i
    have hf_maps :
        Set.MapsTo f (prodTuples (k' + 2) m : Set (Fin (k' + 2) → ℕ))
          (m.divisors.sigma (fun d => prodTuples (k' + 1) (m / d)) :
            Set (Σ _ : ℕ, (Fin (k' + 1) → ℕ))) := by
      intro h hh
      simp only [Finset.mem_coe, prodTuples, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_Icc] at hh
      have hprod : h 0 * ∏ i : Fin (k' + 1), h i.succ = m := by
        simpa only [Fin.prod_univ_succ] using hh.2
      have h0pos : 0 < h 0 := by have := (hh.1 0).1; omega
      have hdvd : h 0 ∣ m := ⟨∏ i : Fin (k' + 1), h i.succ, hprod.symm⟩
      have hdiv_eq : ∏ i : Fin (k' + 1), h i.succ = m / h 0 := by
        rw [← hprod, Nat.mul_div_cancel_left _ h0pos]
      have hqpos : 1 ≤ m / h 0 := by
        have h1 : 0 < m / h 0 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) h0pos
        omega
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors]
      refine ⟨⟨hdvd, by omega⟩, ?_⟩
      exact mem_prodTuples_of_prod_eq hqpos (fun i => (hh.1 i.succ).1) hdiv_eq
    have hcard_le :
        (prodTuples (k' + 2) m).card ≤
          (m.divisors.sigma (fun d => prodTuples (k' + 1) (m / d))).card :=
      Finset.card_le_card_of_injOn f hf_maps hf_inj
    calc
      (prodTuples (k' + 2) m).card
        ≤ ∑ d ∈ m.divisors, (prodTuples (k' + 1) (m / d)).card := by
          simpa only [Finset.card_sigma] using hcard_le
      _ ≤ ∑ d ∈ m.divisors, (m / d).divisors.card ^ k' := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd' := Nat.mem_divisors.mp hd
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd'.1 (by omega)
          have hq1 : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd'.1) hdpos
          exact ih (m / d) hq1
      _ ≤ ∑ _d ∈ m.divisors, m.divisors.card ^ k' := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd' := Nat.mem_divisors.mp hd
          have hsub : (m / d).divisors ⊆ m.divisors :=
            Nat.divisors_subset_of_dvd (by omega) (Nat.div_dvd_of_dvd hd'.1)
          exact Nat.pow_le_pow_left (Finset.card_le_card hsub) k'
      _ = m.divisors.card ^ (k' + 1) := by
          rw [Finset.sum_const, smul_eq_mul, pow_succ']

/-- Explicit multiplicative tuple-count bound constant `C_{k,ε}`. -/
@[expose] noncomputable def prodTupleBoundConst (k : ℕ) (ε : ℝ) : ℝ :=
  if k ≤ 1 then 1 else divisorBoundConst (ε / ((k - 1 : ℕ) : ℝ)) ^ (k - 1)

/-- The explicit tuple-count bound constant satisfies `1 ≤ prodTupleBoundConst k ε`. -/
theorem one_le_prodTupleBoundConst (k : ℕ) (ε : ℝ) : 1 ≤ prodTupleBoundConst k ε := by
  unfold prodTupleBoundConst
  split_ifs
  · exact le_rfl
  · exact one_le_pow₀ (one_le_divisorBoundConst _)

/-- The explicit tuple-count bound constant is strictly positive. -/
theorem prodTupleBoundConst_pos (k : ℕ) (ε : ℝ) : 0 < prodTupleBoundConst k ε :=
  lt_of_lt_of_le zero_lt_one (one_le_prodTupleBoundConst k ε)

/-- Explicit divisor-type upper bound for `prodTupleCount k m`: for `k ≥ 1`, `ε > 0`, and `m ≥ 1`,
`prodTupleCount k m ≤ prodTupleBoundConst k ε * m ^ ε`. -/
theorem prodTupleCount_le_prodTupleBoundConst_mul_rpow (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    {m : ℕ} (hm : 1 ≤ m) :
    (prodTupleCount k m : ℝ) ≤ prodTupleBoundConst k ε * (m : ℝ) ^ ε := by
  by_cases hk1 : k ≤ 1
  · have hkeq : k = 1 := by omega
    subst hkeq
    simp only [prodTupleBoundConst, le_rfl, ↓reduceIte]
    have hle : prodTupleCount 1 m ≤ 1 := by
      simpa only [Nat.sub_self, pow_zero] using prodTupleCount_le_card_divisors_pow 1 m le_rfl hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hrpow : (1 : ℝ) ≤ (m : ℝ) ^ ε := Real.one_le_rpow hm1 hε.le
    calc
      (prodTupleCount 1 m : ℝ) ≤ 1 := by exact_mod_cast hle
      _ ≤ 1 * (m : ℝ) ^ ε := by linarith
  · simp only [prodTupleBoundConst, hk1, ↓reduceIte]
    have hksub_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < k - 1 by omega)
    have hbound :=
      card_divisors_le_divisorBoundConst_mul_rpow (div_pos hε hksub_pos) hm
    have hcast : (prodTupleCount k m : ℝ) ≤ (m.divisors.card : ℝ) ^ (k - 1) := by
      exact_mod_cast prodTupleCount_le_card_divisors_pow k m hk hm
    have hpow : (m.divisors.card : ℝ) ^ (k - 1) ≤
        (divisorBoundConst (ε / ((k - 1 : ℕ) : ℝ)) *
          (m : ℝ) ^ (ε / ((k - 1 : ℕ) : ℝ))) ^ (k - 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hbound (k - 1)
    have hsimp :
        (divisorBoundConst (ε / ((k - 1 : ℕ) : ℝ)) *
            (m : ℝ) ^ (ε / ((k - 1 : ℕ) : ℝ))) ^ (k - 1) =
          divisorBoundConst (ε / ((k - 1 : ℕ) : ℝ)) ^ (k - 1) * (m : ℝ) ^ ε := by
      rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg m),
        div_mul_cancel₀ _ hksub_pos.ne']
    exact hcast.trans (hpow.trans_eq hsimp)

/-- Explicit doubly-exponential upper bound on `prodTupleBoundConst k ε` for all `ε > 0`. -/
theorem prodTupleBoundConst_le_exp_exp (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    prodTupleBoundConst k ε ≤ Real.exp (Real.exp ((k : ℝ) + 2 + 3 * (k : ℝ) / ε)) := by
  unfold prodTupleBoundConst
  split_ifs with hk1
  · exact Real.one_le_exp (Real.exp_pos _).le
  · have hksub_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < k - 1 by omega)
    have hksub_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hdiv_le := divisorBoundConst_le_exp_exp (div_pos hε hksub_pos)
    have harg_le : 2 + 3 / (ε / ((k - 1 : ℕ) : ℝ)) ≤ 2 + 3 * (k : ℝ) / ε := by
      have heq : 3 / (ε / ((k - 1 : ℕ) : ℝ)) = 3 * ((k - 1 : ℕ) : ℝ) / ε := by
        field_simp [hε.ne', hksub_pos.ne']
      rw [heq]
      gcongr
    have hk_exp : ((k - 1 : ℕ) : ℝ) ≤ Real.exp (k : ℝ) :=
      hksub_le.trans (by linarith [Real.add_one_le_exp (k : ℝ)])
    calc
      divisorBoundConst (ε / ((k - 1 : ℕ) : ℝ)) ^ (k - 1)
        ≤ (Real.exp (Real.exp (2 + 3 / (ε / ((k - 1 : ℕ) : ℝ))))) ^ (k - 1) :=
          pow_le_pow_left₀ (divisorBoundConst_pos _).le hdiv_le (k - 1)
      _ = Real.exp (((k - 1 : ℕ) : ℝ) * Real.exp (2 + 3 / (ε / ((k - 1 : ℕ) : ℝ)))) :=
          (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp (Real.exp (k : ℝ) * Real.exp (2 + 3 * (k : ℝ) / ε)) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul hk_exp (Real.exp_le_exp.mpr harg_le) (Real.exp_pos _).le
            (Real.exp_pos _).le
      _ = Real.exp (Real.exp ((k : ℝ) + 2 + 3 * (k : ℝ) / ε)) := by
          rw [← Real.exp_add]
          congr 2
          ring

/-- Divisor-type upper bound for `prodTupleCount k m`: for any `k ≥ 1` and `ε > 0`, there is a
constant `C > 0` such that `prodTupleCount k m ≤ C * m ^ ε` for all `m ≥ 1`. -/
theorem sum_prodTupleCount_bound (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → (prodTupleCount k m : ℝ) ≤ C * (m : ℝ) ^ ε :=
  ⟨prodTupleBoundConst k ε, prodTupleBoundConst_pos k ε,
    fun _ hm => prodTupleCount_le_prodTupleBoundConst_mul_rpow k hk hε hm⟩

end PiDisjunctivity.Stoneham
