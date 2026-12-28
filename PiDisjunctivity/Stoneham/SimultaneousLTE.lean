/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Multiplicity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# Simultaneous Lifting-the-Exponent, CRT decomposition, and degree-`d` polynomialization

This module builds the algebraic engine for elementary multi-prime incomplete exponential sum
bounds on `S`-smooth moduli `M`:

1. `basePeriod` and `lte_base_step`: simultaneous base period `t₀` for a finite set `S` of primes
   coprime to `b ≥ 2`, giving exact Lifting-the-Exponent valuation growth
   `multiplicity p (b ^ (t₀ * P) - 1) = multiplicity p (b ^ t₀ - 1) + multiplicity p P` for all
   `p ∈ S` and `P ≥ 1`.
2. `modOne_crt_decomp`: exact modulo-`1` Chinese Remainder partial-fraction decomposition of `a / M`
   for `S`-smooth `M ≥ 1` and `a` coprime to `M`.
3. `simultaneousStep`, `polyTrunc`, and `simultaneous_poly_truncation`: exact choice of
   `P = ∏ p ∈ S, p ^ k_p` with `P ^ (d + 1) ≤ M` so that `(a * b ^ (t₀ * P * z + w)) / M` agrees
   modulo `1` with a rational polynomial `polyTrunc b S d M a w` of degree at most `d`.
4. `scaled_leading_den_eq_prod` and `leading_den_bounds`: exact prime-power factorization of the
   reduced denominator of `d ! * coeff d` and two-sided `M ^ (1 / (d + 1))` bounds on the reduced
   leading-coefficient denominator with explicit positive constants depending only on `b`, `S`, `d`.
-/

public section

namespace PiDisjunctivity.Stoneham

open scoped Nat

/-! ### Base period and simultaneous Lifting-the-Exponent -/

/-- Base period associated to a single prime `p` coprime to `b`: `2` when `p = 2` (ensuring
`4 ∣ b ^ 2 - 1` for odd `b`), and `orderOf (b : ZMod p)` for odd primes `p`. -/
@[expose] noncomputable def primeBasePeriod (b p : ℕ) : ℕ :=
  if p = 2 then 2 else orderOf (b : ZMod p)

/-- Simultaneous base period `t₀` for a finite set `S` of primes coprime to `b`. -/
@[expose] noncomputable def basePeriod (b : ℕ) (S : Finset ℕ) : ℕ :=
  S.lcm (primeBasePeriod b)

/-- Every prime `p` coprime to `b` has positive `primeBasePeriod b p`. -/
theorem primeBasePeriod_pos (b p : ℕ) (hp : p.Prime) (hcop : p.Coprime b) :
    0 < primeBasePeriod b p := by
  unfold primeBasePeriod
  split_ifs with hp2
  · omega
  · have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime b p).mpr hcop.symm
    rw [← hu, orderOf_units]
    exact orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)

/-- The simultaneous base period `basePeriod b S` is strictly positive whenever every `p ∈ S` is
prime and coprime to `b`. -/
theorem basePeriod_pos (b : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) :
    0 < basePeriod b S := by
  rw [Nat.pos_iff_ne_zero, basePeriod, Finset.lcm_ne_zero_iff]
  intro p hpS
  exact (primeBasePeriod_pos b p (hS p hpS).1 (hS p hpS).2).ne'

/-- When `2 ∈ S`, the simultaneous base period `basePeriod b S` is even. -/
theorem even_basePeriod_of_two_mem (b : ℕ) (S : Finset ℕ) (h2 : 2 ∈ S) :
    Even (basePeriod b S) := by
  have hdvd : primeBasePeriod b 2 ∣ basePeriod b S := Finset.dvd_lcm h2
  simp only [primeBasePeriod, ↓reduceIte] at hdvd
  exact even_iff_two_dvd.mpr hdvd

/-- When `2 ∈ S` and `b ≥ 2` is odd, `4 ∣ b ^ basePeriod b S - 1`. -/
theorem four_dvd_pow_basePeriod_sub_one (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (h2 : 2 ∈ S) :
    4 ∣ b ^ basePeriod b S - 1 := by
  obtain ⟨k, hk⟩ := even_basePeriod_of_two_mem b S h2
  have hodd : ¬ 2 ∣ b := by
    intro hdiv
    have hcop := (hS 2 h2).2
    have h21 : 2 ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl 2) hdiv
      rwa [hcop.gcd_eq_one] at this
    omega
  have hsq : b ^ 2 % 4 = 1 := by
    have hmod : b % 2 = 1 := by omega
    have : b = 2 * (b / 2) + 1 := by omega
    rw [this]
    ring_nf
    omega
  have hpow : b ^ basePeriod b S % 4 = 1 := by
    rw [hk, ← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow]
    norm_num
  have h1le : 1 ≤ b ^ basePeriod b S := Nat.one_le_pow _ _ (by omega)
  omega

/-- For every `p ∈ S`, `p ∣ b ^ basePeriod b S - 1`. -/
theorem dvd_pow_basePeriod_sub_one (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) {p : ℕ} (hpS : p ∈ S) :
    p ∣ b ^ basePeriod b S - 1 := by
  by_cases hp2 : p = 2
  · subst hp2
    exact dvd_trans (by norm_num : 2 ∣ 4) (four_dvd_pow_basePeriod_sub_one b hb S hS hpS)
  · have hdvd : orderOf (b : ZMod p) ∣ basePeriod b S := by
      have h : primeBasePeriod b p ∣ basePeriod b S := Finset.dvd_lcm hpS
      simpa only [primeBasePeriod, hp2, ↓reduceIte] using h
    have hpow : ((b : ZMod p) ^ basePeriod b S) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hdvd
    have hcast : ((b ^ basePeriod b S : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      simpa only [Nat.cast_pow, Nat.cast_one] using hpow
    have hmod : b ^ basePeriod b S ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have h1le : 1 ≤ b ^ basePeriod b S := Nat.one_le_pow _ _ (by omega)
    exact (Nat.modEq_iff_dvd' h1le).mp hmod.symm

/-- For every `p ∈ S`, `1 ≤ multiplicity p (b ^ basePeriod b S - 1)`. -/
theorem one_le_multiplicity_basePeriod (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) {p : ℕ} (hpS : p ∈ S) :
    1 ≤ multiplicity p (b ^ basePeriod b S - 1) := by
  have : Fact p.Prime := ⟨(hS p hpS).1⟩
  have ht0 : 0 < basePeriod b S := basePeriod_pos b S hS
  have h1lt : 1 < b ^ basePeriod b S := one_lt_pow₀ (by omega : 1 < b) ht0.ne'
  have hne : b ^ basePeriod b S - 1 ≠ 0 := by omega
  refine (multiplicity_dvd_iff_le hne).mp ?_
  simpa only [pow_one] using dvd_pow_basePeriod_sub_one b hb S hS hpS

/-- When `2 ∈ S`, `2 ≤ multiplicity 2 (b ^ basePeriod b S - 1)`. -/
theorem two_le_multiplicity_basePeriod_two (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (h2 : 2 ∈ S) :
    2 ≤ multiplicity 2 (b ^ basePeriod b S - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ht0 : 0 < basePeriod b S := basePeriod_pos b S hS
  have h1lt : 1 < b ^ basePeriod b S := one_lt_pow₀ (by omega : 1 < b) ht0.ne'
  have hne : b ^ basePeriod b S - 1 ≠ 0 := by omega
  refine (multiplicity_dvd_iff_le hne).mp ?_
  simpa only [show (2 : ℕ) ^ 2 = 4 by norm_num] using
    four_dvd_pow_basePeriod_sub_one b hb S hS h2

/-- **Exact Simultaneous Lifting-the-Exponent (`lte_base_step`)**:
For every prime `p ∈ S` coprime to `b ≥ 2` and every `P ≥ 1`,
`multiplicity p (b ^ (basePeriod b S * P) - 1)` equals
`multiplicity p (b ^ basePeriod b S - 1) + multiplicity p P`. -/
theorem lte_base_step (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) {p : ℕ} (hpS : p ∈ S) {P : ℕ} (hP : 1 ≤ P) :
    multiplicity p (b ^ (basePeriod b S * P) - 1) =
      multiplicity p (b ^ basePeriod b S - 1) + multiplicity p P := by
  have hp : p.Prime := (hS p hpS).1
  have hcop : p.Coprime b := (hS p hpS).2
  have ht0 : 0 < basePeriod b S := basePeriod_pos b S hS
  have : Fact p.Prime := ⟨hp⟩
  have hndvd : ¬ p ∣ b := by
    intro hdiv
    have hd1 : p ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl p) hdiv
      rwa [hcop.gcd_eq_one] at this
    exact hp.not_dvd_one hd1
  by_cases hp2 : p = 2
  · subst hp2
    have heven : Even (basePeriod b S) := even_basePeriod_of_two_mem b S hpS
    have h1 := Nat.multiplicity_pow_two_sub_one (by omega : 1 < b) hndvd ht0.ne' heven
    have h2 := Nat.multiplicity_pow_two_sub_one (by omega : 1 < b) hndvd
      (mul_ne_zero ht0.ne' (by omega : P ≠ 0)) (heven.mul_right P)
    have hmul : multiplicity 2 (basePeriod b S * P) =
        multiplicity 2 (basePeriod b S) + multiplicity 2 P :=
      Nat.multiplicity_mul ht0.ne' (by omega : P ≠ 0)
    omega
  · have hodd : Odd p := hp.odd_of_ne_two hp2
    have h1lt : 1 < b ^ basePeriod b S := one_lt_pow₀ (by omega : 1 < b) ht0.ne'
    have hdvd : p ∣ b ^ basePeriod b S - 1 := dvd_pow_basePeriod_sub_one b hb S hS hpS
    have hndvd_pow : ¬ p ∣ b ^ basePeriod b S := fun h => hndvd (hp.dvd_of_dvd_pow h)
    have hlte := Nat.multiplicity_pow_sub_pow (p := p) hodd h1lt hdvd hndvd_pow (by omega : P ≠ 0)
    simpa only [← pow_mul, one_pow] using hlte

/-! ### `S`-smooth prime-power factorization and exact CRT modulo-1 decomposition -/

/-- Any `S`-smooth positive integer `M` equals `∏ p ∈ S, p ^ M.factorization p`. -/
theorem smooth_eq_prod_prime_pow (S : Finset ℕ) {M : ℕ} (hM : 1 ≤ M)
    (hM_smooth : ∀ p, p.Prime → p ∣ M → p ∈ S) :
    M = ∏ p ∈ S, p ^ M.factorization p := by
  have hM0 : M ≠ 0 := by omega
  have hsub : M.factorization.support ⊆ S := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    exact hM_smooth p hp.1 hp.2.1
  calc
    M = M.factorization.prod (· ^ ·) := (Nat.prod_factorization_pow_eq_self hM0).symm
    _ = ∏ p ∈ M.factorization.support, p ^ M.factorization p := rfl
    _ = ∏ p ∈ S, p ^ M.factorization p := by
      refine Finset.prod_subset hsub ?_
      intro p _ hpnot
      rw [Finsupp.notMem_support_iff.mp hpnot, pow_zero]

private lemma coprime_of_linear_comb {m n : ℕ} {u v : ℤ} (h : (m : ℤ) * u + (n : ℤ) * v = 1) :
    Nat.Coprime u.natAbs n := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd u.natAbs n
  have hgu : (g : ℤ) ∣ u := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have hgn : (g : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hg1 : (g : ℤ) ∣ 1 := by
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_right hgu _) (dvd_mul_of_dvd_left hgn _)
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hg1)

/-- **Exact CRT modulo-1 decomposition (`modOne_crt_decomp`)**:
For any `S`-smooth `M ≥ 1` (with `S` a finite set of primes) and any integer `a` coprime to `M`,
there exist integers `c : ℕ → ℤ` (coprime to `p` whenever `M.factorization p ≠ 0`) and `K : ℤ`
such that `(a : ℚ) / M = ∑ p ∈ S, (c p : ℚ) / p ^ (M.factorization p) + K`. -/
theorem modOne_crt_decomp (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {M : ℕ} (hM : 1 ≤ M)
    (hM_smooth : ∀ p, p.Prime → p ∣ M → p ∈ S) (a : ℤ) (ha : Nat.Coprime a.natAbs M) :
    ∃ c : ℕ → ℤ,
      (∀ p ∈ S, M.factorization p ≠ 0 → Nat.Coprime (c p).natAbs p) ∧
      ∃ K : ℤ, (a : ℚ) / (M : ℚ) =
        ∑ p ∈ S, (c p : ℚ) / ((p : ℚ) ^ M.factorization p) + (K : ℚ) := by
  classical
  induction S using Finset.induction_on generalizing M a with
  | empty =>
    have hM1 : M = 1 := by
      simpa only [Finset.prod_empty] using smooth_eq_prod_prime_pow ∅ hM hM_smooth
    refine ⟨fun _ => 0, fun _ hp => False.elim (Finset.notMem_empty _ hp), a, ?_⟩
    simp only [hM1, Nat.cast_one, div_one, Finset.sum_empty, zero_add]
  | insert q S' hqS' ih =>
    have hq_prime : q.Prime := hS q (Finset.mem_insert_self q S')
    have hS'_prime : ∀ p ∈ S', p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    let e : ℕ := M.factorization q
    let M' : ℕ := ∏ p ∈ S', p ^ M.factorization p
    have hM_eq : M = q ^ e * M' := by
      have hprod := smooth_eq_prod_prime_pow (insert q S') hM hM_smooth
      rwa [Finset.prod_insert hqS'] at hprod
    have hM'_pos : 1 ≤ M' := by
      have hpos : 0 < M' := Finset.prod_pos fun p hp => pow_pos (hS'_prime p hp).pos _
      omega
    have hq_cop_M' : Nat.Coprime q M' := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      refine Nat.Coprime.pow_right _ ?_
      have hne : q ≠ p := fun heq => hqS' (heq ▸ hp)
      exact (Nat.coprime_primes hq_prime (hS'_prime p hp)).mpr hne
    have hqe_cop_M' : Nat.Coprime (q ^ e) M' := hq_cop_M'.pow_left e
    have hM'_smooth : ∀ p, p.Prime → p ∣ M' → p ∈ S' := by
      intro p hp hdvd
      have hmem : p ∈ insert q S' :=
        hM_smooth p hp (by rw [hM_eq]; exact dvd_mul_of_dvd_right hdvd _)
      rcases Finset.mem_insert.mp hmem with rfl | hpS'
      · exfalso
        have hd1 : p ∣ 1 := by
          have := Nat.dvd_gcd (dvd_refl p) hdvd
          rwa [hq_cop_M'.gcd_eq_one] at this
        exact hp.not_dvd_one hd1
      · exact hpS'
    have hM'_fac : ∀ p ∈ S', M'.factorization p = M.factorization p := by
      intro p hpS'
      have hne : p ≠ q := fun heq => hqS' (heq ▸ hpS')
      rw [hM_eq, Nat.factorization_mul (pow_ne_zero e hq_prime.ne_zero) (by omega : M' ≠ 0),
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, hq_prime.factorization]
      simp only [Finsupp.single_apply, hne.symm, ↓reduceIte, smul_zero, zero_add]
    have hbez : ((q ^ e : ℕ) : ℤ) * Nat.gcdA (q ^ e) M' + (M' : ℤ) * Nat.gcdB (q ^ e) M' = 1 := by
      have h := Nat.gcd_eq_gcd_ab (q ^ e) M'
      rw [hqe_cop_M'.gcd_eq_one, Nat.cast_one] at h
      exact h.symm
    let u : ℤ := Nat.gcdA (q ^ e) M'
    let v : ℤ := Nat.gcdB (q ^ e) M'
    have hu_cop : Nat.Coprime u.natAbs M' := coprime_of_linear_comb hbez
    have hv_cop_qe : Nat.Coprime v.natAbs (q ^ e) := by
      apply coprime_of_linear_comb (m := M') (n := q ^ e) (u := v) (v := u)
      linarith
    have ha_cop_M' : Nat.Coprime a.natAbs M' :=
      ha.coprime_dvd_right (by rw [hM_eq]; exact dvd_mul_left _ _)
    have hau_cop : Nat.Coprime (a * u).natAbs M' := by
      rw [Int.natAbs_mul]
      exact ha_cop_M'.mul_left hu_cop
    obtain ⟨c', hc'_cop, K', hK'⟩ := ih hS'_prime hM'_pos hM'_smooth (a * u) hau_cop
    refine ⟨Function.update c' q (a * v), ?_, K', ?_⟩
    · intro p hp hpne
      by_cases hpq : p = q
      · subst hpq
        simp only [Function.update_self, Int.natAbs_mul]
        have hq_dvd_qe : p ∣ p ^ e := dvd_pow_self p hpne
        have hv_cop_p : Nat.Coprime v.natAbs p := hv_cop_qe.coprime_dvd_right hq_dvd_qe
        have ha_cop_p : Nat.Coprime a.natAbs p :=
          ha.coprime_dvd_right (by rw [hM_eq]; exact dvd_mul_of_dvd_left hq_dvd_qe _)
        exact ha_cop_p.mul_left hv_cop_p
      · have hpS' : p ∈ S' := (Finset.mem_insert.mp hp).resolve_left hpq
        rw [Function.update_of_ne hpq]
        exact hc'_cop p hpS' (by rwa [hM'_fac p hpS'])
    · have hqe_ne : ((q : ℚ) ^ e) ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.mpr hq_prime.ne_zero)
      have hM'_ne : (M' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hbezQ : ((q : ℚ) ^ e) * (u : ℚ) + (M' : ℚ) * (v : ℚ) = 1 := by
        exact_mod_cast hbez
      have hsplit : (a : ℚ) / (M : ℚ) =
          ((a * v : ℤ) : ℚ) / ((q : ℚ) ^ e) + ((a * u : ℤ) : ℚ) / (M' : ℚ) := by
        rw [hM_eq]
        push_cast
        field_simp [hqe_ne, hM'_ne]
        linear_combination (a : ℚ) * hbezQ.symm
      rw [hsplit, hK', Finset.sum_insert hqS', Function.update_self]
      have hsum_eq :
          ∑ p ∈ S', (Function.update c' q (a * v) p : ℚ) / ((p : ℚ) ^ M.factorization p) =
          ∑ p ∈ S', (c' p : ℚ) / ((p : ℚ) ^ M'.factorization p) := by
        refine Finset.sum_congr rfl fun p hpS' => ?_
        have hpq : p ≠ q := fun heq => hqS' (heq ▸ hpS')
        rw [Function.update_of_ne hpq, hM'_fac p hpS']
      rw [hsum_eq, add_assoc]

/-! ### Simultaneous prime-power step `P`, `stepDelta`, and degree-`d` polynomial truncation -/

/-- Exact prime exponent `k_p = ⌈e_p / (d + 1)⌉ - v_p(b ^ t₀ - 1)` for the simultaneous step `P`. -/
@[expose] noncomputable def stepExp (b : ℕ) (S : Finset ℕ) (d M p : ℕ) : ℕ :=
  (M.factorization p + d) / (d + 1) - multiplicity p (b ^ basePeriod b S - 1)

/-- Simultaneous prime-power step `P = ∏ p ∈ S, p ^ stepExp b S d M p`. -/
@[expose] noncomputable def simultaneousStep (b : ℕ) (S : Finset ℕ) (d M : ℕ) : ℕ :=
  ∏ p ∈ S, p ^ stepExp b S d M p

/-- Increment `Δ = b ^ (t₀ * P) - 1` associated to the simultaneous step `P`. -/
@[expose] noncomputable def stepDelta (b : ℕ) (S : Finset ℕ) (d M : ℕ) : ℕ :=
  b ^ (basePeriod b S * simultaneousStep b S d M) - 1

/-- The simultaneous step `P` is strictly positive whenever all elements of `S` are prime. -/
theorem simultaneousStep_pos (b : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (d M : ℕ) :
    0 < simultaneousStep b S d M :=
  Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _

private lemma mul_stepExp_le (e d α : ℕ) (hα : 1 ≤ α) :
    (d + 1) * ((e + d) / (d + 1) - α) ≤ e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · have h0 : (0 + d) / (d + 1) = 0 := Nat.div_eq_of_lt (by omega)
    rw [h0, Nat.zero_sub, mul_zero]
  · have hdiv : (e + d) / (d + 1) = (e - 1) / (d + 1) + 1 := by
      have : e + d = (e - 1) + (d + 1) := by omega
      rw [this, Nat.add_div_right _ (Nat.succ_pos d)]
    have hle : (e + d) / (d + 1) - α ≤ (e - 1) / (d + 1) := by
      rw [hdiv]
      exact (Nat.sub_le_sub_left hα _).trans (by rw [Nat.add_sub_cancel])
    calc
      (d + 1) * ((e + d) / (d + 1) - α) ≤ (d + 1) * ((e - 1) / (d + 1)) :=
        Nat.mul_le_mul_left (d + 1) hle
      _ ≤ e - 1 := Nat.mul_div_le (e - 1) (d + 1)
      _ ≤ e := Nat.sub_le e 1

private lemma le_mul_ceil_div (e d : ℕ) : e ≤ (d + 1) * ((e + d) / (d + 1)) := by
  have hmod : (e + d) % (d + 1) < d + 1 := Nat.mod_lt _ (Nat.succ_pos d)
  have hdm : (d + 1) * ((e + d) / (d + 1)) + (e + d) % (d + 1) = e + d :=
    Nat.div_add_mod (e + d) (d + 1)
  omega

/-- Exact upper bound `P ^ (d + 1) ≤ M` (with constant `1`) on the simultaneous step `P`. -/
theorem simultaneousStep_pow_le (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (d : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (hM_smooth : ∀ p, p.Prime → p ∣ M → p ∈ S) :
    simultaneousStep b S d M ^ (d + 1) ≤ M := by
  calc
    simultaneousStep b S d M ^ (d + 1)
      = ∏ p ∈ S, (p ^ stepExp b S d M p) ^ (d + 1) := by
        rw [simultaneousStep, Finset.prod_pow]
    _ = ∏ p ∈ S, p ^ ((d + 1) * stepExp b S d M p) := by
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [← pow_mul, mul_comm]
    _ ≤ ∏ p ∈ S, p ^ M.factorization p := by
        refine Finset.prod_le_prod fun p hp => ?_
        exact Nat.pow_le_pow_right (hS p hp).1.pos
          (mul_stepExp_le (M.factorization p) d _ (one_le_multiplicity_basePeriod b hb S hS hp))
    _ = M := (smooth_eq_prod_prime_pow S hM hM_smooth).symm

/-- Real-power form of `simultaneousStep_pow_le`: `P ≤ M ^ (1 / (d + 1))`. -/
theorem simultaneousStep_le_rpow (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (d : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (hM_smooth : ∀ p, p.Prime → p ∣ M → p ∈ S) :
    (simultaneousStep b S d M : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) := by
  have hpow : ((simultaneousStep b S d M : ℝ) ^ (d + 1)) ≤ (M : ℝ) := by
    exact_mod_cast simultaneousStep_pow_le b hb S hS d hM hM_smooth
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have h1 : ((simultaneousStep b S d M : ℝ) ^ ((d : ℝ) + 1)) ≤ (M : ℝ) := by
    simpa only [show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
      using hpow
  calc
    (simultaneousStep b S d M : ℝ)
      = ((simultaneousStep b S d M : ℝ) ^ ((d : ℝ) + 1)) ^ ((1 : ℝ) / ((d : ℝ) + 1)) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hd1.ne', Real.rpow_one]
    _ ≤ (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) h1 (by positivity)

private lemma multiplicity_prod_prime_pow (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (f : ℕ → ℕ)
    {p : ℕ} (hpS : p ∈ S) :
    multiplicity p (∏ q ∈ S, q ^ f q) = f p := by
  classical
  have : Fact p.Prime := ⟨hS p hpS⟩
  have hprod_ne : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) → ∏ q ∈ T, q ^ f q ≠ 0 := fun T hT =>
    (Finset.prod_pos fun q hq => pow_pos (hT q hq).pos _).ne'
  have haux : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) →
      multiplicity p (∏ q ∈ T, q ^ f q) = ∑ q ∈ T, multiplicity p (q ^ f q) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.prod_empty, Finset.sum_empty, multiplicity_one_right]
    | insert r T' hr ih =>
      intro hT
      have hrp : r.Prime := hT r (Finset.mem_insert_self r T')
      have hT' : ∀ q ∈ T', q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hr, Finset.sum_insert hr,
        Nat.multiplicity_mul (pow_ne_zero (f r) hrp.ne_zero) (hprod_ne T' hT'), ih hT']
  rw [haux S hS, Finset.sum_eq_single p]
  · exact Nat.multiplicity_prime_pow (f p)
  · intro q hqS hqp
    have hq_prime : q.Prime := hS q hqS
    apply multiplicity_eq_zero_of_not_dvd
    intro hdvd
    have hqp' : p ∣ q := (hS p hpS).dvd_of_dvd_pow hdvd
    exact hqp ((hq_prime.dvd_iff_eq (hS p hpS).ne_one).mp hqp')
  · intro hpnot
    exact absurd hpS hpnot

/-- Exact `p`-adic valuation of the simultaneous step `P` at each `p ∈ S`. -/
theorem multiplicity_simultaneousStep (b : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (d M : ℕ) {p : ℕ} (hpS : p ∈ S) :
    multiplicity p (simultaneousStep b S d M) = stepExp b S d M p :=
  multiplicity_prod_prime_pow S hS (stepExp b S d M) hpS

/-- Exact `p`-adic valuation of `stepDelta b S d M = b ^ (t₀ * P) - 1` at each `p ∈ S`. -/
theorem multiplicity_stepDelta (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (d M : ℕ) {p : ℕ} (hpS : p ∈ S) :
    multiplicity p (stepDelta b S d M) =
      max (multiplicity p (b ^ basePeriod b S - 1)) ((M.factorization p + d) / (d + 1)) := by
  have hPpos : 1 ≤ simultaneousStep b S d M :=
    simultaneousStep_pos b S (fun q hq => (hS q hq).1) d M
  rw [stepDelta, lte_base_step b hb S hS hpS hPpos,
    multiplicity_simultaneousStep b S (fun q hq => (hS q hq).1) d M hpS, stepExp]
  omega

/-- Every power `j ≥ d + 1` of `stepDelta b S d M` is divisible by `M`. -/
theorem dvd_stepDelta_pow (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (d : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (hM_smooth : ∀ p, p.Prime → p ∣ M → p ∈ S) {j : ℕ} (hj : d + 1 ≤ j) :
    M ∣ stepDelta b S d M ^ j := by
  have ht0 : 0 < basePeriod b S := basePeriod_pos b S hS
  have hPpos : 0 < simultaneousStep b S d M :=
    simultaneousStep_pos b S (fun q hq => (hS q hq).1) d M
  have hΔ_pos : 0 < stepDelta b S d M := by
    have h1lt : 1 < b ^ (basePeriod b S * simultaneousStep b S d M) :=
      one_lt_pow₀ (by omega : 1 < b) (mul_pos ht0 hPpos).ne'
    rw [stepDelta]
    omega
  have hΔj_ne : stepDelta b S d M ^ j ≠ 0 := pow_ne_zero j hΔ_pos.ne'
  rw [← Nat.factorization_le_iff_dvd (by omega) hΔj_ne]
  intro p
  by_cases hp : p.Prime
  · by_cases hpdvd : p ∣ M
    · have hpS : p ∈ S := hM_smooth p hp hpdvd
      have : Fact p.Prime := ⟨hp⟩
      rw [← Nat.multiplicity_eq_factorization (n := stepDelta b S d M ^ j) hp,
        Nat.multiplicity_pow, multiplicity_stepDelta b hb S hS d M hpS]
      calc
        M.factorization p ≤ (d + 1) * ((M.factorization p + d) / (d + 1)) :=
          le_mul_ceil_div _ d
        _ ≤ (d + 1) * max (multiplicity p (b ^ basePeriod b S - 1))
              ((M.factorization p + d) / (d + 1)) :=
          Nat.mul_le_mul_left _ (le_max_right _ _)
        _ ≤ j * max (multiplicity p (b ^ basePeriod b S - 1))
              ((M.factorization p + d) / (d + 1)) :=
          Nat.mul_le_mul_right _ hj
    · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

/-- The `j`-th rational binomial polynomial `X (X - 1) ⋯ (X - j + 1) / j!`. -/
@[expose] noncomputable def binomPoly (j : ℕ) : Polynomial ℚ :=
  Polynomial.C ((j ! : ℚ)⁻¹) * descPochhammer ℚ j

/-- Evaluating `binomPoly j` at a natural number `z` yields `(z.choose j : ℚ)`. -/
theorem binomPoly_eval_nat (j z : ℕ) : (binomPoly j).eval (z : ℚ) = (z.choose j : ℚ) := by
  rw [binomPoly, Polynomial.eval_mul, Polynomial.eval_C,
    Nat.cast_choose_eq_descPochhammer_div ℚ z j, div_eq_inv_mul]

/-- The degree of `binomPoly j` is exactly `j`. -/
theorem binomPoly_natDegree (j : ℕ) : (binomPoly j).natDegree = j := by
  have hc : ((j ! : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  rw [binomPoly, Polynomial.natDegree_C_mul hc, descPochhammer_natDegree]

/-- The leading (`j`-th) coefficient of `binomPoly j` is `(j !)⁻¹`. -/
theorem binomPoly_coeff_self (j : ℕ) : (binomPoly j).coeff j = (j ! : ℚ)⁻¹ := by
  rw [binomPoly, Polynomial.coeff_C_mul]
  have hlead : (descPochhammer ℚ j).coeff j = 1 := by
    have hmon := monic_descPochhammer ℚ j
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff, descPochhammer_natDegree] at hmon
    exact hmon
  rw [hlead, mul_one]

/-- Degree-`d` rational polynomial approximating `(a * b ^ (t₀ * P * z + w)) / M` modulo `1`. -/
@[expose] noncomputable def polyTrunc (b : ℕ) (S : Finset ℕ) (d M : ℕ) (a : ℤ) (w : ℕ) :
    Polynomial ℚ :=
  Polynomial.C ((a : ℚ) * (b : ℚ) ^ w / (M : ℚ)) *
    ∑ j ∈ Finset.range (d + 1),
      Polynomial.C ((stepDelta b S d M : ℚ) ^ j) * binomPoly j

/-- The truncated polynomial `polyTrunc b S d M a w` has degree at most `d`. -/
theorem polyTrunc_natDegree_le (b : ℕ) (S : Finset ℕ) (d M : ℕ) (a : ℤ) (w : ℕ) :
    (polyTrunc b S d M a w).natDegree ≤ d := by
  rw [polyTrunc]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [binomPoly_natDegree]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)

/-- Exact formula for the degree-`d` coefficient of `polyTrunc b S d M a w`. -/
theorem polyTrunc_coeff_top (b : ℕ) (S : Finset ℕ) (d M : ℕ) (a : ℤ) (w : ℕ) :
    (polyTrunc b S d M a w).coeff d =
      ((a : ℚ) * (b : ℚ) ^ w * (stepDelta b S d M : ℚ) ^ d) / ((M : ℚ) * (d ! : ℚ)) := by
  rw [polyTrunc, Polynomial.coeff_C_mul]
  have hsum : (∑ j ∈ Finset.range (d + 1),
      Polynomial.C ((stepDelta b S d M : ℚ) ^ j) * binomPoly j).coeff d =
      ∑ j ∈ Finset.range (d + 1),
        (Polynomial.C ((stepDelta b S d M : ℚ) ^ j) * binomPoly j).coeff d :=
    map_sum (Polynomial.lcoeff ℚ d) _ _
  rw [hsum, Finset.sum_range_succ]
  have hzero : ∑ j ∈ Finset.range d,
      (Polynomial.C ((stepDelta b S d M : ℚ) ^ j) * binomPoly j).coeff d = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
    rw [binomPoly_natDegree]
    exact Finset.mem_range.mp hj
  rw [hzero, zero_add, Polynomial.coeff_C_mul, binomPoly_coeff_self]
  ring

/-- Multiplying the degree-`d` coefficient of `polyTrunc` by `d !` cancels the factorial
completely, yielding `(a * b ^ w * Δ ^ d) / M`. -/
theorem factorial_mul_polyTrunc_coeff_top (b : ℕ) (S : Finset ℕ) (d M : ℕ) (a : ℤ) (w : ℕ) :
    (d ! : ℚ) * (polyTrunc b S d M a w).coeff d =
      ((a : ℚ) * (b : ℚ) ^ w * (stepDelta b S d M : ℚ) ^ d) / (M : ℚ) := by
  have hdf : (d ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [polyTrunc_coeff_top]
  field_simp [hdf]

/-- **Simultaneous degree-`d` polynomial truncation (`simultaneous_poly_truncation`)**:
For every `z, w : ℕ`, the progression `(a * b ^ (t₀ * P * z + w)) / M` agrees modulo `1` with
`(polyTrunc b S d M a w).eval (z : ℚ)`. -/
theorem simultaneous_poly_truncation (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (d : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (hM_smooth : ∀ p, p.Prime → p ∣ M → p ∈ S) (a : ℤ) (w z : ℕ) :
    ∃ K : ℤ,
      ((a : ℚ) * (b : ℚ) ^ (basePeriod b S * simultaneousStep b S d M * z + w)) / (M : ℚ) =
        (polyTrunc b S d M a w).eval (z : ℚ) + (K : ℚ) := by
  let t₀ := basePeriod b S
  let P := simultaneousStep b S d M
  let Δ := stepDelta b S d M
  have h1le : 1 ≤ b ^ (t₀ * P) := Nat.one_le_pow _ _ (by omega)
  have hbase : b ^ (t₀ * P) = Δ + 1 := by
    change b ^ (t₀ * P) = b ^ (t₀ * P) - 1 + 1
    exact (Nat.sub_add_cancel h1le).symm
  have hbinom : b ^ (t₀ * P * z) = ∑ j ∈ Finset.range (z + 1), Δ ^ j * z.choose j := by
    rw [pow_mul, hbase, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [one_pow, mul_one, Nat.cast_id]
  have htrunc_nat : ∃ q : ℕ,
      b ^ (t₀ * P * z) = (∑ j ∈ Finset.range (d + 1), Δ ^ j * z.choose j) + M * q := by
    by_cases hzd : z ≤ d
    · refine ⟨0, ?_⟩
      rw [mul_zero, add_zero, hbinom]
      refine Finset.sum_subset (Finset.range_mono (by omega : z + 1 ≤ d + 1)) ?_
      intro j _ hjnot
      have hgt : z < j := by
        rw [Finset.mem_range] at hjnot
        omega
      rw [Nat.choose_eq_zero_of_lt hgt, mul_zero]
    · have hsplit : Finset.range (z + 1) = Finset.range (d + 1) ∪ Finset.Ico (d + 1) (z + 1) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range (d + 1)) (Finset.Ico (d + 1) (z + 1)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_range] at hj1
        rw [Finset.mem_Ico] at hj2
        omega
      have htail_dvd : M ∣ ∑ j ∈ Finset.Ico (d + 1) (z + 1), Δ ^ j * z.choose j := by
        refine Finset.dvd_sum fun j hj => ?_
        exact dvd_mul_of_dvd_left
          (dvd_stepDelta_pow b hb S hS d hM hM_smooth (Finset.mem_Ico.mp hj).1) _
      obtain ⟨q, hq⟩ := htail_dvd
      refine ⟨q, ?_⟩
      rw [hbinom, hsplit, Finset.sum_union hdisj, hq]
  obtain ⟨q, hq⟩ := htrunc_nat
  refine ⟨a * (b : ℤ) ^ w * (q : ℤ), ?_⟩
  have hM_ne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heval : (polyTrunc b S d M a w).eval (z : ℚ) =
      ((a : ℚ) * (b : ℚ) ^ w / (M : ℚ)) *
        ∑ j ∈ Finset.range (d + 1), (Δ : ℚ) ^ j * (z.choose j : ℚ) := by
    rw [polyTrunc, Polynomial.eval_mul, Polynomial.eval_C,
      show (∑ j ∈ Finset.range (d + 1),
        Polynomial.C ((stepDelta b S d M : ℚ) ^ j) * binomPoly j).eval (z : ℚ) =
        ∑ j ∈ Finset.range (d + 1),
          (Polynomial.C ((stepDelta b S d M : ℚ) ^ j) * binomPoly j).eval (z : ℚ) from
        map_sum (Polynomial.evalRingHom (z : ℚ)) _ _]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, binomPoly_eval_nat]
  have hqQ : (b : ℚ) ^ (t₀ * P * z) =
      (∑ j ∈ Finset.range (d + 1), (Δ : ℚ) ^ j * (z.choose j : ℚ)) + (M : ℚ) * (q : ℚ) := by
    exact_mod_cast hq
  rw [heval, pow_add, hqQ]
  push_cast
  field_simp [hM_ne]

/-! ### Exact leading-coefficient denominator factorization and `M ^ (1 / (d + 1))` bounds -/

/-- Explicit positive constant `∏ p ∈ S, p ^ max (v_p(b ^ t₀ - 1)) d` governing the lower bound on
the reduced leading-coefficient denominator, depending only on `b`, `S`, and `d`. -/
@[expose] noncomputable def leadingDenLowerFactor (b : ℕ) (S : Finset ℕ) (d : ℕ) : ℕ :=
  ∏ p ∈ S, p ^ max (multiplicity p (b ^ basePeriod b S - 1)) d

/-- The lower-bound constant `leadingDenLowerFactor b S d` is strictly positive. -/
theorem leadingDenLowerFactor_pos (b : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (d : ℕ) :
    0 < leadingDenLowerFactor b S d :=
  Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _

private lemma rat_div_den_eq (n : ℤ) {m : ℕ} (hm : m ≠ 0) :
    ((n : ℚ) / (m : ℚ)).den = m / Nat.gcd n.natAbs m := by
  set q : ℚ := (n : ℚ) / (m : ℚ)
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hqdenQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcrossQ : (n : ℚ) * (q.den : ℚ) = (q.num : ℚ) * (m : ℚ) := by
    have hqeq : (q.num : ℚ) / (q.den : ℚ) = (n : ℚ) / (m : ℚ) := Rat.num_div_den q
    field_simp [hmQ, hqdenQ] at hqeq
    linarith
  have hcrossZ : n * (q.den : ℤ) = q.num * (m : ℤ) := by exact_mod_cast hcrossQ
  have hcrossN : n.natAbs * q.den = q.num.natAbs * m := by
    have h := congrArg Int.natAbs hcrossZ
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
  set g := Nat.gcd n.natAbs m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs (Nat.pos_of_ne_zero hm)
  have hdiv : (n.natAbs / g) * q.den = q.num.natAbs * (m / g) := by
    have h1 : g * ((n.natAbs / g) * q.den) = g * (q.num.natAbs * (m / g)) := by
      calc
        g * ((n.natAbs / g) * q.den) = (g * (n.natAbs / g)) * q.den := by ring
        _ = n.natAbs * q.den := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
        _ = q.num.natAbs * m := hcrossN
        _ = q.num.natAbs * (g * (m / g)) := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
        _ = g * (q.num.natAbs * (m / g)) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1
  have hcop1 : Nat.Coprime (n.natAbs / g) (m / g) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have hdvd1 : q.den ∣ m / g := by
    refine q.reduced.symm.dvd_of_dvd_mul_left ?_
    exact ⟨n.natAbs / g, by linarith⟩
  have hdvd2 : m / g ∣ q.den := by
    refine hcop1.symm.dvd_of_dvd_mul_left ?_
    exact ⟨q.num.natAbs, by linarith⟩
  exact Nat.dvd_antisymm hdvd1 hdvd2

private lemma rat_div_nat_den_dvd (q : ℚ) {k : ℕ} (hk : 0 < k) :
    q.den ∣ (q / (k : ℚ)).den ∧ (q / (k : ℚ)).den ∣ k * q.den := by
  have heq : q / (k : ℚ) = (q.num : ℚ) / ((q.den * k : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [div_div, Nat.cast_mul]
  rw [heq, rat_div_den_eq q.num (mul_ne_zero q.den_nz hk.ne')]
  have hgcd : Nat.gcd q.num.natAbs (q.den * k) = Nat.gcd q.num.natAbs k := by
    rw [Nat.gcd_comm, Nat.gcd_comm q.num.natAbs k, mul_comm]
    exact q.reduced.symm.gcd_mul_right_cancel k
  rw [hgcd, Nat.mul_div_assoc q.den (Nat.gcd_dvd_right q.num.natAbs k)]
  refine ⟨dvd_mul_right _ _, ?_⟩
  rw [mul_comm k q.den]
  exact mul_dvd_mul_left q.den (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right q.num.natAbs k))

/-- Exact prime-power factorization of the reduced denominator of
`d ! * (polyTrunc b S d M a w).coeff d`. -/
theorem scaled_leading_den_eq_prod (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (d : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (hM_smooth : ∀ p, p.Prime → p ∣ M → p ∈ S) (a : ℤ) (ha : Nat.Coprime a.natAbs M) (w : ℕ) :
    ((d ! : ℚ) * (polyTrunc b S d M a w).coeff d).den =
      ∏ p ∈ S, p ^ (M.factorization p - d * multiplicity p (stepDelta b S d M)) := by
  let Δ := stepDelta b S d M
  let N : ℤ := a * (b : ℤ) ^ w * (Δ : ℤ) ^ d
  have hM0 : M ≠ 0 := by omega
  have hq : (d ! : ℚ) * (polyTrunc b S d M a w).coeff d = (N : ℚ) / (M : ℚ) := by
    rw [factorial_mul_polyTrunc_coeff_top]
    simp only [N]
    push_cast
    rfl
  rw [hq, rat_div_den_eq N hM0]
  set g := Nat.gcd N.natAbs M
  have hg_dvd : g ∣ M := Nat.gcd_dvd_right N.natAbs M
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right N.natAbs (by omega)
  have hQ_pos : 1 ≤ M / g := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd) hg_pos
  have hQ_dvd : M / g ∣ M := Nat.div_dvd_of_dvd hg_dvd
  have hQ_smooth : ∀ p, p.Prime → p ∣ M / g → p ∈ S := fun p hp hd =>
    hM_smooth p hp (dvd_trans hd hQ_dvd)
  rw [smooth_eq_prod_prime_pow S hQ_pos hQ_smooth]
  refine Finset.prod_congr rfl fun p hpS => ?_
  have hp : p.Prime := (hS p hpS).1
  have hcop_b : p.Coprime b := (hS p hpS).2
  have : Fact p.Prime := ⟨hp⟩
  by_cases he0 : M.factorization p = 0
  · have hQ_fac0 : (M / g).factorization p = 0 := by
      have hle : (M / g).factorization p ≤ M.factorization p :=
        (Nat.factorization_le_iff_dvd (by omega) hM0).mpr hQ_dvd p
      omega
    rw [hQ_fac0, he0, Nat.zero_sub]
  · have hp_dvd_M : p ∣ M := (hp.dvd_iff_one_le_factorization hM0).mpr (by omega)
    have ha_cop_p : Nat.Coprime a.natAbs p := ha.coprime_dvd_right hp_dvd_M
    have ha_ne : a.natAbs ≠ 0 := by
      intro h0
      rw [h0, Nat.coprime_zero_left] at ha_cop_p
      exact hp.ne_one ha_cop_p
    have ht0 : 0 < basePeriod b S := basePeriod_pos b S hS
    have hPpos : 0 < simultaneousStep b S d M :=
      simultaneousStep_pos b S (fun q hq => (hS q hq).1) d M
    have hΔ_ne : Δ ≠ 0 := by
      have h1lt : 1 < b ^ (basePeriod b S * simultaneousStep b S d M) :=
        one_lt_pow₀ (by omega : 1 < b) (mul_pos ht0 hPpos).ne'
      change b ^ (basePeriod b S * simultaneousStep b S d M) - 1 ≠ 0
      omega
    have hN_abs : N.natAbs = a.natAbs * b ^ w * Δ ^ d := by
      simp only [N, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have hN_ne : N.natAbs ≠ 0 := by
      rw [hN_abs]
      exact mul_ne_zero (mul_ne_zero ha_ne (pow_ne_zero w (by omega))) (pow_ne_zero d hΔ_ne)
    have hN_mult : multiplicity p N.natAbs = d * multiplicity p Δ := by
      rw [hN_abs,
        Nat.multiplicity_mul (mul_ne_zero ha_ne (pow_ne_zero w (by omega))) (pow_ne_zero d hΔ_ne),
        Nat.multiplicity_mul ha_ne (pow_ne_zero w (by omega)),
        Nat.multiplicity_pow Δ d]
      have hma : multiplicity p a.natAbs = 0 := by
        apply multiplicity_eq_zero_of_not_dvd
        intro hdiv
        have hd1 : p ∣ 1 := by
          have := Nat.dvd_gcd hdiv (dvd_refl p)
          rwa [ha_cop_p.gcd_eq_one] at this
        exact hp.not_dvd_one hd1
      have hmb : multiplicity p (b ^ w) = 0 := by
        apply multiplicity_eq_zero_of_not_dvd
        intro hdiv
        have hpb : p ∣ b := hp.dvd_of_dvd_pow hdiv
        have hd1 : p ∣ 1 := by
          have := Nat.dvd_gcd (dvd_refl p) hpb
          rwa [hcop_b.gcd_eq_one] at this
        exact hp.not_dvd_one hd1
      rw [hma, hmb, zero_add, zero_add]
    have hN_fac_eq : N.natAbs.factorization p = d * multiplicity p Δ := by
      rw [← Nat.multiplicity_eq_factorization hp, hN_mult]
    have hg_fac : g.factorization p = min (d * multiplicity p Δ) (M.factorization p) := by
      change (Nat.gcd N.natAbs M).factorization p = _
      rw [Nat.factorization_gcd hN_ne hM0, Finsupp.inf_apply, hN_fac_eq]
    have hdiv_fac : (M / g).factorization p = M.factorization p - g.factorization p := by
      rw [Nat.factorization_div hg_dvd, Finsupp.tsub_apply]
    rw [hdiv_fac, hg_fac]
    congr 1
    dsimp only [Δ]
    omega

private lemma mul_sub_le_self (e d v : ℕ) (h : e ≤ (d + 1) * v) :
    (d + 1) * (e - d * v) ≤ e := by
  by_cases hle : e ≤ d * v
  · rw [Nat.sub_eq_zero_of_le hle, mul_zero]
    exact Nat.zero_le e
  · have hlt : d * v ≤ e := Nat.le_of_not_ge hle
    have heq : (d + 1) * (e - d * v) + d * ((d + 1) * v) = e + d * e := by
      zify [hlt]
      ring
    have hd : d * e ≤ d * ((d + 1) * v) := Nat.mul_le_mul_left d h
    omega

private lemma le_mul_sub_add_max (e d α : ℕ) :
    e ≤ (d + 1) * ((e - d * max α ((e + d) / (d + 1))) + max α d) := by
  set m := (e + d) / (d + 1)
  have hm_ge : e ≤ (d + 1) * m := le_mul_ceil_div e d
  have hm_le : (d + 1) * m ≤ e + d := Nat.mul_div_le (e + d) (d + 1)
  by_cases hαm : m ≤ α
  · rw [max_eq_left hαm]
    calc
      e ≤ (d + 1) * m := hm_ge
      _ ≤ (d + 1) * α := Nat.mul_le_mul_left (d + 1) hαm
      _ ≤ (d + 1) * max α d := Nat.mul_le_mul_left (d + 1) (le_max_left α d)
      _ ≤ (d + 1) * ((e - d * α) + max α d) := Nat.mul_le_mul_left (d + 1) (Nat.le_add_left _ _)
  · have hlt : α ≤ m := Nat.le_of_not_ge hαm
    rw [max_eq_right hlt]
    by_cases hdm : e < d * m
    · have hmd : m ≤ d := by
        have : d * m + m ≤ e + d := by linarith
        omega
      calc
        e ≤ (d + 1) * m := hm_ge
        _ ≤ (d + 1) * d := Nat.mul_le_mul_left (d + 1) hmd
        _ ≤ (d + 1) * max α d := Nat.mul_le_mul_left (d + 1) (le_max_right α d)
        _ ≤ (d + 1) * ((e - d * m) + max α d) := Nat.mul_le_mul_left (d + 1) (Nat.le_add_left _ _)
    · have hle : d * m ≤ e := Nat.le_of_not_lt hdm
      have heq : (d + 1) * (e - d * m) + d * ((d + 1) * m) = e + d * e := by
        zify [hle]
        ring
      have hdm2 : d * ((d + 1) * m) ≤ d * e + d * d := by
        calc
          d * ((d + 1) * m) ≤ d * (e + d) := Nat.mul_le_mul_left d hm_le
          _ = d * e + d * d := Nat.mul_add d e d
      have hdd : d * d ≤ (d + 1) * max α d := by
        calc
          d * d ≤ (d + 1) * d := Nat.mul_le_mul_right d (Nat.le_succ d)
          _ ≤ (d + 1) * max α d := Nat.mul_le_mul_left (d + 1) (le_max_right α d)
      rw [Nat.mul_add]
      omega

/-- Exact integer `(d + 1)`-st power bounds on the reduced denominator of
`d ! * (polyTrunc b S d M a w).coeff d`. -/
theorem scaled_leading_den_pow_bounds (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (d : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (hM_smooth : ∀ p, p.Prime → p ∣ M → p ∈ S) (a : ℤ) (ha : Nat.Coprime a.natAbs M) (w : ℕ) :
    M ≤ (leadingDenLowerFactor b S d *
        ((d ! : ℚ) * (polyTrunc b S d M a w).coeff d).den) ^ (d + 1) ∧
      ((d ! : ℚ) * (polyTrunc b S d M a w).coeff d).den ^ (d + 1) ≤ M := by
  rw [scaled_leading_den_eq_prod b hb S hS d hM hM_smooth a ha w]
  constructor
  · calc
      M = ∏ p ∈ S, p ^ M.factorization p := smooth_eq_prod_prime_pow S hM hM_smooth
      _ ≤ ∏ p ∈ S, p ^ ((d + 1) *
            ((M.factorization p - d * multiplicity p (stepDelta b S d M)) +
              max (multiplicity p (b ^ basePeriod b S - 1)) d)) := by
          refine Finset.prod_le_prod fun p hp => ?_
          rw [multiplicity_stepDelta b hb S hS d M hp]
          exact Nat.pow_le_pow_right (hS p hp).1.pos (le_mul_sub_add_max (M.factorization p) d _)
      _ = (∏ p ∈ S, p ^ max (multiplicity p (b ^ basePeriod b S - 1)) d *
            p ^ (M.factorization p - d * multiplicity p (stepDelta b S d M))) ^ (d + 1) := by
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [← pow_add, ← pow_mul, mul_comm, add_comm]
      _ = (leadingDenLowerFactor b S d *
            ∏ p ∈ S, p ^ (M.factorization p - d * multiplicity p (stepDelta b S d M))) ^
              (d + 1) := by
          rw [Finset.prod_mul_distrib, leadingDenLowerFactor]
  · calc
      (∏ p ∈ S, p ^ (M.factorization p - d * multiplicity p (stepDelta b S d M))) ^ (d + 1)
        = ∏ p ∈ S, p ^ ((d + 1) *
            (M.factorization p - d * multiplicity p (stepDelta b S d M))) := by
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [← pow_mul, mul_comm]
      _ ≤ ∏ p ∈ S, p ^ M.factorization p := by
          refine Finset.prod_le_prod fun p hp => ?_
          have hv : M.factorization p ≤ (d + 1) * multiplicity p (stepDelta b S d M) := by
            rw [multiplicity_stepDelta b hb S hS d M hp]
            exact (le_mul_ceil_div _ d).trans (Nat.mul_le_mul_left _ (le_max_right _ _))
          exact Nat.pow_le_pow_right (hS p hp).1.pos (mul_sub_le_self _ d _ hv)
      _ = M := (smooth_eq_prod_prime_pow S hM hM_smooth).symm

/-- Exact integer `(d + 1)`-st power bounds on the reduced leading-coefficient denominator
`((polyTrunc b S d M a w).coeff d).den`. -/
theorem leading_den_pow_bounds (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (d : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (hM_smooth : ∀ p, p.Prime → p ∣ M → p ∈ S) (a : ℤ) (ha : Nat.Coprime a.natAbs M) (w : ℕ) :
    M ≤ (leadingDenLowerFactor b S d * ((polyTrunc b S d M a w).coeff d).den) ^ (d + 1) ∧
      ((polyTrunc b S d M a w).coeff d).den ^ (d + 1) ≤ (d !) ^ (d + 1) * M := by
  set qScaled : ℚ := (d ! : ℚ) * (polyTrunc b S d M a w).coeff d
  have hdf : (d ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hdiv : qScaled / (d ! : ℚ) = (polyTrunc b S d M a w).coeff d := by
    simp only [qScaled, mul_div_cancel_left₀ _ hdf]
  have ⟨hdvd1, hdvd2⟩ := rat_div_nat_den_dvd qScaled (Nat.factorial_pos d)
  rw [hdiv] at hdvd1 hdvd2
  have hle1 : qScaled.den ≤ ((polyTrunc b S d M a w).coeff d).den :=
    Nat.le_of_dvd (Rat.pos _) hdvd1
  have hle2 : ((polyTrunc b S d M a w).coeff d).den ≤ d ! * qScaled.den :=
    Nat.le_of_dvd (mul_pos (Nat.factorial_pos d) (Rat.pos _)) hdvd2
  obtain ⟨hlo, hhi⟩ := scaled_leading_den_pow_bounds b hb S hS d hM hM_smooth a ha w
  constructor
  · exact hlo.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hle1) (d + 1))
  · calc
      ((polyTrunc b S d M a w).coeff d).den ^ (d + 1)
        ≤ (d ! * qScaled.den) ^ (d + 1) := Nat.pow_le_pow_left hle2 (d + 1)
      _ = (d !) ^ (d + 1) * qScaled.den ^ (d + 1) := mul_pow _ _ _
      _ ≤ (d !) ^ (d + 1) * M := Nat.mul_le_mul_left _ hhi

private lemma rpow_inv_succ_bounds {D Q M K : ℕ} (hD : 0 < D) (d : ℕ)
    (hlo : M ≤ (D * Q) ^ (d + 1)) (hhi : Q ^ (d + 1) ≤ K ^ (d + 1) * M) :
    (D : ℝ)⁻¹ * (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) ≤ (Q : ℝ) ∧
      (Q : ℝ) ≤ (K : ℝ) * (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hcast_exp : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; rfl
  constructor
  · have hloR : (M : ℝ) ≤ ((D : ℝ) * (Q : ℝ)) ^ ((d : ℝ) + 1) := by
      rw [← hcast_exp, Real.rpow_natCast]
      exact_mod_cast hlo
    have hr : (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) ≤ (D : ℝ) * (Q : ℝ) := by
      calc
        (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1))
          ≤ (((D : ℝ) * (Q : ℝ)) ^ ((d : ℝ) + 1)) ^ ((1 : ℝ) / ((d : ℝ) + 1)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hloR (by positivity)
        _ = (D : ℝ) * (Q : ℝ) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hd1.ne', Real.rpow_one]
    calc
      (D : ℝ)⁻¹ * (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1))
        ≤ (D : ℝ)⁻¹ * ((D : ℝ) * (Q : ℝ)) := by gcongr
      _ = (Q : ℝ) := inv_mul_cancel_left₀ hDpos.ne' (Q : ℝ)
  · have hhiR : (Q : ℝ) ^ ((d : ℝ) + 1) ≤ ((K : ℝ) ^ ((d : ℝ) + 1)) * (M : ℝ) := by
      rw [← hcast_exp, Real.rpow_natCast, Real.rpow_natCast]
      exact_mod_cast hhi
    calc
      (Q : ℝ)
        = ((Q : ℝ) ^ ((d : ℝ) + 1)) ^ ((1 : ℝ) / ((d : ℝ) + 1)) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hd1.ne', Real.rpow_one]
      _ ≤ (((K : ℝ) ^ ((d : ℝ) + 1)) * (M : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) + 1)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hhiR (by positivity)
      _ = (((K : ℝ) ^ ((d : ℝ) + 1)) ^ ((1 : ℝ) / ((d : ℝ) + 1))) *
            (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) :=
          Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
      _ = (K : ℝ) * (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hd1.ne', Real.rpow_one]

/-- Two-sided `M ^ (1 / (d + 1))` bounds on the scaled leading-coefficient denominator
`((d ! : ℚ) * (polyTrunc b S d M a w).coeff d).den`. -/
theorem scaled_leading_den_bounds (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (d : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (hM_smooth : ∀ p, p.Prime → p ∣ M → p ∈ S) (a : ℤ) (ha : Nat.Coprime a.natAbs M) (w : ℕ) :
    (leadingDenLowerFactor b S d : ℝ)⁻¹ * (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) ≤
        (((d ! : ℚ) * (polyTrunc b S d M a w).coeff d).den : ℝ) ∧
      (((d ! : ℚ) * (polyTrunc b S d M a w).coeff d).den : ℝ) ≤
        (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) := by
  obtain ⟨hlo, hhi⟩ := scaled_leading_den_pow_bounds b hb S hS d hM hM_smooth a ha w
  have hD := leadingDenLowerFactor_pos b S (fun p hp => (hS p hp).1) d
  have h := rpow_inv_succ_bounds (K := 1) hD d hlo (by simpa only [one_pow, one_mul] using hhi)
  simpa only [Nat.cast_one, one_mul] using h

/-- **Exact two-sided leading-coefficient denominator bounds (`leading_den_bounds`)**:
Uniformly in `w`, the reduced denominator `Q := ((polyTrunc b S d M a w).coeff d).den` satisfies
`c₁ * M ^ (1 / (d + 1)) ≤ Q ≤ c₂ * M ^ (1 / (d + 1))` with explicit positive constants
`c₁ = (leadingDenLowerFactor b S d : ℝ)⁻¹` and `c₂ = (d ! : ℝ)` depending only on `b`, `S`, `d`. -/
theorem leading_den_bounds (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (d : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (hM_smooth : ∀ p, p.Prime → p ∣ M → p ∈ S) (a : ℤ) (ha : Nat.Coprime a.natAbs M) (w : ℕ) :
    0 < (leadingDenLowerFactor b S d : ℝ)⁻¹ ∧
      0 < (d ! : ℝ) ∧
      (leadingDenLowerFactor b S d : ℝ)⁻¹ * (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) ≤
        (((polyTrunc b S d M a w).coeff d).den : ℝ) ∧
      (((polyTrunc b S d M a w).coeff d).den : ℝ) ≤
        (d ! : ℝ) * (M : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) := by
  obtain ⟨hlo, hhi⟩ := leading_den_pow_bounds b hb S hS d hM hM_smooth a ha w
  have hD := leadingDenLowerFactor_pos b S (fun p hp => (hS p hp).1) d
  have h := rpow_inv_succ_bounds hD d hlo hhi
  exact ⟨inv_pos.mpr (Nat.cast_pos.mpr hD), Nat.cast_pos.mpr (Nat.factorial_pos d), h.1, h.2⟩

/-! ### Power-base period, LTE valuation, and leading-denominator bounds -/

/-- Passing to a power base `b ^ T` can only divide the simultaneous base period
`basePeriod b S`. -/
theorem basePeriod_pow_dvd (b : ℕ) (S : Finset ℕ) (T : ℕ) :
    basePeriod (b ^ T) S ∣ basePeriod b S := by
  unfold basePeriod
  refine Finset.lcm_dvd fun p hpS => dvd_trans ?_ (Finset.dvd_lcm hpS)
  unfold primeBasePeriod
  split_ifs with hp2
  · exact dvd_refl 2
  · rw [Nat.cast_pow]
    exact orderOf_pow_dvd T

private lemma nat_sub_one_dvd_pow_sub_one {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    a - 1 ∣ a ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ a ^ k := Nat.one_le_pow k a (by omega)
    have hdecomp : a ^ (k + 1) - 1 = a ^ k * (a - 1) + (a ^ k - 1) := by
      zify [ha, h1, Nat.one_le_pow (k + 1) a (by omega)]
      ring
    rw [hdecomp]
    exact dvd_add (dvd_mul_left _ _) ih

/-- **Power-base LTE valuation bound**:
For every base `b ≥ 2`, finite set `S` of primes coprime to `b`, `T ≥ 1`, and `p ∈ S`,
`multiplicity p ((b ^ T) ^ basePeriod (b ^ T) S - 1) ≤`
`multiplicity p (b ^ basePeriod b S - 1) + multiplicity p T`. -/
theorem multiplicity_pow_basePeriod_pow_le (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) {T : ℕ} (hT : 1 ≤ T) {p : ℕ} (hpS : p ∈ S) :
    multiplicity p ((b ^ T) ^ basePeriod (b ^ T) S - 1) ≤
      multiplicity p (b ^ basePeriod b S - 1) + multiplicity p T := by
  have hp : p.Prime := (hS p hpS).1
  have : Fact p.Prime := ⟨hp⟩
  have ht0 : 0 < basePeriod b S := basePeriod_pos b S hS
  obtain ⟨k, hk⟩ := basePeriod_pow_dvd b S T
  have h1lt : 1 < b ^ (basePeriod b S * T) :=
    one_lt_pow₀ (by omega : 1 < b) (mul_pos ht0 (by omega)).ne'
  have hne : b ^ (basePeriod b S * T) - 1 ≠ 0 := by omega
  have hST : ∀ q ∈ S, q.Prime ∧ q.Coprime (b ^ T) :=
    fun q hq => ⟨(hS q hq).1, (hS q hq).2.pow_right T⟩
  have ht0' : 0 < basePeriod (b ^ T) S := basePeriod_pos (b ^ T) S hST
  have h1lt' : 1 < (b ^ T) ^ basePeriod (b ^ T) S := by
    have hbT : 1 < b ^ T := one_lt_pow₀ (by omega : 1 < b) (by omega)
    exact one_lt_pow₀ hbT ht0'.ne'
  have hdvd : (b ^ T) ^ basePeriod (b ^ T) S - 1 ∣ b ^ (basePeriod b S * T) - 1 := by
    have heq : b ^ (basePeriod b S * T) = ((b ^ T) ^ basePeriod (b ^ T) S) ^ k := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      rw [hk]
      ring
    rw [heq]
    exact nat_sub_one_dvd_pow_sub_one (by omega) k
  have hle : multiplicity p ((b ^ T) ^ basePeriod (b ^ T) S - 1) ≤
      multiplicity p (b ^ (basePeriod b S * T) - 1) := by
    rw [Nat.multiplicity_eq_factorization hp, Nat.multiplicity_eq_factorization hp]
    exact (Nat.factorization_le_iff_dvd (by omega) hne).mpr hdvd p
  rwa [lte_base_step b hb S hS hpS hT] at hle

/-- **Power-base leading-denominator lower-factor bound**:
Replacing base `b` by `b ^ T` (`T ≥ 1`) inflates `leadingDenLowerFactor` by at most a factor `T`. -/
theorem leadingDenLowerFactor_pow_le (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (d : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    leadingDenLowerFactor (b ^ T) S d ≤ leadingDenLowerFactor b S d * T := by
  have hT_part : ∏ p ∈ S, p ^ multiplicity p T ≤ T := by
    classical
    have hdvd : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → ∏ p ∈ U, p ^ multiplicity p T ∣ T := by
      intro U
      induction U using Finset.induction_on with
      | empty => intro _; simp
      | insert q U' hq ih =>
        intro hU
        have hqp : q.Prime := hU q (Finset.mem_insert_self q U')
        have hU' : ∀ p ∈ U', p.Prime := fun p hp => hU p (Finset.mem_insert_of_mem hp)
        rw [Finset.prod_insert hq]
        refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ ?_ (ih hU')
        · refine Nat.Coprime.prod_right fun p hp => ?_
          have hne : q ≠ p := fun heq => hq (heq ▸ hp)
          exact ((Nat.coprime_primes hqp (hU' p hp)).mpr hne).pow _ _
        · rw [Nat.multiplicity_eq_factorization hqp]
          exact Nat.ordProj_dvd T q
    exact Nat.le_of_dvd (by omega) (hdvd S fun p hp => (hS p hp).1)
  calc
    leadingDenLowerFactor (b ^ T) S d
      = ∏ p ∈ S, p ^ max (multiplicity p ((b ^ T) ^ basePeriod (b ^ T) S - 1)) d := rfl
    _ ≤ ∏ p ∈ S, p ^ (max (multiplicity p (b ^ basePeriod b S - 1)) d + multiplicity p T) := by
        refine Finset.prod_le_prod fun p hp => ?_
        have hmult := multiplicity_pow_basePeriod_pow_le b hb S hS hT hp
        exact Nat.pow_le_pow_right (hS p hp).1.pos (by omega)
    _ = (∏ p ∈ S, p ^ max (multiplicity p (b ^ basePeriod b S - 1)) d) *
          (∏ p ∈ S, p ^ multiplicity p T) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ => pow_add _ _ _
    _ = leadingDenLowerFactor b S d * ∏ p ∈ S, p ^ multiplicity p T := rfl
    _ ≤ leadingDenLowerFactor b S d * T := Nat.mul_le_mul_left _ hT_part

end PiDisjunctivity.Stoneham
