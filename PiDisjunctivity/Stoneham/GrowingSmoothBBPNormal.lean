/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.Stoneham.SmoothBBPNormal
import PiDisjunctivity.Stoneham.PlateauHelpers
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

/-!
# Unconditional base-`b` normality of infinite-prime growing-smoothness BBP constants

This module proves unconditional base-`b` normality (and hence disjunctivity) of an infinite-prime
growing-smoothness BBP constant
`growSmoothBBP b y = ∑'_{m ≥ 1, gcd(m, b) = 1, ∀ p ∣ m, p ≤ y m} 1 / (m * b ^ m)`
for every base `b ≥ 2`, with a monotone threshold function `y : ℕ → ℕ` satisfying `y(m) → ∞`
so that every prime coprime to `b` divides infinitely many active terms of the series:

1. `IsGrowSmooth`, `growSmoothBBP`, `summable_growSmoothBBP`, and `growSmoothBBP_nonneg`.
2. `smallestCoprimePrime` and `coprimePrimesUpTo`: the smallest prime `p₁` coprime to `b` and
   the growing prime sets `S(N) = {p ≤ y(N) : p prime, gcd(p, b) = 1}`.
3. `growSmoothPartialRat` and `growSmooth_no_cancellation`: ultrametric non-cancellation at `p₁`
   giving `S(n₀)`-smooth reduced denominators `M` with
   `n₀ / p₁ ^ (v_{p₁}(h) + 1) ≤ M ≤ n₀ ^ (S(n₀)).card` uniformly in `n₀ ≥ 1` and `y`.
4. `adaptiveThreshold`, `adaptiveStage`, and `adaptiveSmoothBound`: adaptive step-function
   smoothness bound `y(m) = p₁ + k` on `[T k, T (k + 1))` constructed from the black-box
   exponential-sum theorem `incomplete_geom_expSum_power_saving` with clamped exponents
   `σ'_k = min σ_k 1` so that a single `y` works simultaneously for all frequencies `h ≥ 1`.
5. `tendsto_weyl_growSmoothBBP`, `isNormalInBase_growSmoothBBP`, `isDisjunctive_growSmoothBBP`,
   and the headline theorem `exists_growSmoothBBP_isNormalInBase` with explicit infinite-prime
   non-vacuity.
-/

public section

namespace PiDisjunctivity.Stoneham

open scoped Real

/-! ### Growing-smoothness predicate and BBP series -/

/-- A natural number `m` is `y`-growing-smooth coprime to `b` if `1 ≤ m`, `Nat.Coprime m b`,
and every prime divisor `p` of `m` satisfies `p ≤ y m`. -/
@[expose] def IsGrowSmooth (y : ℕ → ℕ) (b m : ℕ) : Prop :=
  1 ≤ m ∧ Nat.Coprime m b ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ≤ y m

/-- The growing-smoothness BBP constant
`∑'_{m ≥ 1, gcd(m, b) = 1, ∀ p ∣ m, p ≤ y m} 1 / (m * b ^ m)`. -/
@[expose] noncomputable def growSmoothBBP (b : ℕ) (y : ℕ → ℕ) : ℝ :=
  open scoped Classical in
  ∑' m : ℕ, if IsGrowSmooth y b m then (1 : ℝ) / ((m : ℝ) * (b : ℝ) ^ m) else 0

/-- The defining series of `growSmoothBBP b y` is summable for every base `b ≥ 2`. -/
theorem summable_growSmoothBBP (b : ℕ) (hb : 2 ≤ b) (y : ℕ → ℕ) :
    open scoped Classical in
    Summable
      (fun m : ℕ => if IsGrowSmooth y b m then (1 : ℝ) / ((m : ℝ) * (b : ℝ) ^ m) else 0) := by
  classical
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hbinv_lt : (b : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < b by omega))
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_)
    (summable_geometric_of_lt_one (by positivity) hbinv_lt)
  · split_ifs <;> positivity
  · split_ifs with hm
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
      have hbm : (0 : ℝ) < (b : ℝ) ^ m := pow_pos hbpos m
      rw [inv_pow, ← one_div]
      exact one_div_le_one_div_of_le hbm (le_mul_of_one_le_left hbm.le hm1)
    · positivity

/-- The growing-smoothness BBP constant `growSmoothBBP b y` is nonnegative. -/
theorem growSmoothBBP_nonneg (b : ℕ) (_hb : 2 ≤ b) (y : ℕ → ℕ) :
    0 ≤ growSmoothBBP b y := by
  classical
  unfold growSmoothBBP
  refine tsum_nonneg fun m => ?_
  split_ifs <;> positivity

/-! ### Smallest coprime prime and growing prime sets -/

/-- For every positive integer `b ≥ 1`, there exists a prime coprime to `b`. -/
theorem exists_prime_coprime (b : ℕ) (hb : 1 ≤ b) :
    ∃ p : ℕ, p.Prime ∧ p.Coprime b := by
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (b + 1)
  refine ⟨p, hp, hp.coprime_iff_not_dvd.mpr ?_⟩
  intro hdvd
  have hle : p ≤ b := Nat.le_of_dvd (by omega) hdvd
  omega

/-- The smallest prime coprime to `b` (for `1 ≤ b`). -/
@[expose] noncomputable def smallestCoprimePrime (b : ℕ) (hb : 1 ≤ b) : ℕ :=
  open scoped Classical in
  Nat.find (exists_prime_coprime b hb)

/-- `smallestCoprimePrime b hb` is prime. -/
theorem smallestCoprimePrime_prime (b : ℕ) (hb : 1 ≤ b) :
    (smallestCoprimePrime b hb).Prime := by
  classical
  exact (Nat.find_spec (exists_prime_coprime b hb)).1

/-- `smallestCoprimePrime b hb` is coprime to `b`. -/
theorem smallestCoprimePrime_coprime (b : ℕ) (hb : 1 ≤ b) :
    (smallestCoprimePrime b hb).Coprime b := by
  classical
  exact (Nat.find_spec (exists_prime_coprime b hb)).2

/-- `smallestCoprimePrime b hb` is at most every prime coprime to `b`. -/
theorem smallestCoprimePrime_le (b : ℕ) (hb : 1 ≤ b) {p : ℕ}
    (hp : p.Prime) (hcop : p.Coprime b) :
    smallestCoprimePrime b hb ≤ p := by
  classical
  exact Nat.find_min' (exists_prime_coprime b hb) ⟨hp, hcop⟩

/-- The finite set of primes `≤ B` that are coprime to `b`. -/
@[expose] noncomputable def coprimePrimesUpTo (b B : ℕ) : Finset ℕ :=
  open scoped Classical in
  (Finset.Icc 2 B).filter (fun p => p.Prime ∧ p.Coprime b)

/-- Characterization of membership in `coprimePrimesUpTo b B`. -/
theorem mem_coprimePrimesUpTo {b B p : ℕ} :
    p ∈ coprimePrimesUpTo b B ↔ p ≤ B ∧ p.Prime ∧ p.Coprime b := by
  classical
  unfold coprimePrimesUpTo
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hle⟩, hp, hcop⟩
    exact ⟨hle, hp, hcop⟩
  · rintro ⟨hle, hp, hcop⟩
    exact ⟨⟨hp.two_le, hle⟩, hp, hcop⟩

/-- Every element of `coprimePrimesUpTo b B` is a prime coprime to `b`. -/
theorem coprimePrimesUpTo_props (b B : ℕ) :
    ∀ p ∈ coprimePrimesUpTo b B, p.Prime ∧ p.Coprime b := fun _ hp =>
  (mem_coprimePrimesUpTo.mp hp).2

/-- Monotonicity of `coprimePrimesUpTo b` in the upper bound `B`. -/
theorem coprimePrimesUpTo_mono (b : ℕ) {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    coprimePrimesUpTo b B₁ ⊆ coprimePrimesUpTo b B₂ := by
  intro p hp
  obtain ⟨hle, hp_prime, hp_cop⟩ := mem_coprimePrimesUpTo.mp hp
  exact mem_coprimePrimesUpTo.mpr ⟨hle.trans hB, hp_prime, hp_cop⟩

/-- Whenever `smallestCoprimePrime b hb ≤ B`, it belongs to `coprimePrimesUpTo b B`. -/
theorem smallestCoprimePrime_mem_coprimePrimesUpTo (b : ℕ) (hb : 1 ≤ b) {B : ℕ}
    (hB : smallestCoprimePrime b hb ≤ B) :
    smallestCoprimePrime b hb ∈ coprimePrimesUpTo b B :=
  mem_coprimePrimesUpTo.mpr ⟨hB, smallestCoprimePrime_prime b hb, smallestCoprimePrime_coprime b hb⟩

/-- Whenever `smallestCoprimePrime b hb ≤ B`, `coprimePrimesUpTo b B` is nonempty. -/
theorem coprimePrimesUpTo_nonempty (b : ℕ) (hb : 1 ≤ b) {B : ℕ}
    (hB : smallestCoprimePrime b hb ≤ B) :
    (coprimePrimesUpTo b B).Nonempty :=
  ⟨smallestCoprimePrime b hb, smallestCoprimePrime_mem_coprimePrimesUpTo b hb hB⟩

/-- For monotone `y`, every `y`-growing-smooth integer `m ≤ N` is
`coprimePrimesUpTo b (y N)`-smooth. -/
theorem isSmooth_coprimePrimesUpTo_of_isGrowSmooth {y : ℕ → ℕ} (hy_mono : Monotone y)
    {b m N : ℕ} (hmN : m ≤ N) (hgm : IsGrowSmooth y b m) :
    IsSmooth (coprimePrimesUpTo b (y N)) m := by
  refine ⟨hgm.1, fun p hp hpm => ?_⟩
  exact mem_coprimePrimesUpTo.mpr
    ⟨(hgm.2.2 p hp hpm).trans (hy_mono hmN), hp, hgm.2.1.coprime_dvd_left hpm⟩

/-- Counting bound: for monotone `y`, the number of `y`-growing-smooth integers in `[1, N]` is at
most `(Nat.log 2 N + 1) ^ (coprimePrimesUpTo b (y N)).card`. -/
theorem growSmooth_count_le_log_pow (b : ℕ) {y : ℕ → ℕ} (hy_mono : Monotone y) (N : ℕ) :
    open scoped Classical in
    ((Finset.Icc 1 N).filter (IsGrowSmooth y b)).card ≤
      (Nat.log 2 N + 1) ^ (coprimePrimesUpTo b (y N)).card := by
  classical
  have hsub :
      (Finset.Icc 1 N).filter (IsGrowSmooth y b) ⊆
        (Finset.Icc 1 N).filter (IsSmooth (coprimePrimesUpTo b (y N))) := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hIcc := Finset.mem_Icc.mp hm'.1
    exact Finset.mem_filter.mpr
      ⟨hm'.1, isSmooth_coprimePrimesUpTo_of_isGrowSmooth hy_mono hIcc.2 hm'.2⟩
  exact (Finset.card_le_card hsub).trans
    (smooth_count_le_log_pow (coprimePrimesUpTo b (y N))
      (fun p hp => (coprimePrimesUpTo_props b (y N) p hp).1) N)

/-! ### Partial rational orbit sum and ultrametric non-cancellation at `p₁` -/

/-- Partial rational orbit sum
`q(n₀) = ∑_{1 ≤ m ≤ n₀, IsGrowSmooth y b m} b ^ (n₀ - m) / m`. -/
@[expose] noncomputable def growSmoothPartialRat (b : ℕ) (y : ℕ → ℕ) (n₀ : ℕ) : ℚ :=
  open scoped Classical in
  ∑ m ∈ (Finset.Icc 1 n₀).filter (IsGrowSmooth y b), ((b : ℚ) ^ (n₀ - m)) / (m : ℚ)

/-- **Ultrametric non-cancellation for growing-smoothness BBP partial sums**:
For any base `b ≥ 1`, any monotone `y : ℕ → ℕ` with `p₁ := smallestCoprimePrime b hb ≤ y 1`,
every `n₀ ≥ 1`, and every `h ≥ 1`, the scaled partial rational sum
`q_h := (h : ℚ) * growSmoothPartialRat b y n₀` has reduced denominator `M = q_h.den` that is
`S(n₀)`-smooth (where `S(n₀) = coprimePrimesUpTo b (y n₀)`), at most `n₀ ^ (S(n₀)).card`, and
bounded below by `n₀ / p₁ ^ (h.factorization p₁ + 1)`. -/
theorem growSmooth_no_cancellation (b : ℕ) (hb : 1 ≤ b) (y : ℕ → ℕ) (hy_mono : Monotone y)
    (hy1 : smallestCoprimePrime b hb ≤ y 1) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {h : ℕ} (hh : 0 < h) :
    let p₁ : ℕ := smallestCoprimePrime b hb
    let S : Finset ℕ := coprimePrimesUpTo b (y n₀)
    let q_h : ℚ := (h : ℚ) * growSmoothPartialRat b y n₀
    1 ≤ q_h.den ∧
      Nat.Coprime q_h.num.natAbs q_h.den ∧
      IsSmooth S q_h.den ∧
      q_h.den ≤ n₀ ^ S.card ∧
      (n₀ : ℝ) / ((p₁ : ℝ) ^ (h.factorization p₁ + 1)) ≤ (q_h.den : ℝ) := by
  classical
  intro p₁ S q_h
  have hp1 : p₁.Prime := smallestCoprimePrime_prime b hb
  have hp1_cop : p₁.Coprime b := smallestCoprimePrime_coprime b hb
  have hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b := coprimePrimesUpTo_props b (y n₀)
  set K : Finset ℕ := (Finset.Icc 1 n₀).filter (IsGrowSmooth y b)
  set D : ℕ := ∏ p ∈ S, p ^ Nat.log p n₀
  have hD_pos : 1 ≤ D := by
    have hpos : 0 < D := Finset.prod_pos fun p hp => pow_pos (hS p hp).1.pos _
    omega
  have hD_smooth : IsSmooth S D := by
    refine ⟨hD_pos, fun q hq hdvd => ?_⟩
    have hprod : ∀ T : Finset ℕ, q ∣ ∏ p ∈ T, p ^ Nat.log p n₀ →
        ∃ p ∈ T, q ∣ p ^ Nat.log p n₀ := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro h1
        simp only [Finset.prod_empty] at h1
        exact absurd h1 hq.not_dvd_one
      | insert a s ha ih =>
        intro h1
        rw [Finset.prod_insert ha] at h1
        rcases hq.dvd_mul.mp h1 with hqa | hqs
        · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
        · obtain ⟨p, hp, hqp⟩ := ih hqs
          exact ⟨p, Finset.mem_insert_of_mem hp, hqp⟩
    obtain ⟨p, hpS, hq_dvd_pow⟩ := hprod S hdvd
    have hq_dvd_p : q ∣ p := hq.dvd_of_dvd_pow hq_dvd_pow
    have hqp : q = p := ((hS p hpS).1.dvd_iff_eq hq.ne_one).mp hq_dvd_p |>.symm
    rwa [hqp]
  have hD_le : D ≤ n₀ ^ S.card := by
    calc
      D = ∏ p ∈ S, p ^ Nat.log p n₀ := rfl
      _ ≤ ∏ _p ∈ S, n₀ := Finset.prod_le_prod fun p _ => Nat.pow_log_le_self p (by omega)
      _ = n₀ ^ S.card := Finset.prod_const n₀
  have hq0_dvd_D : (growSmoothPartialRat b y n₀).den ∣ D := by
    unfold growSmoothPartialRat
    refine rat_sum_den_dvd K _ D fun m hm => ?_
    have hm' := Finset.mem_filter.mp hm
    have hIcc := Finset.mem_Icc.mp hm'.1
    have hterm_dvd_m : (((b : ℚ) ^ (n₀ - m)) / (m : ℚ)).den ∣ m := by
      have hcast : ((b : ℚ) ^ (n₀ - m)) / (m : ℚ) =
          (((b ^ (n₀ - m) : ℕ) : ℤ) : ℚ) / (m : ℚ) := by
        push_cast
        rfl
      rw [hcast]
      exact rat_div_nat_den_dvd _ (by omega)
    have hm_smooth : IsSmooth S m :=
      isSmooth_coprimePrimesUpTo_of_isGrowSmooth hy_mono hIcc.2 hm'.2
    have hm_dvd_D : m ∣ D := by
      rw [smooth_eq_prod_prime_pow S hm_smooth.1 hm_smooth.2]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hpS => ?_
      have hpow_le : p ^ m.factorization p ≤ n₀ :=
        (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)).trans hIcc.2
      exact Nat.pow_dvd_pow p (Nat.le_log_of_pow_le (hS p hpS).1.one_lt hpow_le)
    exact dvd_trans hterm_dvd_m hm_dvd_D
  have hM_dvd_D : q_h.den ∣ D :=
    dvd_trans (rat_mul_nat_den_dvd h (growSmoothPartialRat b y n₀)) hq0_dvd_D
  have hM_smooth : IsSmooth S q_h.den :=
    ⟨q_h.pos, fun q hq hd => hD_smooth.2 q hq (dvd_trans hd hM_dvd_D)⟩
  have hM_le : q_h.den ≤ n₀ ^ S.card :=
    (Nat.le_of_dvd (by omega) hM_dvd_D).trans hD_le
  -- Prove exact `p₁`-adic valuation `(growSmoothPartialRat b y n₀).den.factorization p₁ = e₁`.
  set e₁ : ℕ := Nat.log p₁ n₀
  have hpe_ge1 : 1 ≤ p₁ ^ e₁ := Nat.one_le_pow _ _ hp1.pos
  have hpe_mem : p₁ ^ e₁ ∈ K := by
    simp only [K, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hpe_ge1, Nat.pow_log_le_self p₁ (by omega)⟩, hpe_ge1, hp1_cop.pow_left e₁,
      fun q hq hqdvd => ?_⟩
    have hqp : q = p₁ := ((hp1.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqdvd)).symm
    rw [hqp]
    exact hy1.trans (hy_mono hpe_ge1)
  have hother_lt : ∀ m ∈ K, m ≠ p₁ ^ e₁ → m.factorization p₁ < e₁ := by
    intro m hm hne
    by_contra hge
    have hle : e₁ ≤ m.factorization p₁ := Nat.le_of_not_lt hge
    have hm' := Finset.mem_filter.mp hm
    have hIcc := Finset.mem_Icc.mp hm'.1
    have hdvd : p₁ ^ e₁ ∣ m := dvd_trans (Nat.pow_dvd_pow p₁ hle) (Nat.ordProj_dvd m p₁)
    obtain ⟨r, hr⟩ := hdvd
    have hr_pos : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · simp at hr; omega
      · exact hpos
    have hr_ne1 : r ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hr
      exact hne hr
    obtain ⟨q, hq_prime, hqr⟩ := Nat.exists_prime_and_dvd hr_ne1
    have hqm : q ∣ m := by rw [hr]; exact dvd_mul_of_dvd_right hqr _
    have hq_cop : q.Coprime b := hm'.2.2.1.coprime_dvd_left hqm
    have hp1_le_r : p₁ ≤ r :=
      (smallestCoprimePrime_le b hb hq_prime hq_cop).trans (Nat.le_of_dvd hr_pos hqr)
    have hpow_le : p₁ ^ (e₁ + 1) ≤ n₀ := by
      calc
        p₁ ^ (e₁ + 1) = p₁ ^ e₁ * p₁ := pow_succ p₁ e₁
        _ ≤ p₁ ^ e₁ * r := Nat.mul_le_mul_left _ hp1_le_r
        _ = m := hr.symm
        _ ≤ n₀ := hIcc.2
    have hlt : n₀ < p₁ ^ (e₁ + 1) := Nat.lt_pow_succ_log_self hp1.one_lt n₀
    omega
  have hq0_fac : (growSmoothPartialRat b y n₀).den.factorization p₁ = e₁ := by
    rcases Nat.eq_zero_or_pos e₁ with he0 | hepos
    · have hK_sub : ∀ m ∈ K, m = 1 := by
        intro m hm
        by_contra hne
        have hlt := hother_lt m hm (by simpa [he0] using hne)
        omega
      have hK_eq : K = {1} := by
        ext m
        simp only [Finset.mem_singleton]
        constructor
        · exact hK_sub m
        · rintro rfl
          simpa [he0] using hpe_mem
      have hden1 : (growSmoothPartialRat b y n₀).den = 1 := by
        have hrat : growSmoothPartialRat b y n₀ = ((b ^ (n₀ - 1) : ℕ) : ℚ) := by
          unfold growSmoothPartialRat
          change ∑ m ∈ K, ((b : ℚ) ^ (n₀ - m)) / (m : ℚ) = _
          rw [hK_eq, Finset.sum_singleton]
          simp
        rw [hrat, Rat.den_natCast]
      rw [hden1, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply, he0]
    · have hsplit : growSmoothPartialRat b y n₀ =
          ((b : ℚ) ^ (n₀ - p₁ ^ e₁)) / ((p₁ ^ e₁ : ℕ) : ℚ) +
            ∑ m ∈ K.erase (p₁ ^ e₁), ((b : ℚ) ^ (n₀ - m)) / (m : ℚ) := by
        unfold growSmoothPartialRat
        change ∑ m ∈ K, ((b : ℚ) ^ (n₀ - m)) / (m : ℚ) = _
        exact (Finset.add_sum_erase K (fun m => ((b : ℚ) ^ (n₀ - m)) / (m : ℚ)) hpe_mem).symm
      have hmain_den :
          (((b : ℚ) ^ (n₀ - p₁ ^ e₁)) / ((p₁ ^ e₁ : ℕ) : ℚ)).den = p₁ ^ e₁ :=
        rat_pow_div_pow_den hp1.pos hp1_cop _ e₁
      have hmain_fac :
          (((b : ℚ) ^ (n₀ - p₁ ^ e₁)) / ((p₁ ^ e₁ : ℕ) : ℚ)).den.factorization p₁ = e₁ := by
        rw [hmain_den, Nat.factorization_pow, Finsupp.smul_apply, hp1.factorization_self,
          smul_eq_mul, mul_one]
      have hrest_lt :
          (∑ m ∈ K.erase (p₁ ^ e₁), ((b : ℚ) ^ (n₀ - m)) / (m : ℚ)).den.factorization p₁ < e₁ := by
        refine rat_sum_den_factorization_lt (K.erase (p₁ ^ e₁)) _ p₁ e₁ hepos fun m hm => ?_
        have hne : m ≠ p₁ ^ e₁ := (Finset.mem_erase.mp hm).1
        have hmK : m ∈ K := (Finset.mem_erase.mp hm).2
        have hmpos : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmK).1).1
        have hdvd_m : (((b : ℚ) ^ (n₀ - m)) / (m : ℚ)).den ∣ m := by
          have hcast : ((b : ℚ) ^ (n₀ - m)) / (m : ℚ) =
              (((b ^ (n₀ - m) : ℕ) : ℤ) : ℚ) / (m : ℚ) := by
            push_cast
            rfl
          rw [hcast]
          exact rat_div_nat_den_dvd _ (by omega)
        have hle_m : (((b : ℚ) ^ (n₀ - m)) / (m : ℚ)).den.factorization p₁ ≤ m.factorization p₁ :=
          (Nat.factorization_le_iff_dvd (Rat.den_nz _) (by omega)).mpr hdvd_m p₁
        exact lt_of_le_of_lt hle_m (hother_lt m hmK hne)
      rw [hsplit, rat_add_den_factorization_eq_of_lt (by rw [hmain_fac]; exact hrest_lt),
        hmain_fac]
  have hM_fac : e₁ - h.factorization p₁ ≤ q_h.den.factorization p₁ := by
    have h1 := rat_mul_nat_den_factorization_ge hh (growSmoothPartialRat b y n₀) p₁
    rwa [hq0_fac] at h1
  have hpow_le_M : p₁ ^ (e₁ - h.factorization p₁) ≤ q_h.den :=
    Nat.le_of_dvd q_h.pos (dvd_trans (Nat.pow_dvd_pow p₁ hM_fac) (Nat.ordProj_dvd q_h.den p₁))
  have hn0_le_mul : n₀ ≤ q_h.den * p₁ ^ (h.factorization p₁ + 1) := by
    have hlt : n₀ < p₁ ^ (e₁ + 1) := Nat.lt_pow_succ_log_self hp1.one_lt n₀
    have hexp : e₁ + 1 ≤ (e₁ - h.factorization p₁) + (h.factorization p₁ + 1) := by omega
    calc
      n₀ ≤ p₁ ^ (e₁ + 1) := hlt.le
      _ ≤ p₁ ^ ((e₁ - h.factorization p₁) + (h.factorization p₁ + 1)) :=
          Nat.pow_le_pow_right hp1.pos hexp
      _ = p₁ ^ (e₁ - h.factorization p₁) * p₁ ^ (h.factorization p₁ + 1) := pow_add _ _ _
      _ ≤ q_h.den * p₁ ^ (h.factorization p₁ + 1) := Nat.mul_le_mul_right _ hpow_le_M
  have hM_lo : (n₀ : ℝ) / ((p₁ : ℝ) ^ (h.factorization p₁ + 1)) ≤ (q_h.den : ℝ) := by
    have hp1_pos : (0 : ℝ) < (p₁ : ℝ) ^ (h.factorization p₁ + 1) := by
      have : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp1.pos
      positivity
    rw [div_le_iff₀ hp1_pos]
    exact_mod_cast hn0_le_mul
  exact ⟨q_h.pos, q_h.reduced, hM_smooth, hM_le, hM_lo⟩

/-! ### Series splitting on a kick-free plateau -/

private lemma growSmoothBBP_plateau_decomp (b : ℕ) (hb : 2 ≤ b) (y : ℕ → ℕ)
    {n₀ n₁ n : ℕ} (_hn₀ : 1 ≤ n₀) (hnn₀ : n₀ ≤ n) (hnn₁ : n < n₁)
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

/-! ### Elementary logarithmic decay helpers -/

private lemma grow_real_log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx α] at h1
  rw [le_div_iff₀ hα]
  linarith

private lemma grow_nat_log_le_rpow {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 0 < α) {N : ℕ}
    (hN : 1 ≤ N) :
    ((Nat.log m N : ℕ) : ℝ) ≤ (N : ℝ) ^ α / (α * Real.log (m : ℝ)) := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : ((m : ℝ) ^ Nat.log m N) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self m (by omega)
  have hlog_le : ((Nat.log m N : ℕ) : ℝ) * Real.log (m : ℝ) ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (pow_pos (by linarith) _) hpow
    rwa [Real.log_pow] at h
  have hlog_rpow := grow_real_log_le_rpow_div hNpos hα
  rw [le_div_iff₀ (mul_pos hα hlogm_pos)]
  have h2 : Real.log (N : ℝ) * α ≤ (N : ℝ) ^ α := (le_div_iff₀ hα).mp hlog_rpow
  nlinarith

private lemma grow_tendsto_nat_log_add_one_pow_mul_rpow_neg {m : ℕ} (hm : 2 ≤ m) (k : ℕ)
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
  have h1le_rpow : (1 : ℝ) ≤ (N : ℝ) ^ α := Real.one_le_rpow hNge1 hα.le
  have hlog_le : ((Nat.log m N : ℕ) : ℝ) + 1 ≤ C * (N : ℝ) ^ α := by
    have h := grow_nat_log_le_rpow hm hα hN
    have heq : (N : ℝ) ^ α / (α * Real.log (m : ℝ)) =
        (1 / (α * Real.log (m : ℝ))) * (N : ℝ) ^ α := by ring
    rw [heq] at h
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
      have hk_le : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
      calc
        (k : ℝ) * (β / (2 * ((k : ℝ) + 1)))
          ≤ ((k : ℝ) + 1) * (β / (2 * ((k : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right hk_le (by positivity)
        _ = β / 2 := by field_simp [hk1.ne']
    linarith
  calc
    (((Nat.log m N : ℕ) : ℝ) + 1) ^ k * (N : ℝ) ^ (-β)
      ≤ (C ^ k * (N : ℝ) ^ ((k : ℝ) * α)) * (N : ℝ) ^ (-β) :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity)
    _ = C ^ k * ((N : ℝ) ^ ((k : ℝ) * α) * (N : ℝ) ^ (-β)) := by ring
    _ = C ^ k * (N : ℝ) ^ ((k : ℝ) * α + (-β)) := by rw [← Real.rpow_add hNpos]
    _ ≤ C ^ k * (N : ℝ) ^ (-(β / 2)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hNge1 hexp_le) (by positivity)

/-! ### Single-scale Weyl average bound for growing-smoothness BBP series -/

private lemma weyl_avg_growSmoothBBP_le (b : ℕ) (hb : 2 ≤ b) (y : ℕ → ℕ) (hy_mono : Monotone y)
    (hy1 : smallestCoprimePrime b (by omega) ≤ y 1)
    {h : ℕ} (hh : 0 < h) {N : ℕ} (hN16 : 16 ≤ N)
    (htrim :
      ((2 * Nat.log b N + 2 : ℕ) : ℝ) + 1 + (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((3 : ℝ) / 4))
    (S : Finset ℕ) (hS_ne : S.Nonempty) (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b)
    (hSN : coprimePrimesUpTo b (y N) ⊆ S)
    {σ C : ℝ} (hσ_pos : 0 < σ) (hσ_le1 : σ ≤ 1) (hC_pos : 0 < C)
    (hPS :
      ∀ (M : ℕ), 1 ≤ M → (∀ p, p.Prime → p ∣ M → p ∈ S) →
      ∀ (a : ℤ), Nat.Coprime a.natAbs M →
      ∀ (L : ℕ), (M : ℝ) ^ ((1 : ℝ) / (2 * (S.card : ℝ))) ≤ (L : ℝ) →
        ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ))‖ ≤
          C * (L : ℝ) * (M : ℝ) ^ (-σ)) :
    let p₁ : ℕ := smallestCoprimePrime b (by omega)
    let P_h : ℝ := (p₁ : ℝ) ^ (h.factorization p₁ + 1)
    ‖(∑ n ∈ Finset.range N,
        Complex.exp
          (2 * Real.pi * Complex.I * (h : ℂ) *
            (((b : ℝ) ^ n * growSmoothBBP b y : ℝ) : ℂ))) / (N : ℂ)‖ ≤
      (N : ℝ) ^ (-(1 : ℝ) / 2) +
        2 * ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ S.card + 1) * (N : ℝ) ^ (-(1 : ℝ) / 4) +
        4 * Real.pi * (h : ℝ) * (N : ℝ) ^ (-(2 : ℝ)) +
        C * (2 * P_h) * (N : ℝ) ^ (-(σ / 2)) := by
  classical
  intro p₁ P_h
  let s : ℕ := S.card
  have hs_pos : 0 < s := Finset.card_pos.mpr hS_ne
  have hsR_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hp1_prime : p₁.Prime := smallestCoprimePrime_prime b (by omega)
  have hPh_ge1 : (1 : ℝ) ≤ P_h := by
    have hp1_ge1 : (1 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp1_prime.pos
    exact one_le_pow₀ hp1_ge1
  have hPh_pos : 0 < P_h := by linarith
  have h2Ph_ge1 : (1 : ℝ) ≤ 2 * P_h := by linarith
  let δ : ℝ := (1 : ℝ) / (2 * (s : ℝ))
  have hδ : 0 < δ := by positivity
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNge16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hN12_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h4 : (4 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [hsq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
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
  -- Rewrite the Weyl sum in terms of `eCircle`.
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
  -- Split `[0, N)` into `[0, N₀)` and `[N₀, N)`.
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
  -- Partition `[N₀, N)` along the sorted list of growing-smooth kicks in `(N₀, N)`.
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
    have hsub : K_in ⊆ (Finset.Icc 1 N).filter (IsSmooth S) := by
      intro m hm
      have hm' := Finset.mem_filter.mp hm
      have hIoo := Finset.mem_Ioo.mp hm'.1
      have hsm_SN := isSmooth_coprimePrimesUpTo_of_isGrowSmooth hy_mono hIoo.2.le hm'.2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hIoo.2.le⟩, hsm_SN.1,
          fun p hp hpm => hSN (hsm_SN.2 p hp hpm)⟩
    exact (Finset.card_le_card hsub).trans
      (smooth_count_le_log_pow S (fun p hp => (hS p hp).1) N)
  -- Uniform bound per plateau `(n₀, n₁) ∈ splitIntervals N₀ L_kicks N`.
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
      -- Split `[n₀, n₁)` into main trimmed interval `[n₀, n₁ - Δ)` and tail `[n₁ - Δ, n₁)`.
      rw [← Finset.sum_Ico_consecutive F hn0_le_trim htrim_le_n1]
      have htail_norm : ‖∑ n ∈ Finset.Ico (n₁ - Δ) n₁, F n‖ ≤ (Δ : ℝ) := by
        calc
          ‖∑ n ∈ Finset.Ico (n₁ - Δ) n₁, F n‖
            ≤ ∑ n ∈ Finset.Ico (n₁ - Δ) n₁, ‖F n‖ := norm_sum_le _ _
          _ = ((n₁ - (n₁ - Δ) : ℕ) : ℝ) := by simp [F, norm_eCircle, Nat.card_Ico]
          _ = (Δ : ℝ) := by
            have : n₁ - (n₁ - Δ) = Δ := by omega
            rw [this]
      -- Set up the exact rational approximation on `[n₀, n₁ - Δ)`.
      let q_h : ℚ := (h : ℚ) * growSmoothPartialRat b y n₀
      let a : ℤ := q_h.num
      let M : ℕ := q_h.den
      obtain ⟨hM_ge1, hM_cop, hM_smooth_n0, hM_le_n0, hM_lo_n0⟩ :=
        growSmooth_no_cancellation b (by omega) y hy_mono hy1 (by omega : 1 ≤ n₀) hh
      have hSn0_sub_S : coprimePrimesUpTo b (y n₀) ⊆ S :=
        (coprimePrimesUpTo_mono b (hy_mono (by omega : n₀ ≤ N))).trans hSN
      have hM_smooth_S : ∀ q, q.Prime → q ∣ M → q ∈ S := fun q hq hqM =>
        hSn0_sub_S (hM_smooth_n0.2 q hq hqM)
      let G : ℕ → ℂ := fun n => eCircle ((a : ℝ) * (b : ℝ) ^ (n - n₀) / (M : ℝ))
      -- Bound perturbation `‖F n - G n‖ ≤ 4 * π * h / N ^ 2` for `n ∈ [n₀, n₁ - Δ)`.
      have hpert : ∀ n ∈ Finset.Ico n₀ (n₁ - Δ),
          ‖F n - G n‖ ≤ 4 * Real.pi * (h : ℝ) / (N : ℝ) ^ 2 := by
        intro n hn
        have hn_ge : n₀ ≤ n := (Finset.mem_Ico.mp hn).1
        have hn_lt : n < n₁ - Δ := (Finset.mem_Ico.mp hn).2
        have hΔ_le_diff : Δ ≤ n₁ - n := by omega
        obtain ⟨T, hT_nn, hT_le, hdecomp⟩ :=
          growSmoothBBP_plateau_decomp b hb y (by omega : 1 ≤ n₀) hn_ge (by omega : n < n₁)
            hkick_free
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
      -- Bound the main geometric exponential sum via `hPS`.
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
              dsimp only [δ]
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
  -- Sum the plateau bounds across all intervals in `splitIntervals N₀ L_kicks N`.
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
  -- Combine prefix and plateau sum, then divide by `N`.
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

/-! ### Adaptive threshold sequence and growing smoothness bound -/

/-- At each smoothness stage `k`, `incomplete_geom_expSum_power_saving` supplies a clamped exponent
`0 < σ ≤ 1`, constant `C > 0`, and threshold `M_k` beyond which the stage-`k` kick-count and
exponential-sum errors sum to at most `1 / (k + 1)`. -/
theorem exists_stage_threshold (b : ℕ) (hb : 2 ≤ b) (k : ℕ) :
    ∃ M_k : ℕ, ∃ σ C : ℝ,
      0 < σ ∧ σ ≤ 1 ∧ 0 < C ∧
      (∀ (M : ℕ), 1 ≤ M →
        (∀ q, q.Prime → q ∣ M →
          q ∈ coprimePrimesUpTo b (smallestCoprimePrime b (by omega) + k)) →
        ∀ (a : ℤ), Nat.Coprime a.natAbs M →
        ∀ (L : ℕ),
          (M : ℝ) ^ ((1 : ℝ) /
            (2 * ((coprimePrimesUpTo b (smallestCoprimePrime b (by omega) + k)).card : ℝ))) ≤
              (L : ℝ) →
          ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ))‖ ≤
            C * (L : ℝ) * (M : ℝ) ^ (-σ)) ∧
      (∀ N : ℕ, M_k ≤ N →
        2 * ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^
            (coprimePrimesUpTo b (smallestCoprimePrime b (by omega) + k)).card + 1) *
            (N : ℝ) ^ (-(1 : ℝ) / 4) +
          C * (N : ℝ) ^ (-(σ / 2)) ≤ 1 / ((k : ℝ) + 1)) := by
  let p₁ : ℕ := smallestCoprimePrime b (by omega)
  let S_k : Finset ℕ := coprimePrimesUpTo b (p₁ + k)
  have hS_ne : S_k.Nonempty :=
    coprimePrimesUpTo_nonempty b (by omega) (Nat.le_add_right p₁ k)
  have hS : ∀ p ∈ S_k, p.Prime ∧ p.Coprime b := coprimePrimesUpTo_props b (p₁ + k)
  have hs_pos : 0 < S_k.card := Finset.card_pos.mpr hS_ne
  let δ : ℝ := (1 : ℝ) / (2 * (S_k.card : ℝ))
  have hδ : 0 < δ := by positivity
  obtain ⟨σ₀, hσ₀_pos, C, hC_pos, hPS₀⟩ :=
    incomplete_geom_expSum_power_saving b hb S_k hS δ hδ
  let σ : ℝ := min σ₀ 1
  have hσ_pos : 0 < σ := lt_min hσ₀_pos zero_lt_one
  have hσ_le1 : σ ≤ 1 := min_le_right _ _
  have hPS :
      ∀ (M : ℕ), 1 ≤ M → (∀ q, q.Prime → q ∣ M → q ∈ S_k) →
      ∀ (a : ℤ), Nat.Coprime a.natAbs M →
      ∀ (L : ℕ), (M : ℝ) ^ δ ≤ (L : ℝ) →
        ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * (b : ℝ) ^ n / (M : ℝ))‖ ≤
          C * (L : ℝ) * (M : ℝ) ^ (-σ) := by
    intro M hM hM_smooth a ha L hL
    have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hpow : (M : ℝ) ^ (-σ₀) ≤ (M : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_exponent_le hMge1 (neg_le_neg (min_le_left _ _))
    exact (hPS₀ M hM hM_smooth a ha L hL).trans
      (mul_le_mul_of_nonneg_left hpow (by positivity))
  have herr_zero :
      Filter.Tendsto
        (fun N : ℕ =>
          2 * ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ S_k.card + 1) * (N : ℝ) ^ (-(1 : ℝ) / 4) +
            C * (N : ℝ) ^ (-(σ / 2)))
        Filter.atTop (nhds 0) := by
    have ht1a :
        Filter.Tendsto
          (fun N : ℕ => (((Nat.log 2 N : ℕ) : ℝ) + 1) ^ S_k.card * (N : ℝ) ^ (-(1 : ℝ) / 4))
          Filter.atTop (nhds 0) := by
      simpa only [neg_div] using
        grow_tendsto_nat_log_add_one_pow_mul_rpow_neg (le_refl 2) S_k.card
          (by norm_num : (0 : ℝ) < 1 / 4)
    have ht1b : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 4))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, neg_div] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)).comp
          tendsto_natCast_atTop_atTop
    have ht1 :
        Filter.Tendsto
          (fun N : ℕ =>
            2 * ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ S_k.card + 1) * (N : ℝ) ^ (-(1 : ℝ) / 4))
          Filter.atTop (nhds 0) := by
      have hsum := (ht1a.add ht1b).const_mul 2
      simp only [add_zero, mul_zero] at hsum
      exact hsum.congr fun N => by ring
    have ht2 : Filter.Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(σ / 2)))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < σ / 2)).comp
          tendsto_natCast_atTop_atTop).const_mul C
    simpa only [add_zero] using ht1.add ht2
  have hpos_eps : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hev := herr_zero.eventually (Iio_mem_nhds hpos_eps)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M_k, hMk⟩ := hev
  exact ⟨M_k, σ, C, hσ_pos, hσ_le1, hC_pos, hPS, fun N hN => (hMk N hN).le⟩

/-- Strictly increasing adaptive threshold sequence `T : ℕ → ℕ` with `T 0 = 0` and
`T (k + 1) ≥ max (T k + 1) M_{k+1}`. -/
@[expose] noncomputable def adaptiveThreshold (b : ℕ) (hb : 2 ≤ b) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      max (adaptiveThreshold b hb k + 1)
        (Classical.choose (exists_stage_threshold b hb (k + 1)))

/-- `adaptiveThreshold b hb` is strictly increasing. -/
theorem adaptiveThreshold_strictMono (b : ℕ) (hb : 2 ≤ b) :
    StrictMono (adaptiveThreshold b hb) :=
  strictMono_nat_of_lt_succ fun k => by
    simp only [adaptiveThreshold]
    omega

/-- `k ≤ adaptiveThreshold b hb k` for every `k : ℕ`. -/
theorem le_adaptiveThreshold (b : ℕ) (hb : 2 ≤ b) (k : ℕ) :
    k ≤ adaptiveThreshold b hb k :=
  (adaptiveThreshold_strictMono b hb).id_le k

/-- For every `k ≥ 1`, `adaptiveThreshold b hb k` dominates the stage-`k` threshold `M_k`. -/
theorem stageMinN_le_adaptiveThreshold (b : ℕ) (hb : 2 ≤ b) {k : ℕ} (hk : 1 ≤ k) :
    Classical.choose (exists_stage_threshold b hb k) ≤ adaptiveThreshold b hb k := by
  cases k with
  | zero => omega
  | succ j =>
    simp only [adaptiveThreshold]
    exact le_max_right _ _

/-- Every natural number `m` lies strictly below `adaptiveThreshold b hb (k + 1)` for some `k`. -/
theorem exists_lt_adaptiveThreshold_succ (b : ℕ) (hb : 2 ≤ b) (m : ℕ) :
    ∃ k : ℕ, m < adaptiveThreshold b hb (k + 1) :=
  ⟨m, lt_of_lt_of_le (Nat.lt_succ_self m) (le_adaptiveThreshold b hb (m + 1))⟩

/-- The unique stage index `k` such that `T k ≤ m < T (k + 1)`. -/
@[expose] noncomputable def adaptiveStage (b : ℕ) (hb : 2 ≤ b) (m : ℕ) : ℕ :=
  Nat.find (exists_lt_adaptiveThreshold_succ b hb m)

/-- The adaptive growing smoothness bound `y(m) = p₁ + k` on `[T k, T (k + 1))`. -/
@[expose] noncomputable def adaptiveSmoothBound (b : ℕ) (hb : 2 ≤ b) (m : ℕ) : ℕ :=
  smallestCoprimePrime b (by omega) + adaptiveStage b hb m

/-- Lower bound `adaptiveThreshold b hb (adaptiveStage b hb m) ≤ m`. -/
theorem adaptiveThreshold_adaptiveStage_le (b : ℕ) (hb : 2 ≤ b) (m : ℕ) :
    adaptiveThreshold b hb (adaptiveStage b hb m) ≤ m := by
  cases h : adaptiveStage b hb m with
  | zero =>
    simp [adaptiveThreshold]
  | succ j =>
    have hlt : j < adaptiveStage b hb m := by omega
    have hnot : ¬ m < adaptiveThreshold b hb (j + 1) :=
      Nat.find_min (exists_lt_adaptiveThreshold_succ b hb m) hlt
    omega

/-- Upper bound `m < adaptiveThreshold b hb (adaptiveStage b hb m + 1)`. -/
theorem lt_adaptiveThreshold_adaptiveStage_succ (b : ℕ) (hb : 2 ≤ b) (m : ℕ) :
    m < adaptiveThreshold b hb (adaptiveStage b hb m + 1) :=
  Nat.find_spec (exists_lt_adaptiveThreshold_succ b hb m)

/-- If `adaptiveThreshold b hb k ≤ m`, then `k ≤ adaptiveStage b hb m`. -/
theorem le_adaptiveStage_of_threshold_le (b : ℕ) (hb : 2 ≤ b) {k m : ℕ}
    (hm : adaptiveThreshold b hb k ≤ m) :
    k ≤ adaptiveStage b hb m := by
  by_contra hlt
  have h1 : adaptiveStage b hb m + 1 ≤ k := by omega
  have h2 : m < adaptiveThreshold b hb (adaptiveStage b hb m + 1) :=
    lt_adaptiveThreshold_adaptiveStage_succ b hb m
  have h3 : adaptiveThreshold b hb (adaptiveStage b hb m + 1) ≤ adaptiveThreshold b hb k :=
    (adaptiveThreshold_strictMono b hb).monotone h1
  omega

/-- `adaptiveStage b hb` is monotone. -/
theorem adaptiveStage_monotone (b : ℕ) (hb : 2 ≤ b) :
    Monotone (adaptiveStage b hb) := by
  intro m₁ m₂ hle
  exact Nat.find_min' (exists_lt_adaptiveThreshold_succ b hb m₁)
    (lt_of_le_of_lt hle (lt_adaptiveThreshold_adaptiveStage_succ b hb m₂))

/-- `adaptiveStage b hb` diverges to `∞`. -/
theorem adaptiveStage_tendsto (b : ℕ) (hb : 2 ≤ b) :
    Filter.Tendsto (adaptiveStage b hb) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro k
  exact ⟨adaptiveThreshold b hb k, fun m hm => le_adaptiveStage_of_threshold_le b hb hm⟩

/-- `adaptiveSmoothBound b hb` is monotone. -/
theorem adaptiveSmoothBound_monotone (b : ℕ) (hb : 2 ≤ b) :
    Monotone (adaptiveSmoothBound b hb) := fun _ _ hle =>
  Nat.add_le_add_left (adaptiveStage_monotone b hb hle) _

/-- `adaptiveSmoothBound b hb` diverges to `∞`. -/
theorem adaptiveSmoothBound_tendsto (b : ℕ) (hb : 2 ≤ b) :
    Filter.Tendsto (adaptiveSmoothBound b hb) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp (adaptiveStage_tendsto b hb)) B
  refine ⟨N, fun m hm => ?_⟩
  have h1 := hN m hm
  unfold adaptiveSmoothBound
  omega

/-- Every prime coprime to `b` divides infinitely many active terms of
`growSmoothBBP b (adaptiveSmoothBound b hb)`. -/
theorem adaptiveSmoothBound_infinitely_many_multiples (b : ℕ) (hb : 2 ≤ b)
    (p : ℕ) (hp : p.Prime) (hcop : p.Coprime b) (N : ℕ) :
    ∃ m ≥ N, IsGrowSmooth (adaptiveSmoothBound b hb) b m ∧ p ∣ m := by
  let p₁ : ℕ := smallestCoprimePrime b (by omega)
  have hp1_le_p : p₁ ≤ p := smallestCoprimePrime_le b (by omega) hp hcop
  let k : ℕ := p - p₁
  let e : ℕ := max N (adaptiveThreshold b hb k) + 1
  refine ⟨p ^ e, ?_, ?_, dvd_pow_self p (by omega)⟩
  · have hlt : e < p ^ e := Nat.lt_pow_self hp.one_lt
    omega
  · refine ⟨Nat.one_le_pow _ _ hp.pos, hcop.pow_left e, fun q hq hqdvd => ?_⟩
    have hqp : q = p := ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqdvd)).symm
    have hTk_le : adaptiveThreshold b hb k ≤ p ^ e := by
      have hlt : e < p ^ e := Nat.lt_pow_self hp.one_lt
      omega
    have hk_le : k ≤ adaptiveStage b hb (p ^ e) :=
      le_adaptiveStage_of_threshold_le b hb hTk_le
    rw [hqp]
    unfold adaptiveSmoothBound
    change p ≤ p₁ + adaptiveStage b hb (p ^ e)
    omega

/-! ### Weyl convergence, normality, and disjunctivity for `growSmoothBBP` -/

/-- Every positive-frequency Weyl average of the base-`b` orbit of
`growSmoothBBP b (adaptiveSmoothBound b hb)` vanishes. -/
theorem tendsto_weyl_growSmoothBBP (b : ℕ) (hb : 2 ≤ b) (h : ℕ) (hh : 0 < h) :
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ n ∈ Finset.range N,
          Complex.exp
            (2 * Real.pi * Complex.I * (h : ℂ) *
              (((b : ℝ) ^ n * growSmoothBBP b (adaptiveSmoothBound b hb) : ℝ) : ℂ))) /
          (N : ℂ))
      Filter.atTop (nhds 0) := by
  let y : ℕ → ℕ := adaptiveSmoothBound b hb
  let p₁ : ℕ := smallestCoprimePrime b (by omega)
  have hp1_prime : p₁.Prime := smallestCoprimePrime_prime b (by omega)
  let P_h : ℝ := (p₁ : ℝ) ^ (h.factorization p₁ + 1)
  have hPh_pos : 0 < P_h := pow_pos (Nat.cast_pos.mpr hp1_prime.pos) _
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let g : ℕ → ℝ := fun N =>
    (N : ℝ) ^ (-(1 : ℝ) / 2) +
      4 * Real.pi * (h : ℝ) * (N : ℝ) ^ (-(2 : ℝ)) +
      (1 + 2 * P_h) * (1 / ((adaptiveStage b hb N : ℝ) + 1))
  have hg_zero : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have ht1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, neg_div] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)).comp
          tendsto_natCast_atTop_atTop
    have ht2 : Filter.Tendsto (fun N : ℕ => 4 * Real.pi * (h : ℝ) * (N : ℝ) ^ (-(2 : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
          tendsto_natCast_atTop_atTop).const_mul (4 * Real.pi * (h : ℝ))
    have hstage_R :
        Filter.Tendsto (fun N : ℕ => (adaptiveStage b hb N : ℝ) + 1)
          Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.comp (adaptiveStage_tendsto b hb)).atTop_add tendsto_const_nhds
    have ht3 :
        Filter.Tendsto
          (fun N : ℕ => (1 + 2 * P_h) * (1 / ((adaptiveStage b hb N : ℝ) + 1)))
          Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun N : ℕ => 1 / ((adaptiveStage b hb N : ℝ) + 1))
          Filter.atTop (nhds 0) := by
        simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hstage_R
      simpa only [mul_zero] using hinv.const_mul (1 + 2 * P_h)
    simpa only [add_zero] using (ht1.add ht2).add ht3
  have hev_trim : ∀ᶠ N : ℕ in Filter.atTop,
      ((2 * Nat.log b N + 2 : ℕ) : ℝ) + 1 + (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by
    have hlim : Filter.Tendsto
        (fun N : ℕ =>
          2 * (((Nat.log b N : ℕ) : ℝ) + 1) * (N : ℝ) ^ (-(3 : ℝ) / 4) +
            (N : ℝ) ^ (-(3 : ℝ) / 4) + (N : ℝ) ^ (-(1 : ℝ) / 4))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto
          (fun N : ℕ => 2 * ((((Nat.log b N : ℕ) : ℝ) + 1) ^ 1 * (N : ℝ) ^ (-((3 : ℝ) / 4))))
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using
          (grow_tendsto_nat_log_add_one_pow_mul_rpow_neg hb 1
            (by norm_num : (0 : ℝ) < 3 / 4)).const_mul 2
      have h2 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(3 : ℝ) / 4))
          Filter.atTop (nhds 0) := by
        simpa only [Function.comp_def, neg_div] using
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
            tendsto_natCast_atTop_atTop
      have h3 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 4))
          Filter.atTop (nhds 0) := by
        simpa only [Function.comp_def, neg_div] using
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
            tendsto_natCast_atTop_atTop
      have h1' : Filter.Tendsto
          (fun N : ℕ => 2 * (((Nat.log b N : ℕ) : ℝ) + 1) * (N : ℝ) ^ (-(3 : ℝ) / 4))
          Filter.atTop (nhds 0) :=
        h1.congr fun N => by rw [pow_one, neg_div]; ring
      simpa only [add_zero] using (h1'.add h2).add h3
    filter_upwards [hlim.eventually (Iio_mem_nhds zero_lt_one),
      Filter.eventually_ge_atTop 1] with N hlt hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN34_pos : (0 : ℝ) < (N : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hNpos _
    have hmul := mul_le_mul_of_nonneg_right hlt.le hN34_pos.le
    rw [one_mul] at hmul
    have hsimp :
        (2 * (((Nat.log b N : ℕ) : ℝ) + 1) * (N : ℝ) ^ (-(3 : ℝ) / 4) +
          (N : ℝ) ^ (-(3 : ℝ) / 4) + (N : ℝ) ^ (-(1 : ℝ) / 4)) * (N : ℝ) ^ ((3 : ℝ) / 4) =
        ((2 * Nat.log b N + 2 : ℕ) : ℝ) + 1 + (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have hc1 : (N : ℝ) ^ (-(3 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) = 1 := by
        rw [← Real.rpow_add hNpos, show -(3 : ℝ) / 4 + (3 : ℝ) / 4 = 0 by norm_num, Real.rpow_zero]
      have hc2 : (N : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hNpos]
        congr 1
        norm_num
      push_cast
      calc
        (2 * ((Nat.log b N : ℝ) + 1) * (N : ℝ) ^ (-(3 : ℝ) / 4) +
            (N : ℝ) ^ (-(3 : ℝ) / 4) + (N : ℝ) ^ (-(1 : ℝ) / 4)) * (N : ℝ) ^ ((3 : ℝ) / 4)
          = 2 * ((Nat.log b N : ℝ) + 1) * ((N : ℝ) ^ (-(3 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4)) +
              (N : ℝ) ^ (-(3 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) +
              (N : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) := by ring
        _ = 2 * ((Nat.log b N : ℝ) + 1) * 1 + 1 + (N : ℝ) ^ ((1 : ℝ) / 2) := by rw [hc1, hc2]
        _ = 2 * (Nat.log b N : ℝ) + 2 + 1 + (N : ℝ) ^ ((1 : ℝ) / 2) := by ring
    linarith
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hg_zero
  filter_upwards [hev_trim, Filter.eventually_ge_atTop 16,
    Filter.eventually_ge_atTop (adaptiveThreshold b hb 1)] with N htrim hN16 hNT1
  set k : ℕ := adaptiveStage b hb N
  have hk_ge1 : 1 ≤ k := le_adaptiveStage_of_threshold_le b hb hNT1
  have hMk_le_N : Classical.choose (exists_stage_threshold b hb k) ≤ N :=
    (stageMinN_le_adaptiveThreshold b hb hk_ge1).trans (adaptiveThreshold_adaptiveStage_le b hb N)
  obtain ⟨σ, C, hσ_pos, hσ_le1, hC_pos, hPS, herr⟩ :=
    Classical.choose_spec (exists_stage_threshold b hb k)
  let S_k : Finset ℕ := coprimePrimesUpTo b (p₁ + k)
  have hS_ne : S_k.Nonempty := coprimePrimesUpTo_nonempty b (by omega) (Nat.le_add_right p₁ k)
  have hS : ∀ p ∈ S_k, p.Prime ∧ p.Coprime b := coprimePrimesUpTo_props b (p₁ + k)
  have hy1 : p₁ ≤ y 1 := Nat.le_add_right p₁ _
  have hbound :=
    weyl_avg_growSmoothBBP_le b hb y (adaptiveSmoothBound_monotone b hb) hy1 hh hN16 htrim
      S_k hS_ne hS (by rfl) hσ_pos hσ_le1 hC_pos hPS
  have herr_N := herr N hMk_le_N
  set E₁ : ℝ := 2 * ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ S_k.card + 1) * (N : ℝ) ^ (-(1 : ℝ) / 4)
  set E₂ : ℝ := C * (N : ℝ) ^ (-(σ / 2))
  have hE₁_nn : 0 ≤ E₁ := by positivity
  have hE₂_nn : 0 ≤ E₂ := by positivity
  have hcomb : E₁ + C * (2 * P_h) * (N : ℝ) ^ (-(σ / 2)) ≤ (1 + 2 * P_h) * (E₁ + E₂) := by
    have heq : C * (2 * P_h) * (N : ℝ) ^ (-(σ / 2)) = (2 * P_h) * E₂ := by
      dsimp only [E₂]
      ring
    rw [heq]
    nlinarith
  have hcomb2 : (1 + 2 * P_h) * (E₁ + E₂) ≤ (1 + 2 * P_h) * (1 / ((k : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left herr_N (by positivity)
  dsimp only [g]
  linarith

/-- Unconditional base-`b` normality of the adaptive growing-smoothness BBP constant
`growSmoothBBP b (adaptiveSmoothBound b hb)`. -/
theorem isNormalInBase_growSmoothBBP (b : ℕ) (hb : 2 ≤ b) :
    IsNormalInBase b (growSmoothBBP b (adaptiveSmoothBound b hb)) :=
  isEquidistributed_of_weyl_criterion_pos
    (fun n : ℕ => (b : ℝ) ^ n * growSmoothBBP b (adaptiveSmoothBound b hb))
    fun h hh => tendsto_weyl_growSmoothBBP b hb h hh

/-- Unconditional base-`b` disjunctivity of the adaptive growing-smoothness BBP constant
`growSmoothBBP b (adaptiveSmoothBound b hb)`. -/
theorem isDisjunctive_growSmoothBBP (b : ℕ) (hb : 2 ≤ b) :
    IsDisjunctive b (growSmoothBBP b (adaptiveSmoothBound b hb)) :=
  isDisjunctive_of_isNormalInBase b hb (growSmoothBBP b (adaptiveSmoothBound b hb))
    (growSmoothBBP_nonneg b hb (adaptiveSmoothBound b hb))
    (isNormalInBase_growSmoothBBP b hb)

/-- **Unconditional base-`b` normality and disjunctivity of an infinite-prime growing-smoothness
BBP constant**: for every base `b ≥ 2`, there exists a monotone threshold function `y : ℕ → ℕ`
with `y(m) → ∞` such that every prime coprime to `b` divides infinitely many active terms of
`growSmoothBBP b y`, and `growSmoothBBP b y` is both normal and disjunctive in base `b`. -/
theorem exists_growSmoothBBP_isNormalInBase (b : ℕ) (hb : 2 ≤ b) :
    ∃ y : ℕ → ℕ,
      Monotone y ∧
      Filter.Tendsto y Filter.atTop Filter.atTop ∧
      (∀ p : ℕ, p.Prime → Nat.Coprime p b → ∀ N : ℕ, ∃ m ≥ N, IsGrowSmooth y b m ∧ p ∣ m) ∧
      IsNormalInBase b (growSmoothBBP b y) ∧
      IsDisjunctive b (growSmoothBBP b y) :=
  ⟨adaptiveSmoothBound b hb,
    adaptiveSmoothBound_monotone b hb,
    adaptiveSmoothBound_tendsto b hb,
    adaptiveSmoothBound_infinitely_many_multiples b hb,
    isNormalInBase_growSmoothBBP b hb,
    isDisjunctive_growSmoothBBP b hb⟩

end PiDisjunctivity.Stoneham
