/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.Stoneham.MultiPrimeExpSum
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

/-!
# Unconditional base-`b` normality of `S`-smooth BBP constants

This module proves unconditional base-`b` normality (and hence disjunctivity) of the `S`-smooth
BBP constant `smoothBBP b S = ∑'_{m ≥ 1, S-smooth} 1 / (m * b ^ m)` for every base `b ≥ 2` and
every finite nonempty set `S` of primes coprime to `b`:

1. `IsSmooth`, `smoothBBP`, `summable_smoothBBP`, and `smoothBBP_nonneg`.
2. `smooth_count_le_log_pow`: logarithmic counting bound `#(K(N)) ≤ (Nat.log 2 N + 1) ^ S.card`
   for `S`-smooth integers in `[1, N]`.
3. `smallest_prime_no_cancellation`: ultrametric non-cancellation at `p₁ = min S` for the
   partial rational orbit sum `smoothPartialRat b S n₀`, giving `S`-smooth reduced denominators
   `M` with `n₀ / p₁ ^ (v_{p₁}(h) + 1) ≤ M ≤ n₀ ^ S.card`.
4. `tendsto_weyl_smoothBBP`: plateau partition, tail trimming, and
   `incomplete_geom_expSum_power_saving` showing all positive-frequency Weyl averages vanish.
5. `isNormalInBase_smoothBBP` and `isDisjunctive_smoothBBP`: main unconditional normality and
   disjunctivity theorems.
-/

public section

namespace PiDisjunctivity.Stoneham

open scoped Real

/-! ### `S`-smooth predicate and `S`-smooth BBP constant -/

/-- A natural number `m` is `S`-smooth if `1 ≤ m` and every prime divisor of `m` belongs to `S`. -/
@[expose] def IsSmooth (S : Finset ℕ) (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ∈ S

/-- The `S`-smooth BBP constant `∑'_{m ≥ 1, S-smooth} 1 / (m * b ^ m)`. -/
@[expose] noncomputable def smoothBBP (b : ℕ) (S : Finset ℕ) : ℝ :=
  open scoped Classical in
  ∑' m : ℕ, if IsSmooth S m then (1 : ℝ) / ((m : ℝ) * (b : ℝ) ^ m) else 0

/-- The defining series of `smoothBBP b S` is summable for every base `b ≥ 2`. -/
theorem summable_smoothBBP (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ) :
    open scoped Classical in
    Summable (fun m : ℕ => if IsSmooth S m then (1 : ℝ) / ((m : ℝ) * (b : ℝ) ^ m) else 0) := by
  classical
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hbinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < b by omega))
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_)
    (summable_geometric_of_lt_one (by positivity) hbinv_lt)
  · split_ifs <;> positivity
  · split_ifs with hm
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
      have hbm : (0 : ℝ) < (b : ℝ) ^ m := pow_pos hbpos m
      rw [inv_pow, ← one_div]
      exact one_div_le_one_div_of_le hbm (le_mul_of_one_le_left hbm.le hm1)
    · positivity

/-- The `S`-smooth BBP constant `smoothBBP b S` is nonnegative. -/
theorem smoothBBP_nonneg (b : ℕ) (_hb : 2 ≤ b) (S : Finset ℕ) : 0 ≤ smoothBBP b S := by
  classical
  unfold smoothBBP
  refine tsum_nonneg fun m => ?_
  split_ifs <;> positivity

/-! ### Counting `S`-smooth integers up to `N` -/

/-- The number of `S`-smooth integers in `[1, N]` is at most `(Nat.log 2 N + 1) ^ S.card`. -/
theorem smooth_count_le_log_pow (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    open scoped Classical in
    ((Finset.Icc 1 N).filter (IsSmooth S)).card ≤ (Nat.log 2 N + 1) ^ S.card := by
  classical
  let K : Finset ℕ := (Finset.Icc 1 N).filter (IsSmooth S)
  let B : Finset (S → ℕ) := Fintype.piFinset fun _ : S => Finset.range (Nat.log 2 N + 1)
  have hcardB : B.card = (Nat.log 2 N + 1) ^ S.card := by
    simp only [B, Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe]
  rw [← hcardB]
  refine Finset.card_le_card_of_injOn (fun m p => m.factorization p.val) ?_ ?_
  · intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hIcc := Finset.mem_Icc.mp hm'.1
    simp only [B, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro p
    have hp_ge2 : 2 ≤ p.val := (hS p.val p.property).two_le
    have hpow_le : 2 ^ m.factorization p.val ≤ N := by
      calc
        2 ^ m.factorization p.val ≤ p.val ^ m.factorization p.val :=
          Nat.pow_le_pow_left hp_ge2 _
        _ ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p.val)
        _ ≤ N := hIcc.2
    exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num : 1 < 2) hpow_le)
  · intro m₁ hm₁ m₂ hm₂ heq
    have hm₁' := Finset.mem_filter.mp hm₁
    have hm₂' := Finset.mem_filter.mp hm₂
    rw [smooth_eq_prod_prime_pow S hm₁'.2.1 hm₁'.2.2,
      smooth_eq_prod_prime_pow S hm₂'.2.1 hm₂'.2.2]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hfac : m₁.factorization p = m₂.factorization p := congrFun heq ⟨p, hp⟩
    rw [hfac]

/-! ### Ultrametric denominator lemmas for rational sums -/

private lemma rat_den_dvd_of_mul_int (q : ℚ) (D : ℕ) (hD : ∃ k : ℤ, q * (D : ℚ) = (k : ℚ)) :
    q.den ∣ D := by
  obtain ⟨k, hk⟩ := hD
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcrossQ : (q.num : ℚ) * (D : ℚ) = (k : ℚ) * (q.den : ℚ) := by
    rw [← Rat.num_div_den q] at hk
    field_simp [hden_ne] at hk
    linarith
  have hcrossZ : q.num * (D : ℤ) = k * (q.den : ℤ) := by exact_mod_cast hcrossQ
  have hcrossN : q.num.natAbs * D = k.natAbs * q.den := by
    have h := congrArg Int.natAbs hcrossZ
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
  refine q.reduced.symm.dvd_of_dvd_mul_left ?_
  exact ⟨k.natAbs, by linarith⟩

private lemma rat_div_nat_den_dvd (a : ℤ) {m : ℕ} (hm : m ≠ 0) :
    ((a : ℚ) / (m : ℚ)).den ∣ m := by
  refine rat_den_dvd_of_mul_int ((a : ℚ) / (m : ℚ)) m ⟨a, ?_⟩
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  exact div_mul_cancel₀ (a : ℚ) hmQ

private lemma rat_div_nat_den_eq_of_coprime {a m : ℕ} (hm : m ≠ 0) (hcop : Nat.Coprime a m) :
    ((a : ℚ) / (m : ℚ)).den = m := by
  set q : ℚ := (a : ℚ) / (m : ℚ)
  have hdvd1 : q.den ∣ m := by
    simpa only [Int.cast_natCast] using rat_div_nat_den_dvd (a : ℤ) hm
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hdenQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcrossQ : (q.num : ℚ) * (m : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (m : ℚ) := Rat.num_div_den q
    field_simp [hmQ, hdenQ] at hq
    linarith
  have hcrossZ : q.num * (m : ℤ) = (a : ℤ) * (q.den : ℤ) := by exact_mod_cast hcrossQ
  have hcrossN : q.num.natAbs * m = a * q.den := by
    have h := congrArg Int.natAbs hcrossZ
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hdvd2 : m ∣ q.den := by
    refine hcop.symm.dvd_of_dvd_mul_left ?_
    exact ⟨q.num.natAbs, by linarith⟩
  exact Nat.dvd_antisymm hdvd1 hdvd2

private lemma rat_mul_den_eq_num (q : ℚ) : q * (q.den : ℚ) = (q.num : ℚ) := by
  have hdenQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  calc
    q * (q.den : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by rw [Rat.num_div_den]
    _ = (q.num : ℚ) := div_mul_cancel₀ _ hdenQ

private lemma rat_mul_nat_den_dvd (h : ℕ) (q : ℚ) : ((h : ℚ) * q).den ∣ q.den := by
  refine rat_den_dvd_of_mul_int ((h : ℚ) * q) q.den ⟨(h : ℤ) * q.num, ?_⟩
  calc
    ((h : ℚ) * q) * (q.den : ℚ) = (h : ℚ) * (q * (q.den : ℚ)) := by ring
    _ = (h : ℚ) * (q.num : ℚ) := by rw [rat_mul_den_eq_num]
    _ = (((h : ℤ) * q.num : ℤ) : ℚ) := by push_cast; rfl

private lemma rat_den_dvd_mul_mul_nat_den {h : ℕ} (q : ℚ) :
    q.den ∣ h * ((h : ℚ) * q).den := by
  set r : ℚ := (h : ℚ) * q
  refine rat_den_dvd_of_mul_int q (h * r.den) ⟨r.num, ?_⟩
  calc
    q * ((h * r.den : ℕ) : ℚ) = ((h : ℚ) * q) * (r.den : ℚ) := by push_cast; ring
    _ = r * (r.den : ℚ) := rfl
    _ = (r.num : ℚ) := rat_mul_den_eq_num r

private lemma rat_mul_nat_den_factorization_ge {h : ℕ} (hh : 0 < h) (q : ℚ) (p : ℕ) :
    q.den.factorization p - h.factorization p ≤ ((h : ℚ) * q).den.factorization p := by
  set r : ℚ := (h : ℚ) * q
  have hdvd : q.den ∣ h * r.den := rat_den_dvd_mul_mul_nat_den q
  have hle : q.den.factorization p ≤ (h * r.den).factorization p :=
    (Nat.factorization_le_iff_dvd q.den_nz (mul_ne_zero hh.ne' r.den_nz)).mpr hdvd p
  rw [Nat.factorization_mul hh.ne' r.den_nz, Finsupp.add_apply] at hle
  omega

private lemma rat_sum_den_dvd {ι : Type*} (T : Finset ι) (f : ι → ℚ) (D : ℕ)
    (hD : ∀ i ∈ T, (f i).den ∣ D) : (∑ i ∈ T, f i).den ∣ D := by
  have hterm : ∀ i ∈ T, ∃ k : ℤ, f i * (D : ℚ) = (k : ℚ) := by
    intro i hi
    obtain ⟨c, hc⟩ := hD i hi
    refine ⟨(f i).num * (c : ℤ), ?_⟩
    have hdenQ : ((f i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f i).den_nz
    conv_lhs => rw [← Rat.num_div_den (f i), hc]
    push_cast
    field_simp [hdenQ]
  classical
  choose g hg using hterm
  refine rat_den_dvd_of_mul_int (∑ i ∈ T, f i) D ⟨∑ i ∈ T.attach, g i.val i.property, ?_⟩
  rw [Finset.sum_mul, ← Finset.sum_attach T (fun i => f i * (D : ℚ))]
  push_cast
  exact Finset.sum_congr rfl fun i _ => hg i.val i.property

private lemma rat_add_den_dvd_lcm (q₁ q₂ : ℚ) :
    (q₁ + q₂).den ∣ Nat.lcm q₁.den q₂.den := by
  set D : ℕ := Nat.lcm q₁.den q₂.den
  obtain ⟨c₁, hc₁⟩ := Nat.dvd_lcm_left q₁.den q₂.den
  obtain ⟨c₂, hc₂⟩ := Nat.dvd_lcm_right q₁.den q₂.den
  refine rat_den_dvd_of_mul_int (q₁ + q₂) D ⟨q₁.num * (c₁ : ℤ) + q₂.num * (c₂ : ℤ), ?_⟩
  have h1 : q₁ * (D : ℚ) = ((q₁.num * (c₁ : ℤ) : ℤ) : ℚ) := by
    have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
    conv_lhs => rw [← Rat.num_div_den q₁, show D = q₁.den * c₁ from hc₁]
    push_cast
    field_simp [hd1]
  have h2 : q₂ * (D : ℚ) = ((q₂.num * (c₂ : ℤ) : ℤ) : ℚ) := by
    have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
    conv_lhs => rw [← Rat.num_div_den q₂, show D = q₂.den * c₂ from hc₂]
    push_cast
    field_simp [hd2]
  rw [add_mul, h1, h2]
  push_cast
  rfl

private lemma rat_add_den_factorization_le (q₁ q₂ : ℚ) (p : ℕ) :
    (q₁ + q₂).den.factorization p ≤ max (q₁.den.factorization p) (q₂.den.factorization p) := by
  have hdvd : (q₁ + q₂).den ∣ Nat.lcm q₁.den q₂.den := rat_add_den_dvd_lcm q₁ q₂
  have hlcm_ne : Nat.lcm q₁.den q₂.den ≠ 0 := Nat.lcm_ne_zero q₁.den_nz q₂.den_nz
  have hle : (q₁ + q₂).den.factorization p ≤ (Nat.lcm q₁.den q₂.den).factorization p :=
    (Nat.factorization_le_iff_dvd (q₁ + q₂).den_nz hlcm_ne).mpr hdvd p
  rw [Nat.factorization_lcm q₁.den_nz q₂.den_nz, Finsupp.sup_apply] at hle
  exact hle

private lemma rat_add_den_factorization_eq_left (q₁ q₂ : ℚ) (p : ℕ)
    (hlt : q₂.den.factorization p < q₁.den.factorization p) :
    (q₁ + q₂).den.factorization p = q₁.den.factorization p := by
  have hle : (q₁ + q₂).den.factorization p ≤ q₁.den.factorization p := by
    have h := rat_add_den_factorization_le q₁ q₂ p
    omega
  have hge : q₁.den.factorization p ≤ (q₁ + q₂).den.factorization p := by
    have h := rat_add_den_factorization_le (q₁ + q₂) (-q₂) p
    rw [add_neg_cancel_right, Rat.den_neg_eq_den] at h
    omega
  omega

private lemma rat_sum_den_factorization_lt {ι : Type*} (T : Finset ι) (f : ι → ℚ)
    (p E : ℕ) (hE : 0 < E) (hf : ∀ i ∈ T, (f i).den.factorization p < E) :
    (∑ i ∈ T, f i).den.factorization p < E := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Rat.den_zero, Nat.factorization_one, Finsupp.coe_zero,
      Pi.zero_apply]
    exact hE
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : (f a).den.factorization p < E := hf a (Finset.mem_insert_self a s)
    have h2 : (∑ i ∈ s, f i).den.factorization p < E :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hle := rat_add_den_factorization_le (f a) (∑ i ∈ s, f i) p
    omega

/-! ### Partial rational orbit sum and smallest-prime non-cancellation -/

/-- Partial rational orbit sum `q(n₀) = ∑_{1 ≤ m ≤ n₀, S-smooth} b ^ (n₀ - m) / m`. -/
@[expose] noncomputable def smoothPartialRat (b : ℕ) (S : Finset ℕ) (n₀ : ℕ) : ℚ :=
  open scoped Classical in
  ∑ m ∈ (Finset.Icc 1 n₀).filter (IsSmooth S), ((b : ℚ) ^ (n₀ - m)) / (m : ℚ)

/-- **Smallest-prime non-cancellation lemma**:
For `S` nonempty of primes coprime to `b`, `p₁ := S.min' hS_ne`, `n₀ ≥ 1`, and `h ≥ 1`, the
scaled partial rational sum `q_h := (h : ℚ) * smoothPartialRat b S n₀` has reduced denominator
`M = q_h.den` that is `S`-smooth, at most `n₀ ^ S.card`, and bounded below by
`n₀ / p₁ ^ (h.factorization p₁ + 1)`. -/
theorem smallest_prime_no_cancellation (b : ℕ) (S : Finset ℕ) (hS_ne : S.Nonempty)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {h : ℕ} (hh : 0 < h) :
    let p₁ : ℕ := S.min' hS_ne
    let q_h : ℚ := (h : ℚ) * smoothPartialRat b S n₀
    1 ≤ q_h.den ∧
      Nat.Coprime q_h.num.natAbs q_h.den ∧
      IsSmooth S q_h.den ∧
      q_h.den ≤ n₀ ^ S.card ∧
      (n₀ : ℝ) / ((p₁ : ℝ) ^ (h.factorization p₁ + 1)) ≤ (q_h.den : ℝ) := by
  classical
  intro p₁ q_h
  have hp1_mem : p₁ ∈ S := Finset.min'_mem S hS_ne
  have hp1 : p₁.Prime := (hS p₁ hp1_mem).1
  have hp1_cop : p₁.Coprime b := (hS p₁ hp1_mem).2
  have hp1_min : ∀ p ∈ S, p₁ ≤ p := fun p hp => Finset.min'_le S p hp
  set K : Finset ℕ := (Finset.Icc 1 n₀).filter (IsSmooth S)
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
  have hq0_dvd_D : (smoothPartialRat b S n₀).den ∣ D := by
    unfold smoothPartialRat
    refine rat_sum_den_dvd K _ D fun m hm => ?_
    have hm' := Finset.mem_filter.mp hm
    have hIcc := Finset.mem_Icc.mp hm'.1
    have hterm_dvd_m : (((b : ℚ) ^ (n₀ - m)) / (m : ℚ)).den ∣ m := by
      have hcast : ((b : ℚ) ^ (n₀ - m)) / (m : ℚ) = (((b ^ (n₀ - m) : ℕ) : ℤ) : ℚ) / (m : ℚ) := by
        push_cast
        rfl
      rw [hcast]
      exact rat_div_nat_den_dvd _ (by omega)
    have hm_dvd_D : m ∣ D := by
      rw [smooth_eq_prod_prime_pow S hm'.2.1 hm'.2.2]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hpS => ?_
      have hpow_le : p ^ m.factorization p ≤ n₀ :=
        (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)).trans hIcc.2
      exact Nat.pow_dvd_pow p (Nat.le_log_of_pow_le (hS p hpS).1.one_lt hpow_le)
    exact dvd_trans hterm_dvd_m hm_dvd_D
  have hM_dvd_D : q_h.den ∣ D :=
    dvd_trans (rat_mul_nat_den_dvd h (smoothPartialRat b S n₀)) hq0_dvd_D
  have hM_smooth : IsSmooth S q_h.den :=
    ⟨q_h.pos, fun q hq hd => hD_smooth.2 q hq (dvd_trans hd hM_dvd_D)⟩
  have hM_le : q_h.den ≤ n₀ ^ S.card :=
    (Nat.le_of_dvd (by omega) hM_dvd_D).trans hD_le
  -- Now prove exact `p₁`-adic valuation `(smoothPartialRat b S n₀).den.factorization p₁ = e₁`.
  set e₁ : ℕ := Nat.log p₁ n₀
  have hpe_mem : p₁ ^ e₁ ∈ K := by
    simp only [K, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.one_le_pow _ _ hp1.pos, Nat.pow_log_le_self p₁ (by omega)⟩,
      Nat.one_le_pow _ _ hp1.pos, fun q hq hqdvd => ?_⟩
    have hqp : q = p₁ := ((hp1.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqdvd)).symm
    rwa [hqp]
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
    have hqS : q ∈ S := hm'.2.2 q hq_prime hqm
    have hp1_le_r : p₁ ≤ r := (hp1_min q hqS).trans (Nat.le_of_dvd hr_pos hqr)
    have hpow_le : p₁ ^ (e₁ + 1) ≤ n₀ := by
      calc
        p₁ ^ (e₁ + 1) = p₁ ^ e₁ * p₁ := pow_succ p₁ e₁
        _ ≤ p₁ ^ e₁ * r := Nat.mul_le_mul_left _ hp1_le_r
        _ = m := hr.symm
        _ ≤ n₀ := hIcc.2
    have hlt : n₀ < p₁ ^ (e₁ + 1) := Nat.lt_pow_succ_log_self hp1.one_lt n₀
    omega
  have hq0_fac : (smoothPartialRat b S n₀).den.factorization p₁ = e₁ := by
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
      have hden1 : (smoothPartialRat b S n₀).den = 1 := by
        have hrat : smoothPartialRat b S n₀ = ((b ^ (n₀ - 1) : ℕ) : ℚ) := by
          unfold smoothPartialRat
          change ∑ m ∈ K, ((b : ℚ) ^ (n₀ - m)) / (m : ℚ) = _
          rw [hK_eq, Finset.sum_singleton]
          simp
        rw [hrat, Rat.den_natCast]
      rw [hden1, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply, he0]
    · have hsplit : smoothPartialRat b S n₀ =
          ((b : ℚ) ^ (n₀ - p₁ ^ e₁)) / ((p₁ ^ e₁ : ℕ) : ℚ) +
            ∑ m ∈ K.erase (p₁ ^ e₁), ((b : ℚ) ^ (n₀ - m)) / (m : ℚ) := by
        unfold smoothPartialRat
        change ∑ m ∈ K, ((b : ℚ) ^ (n₀ - m)) / (m : ℚ) = _
        exact (Finset.add_sum_erase K (fun m => ((b : ℚ) ^ (n₀ - m)) / (m : ℚ)) hpe_mem).symm
      have hmain_den : (((b : ℚ) ^ (n₀ - p₁ ^ e₁)) / ((p₁ ^ e₁ : ℕ) : ℚ)).den = p₁ ^ e₁ := by
        have hcast : ((b : ℚ) ^ (n₀ - p₁ ^ e₁)) / ((p₁ ^ e₁ : ℕ) : ℚ) =
            ((b ^ (n₀ - p₁ ^ e₁) : ℕ) : ℚ) / ((p₁ ^ e₁ : ℕ) : ℚ) := by
          push_cast
          rfl
        rw [hcast]
        refine rat_div_nat_den_eq_of_coprime (pow_ne_zero e₁ hp1.ne_zero) ?_
        exact (hp1_cop.symm.pow_left _).pow_right e₁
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
      rw [hsplit, rat_add_den_factorization_eq_left _ _ p₁ (by rw [hmain_fac]; exact hrest_lt),
        hmain_fac]
  have hM_fac : e₁ - h.factorization p₁ ≤ q_h.den.factorization p₁ := by
    have h1 := rat_mul_nat_den_factorization_ge hh (smoothPartialRat b S n₀) p₁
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

/-! ### Interval partitioning by a strictly increasing list of split points -/

/-- Consecutive subintervals `[n_j, n_{j+1})` partitioning `[a, b)` along interior split points. -/
private def splitIntervals : ℕ → List ℕ → ℕ → List (ℕ × ℕ)
  | a, [], b => [(a, b)]
  | a, x :: xs, b => (a, x) :: splitIntervals x xs b

private lemma splitIntervals_length (a : ℕ) (L : List ℕ) (b : ℕ) :
    (splitIntervals a L b).length = L.length + 1 := by
  induction L generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [splitIntervals, List.length_cons, ih]

private lemma sum_Ico_partition_by_list {α : Type*} [AddCommMonoid α] (f : ℕ → α)
    {a b : ℕ} (hab : a ≤ b) (L : List ℕ) (hL_sorted : L.Pairwise (· < ·))
    (hL_mem : ∀ x ∈ L, a < x ∧ x < b) :
    ∑ n ∈ Finset.Ico a b, f n =
      ((splitIntervals a L b).map (fun p => ∑ n ∈ Finset.Ico p.1 p.2, f n)).sum := by
  induction L generalizing a with
  | nil =>
    simp [splitIntervals]
  | cons x xs ih =>
    have hx := hL_mem x (List.mem_cons_self ..)
    have hxs_sorted : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hL_sorted).2
    have hxs_gt : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hL_sorted).1
    have hxs_mem : ∀ y ∈ xs, x < y ∧ y < b := fun y hy =>
      ⟨hxs_gt y hy, (hL_mem y (List.mem_cons_of_mem x hy)).2⟩
    rw [splitIntervals, List.map_cons, List.sum_cons,
      ← ih (by omega : x ≤ b) hxs_sorted hxs_mem,
      Finset.sum_Ico_consecutive f (by omega : a ≤ x) (by omega : x ≤ b)]

private lemma splitIntervals_mem_props {a b : ℕ} (hab : a < b) (L : List ℕ)
    (hL_sorted : L.Pairwise (· < ·)) (hL_mem : ∀ x ∈ L, a < x ∧ x < b)
    {p : ℕ × ℕ} (hp : p ∈ splitIntervals a L b) :
    a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b ∧ ∀ m, p.1 < m → m < p.2 → m ∉ L := by
  induction L generalizing a with
  | nil =>
    simp only [splitIntervals, List.mem_singleton] at hp
    subst hp
    exact ⟨le_rfl, hab, le_rfl, fun _ _ _ h => List.not_mem_nil h⟩
  | cons x xs ih =>
    have hx := hL_mem x (List.mem_cons_self ..)
    have hxs_sorted : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hL_sorted).2
    have hxs_gt : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hL_sorted).1
    have hxs_mem : ∀ y ∈ xs, x < y ∧ y < b := fun y hy =>
      ⟨hxs_gt y hy, (hL_mem y (List.mem_cons_of_mem x hy)).2⟩
    simp only [splitIntervals, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · refine ⟨le_rfl, hx.1, hx.2.le, fun m hm1 hm2 hmem => ?_⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · omega
      · have := hxs_gt m hmem'
        omega
    · obtain ⟨h1, h2, h3, h4⟩ := ih hx.2 hxs_sorted hxs_mem hp'
      refine ⟨hx.1.le.trans h1, h2, h3, fun m hm1 hm2 hmem => ?_⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · omega
      · exact h4 m hm1 hm2 hmem'

private lemma splitIntervals_sum_len {a b : ℕ} (hab : a ≤ b) (L : List ℕ)
    (hL_sorted : L.Pairwise (· < ·)) (hL_mem : ∀ x ∈ L, a < x ∧ x < b) :
    ((splitIntervals a L b).map (fun p => ((p.2 - p.1 : ℕ) : ℝ))).sum = ((b - a : ℕ) : ℝ) := by
  have h := sum_Ico_partition_by_list (fun _ : ℕ => (1 : ℝ)) hab L hL_sorted hL_mem
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at h
  exact h.symm

private lemma norm_list_sum_le_aux (L : List ℂ) : ‖L.sum‖ ≤ (L.map (fun z => ‖z‖)).sum := by
  induction L with
  | nil => simp
  | cons z zs ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le z zs.sum).trans (add_le_add le_rfl ih)

private lemma list_sum_map_le {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private lemma list_sum_map_add {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_sum_map_const {α : Type*} (L : List α) (c : ℝ) :
    (L.map (fun _ => c)).sum = (L.length : ℝ) * c := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

private lemma list_sum_map_mul_left {α : Type*} (L : List α) (c : ℝ) (f : α → ℝ) :
    (L.map (fun x => c * f x)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-! ### Perturbation bound for `eCircle` and series splitting on a kick-free plateau -/

private lemma eCircle_add_eq (x y : ℝ) : eCircle (x + y) = eCircle x * eCircle y := by
  rw [eCircle, eCircle, eCircle, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma norm_eCircle_eq_one (t : ℝ) : ‖eCircle t‖ = 1 := by
  rw [eCircle]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one,
      sub_zero, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, zero_add, Complex.one_im]
    have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        4 * Real.sin (θ / 2) ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq θ
      have hhalf : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h2 := Real.cos_two_mul (θ / 2)
        have hcs2 := Real.cos_sq_add_sin_sq (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at h2
        linarith
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs]
    linarith
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

private lemma norm_eCircle_add_sub_le (x y : ℝ) :
    ‖eCircle (x + y) - eCircle x‖ ≤ 2 * Real.pi * |y| := by
  have hfac : eCircle (x + y) - eCircle x = eCircle x * (eCircle y - 1) := by
    rw [eCircle_add_eq]
    ring
  rw [hfac, norm_mul, norm_eCircle_eq_one, one_mul, eCircle]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) =
      (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp]
  calc
    ‖Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) - 1‖
      ≤ |2 * Real.pi * y| := norm_exp_I_mul_sub_one_le (2 * Real.pi * y)
    _ = 2 * Real.pi * |y| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

private lemma smoothBBP_plateau_decomp (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ)
    {n₀ n₁ n : ℕ} (_hn₀ : 1 ≤ n₀) (hnn₀ : n₀ ≤ n) (hnn₁ : n < n₁)
    (hkick : ∀ m, n₀ < m → m < n₁ → ¬ IsSmooth S m) :
    ∃ T : ℝ, 0 ≤ T ∧
      T ≤ 2 * ((b : ℝ)⁻¹) ^ (n₁ - n) ∧
      (b : ℝ) ^ n * smoothBBP b S =
        (b : ℝ) ^ (n - n₀) * (smoothPartialRat b S n₀ : ℝ) + T := by
  classical
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hbinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < b by omega))
  let f : ℕ → ℝ := fun m => if IsSmooth S m then (1 : ℝ) / ((m : ℝ) * (b : ℝ) ^ m) else 0
  have hf_sum : Summable f := summable_smoothBBP b hb S
  have hsplit : smoothBBP b S = (∑ m ∈ Finset.range n₁, f m) + ∑' k : ℕ, f (k + n₁) := by
    unfold smoothBBP
    exact (hf_sum.sum_add_tsum_nat_add n₁).symm
  have hhead : ∑ m ∈ Finset.range n₁, f m =
      ∑ m ∈ (Finset.Icc 1 n₀).filter (IsSmooth S), (1 : ℝ) / ((m : ℝ) * (b : ℝ) ^ m) := by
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
      have hnot : ¬ IsSmooth S m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · intro hsm; exact absurd hsm.1 (by omega)
        · exact hkick m (by omega) hm
      simp only [f, hnot, ↓reduceIte]
    rw [h1, Finset.sum_filter]
  have hhead_mul :
      (b : ℝ) ^ n * ∑ m ∈ Finset.range n₁, f m =
        (b : ℝ) ^ (n - n₀) * (smoothPartialRat b S n₀ : ℝ) := by
    rw [hhead, Finset.mul_sum]
    have hcast : (smoothPartialRat b S n₀ : ℝ) =
        ∑ m ∈ (Finset.Icc 1 n₀).filter (IsSmooth S), ((b : ℝ) ^ (n₀ - m)) / (m : ℝ) := by
      unfold smoothPartialRat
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

/-! ### Elementary logarithmic decay helper -/

private lemma real_log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx α] at h1
  rw [le_div_iff₀ hα]
  linarith

private lemma nat_log_le_rpow {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) :
    ((Nat.log m N : ℕ) : ℝ) ≤ (N : ℝ) ^ α / (α * Real.log (m : ℝ)) := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : ((m : ℝ) ^ Nat.log m N) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self m (by omega)
  have hlog_le : ((Nat.log m N : ℕ) : ℝ) * Real.log (m : ℝ) ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (pow_pos (by linarith) _) hpow
    rwa [Real.log_pow] at h
  have hlog_rpow := real_log_le_rpow_div hNpos hα
  rw [le_div_iff₀ (mul_pos hα hlogm_pos)]
  have h2 : Real.log (N : ℝ) * α ≤ (N : ℝ) ^ α := (le_div_iff₀ hα).mp hlog_rpow
  nlinarith

private lemma tendsto_nat_log_add_one_pow_mul_rpow_neg {m : ℕ} (hm : 2 ≤ m) (k : ℕ)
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
    have h := nat_log_le_rpow hm hα hN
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

/-! ### Weyl sum convergence and unconditional normality of `smoothBBP b S` -/

/-- Every positive-frequency Weyl average of the base-`b` orbit of `smoothBBP b S` vanishes. -/
theorem tendsto_weyl_smoothBBP (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ) (hS_ne : S.Nonempty)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) (h : ℕ) (hh : 0 < h) :
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ n ∈ Finset.range N,
          Complex.exp
            (2 * Real.pi * Complex.I * (h : ℂ) * (((b : ℝ) ^ n * smoothBBP b S : ℝ) : ℂ))) /
          (N : ℂ))
      Filter.atTop (nhds 0) := by
  classical
  let s : ℕ := S.card
  have hs_pos : 0 < s := Finset.card_pos.mpr hS_ne
  have hsR_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  let p₁ : ℕ := S.min' hS_ne
  have hp1_prime : p₁.Prime := (hS p₁ (Finset.min'_mem S hS_ne)).1
  let P_h : ℝ := (p₁ : ℝ) ^ (h.factorization p₁ + 1)
  have hPh_pos : 0 < P_h := pow_pos (Nat.cast_pos.mpr hp1_prime.pos) _
  let δ : ℝ := (1 : ℝ) / (2 * (s : ℝ))
  have hδ : 0 < δ := by positivity
  obtain ⟨σ, hσ_pos, C, hC_pos, hPS⟩ := incomplete_geom_expSum_power_saving b hb S hS δ hδ
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  -- Express the Weyl sum using `eCircle`.
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let g : ℕ → ℝ := fun N =>
    (N : ℝ) ^ (-(1 : ℝ) / 2) +
      2 * ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ s + 1) * (N : ℝ) ^ (-(1 : ℝ) / 4) +
      4 * Real.pi * (h : ℝ) * (N : ℝ) ^ (-(2 : ℝ)) +
      C * (2 * P_h) ^ σ * (N : ℝ) ^ (-(σ / 2))
  have hg_zero : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have ht1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2)) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, neg_div] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)).comp
          tendsto_natCast_atTop_atTop
    have ht2a : Filter.Tendsto
        (fun N : ℕ => (((Nat.log 2 N : ℕ) : ℝ) + 1) ^ s * (N : ℝ) ^ (-(1 : ℝ) / 4))
        Filter.atTop (nhds 0) := by
      simpa only [neg_div] using
        tendsto_nat_log_add_one_pow_mul_rpow_neg (le_refl 2) s (by norm_num : (0 : ℝ) < 1 / 4)
    have ht2b : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 4)) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, neg_div] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)).comp
          tendsto_natCast_atTop_atTop
    have ht2 : Filter.Tendsto
        (fun N : ℕ => 2 * ((((Nat.log 2 N : ℕ) : ℝ) + 1) ^ s + 1) * (N : ℝ) ^ (-(1 : ℝ) / 4))
        Filter.atTop (nhds 0) := by
      have hsum := (ht2a.add ht2b).const_mul 2
      simp only [add_zero, mul_zero] at hsum
      exact hsum.congr fun N => by ring
    have ht3 : Filter.Tendsto (fun N : ℕ => 4 * Real.pi * (h : ℝ) * (N : ℝ) ^ (-(2 : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
          tendsto_natCast_atTop_atTop).const_mul (4 * Real.pi * (h : ℝ))
    have ht4 : Filter.Tendsto (fun N : ℕ => C * (2 * P_h) ^ σ * (N : ℝ) ^ (-(σ / 2)))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < σ / 2)).comp
          tendsto_natCast_atTop_atTop).const_mul (C * (2 * P_h) ^ σ)
    simpa only [add_zero] using ((ht1.add ht2).add ht3).add ht4
  -- Eventually `2 * Nat.log b N + 3 + N ^ (1/2) ≤ N ^ (3/4)` so trimming preserves `L ≥ N ^ (1/2)`.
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
          (tendsto_nat_log_add_one_pow_mul_rpow_neg hb 1
            (by norm_num : (0 : ℝ) < 3 / 4)).const_mul 2
      have h2 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(3 : ℝ) / 4)) Filter.atTop (nhds 0) := by
        simpa only [Function.comp_def, neg_div] using
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
            tendsto_natCast_atTop_atTop
      have h3 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 4)) Filter.atTop (nhds 0) := by
        simpa only [Function.comp_def, neg_div] using
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
            tendsto_natCast_atTop_atTop
      have h1' : Filter.Tendsto
          (fun N : ℕ => 2 * (((Nat.log b N : ℕ) : ℝ) + 1) * (N : ℝ) ^ (-(3 : ℝ) / 4))
          Filter.atTop (nhds 0) :=
        h1.congr fun N => by rw [pow_one, neg_div]; ring
      simpa only [add_zero] using (h1'.add h2).add h3
    filter_upwards [hlim.eventually (Iio_mem_nhds (zero_lt_one)),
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
  filter_upwards [hev_trim, Filter.eventually_ge_atTop 16] with N htrim hN16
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
  let F : ℕ → ℂ := fun n => eCircle ((h : ℝ) * ((b : ℝ) ^ n * smoothBBP b S))
  have hsum_eq :
      ‖(∑ n ∈ Finset.range N,
          Complex.exp
            (2 * Real.pi * Complex.I * (h : ℂ) * (((b : ℝ) ^ n * smoothBBP b S : ℝ) : ℂ))) /
          (N : ℂ)‖ =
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
      _ = (N₀ : ℝ) := by simp [F, norm_eCircle_eq_one]
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := hN0_le_rpow
  -- Partition `[N₀, N)` along the sorted list of smooth kicks in `(N₀, N)`.
  let K_in : Finset ℕ := (Finset.Ioo N₀ N).filter (IsSmooth S)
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
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hIoo.2.le⟩, hm'.2⟩
    exact (Finset.card_le_card hsub).trans
      (smooth_count_le_log_pow S (fun p hp => (hS p hp).1) N)
  -- Uniform bound per plateau `(n₀, n₁) ∈ splitIntervals N₀ L_kicks N`.
  let A_const : ℝ := 2 * (N : ℝ) ^ ((3 : ℝ) / 4)
  let B_rate : ℝ := 4 * Real.pi * (h : ℝ) / (N : ℝ) ^ 2 + C * (2 * P_h) ^ σ * (N : ℝ) ^ (-(σ / 2))
  have hplateau : ∀ p ∈ splitIntervals N₀ L_kicks N,
      ‖∑ n ∈ Finset.Ico p.1 p.2, F n‖ ≤ A_const + B_rate * ((p.2 - p.1 : ℕ) : ℝ) := by
    intro p hp
    obtain ⟨hn0_ge, hn0_lt, hn1_le, hno_kick⟩ :=
      splitIntervals_mem_props hN0_lt_N L_kicks hL_sorted hL_mem hp
    set n₀ : ℕ := p.1
    set n₁ : ℕ := p.2
    have hkick_free : ∀ m, n₀ < m → m < n₁ → ¬ IsSmooth S m := by
      intro m hm1 hm2 hsm
      have hmem : m ∈ K_in :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hsm⟩
      exact hno_kick m hm1 hm2 ((Finset.mem_sort (· ≤ ·)).mpr hmem)
    by_cases hshort : n₁ - n₀ < T_short
    · have htriv : ‖∑ n ∈ Finset.Ico n₀ n₁, F n‖ ≤ ((n₁ - n₀ : ℕ) : ℝ) := by
        calc
          ‖∑ n ∈ Finset.Ico n₀ n₁, F n‖
            ≤ ∑ n ∈ Finset.Ico n₀ n₁, ‖F n‖ := norm_sum_le _ _
          _ = ((n₁ - n₀ : ℕ) : ℝ) := by simp [F, norm_eCircle_eq_one, Nat.card_Ico]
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
          _ = ((n₁ - (n₁ - Δ) : ℕ) : ℝ) := by simp [F, norm_eCircle_eq_one, Nat.card_Ico]
          _ = (Δ : ℝ) := by
            have : n₁ - (n₁ - Δ) = Δ := by omega
            rw [this]
      -- Set up the exact rational approximation on `[n₀, n₁ - Δ)`.
      let q_h : ℚ := (h : ℚ) * smoothPartialRat b S n₀
      let a : ℤ := q_h.num
      let M : ℕ := q_h.den
      obtain ⟨hM_ge1, hM_cop, hM_smooth, hM_le_n0, hM_lo_n0⟩ :=
        smallest_prime_no_cancellation b S hS_ne hS (by omega : 1 ≤ n₀) hh
      let G : ℕ → ℂ := fun n => eCircle ((a : ℝ) * (b : ℝ) ^ (n - n₀) / (M : ℝ))
      -- Bound perturbation `‖F n - G n‖ ≤ 4 * π * h / N ^ 2` for `n ∈ [n₀, n₁ - Δ)`.
      have hpert : ∀ n ∈ Finset.Ico n₀ (n₁ - Δ),
          ‖F n - G n‖ ≤ 4 * Real.pi * (h : ℝ) / (N : ℝ) ^ 2 := by
        intro n hn
        have hn_ge : n₀ ≤ n := (Finset.mem_Ico.mp hn).1
        have hn_lt : n < n₁ - Δ := (Finset.mem_Ico.mp hn).2
        have hΔ_le_diff : Δ ≤ n₁ - n := by omega
        obtain ⟨T, hT_nn, hT_le, hdecomp⟩ :=
          smoothBBP_plateau_decomp b hb S (by omega : 1 ≤ n₀) hn_ge (by omega : n < n₁) hkick_free
        have harg : (h : ℝ) * ((b : ℝ) ^ n * smoothBBP b S) =
            (a : ℝ) * (b : ℝ) ^ (n - n₀) / (M : ℝ) + (h : ℝ) * T := by
          rw [hdecomp, mul_add]
          congr 1
          have hqh_real : (q_h : ℝ) = (a : ℝ) / (M : ℝ) := Rat.cast_def q_h
          have hqh_mul : (h : ℝ) * (smoothPartialRat b S n₀ : ℝ) = (q_h : ℝ) := by
            simp only [q_h, Rat.cast_mul, Rat.cast_natCast]
          calc
            (h : ℝ) * ((b : ℝ) ^ (n - n₀) * (smoothPartialRat b S n₀ : ℝ))
              = (b : ℝ) ^ (n - n₀) * ((h : ℝ) * (smoothPartialRat b S n₀ : ℝ)) := by ring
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
          _ ≤ 2 * Real.pi * ((h : ℝ) * (2 / (N : ℝ) ^ 2)) := by
              exact mul_le_mul_of_nonneg_left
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
      -- Bound the main geometric exponential sum via `incomplete_geom_expSum_power_saving`.
      have hG_eq : ∑ n ∈ Finset.Ico n₀ (n₁ - Δ), G n =
          ∑ k ∈ Finset.range L_p, eCircle ((a : ℝ) * (b : ℝ) ^ k / (M : ℝ)) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [G, Nat.add_sub_cancel_left]
      have hM_le_Ns : (M : ℝ) ≤ (N : ℝ) ^ s := by
        have hnat : M ≤ N ^ s := hM_le_n0.trans (Nat.pow_le_pow_left (by omega : n₀ ≤ N) s)
        exact_mod_cast hnat
      have hM_delta : (M : ℝ) ^ δ ≤ (L_p : ℝ) := by
        calc
          (M : ℝ) ^ δ ≤ ((N : ℝ) ^ s) ^ δ := Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_Ns hδ.le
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
      have hM_neg_sig : (M : ℝ) ^ (-σ) ≤ (2 * P_h) ^ σ * (N : ℝ) ^ (-(σ / 2)) := by
        have hlo_pos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 2) / (2 * P_h) := by positivity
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
      have hG_bound : ‖∑ n ∈ Finset.Ico n₀ (n₁ - Δ), G n‖ ≤
          (C * (2 * P_h) ^ σ * (N : ℝ) ^ (-(σ / 2))) * (L_p : ℝ) := by
        rw [hG_eq]
        calc
          ‖∑ k ∈ Finset.range L_p, eCircle ((a : ℝ) * (b : ℝ) ^ k / (M : ℝ))‖
            ≤ C * (L_p : ℝ) * (M : ℝ) ^ (-σ) :=
              hPS M hM_ge1 hM_smooth.2 a hM_cop L_p hM_delta
          _ ≤ C * (L_p : ℝ) * ((2 * P_h) ^ σ * (N : ℝ) ^ (-(σ / 2))) :=
              mul_le_mul_of_nonneg_left hM_neg_sig (by positivity)
          _ = (C * (2 * P_h) ^ σ * (N : ℝ) ^ (-(σ / 2))) * (L_p : ℝ) := by ring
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
    have h1 := norm_list_sum_le_aux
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
      4 * Real.pi * (h : ℝ) * (N : ℝ) ^ (-(2 : ℝ)) + C * (2 * P_h) ^ σ * (N : ℝ) ^ (-(σ / 2)) := by
    dsimp only [B_rate]
    rw [heq3]
    ring
  rw [heq1, heq2, hB_eq] at hdiv
  dsimp only [g]
  linarith

/-- **Unconditional base-`b` normality of `S`-smooth BBP constants (Cycle 5 Theorem B(1))**:
For every base `b ≥ 2` and every finite nonempty set `S` of primes coprime to `b`, the
`S`-smooth BBP constant `smoothBBP b S = ∑'_{m ≥ 1, S-smooth} 1 / (m * b ^ m)` is normal
in base `b`. -/
theorem isNormalInBase_smoothBBP (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ) (hS_ne : S.Nonempty)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) :
    IsNormalInBase b (smoothBBP b S) :=
  isEquidistributed_of_weyl_criterion_pos (fun n : ℕ => (b : ℝ) ^ n * smoothBBP b S)
    fun h hh => tendsto_weyl_smoothBBP b hb S hS_ne hS h hh

/-- **Unconditional base-`b` disjunctivity of `S`-smooth BBP constants**:
For every base `b ≥ 2` and every finite nonempty set `S` of primes coprime to `b`, the
`S`-smooth BBP constant `smoothBBP b S` is disjunctive in base `b`. -/
theorem isDisjunctive_smoothBBP (b : ℕ) (hb : 2 ≤ b) (S : Finset ℕ) (hS_ne : S.Nonempty)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime b) :
    IsDisjunctive b (smoothBBP b S) :=
  isDisjunctive_of_isNormalInBase b hb (smoothBBP b S) (smoothBBP_nonneg b hb S)
    (isNormalInBase_smoothBBP b hb S hS_ne hS)

end PiDisjunctivity.Stoneham
