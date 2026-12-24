/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-!
# Shared interval-partition and ultrametric rational-denominator helpers

This internal helper module provides shared lemmas used by the Stoneham and smooth-BBP normality
proofs (`SmoothBBPNormal` and `MultiStonehamNormal`):

1. `splitIntervals` and its interval-partition and list-sum lemmas for splitting `Finset.Ico a b`
   along a strictly increasing list of interior kick points.
2. Ultrametric rational-denominator divisibility and `p`-adic valuation lemmas for finite rational
   sums and integer multiples.
-/

public section

namespace PiDisjunctivity.Stoneham

/-! ### Interval partitioning by a strictly increasing list of split points -/

/-- Consecutive subintervals `[n_j, n_{j+1})` partitioning `[a, b)` along interior split points. -/
@[expose] def splitIntervals : ℕ → List ℕ → ℕ → List (ℕ × ℕ)
  | a, [], b => [(a, b)]
  | a, x :: xs, b => (a, x) :: splitIntervals x xs b

/-- Splitting `[a, b)` along `L` interior points produces `L.length + 1` subintervals. -/
theorem splitIntervals_length (a : ℕ) (L : List ℕ) (b : ℕ) :
    (splitIntervals a L b).length = L.length + 1 := by
  induction L generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [splitIntervals, List.length_cons, ih]

/-- Summing over `Finset.Ico a b` equals the sum of subinterval sums across `splitIntervals a L b`
whenever `a ≤ b` and `L` is strictly increasing inside `(a, b)`. -/
theorem sum_Ico_partition_by_list {α : Type*} [AddCommMonoid α] (f : ℕ → α)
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

/-- Every subinterval `p ∈ splitIntervals a L b` lies within `[a, b]` and contains no point of `L`
in its open interior `(p.1, p.2)`. -/
theorem splitIntervals_mem_props {a b : ℕ} (hab : a ≤ b) (L : List ℕ)
    (hL_sorted : L.Pairwise (· < ·)) (hL_mem : ∀ x ∈ L, a < x ∧ x < b)
    {p : ℕ × ℕ} (hp : p ∈ splitIntervals a L b) :
    a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b ∧ ∀ m, p.1 < m → m < p.2 → m ∉ L := by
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
    · refine ⟨le_rfl, hx.1.le, hx.2.le, fun m hm1 hm2 hmem => ?_⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · omega
      · have := hxs_gt m hmem'
        omega
    · obtain ⟨h1, h2, h3, h4⟩ := ih hx.2.le hxs_sorted hxs_mem hp'
      refine ⟨hx.1.le.trans h1, h2, h3, fun m hm1 hm2 hmem => ?_⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · omega
      · exact h4 m hm1 hm2 hmem'

/-- The subinterval lengths in `splitIntervals a L b` sum to `b - a` in `ℕ`. -/
theorem splitIntervals_sum_len_nat {a b : ℕ} (hab : a ≤ b) (L : List ℕ)
    (hL_sorted : L.Pairwise (· < ·)) (hL_mem : ∀ x ∈ L, a < x ∧ x < b) :
    ((splitIntervals a L b).map (fun p => p.2 - p.1)).sum = b - a := by
  have h := sum_Ico_partition_by_list (fun _ : ℕ => (1 : ℕ)) hab L hL_sorted hL_mem
  simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at h
  exact h.symm

/-- The subinterval lengths in `splitIntervals a L b` sum to `b - a` in `ℝ`. -/
theorem splitIntervals_sum_len {a b : ℕ} (hab : a ≤ b) (L : List ℕ)
    (hL_sorted : L.Pairwise (· < ·)) (hL_mem : ∀ x ∈ L, a < x ∧ x < b) :
    ((splitIntervals a L b).map (fun p => ((p.2 - p.1 : ℕ) : ℝ))).sum =
      ((b - a : ℕ) : ℝ) := by
  have h := sum_Ico_partition_by_list (fun _ : ℕ => (1 : ℝ)) hab L hL_sorted hL_mem
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at h
  exact h.symm

/-- Triangle inequality for the sum of a list in a seminormed additive group. -/
theorem norm_list_sum_le {E : Type*} [SeminormedAddCommGroup E] (L : List E) :
    ‖L.sum‖ ≤ (L.map (fun x => ‖x‖)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le x xs.sum).trans (add_le_add le_rfl ih)

/-- Monotonicity of `List.sum` under pointwise real inequality on mapped elements. -/
theorem list_sum_map_le {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Additivity of `List.sum` under mapping a pointwise sum of real-valued functions. -/
theorem list_sum_map_add {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- Sum of a constant real function mapped over a list. -/
theorem list_sum_map_const {α : Type*} (L : List α) (c : ℝ) :
    (L.map (fun _ => c)).sum = (L.length : ℝ) * c := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

/-- Pulling a constant factor out of a mapped list sum over `ℝ`. -/
theorem list_sum_map_mul_left {α : Type*} (L : List α) (c : ℝ) (f : α → ℝ) :
    (L.map (fun x => c * f x)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-! ### Ultrametric denominator lemmas for rational sums -/

private lemma rat_den_dvd_of_mul_int (q : ℚ) (D : ℕ)
    (hD : ∃ k : ℤ, q * (D : ℚ) = (k : ℚ)) :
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

/-- The reduced denominator of `a / m` divides `m` whenever `m ≠ 0`. -/
theorem rat_div_nat_den_dvd (a : ℤ) {m : ℕ} (hm : m ≠ 0) :
    ((a : ℚ) / (m : ℚ)).den ∣ m := by
  refine rat_den_dvd_of_mul_int ((a : ℚ) / (m : ℚ)) m ⟨a, ?_⟩
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  exact div_mul_cancel₀ (a : ℚ) hmQ

/-- If `Nat.Coprime a m` and `m ≠ 0`, then `((a : ℚ) / (m : ℚ)).den = m`. -/
theorem rat_div_nat_den_eq_of_coprime {a m : ℕ} (hm : m ≠ 0) (hcop : Nat.Coprime a m) :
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

/-- If `1 ≤ c` and `Nat.Coprime c b`, then `(b ^ m / c ^ k : ℚ)` has reduced denominator
`c ^ k`. -/
theorem rat_pow_div_pow_den {b c : ℕ} (hc : 1 ≤ c) (hcop : Nat.Coprime c b) (m k : ℕ) :
    (((b : ℚ) ^ m) / (((c ^ k : ℕ) : ℚ))).den = c ^ k := by
  have hcast :
      ((b : ℚ) ^ m) / (((c ^ k : ℕ) : ℚ)) =
        ((b ^ m : ℕ) : ℚ) / ((c ^ k : ℕ) : ℚ) := by
    push_cast
    rfl
  rw [hcast]
  exact rat_div_nat_den_eq_of_coprime (pow_ne_zero k (by omega))
    ((hcop.symm.pow_left m).pow_right k)

private lemma rat_mul_den_eq_num (q : ℚ) : q * (q.den : ℚ) = (q.num : ℚ) := by
  have hdenQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  calc
    q * (q.den : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by rw [Rat.num_div_den]
    _ = (q.num : ℚ) := div_mul_cancel₀ _ hdenQ

/-- Multiplying a rational `q` by a natural number `h` can only reduce its denominator. -/
theorem rat_mul_nat_den_dvd (h : ℕ) (q : ℚ) : ((h : ℚ) * q).den ∣ q.den := by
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

/-- Scaling `q` by `h > 0` decreases the `p`-adic valuation of `q.den` by at most `v_p(h)`. -/
theorem rat_mul_nat_den_factorization_ge {h : ℕ} (hh : 0 < h) (q : ℚ) (p : ℕ) :
    q.den.factorization p - h.factorization p ≤ ((h : ℚ) * q).den.factorization p := by
  set r : ℚ := (h : ℚ) * q
  have hdvd : q.den ∣ h * r.den := rat_den_dvd_mul_mul_nat_den q
  have hle : q.den.factorization p ≤ (h * r.den).factorization p :=
    (Nat.factorization_le_iff_dvd q.den_nz (mul_ne_zero hh.ne' r.den_nz)).mpr hdvd p
  rw [Nat.factorization_mul hh.ne' r.den_nz, Finsupp.add_apply] at hle
  omega

/-- If every term in a finite rational sum has denominator dividing `D`, so does the sum. -/
theorem rat_sum_den_dvd {ι : Type*} (T : Finset ι) (f : ι → ℚ) (D : ℕ)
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
  refine rat_den_dvd_of_mul_int (∑ i ∈ T, f i) D
    ⟨∑ i ∈ T.attach, g i.val i.property, ?_⟩
  rw [Finset.sum_mul, ← Finset.sum_attach T (fun i => f i * (D : ℚ))]
  push_cast
  exact Finset.sum_congr rfl fun i _ => hg i.val i.property

private lemma rat_add_den_dvd_lcm (q₁ q₂ : ℚ) :
    (q₁ + q₂).den ∣ Nat.lcm q₁.den q₂.den := by
  set D : ℕ := Nat.lcm q₁.den q₂.den
  obtain ⟨c₁, hc₁⟩ := Nat.dvd_lcm_left q₁.den q₂.den
  obtain ⟨c₂, hc₂⟩ := Nat.dvd_lcm_right q₁.den q₂.den
  refine rat_den_dvd_of_mul_int (q₁ + q₂) D
    ⟨q₁.num * (c₁ : ℤ) + q₂.num * (c₂ : ℤ), ?_⟩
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

/-- Ultrametric inequality for denominators of rational sums at every prime `p`. -/
theorem rat_add_den_factorization_le (q₁ q₂ : ℚ) (p : ℕ) :
    (q₁ + q₂).den.factorization p ≤
      max (q₁.den.factorization p) (q₂.den.factorization p) := by
  have hdvd : (q₁ + q₂).den ∣ Nat.lcm q₁.den q₂.den := rat_add_den_dvd_lcm q₁ q₂
  have hlcm_ne : Nat.lcm q₁.den q₂.den ≠ 0 := Nat.lcm_ne_zero q₁.den_nz q₂.den_nz
  have hle : (q₁ + q₂).den.factorization p ≤ (Nat.lcm q₁.den q₂.den).factorization p :=
    (Nat.factorization_le_iff_dvd (q₁ + q₂).den_nz hlcm_ne).mpr hdvd p
  rw [Nat.factorization_lcm q₁.den_nz q₂.den_nz, Finsupp.sup_apply] at hle
  exact hle

/-- Strict ultrametric dominance: if `v_p(q₂.den) < v_p(q₁.den)`, then
`v_p((q₁ + q₂).den) = v_p(q₁.den)`. -/
theorem rat_add_den_factorization_eq_of_lt {q₁ q₂ : ℚ} {p : ℕ}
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

/-- If every term in a finite rational sum has denominator `p`-adic valuation strictly less than
`E > 0`, then so does the sum. -/
theorem rat_sum_den_factorization_lt {ι : Type*} (T : Finset ι) (f : ι → ℚ)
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

end PiDisjunctivity.Stoneham
