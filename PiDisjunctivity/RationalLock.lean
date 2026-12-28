/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-!
Finite rational chains with common-denominator spacing bounds.

This arithmetic support has no BBP or visitation assertion. Applications must
supply positive allowed denominators, their divisibility properties, the strict
edge bounds, and, for zero reconstruction, coprime endpoint denominators.
-/

public section

namespace PiDisjunctivity

private theorem one_le_abs_mul_rat_den {q : ℚ} (hq : q ≠ 0) :
    (1 : ℚ) ≤ |q| * q.den := by
  have hn : (1 : ℚ) ≤ |(q.num : ℚ)| := by
    exact_mod_cast Int.one_le_abs (Rat.num_ne_zero.mpr hq)
  calc
    1 ≤ |(q.num : ℚ)| := hn
    _ = |q| * q.den := by
      rw [← Rat.mul_den_eq_num q, abs_mul,
        abs_of_nonneg (show (0 : ℚ) ≤ (q.den : ℚ) from Nat.cast_nonneg q.den)]

/-- Two rationals coincide when their difference is smaller than the spacing
of a common denominator for their allowed denominator grids. -/
theorem rat_eq_of_den_dvd_of_abs_sub_mul_lcm_lt_one {q r : ℚ} {a b : ℕ}
    (ha : q.den ∣ a) (hb : r.den ∣ b) (ha0 : 0 < a) (hb0 : 0 < b)
    (h : |q - r| * (a.lcm b : ℚ) < 1) : q = r := by
  by_contra hqr
  have hdvd : (q - r).den ∣ a.lcm b :=
    (Rat.sub_den_dvd_lcm q r).trans
      (Nat.lcm_dvd (ha.trans (Nat.dvd_lcm_left a b))
        (hb.trans (Nat.dvd_lcm_right a b)))
  have hd : ((q - r).den : ℚ) ≤ (a.lcm b : ℚ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.lcm_pos ha0 hb0) hdvd
  have hlow : (1 : ℚ) ≤ |q - r| * (a.lcm b : ℚ) :=
    (one_le_abs_mul_rat_den (sub_ne_zero.mpr hqr)).trans
      (mul_le_mul_of_nonneg_left hd (abs_nonneg (q - r)))
  exact (not_lt_of_ge hlow) h

private theorem rat_eq_zero_of_coprime_allowed_denominators {q : ℚ} {a b : ℕ}
    (ha : q.den ∣ a) (hb : q.den ∣ b) (hab : a.Coprime b)
    (hq : |q| < 1) : q = 0 := by
  have hdvd := Nat.dvd_gcd ha hb
  rw [hab.gcd_eq_one] at hdvd
  have hd : q.den = 1 := Nat.dvd_one.mp hdvd
  have hn : |(q.num : ℚ)| < 1 := by
    rwa [Rat.intCast_num_of_den_eq_one hd]
  have hn' : |q.num| < 1 := by exact_mod_cast hn
  exact Rat.num_eq_zero.mp (Int.abs_lt_one_iff.mp hn')

/-- Strict common-denominator spacing at every edge makes a finite rational
chain constant, including a chain of length zero. -/
theorem rat_finite_chain_eq_of_den_dvd (q : ℕ → ℚ) (D : ℕ → ℕ) (N : ℕ)
    (hD : ∀ i ≤ N, 0 < D i) (hden : ∀ i ≤ N, (q i).den ∣ D i)
    (hstep : ∀ i < N,
      |q (i + 1) - q i| * ((D (i + 1)).lcm (D i) : ℚ) < 1) :
    ∀ i ≤ N, q i = q 0 := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
      intro hi
      have hiN : i < N := Nat.lt_of_succ_le hi
      have hi_le : i ≤ N := Nat.le_of_lt hiN
      exact (rat_eq_of_den_dvd_of_abs_sub_mul_lcm_lt_one
        (hden (i + 1) hi) (hden i hi_le) (hD (i + 1) hi) (hD i hi_le)
        (hstep i hiN)).trans (ih hi_le)

/-- A locked chain is zero when its endpoint denominator grids are coprime
and its initial value lies strictly between minus one and one. -/
theorem rat_finite_chain_eq_zero_of_den_dvd (q : ℕ → ℚ) (D : ℕ → ℕ) (N : ℕ)
    (hD : ∀ i ≤ N, 0 < D i) (hden : ∀ i ≤ N, (q i).den ∣ D i)
    (hstep : ∀ i < N,
      |q (i + 1) - q i| * ((D (i + 1)).lcm (D i) : ℚ) < 1)
    (hcop : (D 0).Coprime (D N)) (hbound : |q 0| < 1) :
    ∀ i ≤ N, q i = 0 := by
  have hchain := rat_finite_chain_eq_of_den_dvd q D N hD hden hstep
  have hb : (q 0).den ∣ D N := by
    rw [← hchain N le_rfl]
    exact hden N le_rfl
  have hz := rat_eq_zero_of_coprime_allowed_denominators
    (hden 0 (Nat.zero_le N)) hb hcop hbound
  intro i hi
  exact (hchain i hi).trans hz

end PiDisjunctivity
