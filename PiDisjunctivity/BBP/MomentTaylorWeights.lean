/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.BBP.ShiftedTailMoments
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Tactic

/-! Integral Taylor coefficients and finite residue weights for the actual BBP moments. -/
public section
open Polynomial Finset
open scoped Polynomial PowerSeries
namespace PiDisjunctivity.BBPAsymptotics
noncomputable section

private def polynomialMoment (k : ℕ) : ℤ[X] →ₗ[ℤ] ℤ :=
  Polynomial.lsum fun n => (n : ℤ)^k • LinearMap.id

private theorem polynomialMoment_monomial (k n : ℕ) (a : ℤ) :
    polynomialMoment k (monomial n a) = (n : ℤ)^k * a := by
  change (monomial n a).sum (fun m b => (m : ℤ)^k * b) = _
  rw [sum_monomial_index _ _ (by simp)]

private theorem polynomialMoment_stirling (k : ℕ) (p : ℤ[X]) :
    polynomialMoment k p = ∑ i ∈ range (k+1), (k.stirlingSecond i : ℤ) * i.factorial *
      (taylor 1 p).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq, mul_add, sum_add_distrib]
  | monomial n a =>
    rw [polynomialMoment_monomial]
    simp only [taylor_monomial, C_1, coeff_C_mul, coeff_X_add_one_pow]
    have h := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n k
    simp_rw [Nat.descFactorial_eq_factorial_mul_choose] at h
    have hh := congrArg (fun z : ℕ => (z : ℤ)) h
    push_cast at hh
    rw [hh, Finset.sum_mul]
    apply sum_congr rfl
    intro i hi
    ring

private theorem polynomialMoment_shift (k a : ℕ) (p : ℤ[X]) :
    polynomialMoment k (p * X^a) = ∑ i ∈ range (k+1),
      (k.choose i : ℤ) * (a : ℤ)^(k-i) * polynomialMoment i p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_mul, hp, hq, mul_add, sum_add_distrib]
  | monomial n b =>
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, polynomialMoment_monomial]
    simp only [polynomialMoment_monomial, Nat.cast_add, add_pow, sum_mul]
    apply sum_congr rfl
    intro i hi
    ring

private def rawDenominator : ℤ[X] := 4 - 4*X + 2*X^3 - X^4
private def rawNumerator : ℤ[X] := X^9 - X^10

private theorem taylorDenominator : taylor 1 rawDenominator = 1 - 2*X - 2*X^3 - X^4 := by
  change (taylorAlgHom 1) rawDenominator = _
  simp only [rawDenominator, map_sub, map_add, map_mul, map_pow, map_ofNat,
    taylorAlgHom_apply, taylor_X, C_1]
  ring

private theorem taylorNumerator : taylor 1 rawNumerator = -X*(1+X)^9 := by
  change (taylorAlgHom 1) rawNumerator = _
  simp [rawNumerator, map_sub, map_pow, taylorAlgHom_apply, taylor_X]
  ring
/-- Integral Taylor series for the actual signed raw BBP numerator moments. -/
@[expose] noncomputable def numeratorMomentTaylorSeries : PowerSeries ℤ :=
  ((-X * (1 + X) ^ 9 : ℤ[X]) : PowerSeries ℤ) *
    PowerSeries.invOfUnit ((1 - 2 * X - 2 * X ^ 3 - X ^ 4 : ℤ[X]) : PowerSeries ℤ) 1

private theorem den_mul_taylorSeries :
    ((taylor 1 rawDenominator : ℤ[X]) : PowerSeries ℤ) * numeratorMomentTaylorSeries =
      (taylor 1 rawNumerator : ℤ[X]) := by
  unfold numeratorMomentTaylorSeries
  rw [← taylorNumerator, ← taylorDenominator]
  rw [mul_left_comm, PowerSeries.mul_invOfUnit, mul_one]
  rw [Polynomial.constantCoeff_coe, taylorDenominator]
  norm_num [coeff_sub, coeff_mul, coeff_X, coeff_X_pow]

private def momentTaylorApprox (N : ℕ) : ℤ[X] :=
  taylor (-1) (PowerSeries.trunc N numeratorMomentTaylorSeries)

/-- Finite signed Taylor/Pascal weights, independent of the moment order and shift. -/
@[expose] noncomputable def numeratorMomentWeight (c a : ℕ) : ℤ :=
  (taylor (-1) (PowerSeries.trunc c numeratorMomentTaylorSeries)).coeff a


private theorem taylor_approx (N : ℕ) :
    taylor 1 (momentTaylorApprox N) = PowerSeries.trunc N numeratorMomentTaylorSeries := by
  simp [momentTaylorApprox, taylor_taylor]

private theorem coeff_den_approx {i N : ℕ} (hi : i < N) :
    (taylor 1 (rawDenominator * momentTaylorApprox N)).coeff i =
      (taylor 1 rawNumerator).coeff i := by
  rw [taylor_mul, taylor_approx]
  have ht := congrArg (PowerSeries.trunc N) den_mul_taylorSeries
  rw [← PowerSeries.trunc_mul_trunc] at ht
  have hh := congrArg (fun p : ℤ[X] => p.coeff i) ht
  simpa [PowerSeries.coeff_trunc, hi, ← Polynomial.coe_mul] using hh

private theorem model_eq {k N : ℕ} (hk : k < N) :
    polynomialMoment k (rawDenominator * momentTaylorApprox N) =
      polynomialMoment k rawNumerator := by
  rw [polynomialMoment_stirling, polynomialMoment_stirling]
  apply sum_congr rfl
  intro i hi
  rw [coeff_den_approx (by have := mem_range.mp hi; omega)]


private theorem den_mom (k : ℕ) (p : ℤ[X]) :
    polynomialMoment k (rawDenominator*p) = polynomialMoment k p + ∑ i ∈ range k,
      (k.choose i : ℤ) * denomMoment (k-i) * polynomialMoment i p := by
  have hd : rawDenominator*p =
      (4:ℤ) • (p*X^0) - (4:ℤ) • (p*X^1) + (2:ℤ) • (p*X^3) - (p*X^4) := by
    simp [rawDenominator, zsmul_eq_mul]
    ring
  rw [hd]
  simp only [map_sub, map_add, map_zsmul, polynomialMoment_shift]
  simp only [zsmul_eq_mul]
  simp only [Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  rw [sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul]
  have hs : (∑ i ∈ range k, ((4:ℤ) * ((k.choose i : ℤ) * 0 ^ (k-i) * polynomialMoment i p) -
      4 * ((k.choose i : ℤ) * 1 ^ (k-i) * polynomialMoment i p) +
      2 * ((k.choose i : ℤ) * 3 ^ (k-i) * polynomialMoment i p) -
      (k.choose i : ℤ) * 4 ^ (k-i) * polynomialMoment i p)) =
      ∑ i ∈ range k, (k.choose i : ℤ) * denomMoment (k-i) * polynomialMoment i p := by
    apply sum_congr rfl
    intro i hi
    simp only [denomMoment, one_pow]
    ring
  push_cast
  rw [hs]
  ring

private theorem mom_X (k a : ℕ) : polynomialMoment k (X^a) = (a : ℤ)^k := by
  rw [X_pow_eq_monomial, polynomialMoment_monomial, mul_one]

private theorem actual_approx {k N : ℕ} (hk : k < N) :
    numeratorMomentShift k 0 = (polynomialMoment k (momentTaylorApprox N) : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hm := model_eq hk
    rw [den_mom, rawNumerator, map_sub, mom_X, mom_X] at hm
    have hr := congrArg (fun z : ℤ => (z : ℝ)) hm
    push_cast at hr
    have ha := numeratorMoment_recurrence k
    have hs : (∑ i ∈ range k, (k.choose i : ℝ) * (denomMoment (k-i) : ℝ) *
      numeratorMomentShift i 0) = ∑ i ∈ range k, (k.choose i : ℝ) *
      (denomMoment (k-i) : ℝ) * (polynomialMoment i (momentTaylorApprox N) : ℝ) := by
      apply sum_congr rfl
      intro i hi
      exact congrArg _ (ih i (mem_range.mp hi) (lt_trans (mem_range.mp hi) hk))
    rw [hs] at ha
    linarith

/-- Every actual raw moment is the finite Stirling transform of the integral Taylor
coefficients. -/
theorem numeratorMoment_stirling (k : ℕ) :
    numeratorMomentShift k 0 = ((∑ i ∈ range (k+1),
      (k.stirlingSecond i : ℤ) * i.factorial *
        PowerSeries.coeff i numeratorMomentTaylorSeries : ℤ) : ℝ) := by
  rw [actual_approx (Nat.lt_succ_self k), polynomialMoment_stirling, taylor_approx]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [PowerSeries.coeff_trunc, ite_eq_left (mem_range.mp hi)]

private def rawMomentInteger (k : ℕ) : ℤ := polynomialMoment k (momentTaylorApprox (k+1))

private theorem rawMomentInteger_cast (k : ℕ) :
    numeratorMomentShift k 0 = (rawMomentInteger k : ℝ) :=
  actual_approx (Nat.lt_succ_self k)

private theorem raw_mod (k c Q : ℕ) (hc : Q ∣ c.factorial) :
    (rawMomentInteger k : ZMod Q) = (polynomialMoment k (momentTaylorApprox c) : ZMod Q) := by
  unfold rawMomentInteger
  simp only [polynomialMoment_stirling, taylor_approx, PowerSeries.coeff_trunc]
  push_cast
  apply sum_congr rfl
  intro i hi
  rw [ite_eq_left (mem_range.mp hi)]
  by_cases h : i < c
  · rw [ite_eq_left h]
  · have hd := hc.trans (Nat.factorial_dvd_factorial (le_of_not_gt h))
    have hz : (i.factorial : ZMod Q) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr hd
    simp [hz]

private theorem mom_approx_weights (i c : ℕ) :
    polynomialMoment i (momentTaylorApprox c) =
      ∑ a ∈ range c, (a : ℤ)^i * numeratorMomentWeight c a := by
  have hd : (momentTaylorApprox c).degree < c := by
    rw [momentTaylorApprox, degree_taylor]
    exact PowerSeries.degree_trunc_lt _ _
  change (momentTaylorApprox c).sum (fun a b => (a : ℤ)^i * b) = _
  rw [← Polynomial.sum_fin _ (by simp) hd]
  exact Fin.sum_univ_eq_sum_range (fun a => (a : ℤ)^i * numeratorMomentWeight c a) c

/-- One finite set of weights represents every actual shifted moment modulo a divisor
of the cutoff factorial. -/
theorem shiftedNumeratorMoment_mod_factorial (k c Q : ℕ) (D z : ℤ) (hc : Q ∣ c.factorial)
    (hz : shiftedNumeratorMoment k D = (z : ℝ)) :
    (z : ZMod Q) = ∑ a ∈ range c, (numeratorMomentWeight c a : ZMod Q) *
      (8*(D : ZMod Q) - (a : ZMod Q))^k := by
  have hreal := shiftedNumeratorMoment_eq_binomial k D
  simp_rw [hz, rawMomentInteger_cast] at hreal
  have hint : z = ∑ i ∈ range (k+1), (k.choose i : ℤ) *
      (8*D)^(k-i) * (-1:ℤ)^i * rawMomentInteger i := by exact_mod_cast hreal
  rw [hint]
  push_cast
  simp_rw [raw_mod _ c Q hc, mom_approx_weights]
  push_cast
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sub_eq_add_neg, add_comm (8*(D : ZMod Q)), add_pow, Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [neg_eq_neg_one_mul (a : ZMod Q), mul_pow]
  ring

/-- The finite weights are the signed Pascal transform of the Taylor coefficients. -/
theorem numeratorMomentWeight_formula (c a : ℕ) :
    numeratorMomentWeight c a = ∑ i ∈ range c,
      PowerSeries.coeff i numeratorMomentTaylorSeries * ((-1:ℤ)^(i-a) * (i.choose a : ℤ)) := by
  simp only [numeratorMomentWeight, PowerSeries.trunc_apply, Nat.Ico_zero_eq_range,
    map_sum, finsetSum_coeff,
    taylor_monomial, coeff_C_mul, coeff_X_add_C_pow]

/-- At odd order the actual shifted-moment residue has the exterior minus sign. -/
theorem shiftedNumeratorMoment_mod_factorial_odd (k c Q : ℕ) (D z : ℤ) (hk : Odd k)
    (hc : Q ∣ c.factorial)
    (hz : shiftedNumeratorMoment k D = (z : ℝ)) :
    (z : ZMod Q) = -(∑ a ∈ range c, (numeratorMomentWeight c a : ZMod Q) *
      ((a : ZMod Q) - 8*(D : ZMod Q))^k) := by
  rw [shiftedNumeratorMoment_mod_factorial k c Q D z hc hz, ← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro a ha
  rw [← neg_sub (a : ZMod Q) (8*(D : ZMod Q)), hk.neg_pow, mul_neg]


/-- All integral Taylor coefficients satisfy the explicit signed rational recurrence. -/
theorem numeratorMomentTaylor_recurrence (n : ℕ) :
    PowerSeries.coeff n numeratorMomentTaylorSeries -
      2 * (if 1 ≤ n then PowerSeries.coeff (n-1) numeratorMomentTaylorSeries else 0) -
      2 * (if 3 ≤ n then PowerSeries.coeff (n-3) numeratorMomentTaylorSeries else 0) -
      (if 4 ≤ n then PowerSeries.coeff (n-4) numeratorMomentTaylorSeries else 0) =
    (Nat.choose 9 n : ℤ) - Nat.choose 10 n := by
  have hh := congrArg (PowerSeries.coeff n) den_mul_taylorSeries
  rw [taylorDenominator, rawNumerator, map_sub, taylor_X_pow, taylor_X_pow, C_1] at hh
  simp only [Polynomial.coeff_coe, coeff_sub, coeff_X_add_one_pow] at hh
  simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
    Polynomial.coe_one, sub_mul, one_mul, mul_assoc, map_sub] at hh
  have htwo : ((2 : ℤ[X]) : PowerSeries ℤ) = 2 := by
    exact map_ofNat Polynomial.coeToPowerSeries.ringHom 2
  rw [htwo] at hh
  change PowerSeries.coeff n numeratorMomentTaylorSeries -
    PowerSeries.coeff n (2 * (PowerSeries.X * numeratorMomentTaylorSeries)) -
    PowerSeries.coeff n (2 * (PowerSeries.X^3 * numeratorMomentTaylorSeries)) -
    PowerSeries.coeff n (PowerSeries.X^4 * numeratorMomentTaylorSeries) = _ at hh
  simp only [PowerSeries.coeff_ofNat_mul] at hh
  have hx : PowerSeries.coeff n (PowerSeries.X * numeratorMomentTaylorSeries) =
      (if 1 ≤ n then PowerSeries.coeff (n-1) numeratorMomentTaylorSeries else 0) := by
    simpa using PowerSeries.coeff_X_pow_mul' numeratorMomentTaylorSeries 1 n
  simpa only [hx, PowerSeries.coeff_X_pow_mul'] using hh

/-- The odd-index weights have odd sum whenever the factorial cutoff is even. -/
theorem numeratorMomentWeight_odd_sum (c : ℕ) (hc : 2 ∣ c.factorial) :
    ∑ a ∈ (range c).filter Odd, (numeratorMomentWeight c a : ZMod 2) = 1 := by
  have hh := shiftedNumeratorMoment_mod_factorial 1 c 2 0 1 hc
    (by simpa using shiftedNumeratorMoment_one 0)
  simp only [Int.cast_one, Int.cast_zero, mul_zero, zero_sub, pow_one] at hh
  rw [sum_filter]
  rw [hh]
  apply sum_congr rfl
  intro a ha
  by_cases h : Odd a
  · simp [h, h.natCast_zmod_two, show (-1 : ZMod 2) = 1 by decide]
  · simp [h, (Nat.not_odd_iff_even.mp h).natCast_zmod_two]


end
end PiDisjunctivity.BBPAsymptotics
