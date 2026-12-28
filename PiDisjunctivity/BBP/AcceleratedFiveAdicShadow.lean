/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PiDisjunctivity.BBP.FiveAdicNonCancellation
public import PiDisjunctivity.BBP.Series
public import PiDisjunctivity.BBP.Tail
public import PiDisjunctivity.RationalHexOrbit
public import PiDisjunctivity.ShiftedGrid

import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic

/-!
# Accelerated `5`-adic backward-difference BBP shadows, unconditional `1 / 5^k` grids, and controls

This module formalizes accelerated `5`-adic backward-difference BBP shadows and `1 / 5^k` grids:

1. **5-adic complete-period circle grid (`PrimeGrid5`):** For any denominator `5 ^ (d + r) * M`
   with `M.Coprime 10`, `1 ≤ r`, and `(p - 1).factorization 5 ≤ r - 1` for every prime `p ∣ M`,
   `PrimeGrid5.rationalGrid5` and `PrimeGrid5.rational_period_grid5_discrepancy` establish complete
   `1 / 5^d` circle-grid translation invariance and normalized half-open interval discrepancy
   `< 1 / 5^d` over one period `orderOf (16 : ZMod (5 ^ (d + r) * M))`.
2. **Contiguous linear-window exponential initialized BBP shadowing:** Defining
   `bbpAccelShadowRat N k = (16 / 15)^k * ∑_{j=0}^k (-1)^j C(k, j) S_{N - j}`,
   `bbpTail_eq_integral`, `bbpAccelShadow_error_eq_integral`,
   `abs_pow_mul_pi_sub_bbpAccelShadow_le`, and `abs_shifted_pi_sub_bbpAccelShadow_le` prove
   `|(16 : ℝ)^(N + t) * Real.pi - (16 : ℝ)^t * R_{N,k}| ≤ (16 : ℝ)^t * (4 / 15)^(k + 1)`
   for all `2 * k ≤ N + 1` and all shifts `t : ℕ`, with `0 < bbpAccelShadowRat N k`
   (`bbpAccelShadowRat_pos`).
3. **Unconditional `5^(2r + k)` denominator factorization and `1 / 5^k` complete-period grid:**
   Reusing `bbpPartialSumRat_padicValRat_five` (`FiveAdicNonCancellation.lean`), at `5`-adic
   anchors `N = (5 ^ (2 * r) - 1) / 8` (`1 ≤ r`, `2 * k ≤ N + 1`), `bbpAccelShadowRat_val5`,
   `bbpAccelShadowRat_den_decomposition5`, `bbpAccelShadow_grid_in_period`, and
   `bbpAccelShadow_period_discrepancy` prove `den(R_{N,k}) = 5^(2r + k) * D` (`D.Coprime 10`,
   `(p - 1).factorization 5 ≤ 2r - 1`) and `< 1 / 5^k` complete-period discrepancy with **no**
   Euler-cover congruence condition on `r`.
4. **Telescoping negative control, boundary-thickened circle transfer, and Cauchy–Schwarz cell
   occupation:** `teleStarPartialSumRat_eq`, `teleStarShadowRat_val5`, and
   `teleStarShadow_lt_pow_of_even` prove that `A_*(n) = 16 / (8n + 1) - 1 / (8n + 9)` shares the
   exact `-(2r + k)` `5`-adic shadow valuation while shadowing an integer orbit and crossing
   `< 16^(N + 1)` at every even `k ≤ N`; `fract_mem_circleThickenedIco_of_abs_sub_le` and
   `shiftedGrid_circleThickenedIco_count_lt` prove the `b`-thickened circle-arc grid bound
   `< m * ((v - u) + 2 * b) + 1` (including wrap-around across `0 / 1`); and
   `sq_le_card_image_mul_add_two_mul_strictCollisionCount` proves the Cauchy–Schwarz occupied-cell
   lower bound `L ^ 2 ≤ (image f).card * (L + 2 * strictCollisionCount L f)`.

This module makes no claim of proving `V` or excluding the actual initialized BBP numerator from
exceptional collision sets.
-/

public section

namespace PiDisjunctivity

/-! ## Part 1: 5-adic complete-period grid engine (`PrimeGrid5`) -/

namespace PrimeGrid5

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

private theorem principalOrder5 (r d : ℕ) (hr : 1 ≤ r) (a : ℤ) (ha : ¬ (5 : ℤ) ∣ a) :
    orderOf (1 + (5 : ZMod (5 ^ (d + r))) ^ r * a) = 5 ^ d :=
  ZMod.orderOf_one_add_mul_prime_pow (p := 5) (by norm_num) r (by omega) a ha d

private theorem cyclicPower {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (x y : G) (h : orderOf y ∣ orderOf x) : ∃ k : ℕ, x ^ k = y := by
  classical
  have hle : Subgroup.zpowers y ≤ Subgroup.zpowers x :=
    IsCyclic.subgroup_le_iff_card_dvd.mpr (by simpa only [Nat.card_zpowers] using h)
  have hy : y ∈ Subgroup.zpowers x := hle (Subgroup.mem_zpowers y)
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hy)
  exact ⟨k, hk⟩

private theorem lcmValBound5 {ι : Type*} (s : Finset ι) (f : ι → ℕ) (b : ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) (hb : ∀ i ∈ s, (f i).factorization 5 ≤ b) :
    (s.lcm f).factorization 5 ≤ b := by
  rw [Finset.factorization_lcm hf]
  exact Finset.sup_le hb

private theorem fractOfModEq (a b q : ℕ) (h : a ≡ b [MOD q]) :
    Int.fract ((a : ℝ) / q) = Int.fract ((b : ℝ) / q) := by
  rw [Int.fract_div_natCast_eq_div_natCast_mod,
    Int.fract_div_natCast_eq_div_natCast_mod, h]

private theorem principalPow5 (r d : ℕ) (hr : 1 ≤ r) (a : ℤ) :
    (1 + (5 : ZMod (5 ^ (d + r))) ^ r * a) ^ (5 ^ d) = 1 := by
  obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq
    (R := ZMod (5 ^ (d + r))) (p := 5) (u := 5 ^ r) (v := 5)
    (by norm_num) (dvd_pow_self _ (by omega))
    (by
      norm_num only [Nat.cast_ofNat]
      rw [← pow_succ', ← pow_succ, ← pow_mul, mul_comm]
      exact pow_dvd_pow _ (by omega)) (a : ZMod (5 ^ (d + r))) d
  have hz : (5 : ZMod (5 ^ (d + r))) ^ (d + r) = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (5 ^ (d + r))
  norm_num only [Nat.cast_pow, Nat.cast_ofNat] at hy
  simpa only [← pow_add, hz, zero_mul, add_zero] using hy

private theorem principalReach5 (r d : ℕ) (hr : 1 ≤ r) (c a : ℤ)
    (hc : ¬ (5 : ℤ) ∣ c) :
    ∃ t : ℕ, (1 + (5 : ZMod (5 ^ (d + r))) ^ r * c) ^ t =
      1 + (5 : ZMod (5 ^ (d + r))) ^ r * a := by
  let : NeZero (5 ^ (d + r)) := ⟨by positivity⟩
  let : IsCyclic (ZMod (5 ^ (d + r)))ˣ :=
    ZMod.isCyclic_units_of_prime_pow 5 (by norm_num) (by norm_num) (d + r)
  have hx := IsUnit.of_pow_eq_one (principalPow5 r d hr c) (by positivity : 5 ^ d ≠ 0)
  have hy := IsUnit.of_pow_eq_one (principalPow5 r d hr a) (by positivity : 5 ^ d ≠ 0)
  have hox : orderOf hx.unit = 5 ^ d := by
    rw [← orderOf_units, hx.unit_spec]
    exact principalOrder5 r d hr c hc
  have hoy : orderOf hy.unit ∣ 5 ^ d := by
    rw [← orderOf_units, hy.unit_spec]
    exact orderOf_dvd_of_pow_eq_one (principalPow5 r d hr a)
  obtain ⟨t, ht⟩ := cyclicPower hx.unit hy.unit (hox.symm ▸ hoy)
  refine ⟨t, ?_⟩
  have h := congrArg (fun u : (ZMod (5 ^ (d + r)))ˣ => (u : ZMod (5 ^ (d + r)))) ht
  simpa only [Units.val_pow_eq_pow_val, hx.unit_spec, hy.unit_spec] using h

private theorem totientVal5 (p e : ℕ) (hp : p.Prime) (hne : p ≠ 5) :
    ((p ^ (e + 1)).totient).factorization 5 = (p - 1).factorization 5 := by
  rw [Nat.totient_prime_pow_succ hp,
    Nat.factorization_mul (pow_ne_zero e hp.ne_zero) (Nat.sub_ne_zero_of_lt hp.one_lt),
    Finsupp.add_apply, hp.factorization_pow]
  simp only [Finsupp.single_apply, hne, ↓reduceIte, zero_add]

private theorem carmichaelVal5 (M b : ℕ) (hM : M.Coprime 10)
    (hb : ∀ p : ℕ, p.Prime → p ∣ M → (p - 1).factorization 5 ≤ b) :
    (ArithmeticFunction.carmichael M).factorization 5 ≤ b := by
  have hM0 : M ≠ 0 := by rintro rfl; norm_num at hM
  let : NeZero M := ⟨hM0⟩
  have hpr (p : ℕ) (hp_mem : p ∈ M.primeFactors) :
      p.Prime ∧ p ∣ M ∧ p ≠ 2 ∧ p ≠ 5 := by
    obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hp_mem
    have hc := Nat.Coprime.of_dvd_left hpd hM
    refine ⟨hp, hpd, ?_, ?_⟩
    · intro h; norm_num [h] at hc
    · intro h; norm_num [h] at hc
  rw [ArithmeticFunction.carmichael_factorization]
  apply lcmValBound5
  · intro p hp_mem
    obtain ⟨hp, _, hp2, _⟩ := hpr p hp_mem
    rw [ArithmeticFunction.carmichael_pow_of_prime_ne_two _ hp hp2]
    exact (Nat.totient_pos.mpr (pow_pos hp.pos _)).ne'
  · intro p hp_mem
    obtain ⟨hp, hpd, hp2, hp5⟩ := hpr p hp_mem
    rw [ArithmeticFunction.carmichael_pow_of_prime_ne_two _ hp hp2]
    have he : M.factorization p ≠ 0 := (hp.factorization_pos_of_dvd hM0 hpd).ne'
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero he
    rw [he, totientVal5 p e hp hp5]
    exact hb p hp hpd

private theorem selectedExponentVal5 (M b : ℕ) (hM : M.Coprime 10)
    (hb : ∀ p : ℕ, p.Prime → p ∣ M → (p - 1).factorization 5 ≤ b) :
    (Nat.lcm (ArithmeticFunction.carmichael M) (5 ^ b)).factorization 5 = b := by
  have hM0 : M ≠ 0 := by rintro rfl; norm_num at hM
  have hcarm0 : ArithmeticFunction.carmichael M ≠ 0 :=
    ne_zero_of_dvd_ne_zero (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hM0)).ne'
      (ArithmeticFunction.carmichael_dvd_totient M)
  have h5 : ((5 : ℕ) ^ b).factorization 5 = b := by
    norm_num [Nat.factorization_pow, Nat.Prime.factorization (by norm_num : Nat.Prime 5)]
  rw [Nat.factorization_lcm hcarm0 (by positivity), Finsupp.sup_apply, h5]
  exact max_eq_right (carmichaelVal5 M b hM hb)

private theorem selectedExponentKills5 (M b : ℕ) (h16 : Nat.Coprime 16 M) :
    (16 : ZMod M) ^ (Nat.lcm (ArithmeticFunction.carmichael M) (5 ^ b)) = 1 := by
  let u := ZMod.unitOfCoprime 16 h16
  have h : u ^ (Nat.lcm (ArithmeticFunction.carmichael M) (5 ^ b)) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one
      (ArithmeticFunction.pow_carmichael u)).trans (Nat.dvd_lcm_left _ _))
  have hh := congrArg (fun v : (ZMod M)ˣ => (v : ZMod M)) h
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime,
    Nat.cast_ofNat, u] using hh

private theorem lte16_5 (T : ℕ) (hT0 : T ≠ 0) :
    (16 ^ T - 1).factorization 5 = 1 + T.factorization 5 := by
  have h := Nat.multiplicity_pow_sub_pow (p := 5) (x := 16) (y := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hT0
  have h15 : multiplicity 5 (15 : ℕ) = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd (by norm_num : 5 ^ 1 ∣ (15 : ℕ))
      (by norm_num : ¬5 ^ (1 + 1) ∣ (15 : ℕ))
  rw [Nat.factorization_def _ (by norm_num : Nat.Prime 5),
    Nat.factorization_def _ (by norm_num : Nat.Prime 5)]
  norm_num only [one_pow, Nat.reduceSub] at h ⊢
  simpa only [h15] using h

private theorem selectedPrincipal5 (M r : ℕ) (hM : M.Coprime 10) (hr : 1 ≤ r)
    (hb : ∀ p : ℕ, p.Prime → p ∣ M → (p - 1).factorization 5 ≤ r - 1) :
    ∃ c : ℕ, 16 ^ (Nat.lcm (ArithmeticFunction.carmichael M) (5 ^ (r - 1))) =
      1 + 5 ^ r * c ∧ ¬5 ∣ c := by
  let T := Nat.lcm (ArithmeticFunction.carmichael M) (5 ^ (r - 1))
  have hM0 : M ≠ 0 := by rintro rfl; norm_num at hM
  have hcarm0 : ArithmeticFunction.carmichael M ≠ 0 :=
    ne_zero_of_dvd_ne_zero (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hM0)).ne'
      (ArithmeticFunction.carmichael_dvd_totient M)
  have hT0 : T ≠ 0 := Nat.lcm_ne_zero hcarm0 (by positivity)
  have hTv := selectedExponentVal5 M (r - 1) hM hb
  have hv : multiplicity 5 (16 ^ T - 1) = r := by
    rw [← Nat.factorization_def _ (by norm_num : Nat.Prime 5), lte16_5 T hT0]
    change 1 + (Nat.lcm (ArithmeticFunction.carmichael M) (5 ^ (r - 1))).factorization 5 = r
    rw [hTv]
    omega
  have hn : 16 ^ T - 1 ≠ 0 := by
    have hpow : 1 < (16 : ℕ) ^ T := one_lt_pow₀ (by norm_num) hT0
    omega
  have hfin : FiniteMultiplicity (5 : ℕ) (16 ^ T - 1) :=
    Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, Nat.pos_of_ne_zero hn⟩
  obtain ⟨c, hc, hcn⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  rw [hv] at hc
  refine ⟨c, ?_, hcn⟩
  change 16 ^ T = 1 + 5 ^ r * c
  omega

private theorem globalPrincipal5 (M r d u : ℕ) (hM : M.Coprime 10) (hr : 1 ≤ r)
    (hb : ∀ p : ℕ, p.Prime → p ∣ M → (p - 1).factorization 5 ≤ r - 1) :
    ∃ t : ℕ, 16 ^ t ≡ 1 + 5 ^ r * (M * u) [MOD 5 ^ (d + r) * M] := by
  let T := Nat.lcm (ArithmeticFunction.carmichael M) (5 ^ (r - 1))
  obtain ⟨c, hc, hcn⟩ := selectedPrincipal5 M r hM hr hb
  have h5M : Nat.Coprime 5 M :=
    (Nat.Coprime.of_dvd_right (by norm_num : 5 ∣ (10 : ℕ)) hM).symm
  have h16M : Nat.Coprime 16 M := by
    have h := (Nat.Coprime.of_dvd_right (by norm_num : 2 ∣ (10 : ℕ)) hM).symm.pow_left 4
    norm_num at h
    exact h
  obtain ⟨t, ht⟩ := principalReach5 r d hr (c : ℤ) ((M * u : ℕ) : ℤ)
    (by exact_mod_cast hcn)
  refine ⟨T * t, ?_⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul (h5M.pow_left (d + r))).mp
  constructor
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hc' : (16 : ZMod (5 ^ (d + r))) ^ T =
        1 + (5 : ZMod (5 ^ (d + r))) ^ r * c := by
      have h := congrArg (fun n : ℕ => (n : ZMod (5 ^ (d + r)))) hc
      simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h
    simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      pow_mul, hc']
    simpa only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul] using ht
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      pow_mul, T, selectedExponentKills5 M (r - 1) h16M, one_pow, ZMod.natCast_self,
      zero_mul, mul_zero, add_zero]

private theorem unitMultiplier (a m j : ℕ) (hm : 0 < m) (ha : a.Coprime m) :
    ∃ u : ℕ, a * u ≡ j [MOD m] := by
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let v := ZMod.unitOfCoprime a ha
  let x : ZMod m := ((v⁻¹ : (ZMod m)ˣ) : ZMod m) * (j : ZMod m)
  refine ⟨x.val, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  change v.val * (v.inv * (j : ZMod m)) = (j : ZMod m)
  rw [← mul_assoc, v.val_inv, one_mul]

/-- Every `5`-coprime numerator over `5 ^ (d + r) * M` (`M.Coprime 10`, `1 ≤ r`,
`(p - 1).factorization 5 ≤ r - 1` for primes `p ∣ M`) reaches every `1 / 5^d` circle-grid
translate along its base-`16` orbit. -/
theorem rationalGrid5 (M r d a j : ℕ) (hM : M.Coprime 10) (hr : 1 ≤ r)
    (hb : ∀ p : ℕ, p.Prime → p ∣ M → (p - 1).factorization 5 ≤ r - 1)
    (ha : a.Coprime 5) :
    ∃ t : ℕ, Int.fract ((16 : ℝ) ^ t * ((a : ℝ) / (5 ^ (d + r) * M))) =
      Int.fract ((a : ℝ) / (5 ^ (d + r) * M) + j / (5 : ℝ) ^ d) := by
  have hM0 : M ≠ 0 := by rintro rfl; norm_num at hM
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM0
  obtain ⟨u, hu⟩ := unitMultiplier a (5 ^ d) j (by positivity) (ha.pow_right d)
  obtain ⟨t, ht⟩ := globalPrincipal5 M r d u hM hr hb
  have hbig := fractOfModEq (16 ^ t * a) ((1 + 5 ^ r * (M * u)) * a)
    (5 ^ (d + r) * M) (ht.mul_right a)
  have hsmall := fractOfModEq (a * u) j (5 ^ d) hu
  push_cast at hbig hsmall
  have heq : ((1 + (5 : ℝ) ^ r * (M * u)) * a) / (5 ^ (d + r) * M) =
      (a : ℝ) / (5 ^ (d + r) * M) + (a * u) / (5 : ℝ) ^ d := by
    rw [pow_add]
    field_simp
  rw [heq] at hbig
  refine ⟨t, ?_⟩
  calc
    Int.fract ((16 : ℝ) ^ t * ((a : ℝ) / (5 ^ (d + r) * M))) =
        Int.fract ((a : ℝ) / (5 ^ (d + r) * M) + (a * u) / (5 : ℝ) ^ d) := by
      simpa only [mul_div_assoc] using hbig
    _ = Int.fract ((a : ℝ) / (5 ^ (d + r) * M) + j / (5 : ℝ) ^ d) := by
      rw [← Int.fract_add_fract ((a : ℝ) / (5 ^ (d + r) * M))
        ((a * u) / (5 : ℝ) ^ d), hsmall, Int.fract_add_fract]

/-- Complete-period normalized half-open interval discrepancy `< 1 / 5^d` for reduced rationals
with denominator `5 ^ (d + r) * M`. -/
theorem rational_period_grid5_discrepancy (M r d a : ℕ) (hM : M.Coprime 10) (hr : 1 ≤ r)
    (hb : ∀ p : ℕ, p.Prime → p ∣ M → (p - 1).factorization 5 ≤ r - 1)
    (ha : a.Coprime (5 ^ (d + r) * M))
    (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    |(((Finset.range (orderOf (16 : ZMod (5 ^ (d + r) * M)))).filter
        (fun t => Int.fract ((16 : ℝ) ^ t * ((a : ℝ) / (5 ^ (d + r) * M : ℕ))) ∈
          Set.Ico u v)).card : ℝ) /
      (orderOf (16 : ZMod (5 ^ (d + r) * M)) : ℝ) - (v - u)| < 1 / (5 : ℝ) ^ d := by
  have hM0 : M ≠ 0 := by rintro rfl; norm_num at hM
  have hq : 0 < 5 ^ (d + r) * M := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero hM0)
  have hM2 : M.Coprime 2 := Nat.Coprime.of_dvd_right (by norm_num : 2 ∣ 10) hM
  have h16M : Nat.Coprime 16 M := by
    simpa only [show (2 : ℕ) ^ 4 = 16 by norm_num] using hM2.symm.pow_left 4
  have h16 : Nat.Coprime 16 (5 ^ (d + r) * M) :=
    ((by norm_num : Nat.Coprime 16 5).pow_right (d + r)).mul_right h16M
  let q := 5 ^ (d + r) * M
  have hSne : (RationalHexOrbit.orbitSet a q).Nonempty :=
    ⟨RationalHexOrbit.orbitPoint a q 0,
      RationalHexOrbit.orbitPoint_mem_orbitSet a q 0 hq h16⟩
  have hS : ∀ x ∈ RationalHexOrbit.orbitSet a q, x ∈ Set.Ico (0 : ℝ) 1 :=
    fun _ hx => RationalHexOrbit.orbitSet_subset_Ico a q hx
  have hinv : ∀ (j : ℕ), j < 5 ^ d → ∀ x ∈ RationalHexOrbit.orbitSet a q,
      Int.fract (x + (j : ℝ) / ((5 ^ d : ℕ) : ℝ)) ∈ RationalHexOrbit.orbitSet a q := by
    intro j _ x hx
    obtain ⟨s, rfl⟩ := (RationalHexOrbit.mem_orbitSet_iff a q hq h16 x).mp hx
    have h5q : 5 ∣ q := dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega : d + r ≠ 0)) M
    have ha5 : a.Coprime 5 := Nat.Coprime.of_dvd_right h5q ha
    have hs5 : (16 ^ s * a).Coprime 5 :=
      ((by norm_num : Nat.Coprime 16 5).pow_left s).mul_left ha5
    obtain ⟨t, ht⟩ := rationalGrid5 M r d (16 ^ s * a) j hM hr hb hs5
    apply (RationalHexOrbit.mem_orbitSet_iff a q hq h16 _).mpr
    refine ⟨t + s, ?_⟩
    dsimp only [RationalHexOrbit.orbitPoint, q]
    rw [Int.fract_fract_add]
    push_cast at ht ⊢
    simpa only [pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_assoc, mul_assoc] using ht
  have h := finiteCircle_grid_discrepancy (RationalHexOrbit.orbitSet a q) hSne
    (5 ^ d) (by positivity) hS hinv u v hu huv hv
  unfold finiteIcoCount at h
  rw [RationalHexOrbit.orbitSet_filter_card a q hq ha,
    RationalHexOrbit.orbitSet_card a q hq ha] at h
  have hf : ((Finset.range (orderOf (16 : ZMod q))).filter
        (fun t => Int.fract ((16 : ℝ) ^ t * ((a : ℝ) / (q : ℕ))) ∈ Set.Ico u v)) =
      ((Finset.range (orderOf (16 : ZMod q))).filter
        (fun t => RationalHexOrbit.orbitPoint a q t ∈ Set.Ico u v)) := by
    apply Finset.filter_congr
    intro t _
    rfl
  rw [hf]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

end PrimeGrid5

/-! ## Part 2: Accelerated 5-adic backward-difference BBP shadow `R_{N,k}` -/

/-- Exact rational order-`k` backward difference `∇^k S_N = ∑_{j=0}^k (-1)^j C(k,j) S_{N-j}`
of the inclusive rational BBP prefix. -/
@[expose] def bbpBackwardDiffRat (N k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * bbpPartialSumRat (N - j)

/-- Normalized backward-difference rational BBP shadow `R_{N,k} = (16 / 15)^k ∇^k S_N`. -/
@[expose] def bbpAccelShadowRat (N k : ℕ) : ℚ :=
  (16 / 15 : ℚ) ^ k * bbpBackwardDiffRat N k

private theorem alternating_binomial_pow (a : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * a ^ (k - j) =
      (a - 1) ^ k := by
  have h := add_pow (-1 : ℝ) a k
  rw [show (-1 : ℝ) + a = a - 1 by ring] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Exact integral formula for the BBP tail `bbpTail m` on `[0, 1]`. -/
theorem bbpTail_eq_integral (m : ℕ) :
    bbpTail m =
      ∫ x in (0 : ℝ)..1,
        x ^ (8 * m + 8) * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8) := by
  have hsub : Set.uIoc (0 : ℝ) 1 ⊆ Set.Icc 0 1 := by
    rw [Set.uIoc_of_le (by norm_num)]
    exact Set.Ioc_subset_Icc_self
  have hterm (r : ℕ) :
      bbpCoeff (m + r + 1) / (16 : ℝ) ^ (r + 1) =
        ∫ x in (0 : ℝ)..1,
          (x ^ (8 * m + 8) / 16) * ((x ^ 8 / 16) ^ r * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5)) := by
    have hi := integral_bbpTerm (m + r + 1)
    have hmul := congrArg (fun z : ℝ => (16 : ℝ) ^ m * z) hi
    rw [← intervalIntegral.integral_const_mul] at hmul
    have h_rhs : (16 : ℝ) ^ m * (bbpCoeff (m + r + 1) / (16 : ℝ) ^ (m + r + 1)) =
        bbpCoeff (m + r + 1) / (16 : ℝ) ^ (r + 1) := by
      rw [show m + r + 1 = m + (r + 1) by omega, pow_add]
      field_simp
    rw [h_rhs] at hmul
    rw [← hmul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [show m + r + 1 = m + (r + 1) by omega, div_pow, pow_add (x ^ 8) m (r + 1),
      pow_add (16 : ℝ) m (r + 1), ← pow_mul x 8 m, pow_succ' (x ^ 8) r,
      pow_succ' (16 : ℝ) r, div_pow, pow_add x (8 * m) 8]
    field_simp
  have hsum :
      HasSum (fun r : ℕ => ∫ x in (0 : ℝ)..1,
        (x ^ (8 * m + 8) / 16) * ((x ^ 8 / 16) ^ r * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5)))
        (∫ x in (0 : ℝ)..1,
          x ^ (8 * m + 8) * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8)) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun r (_ : ℝ) => 8 * (1 / (16 : ℝ)) ^ r)
    · intro r
      exact (by fun_prop : Continuous (fun x : ℝ =>
        (x ^ (8 * m + 8) / 16) *
          ((x ^ 8 / 16) ^ r * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5)))).aestronglyMeasurable
    · intro r
      refine MeasureTheory.ae_of_all _ fun x hx => ?_
      have hx' := hsub hx
      have h1 : ‖x ^ (8 * m + 8) / (16 : ℝ)‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hx'.1 _) (by norm_num))]
        have hp : x ^ (8 * m + 8) ≤ 1 := pow_le_one₀ hx'.1 hx'.2
        linarith
      rw [norm_mul]
      calc
        ‖x ^ (8 * m + 8) / (16 : ℝ)‖ *
            ‖(x ^ 8 / 16) ^ r * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5)‖ ≤
          1 * (8 * (1 / (16 : ℝ)) ^ r) :=
            mul_le_mul h1 (norm_bbpTerm_le r x hx') (norm_nonneg _) (by norm_num)
        _ = 8 * (1 / (16 : ℝ)) ^ r := one_mul _
    · exact MeasureTheory.ae_of_all _ fun _ _ =>
        (summable_geometric_of_lt_one (by norm_num : 0 ≤ 1 / (16 : ℝ))
          (by norm_num)).mul_left 8
    · exact intervalIntegrable_const
    · refine MeasureTheory.ae_of_all _ fun x hx => ?_
      have hx' := hsub hx
      have hs := (hasSum_bbpTerm x hx').mul_left (x ^ (8 * m + 8) / 16)
      have hden : (16 : ℝ) - x ^ 8 ≠ 0 := by
        have h8 := pow_le_one₀ hx'.1 hx'.2 (n := 8)
        linarith
      have h1 : (1 : ℝ) - x ^ 8 / 16 ≠ 0 := by
        have h8 := pow_le_one₀ hx'.1 hx'.2 (n := 8)
        linarith
      convert hs using 1
      field_simp
  have hsum' : HasSum (fun r : ℕ => bbpCoeff (m + r + 1) / (16 : ℝ) ^ (r + 1))
      (∫ x in (0 : ℝ)..1,
        x ^ (8 * m + 8) * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8)) := by
    simpa only [← hterm] using hsum
  exact (hasSum_bbpTail m).unique hsum'

/-- Exact signed integral remainder `(16 : ℝ)^N * π - R_{N,k}` for `k ≤ N`. -/
theorem bbpAccelShadow_error_eq_integral (N k : ℕ) (hk : k ≤ N) :
    (16 : ℝ) ^ N * Real.pi - (bbpAccelShadowRat N k : ℝ) =
      (16 / 15 : ℝ) ^ k * (-1 : ℝ) ^ k *
        ∫ x in (0 : ℝ)..1,
          x ^ (8 * (N - k) + 8) * (1 - x ^ 8) ^ k *
            (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8) := by
  have hpi_comb :
      (16 / 15 : ℝ) ^ k *
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
          ((16 : ℝ) ^ (N - j) * Real.pi)) =
        (16 : ℝ) ^ N * Real.pi := by
    have hsum :
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
          ((16 : ℝ) ^ (N - j) * Real.pi)) =
        (16 : ℝ) ^ (N - k) * Real.pi *
          (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
            (16 : ℝ) ^ (k - j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show N - j = (N - k) + (k - j) by omega, pow_add]
      ring
    rw [hsum, alternating_binomial_pow 16 k]
    have h15 : ((16 : ℝ) - 1) = 15 := by norm_num
    rw [h15, div_pow]
    have h15ne : (15 : ℝ) ^ k ≠ 0 := by positivity
    calc
      (16 : ℝ) ^ k / 15 ^ k * ((16 : ℝ) ^ (N - k) * Real.pi * 15 ^ k) =
          ((16 : ℝ) ^ k * (16 : ℝ) ^ (N - k)) * Real.pi * (15 ^ k / 15 ^ k) := by ring
      _ = (16 : ℝ) ^ N * Real.pi := by
        rw [div_self h15ne, mul_one, ← pow_add, show k + (N - k) = N by omega]
  have hcast : (bbpAccelShadowRat N k : ℝ) =
      (16 / 15 : ℝ) ^ k *
        ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
          bbpPartialSum (N - j) := by
    unfold bbpAccelShadowRat bbpBackwardDiffRat
    push_cast
    simp_rw [cast_bbpPartialSumRat]
  rw [← hpi_comb, hcast, ← mul_sub, ← Finset.sum_sub_distrib]
  have hdiff :
      (∑ j ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * ((16 : ℝ) ^ (N - j) * Real.pi) -
          (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * bbpPartialSum (N - j))) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * bbpTail (N - j) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_mul_pi_eq_bbpPartialSum_add_bbpTail (N - j)]
    ring
  rw [hdiff]
  simp_rw [bbpTail_eq_integral]
  have hint (j : ℕ) : IntervalIntegrable
      (fun x : ℝ => (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
        (x ^ (8 * (N - j) + 8) * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8)))
      MeasureTheory.volume 0 1 := by
    have hnum_cont : Continuous (fun x : ℝ =>
        x ^ (8 * (N - j) + 8) * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5)) :=
      (continuous_pow (8 * (N - j) + 8)).mul
        (((continuous_const.sub (continuous_const.mul (continuous_pow 3))).sub
          (continuous_pow 4)).sub (continuous_pow 5))
    have hden_cont : Continuous (fun x : ℝ => (16 : ℝ) - x ^ 8) :=
      continuous_const.sub (continuous_pow 8)
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num)]
    apply ContinuousOn.const_mul
    apply ContinuousOn.div hnum_cont.continuousOn hden_cont.continuousOn
    intro x hx
    have h8 := pow_le_one₀ hx.1 hx.2 (n := 8)
    linarith
  have hpull :
      (∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
          ∫ x in (0 : ℝ)..1,
            x ^ (8 * (N - j) + 8) * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8)) =
      ∫ x in (0 : ℝ)..1,
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
            (x ^ (8 * (N - j) + 8) * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8)) := by
    simp_rw [← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_finsetSum (fun j _ => hint j)).symm
  rw [hpull, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul ((-1 : ℝ) ^ k)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  have hpt :
      (∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
          (x ^ (8 * (N - j) + 8) * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8))) =
      (x ^ (8 * (N - k) + 8) * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8)) *
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
          (x ^ 8) ^ (k - j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : x ^ (8 * (N - j) + 8) = x ^ (8 * (N - k) + 8) * (x ^ 8) ^ (k - j) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [hpow]
    ring
  rw [hpt, alternating_binomial_pow (x ^ 8) k]
  have hsign : (x ^ 8 - 1) ^ k = (-1 : ℝ) ^ k * (1 - x ^ 8) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hsign]
  ring

/-- Exponential initialized shadow bound `|16^N * π - R_{N,k}| ≤ (4 / 15)^(k + 1)`
whenever `2 * k ≤ N + 1` (including `k = N / 2` for every `N`). -/
theorem abs_pow_mul_pi_sub_bbpAccelShadow_le (N k : ℕ) (hk : 2 * k ≤ N + 1) :
    |(16 : ℝ) ^ N * Real.pi - (bbpAccelShadowRat N k : ℝ)| ≤ (4 / 15 : ℝ) ^ (k + 1) := by
  have hkN : k ≤ N := by omega
  rw [bbpAccelShadow_error_eq_integral N k hkN]
  let g : ℝ → ℝ := fun x =>
    x ^ (8 * (N - k) + 8) * (1 - x ^ 8) ^ k *
      (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8)
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 1 := by
    have hnum_cont : Continuous (fun x : ℝ =>
        x ^ (8 * (N - k) + 8) * (1 - x ^ 8) ^ k * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5)) :=
      ((continuous_pow (8 * (N - k) + 8)).mul
        ((continuous_const.sub (continuous_pow 8)).pow k)).mul
        (((continuous_const.sub (continuous_const.mul (continuous_pow 3))).sub
          (continuous_pow 4)).sub (continuous_pow 5))
    have hden_cont : Continuous (fun x : ℝ => (16 : ℝ) - x ^ 8) :=
      continuous_const.sub (continuous_pow 8)
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num)]
    apply ContinuousOn.div hnum_cont.continuousOn hden_cont.continuousOn
    intro x hx
    have h8 := pow_le_one₀ hx.1 hx.2 (n := 8)
    linarith
  have hg_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x := by
    intro x hx
    dsimp [g]
    have h8 : x ^ 8 ≤ 1 := pow_le_one₀ hx.1 hx.2
    have h3 : x ^ 3 ≤ 1 := pow_le_one₀ hx.1 hx.2
    have h4 : x ^ 4 ≤ 1 := pow_le_one₀ hx.1 hx.2
    have h5 : x ^ 5 ≤ 1 := pow_le_one₀ hx.1 hx.2
    exact div_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (by linarith) _)) (by linarith))
      (by linarith)
  have hg_upper : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x ≤ (1 / 4 : ℝ) ^ k * (4 / 15) := by
    intro x hx
    dsimp [g]
    have h8_0 : 0 ≤ x ^ 8 := pow_nonneg hx.1 8
    have h8_1 : x ^ 8 ≤ 1 := pow_le_one₀ hx.1 hx.2
    have hkern : (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8) ≤ 4 / 15 := by
      have hnum : 4 - 2 * x ^ 3 - x ^ 4 - x ^ 5 ≤ 4 := by
        linarith [pow_nonneg hx.1 3, pow_nonneg hx.1 4, pow_nonneg hx.1 5]
      have hden : (15 : ℝ) ≤ 16 - x ^ 8 := by linarith
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have hpow_mono : x ^ (8 * (N - k) + 8) ≤ (x ^ 8) ^ k := by
      rw [show 8 * (N - k) + 8 = 8 * (N - k + 1) by omega, pow_mul]
      exact pow_le_pow_of_le_one h8_0 h8_1 (by omega : k ≤ N - k + 1)
    have hprod_quarter : (x ^ 8) ^ k * (1 - x ^ 8) ^ k ≤ (1 / 4 : ℝ) ^ k := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (mul_nonneg h8_0 (by linarith))
      nlinarith [sq_nonneg (x ^ 8 - 1 / 2)]
    have hRewrite : x ^ (8 * (N - k) + 8) * (1 - x ^ 8) ^ k *
        (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8) =
        (x ^ (8 * (N - k) + 8) * (1 - x ^ 8) ^ k) *
          ((4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8)) := by ring
    rw [hRewrite]
    have hkern_0 : 0 ≤ (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8) := by
      have h3 : x ^ 3 ≤ 1 := pow_le_one₀ hx.1 hx.2
      have h4 : x ^ 4 ≤ 1 := pow_le_one₀ hx.1 hx.2
      have h5 : x ^ 5 ≤ 1 := pow_le_one₀ hx.1 hx.2
      exact div_nonneg (by linarith) (by linarith)
    calc
      (x ^ (8 * (N - k) + 8) * (1 - x ^ 8) ^ k) *
          ((4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8)) ≤
        ((x ^ 8) ^ k * (1 - x ^ 8) ^ k) * (4 / 15) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right hpow_mono (pow_nonneg (by linarith) k)
          · exact hkern
          · exact hkern_0
          · exact mul_nonneg (pow_nonneg h8_0 k) (pow_nonneg (by linarith) k)
      _ ≤ (1 / 4 : ℝ) ^ k * (4 / 15) :=
        mul_le_mul_of_nonneg_right hprod_quarter (by norm_num)
  have hint_nonneg : 0 ≤ ∫ x in (0 : ℝ)..1, g x :=
    intervalIntegral.integral_nonneg (by norm_num) hg_nonneg
  have hint_le : (∫ x in (0 : ℝ)..1, g x) ≤ (1 / 4 : ℝ) ^ k * (4 / 15) := by
    calc
      (∫ x in (0 : ℝ)..1, g x) ≤ ∫ _ in (0 : ℝ)..1, (1 / 4 : ℝ) ^ k * (4 / 15) :=
        intervalIntegral.integral_mono_on (by norm_num) hg_int intervalIntegrable_const hg_upper
      _ = (1 / 4 : ℝ) ^ k * (4 / 15) := by simp
  change |(16 / 15 : ℝ) ^ k * (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..1, g x| ≤ (4 / 15 : ℝ) ^ (k + 1)
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (16 / 15 : ℝ) ^ k),
    abs_neg_one_pow, mul_one, abs_of_nonneg hint_nonneg]
  calc
    (16 / 15 : ℝ) ^ k * (∫ x in (0 : ℝ)..1, g x) ≤
        (16 / 15 : ℝ) ^ k * ((1 / 4 : ℝ) ^ k * (4 / 15)) :=
      mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (4 / 15 : ℝ) ^ (k + 1) := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num

/-- Contiguous linear-window exponential shadow bound across every shift `t : ℕ`. -/
theorem abs_shifted_pi_sub_bbpAccelShadow_le (N k t : ℕ) (hk : 2 * k ≤ N + 1) :
    |(16 : ℝ) ^ (N + t) * Real.pi - (16 : ℝ) ^ t * (bbpAccelShadowRat N k : ℝ)| ≤
      (16 : ℝ) ^ t * (4 / 15 : ℝ) ^ (k + 1) := by
  have hfactor : (16 : ℝ) ^ (N + t) * Real.pi - (16 : ℝ) ^ t * (bbpAccelShadowRat N k : ℝ) =
      (16 : ℝ) ^ t * ((16 : ℝ) ^ N * Real.pi - (bbpAccelShadowRat N k : ℝ)) := by
    rw [pow_add]
    ring
  rw [hfactor, abs_mul, abs_of_pos (by positivity : 0 < (16 : ℝ) ^ t)]
  exact mul_le_mul_of_nonneg_left (abs_pow_mul_pi_sub_bbpAccelShadow_le N k hk) (by positivity)

/-- Every accelerated BBP shadow `R_{N,k}` with `2 * k ≤ N + 1` is strictly positive. -/
theorem bbpAccelShadowRat_pos (N k : ℕ) (hk : 2 * k ≤ N + 1) :
    0 < bbpAccelShadowRat N k := by
  have herr := (abs_le.mp (abs_pow_mul_pi_sub_bbpAccelShadow_le N k hk)).2
  have hpow : (1 : ℝ) ≤ (16 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  have hpi : (2 : ℝ) < Real.pi := Real.pi_gt_three.trans_le' (by norm_num)
  have hbound : (4 / 15 : ℝ) ^ (k + 1) ≤ 4 / 15 := by
    rw [pow_succ']
    have h1 : (4 / 15 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hposR : (0 : ℝ) < (bbpAccelShadowRat N k : ℝ) := by nlinarith
  exact_mod_cast hposR

/-! ## Part 3: Exact 5-adic denominator decomposition & unconditional `1 / 5^k` grid -/

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Terminal `5`-adic pole identity `8 * ((5 ^ (2 * r) - 1) / 8) + 1 = 5 ^ (2 * r)`. -/
theorem bbpAnchor5_eq (r : ℕ) :
    8 * ((5 ^ (2 * r) - 1) / 8) + 1 = 5 ^ (2 * r) := by
  have hm : (5 ^ (2 * r)) % 8 = 1 := by
    rw [pow_mul]
    norm_num [Nat.pow_mod]
  have hp : 0 < (5 : ℕ) ^ (2 * r) := by positivity
  have hd := Nat.mod_add_div ((5 : ℕ) ^ (2 * r)) 8
  omega

private theorem backwardDiff_den_dvd (N k : ℕ) :
    (bbpBackwardDiffRat N k).den ∣
      ∏ j ∈ Finset.range (k + 1), (bbpPartialSumRat (N - j)).den := by
  unfold bbpBackwardDiffRat
  refine (Finset.Rat.den_sum_dvd_prod_den _ _).trans ?_
  apply Finset.prod_dvd_prod_of_dvd
  intro j _
  have hc_int : ((-1 : ℚ) ^ j * (Nat.choose k j : ℚ)).den = 1 := by
    have hz : (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) =
        (((-1 : ℤ) ^ j * (Nat.choose k j : ℤ) : ℤ) : ℚ) := by push_cast; rfl
    rw [hz]
    exact Rat.den_intCast _
  have h := Rat.mul_den_dvd ((-1 : ℚ) ^ j * (Nat.choose k j : ℚ)) (bbpPartialSumRat (N - j))
  rw [hc_int, one_mul] at h
  exact h

/-- Divisibility bound for the reduced denominator of `bbpAccelShadowRat N k`. -/
theorem bbpAccelShadowRat_den_dvd (N k : ℕ) :
    (bbpAccelShadowRat N k).den ∣
      15 ^ k * ∏ j ∈ Finset.range (k + 1), (bbpPartialSumRat (N - j)).den := by
  unfold bbpAccelShadowRat
  have h16_15 : ((16 / 15 : ℚ) ^ k).den ∣ 15 ^ k := by
    rw [div_pow, show (16 : ℚ) ^ k = ((16 ^ k : ℕ) : ℚ) by norm_cast,
      show (15 : ℚ) ^ k = ((15 ^ k : ℕ) : ℚ) by norm_cast]
    apply Int.natCast_dvd_natCast.mp
    simpa only [Rat.divInt_eq_div, Int.cast_natCast] using
      Rat.den_dvd ((16 ^ k : ℕ) : ℤ) ((15 ^ k : ℕ) : ℤ)
  exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul h16_15 (backwardDiff_den_dvd N k))

/-- Every reduced denominator of `R_{N,k}` is odd. -/
theorem bbpAccelShadowRat_den_odd (N k : ℕ) :
    Odd (bbpAccelShadowRat N k).den := by
  apply Odd.of_dvd_nat _ (bbpAccelShadowRat_den_dvd N k)
  apply Odd.mul
  · exact Odd.pow (by decide : Odd 15)
  · apply Finset.prod_induction (fun j => (bbpPartialSumRat (N - j)).den) Odd
    · intro a b ha hb; exact ha.mul hb
    · exact odd_one
    · intro j _; exact bbpPartialSumRat_den_odd (N - j)

private theorem val5_add_gtNeg (m : ℕ) (hm : 0 < m) (a b : ℚ)
    (ha : -(m : ℤ) < padicValRat 5 a) (hb : -(m : ℤ) < padicValRat 5 b) :
    -(m : ℤ) < padicValRat 5 (a + b) := by
  by_cases hab : a + b = 0
  · rw [hab, padicValRat.zero]; omega
  · exact lt_of_lt_of_le (lt_min ha hb) (padicValRat.min_le_padicValRat_add hab)

private theorem val5_sub_gtNeg (m : ℕ) (hm : 0 < m) (a b : ℚ)
    (ha : -(m : ℤ) < padicValRat 5 a) (hb : -(m : ℤ) < padicValRat 5 b) :
    -(m : ℤ) < padicValRat 5 (a - b) := by
  rw [sub_eq_add_neg]
  apply val5_add_gtNeg m hm a (-b) ha
  simpa only [padicValRat.neg] using hb

private theorem val5_nat_div_gtNeg (m a b : ℕ) (hm : 0 < m)
    (hb : 0 < b) (hbm : b < 5 ^ m) :
    -(m : ℤ) < padicValRat 5 ((a : ℚ) / b) := by
  have hmult : multiplicity 5 b < m := by
    by_contra h
    have hd : 5 ^ m ∣ b := (multiplicity_dvd_iff_le (p := 5) (by omega : b ≠ 0)).mpr (by omega)
    exact (not_le_of_gt hbm) (Nat.le_of_dvd hb hd)
  by_cases ha : a = 0
  · simp only [ha, Nat.cast_zero, zero_div, padicValRat.zero]; omega
  · rw [padicValRat.div (by exact_mod_cast ha) (by exact_mod_cast (Nat.ne_of_gt hb)),
      padicValRat.of_nat, padicValRat.of_nat]
    omega

private theorem val5_sum_range_gtNeg (m : ℕ) (hm : 0 < m) (n : ℕ) (f : ℕ → ℚ)
    (hf : ∀ j < n, -(m : ℤ) < padicValRat 5 (f j)) :
    -(m : ℤ) < padicValRat 5 (∑ j ∈ Finset.range n, f j) := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, padicValRat.zero]; omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact val5_add_gtNeg m hm _ _ (ih (fun j hj => hf j (by omega))) (hf n (by omega))

private theorem val5_int_mul_gtNeg (m : ℕ) (hm : 0 < m) (z : ℤ) (q : ℚ)
    (hq : -(m : ℤ) < padicValRat 5 q) :
    -(m : ℤ) < padicValRat 5 ((z : ℚ) * q) := by
  by_cases hz : z = 0
  · simp only [hz, Int.cast_zero, zero_mul, padicValRat.zero]; omega
  · by_cases hqz : q = 0
    · simp only [hqz, mul_zero, padicValRat.zero]; omega
    · have hzval : (0 : ℤ) ≤ padicValRat 5 (z : ℚ) := by
        rcases Int.natAbs_eq z with hpos | hneg
        · rw [congrArg (Int.cast (R := ℚ)) hpos, Int.cast_natCast, padicValRat.of_nat]
          exact Nat.cast_nonneg _
        · rw [congrArg (Int.cast (R := ℚ)) hneg, Int.cast_neg, Int.cast_natCast,
            padicValRat.neg, padicValRat.of_nat]
          exact Nat.cast_nonneg _
      rw [padicValRat.mul (by exact_mod_cast hz) hqz]
      omega

/-- Exact 5-adic valuation `padicValRat 5 R_{N,k} = -(2r + k)` at `N = (5^(2r) - 1) / 8`,
derived from `bbpPartialSumRat_padicValRat_five` (`FiveAdicNonCancellation.lean`). -/
theorem bbpAccelShadowRat_val5 (r k : ℕ) (hr : 1 ≤ r)
    (hk : k ≤ (5 ^ (2 * r) - 1) / 8) :
    padicValRat 5 (bbpAccelShadowRat ((5 ^ (2 * r) - 1) / 8) k) =
      -((2 * r + k : ℕ) : ℤ) := by
  let N := (5 ^ (2 * r) - 1) / 8
  have hN : 8 * N + 1 = 5 ^ (2 * r) := bbpAnchor5_eq r
  have hp25 : 25 ≤ 5 ^ (2 * r) := by
    calc 25 = 5 ^ (2 * 1) := by norm_num
      _ ≤ 5 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hfiveExp_N : fiveExp N = 2 * r := by
    unfold fiveExp
    apply (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).mpr
    refine ⟨by omega, ?_⟩
    rw [pow_succ]
    omega
  have hfiveExp_lt (n : ℕ) (hn : n < N) : fiveExp n < 2 * r := by
    unfold fiveExp
    exact Nat.log_lt_of_lt_pow (by omega) (by omega)
  have hback : padicValRat 5 (bbpBackwardDiffRat N k) = -((2 * r : ℕ) : ℤ) := by
    unfold bbpBackwardDiffRat
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    let tailSum : ℚ := ∑ i ∈ Finset.range k,
      (-1 : ℚ) ^ (i + 1) * (Nat.choose k (i + 1) : ℚ) * bbpPartialSumRat (N - (i + 1))
    have htail : -((2 * r : ℕ) : ℤ) < padicValRat 5 tailSum := by
      apply val5_sum_range_gtNeg (2 * r) (by omega)
      intro i hi
      have hlt : N - (i + 1) < N := by omega
      have hexp := hfiveExp_lt (N - (i + 1)) hlt
      have hv_early : -((2 * r : ℕ) : ℤ) < padicValRat 5 (bbpPartialSumRat (N - (i + 1))) := by
        rw [bbpPartialSumRat_padicValRat_five]
        omega
      have hcast : (-1 : ℚ) ^ (i + 1) * (Nat.choose k (i + 1) : ℚ) =
          (((-1 : ℤ) ^ (i + 1) * (Nat.choose k (i + 1) : ℤ) : ℤ) : ℚ) := by push_cast; rfl
      rw [hcast]
      exact val5_int_mul_gtNeg (2 * r) (by omega) _ _ hv_early
    have ht : padicValRat 5 (bbpPartialSumRat N) = -((2 * r : ℕ) : ℤ) := by
      rw [bbpPartialSumRat_padicValRat_five, hfiveExp_N]
    change padicValRat 5 (tailSum + bbpPartialSumRat N) = -((2 * r : ℕ) : ℤ)
    rw [add_comm]
    by_cases htz : tailSum = 0
    · rw [htz, add_zero]; exact ht
    · have hne : bbpPartialSumRat N + tailSum ≠ 0 := by
        intro h0
        have : padicValRat 5 tailSum = padicValRat 5 (bbpPartialSumRat N) := by
          have hneg : tailSum = -bbpPartialSumRat N := eq_neg_of_add_eq_zero_right h0
          rw [hneg, padicValRat.neg]
        omega
      rw [padicValRat.add_eq_of_lt hne (ne_of_gt (bbpPartialSumRat_pos N)) htz (by omega)]
      exact ht
  have hback_ne : bbpBackwardDiffRat N k ≠ 0 := by
    intro h0; rw [h0, padicValRat.zero] at hback; omega
  have h16_15_val : padicValRat 5 ((16 / 15 : ℚ) ^ k) = -(k : ℤ) := by
    rw [padicValRat.pow, show (16 / 15 : ℚ) = ((16 : ℕ) : ℚ) / ((15 : ℕ) : ℚ) by norm_num,
      padicValRat.div (by norm_num) (by norm_num), padicValRat.of_nat, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by norm_num : ¬5 ∣ (16 : ℕ)),
      show multiplicity 5 (15 : ℕ) = 1 from
        multiplicity_eq_of_dvd_of_not_dvd (by norm_num : 5 ^ 1 ∣ (15 : ℕ))
          (by norm_num : ¬5 ^ (1 + 1) ∣ (15 : ℕ))]
    omega
  unfold bbpAccelShadowRat
  change padicValRat 5 ((16 / 15 : ℚ) ^ k * bbpBackwardDiffRat N k) = -((2 * r + k : ℕ) : ℤ)
  rw [padicValRat.mul (by positivity) hback_ne, h16_15_val, hback]
  omega

/-- Exact 5-adic denominator factorization `den(R_{N,k}) = 5^(2r + k) * D` with `D.Coprime 10`
and `(p - 1).factorization 5 ≤ 2r - 1` for every prime `p ∣ D` (requiring zero Euler-cover
congruence on `r`). -/
theorem bbpAccelShadowRat_den_decomposition5 (r k : ℕ) (hr : 1 ≤ r)
    (hk : k ≤ (5 ^ (2 * r) - 1) / 8) :
    ∃ D : ℕ,
      (bbpAccelShadowRat ((5 ^ (2 * r) - 1) / 8) k).den = 5 ^ (2 * r + k) * D ∧
      D.Coprime 10 ∧
      (∀ p : ℕ, p.Prime → p ∣ D → (p - 1).factorization 5 ≤ 2 * r - 1) := by
  let N := (5 ^ (2 * r) - 1) / 8
  let q := (bbpAccelShadowRat N k).den
  have hval := bbpAccelShadowRat_val5 r k hr hk
  have hz := Rat.num_or_den_zero_padicVal (bbpAccelShadowRat N k) (by norm_num : Nat.Prime 5)
  have hmult : multiplicity 5 q = 2 * r + k := by
    dsimp only [q, N]
    unfold padicValRat at hval
    rcases hz with hn | hd
    · rw [hn] at hval; omega
    · rw [hd] at hval; omega
  have hfact : q.factorization 5 = 2 * r + k := by
    rw [← Nat.multiplicity_eq_factorization (by norm_num : Nat.Prime 5)]
    exact hmult
  have hq0 : q ≠ 0 := (Rat.den_pos _).ne'
  have hq2 : q.Coprime 2 := Nat.coprime_two_right.mpr (bbpAccelShadowRat_den_odd N k)
  let D := ordCompl[5] q
  have hD2 : D.Coprime 2 := Nat.Coprime.of_dvd_left (Nat.ordCompl_dvd q 5) hq2
  have hD5 : D.Coprime 5 := (Nat.coprime_ordCompl (by norm_num : Nat.Prime 5) hq0).symm
  have hD10 : D.Coprime 10 := by
    simpa only [show 2 * 5 = (10 : ℕ) by norm_num] using hD2.mul_right hD5
  refine ⟨D, ?_, hD10, ?_⟩
  · calc
      q = 5 ^ q.factorization 5 * D := (Nat.ordProj_mul_ordCompl_eq_self q 5).symm
      _ = 5 ^ (2 * r + k) * D := by rw [hfact]
  · intro p hp hpD
    have hpq : p ∣ q := hpD.trans (Nat.ordCompl_dvd q 5)
    have hpdvd := hpq.trans (bbpAccelShadowRat_den_dvd N k)
    have hN_eq : 8 * N + 1 = 5 ^ (2 * r) := bbpAnchor5_eq r
    have h5pow_ge : 25 ≤ 5 ^ (2 * r) := by
      calc 25 = 5 ^ (2 * 1) := by norm_num
        _ ≤ 5 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp_le : p ≤ 5 ^ (2 * r) + 4 := by
      rcases hp.dvd_mul.mp hpdvd with hp15 | hpprod
      · have hp15' : p ∣ 15 := hp.dvd_of_dvd_pow hp15
        have h15_le : p ≤ 15 := Nat.le_of_dvd (by norm_num) hp15'
        omega
      · obtain ⟨j, _, hdivj⟩ := (Nat.prime_iff.mp hp).exists_mem_finset_dvd hpprod
        have hle_j := bbpPartialSumRat_den_prime_le (N - j) p hp hdivj
        omega
    have hp_ne2 : p ≠ 2 := by
      intro h2
      have hc := Nat.Coprime.of_dvd_left hpD hD2
      norm_num [h2] at hc
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne2
    have hnot : ¬ 5 ^ (2 * r) ∣ (p - 1) := by
      intro hdiv
      have h2div : 2 ∣ (p - 1) := by omega
      have hcop : Nat.Coprime 2 (5 ^ (2 * r)) :=
        (by norm_num : Nat.Coprime 2 5).pow_right (2 * r)
      have hmul_dvd : 2 * 5 ^ (2 * r) ∣ (p - 1) := hcop.mul_dvd_of_dvd_of_dvd h2div hdiv
      have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
      have hge := Nat.le_of_dvd hp1_pos hmul_dvd
      omega
    have hlt : (p - 1).factorization 5 < 2 * r := by
      by_contra h
      apply hnot
      exact (Nat.Prime.pow_dvd_iff_le_factorization
        (by norm_num : Nat.Prime 5) (Nat.sub_ne_zero_of_lt hp.one_lt)).mpr (by omega)
    omega

/-- Every translate of the `1 / 5^k` circle grid is reached inside one period of the accelerated
BBP shadow `R_{N,k}` (`N = (5^(2r) - 1) / 8`, `2 * k ≤ N + 1`, `r ≥ 1`), with zero Euler-cover
congruence hypothesis on `r`. -/
theorem bbpAccelShadow_grid_in_period (r k j : ℕ) (hr : 1 ≤ r)
    (hk : 2 * k ≤ (5 ^ (2 * r) - 1) / 8 + 1) :
    let N := (5 ^ (2 * r) - 1) / 8
    let R := bbpAccelShadowRat N k
    ∃ t < orderOf (16 : ZMod R.den),
      Int.fract ((16 : ℝ) ^ t * (R : ℝ)) = Int.fract ((R : ℝ) + (j : ℝ) / (5 : ℝ) ^ k) := by
  intro N R
  have hkN : k ≤ N := by omega
  have hpos : 0 < R := bbpAccelShadowRat_pos N k hk
  have hcast : (R : ℝ) = (R.num.natAbs : ℝ) / R.den := by
    have hnum : 0 ≤ R.num := Rat.num_nonneg.mpr hpos.le
    rw [Rat.cast_def]
    congr 1
    have hz := congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg hnum)
    simpa only [Int.cast_natCast] using hz.symm
  obtain ⟨D, hq, hD10, hb⟩ := bbpAccelShadowRat_den_decomposition5 r k hr hkN
  have ha_cop : R.num.natAbs.Coprime R.den := R.reduced
  have ha5 : R.num.natAbs.Coprime 5 := by
    apply Nat.Coprime.of_dvd_right _ ha_cop
    rw [hq]
    exact (dvd_pow_self 5 (by omega : 2 * r + k ≠ 0)).trans (dvd_mul_right _ D)
  obtain ⟨t, ht⟩ := PrimeGrid5.rationalGrid5 D (2 * r) k R.num.natAbs j hD10 (by omega) hb ha5
  have h16_cop : Nat.Coprime 16 R.den := by
    have h := (Nat.coprime_two_right.mpr (bbpAccelShadowRat_den_odd N k)).pow_right 4
    norm_num at h
    exact h.symm
  have hP : 0 < orderOf (16 : ZMod R.den) := RationalHexOrbit.period_pos R.den h16_cop
  refine ⟨t % orderOf (16 : ZMod R.den), Nat.mod_lt _ hP, ?_⟩
  rw [hcast]
  have hmod := RationalHexOrbit.orbitPoint_mod_period R.num.natAbs R.den t (Rat.den_pos R)
  dsimp only [RationalHexOrbit.orbitPoint] at hmod
  rw [hmod, hq, show 2 * r + k = k + 2 * r by omega]
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using ht

/-- Complete-period normalized `Ico` discrepancy of the accelerated BBP shadow `R_{N,k}` is
strictly less than `1 / 5^k` unconditionally for every `r ≥ 1` and `2 * k ≤ N + 1`. -/
theorem bbpAccelShadow_period_discrepancy (r k : ℕ) (hr : 1 ≤ r)
    (hk : 2 * k ≤ (5 ^ (2 * r) - 1) / 8 + 1)
    (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    let N := (5 ^ (2 * r) - 1) / 8
    let R := bbpAccelShadowRat N k
    let P := orderOf (16 : ZMod R.den)
    |(((Finset.range P).filter
        (fun t => Int.fract ((16 : ℝ) ^ t * (R : ℝ)) ∈ Set.Ico u v)).card : ℝ) /
      (P : ℝ) - (v - u)| < 1 / (5 : ℝ) ^ k := by
  intro N R P
  have hkN : k ≤ N := by omega
  have hpos : 0 < R := bbpAccelShadowRat_pos N k hk
  have hcast : (R : ℝ) = (R.num.natAbs : ℝ) / R.den := by
    have hnum : 0 ≤ R.num := Rat.num_nonneg.mpr hpos.le
    rw [Rat.cast_def]
    congr 1
    have hz := congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg hnum)
    simpa only [Int.cast_natCast] using hz.symm
  obtain ⟨D, hq, hD10, hb⟩ := bbpAccelShadowRat_den_decomposition5 r k hr hkN
  have ha_cop : R.num.natAbs.Coprime R.den := R.reduced
  rw [hcast]
  dsimp only [P]
  rw [hq, show 2 * r + k = k + 2 * r by omega] at ha_cop ⊢
  have h := PrimeGrid5.rational_period_grid5_discrepancy D (2 * r) k R.num.natAbs hD10
    (by omega) hb ha_cop u v hu huv hv
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h

/-! ## Part 4: Telescoping negative control `A_*(n) = 16 / (8n + 1) - 1 / (8n + 9)` -/

/-- Rational coefficient `A_*(j) = 16 / (8j + 1) - 1 / (8j + 9)` of the telescoping control. -/
@[expose] def teleStarCoeffRat (j : ℕ) : ℚ :=
  16 / (8 * (j : ℚ) + 1) - 1 / (8 * (j : ℚ) + 9)

/-- Inclusive rational prefix `S_n^* = ∑_{j=0}^n 16^(n - j) A_*(j)` of the telescoping control. -/
@[expose] def teleStarPartialSumRat (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1), (16 : ℚ) ^ (n - j) * teleStarCoeffRat j

/-- Normalized order-`k` backward-difference shadow `R_{N,k}^* = (16 / 15)^k ∇^k S_N^*`. -/
@[expose] def teleStarShadowRat (N k : ℕ) : ℚ :=
  (16 / 15 : ℚ) ^ k *
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * teleStarPartialSumRat (N - j)

/-- Exact closed form `S_n^* = 16^(n + 1) - 1 / (8n + 9)` showing `A_*(n)` telescopes to an
exact integer hexadecimal orbit. -/
theorem teleStarPartialSumRat_eq (n : ℕ) :
    teleStarPartialSumRat n = (16 : ℚ) ^ (n + 1) - 1 / (8 * (n : ℚ) + 9) := by
  induction n with
  | zero =>
    unfold teleStarPartialSumRat teleStarCoeffRat
    norm_num
  | succ n ih =>
    have hstep : teleStarPartialSumRat (n + 1) =
        16 * teleStarPartialSumRat n + teleStarCoeffRat (n + 1) := by
      unfold teleStarPartialSumRat
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [Nat.sub_self, pow_zero, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ']
      ring
    rw [hstep, ih]
    unfold teleStarCoeffRat
    push_cast
    rw [show 8 * ((n : ℚ) + 1) + 1 = 8 * (n : ℚ) + 9 by ring]
    have hne : (8 * (n : ℚ) + 9) ≠ 0 := by positivity
    rw [pow_succ' (16 : ℚ) (n + 1), pow_succ' (16 : ℚ) n]
    field_simp
    ring

private theorem anchor5_half_not_dvd5 (r : ℕ) (hr : 1 ≤ r) :
    ¬ 5 ∣ (((5 ^ (2 * r) - 1) / 8) / 2) ∧ 1 ≤ (((5 ^ (2 * r) - 1) / 8) / 2) := by
  have hmod80 : (5 ^ (2 * r)) % 80 = 25 ∨ (5 ^ (2 * r)) % 80 = 65 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    clear hr
    induction m with
    | zero => left; norm_num
    | succ m ihm =>
      rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by omega, pow_add, Nat.mul_mod]
      rcases ihm with h25 | h65
      · right; rw [h25]; norm_num
      · left; rw [h65]; norm_num
  have hp : 25 ≤ 5 ^ (2 * r) := by
    calc 25 = 5 ^ (2 * 1) := by norm_num
      _ ≤ 5 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hd := Nat.mod_add_div (5 ^ (2 * r)) 80
  rcases hmod80 with h25 | h65 <;> omega

/-- Negative control valuation theorem: the telescoping rational model `A_*(n)` manufactures the
exact same `-(2r + k)` 5-adic shadow valuation at `N = (5^(2r) - 1) / 8, k = N / 2` for every
`r ≥ 1`, despite converging to an exact integer hexadecimal orbit. -/
theorem teleStarShadowRat_val5 (r : ℕ) (hr : 1 ≤ r) :
    let N := (5 ^ (2 * r) - 1) / 8
    let k := N / 2
    padicValRat 5 (teleStarShadowRat N k) = -((2 * r + k : ℕ) : ℤ) := by
  intro N k
  obtain ⟨hk_ndvd, hk_ge1⟩ := anchor5_half_not_dvd5 r hr
  have hN : 8 * N + 1 = 5 ^ (2 * r) := bbpAnchor5_eq r
  have hN_ge3 : 3 ≤ N := by
    have hp : 25 ≤ 5 ^ (2 * r) := by
      calc 25 = 5 ^ (2 * 1) := by norm_num
        _ ≤ 5 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  let term : ℕ → ℚ := fun j =>
    (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * teleStarPartialSumRat (N - j)
  have hj0 : -((2 * r : ℕ) : ℤ) < padicValRat 5 (term 0) := by
    dsimp [term]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      teleStarPartialSumRat_eq]
    have h5div : 5 ∣ 5 ^ (2 * r) := dvd_pow_self 5 (by omega)
    have h5mod : (5 ^ (2 * r)) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5div
    apply val5_sub_gtNeg (2 * r) (by omega)
    · rw [show (16 : ℚ) ^ (N + 1) = ((16 ^ (N + 1) : ℕ) : ℚ) by norm_cast, padicValRat.of_nat]
      omega
    · have hnd : ¬5 ∣ (8 * N + 9) := by omega
      rw [show (1 : ℚ) / (8 * (N : ℚ) + 9) = ((1 : ℕ) : ℚ) / ((8 * N + 9 : ℕ) : ℚ) by
          push_cast; rfl,
        padicValRat.div (by norm_num) (by positivity), padicValRat.of_nat, padicValRat.of_nat,
        multiplicity_eq_zero_of_not_dvd (by norm_num : ¬5 ∣ (1 : ℕ)),
        multiplicity_eq_zero_of_not_dvd hnd]
      omega
  have hj1 : padicValRat 5 (term 1) = -((2 * r : ℕ) : ℤ) := by
    dsimp [term]
    simp only [pow_one, Nat.choose_one_right, teleStarPartialSumRat_eq]
    have hpole : 8 * (N - 1) + 9 = 5 ^ (2 * r) := by omega
    have hsplit :
        (-1 : ℚ) * (k : ℚ) * ((16 : ℚ) ^ (N - 1 + 1) - 1 / (8 * ((N - 1 : ℕ) : ℚ) + 9)) =
        ((k : ℚ) / ((5 ^ (2 * r) : ℕ) : ℚ)) + (-(k : ℚ) * (16 : ℚ) ^ N) := by
      have hpQ : (8 * ((N - 1 : ℕ) : ℚ) + 9) = ((5 ^ (2 * r) : ℕ) : ℚ) := by exact_mod_cast hpole
      rw [hpQ, show N - 1 + 1 = N by omega]
      ring
    rw [hsplit]
    have hmain : padicValRat 5 ((k : ℚ) / ((5 ^ (2 * r) : ℕ) : ℚ)) = -((2 * r : ℕ) : ℤ) := by
      rw [padicValRat.div (by exact_mod_cast (by omega : k ≠ 0)) (by positivity),
        padicValRat.of_nat, padicValRat.of_nat,
        multiplicity_eq_zero_of_not_dvd hk_ndvd,
        Nat.multiplicity_prime_pow]
      omega
    have hint : -((2 * r : ℕ) : ℤ) < padicValRat 5 (-(k : ℚ) * (16 : ℚ) ^ N) := by
      have hz : -(k : ℚ) * (16 : ℚ) ^ N = ((-(k : ℤ) * (16 : ℤ) ^ N : ℤ) : ℚ) := by
        push_cast; rfl
      rw [hz]
      simpa only [mul_one] using
        val5_int_mul_gtNeg (2 * r) (by omega) (-(k : ℤ) * (16 : ℤ) ^ N) 1
          (by rw [padicValRat.one]; omega)
    have hne2 : -(k : ℚ) * (16 : ℚ) ^ N ≠ 0 := by
      have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have h16 : (16 : ℚ) ^ N ≠ 0 := by positivity
      exact mul_ne_zero (neg_ne_zero.mpr hk0) h16
    have hsum_ne : ((k : ℚ) / ((5 ^ (2 * r) : ℕ) : ℚ)) + (-(k : ℚ) * (16 : ℚ) ^ N) ≠ 0 := by
      intro h0
      have : padicValRat 5 (-(k : ℚ) * (16 : ℚ) ^ N) =
          padicValRat 5 ((k : ℚ) / ((5 ^ (2 * r) : ℕ) : ℚ)) := by
        have hneg : -(k : ℚ) * (16 : ℚ) ^ N = -((k : ℚ) / ((5 ^ (2 * r) : ℕ) : ℚ)) :=
          eq_neg_of_add_eq_zero_right h0
        rw [hneg, padicValRat.neg]
      omega
    rw [padicValRat.add_eq_of_lt hsum_ne (by positivity) hne2 (by omega)]
    exact hmain
  have hj_ge2 (j : ℕ) (hj2 : 2 ≤ j) (hjk : j ≤ k) :
      -((2 * r : ℕ) : ℤ) < padicValRat 5 (term j) := by
    dsimp [term]
    rw [teleStarPartialSumRat_eq]
    have hsub_val : -((2 * r : ℕ) : ℤ) <
        padicValRat 5 ((16 : ℚ) ^ (N - j + 1) - 1 / (8 * ((N - j : ℕ) : ℚ) + 9)) := by
      apply val5_sub_gtNeg (2 * r) (by omega)
      · rw [show (16 : ℚ) ^ (N - j + 1) = ((16 ^ (N - j + 1) : ℕ) : ℚ) by norm_cast,
          padicValRat.of_nat]
        omega
      · have hlt : 8 * (N - j) + 9 < 5 ^ (2 * r) := by omega
        convert val5_nat_div_gtNeg (2 * r) 1 (8 * (N - j) + 9) (by omega) (by omega) hlt using 1
        push_cast; rfl
    have hcast : (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) =
        (((-1 : ℤ) ^ j * (Nat.choose k j : ℤ) : ℤ) : ℚ) := by push_cast; rfl
    rw [hcast]
    exact val5_int_mul_gtNeg (2 * r) (by omega) _ _ hsub_val
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hsum_split :
      ∑ j ∈ Finset.range (k + 1), term j =
        term 1 + (term 0 + ∑ i ∈ Finset.range m, term (i + 2)) := by
    rw [hm_eq, Finset.sum_range_succ', Finset.sum_range_succ']
    ring
  let rest : ℚ := term 0 + ∑ i ∈ Finset.range m, term (i + 2)
  have hrest : -((2 * r : ℕ) : ℤ) < padicValRat 5 rest := by
    dsimp [rest]
    apply val5_add_gtNeg (2 * r) (by omega) _ _ hj0
    apply val5_sum_range_gtNeg (2 * r) (by omega)
    intro i hi
    exact hj_ge2 (i + 2) (by omega) (by omega)
  have hback : padicValRat 5 (∑ j ∈ Finset.range (k + 1), term j) = -((2 * r : ℕ) : ℤ) := by
    rw [hsum_split]
    have ht1_ne : term 1 ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hj1; omega
    by_cases hrz : rest = 0
    · change padicValRat 5 (term 1 + rest) = -((2 * r : ℕ) : ℤ)
      rw [hrz, add_zero]; exact hj1
    · have hsum_ne : term 1 + rest ≠ 0 := by
        intro h0
        have : padicValRat 5 rest = padicValRat 5 (term 1) := by
          have hneg : rest = -term 1 := eq_neg_of_add_eq_zero_right h0
          rw [hneg, padicValRat.neg]
        omega
      change padicValRat 5 (term 1 + rest) = -((2 * r : ℕ) : ℤ)
      rw [padicValRat.add_eq_of_lt hsum_ne ht1_ne hrz (by omega)]
      exact hj1
  have hback_ne : (∑ j ∈ Finset.range (k + 1), term j) ≠ 0 := by
    intro h0; rw [h0, padicValRat.zero] at hback; omega
  have h16_15_val : padicValRat 5 ((16 / 15 : ℚ) ^ k) = -(k : ℤ) := by
    rw [padicValRat.pow, show (16 / 15 : ℚ) = ((16 : ℕ) : ℚ) / ((15 : ℕ) : ℚ) by norm_num,
      padicValRat.div (by norm_num) (by norm_num), padicValRat.of_nat, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by norm_num : ¬5 ∣ (16 : ℕ)),
      show multiplicity 5 (15 : ℕ) = 1 from
        multiplicity_eq_of_dvd_of_not_dvd (by norm_num : 5 ^ 1 ∣ (15 : ℕ))
          (by norm_num : ¬5 ^ (1 + 1) ∣ (15 : ℕ))]
    omega
  unfold teleStarShadowRat
  change padicValRat 5 ((16 / 15 : ℚ) ^ k * ∑ j ∈ Finset.range (k + 1), term j) =
    -((2 * r + k : ℕ) : ℤ)
  rw [padicValRat.mul (by positivity) hback_ne, h16_15_val, hback]
  omega

/-- Even-`k` cylinder-boundary crossing theorem on `A_*(n)`: for every even `k ≤ N` (including
`k = 0`), `teleStarShadowRat N k` lies strictly below the integer `16^(N + 1)`. -/
theorem teleStarShadow_lt_pow_of_even (N k : ℕ) (hkN : k ≤ N) (heven : Even k) :
    (teleStarShadowRat N k : ℝ) < (16 : ℝ) ^ (N + 1) := by
  have hid : (teleStarShadowRat N k : ℝ) =
      (16 : ℝ) ^ (N + 1) -
        (16 / 15 : ℝ) ^ k * (-1 : ℝ) ^ k *
          ∫ x in (0 : ℝ)..1, x ^ (8 * (N - k) + 8) * (1 - x ^ 8) ^ k := by
    unfold teleStarShadowRat
    simp_rw [teleStarPartialSumRat_eq]
    push_cast
    have hpow_sum :
        (16 / 15 : ℝ) ^ k *
          (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
            (16 : ℝ) ^ (N - j + 1)) = (16 : ℝ) ^ (N + 1) := by
      have hs :
          (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
            (16 : ℝ) ^ (N - j + 1)) =
          (16 : ℝ) ^ (N - k + 1) *
            (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
              (16 : ℝ) ^ (k - j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show N - j + 1 = (N - k + 1) + (k - j) by omega, pow_add]
        ring
      rw [hs, alternating_binomial_pow 16 k, show (16 : ℝ) - 1 = 15 by norm_num, div_pow]
      have h15ne : (15 : ℝ) ^ k ≠ 0 := by positivity
      calc
        (16 : ℝ) ^ k / 15 ^ k * ((16 : ℝ) ^ (N - k + 1) * 15 ^ k) =
            ((16 : ℝ) ^ k * (16 : ℝ) ^ (N - k + 1)) * (15 ^ k / 15 ^ k) := by ring
        _ = (16 : ℝ) ^ (N + 1) := by
          rw [div_self h15ne, mul_one, ← pow_add, show k + (N - k + 1) = N + 1 by omega]
    have hpole_int (m : ℕ) :
        (1 : ℝ) / (8 * (m : ℝ) + 9) = ∫ x in (0 : ℝ)..1, x ^ (8 * m + 8) := by
      rw [integral_pow, one_pow, zero_pow (by omega : 8 * m + 8 + 1 ≠ 0), sub_zero]
      push_cast
      congr 1
      ring
    have hsub' :
        (∑ x ∈ Finset.range (k + 1), (-1 : ℝ) ^ x * (Nat.choose k x : ℝ) *
          ((16 : ℝ) ^ (N - x + 1) - 1 / (8 * ((N - x : ℕ) : ℝ) + 9))) =
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
          (16 : ℝ) ^ (N - j + 1)) -
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
          ∫ x in (0 : ℝ)..1, x ^ (8 * (N - j) + 8)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← hpole_int (N - j)]
      ring
    rw [hsub', mul_sub, hpow_sum, mul_assoc]
    congr 1
    congr 1
    have hpull_star :
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
          ∫ x in (0 : ℝ)..1, x ^ (8 * (N - j) + 8)) =
        ∫ x in (0 : ℝ)..1,
          ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
            x ^ (8 * (N - j) + 8) := by
      simp_rw [← intervalIntegral.integral_const_mul]
      exact (intervalIntegral.integral_finsetSum
        (fun j _ => ((continuous_pow (8 * (N - j) + 8)).const_mul _).intervalIntegrable 0 1)).symm
    rw [hpull_star, ← intervalIntegral.integral_const_mul ((-1 : ℝ) ^ k)]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    have hpt :
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
          x ^ (8 * (N - j) + 8)) =
        x ^ (8 * (N - k) + 8) *
          (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
            (x ^ 8) ^ (k - j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show 8 * (N - j) + 8 = (8 * (N - k) + 8) + 8 * (k - j) by omega, pow_add, pow_mul]
      ring
    rw [hpt, alternating_binomial_pow (x ^ 8) k]
    have hsign : (x ^ 8 - 1) ^ k = (-1 : ℝ) ^ k * (1 - x ^ 8) ^ k := by
      rw [← mul_pow]; congr 1; ring
    rw [hsign]
    ring
  rw [hid, heven.neg_one_pow, mul_one]
  suffices hpos : 0 < ∫ x in (0 : ℝ)..1, x ^ (8 * (N - k) + 8) * (1 - x ^ 8) ^ k by
    have hmul :
        0 < (16 / 15 : ℝ) ^ k * ∫ x in (0 : ℝ)..1, x ^ (8 * (N - k) + 8) * (1 - x ^ 8) ^ k :=
      mul_pos (by positivity) hpos
    linarith
  apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
  · exact ((continuous_pow (8 * (N - k) + 8)).mul
      ((continuous_const.sub (continuous_pow 8)).pow k)).continuousOn
  · intro x hx
    have h8 : x ^ 8 ≤ 1 := pow_le_one₀ hx.1.le hx.2
    exact mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg (by linarith) _)
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have h8 : (1 / 2 : ℝ) ^ 8 < 1 := by norm_num
    exact mul_pos (pow_pos (by norm_num) _) (pow_pos (by linarith) _)

/-! ## Part 5: Cauchy–Schwarz occupied-cell lower bound from strict collision count -/

/-- Number of strictly ordered colliding index pairs `i < j` of `f : Fin L → α`. -/
@[expose] def strictCollisionCount {α : Type*} [DecidableEq α] (L : ℕ) (f : Fin L → α) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin L × Fin L => p.1 < p.2 ∧ f p.1 = f p.2)).card

/-- Cauchy–Schwarz occupied-cell lower bound: for any sequence `f : Fin L → α` over `L` positions,
`L ^ 2 ≤ (image f).card * (L + 2 * strictCollisionCount L f)`. -/
theorem sq_le_card_image_mul_add_two_mul_strictCollisionCount {α : Type*} [DecidableEq α]
    (L : ℕ) (f : Fin L → α) :
    L ^ 2 ≤ (Finset.univ.image f).card * (L + 2 * strictCollisionCount L f) := by
  let S := Finset.univ.image f
  let mult : α → ℕ := fun c => (Finset.univ.filter (fun i : Fin L => f i = c)).card
  have hsum_L : ∑ c ∈ S, mult c = L := by
    dsimp [S, mult]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_eq_sum_card_image f Finset.univ).symm
  have hcs : (∑ c ∈ S, mult c) ^ 2 ≤ S.card * ∑ c ∈ S, (mult c) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hsum_L] at hcs
  suffices hsq : ∑ c ∈ S, (mult c) ^ 2 = L + 2 * strictCollisionCount L f by
    rw [← hsq]
    exact hcs
  have hpair : ∑ c ∈ S, (mult c) ^ 2 =
      ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin L × Fin L => f p.1 = f p.2)).card := by
    have hfib (c : α) : (mult c) ^ 2 =
        ((Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin L × Fin L => f p.1 = c ∧ f p.2 = c)).card := by
      dsimp [mult]
      rw [sq, ← Finset.card_product]
      congr 1
      ext ⟨i, j⟩
      simp [Finset.mem_product]
    simp_rw [hfib]
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨i, j⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, _, h1, h2⟩; exact h1.trans h2.symm
      · intro heq
        exact ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i), rfl, heq.symm⟩
    · intro c _ d _ hcd
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ hc hd
      simp only [Finset.mem_filter] at hc hd
      exact hcd (hc.2.1.symm.trans hd.2.1)
  rw [hpair]
  let EqPairs := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin L × Fin L => f p.1 = f p.2)
  let Diag := EqPairs.filter (fun p : Fin L × Fin L => p.1 = p.2)
  let Off := EqPairs.filter (fun p : Fin L × Fin L => p.1 ≠ p.2)
  have hsplit1 : EqPairs.card = Diag.card + Off.card := by
    have hunion : EqPairs = Diag ∪ Off := by
      ext ⟨i, j⟩
      simp only [Diag, Off, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        by_cases hij : i = j
        · exact Or.inl ⟨h, hij⟩
        · exact Or.inr ⟨h, hij⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj_do : Disjoint Diag Off := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      simp only [Diag, Off, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    rw [hunion, Finset.card_union_of_disjoint hdisj_do]
  have hdiag : Diag.card = L := by
    have himg : Diag = Finset.univ.image (fun i : Fin L => (i, i)) := by
      ext ⟨i, j⟩
      simp only [Diag, EqPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, Finset.mem_image]
      constructor
      · rintro ⟨_, rfl⟩; exact ⟨i, rfl⟩
      · rintro ⟨k, hk⟩; cases hk; exact ⟨rfl, rfl⟩
    rw [himg, Finset.card_image_of_injective _ (fun i j h => Prod.mk.inj h |>.1),
      Finset.card_univ, Fintype.card_fin]
  let LtPairs := (Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin L × Fin L => p.1 < p.2 ∧ f p.1 = f p.2)
  let GtPairs := (Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin L × Fin L => p.2 < p.1 ∧ f p.1 = f p.2)
  have hoff_union : Off = LtPairs ∪ GtPairs := by
    ext ⟨i, j⟩
    simp only [Off, EqPairs, LtPairs, GtPairs, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨heq, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hlt, heq⟩
      · exact Or.inr ⟨hgt, heq⟩
    · rintro (⟨hlt, heq⟩ | ⟨hgt, heq⟩)
      · exact ⟨heq, ne_of_lt hlt⟩
      · exact ⟨heq, ne_of_gt hgt⟩
  have hdisj : Disjoint LtPairs GtPairs := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [LtPairs, GtPairs, Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2.1 h2.2.1
  have hbij : GtPairs.card = LtPairs.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨i, j⟩ h
      simp only [GtPairs, LtPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at h ⊢
      exact ⟨h.1, h.2.symm⟩
    · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h
      cases h; rfl
    · intro ⟨i, j⟩ h
      refine ⟨(j, i), ?_, rfl⟩
      simp only [GtPairs, LtPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at h ⊢
      exact ⟨h.1, h.2.symm⟩
  rw [hsplit1, hdiag, hoff_union, Finset.card_union_of_disjoint hdisj, hbij]
  unfold strictCollisionCount
  dsimp [LtPairs]
  omega

/-! ## Part 6: Boundary-thickened circle-arc shadow transfer and shifted-grid count bound -/

/-- The `b`-thickened neighborhood of `[u, v)` on `ℝ / ℤ`, represented by an integer lift `k`. -/
@[expose] def circleThickenedIco (u v b y : ℝ) : Prop :=
  ∃ k : ℤ, u - b ≤ y + (k : ℝ) ∧ y + (k : ℝ) < v + b

/-- Real-to-shadow boundary thickening: if `Int.fract x ∈ Set.Ico u v` and `|x - y| ≤ b`,
then `Int.fract y` lies in `circleThickenedIco u v b`. -/
theorem fract_mem_circleThickenedIco_of_abs_sub_le (x y u v b : ℝ)
    (hx : Int.fract x ∈ Set.Ico u v) (hxy : |x - y| ≤ b) :
    circleThickenedIco u v b (Int.fract y) := by
  have hbounds := abs_le.mp hxy
  have hfx := Int.floor_add_fract x
  have hfy := Int.floor_add_fract y
  refine ⟨⌊y⌋ - ⌊x⌋, ?_, ?_⟩
  · push_cast
    linarith [hx.1, hbounds.2]
  · push_cast
    linarith [hx.2, hbounds.1]

/-- Exact shifted-grid count bound for a `b`-thickened interval on `ℝ / ℤ` (including wrap-around
across `0 / 1`): when `(v - u) + 2 * b ≤ 1`, the number of `m`-point shifted grid points in
`circleThickenedIco u v b` equals `shiftedGridIcoCount m (x - (u - b)) 0 ((v - u) + 2 * b)` and is
strictly less than `m * ((v - u) + 2 * b) + 1`. -/
theorem shiftedGrid_circleThickenedIco_count_lt (m : ℕ) (x u v b : ℝ)
    [DecidablePred (circleThickenedIco u v b)]
    (huv : u ≤ v) (hb : 0 ≤ b) (hlen : (v - u) + 2 * b ≤ 1) :
    ((((Finset.range m).filter
        (fun j : ℕ => circleThickenedIco u v b (Int.fract (x + (j : ℝ) / m)))).card : ℝ)) <
      (m : ℝ) * ((v - u) + 2 * b) + 1 := by
  let α : ℝ := (v - u) + 2 * b
  have hα0 : 0 ≤ α := by dsimp [α]; linarith
  have heq_card :
      ((Finset.range m).filter
        (fun j : ℕ => circleThickenedIco u v b (Int.fract (x + (j : ℝ) / m)))).card =
      shiftedGridIcoCount m (x - (u - b)) 0 α := by
    unfold shiftedGridIcoCount
    congr 1
    ext j
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    let z : ℝ := x + (j : ℝ) / m
    have hfr_shift :
        Int.fract (Int.fract z - (u - b)) = Int.fract ((x - (u - b)) + (j : ℝ) / m) := by
      rw [sub_eq_add_neg (Int.fract z), Int.fract_fract_add,
        show z + -(u - b) = (x - (u - b)) + (j : ℝ) / m by dsimp [z]; ring]
    constructor
    · rintro ⟨k, hlo, hhi⟩
      rw [← hfr_shift]
      have hw0 : 0 ≤ (Int.fract z - (u - b)) + (k : ℝ) := by linarith
      have hw1 : (Int.fract z - (u - b)) + (k : ℝ) < α := by dsimp [α]; linarith
      have hfr_eq : Int.fract (Int.fract z - (u - b)) = (Int.fract z - (u - b)) + (k : ℝ) := by
        rw [← Int.fract_add_intCast (Int.fract z - (u - b)) k]
        exact Int.fract_eq_self.mpr ⟨hw0, lt_of_lt_of_le hw1 hlen⟩
      rw [hfr_eq]
      exact ⟨hw0, hw1⟩
    · intro hmem
      rw [← hfr_shift] at hmem
      let w : ℝ := Int.fract z - (u - b)
      have hfw := Int.floor_add_fract w
      refine ⟨-⌊w⌋, ?_, ?_⟩
      · push_cast; dsimp [w] at hfw; linarith [hmem.1]
      · push_cast; dsimp [w, α] at hfw hmem; linarith [hmem.2]
  rw [heq_card]
  have hdisc := (abs_lt.mp (shiftedGridIcoCount_discrepancy_lt_one m (x - (u - b)) 0 α
    le_rfl hα0 hlen)).2
  dsimp [α] at hdisc
  linarith

end PiDisjunctivity
