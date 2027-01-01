/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

import PiDisjunctivity

/-! Audit definitions, foundations, orbit criteria, and BBP analytic lemmas after `lake build`. -/

-- Compare the named π statements directly with the reviewed quantified problem and orbit.
example : PiDisjunctivity.PiHexadecimalDisjunctivity ↔
    ∀ (k : ℕ) (s : Fin k → Fin 16), ∃ n : ℕ, ∀ i : Fin k,
      Nat.floor ((16 : ℝ) ^ (n + i.val + 1) * Real.pi) % 16 = (s i).val :=
  Iff.rfl

example : PiDisjunctivity.PiHexadecimalOrbitClosure ↔
    closure (Set.range (fun n : ℕ => Int.fract ((16 : ℝ) ^ n * Real.pi))) =
      Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

-- This is the reviewed statement, including its full quantification and digit order.
example (k : ℕ) (s : Fin k → Fin 16) :
    PiDisjunctivity.blockValue k s =
      ∑ i : Fin k, (s i).val * 16 ^ (k - 1 - i.val) :=
  PiDisjunctivity.blockValue_eq_sum k s

-- The range statements retain the length, including zero and leading-zero words.
example (k : ℕ) (s : Fin k → Fin 16) :
    PiDisjunctivity.blockValue k s < 16 ^ k :=
  PiDisjunctivity.blockValue_lt k s

example (k m : ℕ) (hm : m < 16 ^ k) :
    ∃ s : Fin k → Fin 16, PiDisjunctivity.blockValue k s = m :=
  PiDisjunctivity.exists_blockValue_eq k m hm

-- Arbitrary-base bounds need no sign hypothesis; reconstruction and error retain it.
example (b : ℕ) (hb : 2 ≤ b) (x : ℝ) (n : ℕ) :
    PiDisjunctivity.baseDigit b x n < b :=
  PiDisjunctivity.baseDigit_lt b hb x n

example (b : ℕ) (hb : 2 ≤ b) (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    Nat.floor ((b : ℝ) ^ (n + 1) * x) =
      b * Nat.floor ((b : ℝ) ^ n * x) + PiDisjunctivity.baseDigit b x n :=
  PiDisjunctivity.floor_pow_succ b hb x hx n

example (b : ℕ) (hb : 2 ≤ b) (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    Nat.floor ((b : ℝ) ^ k * x) =
      b ^ k * Nat.floor x +
        ∑ i : Fin k, PiDisjunctivity.baseDigit b x i.val * b ^ (k - 1 - i.val) :=
  PiDisjunctivity.floor_pow_eq_digits b hb x hx k

example (b : ℕ) (hb : 2 ≤ b) (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    let t : ℝ := (Nat.floor ((b : ℝ) ^ k * x) : ℝ) / (b : ℝ) ^ k
    0 ≤ x - t ∧ x - t < 1 / (b : ℝ) ^ k :=
  PiDisjunctivity.truncation_error b hb x hx k

-- Fixed-length uniqueness and shifting support both directions of the correspondence.
example (k : ℕ) : Function.Injective (PiDisjunctivity.blockValue k) :=
  PiDisjunctivity.blockValue_injective k

example (x : ℝ) (hx : 0 ≤ x) (n i : ℕ) :
    PiDisjunctivity.baseDigit 16 (Int.fract ((16 : ℝ) ^ n * x)) i =
      PiDisjunctivity.baseDigit 16 x (n + i) :=
  PiDisjunctivity.baseDigit_fract_pow x hx n i

example (x : ℝ) (hx : 0 ≤ x) (n k : ℕ) (s : Fin k → Fin 16) :
    (∀ i : Fin k, PiDisjunctivity.baseDigit 16 x (n + i.val) = (s i).val) ↔
      Int.fract ((16 : ℝ) ^ n * x) ∈
        Set.Ico ((PiDisjunctivity.blockValue k s : ℝ) / (16 : ℝ) ^ k)
          (((PiDisjunctivity.blockValue k s : ℝ) + 1) / (16 : ℝ) ^ k) :=
  PiDisjunctivity.block_iff_mem_interval x hx n k s

-- The orbit equivalence covers every nonnegative real; its π instance asserts only equivalence.
example (x : ℝ) (hx : 0 ≤ x) :
    PiDisjunctivity.IsDisjunctive 16 x ↔
      closure (PiDisjunctivity.hexadecimalOrbit x) = Set.Icc (0 : ℝ) 1 :=
  PiDisjunctivity.isDisjunctive_iff_orbitClosure x hx

example : PiDisjunctivity.PiHexadecimalDisjunctivity ↔ PiDisjunctivity.PiHexadecimalOrbitClosure :=
  PiDisjunctivity.piHexadecimalDisjunctivity_iff_orbitClosure

-- The final review makes the trailing-zero convention explicit at every later position.
example (b : ℕ) (hb : 2 ≤ b) (m k n : ℕ) :
    PiDisjunctivity.baseDigit b ((m : ℝ) / (b : ℝ) ^ k) (k + n) = 0 :=
  PiDisjunctivity.baseDigit_div_pow_eq_zero b hb m k n

-- Infinite reconstruction and arbitrarily late occurrence retain their complete hypotheses.
example (b : ℕ) (hb : 2 ≤ b) (x : ℝ) (hx : 0 ≤ x) :
    HasSum (fun n => (PiDisjunctivity.baseDigit b x n : ℝ) / (b : ℝ) ^ (n + 1))
      (Int.fract x) :=
  PiDisjunctivity.hasSum_baseDigit b hb x hx

example (b : ℕ) (hb : 2 ≤ b) (x : ℝ) (h : PiDisjunctivity.IsDisjunctive b x)
    (k : ℕ) (s : Fin k → Fin b) (N : ℕ) :
    ∃ n, N ≤ n ∧ ∀ i : Fin k, PiDisjunctivity.baseDigit b x (n + i.val) = (s i).val :=
  PiDisjunctivity.isDisjunctive_occurs_ge b hb x h k s N

-- The pilot exposes interval hitting as a hypothesis, including all lengths and cell values.
example (x : ℝ) (hx : 0 ≤ x) :
    PiDisjunctivity.IsDisjunctive 16 x ↔
      ∀ (k m : ℕ), m < 16 ^ k → ∃ n : ℕ,
        Int.fract ((16 : ℝ) ^ n * x) ∈
          Set.Ico ((m : ℝ) / (16 : ℝ) ^ k) (((m : ℝ) + 1) / (16 : ℝ) ^ k) :=
  PiDisjunctivity.isDisjunctive_iff_hitsHexadecimalIntervals x hx

example
    (h : ∀ (k m : ℕ), m < 16 ^ k → ∃ n : ℕ,
      Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
        Set.Ico ((m : ℝ) / (16 : ℝ) ^ k) (((m : ℝ) + 1) / (16 : ℝ) ^ k)) :
    PiDisjunctivity.PiHexadecimalDisjunctivity :=
  PiDisjunctivity.piHexadecimalDisjunctivity_of_hitsHexadecimalIntervals h

-- Transfer needs both vanishing errors and late visits, but no global range hypothesis.
example (u r : ℕ → ℝ) (hr : Filter.Tendsto r Filter.atTop (nhds 0))
    (hu : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, u n ∈ Set.Ioo a b) :
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∃ n : ℕ, Int.fract (u n + r n) ∈ Set.Ioo a b :=
  PiDisjunctivity.hitsOpenIntervals_fract_add_of_tendsto_zero u r hr hu

-- Open-interval visits imply cell visits independently of transfer, BBP, or a range premise.
example (t : ℕ → ℝ)
    (ht : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∃ n : ℕ, t n ∈ Set.Ioo a b) :
    ∀ k m : ℕ, m < 16 ^ k → ∃ n : ℕ,
      t n ∈ Set.Ico ((m : ℝ) / (16 : ℝ) ^ k)
        (((m : ℝ) + 1) / (16 : ℝ) ^ k) :=
  PiDisjunctivity.hitsHexadecimalIntervals_of_hitsOpenIntervals t ht

-- The BBP coefficient uses real division, the four reviewed signs, and zero-based indexing.
example (j : ℕ) : PiDisjunctivity.bbpCoeff j =
    4 / (8 * (j : ℝ) + 1) - 2 / (8 * (j : ℝ) + 4)
      - 1 / (8 * (j : ℝ) + 5) - 1 / (8 * (j : ℝ) + 6) := rfl

example : PiDisjunctivity.bbpCoeff 0 = (47 : ℝ) / 15 := by
  norm_num [PiDisjunctivity.bbpCoeff]

-- This is unconditional and includes j = 0; it makes no infinite-sum or π assertion.
example (j : ℕ) :
    (∫ x in (0 : ℝ)..1,
      (x ^ 8 / 16) ^ j * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5)) =
      PiDisjunctivity.bbpCoeff j / (16 : ℝ) ^ j :=
  PiDisjunctivity.integral_bbpTerm j

-- Pointwise summation and domination retain the closed interval and every natural index.
example (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ => (x ^ 8 / 16) ^ j * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5))
      ((4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (1 - x ^ 8 / 16)) :=
  PiDisjunctivity.hasSum_bbpTerm x hx

example (j : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖(x ^ 8 / 16) ^ j * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5)‖ ≤
      8 * (1 / (16 : ℝ)) ^ j :=
  PiDisjunctivity.norm_bbpTerm_le j x hx

-- At zero the zero-index term is 4; at one the polynomial factor vanishes.
example : HasSum (fun j : ℕ => (0 : ℝ) ^ j * 4) 4 := by
  simpa using PiDisjunctivity.hasSum_bbpTerm 0 (by norm_num)

example : HasSum (fun j : ℕ => (1 / (16 : ℝ)) ^ j * 0) 0 := by
  convert PiDisjunctivity.hasSum_bbpTerm 1 (by norm_num) using 1 <;> norm_num

example (j : ℕ) : ‖(0 : ℝ) ^ j * 4‖ ≤ 8 * (1 / (16 : ℝ)) ^ j := by
  simpa using PiDisjunctivity.norm_bbpTerm_le j 0 (by norm_num)

example (j : ℕ) : ‖(1 / (16 : ℝ)) ^ j * 0‖ ≤ 8 * (1 / (16 : ℝ)) ^ j := by
  convert PiDisjunctivity.norm_bbpTerm_le j 1 (by norm_num) using 1
  norm_num

example (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖4 - 2 * x ^ 3 - x ^ 4 - x ^ 5‖ ≤ 8 := by
  simpa using PiDisjunctivity.norm_bbpTerm_le 0 x hx

-- The coefficient series converges to the unevaluated integral without analytic hypotheses.
example :
    HasSum (fun j : ℕ => PiDisjunctivity.bbpCoeff j / (16 : ℝ) ^ j)
      (∫ x in (0 : ℝ)..1,
        (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (1 - x ^ 8 / 16)) :=
  PiDisjunctivity.hasSum_bbpCoeff_integral

-- Rational algebra and the ordinary derivative retain the entire closed unit interval.
example (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (1 - x ^ 8 / 16) =
      (-4 * x) / (2 - x ^ 2) - 4 * (x - 2) / (x ^ 2 - 2 * x + 2) :=
  PiDisjunctivity.bbpKernel_eq_partialFractions x hx

example (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ =>
      2 * Real.log (2 - y ^ 2) - 2 * Real.log (y ^ 2 - 2 * y + 2)
        + 4 * Real.arctan (y - 1))
      ((4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (1 - x ^ 8 / 16)) x :=
  PiDisjunctivity.hasDerivAt_bbpPrimitive x hx

-- Integral evaluation and the complete BBP series have no unproved analytic hypotheses.
example :
    (∫ x in (0 : ℝ)..1,
      (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (1 - x ^ 8 / 16)) = Real.pi :=
  PiDisjunctivity.integral_bbpKernel

example : HasSum (fun j : ℕ => PiDisjunctivity.bbpCoeff j / (16 : ℝ) ^ j) Real.pi :=
  PiDisjunctivity.hasSum_bbpCoeff

/--
info: 'PiDisjunctivity.blockValue_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.blockValue_eq_sum

/--
info: 'PiDisjunctivity.blockValue_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.blockValue_lt

/--
info: 'PiDisjunctivity.exists_blockValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.exists_blockValue_eq

/--
info: 'PiDisjunctivity.baseDigit_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.baseDigit_lt

/--
info: 'PiDisjunctivity.floor_pow_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.floor_pow_succ

/--
info: 'PiDisjunctivity.floor_pow_eq_digits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.floor_pow_eq_digits

/--
info: 'PiDisjunctivity.truncation_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.truncation_error

/--
info: 'PiDisjunctivity.blockValue_injective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.blockValue_injective

/--
info: 'PiDisjunctivity.baseDigit_fract_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.baseDigit_fract_pow

/--
info: 'PiDisjunctivity.block_iff_mem_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.block_iff_mem_interval

/--
info: 'PiDisjunctivity.isDisjunctive_iff_orbitClosure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.isDisjunctive_iff_orbitClosure

/--
info: 'PiDisjunctivity.piHexadecimalDisjunctivity_iff_orbitClosure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.piHexadecimalDisjunctivity_iff_orbitClosure

/--
info: 'PiDisjunctivity.baseDigit_div_pow_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.baseDigit_div_pow_eq_zero

/--
info: 'PiDisjunctivity.hasSum_baseDigit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.hasSum_baseDigit

/--
info: 'PiDisjunctivity.isDisjunctive_occurs_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.isDisjunctive_occurs_ge

/--
info: 'PiDisjunctivity.isDisjunctive_iff_hitsHexadecimalIntervals' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.isDisjunctive_iff_hitsHexadecimalIntervals

/--
info: 'PiDisjunctivity.piHexadecimalDisjunctivity_of_hitsHexadecimalIntervals' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.piHexadecimalDisjunctivity_of_hitsHexadecimalIntervals

/--
info: 'PiDisjunctivity.hitsOpenIntervals_fract_add_of_tendsto_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.hitsOpenIntervals_fract_add_of_tendsto_zero

/--
info: 'PiDisjunctivity.hitsHexadecimalIntervals_of_hitsOpenIntervals' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.hitsHexadecimalIntervals_of_hitsOpenIntervals

/--
info: 'PiDisjunctivity.integral_bbpTerm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.integral_bbpTerm

/--
info: 'PiDisjunctivity.hasSum_bbpTerm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.hasSum_bbpTerm

/--
info: 'PiDisjunctivity.norm_bbpTerm_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.norm_bbpTerm_le

/--
info: 'PiDisjunctivity.hasSum_bbpCoeff_integral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.hasSum_bbpCoeff_integral

/--
info: 'PiDisjunctivity.bbpKernel_eq_partialFractions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpKernel_eq_partialFractions

/--
info: 'PiDisjunctivity.hasDerivAt_bbpPrimitive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.hasDerivAt_bbpPrimitive

/--
info: 'PiDisjunctivity.integral_bbpKernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.integral_bbpKernel

/--
info: 'PiDisjunctivity.hasSum_bbpCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.hasSum_bbpCoeff

-- B2 definitions and convergent split retain the inclusive prefix and tail offset.
example (n : ℕ) : PiDisjunctivity.bbpPartialSum n =
    ∑ j ∈ Finset.range (n + 1), (16 : ℝ) ^ (n - j) * PiDisjunctivity.bbpCoeff j := rfl

example (n : ℕ) : PiDisjunctivity.bbpTail n =
    ∑' r : ℕ, PiDisjunctivity.bbpCoeff (n + r + 1) / (16 : ℝ) ^ (r + 1) := rfl

example : PiDisjunctivity.bbpRecurrence 0 = 0 := rfl

example (n : ℕ) : PiDisjunctivity.bbpRecurrence (n + 1) =
    Int.fract (16 * PiDisjunctivity.bbpRecurrence n + PiDisjunctivity.bbpCoeff n) := rfl

example (n : ℕ) :
    HasSum (fun r : ℕ => PiDisjunctivity.bbpCoeff (n + r + 1) / (16 : ℝ) ^ (r + 1))
      ((16 : ℝ) ^ n * Real.pi -
        ∑ j ∈ Finset.range (n + 1), (16 : ℝ) ^ (n - j) * PiDisjunctivity.bbpCoeff j) :=
  PiDisjunctivity.hasSum_bbpTail_sub n

example (n : ℕ) :
    HasSum (fun r : ℕ => PiDisjunctivity.bbpCoeff (n + r + 1) / (16 : ℝ) ^ (r + 1))
      (PiDisjunctivity.bbpTail n) :=
  PiDisjunctivity.hasSum_bbpTail n

example (n : ℕ) :
    (16 : ℝ) ^ n * Real.pi = PiDisjunctivity.bbpPartialSum n + PiDisjunctivity.bbpTail n :=
  PiDisjunctivity.pow_mul_pi_eq_bbpPartialSum_add_bbpTail n

example : HasSum (fun r : ℕ => PiDisjunctivity.bbpCoeff (r + 1) / (16 : ℝ) ^ (r + 1))
    (Real.pi - PiDisjunctivity.bbpCoeff 0) := by
  simpa only [Nat.zero_add, pow_zero, one_mul, Finset.sum_range_one, Nat.sub_self] using
    PiDisjunctivity.hasSum_bbpTail_sub 0

example : Real.pi = PiDisjunctivity.bbpCoeff 0 + PiDisjunctivity.bbpTail 0 := by
  simpa only [PiDisjunctivity.bbpPartialSum, Nat.zero_add, pow_zero, one_mul,
    Finset.sum_range_one, Nat.sub_self] using
    PiDisjunctivity.pow_mul_pi_eq_bbpPartialSum_add_bbpTail 0

/--
info: 'PiDisjunctivity.hasSum_bbpTail_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.hasSum_bbpTail_sub

/--
info: 'PiDisjunctivity.hasSum_bbpTail' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.hasSum_bbpTail

/--
info: 'PiDisjunctivity.pow_mul_pi_eq_bbpPartialSum_add_bbpTail' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.pow_mul_pi_eq_bbpPartialSum_add_bbpTail

-- B2 recurrence and exact orbit identity have no convergence or visitation premises.
example (n : ℕ) : 0 ≤ PiDisjunctivity.bbpRecurrence n ∧ PiDisjunctivity.bbpRecurrence n < 1 :=
  PiDisjunctivity.bbpRecurrence_mem_Ico n

example (n : ℕ) :
    PiDisjunctivity.bbpRecurrence (n + 1) = Int.fract (PiDisjunctivity.bbpPartialSum n) :=
  PiDisjunctivity.bbpRecurrence_succ_eq_fract_bbpPartialSum n

example (n : ℕ) : Int.fract ((16 : ℝ) ^ n * Real.pi) =
    Int.fract (PiDisjunctivity.bbpRecurrence (n + 1) + PiDisjunctivity.bbpTail n) :=
  PiDisjunctivity.fract_pow_mul_pi_eq_bbpRecurrence_add_bbpTail n

example : PiDisjunctivity.bbpRecurrence 1 = Int.fract (PiDisjunctivity.bbpCoeff 0) := by
  simpa only [PiDisjunctivity.bbpPartialSum, Nat.zero_add, Finset.sum_range_one, Nat.sub_self,
    pow_zero, one_mul] using
    PiDisjunctivity.bbpRecurrence_succ_eq_fract_bbpPartialSum 0

example : Int.fract Real.pi =
    Int.fract (PiDisjunctivity.bbpRecurrence 1 + PiDisjunctivity.bbpTail 0) := by
  simpa only [pow_zero, one_mul] using
    PiDisjunctivity.fract_pow_mul_pi_eq_bbpRecurrence_add_bbpTail 0

example : Int.fract (16 * Real.pi) =
    Int.fract (PiDisjunctivity.bbpRecurrence 2 + PiDisjunctivity.bbpTail 1) := by
  simpa only [pow_one] using
    PiDisjunctivity.fract_pow_mul_pi_eq_bbpRecurrence_add_bbpTail 1

-- Definition-level arithmetic checks the first update and the two-term prefix.
example : PiDisjunctivity.bbpRecurrence 1 = (2 : ℝ) / 15 := by
  norm_num [PiDisjunctivity.bbpRecurrence, PiDisjunctivity.bbpCoeff, Int.fract]

example : PiDisjunctivity.bbpPartialSum 1 =
    16 * PiDisjunctivity.bbpCoeff 0 + PiDisjunctivity.bbpCoeff 1 := by
  norm_num [PiDisjunctivity.bbpPartialSum, Finset.sum_range_succ]

/--
info: 'PiDisjunctivity.bbpRecurrence_mem_Ico' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpRecurrence_mem_Ico

/--
info: 'PiDisjunctivity.bbpRecurrence_succ_eq_fract_bbpPartialSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpRecurrence_succ_eq_fract_bbpPartialSum

/--
info: 'PiDisjunctivity.fract_pow_mul_pi_eq_bbpRecurrence_add_bbpTail' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.fract_pow_mul_pi_eq_bbpRecurrence_add_bbpTail


-- B3 coefficient and tail bounds are unconditional and include the first indices.
example (j : ℕ) : |PiDisjunctivity.bbpCoeff j| ≤ 8 / (8 * (j : ℝ) + 1) :=
  PiDisjunctivity.abs_bbpCoeff_le j

example (n : ℕ) : |PiDisjunctivity.bbpTail n| ≤ 8 / (15 * (8 * (n : ℝ) + 9)) :=
  PiDisjunctivity.abs_bbpTail_le n

example : |PiDisjunctivity.bbpCoeff 0| ≤ (8 : ℝ) := by
  simpa only [Nat.cast_zero, mul_zero, zero_add, div_one] using
    PiDisjunctivity.abs_bbpCoeff_le 0

example : |PiDisjunctivity.bbpCoeff 1| ≤ (8 : ℝ) / 9 := by
  convert PiDisjunctivity.abs_bbpCoeff_le 1 using 1
  norm_num

example : |PiDisjunctivity.bbpTail 0| ≤ (8 : ℝ) / 135 := by
  convert PiDisjunctivity.abs_bbpTail_le 0 using 1
  norm_num

example : |PiDisjunctivity.bbpTail 1| ≤ (8 : ℝ) / 255 := by
  convert PiDisjunctivity.abs_bbpTail_le 1 using 1
  norm_num

/--
info: 'PiDisjunctivity.abs_bbpCoeff_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.abs_bbpCoeff_le

/--
info: 'PiDisjunctivity.abs_bbpTail_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.abs_bbpTail_le


example : Filter.Tendsto PiDisjunctivity.bbpTail Filter.atTop (nhds 0) :=
  PiDisjunctivity.tendsto_bbpTail

-- B1/B2/B3 agree on the zero-index error, stated without project-defined symbols.
example : |Real.pi - 47 / 15| ≤ (8 : ℝ) / 135 := by
  have hs := PiDisjunctivity.pow_mul_pi_eq_bbpPartialSum_add_bbpTail 0
  norm_num [PiDisjunctivity.bbpPartialSum, PiDisjunctivity.bbpCoeff] at hs
  have he : Real.pi - 47 / 15 = PiDisjunctivity.bbpTail 0 := by linarith only [hs]
  rw [he]
  convert PiDisjunctivity.abs_bbpTail_le 0 using 1
  norm_num

-- B3 supplies B4's error premise at the B2 offset; the late-visit premise stays explicit.
-- This is an interface audit, not an unconditional visitation theorem or conjecture assembly.
example
    (hu : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, PiDisjunctivity.bbpRecurrence (n + 1) ∈ Set.Ioo a b) :
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∃ n : ℕ, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo a b := by
  intro a b ha hab hb
  obtain ⟨n, hn⟩ := PiDisjunctivity.hitsOpenIntervals_fract_add_of_tendsto_zero
    (fun n => PiDisjunctivity.bbpRecurrence (n + 1)) PiDisjunctivity.bbpTail
    PiDisjunctivity.tendsto_bbpTail hu a b ha hab hb
  exact ⟨n, by rwa [PiDisjunctivity.fract_pow_mul_pi_eq_bbpRecurrence_add_bbpTail]⟩

/--
info: 'PiDisjunctivity.tendsto_bbpTail' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.tendsto_bbpTail


-- Rational arithmetic retains the existing coefficient, inclusive prefix and recurrence offset.
example (j : ℕ) : PiDisjunctivity.bbpCoeffRat j =
    4 / (8 * (j : ℚ) + 1) - 2 / (8 * (j : ℚ) + 4)
      - 1 / (8 * (j : ℚ) + 5) - 1 / (8 * (j : ℚ) + 6) := rfl

example (n : ℕ) : PiDisjunctivity.bbpPartialSumRat n =
    ∑ j ∈ Finset.range (n + 1), (16 : ℚ) ^ (n - j) * PiDisjunctivity.bbpCoeffRat j := rfl

example (j : ℕ) : (PiDisjunctivity.bbpCoeffRat j : ℝ) = PiDisjunctivity.bbpCoeff j :=
  PiDisjunctivity.cast_bbpCoeffRat j

example (n : ℕ) : (PiDisjunctivity.bbpPartialSumRat n : ℝ) =
    PiDisjunctivity.bbpPartialSum n := PiDisjunctivity.cast_bbpPartialSumRat n

example (n : ℕ) : PiDisjunctivity.bbpRecurrence (n + 1) =
    Int.fract (PiDisjunctivity.bbpPartialSumRat n : ℝ) :=
  PiDisjunctivity.bbpRecurrence_succ_eq_fract_bbpPartialSumRat n

-- This boundary check consumes the new bridge at the first recurrence step.
example : PiDisjunctivity.bbpRecurrence 1 =
    Int.fract (PiDisjunctivity.bbpPartialSumRat 0 : ℝ) :=
  PiDisjunctivity.bbpRecurrence_succ_eq_fract_bbpPartialSumRat 0

example (j : ℕ) : PiDisjunctivity.bbpCoeffRat j =
    (120 * (j : ℚ) ^ 2 + 151 * j + 47) /
      ((2 * j + 1) * (4 * j + 3) * (8 * j + 1) * (8 * j + 5)) :=
  PiDisjunctivity.bbpCoeffRat_eq_positive_fraction j

example (j : ℕ) : 0 < PiDisjunctivity.bbpCoeffRat j := PiDisjunctivity.bbpCoeffRat_pos j

example (n : ℕ) : 0 < PiDisjunctivity.bbpPartialSumRat n :=
  PiDisjunctivity.bbpPartialSumRat_pos n

example (j : ℕ) : (PiDisjunctivity.bbpCoeffRat j).den ∣
    PiDisjunctivity.bbpCoeffCommonDenominator j := PiDisjunctivity.bbpCoeffRat_den_dvd j

example (j : ℕ) : Odd (PiDisjunctivity.bbpCoeffCommonDenominator j) :=
  PiDisjunctivity.bbpCoeffCommonDenominator_odd j

example (n : ℕ) : (PiDisjunctivity.bbpPartialSumRat n).den ∣
    ∏ j ∈ Finset.range (n + 1), PiDisjunctivity.bbpCoeffCommonDenominator j :=
  PiDisjunctivity.bbpPartialSumRat_den_dvd n

example (n : ℕ) : Odd (PiDisjunctivity.bbpPartialSumRat n).den :=
  PiDisjunctivity.bbpPartialSumRat_den_odd n

example (n : ℕ) : (PiDisjunctivity.bbpPartialSumRat n).den.Coprime 16 :=
  PiDisjunctivity.bbpPartialSumRat_den_coprime n

example (n p : ℕ) (hp : p.Prime) (hpd : p ∣ (PiDisjunctivity.bbpPartialSumRat n).den) :
    p ≤ 8 * n + 5 := PiDisjunctivity.bbpPartialSumRat_den_prime_le n p hp hpd

/--
info: 'PiDisjunctivity.cast_bbpCoeffRat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.cast_bbpCoeffRat

/--
info: 'PiDisjunctivity.cast_bbpPartialSumRat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.cast_bbpPartialSumRat

/--
info: 'PiDisjunctivity.bbpRecurrence_succ_eq_fract_bbpPartialSumRat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpRecurrence_succ_eq_fract_bbpPartialSumRat

/--
info: 'PiDisjunctivity.bbpCoeffRat_eq_positive_fraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpCoeffRat_eq_positive_fraction

/--
info: 'PiDisjunctivity.bbpCoeffRat_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpCoeffRat_pos

/--
info: 'PiDisjunctivity.bbpPartialSumRat_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpPartialSumRat_pos

/--
info: 'PiDisjunctivity.bbpCoeffRat_den_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpCoeffRat_den_dvd

/--
info: 'PiDisjunctivity.bbpCoeffCommonDenominator_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpCoeffCommonDenominator_odd

/--
info: 'PiDisjunctivity.bbpPartialSumRat_den_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpPartialSumRat_den_dvd

/--
info: 'PiDisjunctivity.bbpPartialSumRat_den_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpPartialSumRat_den_odd

/--
info: 'PiDisjunctivity.bbpPartialSumRat_den_coprime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpPartialSumRat_den_coprime

/--
info: 'PiDisjunctivity.bbpPartialSumRat_den_prime_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpPartialSumRat_den_prime_le


-- Elementary actual-denominator grid theorem: exact exported interfaces and trust audits.
section ElementaryGridChecks
open PiDisjunctivity PiDisjunctivity.PrimeGrid17 PiDisjunctivity.RationalHexOrbit

example : ∀ (k N : ℕ) (_hk : 0 < k)
    (_hN : 8 * N + 1 = 17 ^ k),
    padicValRat 17 (bbpPartialSumRat N) = -(k : ℤ) :=
  PiDisjunctivity.bbpPartialSumRat_val17

example : ∀ (k N : ℕ) (_hk : 0 < k)
    (_hN : 8 * N + 1 = 17 ^ k),
    multiplicity 17 (bbpPartialSumRat N).den = k :=
  PiDisjunctivity.bbpPartialSumRat_den_val17

example : ∀ (k : ℕ),
    8 * ((17 ^ k - 1) / 8) + 1 = 17 ^ k :=
  PiDisjunctivity.bbpAnchor17_eq

example : ∀ (k : ℕ) (_hk : 0 < k),
    multiplicity 17 (bbpPartialSumRat ((17 ^ k - 1) / 8)).den = k :=
  PiDisjunctivity.bbpPartialSumRat_den_anchor17

example : ∀ (k N : ℕ) (_hk : 0 < k)
    (_hN : 8 * N + 1 = 17 ^ k),
    ∃ M : ℕ, (bbpPartialSumRat N).den = 17 ^ k * M ∧ M.Coprime 34 ∧ 0 < M :=
  PiDisjunctivity.bbpPartialSumRat_den_decomposition17

example : ∀ (k : ℕ) (_hk : 0 < k),
    ∃ M : ℕ, (bbpPartialSumRat ((17 ^ k - 1) / 8)).den = 17 ^ k * M ∧
      M.Coprime 34 ∧ 0 < M :=
  PiDisjunctivity.bbpPartialSumRat_den_anchor_decomposition17

example : ∀ (d : ℕ),
    0 < bbpCoverLcm d :=
  PiDisjunctivity.bbpCoverLcm_pos

example : ∀ (d r ell : ℕ) (_hd : 0 < d) (_hr : 1 < r)
    (_hcong : r ≡ 1 [MOD bbpCoverLcm d]) (_hp : ell.Prime)
    (_hle : ell ≤ 17 ^ (r + d) + 5),
    ¬17 ^ r ∣ ell - 1 :=
  PiDisjunctivity.bbpCover_prime_exclusion

example : ∀ (d r ell : ℕ) (_hd : 0 < d) (_hr : 1 < r)
    (_hcong : r ≡ 1 [MOD bbpCoverLcm d]) (_hp : ell.Prime)
    (_hle : ell ≤ 17 ^ (r + d) + 5),
    (ell - 1).factorization 17 ≤ r - 1 :=
  PiDisjunctivity.bbpCover_prime_factorization_le

example : ∀ (d B : ℕ),
    ∃ r : ℕ, B < r ∧ 1 < r ∧ r ≡ 1 [MOD bbpCoverLcm d] :=
  PiDisjunctivity.bbpCover_admissible_exponent_gt

example : ∀ (d r ell : ℕ) (_hd : 0 < d) (_hr : 1 < r)
    (_hcong : r ≡ 1 [MOD bbpCoverLcm d]) (_hp : ell.Prime)
    (_hdiv : ell ∣ (bbpPartialSumRat ((17 ^ (r + d) - 1) / 8)).den),
    (ell - 1).factorization 17 ≤ r - 1 :=
  PiDisjunctivity.bbpCover_prefix_prime_factorization_le

example : ∀ (d B : ℕ),
    ∃ r : ℕ, 1 < r ∧ r ≡ 1 [MOD bbpCoverLcm d] ∧ B < (17 ^ (r + d) - 1) / 8 :=
  PiDisjunctivity.bbpCover_admissible_anchor_gt

example : ∀ (M r d a j : ℕ) (_hM : M.Coprime 34) (_hr : 1 ≤ r)
    (_hb : ∀ p : ℕ, p.Prime → p ∣ M → (p - 1).factorization 17 ≤ r - 1)
    (_ha : a.Coprime 17),
    ∃ t : ℕ, Int.fract ((16 : ℝ) ^ t * ((a : ℝ) / (17 ^ (d + r) * M))) =
      Int.fract ((a : ℝ) / (17 ^ (d + r) * M) + j / (17 : ℝ) ^ d) :=
  PiDisjunctivity.PrimeGrid17.rationalGrid17

example : ∀ (m : ℕ) (x u v : ℝ)
    (_hu : 0 ≤ u) (_huv : u ≤ v) (_hv : v ≤ 1),
    (shiftedGridIcoCount m x u v : ℤ) = ⌊(m : ℝ) * (x - u)⌋-⌊(m : ℝ) * (x - v)⌋ :=
  PiDisjunctivity.shiftedGridIcoCount_eq_floor

example : ∀ (m : ℕ) (x u v : ℝ)
    (_hu : 0 ≤ u) (_huv : u ≤ v) (_hv : v ≤ 1),
    |(shiftedGridIcoCount m x u v : ℝ) - (m : ℝ) * (v - u)| < 1 :=
  PiDisjunctivity.shiftedGridIcoCount_discrepancy_lt_one

example : ∀ (m : ℕ) (_hm : 0 < m) (x u v : ℝ)
    (_hu : 0 ≤ u) (_huv : u ≤ v) (_hv : v ≤ 1),
    |(shiftedGridIcoCount m x u v : ℝ) / m - (v - u)| < 1 / (m : ℝ) :=
  PiDisjunctivity.shiftedGridIcoCount_normalized_discrepancy

example : ∀ (m : ℕ) (x : ℝ),
    shiftedGridIcoCount m x 0 1 = m :=
  PiDisjunctivity.shiftedGridIcoCount_full

example : ∀ (m : ℕ) (x u : ℝ) (_hu : 0 ≤ u) (_hu1 : u ≤ 1),
    shiftedGridIcoCount m x u u = 0 :=
  PiDisjunctivity.shiftedGridIcoCount_self

example : ∀ (S : Finset ℝ) (_hSne : S.Nonempty)
    (m : ℕ) (_hm : 0 < m)
    (_hS : ∀ x ∈ S, x ∈ Set.Ico (0 : ℝ) 1)
    (_hinv : ∀ j < m, ∀ x ∈ S, Int.fract (x + (j : ℝ) / m) ∈ S)
    (u v : ℝ) (_hu : 0 ≤ u) (_huv : u ≤ v) (_hv : v ≤ 1),
    |(finiteIcoCount S u v : ℝ) / (S.card : ℝ) - (v - u)| < 1 / (m : ℝ) :=
  PiDisjunctivity.finiteCircle_grid_discrepancy

example : ∀ (a q t : ℕ),
    orbitPoint a q t = Int.fract (((16 ^ t * a : ℕ) : ℝ) / q) :=
  PiDisjunctivity.RationalHexOrbit.orbitPoint_eq_fract_nat

example : ∀ (a b q : ℕ) (_hq : 0 < q),
    Int.fract ((a : ℝ) / q) = Int.fract ((b : ℝ) / q) ↔ a ≡ b [MOD q] :=
  PiDisjunctivity.RationalHexOrbit.fract_nat_div_eq_iff

example : ∀ (q : ℕ) (_hb : Nat.Coprime 16 q),
    0 < orderOf (16 : ZMod q) :=
  PiDisjunctivity.RationalHexOrbit.period_pos

example : ∀ (a q : ℕ) (_hq : 0 < q) (_ha : a.Coprime q),
    Set.InjOn (orbitPoint a q) (Set.Iio (orderOf (16 : ZMod q))) :=
  PiDisjunctivity.RationalHexOrbit.orbitPoint_injOn

example : ∀ (a q t : ℕ) (_hq : 0 < q),
    orbitPoint a q (t % orderOf (16 : ZMod q)) = orbitPoint a q t :=
  PiDisjunctivity.RationalHexOrbit.orbitPoint_mod_period

example : ∀ (a q t : ℕ),
    orbitPoint a q t ∈ Set.Ico (0 : ℝ) 1 :=
  PiDisjunctivity.RationalHexOrbit.orbitPoint_mem_Ico

example : ∀ (a q : ℕ),
    (orbitSet a q : Set ℝ) ⊆ Set.Ico 0 1 :=
  PiDisjunctivity.RationalHexOrbit.orbitSet_subset_Ico

example : ∀ (a q : ℕ) (_hq : 0 < q) (_ha : a.Coprime q),
    (orbitSet a q).card = orderOf (16 : ZMod q) :=
  PiDisjunctivity.RationalHexOrbit.orbitSet_card

example : ∀ (a q t : ℕ) (_hq : 0 < q) (_hb : Nat.Coprime 16 q),
    orbitPoint a q t ∈ orbitSet a q :=
  PiDisjunctivity.RationalHexOrbit.orbitPoint_mem_orbitSet

example : ∀ (a q : ℕ) (_hq : 0 < q) (_hb : Nat.Coprime 16 q) (x : ℝ),
    x ∈ orbitSet a q ↔ ∃ t : ℕ, orbitPoint a q t = x :=
  PiDisjunctivity.RationalHexOrbit.mem_orbitSet_iff

example : ∀ (a q : ℕ) (_hq : 0 < q) (_ha : a.Coprime q)
    (A : ℝ → Prop) [DecidablePred A],
    ((orbitSet a q).filter A).card =
      ((Finset.range (orderOf (16 : ZMod q))).filter (fun t => A (orbitPoint a q t))).card :=
  PiDisjunctivity.RationalHexOrbit.orbitSet_filter_card

example : ∀ (x : ℝ) (_hx : 0 ≤ x)
    (P : ℕ) (_hP : 0 < P) (w : ℕ) (epsilon : ℝ)
    (_hepsilon : epsilon < 1 / (16 : ℝ) ^ w)
    (_hdisc : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      |(hexadecimalPrefixIcoCount x P u v : ℝ) / (P : ℝ) - (v - u)| ≤ epsilon)
    (s : Fin w → Fin 16),
    ∃ t < P, ∀ i : Fin w, baseDigit 16 x (t + i.val) = (s i).val :=
  PiDisjunctivity.word_occurs_before_of_discrepancy

example : ∀ (w : ℕ),
    1 / (17 : ℝ) ^ (w + 1) < 1 / (16 : ℝ) ^ w :=
  PiDisjunctivity.grid17_mesh_lt_cylinder

example : ∀ (w : ℕ),
    ∃ d : ℕ, 0 < d ∧ 1 / (17 : ℝ) ^ d < 1 / (16 : ℝ) ^ w :=
  PiDisjunctivity.exists_grid17_mesh_lt_cylinder

example : ∀ (x : ℝ) (_hx : 0 ≤ x)
    (P : ℕ) (_hP : 0 < P) (w : ℕ)
    (_hdisc : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      |(hexadecimalPrefixIcoCount x P u v : ℝ) / (P : ℝ) - (v - u)| ≤ 1 / (17 : ℝ) ^ (w + 1))
    (s : Fin w → Fin 16),
    ∃ t < P, ∀ i : Fin w, baseDigit 16 x (t + i.val) = (s i).val :=
  PiDisjunctivity.word_occurs_before_of_grid17_discrepancy

example : ∀ (x : ℝ) (_hx : 0 ≤ x)
    (P : ℕ) (_hP : 0 < P) (epsilon : ℝ) (_hepsilon : epsilon < 1)
    (_hdisc : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      |(hexadecimalPrefixIcoCount x P u v : ℝ) / (P : ℝ) - (v - u)| ≤ epsilon)
    (s : Fin 0 → Fin 16),
    ∃ t < P, ∀ i : Fin 0, baseDigit 16 x (t + i.val) = (s i).val :=
  PiDisjunctivity.empty_word_occurs_before_of_discrepancy

example : ∀ (x : ℝ) (_hx : 0 ≤ x)
    (P : ℕ) (_hP : 0 < P) (w : ℕ) (epsilon : ℝ)
    (_hepsilon : epsilon < 1 / (16 : ℝ) ^ w)
    (_hdisc : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      |(hexadecimalPrefixIcoCount x P u v : ℝ) / (P : ℝ) - (v - u)| ≤ epsilon),
    ∃ t < P, ∀ i : Fin w, baseDigit 16 x (t + i.val) = 0 :=
  PiDisjunctivity.zero_word_occurs_before_of_discrepancy

example : ∀ (M r d a : ℕ) (_hM : M.Coprime 34) (_hr : 1 ≤ r)
    (_hb : ∀ p : ℕ, p.Prime → p ∣ M → (p - 1).factorization 17 ≤ r - 1)
    (_ha : a.Coprime (17 ^ (d + r) * M)) (j : ℕ) (x : ℝ)
    (_hx : x ∈ orbitSet a (17 ^ (d + r) * M)),
    Int.fract (x + (j : ℝ) / (17 : ℝ) ^ d) ∈ orbitSet a (17 ^ (d + r) * M) :=
  PiDisjunctivity.RationalHexOrbit.orbitSet_grid_invariant

example : ∀ (M r d a : ℕ) (_hM : M.Coprime 34) (_hr : 1 ≤ r)
    (_hb : ∀ p : ℕ, p.Prime → p ∣ M → (p - 1).factorization 17 ≤ r - 1)
    (_ha : a.Coprime (17 ^ (d + r) * M))
    (u v : ℝ) (_hu : 0 ≤ u) (_huv : u ≤ v) (_hv : v ≤ 1),
    |(((Finset.range (orderOf (16 : ZMod (17 ^ (d + r) * M)))).filter
        (fun t => orbitPoint a (17 ^ (d + r) * M) t ∈ Set.Ico u v)).card : ℝ) /
      (orderOf (16 : ZMod (17 ^ (d + r) * M)) : ℝ) - (v - u)| < 1 / (17 : ℝ) ^ d :=
  PiDisjunctivity.RationalHexOrbit.rational_period_grid_discrepancy

example : ∀ (M r d a : ℕ) (_hM : M.Coprime 34) (_hr : 1 ≤ r)
    (_hb : ∀ p : ℕ, p.Prime → p ∣ M → (p - 1).factorization 17 ≤ r - 1)
    (_ha : a.Coprime (17 ^ (d + r) * M))
    (u v : ℝ) (_hu : 0 ≤ u) (_huv : u ≤ v) (_hv : v ≤ 1),
    let q : ℕ := 17 ^ (d + r) * M
    let P : ℕ := orderOf (16 : ZMod q)
    0 < P ∧
      |(((Finset.range P).filter
          (fun t => Int.fract ((16 : ℝ) ^ t * ((a : ℝ) / q)) ∈ Set.Ico u v)).card : ℝ) /
        (P : ℝ) - (v - u)| < 1 / (17 : ℝ) ^ d :=
  PiDisjunctivity.RationalHexOrbit.rational_period_grid_contract

example : ∀ (d r a j : ℕ) (_hd : 0 < d) (_hr : 1 < r)
    (_hcong : r ≡ 1 [MOD bbpCoverLcm d])
    (_ha : a.Coprime (bbpPartialSumRat ((17 ^ (r + d) - 1) / 8)).den),
    ∃ t : ℕ,
      Int.fract ((16 : ℝ) ^ t * ((a : ℝ) /
        (bbpPartialSumRat ((17 ^ (r + d) - 1) / 8)).den)) =
      Int.fract ((a : ℝ) / (bbpPartialSumRat ((17 ^ (r + d) - 1) / 8)).den +
        j / (17 : ℝ) ^ d) :=
  PiDisjunctivity.bbpCover_den_grid

example : ∀ (d r j : ℕ) (_hd : 0 < d) (_hr : 1 < r)
    (_hcong : r ≡ 1 [MOD bbpCoverLcm d]),
    ∃ t : ℕ, Int.fract ((16 : ℝ) ^ t *
        (bbpPartialSumRat ((17 ^ (r + d) - 1) / 8) : ℝ)) =
      Int.fract ((bbpPartialSumRat ((17 ^ (r + d) - 1) / 8) : ℝ) + j / (17 : ℝ) ^ d) :=
  PiDisjunctivity.bbpCover_prefix_grid

example : ∀ (n : ℕ),
    0 < orderOf (16 : ZMod (bbpPartialSumRat n).den) :=
  PiDisjunctivity.bbpPartialSumRat_period_pos

example : ∀ (d r a j : ℕ) (_hd : 0 < d) (_hr : 1 < r)
    (_hcong : r ≡ 1 [MOD bbpCoverLcm d])
    (_ha : a.Coprime (bbpPartialSumRat ((17 ^ (r + d) - 1) / 8)).den),
    ∃ t < orderOf (16 : ZMod (bbpPartialSumRat ((17 ^ (r + d) - 1) / 8)).den),
      Int.fract ((16 : ℝ) ^ t * ((a : ℝ) /
        (bbpPartialSumRat ((17 ^ (r + d) - 1) / 8)).den)) =
      Int.fract ((a : ℝ) / (bbpPartialSumRat ((17 ^ (r + d) - 1) / 8)).den +
        j / (17 : ℝ) ^ d) :=
  PiDisjunctivity.bbpCover_den_grid_in_period

example : ∀ (d r j : ℕ) (_hd : 0 < d) (_hr : 1 < r)
    (_hcong : r ≡ 1 [MOD bbpCoverLcm d]),
    ∃ t < orderOf (16 : ZMod (bbpPartialSumRat ((17 ^ (r + d) - 1) / 8)).den),
      Int.fract ((16 : ℝ) ^ t * (bbpPartialSumRat ((17 ^ (r + d) - 1) / 8) : ℝ)) =
      Int.fract ((bbpPartialSumRat ((17 ^ (r + d) - 1) / 8) : ℝ) + j / (17 : ℝ) ^ d) :=
  PiDisjunctivity.bbpCover_prefix_grid_in_period

example : ∀ (d r a : ℕ) (_hd : 0 < d) (_hr : 1 < r)
    (_hcong : r ≡ 1 [MOD bbpCoverLcm d])
    (_ha : a.Coprime (bbpPartialSumRat ((17 ^ (r + d) - 1) / 8)).den)
    (u v : ℝ) (_hu : 0 ≤ u) (_huv : u ≤ v) (_hv : v ≤ 1),
    |(hexadecimalPrefixIcoCount
        ((a : ℝ) / (bbpPartialSumRat ((17 ^ (r + d) - 1) / 8)).den)
        (orderOf (16 : ZMod (bbpPartialSumRat ((17 ^ (r + d) - 1) / 8)).den)) u v : ℝ) /
      (orderOf (16 : ZMod (bbpPartialSumRat ((17 ^ (r + d) - 1) / 8)).den) : ℝ) - (v - u)| <
      1 / (17 : ℝ) ^ d :=
  PiDisjunctivity.bbpCover_den_discrepancy

example : ∀ (d r : ℕ) (_hd : 0 < d) (_hr : 1 < r)
    (_hcong : r ≡ 1 [MOD bbpCoverLcm d])
    (u v : ℝ) (_hu : 0 ≤ u) (_huv : u ≤ v) (_hv : v ≤ 1),
    |(hexadecimalPrefixIcoCount (bbpPartialSumRat ((17 ^ (r + d) - 1) / 8) : ℝ)
        (orderOf (16 : ZMod (bbpPartialSumRat ((17 ^ (r + d) - 1) / 8)).den)) u v : ℝ) /
      (orderOf (16 : ZMod (bbpPartialSumRat ((17 ^ (r + d) - 1) / 8)).den) : ℝ) - (v - u)| <
      1 / (17 : ℝ) ^ d :=
  PiDisjunctivity.bbpCover_prefix_discrepancy

example : ∀ (w r : ℕ) (_hr : 1 < r)
    (_hcong : r ≡ 1 [MOD bbpCoverLcm (w + 1)]) (s : Fin w → Fin 16),
    ∃ t < orderOf (16 : ZMod (bbpPartialSumRat ((17 ^ (r + (w + 1)) - 1) / 8)).den),
      ∀ i : Fin w, baseDigit 16 (bbpPartialSumRat ((17 ^ (r + (w + 1)) - 1) / 8) : ℝ)
        (t + i.val) = (s i).val :=
  PiDisjunctivity.bbpCover_prefix_words

example : ∀ (w B : ℕ),
    ∃ N : ℕ, B < N ∧ ∀ s : Fin w → Fin 16,
      ∃ t < orderOf (16 : ZMod (bbpPartialSumRat N).den),
        ∀ i : Fin w, baseDigit 16 (bbpPartialSumRat N : ℝ) (t + i.val) = (s i).val :=
  PiDisjunctivity.bbpCover_arbitrarily_large_prefix_words

example : ∀ (w : ℕ),
    Set.Infinite {N : ℕ | ∀ s : Fin w → Fin 16,
      ∃ t < orderOf (16 : ZMod (bbpPartialSumRat N).den),
        ∀ i : Fin w, baseDigit 16 (bbpPartialSumRat N : ℝ) (t + i.val) = (s i).val} :=
  PiDisjunctivity.bbpCover_infinitely_many_prefix_words

/--
info: 'PiDisjunctivity.bbpPartialSumRat_val17' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpPartialSumRat_val17

/--
info: 'PiDisjunctivity.bbpPartialSumRat_den_val17' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpPartialSumRat_den_val17

/--
info: 'PiDisjunctivity.bbpAnchor17_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpAnchor17_eq

/--
info: 'PiDisjunctivity.bbpPartialSumRat_den_anchor17' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpPartialSumRat_den_anchor17

/--
info: 'PiDisjunctivity.bbpPartialSumRat_den_decomposition17' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpPartialSumRat_den_decomposition17

/--
info: 'PiDisjunctivity.bbpPartialSumRat_den_anchor_decomposition17' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpPartialSumRat_den_anchor_decomposition17

/--
info: 'PiDisjunctivity.bbpCoverLcm_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpCoverLcm_pos

/--
info: 'PiDisjunctivity.bbpCover_prime_exclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpCover_prime_exclusion

/--
info: 'PiDisjunctivity.bbpCover_prime_factorization_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpCover_prime_factorization_le

/--
info: 'PiDisjunctivity.bbpCover_admissible_exponent_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpCover_admissible_exponent_gt

/--
info: 'PiDisjunctivity.bbpCover_prefix_prime_factorization_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpCover_prefix_prime_factorization_le

/--
info: 'PiDisjunctivity.bbpCover_admissible_anchor_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpCover_admissible_anchor_gt

/--
info: 'PiDisjunctivity.PrimeGrid17.rationalGrid17' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.PrimeGrid17.rationalGrid17

/--
info: 'PiDisjunctivity.shiftedGridIcoCount_eq_floor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.shiftedGridIcoCount_eq_floor

/--
info: 'PiDisjunctivity.shiftedGridIcoCount_discrepancy_lt_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.shiftedGridIcoCount_discrepancy_lt_one

/--
info: 'PiDisjunctivity.shiftedGridIcoCount_normalized_discrepancy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.shiftedGridIcoCount_normalized_discrepancy

/--
info: 'PiDisjunctivity.shiftedGridIcoCount_full' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.shiftedGridIcoCount_full

/--
info: 'PiDisjunctivity.shiftedGridIcoCount_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.shiftedGridIcoCount_self

/--
info: 'PiDisjunctivity.finiteCircle_grid_discrepancy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.finiteCircle_grid_discrepancy

/--
info: 'PiDisjunctivity.RationalHexOrbit.orbitPoint_eq_fract_nat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.RationalHexOrbit.orbitPoint_eq_fract_nat

/--
info: 'PiDisjunctivity.RationalHexOrbit.fract_nat_div_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.RationalHexOrbit.fract_nat_div_eq_iff

/--
info: 'PiDisjunctivity.RationalHexOrbit.period_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.RationalHexOrbit.period_pos

/--
info: 'PiDisjunctivity.RationalHexOrbit.orbitPoint_injOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.RationalHexOrbit.orbitPoint_injOn

/--
info: 'PiDisjunctivity.RationalHexOrbit.orbitPoint_mod_period' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.RationalHexOrbit.orbitPoint_mod_period

/--
info: 'PiDisjunctivity.RationalHexOrbit.orbitPoint_mem_Ico' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.RationalHexOrbit.orbitPoint_mem_Ico

/--
info: 'PiDisjunctivity.RationalHexOrbit.orbitSet_subset_Ico' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.RationalHexOrbit.orbitSet_subset_Ico

/--
info: 'PiDisjunctivity.RationalHexOrbit.orbitSet_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.RationalHexOrbit.orbitSet_card

/--
info: 'PiDisjunctivity.RationalHexOrbit.orbitPoint_mem_orbitSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.RationalHexOrbit.orbitPoint_mem_orbitSet

/--
info: 'PiDisjunctivity.RationalHexOrbit.mem_orbitSet_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.RationalHexOrbit.mem_orbitSet_iff

/--
info: 'PiDisjunctivity.RationalHexOrbit.orbitSet_filter_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.RationalHexOrbit.orbitSet_filter_card

/--
info: 'PiDisjunctivity.word_occurs_before_of_discrepancy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.word_occurs_before_of_discrepancy

/--
info: 'PiDisjunctivity.grid17_mesh_lt_cylinder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.grid17_mesh_lt_cylinder

/--
info: 'PiDisjunctivity.exists_grid17_mesh_lt_cylinder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.exists_grid17_mesh_lt_cylinder

/--
info: 'PiDisjunctivity.word_occurs_before_of_grid17_discrepancy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.word_occurs_before_of_grid17_discrepancy

/--
info: 'PiDisjunctivity.empty_word_occurs_before_of_discrepancy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.empty_word_occurs_before_of_discrepancy

/--
info: 'PiDisjunctivity.zero_word_occurs_before_of_discrepancy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.zero_word_occurs_before_of_discrepancy

/--
info: 'PiDisjunctivity.RationalHexOrbit.orbitSet_grid_invariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.RationalHexOrbit.orbitSet_grid_invariant

/--
info: 'PiDisjunctivity.RationalHexOrbit.rational_period_grid_discrepancy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.RationalHexOrbit.rational_period_grid_discrepancy

/--
info: 'PiDisjunctivity.RationalHexOrbit.rational_period_grid_contract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.RationalHexOrbit.rational_period_grid_contract

/--
info: 'PiDisjunctivity.bbpCover_den_grid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpCover_den_grid

/--
info: 'PiDisjunctivity.bbpCover_prefix_grid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpCover_prefix_grid

/--
info: 'PiDisjunctivity.bbpPartialSumRat_period_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpPartialSumRat_period_pos

/--
info: 'PiDisjunctivity.bbpCover_den_grid_in_period' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpCover_den_grid_in_period

/--
info: 'PiDisjunctivity.bbpCover_prefix_grid_in_period' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpCover_prefix_grid_in_period

/--
info: 'PiDisjunctivity.bbpCover_den_discrepancy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpCover_den_discrepancy

/--
info: 'PiDisjunctivity.bbpCover_prefix_discrepancy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpCover_prefix_discrepancy

/--
info: 'PiDisjunctivity.bbpCover_prefix_words' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpCover_prefix_words

/--
info: 'PiDisjunctivity.bbpCover_arbitrarily_large_prefix_words' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpCover_arbitrarily_large_prefix_words

/--
info: 'PiDisjunctivity.bbpCover_infinitely_many_prefix_words' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpCover_infinitely_many_prefix_words


-- Definition checks preserve the exact anchor selection and the three counting conventions.
example (d : ℕ) : bbpCoverIndices d = (Finset.Icc 2 (17 ^ d - 1)).filter Even := rfl

example (d : ℕ) : bbpCoverLcm d = (bbpCoverIndices d).lcm
    (fun a => (17 * a + 1).totient) := rfl

example (m : ℕ) (x u v : ℝ) : shiftedGridIcoCount m x u v =
    ((Finset.range m).filter (fun j : ℕ => Int.fract (x + (j : ℝ) / m) ∈ Set.Ico u v)).card := by
  classical
  rfl

example (S : Finset ℝ) (u v : ℝ) : finiteIcoCount S u v =
    (S.filter (fun x => x ∈ Set.Ico u v)).card := by
  classical
  rfl

example (a q t : ℕ) : orbitPoint a q t = Int.fract ((16 : ℝ) ^ t * ((a : ℝ) / q)) := rfl

example (a q : ℕ) : orbitSet a q =
    (Finset.range (orderOf (16 : ZMod q))).image (orbitPoint a q) := by
  classical
  rfl

example (x : ℝ) (P : ℕ) (u v : ℝ) : hexadecimalPrefixIcoCount x P u v =
    ((Finset.range P).filter (fun t => Int.fract ((16 : ℝ) ^ t * x) ∈ Set.Ico u v)).card := by
  classical
  rfl

-- These boundary checks consume the actual theorems, without evaluating a BBP prefix.
example (d r : ℕ) (hr : 1 ≤ r) :
    ∃ M : ℕ, (bbpPartialSumRat ((17 ^ (d + r) - 1) / 8)).den = 17 ^ (d + r) * M ∧
      M.Coprime 34 ∧ M ≠ 0 := by
  obtain ⟨M, hq, hM, hpos⟩ := bbpPartialSumRat_den_anchor_decomposition17 (d + r) (by omega)
  exact ⟨M, hq, hM, Nat.ne_of_gt hpos⟩

example : (orbitSet 0 1).card = 1 := by
  rw [orbitSet_card 0 1 (by norm_num) (by norm_num)]
  have h : (16 : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [h, orderOf_one]

example (m : ℕ) (x : ℝ) : shiftedGridIcoCount m x 0 1 = m :=
  shiftedGridIcoCount_full m x

example (m : ℕ) (x u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    shiftedGridIcoCount m x u u = 0 := shiftedGridIcoCount_self m x u hu hu1

example (B : ℕ) : ∃ N : ℕ, B < N ∧ ∀ s : Fin 0 → Fin 16,
    ∃ t < orderOf (16 : ZMod (bbpPartialSumRat N).den),
      ∀ i : Fin 0, baseDigit 16 (bbpPartialSumRat N : ℝ) (t + i.val) = (s i).val :=
  bbpCover_arbitrarily_large_prefix_words 0 B

example (w r : ℕ) (hr : 1 < r) (hc : r ≡ 1 [MOD bbpCoverLcm (w + 1)]) :
    ∃ t < orderOf (16 : ZMod (bbpPartialSumRat ((17 ^ (r + (w + 1)) - 1) / 8)).den),
      ∀ i : Fin w, baseDigit 16 (bbpPartialSumRat ((17 ^ (r + (w + 1)) - 1) / 8) : ℝ)
        (t + i.val) = 0 := by
  simpa only [Fin.val_zero] using bbpCover_prefix_words w r hr hc (fun _ => 0)

end ElementaryGridChecks

-- Rational-affine universal late visitation: exact types, actual axioms, and consumers.
section RationalAffineAudit

open Set Function PiDisjunctivity PiDisjunctivity.AffineOrbit

example : ∀ (S : Set (AddCircle (1 : ℝ)))
    (_hS : MapsTo (fun z : AddCircle (1 : ℝ) => (16 : ℕ) • z) S S)
    (_hI : (interior S).Nonempty),
    S = univ :=
  PiDisjunctivity.AffineOrbit.eq_univ_of_mapsTo_sixteen_of_interior_nonempty

example : ∀ (S : Set (AddCircle (1 : ℝ))) (_hclosed : IsClosed S)
    (_hS : MapsTo (fun z : AddCircle (1 : ℝ) => (16 : ℕ) • z) S S)
    (_hproper : S ≠ univ),
    IsNowhereDense S :=
  PiDisjunctivity.AffineOrbit.isNowhereDense_of_isClosed_mapsTo_sixteen_ne_univ

example : ∀ (x : AddCircle (1 : ℝ))
    (_hx : ¬ DenseRange (fun n : ℕ => (16 ^ n : ℕ) • x)),
    IsNowhereDense (closure (range (fun n : ℕ => (16 ^ n : ℕ) • x))) :=
  PiDisjunctivity.AffineOrbit.orbitClosure_isNowhereDense_of_not_denseRange

example : ∀ (x : AddCircle (1 : ℝ))
    (_hx : DenseRange (fun n : ℕ => (16 ^ n : ℕ) • x)) (N : ℕ),
    DenseRange (fun n : ℕ => (16 ^ (n + N) : ℕ) • x) :=
  PiDisjunctivity.AffineOrbit.denseRange_sixteen_tail

example : ∀ (x : ℝ)
    (_hx : DenseRange (fun n : ℕ => (16 ^ n : ℕ) • (x : AddCircle (1 : ℝ)))),
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * x) ∈ Ioo a b :=
  PiDisjunctivity.AffineOrbit.hitsOpenIntervals_late_of_denseRange_circle

example : ∀ (x r : AddCircle (1 : ℝ)) (q : ℕ) (_hq : 0 < q) (_hr : q • r = 0)
    (_hxr : DenseRange (fun n : ℕ => (16 ^ n : ℕ) • (x + r))),
    DenseRange (fun n : ℕ => (16 ^ n : ℕ) • x) :=
  PiDisjunctivity.AffineOrbit.denseRange_of_denseRange_add_torsion

example : ∀ (x r : AddCircle (1 : ℝ)) (q : ℕ) (_hq : 0 < q) (_hr : q • r = 0),
    DenseRange (fun n : ℕ => (16 ^ n : ℕ) • (x + r)) ↔
      DenseRange (fun n : ℕ => (16 ^ n : ℕ) • x) :=
  PiDisjunctivity.AffineOrbit.denseRange_add_torsion_iff

example : ∀ (x : ℝ) (r : ℚ),
    DenseRange (fun n : ℕ => (16 ^ n : ℕ) • ((x + (r : ℝ) : ℝ) : AddCircle (1 : ℝ))) ↔
      DenseRange (fun n : ℕ => (16 ^ n : ℕ) • (x : AddCircle (1 : ℝ))) :=
  PiDisjunctivity.AffineOrbit.denseRange_add_rat_iff

example : ∀ (x : ℝ),
    DenseRange (fun n : ℕ => (16 ^ n : ℕ) • (x : AddCircle (1 : ℝ))) ↔
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        ∀ N : ℕ, ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * x) ∈ Ioo a b :=
  PiDisjunctivity.AffineOrbit.denseRange_circle_iff_hitsOpenIntervals_late

example : ∀ (x : ℝ) (r : ℚ),
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * (x + (r : ℝ))) ∈ Ioo a b) ↔
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * x) ∈ Ioo a b) :=
  PiDisjunctivity.AffineOrbit.hitsOpenIntervals_late_add_rat_iff

example : ∀ (x : AddCircle (1 : ℝ)) (m : ℤ) (_hm : m ≠ 0),
    DenseRange (fun n : ℕ => (16 ^ n : ℕ) • (m • x)) ↔
      DenseRange (fun n : ℕ => (16 ^ n : ℕ) • x) :=
  PiDisjunctivity.AffineOrbit.denseRange_zsmul_iff

example : ∀ (x : ℝ) (m : ℤ) (_hm : m ≠ 0),
    DenseRange (fun n : ℕ => (16 ^ n : ℕ) • (((m : ℝ) * x : ℝ) : AddCircle (1 : ℝ))) ↔
      DenseRange (fun n : ℕ => (16 ^ n : ℕ) • (x : AddCircle (1 : ℝ))) :=
  PiDisjunctivity.AffineOrbit.denseRange_int_mul_iff

example : ∀ (x : ℝ) (r : ℚ) (_hr : r ≠ 0),
    DenseRange (fun n : ℕ => (16 ^ n : ℕ) • (((r : ℝ) * x : ℝ) : AddCircle (1 : ℝ))) ↔
      DenseRange (fun n : ℕ => (16 ^ n : ℕ) • (x : AddCircle (1 : ℝ))) :=
  PiDisjunctivity.AffineOrbit.denseRange_rat_mul_iff

example : ∀ (x : ℝ) (r s : ℚ) (_hr : r ≠ 0),
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * ((r : ℝ) * x + (s : ℝ))) ∈ Ioo a b) ↔
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * x) ∈ Ioo a b) :=
  PiDisjunctivity.AffineOrbit.hitsOpenIntervals_late_rat_affine_iff

/--
info: 'PiDisjunctivity.AffineOrbit.eq_univ_of_mapsTo_sixteen_of_interior_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.AffineOrbit.eq_univ_of_mapsTo_sixteen_of_interior_nonempty

/--
info: 'PiDisjunctivity.AffineOrbit.isNowhereDense_of_isClosed_mapsTo_sixteen_ne_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.AffineOrbit.isNowhereDense_of_isClosed_mapsTo_sixteen_ne_univ

/--
info: 'PiDisjunctivity.AffineOrbit.orbitClosure_isNowhereDense_of_not_denseRange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.AffineOrbit.orbitClosure_isNowhereDense_of_not_denseRange

/--
info: 'PiDisjunctivity.AffineOrbit.denseRange_sixteen_tail' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.AffineOrbit.denseRange_sixteen_tail

/--
info: 'PiDisjunctivity.AffineOrbit.hitsOpenIntervals_late_of_denseRange_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.AffineOrbit.hitsOpenIntervals_late_of_denseRange_circle

/--
info: 'PiDisjunctivity.AffineOrbit.denseRange_of_denseRange_add_torsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.AffineOrbit.denseRange_of_denseRange_add_torsion

/--
info: 'PiDisjunctivity.AffineOrbit.denseRange_add_torsion_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.AffineOrbit.denseRange_add_torsion_iff

/--
info: 'PiDisjunctivity.AffineOrbit.denseRange_add_rat_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.AffineOrbit.denseRange_add_rat_iff

/--
info: 'PiDisjunctivity.AffineOrbit.denseRange_circle_iff_hitsOpenIntervals_late' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.AffineOrbit.denseRange_circle_iff_hitsOpenIntervals_late

/--
info: 'PiDisjunctivity.AffineOrbit.hitsOpenIntervals_late_add_rat_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.AffineOrbit.hitsOpenIntervals_late_add_rat_iff

/--
info: 'PiDisjunctivity.AffineOrbit.denseRange_zsmul_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.AffineOrbit.denseRange_zsmul_iff

/--
info: 'PiDisjunctivity.AffineOrbit.denseRange_int_mul_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.AffineOrbit.denseRange_int_mul_iff

/--
info: 'PiDisjunctivity.AffineOrbit.denseRange_rat_mul_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.AffineOrbit.denseRange_rat_mul_iff

/--
info: 'PiDisjunctivity.AffineOrbit.hitsOpenIntervals_late_rat_affine_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.AffineOrbit.hitsOpenIntervals_late_rat_affine_iff

/-- A nonempty proper invariant set tests the exact set-level consumer. -/
example : IsNowhereDense ({0} : Set (AddCircle (1 : ℝ))) := by
  have hhalf : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
    intro h
    have heq : (1 / 2 : ℝ) = 0 :=
      AddCircle.injOn_coe_Ico (1 : ℝ) 0 (by norm_num) (by norm_num)
        (by simpa only [AddCircle.coe_zero] using h)
    norm_num at heq
  apply isNowhereDense_of_isClosed_mapsTo_sixteen_ne_univ {0} isClosed_singleton
  · intro z hz
    rw [mem_singleton_iff] at hz ⊢
    change (16 : ℕ) • z = 0
    rw [hz, smul_zero]
  · intro hset
    have hm : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∈ ({0} : Set (AddCircle (1 : ℝ))) := by
      rw [hset]
      exact mem_univ _
    exact hhalf (mem_singleton_iff.mp hm)

/-- Negative rational scaling and a nonintegral translation explicitly instantiate
both directions of the full contract through the library root. -/
example (x : ℝ) :
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N,
        Int.fract ((16 : ℝ) ^ n * (((-3 / 2 : ℚ) : ℝ) * x + ((1 / 3 : ℚ) : ℝ))) ∈ Ioo a b) ↔
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * x) ∈ Ioo a b) :=
  hitsOpenIntervals_late_rat_affine_iff x (-3 / 2) (1 / 3) (by norm_num)


/-- The existing inclusive rational BBP prefix is used at the actual entry-phase
consumer. This transfers universal late visitation, not one specified visit. -/
example (N : ℕ) (e : ℚ) :
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ M : ℕ, ∃ n ≥ M,
        Int.fract ((16 : ℝ) ^ n * ((e : ℝ) + bbpTail N)) ∈ Ioo a b) ↔
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ M : ℕ, ∃ n ≥ M, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Ioo a b) := by
  have hphase : (((16 : ℚ) ^ N : ℚ) : ℝ) * Real.pi +
      ((e - bbpPartialSumRat N : ℚ) : ℝ) = (e : ℝ) + bbpTail N := by
    rw [Rat.cast_pow, Rat.cast_ofNat, Rat.cast_sub, cast_bbpPartialSumRat]
    linarith only [pow_mul_pi_eq_bbpPartialSum_add_bbpTail N]
  have h := hitsOpenIntervals_late_rat_affine_iff Real.pi ((16 : ℚ) ^ N)
    (e - bbpPartialSumRat N) (pow_ne_zero _ (by norm_num))
  simpa only [hphase] using h

-- First-cell and last-cell interiors retain arbitrary thresholds and the zero boundary.
example (x : ℝ)
    (hx : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * x) ∈ Ioo a b) (N : ℕ) :
    ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * (((-3 / 2 : ℚ) : ℝ) * x +
      ((1 / 3 : ℚ) : ℝ))) ∈ Ioo (0 : ℝ) (1 / 16) := by
  exact ((hitsOpenIntervals_late_rat_affine_iff x (-3 / 2) (1 / 3)
    (by norm_num)).mpr hx) 0 (1 / 16) (by norm_num) (by norm_num) (by norm_num) N

example (x : ℝ)
    (hx : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * x) ∈ Ioo a b) :
    ∃ n ≥ 0, Int.fract ((16 : ℝ) ^ n * (((-3 / 2 : ℚ) : ℝ) * x +
      ((1 / 3 : ℚ) : ℝ))) ∈ Ioo (15 / 16 : ℝ) 1 := by
  exact ((hitsOpenIntervals_late_rat_affine_iff x (-3 / 2) (1 / 3)
    (by norm_num)).mpr hx) (15 / 16) 1 (by norm_num) (by norm_num) (by norm_num) 0

-- A rational avoiding phase exercises the reverse direction without assuming density.
example : ¬ (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
    ∀ N : ℕ, ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * (1 / 3 : ℝ)) ∈ Ioo a b) := by
  intro h
  have hz := (hitsOpenIntervals_late_rat_affine_iff 0 1 (1 / 3) (by norm_num)).mp
    (by simpa only [Rat.cast_one, one_mul, Rat.cast_div, Rat.cast_ofNat, zero_add] using h)
  obtain ⟨n, _, hn⟩ := hz (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) 0
  norm_num at hn

end RationalAffineAudit

namespace ForcedEntryAudit

open PiDisjunctivity
-- Full exported contracts retain the signed-error premise and all visitation quantifiers.
example (u r : ℕ → ℝ)
    (hr : Filter.Tendsto r Filter.atTop (nhds 0))
    (hu : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, u n ∈ Set.Ioo a b) :
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, Int.fract (u n + r n) ∈ Set.Ioo a b :=
  hitsOpenIntervals_late_fract_add_of_tendsto_zero u r hr hu

example (u r : ℕ → ℝ)
    (hr : Filter.Tendsto r Filter.atTop (nhds 0)) :
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, Int.fract (u n + r n) ∈ Set.Ioo a b) ↔
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, Int.fract (u n) ∈ Set.Ioo a b) :=
  hitsOpenIntervals_late_fract_add_iff_of_tendsto_zero u r hr

example :
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, bbpRecurrence (n + 1) ∈ Set.Ioo a b) ↔
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo a b) :=
  bbpRecurrence_hitsOpenIntervals_late_iff_pi

example (N : ℕ) (e : ℝ) : bbpRawEntry N e 0 = e :=
  bbpRawEntry_zero N e

example (N : ℕ) (e : ℝ) (j : ℕ) :
    bbpRawEntry N e (j + 1) = 16 * bbpRawEntry N e j + bbpCoeff (N + j + 1) :=
  bbpRawEntry_succ N e j

example (N : ℕ) (e : ℝ) (j : ℕ) :
    bbpRawEntry N e j =
      (16 : ℝ) ^ j * (e + bbpTail N) - bbpTail (N + j) :=
  bbpRawEntry_eq_pow_mul_phase_sub_tail N e j

example (N j : ℕ) :
    Int.fract (bbpRawEntry N (bbpPartialSumRat N : ℝ) j) =
      bbpRecurrence (N + j + 1) :=
  fract_bbpRawEntry_partialSumRat N j

example (N : ℕ) (e : ℝ) :
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ M : ℕ, ∃ j ≥ M, Int.fract (bbpRawEntry N e j) ∈ Set.Ioo a b) ↔
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ M : ℕ, ∃ j ≥ M,
        Int.fract ((16 : ℝ) ^ j * (e + bbpTail N)) ∈ Set.Ioo a b) :=
  bbpRawEntry_hitsOpenIntervals_late_iff_phase N e

example (N : ℕ) (e : ℚ) :
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ M : ℕ, ∃ j ≥ M, Int.fract (bbpRawEntry N (e : ℝ) j) ∈ Set.Ioo a b) ↔
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ M : ℕ, ∃ n ≥ M, bbpRecurrence (n + 1) ∈ Set.Ioo a b) :=
  bbpRawEntry_hitsOpenIntervals_late_iff N e

-- The exposed definition denotes the complete future raw evolution.
example (N : ℕ) (e : ℝ) (j : ℕ) :
    bbpRawEntry N e j = (16 : ℝ) ^ j * (e - bbpPartialSum N) + bbpPartialSum (N + j) := rfl

/--
info: 'PiDisjunctivity.hitsOpenIntervals_late_fract_add_of_tendsto_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.hitsOpenIntervals_late_fract_add_of_tendsto_zero

/--
info: 'PiDisjunctivity.hitsOpenIntervals_late_fract_add_iff_of_tendsto_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.hitsOpenIntervals_late_fract_add_iff_of_tendsto_zero

/--
info: 'PiDisjunctivity.bbpRecurrence_hitsOpenIntervals_late_iff_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpRecurrence_hitsOpenIntervals_late_iff_pi

/--
info: 'PiDisjunctivity.bbpRawEntry_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpRawEntry_zero

/--
info: 'PiDisjunctivity.bbpRawEntry_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpRawEntry_succ

/--
info: 'PiDisjunctivity.bbpRawEntry_eq_pow_mul_phase_sub_tail' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpRawEntry_eq_pow_mul_phase_sub_tail

/--
info: 'PiDisjunctivity.fract_bbpRawEntry_partialSumRat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.fract_bbpRawEntry_partialSumRat

/--
info: 'PiDisjunctivity.bbpRawEntry_hitsOpenIntervals_late_iff_phase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpRawEntry_hitsOpenIntervals_late_iff_phase

/--
info: 'PiDisjunctivity.bbpRawEntry_hitsOpenIntervals_late_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpRawEntry_hitsOpenIntervals_late_iff

-- Anchor zero retains an arbitrary rational raw entry, without evaluating it.
example (e : ℚ) :
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ M : ℕ, ∃ j ≥ M, Int.fract (bbpRawEntry 0 (e : ℝ) j) ∈ Set.Ioo a b) ↔
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ M : ℕ, ∃ n ≥ M, bbpRecurrence (n + 1) ∈ Set.Ioo a b) :=
  bbpRawEntry_hitsOpenIntervals_late_iff 0 e

-- The inclusive original prefix tests the `N+j+1` recurrence offset explicitly.
example (N j : ℕ) :
    Int.fract (bbpRawEntry N (bbpPartialSumRat N : ℝ) j) =
      bbpRecurrence (N + j + 1) :=
  fract_bbpRawEntry_partialSumRat N j

example (N : ℕ) :
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ M : ℕ, ∃ j ≥ M, bbpRecurrence (N + j + 1) ∈ Set.Ioo a b) ↔
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ M : ℕ, ∃ n ≥ M, bbpRecurrence (n + 1) ∈ Set.Ioo a b) := by
  have h := bbpRawEntry_hitsOpenIntervals_late_iff N (bbpPartialSumRat N)
  simpa only [fract_bbpRawEntry_partialSumRat] using h

-- Both endpoint-adjacent open cells retain the selected arbitrary threshold.
example (N : ℕ) (e : ℚ) (M : ℕ)
    (hV : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ K : ℕ, ∃ n ≥ K, bbpRecurrence (n + 1) ∈ Set.Ioo a b) :
    (∃ j ≥ M, Int.fract (bbpRawEntry N (e : ℝ) j) ∈ Set.Ioo (0 : ℝ) (1 / 16)) ∧
    (∃ j ≥ M, Int.fract (bbpRawEntry N (e : ℝ) j) ∈ Set.Ioo (15 / 16 : ℝ) 1) := by
  have h := (bbpRawEntry_hitsOpenIntervals_late_iff N e).mpr hV
  exact ⟨h 0 (1 / 16) (by norm_num) (by norm_num) (by norm_num) M,
    h (15 / 16) 1 (by norm_num) (by norm_num) (by norm_num) M⟩

end ForcedEntryAudit

namespace DyadicGridAudit

open PiDisjunctivity

-- Complete exported types retain every nearby-anchor and sieve premise.

example (k N : ℕ) (hk : 0 < k)
    (hlo : 17 ^ k ≤ 8 * N) (hhi : 8 * N < 2 * 17 ^ k) :
    padicValRat 17 (bbpPartialSumRat N) = -(k : ℤ) :=
  bbpPartialSumRat_val17_nearby k N hk hlo hhi

example (k N : ℕ) (hk : 0 < k)
    (hlo : 17 ^ k ≤ 8 * N) (hhi : 8 * N < 2 * 17 ^ k) :
    multiplicity 17 (bbpPartialSumRat N).den = k :=
  bbpPartialSumRat_den_val17_nearby k N hk hlo hhi

example (k N : ℕ) (hk : 0 < k)
    (hlo : 17 ^ k ≤ 8 * N) (hhi : 8 * N < 2 * 17 ^ k) :
    ∃ M : ℕ, (bbpPartialSumRat N).den = 17 ^ k * M ∧ M.Coprime 34 ∧ 0 < M :=
  bbpPartialSumRat_den_decomposition17_nearby k N hk hlo hhi

example (d r N j : ℕ) (hd : 0 < d) (hr : 1 < r)
    (hcong : r ≡ 1 [MOD bbpCoverLcm (d + 1)])
    (hlo : 17 ^ (r + d) ≤ 8 * N) (hhi : 8 * N < 2 * 17 ^ (r + d)) :
    ∃ t : ℕ, Int.fract ((16 : ℝ) ^ t * (bbpPartialSumRat N : ℝ)) =
      Int.fract ((bbpPartialSumRat N : ℝ) + j / (17 : ℝ) ^ d) :=
  bbpNearby_prefix_grid d r N j hd hr hcong hlo hhi

example (d r N j : ℕ) (hd : 0 < d) (hr : 1 < r)
    (hcong : r ≡ 1 [MOD bbpCoverLcm (d + 1)])
    (hlo : 17 ^ (r + d) ≤ 8 * N) (hhi : 8 * N < 2 * 17 ^ (r + d)) :
    ∃ t < orderOf (16 : ZMod (bbpPartialSumRat N).den),
      Int.fract ((16 : ℝ) ^ t * (bbpPartialSumRat N : ℝ)) =
        Int.fract ((bbpPartialSumRat N : ℝ) + j / (17 : ℝ) ^ d) :=
  bbpNearby_prefix_grid_in_period d r N j hd hr hcong hlo hhi

example (d r N : ℕ) (hd : 0 < d) (hr : 1 < r)
    (hcong : r ≡ 1 [MOD bbpCoverLcm (d + 1)])
    (hlo : 17 ^ (r + d) ≤ 8 * N) (hhi : 8 * N < 2 * 17 ^ (r + d))
    (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    |(hexadecimalPrefixIcoCount (bbpPartialSumRat N : ℝ)
        (orderOf (16 : ZMod (bbpPartialSumRat N).den)) u v : ℝ) /
      (orderOf (16 : ZMod (bbpPartialSumRat N).den) : ℝ) - (v - u)| <
      1 / (17 : ℝ) ^ d :=
  bbpNearby_prefix_discrepancy d r N hd hr hcong hlo hhi u v hu huv hv

example (k : ℕ) (hk : 0 < k) :
    ∃ s : ℕ, 17 ^ k ≤ 8 * 2 ^ s ∧ 8 * 2 ^ s < 2 * 17 ^ k :=
  exists_dyadic_nearby_anchor k hk

example (d B : ℕ) (hd : 0 < d) :
    ∃ s r : ℕ, B < s ∧ 1 < r ∧ r ≡ 1 [MOD bbpCoverLcm (d + 1)] ∧
      17 ^ (r + d) ≤ 8 * 2 ^ s ∧ 8 * 2 ^ s < 2 * 17 ^ (r + d) :=
  bbpNearby_exists_dyadic_anchor d B hd

example (d B : ℕ) (hd : 0 < d) :
    ∃ s : ℕ, B < s ∧ ∀ j : ℕ, ∃ t : ℕ,
      Int.fract ((16 : ℝ) ^ t * (bbpPartialSumRat (2 ^ s) : ℝ)) =
        Int.fract ((bbpPartialSumRat (2 ^ s) : ℝ) + j / (17 : ℝ) ^ d) :=
  bbpNearby_arbitrarily_large_dyadic_grids d B hd

example (d B : ℕ) (hd : 0 < d) :
    ∃ s : ℕ, B < s ∧ ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      |(hexadecimalPrefixIcoCount (bbpPartialSumRat (2 ^ s) : ℝ)
          (orderOf (16 : ZMod (bbpPartialSumRat (2 ^ s)).den)) u v : ℝ) /
        (orderOf (16 : ZMod (bbpPartialSumRat (2 ^ s)).den) : ℝ) - (v - u)| <
        1 / (17 : ℝ) ^ d :=
  bbpNearby_arbitrarily_large_dyadic_discrepancy d B hd

example (w B : ℕ) :
    ∃ s : ℕ, B < s ∧ ∀ word : Fin w → Fin 16,
      ∃ t < orderOf (16 : ZMod (bbpPartialSumRat (2 ^ s)).den),
        ∀ i : Fin w, baseDigit 16 (bbpPartialSumRat (2 ^ s) : ℝ)
          (t + i.val) = (word i).val :=
  bbpNearby_arbitrarily_large_dyadic_words w B

/-- info: 'PiDisjunctivity.bbpPartialSumRat_val17_nearby' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bbpPartialSumRat_val17_nearby
/-- info: 'PiDisjunctivity.bbpPartialSumRat_den_val17_nearby' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bbpPartialSumRat_den_val17_nearby
/-- info: 'PiDisjunctivity.bbpPartialSumRat_den_decomposition17_nearby' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bbpPartialSumRat_den_decomposition17_nearby
/-- info: 'PiDisjunctivity.bbpNearby_prefix_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bbpNearby_prefix_grid
/-- info: 'PiDisjunctivity.bbpNearby_prefix_grid_in_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bbpNearby_prefix_grid_in_period
/-- info: 'PiDisjunctivity.bbpNearby_prefix_discrepancy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bbpNearby_prefix_discrepancy
/-- info: 'PiDisjunctivity.exists_dyadic_nearby_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_dyadic_nearby_anchor
/-- info: 'PiDisjunctivity.bbpNearby_exists_dyadic_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bbpNearby_exists_dyadic_anchor
/-- info: 'PiDisjunctivity.bbpNearby_arbitrarily_large_dyadic_grids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bbpNearby_arbitrarily_large_dyadic_grids
/-- info: 'PiDisjunctivity.bbpNearby_arbitrarily_large_dyadic_discrepancy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bbpNearby_arbitrarily_large_dyadic_discrepancy
/-- info: 'PiDisjunctivity.bbpNearby_arbitrarily_large_dyadic_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bbpNearby_arbitrarily_large_dyadic_words

-- Explicitly invoke grid translation at zero; do not discharge by choosing t=0.
example (d r N : ℕ) (hd : 0 < d) (hr : 1 < r)
    (hc : r ≡ 1 [MOD bbpCoverLcm (d + 1)])
    (hlo : 17 ^ (r + d) ≤ 8 * N) (hhi : 8 * N < 2 * 17 ^ (r + d)) :
    ∃ t : ℕ, Int.fract ((16 : ℝ) ^ t * (bbpPartialSumRat N : ℝ)) =
      Int.fract ((bbpPartialSumRat N : ℝ) + 0 / (17 : ℝ) ^ d) :=
by
  simpa only [Nat.cast_zero] using bbpNearby_prefix_grid d r N 0 hd hr hc hlo hhi

-- The full grid length wraps back around, still through the theorem.
example (d r N : ℕ) (hd : 0 < d) (hr : 1 < r)
    (hc : r ≡ 1 [MOD bbpCoverLcm (d + 1)])
    (hlo : 17 ^ (r + d) ≤ 8 * N) (hhi : 8 * N < 2 * 17 ^ (r + d)) :
    ∃ t : ℕ, Int.fract ((16 : ℝ) ^ t * (bbpPartialSumRat N : ℝ)) =
      Int.fract ((bbpPartialSumRat N : ℝ) + (17 ^ d : ℕ) / (17 : ℝ) ^ d) :=
  bbpNearby_prefix_grid d r N (17 ^ d) hd hr hc hlo hhi

-- The first and last grid cells consume the strict complete-period discrepancy.
example (d r N : ℕ) (hd : 0 < d) (hr : 1 < r)
    (hc : r ≡ 1 [MOD bbpCoverLcm (d + 1)])
    (hlo : 17 ^ (r + d) ≤ 8 * N) (hhi : 8 * N < 2 * 17 ^ (r + d)) :
    |(hexadecimalPrefixIcoCount (bbpPartialSumRat N : ℝ)
      (orderOf (16 : ZMod (bbpPartialSumRat N).den)) 0 (1 / (17 : ℝ)^d) : ℝ) /
      (orderOf (16 : ZMod (bbpPartialSumRat N).den) : ℝ) - (1 / (17 : ℝ)^d - 0)| <
      1 / (17 : ℝ)^d := by
  apply bbpNearby_prefix_discrepancy d r N hd hr hc hlo hhi
  · norm_num
  · positivity
  · simpa only [div_one] using (one_div_le_one_div_of_le
      (by norm_num : (0 : ℝ) < 1)
      (show (1 : ℝ) ≤ 17 ^ d from one_le_pow₀ (by norm_num : 1 ≤ (17 : ℝ))))

example (d r N : ℕ) (hd : 0 < d) (hr : 1 < r)
    (hc : r ≡ 1 [MOD bbpCoverLcm (d + 1)])
    (hlo : 17 ^ (r + d) ≤ 8 * N) (hhi : 8 * N < 2 * 17 ^ (r + d)) :
    |(hexadecimalPrefixIcoCount (bbpPartialSumRat N : ℝ)
      (orderOf (16 : ZMod (bbpPartialSumRat N).den)) (1 - 1 / (17 : ℝ)^d) 1 : ℝ) /
      (orderOf (16 : ZMod (bbpPartialSumRat N).den) : ℝ) - (1 - (1 - 1 / (17 : ℝ)^d))| <
      1 / (17 : ℝ)^d := by
  apply bbpNearby_prefix_discrepancy d r N hd hr hc hlo hhi
  · have h : 1 / (17 : ℝ)^d ≤ 1 := by
      simpa only [div_one] using (one_div_le_one_div_of_le
        (by norm_num : (0 : ℝ) < 1)
        (show (1 : ℝ) ≤ 17 ^ d from one_le_pow₀ (by norm_num : 1 ≤ (17 : ℝ))))
    linarith
  · have h : 0 ≤ 1 / (17 : ℝ)^d := by positivity
    linarith
  · norm_num

-- Empty words pass through the new arbitrarily-large dyadic theorem.
example (B : ℕ) : ∃ s : ℕ, B < s ∧ ∀ word : Fin 0 → Fin 16,
    ∃ t < orderOf (16 : ZMod (bbpPartialSumRat (2 ^ s)).den),
      ∀ i : Fin 0, baseDigit 16 (bbpPartialSumRat (2 ^ s) : ℝ) (t + i.val) = (word i).val :=
  bbpNearby_arbitrarily_large_dyadic_words 0 B

-- A symbolic all-last-digit word also retains its arbitrary length.
example (w B : ℕ) : ∃ s : ℕ, B < s ∧
    ∃ t < orderOf (16 : ZMod (bbpPartialSumRat (2 ^ s)).den),
      ∀ i : Fin w, baseDigit 16 (bbpPartialSumRat (2 ^ s) : ℝ) (t + i.val) = 15 := by
  obtain ⟨s, hs, hw⟩ := bbpNearby_arbitrarily_large_dyadic_words w B
  exact ⟨s, hs, hw (fun _ => 15)⟩

end DyadicGridAudit

section TailAsymptoticsAudit

open PiDisjunctivity PiDisjunctivity.BBPAsymptotics

example : ∀ (n : ℕ),
    bbpCoeff n = 6 / ((8 * (n : ℝ) + 1) * (8 * n + 4)) +
      4 / ((8 * (n : ℝ) + 1) * (8 * n + 5)) +
      5 / ((8 * (n : ℝ) + 1) * (8 * n + 6)) :=
  @PiDisjunctivity.BBPAsymptotics.bbpCoeff_eq_posFractions

example : ∀ (n : ℕ),
    0 < bbpCoeff n :=
  @PiDisjunctivity.BBPAsymptotics.bbpCoeff_pos

example : ∀ (n : ℕ),
    bbpCoeff n ≤ 15 / (8 * (n : ℝ) + 1) ^ 2 :=
  @PiDisjunctivity.BBPAsymptotics.bbpCoeff_le_quadratic

example : ∀ (n : ℕ),
    0 < bbpTail n :=
  @PiDisjunctivity.BBPAsymptotics.bbpTail_pos

example : ∀ (n : ℕ),
    bbpTail n ≤ 1 / (8 * (n : ℝ) + 9) ^ 2 :=
  @PiDisjunctivity.BBPAsymptotics.bbpTail_le_quadratic

example : ∀ (n : ℕ) (_hn : 0 < n),
    bbpTail n ≤ 1 / (64 * (n : ℝ) ^ 2) :=
  @PiDisjunctivity.BBPAsymptotics.bbpTail_le_mass_bound

example : ∀ (n : ℕ),
    bbpCoeff n =
      2 * (∫ t in (1 : ℝ)..4, 1 / (8 * (n : ℝ) + t) ^ 2) +
      (∫ t in (1 : ℝ)..5, 1 / (8 * (n : ℝ) + t) ^ 2) +
      (∫ t in (1 : ℝ)..6, 1 / (8 * (n : ℝ) + t) ^ 2) :=
  @PiDisjunctivity.BBPAsymptotics.bbpCoeff_eq_stieltjes

example : ∀ (N : ℕ),
    HasSum (stieltjesTerm (fun u => 1 / ((N : ℝ) + u) ^ 2)) (bbpTail N) :=
  @PiDisjunctivity.BBPAsymptotics.hasSum_bbpTail_stieltjes

example : ∀ (K : ℕ) (x : ℝ) (_hx : 0 ≤ x),
    1 / (1 + x) ^ 2 -
      ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * ((k : ℝ) + 1) * x ^ k =
    (-1 : ℝ) ^ K * x ^ K * (((K : ℝ) + 1) + (K : ℝ) * x) / (1 + x) ^ 2 :=
  @PiDisjunctivity.BBPAsymptotics.finite_inv_sq_remainder

example : ∀ (k : ℕ),
    numeratorMomentShift k 0 + ∑ i ∈ Finset.range k,
      (Nat.choose k i : ℝ) * (denomMoment (k - i) : ℝ) * numeratorMomentShift i 0 =
    (9 : ℝ) ^ k - (10 : ℝ) ^ k :=
  @PiDisjunctivity.BBPAsymptotics.numeratorMoment_recurrence

example : ∀ (k : ℕ),
    ∃ z : ℤ, numeratorMomentShift k 0 = (z : ℝ) :=
  @PiDisjunctivity.BBPAsymptotics.numeratorMoment_integer

example : ∀ (k : ℕ),
    HasSum (stieltjesTerm (fun u => u ^ k))
      (-numeratorMomentShift (k + 1) 0 / (((k : ℝ) + 1) * (8 : ℝ) ^ (k + 2))) :=
  @PiDisjunctivity.BBPAsymptotics.hasSum_moment

example : ∀ (k : ℕ),
    coefficient k = (-1 : ℝ) ^ (k + 1) * numeratorMomentShift (k + 1) 0 /
      (8 : ℝ) ^ (k + 2) :=
  @PiDisjunctivity.BBPAsymptotics.coefficient_eq_numeratorMoment

example : ∀ (k : ℕ),
    ∃ B : ℤ,
    coefficient k = (B : ℝ) / (8 : ℝ) ^ (k + 2) :=
  @PiDisjunctivity.BBPAsymptotics.coefficient_dyadic

example : ∀ (k : ℕ),
    0 < moment k :=
  @PiDisjunctivity.BBPAsymptotics.moment_pos

example : ∀ (k : ℕ),
    moment k < (Nat.factorial k : ℝ) :=
  @PiDisjunctivity.BBPAsymptotics.moment_lt_factorial

example : ∀ (N K : ℕ) (_hN : 0 < N),
    HasSum (stieltjesTerm (remainderKernel K N))
      ((-1 : ℝ) ^ K * (bbpTail N - correction K N)) :=
  @PiDisjunctivity.BBPAsymptotics.hasSum_remainder

example : ∀ (N K : ℕ) (_hN : 0 < N),
    0 < (-1 : ℝ) ^ K * (bbpTail N - correction K N) :=
  @PiDisjunctivity.BBPAsymptotics.remainder_pos

example : ∀ (N K : ℕ) (_hN : 0 < N),
    (-1 : ℝ) ^ K * (bbpTail N - correction K N) <
      (Nat.factorial (K + 1) : ℝ) / (N : ℝ) ^ (K + 2) :=
  @PiDisjunctivity.BBPAsymptotics.remainder_lt_factorial

/-- info: 'PiDisjunctivity.BBPAsymptotics.bbpCoeff_eq_posFractions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.bbpCoeff_eq_posFractions

/-- info: 'PiDisjunctivity.BBPAsymptotics.bbpCoeff_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.bbpCoeff_pos

/-- info: 'PiDisjunctivity.BBPAsymptotics.bbpCoeff_le_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.bbpCoeff_le_quadratic

/-- info: 'PiDisjunctivity.BBPAsymptotics.bbpTail_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.bbpTail_pos

/-- info: 'PiDisjunctivity.BBPAsymptotics.bbpTail_le_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.bbpTail_le_quadratic

/-- info: 'PiDisjunctivity.BBPAsymptotics.bbpTail_le_mass_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.bbpTail_le_mass_bound

/-- info: 'PiDisjunctivity.BBPAsymptotics.bbpCoeff_eq_stieltjes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.bbpCoeff_eq_stieltjes

/-- info: 'PiDisjunctivity.BBPAsymptotics.hasSum_bbpTail_stieltjes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.hasSum_bbpTail_stieltjes

/-- info: 'PiDisjunctivity.BBPAsymptotics.finite_inv_sq_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.finite_inv_sq_remainder

/-- info: 'PiDisjunctivity.BBPAsymptotics.numeratorMoment_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.numeratorMoment_recurrence

/-- info: 'PiDisjunctivity.BBPAsymptotics.numeratorMoment_integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.numeratorMoment_integer

/-- info: 'PiDisjunctivity.BBPAsymptotics.hasSum_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.hasSum_moment

/-- info: 'PiDisjunctivity.BBPAsymptotics.coefficient_eq_numeratorMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.coefficient_eq_numeratorMoment

/-- info: 'PiDisjunctivity.BBPAsymptotics.coefficient_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.coefficient_dyadic

/-- info: 'PiDisjunctivity.BBPAsymptotics.moment_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.moment_pos

/-- info: 'PiDisjunctivity.BBPAsymptotics.moment_lt_factorial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.moment_lt_factorial

/-- info: 'PiDisjunctivity.BBPAsymptotics.hasSum_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.hasSum_remainder

/-- info: 'PiDisjunctivity.BBPAsymptotics.remainder_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.remainder_pos

/-- info: 'PiDisjunctivity.BBPAsymptotics.remainder_lt_factorial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.remainder_lt_factorial

-- Explicit consumers instantiate the new theorem, including the tail's zero index.
example : 0 < bbpTail 0 := bbpTail_pos 0
example : bbpTail 0 ≤ (1 : ℝ) / 81 := by
  have h := bbpTail_le_quadratic 0
  norm_num at h ⊢
  exact h
example : bbpTail 1 ≤ (1 : ℝ) / 64 := by
  simpa using bbpTail_le_mass_bound 1 (by decide)
example : HasSum (stieltjesTerm (fun u => 1 / ((0 : ℝ) + u) ^ 2)) (bbpTail 0) :=
  by simpa only [Nat.cast_zero] using hasSum_bbpTail_stieltjes 0
example : ∃ z : ℤ, numeratorMomentShift 0 0 = (z : ℝ) := numeratorMoment_integer 0
example : ∃ z : ℤ, numeratorMomentShift 1 0 = (z : ℝ) := numeratorMoment_integer 1
example : 1 / (1 + (2 : ℝ)) ^ 2 -
    ∑ k ∈ Finset.range 3, (-1 : ℝ) ^ k * ((k : ℝ) + 1) * (2 : ℝ) ^ k =
    (-1 : ℝ) ^ 3 * (2 : ℝ) ^ 3 * (((3 : ℝ) + 1) + (3 : ℝ) * 2) / (1 + (2 : ℝ)) ^ 2 :=
  finite_inv_sq_remainder 3 2 (by norm_num)



example : 0 < bbpTail 1 := by
  have h := remainder_pos 1 0 (by decide)
  simpa only [pow_zero, correction, Finset.range_zero, Finset.sum_empty, sub_zero, one_mul] using h
example : 0 < correction 1 1 - bbpTail 1 := by
  have h := remainder_pos 1 1 (by decide)
  norm_num at h
  linarith
example : correction 1 1 - bbpTail 1 < 2 := by
  have h := remainder_lt_factorial 1 1 (by decide)
  norm_num at h
  linarith
example : HasSum (stieltjesTerm (fun u => u ^ 0))
    (-numeratorMomentShift 1 0 / ((0 + 1) * (8 : ℝ) ^ 2)) := by
  simpa only [Nat.cast_zero] using hasSum_moment 0
example : ∃ B : ℤ, coefficient 0 = (B : ℝ) / (8 : ℝ) ^ 2 := coefficient_dyadic 0
example : ∃ B : ℤ, coefficient 1 = (B : ℝ) / (8 : ℝ) ^ 3 := coefficient_dyadic 1


-- Definition bodies are visible to a separate importing consumer.
example (k : ℕ) : moment k = ∑' r : ℕ, stieltjesTerm (fun u => u ^ k) r := rfl
example (k : ℕ) : coefficient k = (-1 : ℝ) ^ k * ((k : ℝ) + 1) * moment k := rfl
example (K N : ℕ) : correction K N = ∑ k ∈ Finset.range K, coefficient k / (N : ℝ) ^ (k + 2) := rfl

end TailAsymptoticsAudit

section DyadicTailShadowAudit

open PiDisjunctivity PiDisjunctivity.BBPAsymptotics

example : ∀ (N K : ℕ) (_hN : 0 < N),
    ∃ z : ℤ, (8 * (N : ℝ)) ^ (K + 1) * correction K N = (z : ℝ) :=
  @PiDisjunctivity.BBPAsymptotics.correction_integer

example : ∀ (s h : ℕ) (_hh : 1 ≤ h),
    ∃ (z : ℤ) (δ : ℝ),
      (16 : ℝ) ^ (h * (s + 3)) * bbpTail (2 ^ s) = (z : ℝ) - δ ∧
      0 < δ ∧ δ < (8 : ℝ) ^ (4 * h) * (Nat.factorial (4 * h) : ℝ) / (2 : ℝ) ^ s :=
  @PiDisjunctivity.BBPAsymptotics.dyadic_tail_cancellation

example : ∀ (s h : ℕ) (_hs : 32 ≤ s) (_hh : 1 ≤ h)
    (_hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊),
    ∃ (z : ℤ) (δ : ℝ), (16 : ℝ) ^ (h * (s + 3)) * bbpTail (2 ^ s) = (z : ℝ) - δ ∧
      0 < δ ∧ δ < (2 : ℝ) ^ (-(s : ℝ) / 2) :=
  @PiDisjunctivity.BBPAsymptotics.dyadic_tail_shadow_base

example : ∀ (s h v : ℕ) (_hs : 32 ≤ s) (_hh : 1 ≤ h)
    (_hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊) (_hv : v ≤ s / 16),
    ∃ (z : ℤ) (ε : ℝ),
      (16 : ℝ) ^ (h * (s + 3) + v) * bbpTail (2 ^ s) = (z : ℝ) - ε ∧
      0 < ε ∧ ε < (2 : ℝ) ^ (-(s : ℝ) / 4) :=
  @PiDisjunctivity.BBPAsymptotics.dyadic_tail_shadow

example : ∀ (s : ℕ) (_hs : 128 ≤ s),
    1 ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊ :=
  @PiDisjunctivity.BBPAsymptotics.dyadic_shadow_h_one_admissible

example : ∀ (s v : ℕ) (_hs : 128 ≤ s) (_hv : v ≤ s / 16),
    ∃ (z : ℤ) (ε : ℝ),
      (16 : ℝ) ^ (s + 3 + v) * bbpTail (2 ^ s) = (z : ℝ) - ε ∧
      0 < ε ∧ ε < (2 : ℝ) ^ (-(s : ℝ) / 4) :=
  @PiDisjunctivity.BBPAsymptotics.dyadic_tail_shadow_first_block

/-- info: 'PiDisjunctivity.BBPAsymptotics.correction_integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.correction_integer

/-- info: 'PiDisjunctivity.BBPAsymptotics.dyadic_tail_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.dyadic_tail_cancellation

/-- info: 'PiDisjunctivity.BBPAsymptotics.dyadic_tail_shadow_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.dyadic_tail_shadow_base

/-- info: 'PiDisjunctivity.BBPAsymptotics.dyadic_tail_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.dyadic_tail_shadow

/-- info: 'PiDisjunctivity.BBPAsymptotics.dyadic_shadow_h_one_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.dyadic_shadow_h_one_admissible

/-- info: 'PiDisjunctivity.BBPAsymptotics.dyadic_tail_shadow_first_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.dyadic_tail_shadow_first_block

-- Explicitly instantiate the clearing theorem at the empty-correction boundary.
example : ∃ z : ℤ, (8 * (1 : ℝ)) ^ (0 + 1) * correction 0 1 = (z : ℝ) :=
  by simpa only [Nat.cast_one] using correction_integer 1 0 (by decide)
-- The pre-log result permits the smallest natural dyadic exponent and h=1.
example : ∃ (z : ℤ) (δ : ℝ),
    (16 : ℝ) ^ (1 * (0 + 3)) * bbpTail (2 ^ 0) = (z : ℝ) - δ ∧
    0 < δ ∧ δ < (8 : ℝ) ^ (4 * 1) * (Nat.factorial (4 * 1) : ℝ) / (2 : ℝ) ^ 0 :=
  dyadic_tail_cancellation 0 1 (by decide)

private theorem shadow_h_one_admissible_128 :
    1 ≤ ⌊(128 : ℝ) / (16 * Real.logb 2 ((128 : ℝ) + 2))⌋₊ :=
  dyadic_shadow_h_one_admissible 128 (by decide)

-- Nonvacuous h=1, and v=8 is exactly the allowed upper endpoint for s=128.
-- No actual tail value is evaluated: this consumes the universal theorem.
example : ∃ (z : ℤ) (ε : ℝ),
    (16 : ℝ) ^ (1 * (128 + 3) + 8) * bbpTail (2 ^ 128) = (z : ℝ) - ε ∧
    0 < ε ∧ ε < (2 : ℝ) ^ (-(128 : ℝ) / 4) :=
  dyadic_tail_shadow 128 1 8 (by decide) (by decide) shadow_h_one_admissible_128 (by decide)
example : ∃ (z : ℤ) (δ : ℝ),
    (16 : ℝ) ^ (1 * (128 + 3)) * bbpTail (2 ^ 128) = (z : ℝ) - δ ∧
    0 < δ ∧ δ < (2 : ℝ) ^ (-(128 : ℝ) / 2) :=
  dyadic_tail_shadow_base 128 1 (by decide) (by decide) shadow_h_one_admissible_128

example : 1 ≤ ⌊(128 : ℝ) / (16 * Real.logb 2 ((128 : ℝ) + 2))⌋₊ :=
  dyadic_shadow_h_one_admissible 128 (by decide)
example : ∃ (z : ℤ) (ε : ℝ),
    (16 : ℝ) ^ (128 + 3 + 8) * bbpTail (2 ^ 128) = (z : ℝ) - ε ∧
    0 < ε ∧ ε < (2 : ℝ) ^ (-(128 : ℝ) / 4) :=
  dyadic_tail_shadow_first_block 128 8 (by decide) (by decide)


end DyadicTailShadowAudit

section DyadicComparisonAudit

open PiDisjunctivity PiDisjunctivity.BBPAsymptotics

example : ∀ (d B : ℕ) (_hd : 0 < d),
    ∃ s : ℕ, B < s ∧ 128 ≤ s ∧
      0 < orderOf (16 : ZMod (bbpPartialSumRat (2 ^ s)).den) ∧
      (∀ m : ℕ, ∃ t < orderOf (16 : ZMod (bbpPartialSumRat (2 ^ s)).den),
        Int.fract ((16 : ℝ) ^ t * (bbpPartialSumRat (2 ^ s) : ℝ)) =
          Int.fract ((bbpPartialSumRat (2 ^ s) : ℝ) + m / (17 : ℝ) ^ d)) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        |(hexadecimalPrefixIcoCount (bbpPartialSumRat (2 ^ s) : ℝ)
            (orderOf (16 : ZMod (bbpPartialSumRat (2 ^ s)).den)) u v : ℝ) /
          (orderOf (16 : ZMod (bbpPartialSumRat (2 ^ s)).den) : ℝ) - (v - u)| <
          1 / (17 : ℝ) ^ d) ∧
      (∀ h v : ℕ, 1 ≤ h →
        h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊ → v ≤ s / 16 →
        ∃ (z : ℤ) (ε : ℝ),
          (16 : ℝ) ^ (h * (s + 3) + v) * bbpTail (2 ^ s) = (z : ℝ) - ε ∧
          0 < ε ∧ ε < (2 : ℝ) ^ (-(s : ℝ) / 4)) :=
  @PiDisjunctivity.BBPAsymptotics.arbitrarily_large_dyadic_grid_shadows

example : ∀ (s h v j : ℕ)
    (_hs : 32 ≤ s) (_hh : 1 ≤ h)
    (_hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊)
    (_hv : v ≤ s / 16) (_hj : j = h * (s + 3) + v)
    (a b : ℝ) (_ha : 0 ≤ a) (_hab : a < b) (_hb : b ≤ 1)
    (_hvisit : Int.fract ((16 : ℝ) ^ j * (bbpPartialSumRat (2 ^ s) : ℝ)) ∈
      Set.Ioo (a + dyadicShadowError s) b),
    bbpRecurrence (2 ^ s + j + 1) ∈ Set.Ioo a b :=
  @PiDisjunctivity.BBPAsymptotics.dyadic_frozen_prefix_hit_transfer

/-- info: 'PiDisjunctivity.BBPAsymptotics.arbitrarily_large_dyadic_grid_shadows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.arbitrarily_large_dyadic_grid_shadows

/-- info: 'PiDisjunctivity.BBPAsymptotics.dyadic_frozen_prefix_hit_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.dyadic_frozen_prefix_hit_transfer

-- The same existential witness supplies a grid translate, discrepancy, and a nonempty shadow block.
-- This does not assert that the grid time t is a selected shadow time.
example : ∃ s : ℕ, 127 < s ∧ 128 ≤ s ∧
    (∃ t < orderOf (16 : ZMod (bbpPartialSumRat (2 ^ s)).den),
      Int.fract ((16 : ℝ) ^ t * (bbpPartialSumRat (2 ^ s) : ℝ)) =
        Int.fract ((bbpPartialSumRat (2 ^ s) : ℝ) + 1 / (17 : ℝ))) ∧
    (|(hexadecimalPrefixIcoCount (bbpPartialSumRat (2 ^ s) : ℝ)
        (orderOf (16 : ZMod (bbpPartialSumRat (2 ^ s)).den)) 0 (1 / 2) : ℝ) /
      (orderOf (16 : ZMod (bbpPartialSumRat (2 ^ s)).den) : ℝ) - (1 / 2)| < 1 / (17 : ℝ)) ∧
    (∃ (z : ℤ) (ε : ℝ), (16 : ℝ) ^ (s + 3) * bbpTail (2 ^ s) = (z : ℝ) - ε ∧
      0 < ε ∧ ε < (2 : ℝ) ^ (-(s : ℝ) / 4)) := by
  obtain ⟨s, hs, hs128, _hP, hgrid, hdisc, hshadow⟩ :=
    arbitrarily_large_dyadic_grid_shadows 1 127 (by decide)
  refine ⟨s, hs, hs128, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_one, pow_one] using hgrid 1
  · simpa only [pow_one, sub_zero] using hdisc 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  · simpa only [one_mul, add_zero] using
      hshadow 1 0 (by decide) (dyadic_shadow_h_one_admissible s hs128) (by omega)

-- Concrete selected endpoint, retaining the unproved hit premise and the n+1 recurrence offset.
example
    (hvisit : Int.fract ((16 : ℝ) ^ 139 * (bbpPartialSumRat (2 ^ 128) : ℝ)) ∈
      Set.Ioo ((1 : ℝ) / 4 + dyadicShadowError 128) (1 / 2)) :
    bbpRecurrence (2 ^ 128 + 139 + 1) ∈ Set.Ioo ((1 : ℝ) / 4) (1 / 2) := by
  exact dyadic_frozen_prefix_hit_transfer 128 1 8 139 (by decide) (by decide)
    (dyadic_shadow_h_one_admissible 128 (by decide)) (by decide) (by decide)
    (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) hvisit

example (s : ℕ) : dyadicShadowError s =
    (2 : ℝ) ^ (-(s : ℝ) / 4) + 1 / (64 * ((2 : ℝ) ^ s) ^ 2) := by
  simp only [dyadicShadowError, Nat.cast_pow, Nat.cast_ofNat]


-- Endpoint target (0,1) still consumes the conditional transfer theorem.
example
    (hvisit : Int.fract ((16 : ℝ) ^ 139 * (bbpPartialSumRat (2 ^ 128) : ℝ)) ∈
      Set.Ioo (dyadicShadowError 128) 1) :
    bbpRecurrence (2 ^ 128 + 139 + 1) ∈ Set.Ioo (0 : ℝ) 1 := by
  apply dyadic_frozen_prefix_hit_transfer 128 1 8 139 (by decide) (by decide)
    (dyadic_shadow_h_one_admissible 128 (by decide)) (by decide) (by decide)
    0 1 (by norm_num) (by norm_num) (by norm_num)
  simpa only [zero_add] using hvisit

example : ∀ (s h v j : ℕ)
    (_hs : 32 ≤ s) (_hh : 1 ≤ h)
    (_hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊)
    (_hv : v ≤ s / 16) (_hj : j = h * (s + 3) + v)
    (a b : ℝ) (_ha : 0 ≤ a) (_hab : a < b) (_hb : b ≤ 1)
    (_hvisit : Int.fract ((16 : ℝ) ^ j * (bbpPartialSumRat (2 ^ s) : ℝ)) ∈
      Set.Ioo (a + dyadicShadowError s) b),
    Int.fract ((16 : ℝ) ^ (2 ^ s + j) * Real.pi) ∈ Set.Ioo a b :=
  @PiDisjunctivity.BBPAsymptotics.dyadic_pi_orbit_hit_of_frozen_prefix

example : ∀ (s h v j : ℕ)
    (_hs : 32 ≤ s) (_hh : 1 ≤ h)
    (_hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊)
    (_hv : v ≤ s / 16) (_hj : j = h * (s + 3) + v)
    (a b : ℝ) (_ha : 0 ≤ a) (_hb : b ≤ 1)
    (_hrec : bbpRecurrence (2 ^ s + j + 1) ∈
      Set.Ioo (a + dyadicShadowError s) (b - dyadicShadowError s)),
    Int.fract ((16 : ℝ) ^ j * (bbpPartialSumRat (2 ^ s) : ℝ)) ∈
      Set.Ioo (a + dyadicShadowError s) b :=
  @PiDisjunctivity.BBPAsymptotics.dyadic_frozen_prefix_hit_of_recurrence_margin

example : ∀ (s h v j : ℕ)
    (_hs : 32 ≤ s) (_hh : 1 ≤ h)
    (_hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊)
    (_hv : v ≤ s / 16) (_hj : j = h * (s + 3) + v)
    (a b : ℝ) (_ha : 0 ≤ a) (_hb : b ≤ 1)
    (_horbit : Int.fract ((16 : ℝ) ^ (2 ^ s + j) * Real.pi) ∈
      Set.Ioo (a + dyadicShadowError s) (b - (2 : ℝ) ^ (-(s : ℝ) / 4))),
    Int.fract ((16 : ℝ) ^ j * (bbpPartialSumRat (2 ^ s) : ℝ)) ∈
      Set.Ioo (a + dyadicShadowError s) b :=
  @PiDisjunctivity.BBPAsymptotics.dyadic_frozen_prefix_hit_of_pi_orbit_margin

example :
    ((∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ B : ℕ, ∃ s h v : ℕ, B < s ∧ 32 ≤ s ∧ 1 ≤ h ∧
        h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊ ∧ v ≤ s / 16 ∧
        Int.fract ((16 : ℝ) ^ (h * (s + 3) + v) * (bbpPartialSumRat (2 ^ s) : ℝ)) ∈
          Set.Ioo (a + dyadicShadowError s) b) ↔
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ B : ℕ, ∃ s h v : ℕ, B < s ∧ 32 ≤ s ∧ 1 ≤ h ∧
        h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊ ∧ v ≤ s / 16 ∧
        bbpRecurrence (2 ^ s + (h * (s + 3) + v) + 1) ∈ Set.Ioo a b)) :=
  @PiDisjunctivity.BBPAsymptotics.dyadic_frozen_prefix_placement_iff_sparse_recurrence

example :
    ((∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ B : ℕ, ∃ s h v : ℕ, B < s ∧ 32 ≤ s ∧ 1 ≤ h ∧
        h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊ ∧ v ≤ s / 16 ∧
        Int.fract ((16 : ℝ) ^ (h * (s + 3) + v) * (bbpPartialSumRat (2 ^ s) : ℝ)) ∈
          Set.Ioo (a + dyadicShadowError s) b) ↔
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ B : ℕ, ∃ s h v : ℕ, B < s ∧ 32 ≤ s ∧ 1 ≤ h ∧
        h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊ ∧ v ≤ s / 16 ∧
        Int.fract ((16 : ℝ) ^ (2 ^ s + (h * (s + 3) + v)) * Real.pi) ∈ Set.Ioo a b)) :=
  @PiDisjunctivity.BBPAsymptotics.dyadic_frozen_prefix_placement_iff_sparse_pi_orbit

example :
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ B : ℕ, ∃ s h v : ℕ, B < s ∧ 32 ≤ s ∧ 1 ≤ h ∧
        h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊ ∧ v ≤ s / 16 ∧
        Int.fract ((16 : ℝ) ^ (h * (s + 3) + v) * (bbpPartialSumRat (2 ^ s) : ℝ)) ∈
          Set.Ioo (a + dyadicShadowError s) b) →
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, bbpRecurrence (n + 1) ∈ Set.Ioo a b) :=
  @PiDisjunctivity.BBPAsymptotics.bbpRecurrence_hitsOpenIntervals_late_of_dyadic_prefix_placement

/-- info: 'PiDisjunctivity.BBPAsymptotics.dyadic_pi_orbit_hit_of_frozen_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.dyadic_pi_orbit_hit_of_frozen_prefix

/-- info: 'PiDisjunctivity.BBPAsymptotics.dyadic_frozen_prefix_hit_of_recurrence_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.dyadic_frozen_prefix_hit_of_recurrence_margin

/-- info: 'PiDisjunctivity.BBPAsymptotics.dyadic_frozen_prefix_hit_of_pi_orbit_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.dyadic_frozen_prefix_hit_of_pi_orbit_margin

/-- info: 'PiDisjunctivity.BBPAsymptotics.dyadic_frozen_prefix_placement_iff_sparse_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.dyadic_frozen_prefix_placement_iff_sparse_recurrence

/-- info: 'PiDisjunctivity.BBPAsymptotics.dyadic_frozen_prefix_placement_iff_sparse_pi_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.dyadic_frozen_prefix_placement_iff_sparse_pi_orbit

/-- info: 'PiDisjunctivity.BBPAsymptotics.bbpRecurrence_hitsOpenIntervals_late_of_dyadic_prefix_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.bbpRecurrence_hitsOpenIntervals_late_of_dyadic_prefix_placement

-- Concrete boundary instantiations for the forward pure-orbit and reverse pointwise transfers
-- at s = 128, h = 1, v = 8, j = 139, including endpoint targets (0, 1) and explicit
-- recurrence/orbit index offset n + 1 vs. n.
example
    (hvisit : Int.fract ((16 : ℝ) ^ 139 * (bbpPartialSumRat (2 ^ 128) : ℝ)) ∈
      Set.Ioo (dyadicShadowError 128) 1) :
    Int.fract ((16 : ℝ) ^ (2 ^ 128 + 139) * Real.pi) ∈ Set.Ioo (0 : ℝ) 1 := by
  apply dyadic_pi_orbit_hit_of_frozen_prefix 128 1 8 139 (by decide) (by decide)
    (dyadic_shadow_h_one_admissible 128 (by decide)) (by decide) (by decide)
    0 1 (by norm_num) (by norm_num) (by norm_num)
  simpa only [zero_add] using hvisit

example
    (hrec : bbpRecurrence (2 ^ 128 + 139 + 1) ∈
      Set.Ioo (dyadicShadowError 128) (1 - dyadicShadowError 128)) :
    Int.fract ((16 : ℝ) ^ 139 * (bbpPartialSumRat (2 ^ 128) : ℝ)) ∈
      Set.Ioo (dyadicShadowError 128) 1 := by
  simpa only [zero_add] using
    dyadic_frozen_prefix_hit_of_recurrence_margin 128 1 8 139 (by decide) (by decide)
      (dyadic_shadow_h_one_admissible 128 (by decide)) (by decide) (by decide)
      0 1 (by norm_num) (by norm_num) (by simpa only [zero_add] using hrec)

example
    (horb : Int.fract ((16 : ℝ) ^ (2 ^ 128 + 139) * Real.pi) ∈
      Set.Ioo ((1 : ℝ) / 4 + dyadicShadowError 128) (3 / 4 - (2 : ℝ) ^ (-(128 : ℝ) / 4))) :
    Int.fract ((16 : ℝ) ^ 139 * (bbpPartialSumRat (2 ^ 128) : ℝ)) ∈
      Set.Ioo ((1 : ℝ) / 4 + dyadicShadowError 128) (3 / 4) :=
  dyadic_frozen_prefix_hit_of_pi_orbit_margin 128 1 8 139 (by decide) (by decide)
    (dyadic_shadow_h_one_admissible 128 (by decide)) (by decide) (by decide)
    (1 / 4) (3 / 4) (by norm_num) (by norm_num) horb

end DyadicComparisonAudit


namespace ShiftedTailMomentsAudit
open PiDisjunctivity.BBPAsymptotics

-- The exported finite translation retains signed shifts and the actual raw moments.
example : ∀ (k : ℕ) (D : ℤ), shiftedNumeratorMoment k D =
    ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) *
      (8 * (D : ℝ)) ^ (k - i) * (-1 : ℝ) ^ i * numeratorMomentShift i 0 :=
  @shiftedNumeratorMoment_eq_binomial

example : ∀ (k : ℕ) (D : ℤ), ∃ z : ℤ, shiftedNumeratorMoment k D = (z : ℝ) :=
  @shiftedNumeratorMoment_integer

example : ∀ (k : ℕ) (D : ℤ),
    HasSum (shiftedNumeratorTerm k D) (shiftedNumeratorMoment k D) :=
  @hasSum_shiftedNumeratorMoment

-- This boundary consumes summability rather than simplifying a constant series away.
example (D : ℤ) : HasSum (shiftedNumeratorTerm 0 D) (0 : ℝ) := by
  simpa only [shiftedNumeratorMoment_zero] using hasSum_shiftedNumeratorMoment 0 D

-- Negative shifts and the offset-dependent second coefficient exercise the new contract.
example : HasSum (shiftedNumeratorTerm 2 (-1)) (-39 : ℝ) := by
  have h := hasSum_shiftedNumeratorMoment 2 (-1)
  rw [shiftedNumeratorMoment_two] at h
  norm_num at h
  exact h

example (D : ℤ) : HasSum
    (fun r : ℕ => (4 * (8 * (D : ℝ) - (8 * (r : ℝ) + 9)) ^ 2 -
      2 * (8 * (D : ℝ) - (8 * (r : ℝ) + 12)) ^ 2 -
      (8 * (D : ℝ) - (8 * (r : ℝ) + 13)) ^ 2 -
      (8 * (D : ℝ) - (8 * (r : ℝ) + 14)) ^ 2) / (16 : ℝ) ^ (r + 1))
    (16 * (D : ℝ) - 23) := by
  have h := hasSum_shiftedNumeratorMoment 2 D
  rw [shiftedNumeratorMoment_two] at h
  convert h using 1
  funext r
  simp only [shiftedNumeratorTerm, bbpMomentNumerator, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat]

-- Odd order makes reversal of the translated power base visible in the source-form audit.
example (D : ℤ) : HasSum
    (fun r : ℕ => (4 * (8 * (D : ℝ) - (8 * (r : ℝ) + 9)) -
      2 * (8 * (D : ℝ) - (8 * (r : ℝ) + 12)) -
      (8 * (D : ℝ) - (8 * (r : ℝ) + 13)) -
      (8 * (D : ℝ) - (8 * (r : ℝ) + 14))) / (16 : ℝ) ^ (r + 1))
    (1 : ℝ) := by
  have h := hasSum_shiftedNumeratorMoment 1 D
  rw [shiftedNumeratorMoment_one] at h
  convert h using 1
  funext r
  simp only [shiftedNumeratorTerm, bbpMomentNumerator, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, pow_one]

/-- info: 'PiDisjunctivity.BBPAsymptotics.hasSum_numeratorMomentShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.hasSum_numeratorMomentShift

/-- info: 'PiDisjunctivity.BBPAsymptotics.shiftedNumeratorTerm_binomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shiftedNumeratorTerm_binomial

/-- info: 'PiDisjunctivity.BBPAsymptotics.shiftedNumeratorMoment_eq_binomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shiftedNumeratorMoment_eq_binomial

/-- info: 'PiDisjunctivity.BBPAsymptotics.shiftedNumeratorMoment_integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shiftedNumeratorMoment_integer

/-- info: 'PiDisjunctivity.BBPAsymptotics.hasSum_shiftedNumeratorMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.hasSum_shiftedNumeratorMoment

/-- info: 'PiDisjunctivity.BBPAsymptotics.shiftedNumeratorMoment_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shiftedNumeratorMoment_zero

/-- info: 'PiDisjunctivity.BBPAsymptotics.shiftedNumeratorMoment_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shiftedNumeratorMoment_one

/-- info: 'PiDisjunctivity.BBPAsymptotics.shiftedNumeratorMoment_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shiftedNumeratorMoment_two

end ShiftedTailMomentsAudit


namespace ShiftedTailExpansionAudit
open PiDisjunctivity PiDisjunctivity.BBPAsymptotics

example : ∀ (K N D : ℕ), 0 < N → D ≤ N →
    bbpTail (N - D) = shiftedTailCorrection K N D + shiftedTailRemainder K N D :=
  @shiftedTail_expansion

example : ∀ (K N D : ℕ), 0 < N → D ≤ N →
    HasSum (shiftedTailRemainderTerm K N D) (shiftedTailRemainder K N D) :=
  @hasSum_shiftedTailRemainder

example : ∀ (K N D : ℕ), 0 < N → 2 * D ≤ N →
    |shiftedTailRemainder K N D| ≤
      2 * (8 * ((D : ℝ) + K + 2)) ^ K / (8 * (N : ℝ)) ^ (K + 1) :=
  @shiftedTail_remainder_bound

example : ∀ (K N D E : ℕ), 0 < N → 2 * D ≤ N →
    |(16 : ℝ) ^ E * shiftedTailRemainder K N D| ≤
      2 * (16 : ℝ) ^ E * (8 * ((D : ℝ) + K + 2)) ^ K /
        (8 * (N : ℝ)) ^ (K + 1) :=
  @shiftedTail_remainder_scaled_bound

-- The equality allows the endpoint D=N; the error bound has the stronger half-anchor premise.
example : bbpTail 0 = shiftedTailCorrection 3 2 2 + shiftedTailRemainder 3 2 2 :=
  shiftedTail_expansion 3 2 2 (by decide) (by decide)

-- Zero order still consumes the exact tail-expansion theorem.
example (N D : ℕ) (hN : 0 < N) (hD : D ≤ N) :
    shiftedTailRemainder 0 N D = bbpTail (N - D) := by
  have h := shiftedTail_expansion 0 N D hN hD
  simpa only [shiftedTailCorrection, Finset.range_zero, Finset.sum_empty, zero_add] using h.symm

-- Explicit original coefficient index and low-order raw numerator check the physical shift.
example : bbpCoeff 2 / (16 : ℝ) =
    (15 : ℝ) / 4096 + shiftedTailRemainderTerm 2 2 1 0 := by
  have h := shiftedTail_term_expansion 2 2 1 0 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, shiftedNumeratorTerm, bbpMomentNumerator] at h
  exact h

-- The first shift-dependent moment is consumed in an actual tail equality.
example : bbpTail 1 = (9 : ℝ) / 4096 + shiftedTailRemainder 3 2 1 := by
  have h := shiftedTail_expansion 3 2 1 (by decide) (by decide)
  norm_num [shiftedTailCorrection, Finset.sum_range_succ,
    shiftedNumeratorMoment_zero, shiftedNumeratorMoment_one,
    shiftedNumeratorMoment_two] at h
  exact h

example (K N D : ℕ) (hN : 0 < N) (hD : 2 * D ≤ N) :
    HasSum (shiftedTailRemainderTerm K N D) (shiftedTailRemainder K N D) :=
  hasSum_shiftedTailRemainder K N D hN (by omega)

/-- info: 'PiDisjunctivity.BBPAsymptotics.shiftedTail_term_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shiftedTail_term_expansion

/-- info: 'PiDisjunctivity.BBPAsymptotics.shiftedTail_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shiftedTail_expansion

/-- info: 'PiDisjunctivity.BBPAsymptotics.hasSum_shiftedTailRemainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.hasSum_shiftedTailRemainder

/-- info: 'PiDisjunctivity.BBPAsymptotics.shiftedTail_remainder_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shiftedTail_remainder_bound

/-- info: 'PiDisjunctivity.BBPAsymptotics.shiftedTail_remainder_scaled_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shiftedTail_remainder_scaled_bound

end ShiftedTailExpansionAudit


namespace ShiftedTailSignsAudit
open PiDisjunctivity PiDisjunctivity.BBPAsymptotics

example : ∀ (K N r : ℕ), 0 < K → Even K → 0 < N →
    shiftedTailRemainderTerm K N 1 r < 0 := @shiftedTailRemainderTerm_one_lt_zero

example : ∀ (K N : ℕ), 0 < K → Even K → 0 < N →
    shiftedTailRemainder K N 1 < 0 := @shiftedTailRemainder_one_lt_zero

example : ∀ (K N D : ℕ), 2 ≤ K → K + 5 ≤ D → 2 * D ≤ N →
    1 / (8 * (N : ℝ)) ^ (K + 1) ≤ shiftedTailRemainder K N D :=
  @shiftedTailRemainder_lower

-- Minimal negative order and anchor include the equality endpoint D=N.
example : shiftedTailRemainderTerm 2 1 1 0 < 0 :=
  shiftedTailRemainderTerm_one_lt_zero 2 1 0 (by decide) (by decide) (by decide)
example : shiftedTailRemainder 2 1 1 < 0 :=
  shiftedTailRemainder_one_lt_zero 2 1 (by decide) (by decide) (by decide)

-- Both shift and half-anchor premises are equalities; odd order is also allowed.
example : 1 / (8 * (14 : ℝ)) ^ 3 ≤ shiftedTailRemainder 2 14 7 :=
  shiftedTailRemainder_lower 2 14 7 (by decide) (by decide) (by decide)
example : 1 / (8 * (16 : ℝ)) ^ 4 ≤ shiftedTailRemainder 3 16 8 :=
  shiftedTailRemainder_lower 3 16 8 (by decide) (by decide) (by decide)

/-- info: 'PiDisjunctivity.BBPAsymptotics.shiftedTailRemainderTerm_one_lt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shiftedTailRemainderTerm_one_lt_zero

/-- info: 'PiDisjunctivity.BBPAsymptotics.shiftedTailRemainder_one_lt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shiftedTailRemainder_one_lt_zero

/-- info: 'PiDisjunctivity.BBPAsymptotics.shiftedTailRemainder_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shiftedTailRemainder_lower

end ShiftedTailSignsAudit

namespace ShiftedTailShadowAudit
open PiDisjunctivity PiDisjunctivity.BBPAsymptotics

example : ∀ (s K D E : ℕ), (s + 3) * K ≤ 4 * E →
    ∃ z : ℤ, (16 : ℝ) ^ E * shiftedTailCorrection K (2 ^ s) D = (z : ℝ) :=
  @shiftedTailCorrection_dyadic_integer

example : ∀ (s h v : ℕ), 512 ≤ s →
    h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊ → v ≤ s / 16 →
    |(16 : ℝ) ^ (h * (s + 3) + v + 1) * shiftedTailRemainder (4 * h) (2 ^ s) 1| ≤
        (2 : ℝ) ^ (-(s : ℝ) / 8) ∧
    |(16 : ℝ) ^ (h * (s + 3) + v + (s / 2 + 2)) *
        shiftedTailRemainder (4 * h + 2) (2 ^ s) (s / 2 + 2)| ≤
        (2 : ℝ) ^ (-(s : ℝ) / 4) := @shifted_endpoint_absolute_bounds

example : ∀ (s h v : ℕ), 512 ≤ s → 1 ≤ h →
    h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊ → v ≤ s / 16 →
    ∃ (z₁ z₂ : ℤ) (ε₁ ε₂ : ℝ),
      (16 : ℝ) ^ (h * (s + 3) + v + 1) * bbpTail (2 ^ s - 1) = (z₁ : ℝ) - ε₁ ∧
      0 < ε₁ ∧ ε₁ ≤ (2 : ℝ) ^ (-(s : ℝ) / 8) ∧
      (16 : ℝ) ^ (h * (s + 3) + v + (s / 2 + 2)) * bbpTail (2 ^ s - (s / 2 + 2)) =
        (z₂ : ℝ) + ε₂ ∧ 0 < ε₂ ∧ ε₂ ≤ (2 : ℝ) ^ (-(s : ℝ) / 4) :=
  @shifted_dyadic_endpoint_shadow

-- Exact clearing boundary with the first shift-dependent correction retained.
example : ∃ z : ℤ, (16 : ℝ) ^ 3 * shiftedTailCorrection 3 (2 ^ 1) 1 = (z : ℝ) :=
  shiftedTailCorrection_dyadic_integer 1 3 1 3 (by decide)

-- An odd dyadic exponent and maximal v consume the same endpoint theorem.
example : ∃ (z₁ z₂ : ℤ) (ε₁ ε₂ : ℝ),
    (16 : ℝ) ^ (1 * (513 + 3) + 32 + 1) * bbpTail (2 ^ 513 - 1) = (z₁ : ℝ) - ε₁ ∧
    0 < ε₁ ∧ ε₁ ≤ (2 : ℝ) ^ (-(513 : ℝ) / 8) ∧
    (16 : ℝ) ^ (1 * (513 + 3) + 32 + (513 / 2 + 2)) *
        bbpTail (2 ^ 513 - (513 / 2 + 2)) = (z₂ : ℝ) + ε₂ ∧
    0 < ε₂ ∧ ε₂ ≤ (2 : ℝ) ^ (-(513 : ℝ) / 4) :=
  shifted_dyadic_endpoint_shadow 513 1 32 (by decide) (by decide)
    (dyadic_shadow_h_one_admissible 513 (by decide)) (by decide)

-- The complete endpoint consumer also exercises that odd-parity equality.
example : ∃ (z₁ z₂ : ℤ) (ε₁ ε₂ : ℝ),
    (16 : ℝ) ^ (1 * (513 + 3) + 0 + 1) * bbpTail (2 ^ 513 - 1) = (z₁ : ℝ) - ε₁ ∧
    0 < ε₁ ∧ ε₁ ≤ (2 : ℝ) ^ (-(513 : ℝ) / 8) ∧
    (16 : ℝ) ^ (1 * (513 + 3) + 0 + (513 / 2 + 2)) *
        bbpTail (2 ^ 513 - (513 / 2 + 2)) = (z₂ : ℝ) + ε₂ ∧
    0 < ε₂ ∧ ε₂ ≤ (2 : ℝ) ^ (-(513 : ℝ) / 4) :=
  shifted_dyadic_endpoint_shadow 513 1 0 (by decide) (by decide)
    (dyadic_shadow_h_one_admissible 513 (by decide)) (by decide)

-- Odd s and v=0 make the large endpoint's clearing inequality exactly equal.
example : ∃ z : ℤ, (16 : ℝ) ^ (1 * (513 + 3) + (513 / 2 + 2)) *
    shiftedTailCorrection (4 * 1 + 2) (2 ^ 513) (513 / 2 + 2) = (z : ℝ) :=
  shiftedTailCorrection_dyadic_integer 513 (4 * 1 + 2) (513 / 2 + 2)
    (1 * (513 + 3) + (513 / 2 + 2)) (by decide)

/-- info: 'PiDisjunctivity.BBPAsymptotics.shifted_endpoint_absolute_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shifted_endpoint_absolute_bounds

/-- info: 'PiDisjunctivity.BBPAsymptotics.shiftedTailCorrection_dyadic_integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shiftedTailCorrection_dyadic_integer

/-- info: 'PiDisjunctivity.BBPAsymptotics.shifted_dyadic_endpoint_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shifted_dyadic_endpoint_shadow

end ShiftedTailShadowAudit


namespace ShiftedSuffixAudit
open PiDisjunctivity PiDisjunctivity.BBPAsymptotics

example (N B j : ℕ) (hB : B < N) :
    bbpSuffixBlock N B j = (16 : ℝ) ^ (j + B + 1) * bbpTail (N - (B + 1)) -
      (16 : ℝ) ^ (j + 1) * bbpTail (N - 1) :=
  bbpSuffixBlock_eq_tail_difference N B j hB

example (s h v : ℕ) (hs : 512 ≤ s) (hh : 1 ≤ h)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊)
    (hv : v ≤ s / 16) :
    ∃ (z : ℤ) (η : ℝ), bbpSuffixBlock (2 ^ s) (s / 2 + 1) (h * (s + 3) + v) =
      (z : ℝ) + η ∧ 0 < η ∧ η ≤ 2 * (2 : ℝ) ^ (-(s : ℝ) / 8) :=
  dyadic_suffix_shadow s h v hs hh hsize hv

example (s h v : ℕ) (hs : 512 ≤ s)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊) :
    1 / (8 * ((2 ^ s : ℕ) : ℝ)) ≤
      (16 : ℝ) ^ (h * (s + 3) + v + (s / 2 + 2)) *
        shiftedTailRemainder (4 * h + 2) (2 ^ s) (s / 2 + 2) :=
  shifted_large_endpoint_lower s h v hs hsize

example (s h v : ℕ) (hs : 512 ≤ s) (hh : 1 ≤ h)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊) (hv : v ≤ s / 16) :
    let N := 2 ^ s
    let j := h * (s + 3) + v
    let D := s / 2 + 2
    let W := (16 : ℝ) ^ (N + j) * Real.pi
    ∃ (z₁ z₂ : ℤ) (ε₁ ε₂ : ℝ),
      (16 : ℝ) ^ (j + D) * bbpPartialSum (N - D) + z₁ = W - ε₁ ∧
      (16 : ℝ) ^ j * bbpPartialSum N + z₂ = W + ε₂ ∧
      1 / (8 * (N : ℝ)) ≤ ε₁ ∧ ε₁ ≤ (2 : ℝ) ^ (-(s : ℝ) / 3) ∧
      0 < ε₂ ∧ ε₂ < (2 : ℝ) ^ (-(s : ℝ) / 4) ∧
      (16 : ℝ) ^ (j + D) * bbpPartialSum (N - D) + z₁ < bbpPartialSum (N + j) ∧
      bbpPartialSum (N + j) < (16 : ℝ) ^ j * bbpPartialSum N + z₂ :=
  shifted_prefix_bracket s h v hs hh hsize hv

example (s h v : ℕ) (hs : 512 ≤ s) (hh : 1 ≤ h)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊) (hv : v ≤ s / 16) :
    let N := 2 ^ s
    let j := h * (s + 3) + v
    let D := s / 2 + 2
    ∃ (z : ℤ) (δ : ℝ), bbpPartialSum (N + j) =
      (16 : ℝ) ^ (j + D) * bbpPartialSum (N - D) + z + δ ∧
      0 < δ ∧ δ < (2 : ℝ) ^ (-(s : ℝ) / 3) :=
  shifted_prefix_output_error s h v hs hh hsize hv

example (s h v : ℕ) (hs : 512 ≤ s) (hh : 1 ≤ h)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊) (hv : v ≤ s / 16)
    (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hentry : Int.fract ((16 : ℝ) ^ (h * (s + 3) + v + (s / 2 + 2)) *
      bbpPartialSum (2 ^ s - (s / 2 + 2))) ∈
      Set.Ioo a (b - (2 : ℝ) ^ (-(s : ℝ) / 3))) :
    bbpRecurrence (2 ^ s + (h * (s + 3) + v) + 1) ∈ Set.Ioo a b :=
  shifted_prefix_interval_transfer s h v hs hh hsize hv a b ha hb hentry

example (s h v : ℕ) (hs : 512 ≤ s)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊)
    (hv : v ≤ s / 16) :
    |(16 : ℝ) ^ (h * (s + 3) + v + 1) * shiftedTailRemainder (4 * h) (2 ^ s) 1| ≤
        (2 : ℝ) ^ (-(s : ℝ) / 4) ∧
    |(16 : ℝ) ^ (h * (s + 3) + v + (s / 2 + 2)) *
        shiftedTailRemainder (4 * h + 2) (2 ^ s) (s / 2 + 2)| ≤
        (2 : ℝ) ^ (-(s : ℝ) / 3) :=
  shifted_endpoint_absolute_bounds_refined s h v hs hsize hv

-- The maximal legal suffix omits the anchor coefficient and coefficient zero.
example : bbpSuffixBlock 3 2 1 = (16 : ℝ) ^ 2 * bbpCoeff 2 +
    (16 : ℝ) ^ 3 * bbpCoeff 1 := by
  norm_num [bbpSuffixBlock, Finset.sum_range_succ]

example (N j : ℕ) : bbpSuffixBlock N 0 j = 0 := by simp [bbpSuffixBlock]

-- A one-coefficient identity consumes the endpoint theorem rather than a vacuous sum.
example (N j : ℕ) (hN : 2 ≤ N) :
    (16 : ℝ) ^ (j + 1) * bbpCoeff (N - 1) =
      (16 : ℝ) ^ (j + 2) * bbpTail (N - 2) -
        (16 : ℝ) ^ (j + 1) * bbpTail (N - 1) := by
  have h := bbpSuffixBlock_eq_tail_difference N 1 j (by omega)
  simpa only [bbpSuffixBlock, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.add_zero, Nat.zero_add, Nat.add_assoc] using h

-- The actual entry placement is retained even when the target touches both endpoints.
example (s h v : ℕ) (hs : 512 ≤ s) (hh : 1 ≤ h)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊) (hv : v ≤ s / 16)
    (hentry : Int.fract ((16 : ℝ) ^ (h * (s + 3) + v + (s / 2 + 2)) *
      bbpPartialSum (2 ^ s - (s / 2 + 2))) ∈
      Set.Ioo 0 (1 - (2 : ℝ) ^ (-(s : ℝ) / 3))) :
    bbpRecurrence (2 ^ s + (h * (s + 3) + v) + 1) ∈ Set.Ioo (0 : ℝ) 1 :=
  shifted_prefix_interval_transfer s h v hs hh hsize hv 0 1 (by norm_num) (by norm_num) hentry

-- A concrete odd exponent consumes the bracket at its exact-clearing v=0 boundary.
example : ∃ z₁ z₂ : ℤ,
    (16 : ℝ) ^ (1 * (513 + 3) + 0 + (513 / 2 + 2)) *
        bbpPartialSum (2 ^ 513 - (513 / 2 + 2)) + z₁ <
      bbpPartialSum (2 ^ 513 + (1 * (513 + 3) + 0)) ∧
    bbpPartialSum (2 ^ 513 + (1 * (513 + 3) + 0)) <
      (16 : ℝ) ^ (1 * (513 + 3) + 0) * bbpPartialSum (2 ^ 513) + z₂ := by
  obtain ⟨z₁,z₂,ε₁,ε₂,_,_,_,_,_,_,hl,hr⟩ :=
    shifted_prefix_bracket 513 1 0 (by decide) (by decide)
      (dyadic_shadow_h_one_admissible 513 (by decide)) (by decide)
  exact ⟨z₁,z₂,hl,hr⟩

/-- info: 'PiDisjunctivity.BBPAsymptotics.bbpSuffixBlock_eq_tail_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.bbpSuffixBlock_eq_tail_difference

/-- info: 'PiDisjunctivity.BBPAsymptotics.dyadic_suffix_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.dyadic_suffix_shadow

/-- info: 'PiDisjunctivity.BBPAsymptotics.shifted_large_endpoint_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shifted_large_endpoint_lower

/-- info: 'PiDisjunctivity.BBPAsymptotics.shifted_prefix_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shifted_prefix_bracket

/-- info: 'PiDisjunctivity.BBPAsymptotics.shifted_prefix_output_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shifted_prefix_output_error

/-- info: 'PiDisjunctivity.BBPAsymptotics.shifted_prefix_interval_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shifted_prefix_interval_transfer

/-- info: 'PiDisjunctivity.BBPAsymptotics.shifted_endpoint_absolute_bounds_refined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shifted_endpoint_absolute_bounds_refined

end ShiftedSuffixAudit


namespace MomentTaylorWeightsAudit
open PiDisjunctivity PiDisjunctivity.BBPAsymptotics Polynomial Finset
open scoped Polynomial PowerSeries

example (k : ℕ) :
    numeratorMomentShift k 0 = ((∑ i ∈ range (k+1),
      (k.stirlingSecond i : ℤ) * i.factorial *
        PowerSeries.coeff i numeratorMomentTaylorSeries : ℤ) : ℝ) :=
  numeratorMoment_stirling k

example (k c Q : ℕ) (D z : ℤ) (hc : Q ∣ c.factorial)
    (hz : shiftedNumeratorMoment k D = (z : ℝ)) :
    (z : ZMod Q) = ∑ a ∈ range c, (numeratorMomentWeight c a : ZMod Q) *
      (8*(D : ZMod Q) - (a : ZMod Q))^k :=
  shiftedNumeratorMoment_mod_factorial k c Q D z hc hz

example (c a : ℕ) :
    numeratorMomentWeight c a = ∑ i ∈ range c,
      PowerSeries.coeff i numeratorMomentTaylorSeries * ((-1:ℤ)^(i-a) * (i.choose a : ℤ)) :=
  numeratorMomentWeight_formula c a

example (k c Q : ℕ) (D z : ℤ) (hk : Odd k)
    (hc : Q ∣ c.factorial)
    (hz : shiftedNumeratorMoment k D = (z : ℝ)) :
    (z : ZMod Q) = -(∑ a ∈ range c, (numeratorMomentWeight c a : ZMod Q) *
      ((a : ZMod Q) - 8*(D : ZMod Q))^k) :=
  shiftedNumeratorMoment_mod_factorial_odd k c Q D z hk hc hz

example (n : ℕ) :
    PowerSeries.coeff n numeratorMomentTaylorSeries -
      2 * (if 1 ≤ n then PowerSeries.coeff (n-1) numeratorMomentTaylorSeries else 0) -
      2 * (if 3 ≤ n then PowerSeries.coeff (n-3) numeratorMomentTaylorSeries else 0) -
      (if 4 ≤ n then PowerSeries.coeff (n-4) numeratorMomentTaylorSeries else 0) =
    (Nat.choose 9 n : ℤ) - Nat.choose 10 n :=
  numeratorMomentTaylor_recurrence n

example (c : ℕ) (hc : 2 ∣ c.factorial) :
    ∑ a ∈ (range c).filter Odd, (numeratorMomentWeight c a : ZMod 2) = 1 :=
  numeratorMomentWeight_odd_sum c hc

-- Public definition bodies can be consumed through the root.
example : PowerSeries.coeff 0 numeratorMomentTaylorSeries = 0 := by
  simp [numeratorMomentTaylorSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply]
example (a : ℕ) : numeratorMomentWeight 0 a = 0 := by simp [numeratorMomentWeight]

-- The first signed Taylor coefficient and its factor-two successor are explicit.
example : PowerSeries.coeff 1 numeratorMomentTaylorSeries = -1 := by
  have h0 := numeratorMomentTaylor_recurrence 0
  have h1 := numeratorMomentTaylor_recurrence 1
  norm_num at h0 h1
  linarith
example : PowerSeries.coeff 2 numeratorMomentTaylorSeries = -11 := by
  have h0 := numeratorMomentTaylor_recurrence 0
  have h1 := numeratorMomentTaylor_recurrence 1
  have h2 := numeratorMomentTaylor_recurrence 2
  norm_num [Nat.choose] at h0 h1 h2
  linarith

-- A signed shift, actual quadratic moment and nontrivial modulus consume the bridge.
example : ((-39 : ℤ) : ZMod 16) = ∑ a ∈ range 6,
    (numeratorMomentWeight 6 a : ZMod 16) *
      (8 * ((-1 : ℤ) : ZMod 16) - (a : ZMod 16)) ^ 2 := by
  apply shiftedNumeratorMoment_mod_factorial 2 6 16 (-1) (-39) (by decide)
  norm_num [shiftedNumeratorMoment_two]

-- Odd order retains the exterior minus and works for every actual integer representative.
example (z : ℤ) (hz : shiftedNumeratorMoment 7 (-3) = (z : ℝ)) :
    (z : ZMod 16) = -(∑ a ∈ range 6, (numeratorMomentWeight 6 a : ZMod 16) *
      ((a : ZMod 16) - 8 * ((-3 : ℤ) : ZMod 16)) ^ 7) :=
  shiftedNumeratorMoment_mod_factorial_odd 7 6 16 (-3) z (by decide) (by decide) hz

-- The all-order statement includes the constant-moment cancellation.
example : (0 : ZMod 16) = ∑ a ∈ range 6, (numeratorMomentWeight 6 a : ZMod 16) *
    (8 * ((-3 : ℤ) : ZMod 16) - (a : ZMod 16)) ^ 0 :=
  shiftedNumeratorMoment_mod_factorial 0 6 16 (-3) 0 (by decide)
    (by simpa using shiftedNumeratorMoment_zero (-3))

-- Integrality supplies the representative; no extra arithmetic premise remains.
example (k : ℕ) (D : ℤ) : ∃ z : ℤ, shiftedNumeratorMoment k D = (z : ℝ) ∧
    (z : ZMod 16) = ∑ a ∈ range 6, (numeratorMomentWeight 6 a : ZMod 16) *
      (8 * (D : ZMod 16) - (a : ZMod 16)) ^ k := by
  obtain ⟨z,hz⟩ := shiftedNumeratorMoment_integer k D
  exact ⟨z,hz,shiftedNumeratorMoment_mod_factorial k 6 16 D z (by decide) hz⟩

-- Exact k=c cutoff: the known actual moment uses both explicit weights 1,-1.
example : ((-39 : ℤ) : ZMod 2) = 1 := by
  have h0 : PowerSeries.coeff 0 numeratorMomentTaylorSeries = 0 := by
    simp [numeratorMomentTaylorSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h1 : PowerSeries.coeff 1 numeratorMomentTaylorSeries = -1 := by
    have he0 := numeratorMomentTaylor_recurrence 0
    have he1 := numeratorMomentTaylor_recurrence 1
    norm_num at he0 he1
    linarith
  have hw0 : numeratorMomentWeight 2 0 = 1 := by
    rw [numeratorMomentWeight_formula]
    norm_num [Finset.sum_range_succ, h0, h1]
  have hw1 : numeratorMomentWeight 2 1 = -1 := by
    rw [numeratorMomentWeight_formula]
    norm_num [Finset.sum_range_succ, h0, h1]
  have hcut := shiftedNumeratorMoment_mod_factorial 2 2 2 (-1) (-39) (by decide)
    (by norm_num [shiftedNumeratorMoment_two])
  have hright : (∑ a ∈ range 2, (numeratorMomentWeight 2 a : ZMod 2) *
      (8 * ((-1 : ℤ) : ZMod 2) - (a : ZMod 2)) ^ 2) = 1 := by
    norm_num [Finset.sum_range_succ, hw0, hw1]
  exact hcut.trans hright

/-- info: 'PiDisjunctivity.BBPAsymptotics.numeratorMoment_stirling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.numeratorMoment_stirling

/-- info: 'PiDisjunctivity.BBPAsymptotics.shiftedNumeratorMoment_mod_factorial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shiftedNumeratorMoment_mod_factorial

/-- info: 'PiDisjunctivity.BBPAsymptotics.numeratorMomentWeight_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.numeratorMomentWeight_formula

/-- info: 'PiDisjunctivity.BBPAsymptotics.shiftedNumeratorMoment_mod_factorial_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shiftedNumeratorMoment_mod_factorial_odd

/-- info: 'PiDisjunctivity.BBPAsymptotics.numeratorMomentTaylor_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.numeratorMomentTaylor_recurrence

/-- info: 'PiDisjunctivity.BBPAsymptotics.numeratorMomentWeight_odd_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.numeratorMomentWeight_odd_sum

end MomentTaylorWeightsAudit


namespace MomentResidueGridAudit
open PiDisjunctivity PiDisjunctivity.BBPAsymptotics

example : ∀ (i k : ℕ) (D d z z' : ℤ), Odd k → i + 4 ≤ k → Odd d →
    shiftedNumeratorMoment k D = (z : ℝ) →
    shiftedNumeratorMoment (k + 4 * 2 ^ i) (D + d * (2 : ℤ) ^ i) = (z' : ℝ) →
    z' ≡ z + 8 * (2 : ℤ) ^ i [ZMOD 16 * (2 : ℤ) ^ i] :=
  @shiftedNumeratorMoment_dyadic_lift

example : ∀ (k : ℕ) (D z : ℤ), Odd k → 3 ≤ k →
    shiftedNumeratorMoment k D = (z : ℝ) → z ≡ 7 [ZMOD 8] :=
  @shiftedNumeratorMoment_mod_eight

example : ∃ z z' : ℤ,
    shiftedNumeratorMoment 7 (-2) = (z : ℝ) ∧ shiftedNumeratorMoment 39 (-26) = (z' : ℝ) ∧
      z ≡ 7 [ZMOD 8] ∧ z' ≡ z + 64 [ZMOD 128] := by
  obtain ⟨z, hz⟩ := shiftedNumeratorMoment_integer 7 (-2)
  obtain ⟨z', hz'⟩ := shiftedNumeratorMoment_integer 39 (-26)
  refine ⟨z, z', hz, hz', shiftedNumeratorMoment_mod_eight 7 (-2) z (by decide) (by decide) hz, ?_⟩
  have h39 : 7 + 4 * 2 ^ 3 = (39 : ℕ) := by decide
  have hD : -2 + (-3) * (2 : ℤ) ^ 3 = -26 := by decide
  have hm : (16 : ℤ) * 2 ^ 3 = 128 := by decide
  have hb : (8 : ℤ) * 2 ^ 3 = 64 := by decide
  have hz'' : shiftedNumeratorMoment (7 + 4 * 2 ^ 3) (-2 + (-3) * (2 : ℤ) ^ 3) =
      (z' : ℝ) := by rw [h39, hD, hz']
  have h := shiftedNumeratorMoment_dyadic_lift 3 7 (-2) (-3) z z' (by decide) (by decide)
    (by decide) hz hz''
  simpa only [hm, hb] using h

/-- info: 'PiDisjunctivity.BBPAsymptotics.shiftedNumeratorMoment_dyadic_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shiftedNumeratorMoment_dyadic_lift

/-- info: 'PiDisjunctivity.BBPAsymptotics.shiftedNumeratorMoment_mod_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shiftedNumeratorMoment_mod_eight

example (t h v : ℕ) (d : ℤ) (ht : 1 ≤ t) (hd : Odd d) :
    ∀ r : ℤ, r ≡ 7 [ZMOD 8] →
      ∃ x < 2 ^ (4 * t - 3), ∃ z : ℤ,
        shiftedNumeratorMoment (4 * (h + t + 1 + x) - 1)
          (((t + 1 + x : ℕ) : ℤ) * d - v - t) = (z : ℝ) ∧
        z ≡ r [ZMOD (16 : ℤ) ^ t] :=
  shiftedNumeratorMoment_residue_grid t h v d ht hd

-- Minimal precision, a negative odd stride and signed moment arguments retain both labels.
example : ∃ x < 2, ∃ z : ℤ,
    shiftedNumeratorMoment (4 * (0 + 1 + 1 + x) - 1)
      (((1 + 1 + x : ℕ) : ℤ) * (-3) - 2 - 1) = (z : ℝ) ∧ z ≡ 7 [ZMOD 16] :=
  shiftedNumeratorMoment_residue_grid 1 0 2 (-3) (by decide) (by decide) 7 (by decide)
example : ∃ x < 2, ∃ z : ℤ,
    shiftedNumeratorMoment (4 * (0 + 1 + 1 + x) - 1)
      (((1 + 1 + x : ℕ) : ℤ) * (-3) - 2 - 1) = (z : ℝ) ∧ z ≡ 15 [ZMOD 16] :=
  shiftedNumeratorMoment_residue_grid 1 0 2 (-3) (by decide) (by decide) 15 (by decide)

/-- info: 'PiDisjunctivity.BBPAsymptotics.shiftedNumeratorMoment_residue_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.shiftedNumeratorMoment_residue_grid

end MomentResidueGridAudit


namespace JointPrefixGridAudit
open PiDisjunctivity PiDisjunctivity.BBPAsymptotics

example : ∀ (s h v t ell : ℕ), 32 ≤ s → 1 ≤ h →
    h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊ →
    v ≤ s / 16 → 1 ≤ t →
    (16 : ℝ) ^ t ≤ (s : ℝ) / (8 * Real.logb 2 ((s : ℝ) + 2)) →
    h + t + 1 ≤ ell → ell ≤ h + t + 2 ^ (4 * t - 3) →
    let D := (ell - h) * (s + 3) - v - t
    let E := ell * (s + 3) - t
    1 ≤ D ∧ 2 * D ≤ 2 ^ s ∧ 4 * t ≤ s + 3 ∧
      E = h * (s + 3) + v + D ∧ (s + 3) * (4 * ell) = 4 * (E + t) ∧
      |(16 : ℝ) ^ E * shiftedTailRemainder (4 * ell) (2 ^ s) D| ≤
        ((16 : ℝ) ^ t)⁻¹ * (2 : ℝ) ^ (-(s : ℝ) / 4) :=
  @joint_grid_geometry_and_remainder_bound

private theorem log_bound : Real.logb 2 (2050 : ℝ) ≤ 12 := by
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num)).mpr
  norm_num

private theorem log_pos : 0 < Real.logb 2 (2050 : ℝ) :=
  Real.logb_pos (by norm_num) (by norm_num)

private theorem h_bound : 1 ≤ ⌊(2048 : ℝ) / (16 * Real.logb 2 ((2048 : ℝ) + 2))⌋₊ := by
  rw [show (2048 : ℝ) + 2 = 2050 by norm_num]
  have hden : 0 < 16 * Real.logb 2 (2050 : ℝ) := mul_pos (by norm_num) log_pos
  apply (Nat.le_floor_iff (div_nonneg (by norm_num) hden.le)).mpr
  norm_num only [Nat.cast_one]
  apply (le_div_iff₀ hden).mpr
  linarith only [log_bound]

private theorem precision_bound : (16 : ℝ) ^ (1 : ℕ) ≤
    (2048 : ℝ) / (8 * Real.logb 2 ((2048 : ℝ) + 2)) := by
  rw [show (2048 : ℝ) + 2 = 2050 by norm_num]
  have hden : 0 < 8 * Real.logb 2 (2050 : ℝ) := mul_pos (by norm_num) log_pos
  apply (le_div_iff₀ hden).mpr
  norm_num only [pow_one]
  linarith only [log_bound]

-- First slot at t=1 and the upper endpoint of the v window.
example : 1 ≤ 3973 ∧ 2 * 3973 ≤ (2 : ℕ) ^ 2048 ∧ 4 ≤ (2051 : ℕ) ∧
    (6152 : ℕ) = 2051 + 128 + 3973 ∧ (2051 : ℕ) * 12 = 4 * (6152 + 1) ∧
    |(16 : ℝ) ^ (6152 : ℕ) * shiftedTailRemainder 12 (2 ^ 2048) 3973| ≤
      ((16 : ℝ) ^ (1 : ℕ))⁻¹ * (2 : ℝ) ^ (-(2048 : ℝ) / 4) :=
  joint_grid_geometry_and_remainder_bound 2048 1 128 1 3
    (by decide) (by decide) h_bound (by decide) (by decide) precision_bound
    (by decide) (by decide)

-- Last slot at the same anchor and with the same v.
example :
    |(16 : ℝ) ^ (8203 : ℕ) * shiftedTailRemainder 16 (2 ^ 2048) 6024| ≤
      ((16 : ℝ) ^ (1 : ℕ))⁻¹ * (2 : ℝ) ^ (-(2048 : ℝ) / 4) :=
  (joint_grid_geometry_and_remainder_bound 2048 1 128 1 4
    (by decide) (by decide) h_bound (by decide) (by decide) precision_bound
    (by decide) (by decide)).2.2.2.2.2

/--
info: 'PiDisjunctivity.BBPAsymptotics.joint_grid_geometry_and_remainder_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.joint_grid_geometry_and_remainder_bound

example (s K D E t : ℕ) (hK : 0 < K)
    (ht : 4 * t ≤ s + 3) (hscale : (s + 3) * K = 4 * (E + t)) :
    ∃ z : ℤ, (16 : ℝ) ^ E * shiftedTailCorrection K (2 ^ s) D =
      (z : ℝ) + shiftedNumeratorMoment (K - 1) (D : ℤ) / (16 : ℝ) ^ t :=
  dyadic_correction_residual s K D E t hK ht hscale

example (s K D E j t : ℕ) (hK : 0 < K)
    (ht : 4 * t ≤ s + 3) (hscale : (s + 3) * K = 4 * (E + t))
    (hD : D ≤ 2 ^ s) (hE : E = j + D) :
    ∃ z : ℤ, (16 : ℝ) ^ E * bbpPartialSum (2 ^ s - D) =
      (16 : ℝ) ^ (2 ^ s + j) * Real.pi - z -
        shiftedNumeratorMoment (K - 1) (D : ℤ) / (16 : ℝ) ^ t -
        (16 : ℝ) ^ E * shiftedTailRemainder K (2 ^ s) D :=
  dyadic_shifted_prefix_residual s K D E j t hK ht hscale hD hE

example (s K D E j t : ℕ) (hK : 0 < K)
    (ht : 4 * t ≤ s + 3) (hscale : (s + 3) * K = 4 * (E + t))
    (hD : D ≤ 2 ^ s) (hE : E = j + D) (m r : ℤ)
    (hm : shiftedNumeratorMoment (K - 1) (D : ℤ) = (m : ℝ))
    (hr : m ≡ r [ZMOD (16 : ℤ) ^ t]) :
    ∃ z : ℤ, (16 : ℝ) ^ E * bbpPartialSum (2 ^ s - D) =
      (16 : ℝ) ^ (2 ^ s + j) * Real.pi - z - (r : ℝ) / (16 : ℝ) ^ t -
        (16 : ℝ) ^ E * shiftedTailRemainder K (2 ^ s) D :=
  dyadic_shifted_prefix_residue s K D E j t hK ht hscale hD hE m r hm hr

example (s D E j : ℕ) (hD : D ≤ 2 ^ s) (hE : E = j + D) :
    (16 : ℝ) ^ E * bbpPartialSum (2 ^ s - D) + (16 : ℝ) ^ E * bbpTail (2 ^ s - D) =
      (16 : ℝ) ^ (2 ^ s + j) * Real.pi :=
  dyadic_shifted_prefix_restored s D E j hD hE

example (s h v t : ℕ) (hs : 32 ≤ s) (hEven : Even s) (hh : 1 ≤ h)
    (hsize : h ≤ ⌊(s : ℝ) / (16 * Real.logb 2 ((s : ℝ) + 2))⌋₊)
    (hv : v ≤ s / 16) (ht : 1 ≤ t)
    (hprecision : (16 : ℝ) ^ t ≤ (s : ℝ) / (8 * Real.logb 2 ((s : ℝ) + 2))) :
    let N := 2 ^ s
    let d := s + 3
    let j := h * d + v
    ∀ r : ℤ, r ≡ 7 [ZMOD 8] →
      ∃ x < 2 ^ (4 * t - 3), ∃ (z : ℤ) (ε : ℝ),
        let ell := h + t + 1 + x
        let D := (ell - h) * d - v - t
        let E := ell * d - t
        (16 : ℝ) ^ E * bbpPartialSum (N - D) =
          (16 : ℝ) ^ (N + j) * Real.pi - z - (r : ℝ) / (16 : ℝ) ^ t - ε ∧
        |ε| ≤ ((16 : ℝ) ^ t)⁻¹ * (2 : ℝ) ^ (-(s : ℝ) / 4) :=
  joint_prefix_grid_shadow s h v t hs hEven hh hsize hv ht hprecision

-- First nonzero residual term, with a physical anchor/cutoff identity.
example : ∃ z : ℤ, (16 : ℝ) * bbpPartialSum 1 =
    (256 : ℝ) * Real.pi - z - (1 : ℝ) / 16 -
      (16 : ℝ) * shiftedTailRemainder 2 2 1 := by
  have he := dyadic_shifted_prefix_residual 1 2 1 1 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num only [shiftedNumeratorMoment_one, Nat.reducePow, Nat.reduceAdd,
    Nat.reduceSub, Nat.cast_ofNat, pow_one] at he
  exact he

-- Exact identities allow D=N even though analytic error bounds use D<=N/2.
example : ∃ z : ℤ, (256 : ℝ) * bbpPartialSum 0 =
    (256 : ℝ) * Real.pi - z - (9 : ℝ) / 16 -
      (256 : ℝ) * shiftedTailRemainder 3 2 2 := by
  have he := dyadic_shifted_prefix_residual 1 3 2 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num only [Nat.reducePow, Nat.reduceAdd, Nat.reduceSub, pow_one,
    shiftedNumeratorMoment_two, Int.cast_natCast, Nat.cast_ofNat] at he
  exact he

example : (16 : ℝ) ^ 2 * bbpPartialSum 0 + (16 : ℝ) ^ 2 * bbpTail 0 =
    (16 : ℝ) ^ (2 ^ 1 + 0) * Real.pi :=
  dyadic_shifted_prefix_restored 1 2 2 0 (by decide) (by decide)

-- A nonvacuous even anchor and maximal v consume the full common-output formula.
example :
    let N := 2 ^ 2048
    let d := 2048 + 3
    let j := 1 * d + 128
      ∃ x < 2 ^ (4 * 1 - 3), ∃ (z : ℤ) (ε : ℝ),
        let ell := 1 + 1 + 1 + x
        let D := (ell - 1) * d - 128 - 1
        let E := ell * d - 1
        (16 : ℝ) ^ E * bbpPartialSum (N - D) =
          (16 : ℝ) ^ (N + j) * Real.pi - z - (15 : ℝ) / (16 : ℝ) ^ 1 - ε ∧
        |ε| ≤ ((16 : ℝ) ^ 1)⁻¹ * (2 : ℝ) ^ (-(2048 : ℝ) / 4) :=
  joint_prefix_grid_shadow 2048 1 128 1 (by decide) (by decide) (by decide) h_bound
    (by decide) (by decide) precision_bound 15 (by decide)

/-- info: 'PiDisjunctivity.BBPAsymptotics.dyadic_correction_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.dyadic_correction_residual

/-- info: 'PiDisjunctivity.BBPAsymptotics.dyadic_shifted_prefix_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.dyadic_shifted_prefix_residual

/-- info: 'PiDisjunctivity.BBPAsymptotics.dyadic_shifted_prefix_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.dyadic_shifted_prefix_residue

/-- info: 'PiDisjunctivity.BBPAsymptotics.dyadic_shifted_prefix_restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.dyadic_shifted_prefix_restored

/-- info: 'PiDisjunctivity.BBPAsymptotics.joint_prefix_grid_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.BBPAsymptotics.joint_prefix_grid_shadow

end JointPrefixGridAudit


namespace RationalLockAudit

open PiDisjunctivity

example : ∀ {q r : ℚ} {a b : ℕ}, q.den ∣ a → r.den ∣ b → 0 < a → 0 < b →
    |q - r| * (a.lcm b : ℚ) < 1 → q = r :=
  @rat_eq_of_den_dvd_of_abs_sub_mul_lcm_lt_one

example : ∀ (q : ℕ → ℚ) (D : ℕ → ℕ) (N : ℕ),
    (∀ i ≤ N, 0 < D i) → (∀ i ≤ N, (q i).den ∣ D i) →
    (∀ i < N, |q (i + 1) - q i| * ((D (i + 1)).lcm (D i) : ℚ) < 1) →
    ∀ i ≤ N, q i = q 0 := rat_finite_chain_eq_of_den_dvd

example : ∀ (q : ℕ → ℚ) (D : ℕ → ℕ) (N : ℕ),
    (∀ i ≤ N, 0 < D i) → (∀ i ≤ N, (q i).den ∣ D i) →
    (∀ i < N, |q (i + 1) - q i| * ((D (i + 1)).lcm (D i) : ℚ) < 1) →
    (D 0).Coprime (D N) → |q 0| < 1 → ∀ i ≤ N, q i = 0 :=
  rat_finite_chain_eq_zero_of_den_dvd

-- The boundary product equals one, so the strict hypothesis cannot hold.
example (h : |(1 / 2 : ℚ) - 0| * ((2 : ℕ).lcm 1 : ℚ) < 1) : False := by
  have he := rat_eq_of_den_dvd_of_abs_sub_mul_lcm_lt_one
    (q := (1 / 2 : ℚ)) (r := 0) (a := 2) (b := 1)
    (by norm_num) (by norm_num) (by decide) (by decide) h
  norm_num at he

-- A nonzero chain can lock without having coprime endpoint grids.
example : (fun _ : ℕ => (1 / 6 : ℚ)) 3 = (fun _ : ℕ => (1 / 6 : ℚ)) 0 :=
  rat_finite_chain_eq_of_den_dvd (fun _ => (1 / 6 : ℚ)) (fun _ => 6) 3
    (by intros; norm_num) (by intros; norm_num) (by intros; norm_num) 3 le_rfl

-- The zero-length reconstruction still uses the endpoint and value conditions.
example : (fun _ : ℕ => (0 : ℚ)) 0 = 0 :=
  rat_finite_chain_eq_zero_of_den_dvd (fun _ => (0 : ℚ)) (fun _ => 1) 0
    (by intros; norm_num) (by intros; norm_num) (by intro i hi; omega)
    (by decide) (by norm_num) 0 le_rfl

-- A length-two chain with distinct coprime endpoint grids.
example : (fun _ : ℕ => (0 : ℚ)) 2 = 0 := by
  let D : ℕ → ℕ := fun i => if i = 0 then 2 else if i = 2 then 3 else 6
  have hD : ∀ i ≤ 2, 0 < D i := by
    intro i _
    dsimp only [D]
    split_ifs <;> norm_num
  exact rat_finite_chain_eq_zero_of_den_dvd (fun _ => (0 : ℚ)) D 2 hD
    (by intros; norm_num) (by intros; norm_num)
    (by change Nat.Coprime 2 3; decide)
    (by norm_num) 2 le_rfl

-- At magnitude one the zero-reconstruction conclusion is unavailable.
example (h : |(1 : ℚ)| < 1) : False := by
  have he := rat_finite_chain_eq_zero_of_den_dvd (fun _ => (1 : ℚ)) (fun _ => 1) 0
    (by intros; norm_num) (by intros; norm_num) (by intro i hi; omega)
    (by decide) h 0 le_rfl
  norm_num at he

/-- info: 'PiDisjunctivity.rat_eq_of_den_dvd_of_abs_sub_mul_lcm_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.rat_eq_of_den_dvd_of_abs_sub_mul_lcm_lt_one
/-- info: 'PiDisjunctivity.rat_finite_chain_eq_of_den_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.rat_finite_chain_eq_of_den_dvd
/-- info: 'PiDisjunctivity.rat_finite_chain_eq_zero_of_den_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.rat_finite_chain_eq_zero_of_den_dvd

end RationalLockAudit


-- Standalone Hausdorff moment rigidity, altered-seed BBP
-- countermodel, and unconditional all-n 5-adic non-cancellation (strictly separate from V).
section Wave2PhaseAAudit

open PiDisjunctivity PiDisjunctivity.Moments

example : bbpAlteredRecurrence 0 = bbpRecurrence :=
  bbpAlteredRecurrence_zero_eq

example (n : ℕ) : bbpTail n ∈ Set.Ioo (0 : ℝ) (1 / 120) :=
  bbpTail_mem_Ioo n

example : ∃ α ∈ Set.Ico (0 : ℝ) 1,
    (∀ n : ℕ, bbpAlteredRecurrence α (n + 1) ∈ Set.Ioo (1 / 18 : ℝ) (14 / 15)) ∧
      ¬∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ n : ℕ, bbpAlteredRecurrence α n ∈ Set.Ioo a b :=
  exists_altered_seed_avoiding_bbpRecurrence

example (f : ℕ → Bool) (n : ℕ) :
    bbpAlteredRecurrence (cantorAlteredSeed f) (n + 1) ∈ Set.Ioo (1 / 8 : ℝ) (1 / 5) :=
  bbpAlteredRecurrence_cantorAlteredSeed_mem_Ioo f n

example : Function.Injective cantorAlteredSeed :=
  cantorAlteredSeed_injective

example (n : ℕ) : padicValRat 5 (bbpPartialSumRat n) = -(fiveExp n : ℤ) :=
  bbpPartialSumRat_padicValRat_five n

example (n : ℕ) : multiplicity 5 (bbpPartialSumRat n).den = fiveExp n :=
  bbpPartialSumRat_den_multiplicity_five n

example (n : ℕ) :
    (Finset.range (n + 1)).sup (fun j => padicValNat 5 (bbpCoeffRat j).den) =
      padicValNat 5 (bbpPartialSumRat n).den :=
  bbpPartialSumRat_den_padicValNat_five_eq_sup n

example : fiveExp 0 = 1 := by
  have h1 : 1 ≤ fiveExp 0 := fiveExp_pos 0
  have h2 : 5 ^ fiveExp 0 ≤ 5 := by simpa using pow_fiveExp_le 0
  have h3 : fiveExp 0 < 2 := by
    by_contra h
    have : 5 ^ 2 ≤ 5 ^ fiveExp 0 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  omega

-- Non-vacuity and sharp-boundary instantiations (Moments & 5-adic sign flip).
example : |moment (MeasureTheory.Measure.dirac (0 : ℝ)) 1 -
    moment (MeasureTheory.Measure.dirac (1 : ℝ)) 1| ≤
    4 / (4 : ℝ) ^ 1 * moment (MeasureTheory.Measure.dirac (0 : ℝ)) 0 := by
  refine hausdorff_moment_width_le (le_refl 1) (fun k hk => ?_)
  have hk0 : k = 0 := Nat.lt_one_iff.mp hk
  subst hk0
  simp [moment, MeasureTheory.Measure.real]

example : ∃ P : Polynomial ℚ, P.natDegree ≤ (1 : Polynomial ℤ).natDegree ∧
    (∀ n : ℕ, max 0 1 ≤ n → (((1 : Polynomial ℤ).eval (n : ℤ) : ℤ) : ℝ) *
      (moment (MeasureTheory.Measure.dirac (0 : ℝ)) n - moment 0 n) =
      ((P.eval (n : ℚ) : ℚ) : ℝ)) ∧
    (∀ n : ℕ, max 0 1 ≤ n → (((if n = 0 then (1 : ℤ) else 0) : ℤ) : ℚ) = P.eval (n : ℚ)) := by
  refine fixed_poly_den_hausdorff_collapse
    (MeasureTheory.Measure.dirac (0 : ℝ)) 0 1 0 (fun n => if n = 0 then 1 else 0) ?_
  intro n _
  cases n with
  | zero => simp [moment, MeasureTheory.Measure.real]
  | succ n =>
    have hdir : moment (MeasureTheory.Measure.dirac (0 : ℝ)) (n + 1) = 0 := by
      rw [moment, MeasureTheory.setIntegral_dirac' (f := fun x : ℝ => x ^ (n + 1))
        (continuous_pow (n + 1)).stronglyMeasurable (hs := measurableSet_Icc)]
      simp
    have hzero : moment 0 (n + 1) = 0 := by
      simp [moment]
    simp [hdir, hzero]

example : fiveExp 2 = 1 ∧ fiveExp 3 = 2 := by
  have h2lo : 1 ≤ fiveExp 2 := fiveExp_pos 2
  have h2hi : fiveExp 2 < 2 := by
    by_contra h
    have hp : 5 ^ 2 ≤ 5 ^ fiveExp 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle : 5 ^ fiveExp 2 ≤ 21 := by simpa using pow_fiveExp_le 2
    omega
  have h3lo : 2 ≤ fiveExp 3 := by
    by_contra h
    have hlt : 29 < 5 ^ (fiveExp 3 + 1) := by simpa using lt_pow_fiveExp_succ 3
    have hp : 5 ^ (fiveExp 3 + 1) ≤ 5 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h3hi : fiveExp 3 < 3 := by
    by_contra h
    have hp : 5 ^ 3 ≤ 5 ^ fiveExp 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle : 5 ^ fiveExp 3 ≤ 29 := by simpa using pow_fiveExp_le 3
    omega
  omega

/--
info: 'PiDisjunctivity.Moments.hausdorff_moment_width_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Moments.hausdorff_moment_width_le

/--
info: 'PiDisjunctivity.Moments.hausdorff_finite_prefix_unique_of_den_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Moments.hausdorff_finite_prefix_unique_of_den_lt

/--
info: 'PiDisjunctivity.Moments.hausdorff_poly_den_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Moments.hausdorff_poly_den_finite

/--
info: 'PiDisjunctivity.Moments.fixed_poly_den_hausdorff_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Moments.fixed_poly_den_hausdorff_collapse

/--
info: 'PiDisjunctivity.bbpAlteredRecurrence_avoids_of_safe_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpAlteredRecurrence_avoids_of_safe_orbit

/--
info: 'PiDisjunctivity.cantorAlteredSeed_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.cantorAlteredSeed_injective

/--
info: 'PiDisjunctivity.exists_altered_seed_avoiding_bbpRecurrence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.exists_altered_seed_avoiding_bbpRecurrence

/--
info: 'PiDisjunctivity.bbpPartialSumRat_five_leading_residue_reduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpPartialSumRat_five_leading_residue_reduced

/--
info: 'PiDisjunctivity.bbpPartialSumRat_padicValRat_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpPartialSumRat_padicValRat_five

/--
info: 'PiDisjunctivity.bbpPartialSumRat_den_multiplicity_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpPartialSumRat_den_multiplicity_five

/--
info: 'PiDisjunctivity.bbpPartialSumRat_den_padicValNat_five_eq_sup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpPartialSumRat_den_padicValNat_five_eq_sup

end Wave2PhaseAAudit

section Wave2PhaseBAudit

open PiDisjunctivity PiDisjunctivity.Stoneham

-- Concrete non-vacuous instantiations of multi-prime exponential sums & normality in base 16.
example : IsNormalInBase 16 (smoothBBP 16 {3, 5}) := by
  refine isNormalInBase_smoothBBP 16 (by decide) {3, 5} (by decide) ?_
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> decide

example : IsDisjunctive 16 (smoothBBP 16 {3, 5}) := by
  refine isDisjunctive_smoothBBP 16 (by decide) {3, 5} (by decide) ?_
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> decide

example : IsNormalInBase 16 (stonehamConst 16 3) :=
  isNormalInBase_stonehamConst 16 3 (by decide) (by decide)

example : IsDisjunctive 16 (stonehamConst 16 3) :=
  isDisjunctive_stonehamConst 16 3 (by decide) (by decide)

example : IsNormalInBase 16 (stonehamConst 16 3 + stonehamConst 16 5) := by
  refine isNormalInBase_stoneham_add 16 3 5 (by decide) (by decide) (by decide) ?_
  intro u v hu _ hpow
  have h3 : 3 ∣ 5 ^ v := hpow ▸ dvd_pow_self 3 (by omega)
  have h35 : 3 ∣ 5 := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3
  exact (by decide : ¬ (3 ∣ 5)) h35

example : IsDisjunctive 16 (stonehamConst 16 3 + stonehamConst 16 5) := by
  refine isDisjunctive_stoneham_add 16 3 5 (by decide) (by decide) (by decide) ?_
  intro u v hu _ hpow
  have h3 : 3 ∣ 5 ^ v := hpow ▸ dvd_pow_self 3 (by omega)
  have h35 : 3 ∣ 5 := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3
  exact (by decide : ¬ (3 ∣ 5)) h35

-- Non-coprime pairwise multiplicatively independent triple: c = ![3, 5, 15] in base 16.
example : IsDisjunctive 16 (multiStonehamSum 16 ![3, 5, 15]) := by
  refine isDisjunctive_multiStonehamSum 16 (by decide) (by decide) ![3, 5, 15] ?_ ?_
  · intro r
    fin_cases r <;> decide
  · intro r₁ r₂ hne u v hu hv hpow
    fin_cases r₁ <;> fin_cases r₂
    · exact hne rfl
    · have h3 : 3 ∣ 5 ^ v := hpow ▸ dvd_pow_self 3 (by omega)
      exact (by decide : ¬ (3 ∣ 5)) ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3)
    · have h5 : 5 ∣ 3 ^ u := hpow.symm ▸ dvd_trans (by decide : 5 ∣ 15) (dvd_pow_self 15 (by omega))
      exact (by decide : ¬ (5 ∣ 3)) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5)
    · have h5 : 5 ∣ 3 ^ v := hpow ▸ dvd_pow_self 5 (by omega)
      exact (by decide : ¬ (5 ∣ 3)) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5)
    · exact hne rfl
    · have h3 : 3 ∣ 5 ^ u := hpow.symm ▸ dvd_trans (by decide : 3 ∣ 15) (dvd_pow_self 15 (by omega))
      exact (by decide : ¬ (3 ∣ 5)) ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3)
    · have h5 : 5 ∣ 3 ^ v := hpow ▸ dvd_trans (by decide : 5 ∣ 15) (dvd_pow_self 15 (by omega))
      exact (by decide : ¬ (5 ∣ 3)) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5)
    · have h3 : 3 ∣ 5 ^ v := hpow ▸ dvd_trans (by decide : 3 ∣ 15) (dvd_pow_self 15 (by omega))
      exact (by decide : ¬ (3 ∣ 5)) ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3)
    · exact hne rfl

-- Direct instantiation of the power-saving bound for {3, 5}-smooth moduli.
example : ∃ σ : ℝ, 0 < σ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (M : ℕ), 1 ≤ M → (∀ p, p.Prime → p ∣ M → p ∈ ({3, 5} : Finset ℕ)) →
    ∀ (a : ℤ), Nat.Coprime a.natAbs M →
    ∀ (L : ℕ), (M : ℝ) ^ ((1 : ℝ) / 4) ≤ (L : ℝ) →
      ‖∑ n ∈ Finset.range L, eCircle ((a : ℝ) * (16 : ℝ) ^ n / (M : ℝ))‖ ≤
        C * (L : ℝ) * (M : ℝ) ^ (-σ) := by
  refine incomplete_geom_expSum_power_saving 16 (by decide) {3, 5} ?_ ((1 : ℝ) / 4) (by norm_num)
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> decide

-- Odd base b = 3 with p = 2 ∈ S and prime-order resonance 2 ∣ ord_7(3) = 6 (I2).
example : IsNormalInBase 3 (smoothBBP 3 {2, 7}) := by
  refine isNormalInBase_smoothBBP 3 (by decide) {2, 7} (by decide) ?_
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> decide

example : IsDisjunctive 3 (smoothBBP 3 {2, 7}) := by
  refine isDisjunctive_smoothBBP 3 (by decide) {2, 7} (by decide) ?_
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> decide

example : ∃ σ : ℝ, 0 < σ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (M : ℕ), 1 ≤ M → (∀ p, p.Prime → p ∣ M → p ∈ ({2, 7} : Finset ℕ)) →
    ∀ (a : ℤ), Nat.Coprime a.natAbs M →
    ∀ (N₁ N₂ : ℕ), (M : ℝ) ^ ((1 : ℝ) / 3) ≤ ((N₂ - N₁ : ℕ) : ℝ) →
      ‖∑ n ∈ Finset.Ico N₁ N₂, eCircle ((a : ℝ) * (3 : ℝ) ^ n / (M : ℝ))‖ ≤
        C * ((N₂ - N₁ : ℕ) : ℝ) * (M : ℝ) ^ (-σ) := by
  refine incomplete_geom_expSum_power_saving_Ico 3 (by decide) {2, 7} ?_
    ((1 : ℝ) / 3) (by norm_num)
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> decide

/--
info: 'PiDisjunctivity.Stoneham.isEquidistributed_of_weyl_criterion_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.isEquidistributed_of_weyl_criterion_pos

/--
info: 'PiDisjunctivity.Stoneham.isNormalInBase_iff_digitBlockFreq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.isNormalInBase_iff_digitBlockFreq

/--
info: 'PiDisjunctivity.Stoneham.isDisjunctive_of_isNormalInBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.isDisjunctive_of_isNormalInBase

/--
info: 'PiDisjunctivity.Stoneham.sum_prodTupleCount_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.sum_prodTupleCount_bound

/--
info: 'PiDisjunctivity.Stoneham.weyl_inequality_exact_rat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.weyl_inequality_exact_rat

/--
info: 'PiDisjunctivity.Stoneham.modOne_crt_decomp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.modOne_crt_decomp

/--
info: 'PiDisjunctivity.Stoneham.simultaneous_poly_truncation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.simultaneous_poly_truncation

/--
info: 'PiDisjunctivity.Stoneham.scaled_leading_den_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.scaled_leading_den_bounds

/--
info: 'PiDisjunctivity.Stoneham.leading_den_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.leading_den_bounds

/--
info: 'PiDisjunctivity.Stoneham.incomplete_geom_expSum_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.incomplete_geom_expSum_bound

/--
info: 'PiDisjunctivity.Stoneham.incomplete_geom_expSum_power_saving' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.incomplete_geom_expSum_power_saving

/--
info: 'PiDisjunctivity.Stoneham.incomplete_geom_expSum_power_saving_Ico' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.incomplete_geom_expSum_power_saving_Ico

/--
info: 'PiDisjunctivity.Stoneham.isNormalInBase_smoothBBP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.isNormalInBase_smoothBBP

/--
info: 'PiDisjunctivity.Stoneham.isDisjunctive_smoothBBP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.isDisjunctive_smoothBBP

/--
info: 'PiDisjunctivity.Stoneham.isNormalInBase_multiStonehamSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.isNormalInBase_multiStonehamSum

/--
info: 'PiDisjunctivity.Stoneham.isDisjunctive_multiStonehamSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.isDisjunctive_multiStonehamSum

/--
info: 'PiDisjunctivity.Stoneham.isNormalInBase_stonehamConst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.isNormalInBase_stonehamConst

/--
info: 'PiDisjunctivity.Stoneham.isDisjunctive_stonehamConst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.isDisjunctive_stonehamConst

/--
info: 'PiDisjunctivity.Stoneham.isNormalInBase_stoneham_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.isNormalInBase_stoneham_add

/--
info: 'PiDisjunctivity.Stoneham.isDisjunctive_stoneham_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.isDisjunctive_stoneham_add

end Wave2PhaseBAudit

section Wave2PhaseCAudit

open PiDisjunctivity

-- Concrete non-vacuous instantiations (Wall-C avoiding models & mirror forcing).
example : nullBBPFourRecurrence 2 ∈ Set.Ioo (0 : ℝ) (1 / 40) :=
  nullBBPFourRecurrence_avoids 1 (by decide)

example : wallCFRecurrence 1 ∈ Set.Ioo (31 / 350 : ℝ) (11 / 21) :=
  wallCFRecurrence_avoids 0

example : 0 ≤ wallCFKernel (1 / 2) :=
  wallCFKernel_nonneg ⟨by norm_num, by norm_num⟩

example : 11 ∣ (nullBBPFourPartialSumRat 1).den ∧ 13 ∣ (nullBBPFourPartialSumRat 1).den :=
  ⟨prime_dvd_nullBBPFourPartialSumRat_den_of_top_octave 1 11 (by decide) (by decide) (by decide),
   prime_dvd_nullBBPFourPartialSumRat_den_of_top_octave 1 13 (by decide) (by decide) (by decide)⟩

example : 13 ∣ (wallCFPartialSumRat 1).den :=
  prime_dvd_wallCFPartialSumRat_den_of_top_octave 1 13 (by decide) (by decide) (by decide)

example : 11 ∣ (mirrorBBPPartialSumRat 1).den ∧ ¬ 13 ∣ (mirrorBBPPartialSumRat 1).den :=
  ⟨prime_dvd_mirrorBBPPartialSumRat_den_of_top_octave_three_mod_four
      1 11 (by decide) (by decide) (by decide) (by decide),
   not_prime_dvd_mirrorBBPPartialSumRat_den_of_top_octave_one_mod_four
      1 13 (by decide) (by decide) (by decide)⟩

example : HasSum (fun j => (mirrorBBPRat j : ℝ) / (16 : ℝ) ^ j) Real.pi :=
  mirrorBBP_hasSum_pi

example : nullBBPFourCompressionConst 0 6 ≠ 0 :=
  nullBBPFourCompressionConst_ne_zero 0 6 (Or.inl ⟨by decide, by decide⟩)

-- Concrete non-vacuous instantiations (cancelling-dipole odd-poly countermodel).
example : dipoleOrbit 2 (fun m => decide (m % 2 = 0)) 1 ∈ Set.Ico (112 / 585 : ℝ) (4 / 15) :=
  dipoleOrbit_avoids 2 (by decide) (fun m => decide (m % 2 = 0)) 0

example : ¬ IsDisjunctive 16 (dipoleLimit 2 (fun m => decide (m % 2 = 0))) :=
  dipoleLimit_not_isDisjunctive 2 (fun m => decide (m % 2 = 0))

example : 0 < altDiff (fun m => (dipoleForcingRat 2 (fun k => decide (k % 2 = 0)) m : ℝ)) 2 0 :=
  dipoleForcing_k_monotone 2 (by decide) (fun k => decide (k % 2 = 0)) 0 2 (by decide)

example : ∃ C : ℕ, ∀ (b : ℕ → Bool) (n : ℕ),
    Odd (dipoleForcingRat 2 b n).den ∧
      (dipoleForcingRat 2 b n).den ≤ C * (n + 1) ^ 12 :=
  dipoleForcingRat_den_odd_and_poly 2 (by decide)

example : ∃ C : ℕ, ∀ (b : ℕ → Bool) (n : ℕ),
    Odd (dipoleOrbitRat 2 b (n + 1)).den ∧
      (dipoleOrbitRat 2 b (n + 1)).den ≤ C * (n + 1) ^ 10 :=
  dipoleOrbitRat_den_odd_and_poly 2 (by decide)

example : ∃ C : ℝ, ∀ (b : ℕ → Bool) (n : ℕ), 1 ≤ n →
    |(dipoleForcingRat 2 b n : ℝ) - 15 / (64 * (n : ℝ) ^ 2)| ≤ C / (n : ℝ) ^ 3 :=
  dipoleForcing_bbp_asymptotic 2 (by decide)

-- Concrete non-vacuous instantiations (C^r(Z_2) 2-adic isometry countermodel).
example : mahlerOrbit 2 2 (fun m => decide (m % 2 = 0)) 1 ∈ Set.Ico (112 / 585 : ℝ) (4 / 15) :=
  mahlerOrbit_avoids 2 2 (fun m => decide (m % 2 = 0)) 0

example : ¬ IsDisjunctive 16 (twoAdicXi 2 (fun m => decide (m % 2 = 0))) :=
  twoAdicXi_not_isDisjunctive 2 (fun m => decide (m % 2 = 0))

example : padicNorm 2
    (mahlerG 2 2 (fun m => decide (m % 2 = 0)) 5 - mahlerG 2 2 (fun m => decide (m % 2 = 0)) 1) =
    padicNorm 2 ((5 : ℚ) - (1 : ℚ)) :=
  mahlerG_twoAdic_isometry 2 2 (fun m => decide (m % 2 = 0)) 5 1

example : (∀ b n, Odd (mahlerG 2 2 b n).den) ∧
    ∃ C : ℕ, ∀ b n, (mahlerG 2 2 b n).den ≤ C * (n + 1) ^ 7 :=
  mahlerG_den_odd_and_poly 2 2

example : (∀ b n, Odd (mahlerOrbitRat 2 2 b n).den) ∧
    ∃ C : ℕ, ∀ b n, (mahlerOrbitRat 2 2 b n).den ≤ C * (n + 1) ^ 7 :=
  mahlerOrbitRat_den_odd_and_poly 2 2

example : ∃ C : ℝ, ∀ (b : ℕ → Bool) (n : ℕ), 1 ≤ n →
    |(mahlerG 2 2 b n : ℝ) - 15 / (64 * (n : ℝ) ^ 2)| ≤ C / (n : ℝ) ^ 3 :=
  mahlerG_bbp_asymptotic 2 2 (by decide)

/--
info: 'PiDisjunctivity.nullBBPFourRecurrence_avoids' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.nullBBPFourRecurrence_avoids

/--
info: 'PiDisjunctivity.nullBBPFour_hasSum_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.nullBBPFour_hasSum_zero

/--
info: 'PiDisjunctivity.nullBBPFourCompressionConst_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.nullBBPFourCompressionConst_ne_zero

/--
info: 'PiDisjunctivity.prod_top_octave_primes_dvd_nullBBPFourPartialSumRat_den' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.prod_top_octave_primes_dvd_nullBBPFourPartialSumRat_den

/--
info: 'PiDisjunctivity.wallCFKernel_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.wallCFKernel_nonneg

/--
info: 'PiDisjunctivity.wallCFRecurrence_avoids' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.wallCFRecurrence_avoids

/--
info: 'PiDisjunctivity.prod_top_octave_primes_dvd_wallCFPartialSumRat_den' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.prod_top_octave_primes_dvd_wallCFPartialSumRat_den

/--
info: 'PiDisjunctivity.mirrorBBP_hasSum_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.mirrorBBP_hasSum_pi

/--
info: 'PiDisjunctivity.prod_top_octave_three_mod_four_primes_dvd_mirrorBBPPartialSumRat_den' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.prod_top_octave_three_mod_four_primes_dvd_mirrorBBPPartialSumRat_den

/--
info: 'PiDisjunctivity.not_prime_dvd_mirrorBBPPartialSumRat_den_of_top_octave_one_mod_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.not_prime_dvd_mirrorBBPPartialSumRat_den_of_top_octave_one_mod_four

/--
info: 'PiDisjunctivity.dipoleForcing_k_monotone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.dipoleForcing_k_monotone

/--
info: 'PiDisjunctivity.dipoleForcing_bbp_asymptotic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.dipoleForcing_bbp_asymptotic

/--
info: 'PiDisjunctivity.dipoleForcingRat_den_odd_and_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.dipoleForcingRat_den_odd_and_poly

/--
info: 'PiDisjunctivity.dipolePartialSumRat_den_odd_and_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.dipolePartialSumRat_den_odd_and_poly

/--
info: 'PiDisjunctivity.dipoleOrbitRat_den_odd_and_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.dipoleOrbitRat_den_odd_and_poly

/--
info: 'PiDisjunctivity.dipoleForcing_hasSum_cantor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.dipoleForcing_hasSum_cantor

/--
info: 'PiDisjunctivity.dipoleOrbit_avoids' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.dipoleOrbit_avoids

/--
info: 'PiDisjunctivity.dipoleLimit_not_isDisjunctive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.dipoleLimit_not_isDisjunctive

/--
info: 'PiDisjunctivity.mahlerCoeff_twoAdic_decay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.mahlerCoeff_twoAdic_decay

/--
info: 'PiDisjunctivity.mahlerB_twoAdic_isometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.mahlerB_twoAdic_isometry

/--
info: 'PiDisjunctivity.mahlerG_twoAdic_isometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.mahlerG_twoAdic_isometry

/--
info: 'PiDisjunctivity.mahlerB_den_odd_and_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.mahlerB_den_odd_and_poly

/--
info: 'PiDisjunctivity.mahlerG_den_odd_and_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.mahlerG_den_odd_and_poly

/--
info: 'PiDisjunctivity.mahlerOrbitRat_den_odd_and_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.mahlerOrbitRat_den_odd_and_poly

/--
info: 'PiDisjunctivity.mahlerG_k_monotone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.mahlerG_k_monotone

/--
info: 'PiDisjunctivity.mahlerG_bbp_asymptotic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.mahlerG_bbp_asymptotic

/--
info: 'PiDisjunctivity.mahlerG_hasSum_xi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.mahlerG_hasSum_xi

/--
info: 'PiDisjunctivity.twoAdicXi_not_isDisjunctive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.twoAdicXi_not_isDisjunctive

/--
info: 'PiDisjunctivity.mahlerOrbit_avoids' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.mahlerOrbit_avoids

/--
info: 'PiDisjunctivity.twoAdicSmoothCountermodel_theorem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.twoAdicSmoothCountermodel_theorem

end Wave2PhaseCAudit

section Wave3StonehamAudit

open PiDisjunctivity PiDisjunctivity.Stoneham

-- Concrete non-vacuous instantiations for Target A (WeightedStonehamDichotomy)

/-- Weighted pairwise multiplicatively independent sum in base 16 is normal and disjunctive. -/
example :
    IsNormalInBase 16 (weightedMultiStonehamSum 16 ![2, 7] ![3, 5]) ∧
    IsDisjunctive 16 (weightedMultiStonehamSum 16 ![2, 7] ![3, 5]) := by
  have hindep : PairwiseMultIndep (![3, 5] : Fin 2 → ℕ) :=
    pairwiseMultIndep_of_pairwise_coprime ![3, 5]
      (by intro r; fin_cases r <;> norm_num)
      (by intro r₁ r₂ hne; fin_cases r₁ <;> fin_cases r₂ <;> simp_all <;> decide)
  refine ⟨isNormalInBase_weighted_multiStonehamSum 16 (by norm_num) (by norm_num) ![2, 7] ![3, 5]
      (by intro r; fin_cases r <;> norm_num)
      (by intro r; fin_cases r <;> norm_num)
      (by intro r; fin_cases r <;> decide) hindep,
    isDisjunctive_weighted_multiStonehamSum 16 (by norm_num) (by norm_num) ![2, 7] ![3, 5]
      (by intro r; fin_cases r <;> norm_num)
      (by intro r; fin_cases r <;> norm_num)
      (by intro r; fin_cases r <;> decide) hindep⟩

/-- Dependent prime-power weighted sum `3 * α_{16, 3} + 5 * α_{16, 9} + 2 * α_{16, 27}`
(violating `PairwiseMultIndep`) is unconditionally normal and disjunctive in base 16. -/
example :
    IsNormalInBase 16
      (weightedMultiStonehamSum 16 ![3, 5, 2] (fun r : Fin 3 => (![3, 3, 3] r) ^ (![1, 2, 3] r))) ∧
    IsDisjunctive 16
      (weightedMultiStonehamSum 16 ![3, 5, 2] (fun r : Fin 3 => (![3, 3, 3] r) ^ (![1, 2, 3] r))) := by
  refine ⟨isNormalInBase_weighted_primePower_stonehamSum 16 (by norm_num) (by norm_num)
      ![3, 5, 2] ![3, 3, 3] ![1, 2, 3]
      (by intro r; fin_cases r <;> norm_num)
      (by intro r; fin_cases r <;> decide)
      (by intro r; fin_cases r <;> norm_num)
      (by intro r; fin_cases r <;> decide),
    isDisjunctive_weighted_primePower_stonehamSum 16 (by norm_num) (by norm_num)
      ![3, 5, 2] ![3, 3, 3] ![1, 2, 3]
      (by intro r; fin_cases r <;> norm_num)
      (by intro r; fin_cases r <;> decide)
      (by intro r; fin_cases r <;> norm_num)
      (by intro r; fin_cases r <;> decide)⟩

/-- Odd-base `b = 3` dependent `2`-power weighted sum `α_{3, 2} + 7 * α_{3, 4}` is normal in base 3. -/
example :
    IsNormalInBase 3
      (weightedMultiStonehamSum 3 ![1, 7] (fun r : Fin 2 => (![2, 2] r) ^ (![1, 2] r))) :=
  isNormalInBase_weighted_primePower_stonehamSum 3 (by norm_num) (by norm_num)
    ![1, 7] ![2, 2] ![1, 2]
    (by intro r; fin_cases r <;> norm_num)
    (by intro r; fin_cases r <;> decide)
    (by intro r; fin_cases r <;> norm_num)
    (by intro r; fin_cases r <;> decide)

/-- Explicit `b = 2, g = 247` counterexample has zero digit at `n = 247 ^ 6` and is not base-2 normal. -/
example :
    baseDigit 2 counterexample247 (247 ^ 6) = 0 ∧
    ¬ IsNormalInBase 2 counterexample247 :=
  ⟨baseDigit_counterexample247_eq_zero 1 le_rfl (247 ^ 6) le_rfl (by norm_num),
   not_isNormalInBase_counterexample247⟩

-- Concrete non-vacuous instantiations for Target B (GrowingSmoothBBPNormal)

/-- Adaptive growing-smoothness BBP constant in base 16 is normal, disjunctive, and includes
multiples of `17` above any threshold. -/
example :
    IsNormalInBase 16 (growSmoothBBP 16 (adaptiveSmoothBound 16 (by norm_num))) ∧
    IsDisjunctive 16 (growSmoothBBP 16 (adaptiveSmoothBound 16 (by norm_num))) ∧
    ∃ m ≥ 1000, IsGrowSmooth (adaptiveSmoothBound 16 (by norm_num)) 16 m ∧ 17 ∣ m :=
  ⟨isNormalInBase_growSmoothBBP 16 (by norm_num),
   isDisjunctive_growSmoothBBP 16 (by norm_num),
   adaptiveSmoothBound_infinitely_many_multiples 16 (by norm_num) 17 (by decide) (by decide) 1000⟩

/-- Existential infinite-prime growing-smoothness BBP theorem instantiated at base 2. -/
example :
    ∃ y : ℕ → ℕ,
      Monotone y ∧
      Filter.Tendsto y Filter.atTop Filter.atTop ∧
      (∀ p : ℕ, p.Prime → Nat.Coprime p 2 → ∀ N : ℕ, ∃ m ≥ N, IsGrowSmooth y 2 m ∧ p ∣ m) ∧
      IsNormalInBase 2 (growSmoothBBP 2 y) ∧
      IsDisjunctive 2 (growSmoothBBP 2 y) :=
  exists_growSmoothBBP_isNormalInBase 2 le_rfl

-- Guarded axiom audits for WeightedStonehamDichotomy (8 declarations)

/--
info: 'PiDisjunctivity.Stoneham.weightedMultiStonehamSum_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.weightedMultiStonehamSum_nonneg

/--
info: 'PiDisjunctivity.Stoneham.isNormalInBase_weighted_multiStonehamSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.isNormalInBase_weighted_multiStonehamSum

/--
info: 'PiDisjunctivity.Stoneham.isDisjunctive_weighted_multiStonehamSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.isDisjunctive_weighted_multiStonehamSum

/--
info: 'PiDisjunctivity.Stoneham.isNormalInBase_weighted_primePower_stonehamSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.isNormalInBase_weighted_primePower_stonehamSum

/--
info: 'PiDisjunctivity.Stoneham.isDisjunctive_weighted_primePower_stonehamSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.isDisjunctive_weighted_primePower_stonehamSum

/--
info: 'PiDisjunctivity.Stoneham.baseDigit_counterexample247_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.baseDigit_counterexample247_eq_zero

/--
info: 'PiDisjunctivity.Stoneham.not_isNormalInBase_counterexample247' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.not_isNormalInBase_counterexample247

/--
info: 'PiDisjunctivity.Stoneham.exists_pos_weighted_multiStoneham_not_isNormalInBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.exists_pos_weighted_multiStoneham_not_isNormalInBase

-- Guarded axiom audits for GrowingSmoothBBPNormal (6 declarations)

/--
info: 'PiDisjunctivity.Stoneham.growSmooth_no_cancellation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.growSmooth_no_cancellation

/--
info: 'PiDisjunctivity.Stoneham.adaptiveSmoothBound_infinitely_many_multiples' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.adaptiveSmoothBound_infinitely_many_multiples

/--
info: 'PiDisjunctivity.Stoneham.tendsto_weyl_growSmoothBBP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.tendsto_weyl_growSmoothBBP

/--
info: 'PiDisjunctivity.Stoneham.isNormalInBase_growSmoothBBP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.isNormalInBase_growSmoothBBP

/--
info: 'PiDisjunctivity.Stoneham.isDisjunctive_growSmoothBBP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.isDisjunctive_growSmoothBBP

/--
info: 'PiDisjunctivity.Stoneham.exists_growSmoothBBP_isNormalInBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.exists_growSmoothBBP_isNormalInBase

-- Concrete non-vacuous instantiations for Target B Path I (ExplicitGrowingSmoothBBP)

/-- `explicitSmoothBound` computes concrete thresholds cleanly. -/
example : explicitSmoothBound 2 100 = 3 ∧ explicitSmoothBound 16 100 = 17 := by
  have h100 : Nat.log 2 100 = 6 := by
    refine le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by norm_num)))
      (Nat.le_log_of_pow_le (by norm_num) (by norm_num))
  have h6 : Nat.log 2 6 = 2 := by
    refine le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by norm_num)))
      (Nat.le_log_of_pow_le (by norm_num) (by norm_num))
  have h2 : Nat.log 2 2 = 1 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by norm_num)))
      (Nat.le_log_of_pow_le (by norm_num) (by norm_num))
  have hm3 : Nat.minFac 3 = 3 := (by decide : Nat.Prime 3).minFac_eq
  have hm17 : Nat.minFac 17 = 17 := (by decide : Nat.Prime 17).minFac_eq
  simp only [explicitSmoothBound, h100, h6, h2, Nat.reduceAdd, hm3, hm17]
  norm_num

/-- Explicit computable infinite-prime growing-smoothness BBP constant is normal and disjunctive
in base 16 and base 2, with every coprime prime (e.g. `17`, `19`) dividing arbitrarily large terms. -/
example :
    IsNormalInBase 16 (growSmoothBBP 16 (explicitSmoothBound 16)) ∧
    IsDisjunctive 16 (growSmoothBBP 16 (explicitSmoothBound 16)) ∧
    IsNormalInBase 2 (growSmoothBBP 2 (explicitSmoothBound 2)) ∧
    IsDisjunctive 2 (growSmoothBBP 2 (explicitSmoothBound 2)) ∧
    ∃ m ≥ 1000, IsGrowSmooth (explicitSmoothBound 16) 16 m ∧ 19 ∣ m :=
  ⟨isNormalInBase_explicitGrowSmoothBBP 16 (by norm_num),
   isDisjunctive_explicitGrowSmoothBBP 16 (by norm_num),
   isNormalInBase_explicitGrowSmoothBBP 2 le_rfl,
   isDisjunctive_explicitGrowSmoothBBP 2 le_rfl,
   explicitSmoothBound_infinitely_many_multiples 16 (by norm_num) 19 (by decide) (by decide) 1000⟩

-- Guarded axiom audits for Target B Path I & explicit constant exports (9 declarations)

/--
info: 'PiDisjunctivity.Stoneham.card_divisors_le_divisorBoundConst_mul_rpow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.card_divisors_le_divisorBoundConst_mul_rpow

/--
info: 'PiDisjunctivity.Stoneham.weyl_inequality_exact_rat_explicit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.weyl_inequality_exact_rat_explicit

/--
info: 'PiDisjunctivity.Stoneham.incomplete_geom_expSum_power_saving_explicit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.incomplete_geom_expSum_power_saving_explicit

/--
info: 'PiDisjunctivity.Stoneham.explicitSmoothBound_monotone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.explicitSmoothBound_monotone

/--
info: 'PiDisjunctivity.Stoneham.explicitSmoothBound_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.explicitSmoothBound_tendsto

/--
info: 'PiDisjunctivity.Stoneham.explicitSmoothBound_infinitely_many_multiples' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.explicitSmoothBound_infinitely_many_multiples

/--
info: 'PiDisjunctivity.Stoneham.tendsto_weyl_explicitGrowSmoothBBP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.tendsto_weyl_explicitGrowSmoothBBP

/--
info: 'PiDisjunctivity.Stoneham.isNormalInBase_explicitGrowSmoothBBP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.isNormalInBase_explicitGrowSmoothBBP

/--
info: 'PiDisjunctivity.Stoneham.isDisjunctive_explicitGrowSmoothBBP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.isDisjunctive_explicitGrowSmoothBBP

-- Concrete non-vacuous instantiations for Toy A1 (TwoTierSquarefreeBBPNormal)

/-- Fixed-`S` two-tier squarefree-prime BBP theorem instantiated at `b = 16, S = {3, 5}`
with `ε = 1` and a strictly increasing sequence of rough primes `p j ≥ 7` (`p j ∉ {3, 5}`). -/
example :
    ∃ (p n : ℕ → ℕ),
      StrictMono p ∧ StrictMono n ∧
      (∀ j, (p j).Prime ∧ (p j).Coprime 16 ∧ p j ∉ ({3, 5} : Finset ℕ)) ∧
      (∀ j, (∏ i ∈ Finset.range (j + 1), (p i : ℝ)) ^ (4 : ℝ) ≤ (n j : ℝ)) ∧
      IsNormalInBase 16 (twoTierSmoothBBP 16 {3, 5} p n) ∧
      IsDisjunctive 16 (twoTierSmoothBBP 16 {3, 5} p n) := by
  let nextPrime : ℕ → ℕ := fun m => Classical.choose (Nat.exists_infinite_primes (m + 1))
  have hnext : ∀ m, m + 1 ≤ nextPrime m ∧ (nextPrime m).Prime := fun m =>
    Classical.choose_spec (Nat.exists_infinite_primes (m + 1))
  let p : ℕ → ℕ := Nat.rec 7 (fun _ prev => nextPrime prev)
  have hp_step : ∀ j, p j < p (j + 1) := fun j => by
    have h := (hnext (p j)).1
    change p j < nextPrime (p j)
    omega
  have hp_mono : StrictMono p := strictMono_nat_of_lt_succ hp_step
  have hp_prime : ∀ j, (p j).Prime := fun j => by
    induction j with
    | zero => exact by decide
    | succ j _ => exact (hnext (p j)).2
  have hp_ge7 : ∀ j, 7 ≤ p j := fun j => hp_mono.monotone (Nat.zero_le j)
  have hp_cop : ∀ j, (p j).Coprime 16 := fun j => by
    have hge := hp_ge7 j
    have hne2 : p j ≠ 2 := by omega
    have h2 : (p j).Coprime 2 := ((hp_prime j).coprime_iff_not_dvd).mpr (fun hd =>
      hne2 ((Nat.prime_dvd_prime_iff_eq (hp_prime j) Nat.prime_two).mp hd))
    simpa only [show (16 : ℕ) = 2 ^ 4 by norm_num] using h2.pow_right 4
  have hp_notS : ∀ j, p j ∉ ({3, 5} : Finset ℕ) := fun j => by
    have hge := hp_ge7 j
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  let n : ℕ → ℕ := fun j => (∏ i ∈ Finset.range (j + 1), p i) ^ 4 + j
  have hn_mono : StrictMono n := fun i j hij => by
    have hprod_le : ∏ k ∈ Finset.range (i + 1), p k ≤ ∏ k ∈ Finset.range (j + 1), p k :=
      Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono (by omega))
        (fun k _ _ => (hp_prime k).one_le)
    have hpow : (∏ k ∈ Finset.range (i + 1), p k) ^ 4 ≤ (∏ k ∈ Finset.range (j + 1), p k) ^ 4 :=
      Nat.pow_le_pow_left hprod_le 4
    dsimp [n]
    omega
  have hgrowth : ∀ j, (∏ i ∈ Finset.range (j + 1), (Nat.cast (p i) : ℝ)) ^ ((3 : ℝ) + 1) ≤
      (Nat.cast (n j) : ℝ) := by
    intro j
    have h4 : ((3 : ℝ) + 1) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, Real.rpow_natCast]
    have hprod : (∏ i ∈ Finset.range (j + 1), (Nat.cast (p i) : ℝ)) ^ 4 =
        (Nat.cast ((∏ i ∈ Finset.range (j + 1), p i) ^ 4) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_prod]
    rw [hprod]
    exact Nat.cast_le.mpr (Nat.le_add_right _ j)
  have hS : ∀ q ∈ ({3, 5} : Finset ℕ), q.Prime ∧ q.Coprime 16 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> exact ⟨by decide, by decide⟩
  refine ⟨p, n, hp_mono, hn_mono, fun j => ⟨hp_prime j, hp_cop j, hp_notS j⟩,
    fun j => by simpa [show (3 : ℝ) + 1 = 4 by norm_num] using hgrowth j,
    isNormalInBase_twoTierSmoothBBP 16 (by norm_num) {3, 5} (by simp) hS p n
      (fun j => ⟨hp_prime j, hp_cop j⟩) hn_mono (by norm_num : (0 : ℝ) < 1) hgrowth,
    isDisjunctive_twoTierSmoothBBP 16 (by norm_num) {3, 5} (by simp) hS p n
      (fun j => ⟨hp_prime j, hp_cop j⟩) hn_mono (by norm_num : (0 : ℝ) < 1) hgrowth⟩

/-- Growing-smoothness two-tier squarefree-prime BBP theorem instantiated at `b = 2, ε = 1`
with an infinite strictly increasing sequence of odd primes `p j ≥ 5`. -/
example :
    ∃ p y n : ℕ → ℕ,
      StrictMono p ∧
      (∀ j, (p j).Prime ∧ (p j).Coprime 2) ∧
      Monotone y ∧
      Filter.Tendsto y Filter.atTop Filter.atTop ∧
      StrictMono n ∧
      (∀ j, y (n j) < p j) ∧
      (∀ j, (∏ i ∈ Finset.range (j + 1), (p i : ℝ)) ^ (4 : ℝ) ≤ (n j : ℝ)) ∧
      IsNormalInBase 2 (twoTierGrowBBP 2 y p n) ∧
      IsDisjunctive 2 (twoTierGrowBBP 2 y p n) := by
  let nextPrime : ℕ → ℕ := fun m => Classical.choose (Nat.exists_infinite_primes (m + 1))
  have hnext : ∀ m, m + 1 ≤ nextPrime m ∧ (nextPrime m).Prime := fun m =>
    Classical.choose_spec (Nat.exists_infinite_primes (m + 1))
  let p : ℕ → ℕ := Nat.rec 5 (fun _ prev => nextPrime prev)
  have hp_mono : StrictMono p := strictMono_nat_of_lt_succ fun j => by
    have h := (hnext (p j)).1
    change p j < nextPrime (p j)
    omega
  have hp_prime : ∀ j, (p j).Prime := fun j => by
    induction j with
    | zero => exact by decide
    | succ j _ => exact (hnext (p j)).2
  have hp_ge5 : ∀ j, 5 ≤ p j := fun j => hp_mono.monotone (Nat.zero_le j)
  have hp_cop : ∀ j, (p j).Coprime 2 := fun j => by
    have hge := hp_ge5 j
    exact ((hp_prime j).coprime_iff_not_dvd).mpr (fun hd =>
      (by omega : p j ≠ 2) ((Nat.prime_dvd_prime_iff_eq (hp_prime j) Nat.prime_two).mp hd))
  have hp1_le3 : smallestCoprimePrime 2 (by norm_num) ≤ 3 :=
    smallestCoprimePrime_le 2 (by norm_num) (by decide) (by decide)
  obtain ⟨y, n, hy_m, hy_t, hn_m, hlt, hgr, _, hnorm, hdisj⟩ :=
    exists_twoTierGrowBBP_isNormalInBase 2 le_rfl p hp_mono
      (fun j => ⟨hp_prime j, hp_cop j⟩)
      (fun j => lt_of_le_of_lt hp1_le3 (by have := hp_ge5 j; omega))
      (by norm_num : (0 : ℝ) < 1)
  exact ⟨p, y, n, hp_mono, fun j => ⟨hp_prime j, hp_cop j⟩, hy_m, hy_t, hn_m, hlt,
    fun j => by simpa [show (3 : ℝ) + 1 = 4 by norm_num] using hgr j, hnorm, hdisj⟩

-- Guarded axiom audits for Toy A1 (9 declarations)

/--
info: 'PiDisjunctivity.Stoneham.basePeriod_pow_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.basePeriod_pow_dvd

/--
info: 'PiDisjunctivity.Stoneham.multiplicity_pow_basePeriod_pow_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.multiplicity_pow_basePeriod_pow_le

/--
info: 'PiDisjunctivity.Stoneham.leadingDenLowerFactor_pow_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.leadingDenLowerFactor_pow_le

/--
info: 'PiDisjunctivity.Stoneham.incomplete_geom_expSum_bound_pow_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.incomplete_geom_expSum_bound_pow_base

/--
info: 'PiDisjunctivity.Stoneham.incomplete_geom_expSum_two_tier_adaptive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.incomplete_geom_expSum_two_tier_adaptive

/--
info: 'PiDisjunctivity.Stoneham.tendsto_weyl_twoTierSmoothBBP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.tendsto_weyl_twoTierSmoothBBP

/--
info: 'PiDisjunctivity.Stoneham.isNormalInBase_twoTierSmoothBBP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.isNormalInBase_twoTierSmoothBBP

/--
info: 'PiDisjunctivity.Stoneham.isDisjunctive_twoTierSmoothBBP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.isDisjunctive_twoTierSmoothBBP

/--
info: 'PiDisjunctivity.Stoneham.exists_twoTierGrowBBP_isNormalInBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.Stoneham.exists_twoTierGrowBBP_isNormalInBase

end Wave3StonehamAudit

namespace OneSidedBBPDisjunctivityAudit

open PiDisjunctivity

-- Full theorem-type audits for OneSidedBBPDisjunctivity (12 declarations).

example (x : ℝ) (P : ℕ) (hP : 0 < P) (w : ℕ) (epsilon : ℝ)
    (hepsilon : epsilon < 1 / (2 * (16 : ℝ) ^ w))
    (hdisc : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      |(hexadecimalPrefixIcoCount x P u v : ℝ) / (P : ℝ) - (v - u)| ≤ epsilon)
    (s : Fin w → Fin 16) :
    ∃ t < P, Int.fract ((16 : ℝ) ^ t * x) ∈
      Set.Ico (((blockValue w s : ℝ) + 1 / 4) / (16 : ℝ) ^ w)
        (((blockValue w s : ℝ) + 3 / 4) / (16 : ℝ) ^ w) :=
  quarter_interior_occurs_before_of_discrepancy x P hP w epsilon hepsilon hdisc s

example (w : ℕ) : 1 / (17 : ℝ) ^ (w + 1) < 1 / (2 * (16 : ℝ) ^ w) :=
  grid17_mesh_lt_half_cylinder w

example (w r : ℕ) (hr : 1 < r)
    (hcong : r ≡ 1 [MOD bbpCoverLcm (w + 1)]) (s : Fin w → Fin 16) :
    let N := (17 ^ (r + (w + 1)) - 1) / 8
    ∃ t < orderOf (16 : ZMod (bbpPartialSumRat N).den),
      Int.fract ((16 : ℝ) ^ t * (bbpPartialSumRat N : ℝ)) ∈
        Set.Ico (((blockValue w s : ℝ) + 1 / 4) / (16 : ℝ) ^ w)
          (((blockValue w s : ℝ) + 3 / 4) / (16 : ℝ) ^ w) :=
  bbpCover_prefix_quarter_interior_in_period w r hr hcong s

example (y : ℝ) (hy : 0 ≤ y) (N t w : ℕ) (S : ℝ) (s : Fin w → Fin 16)
    (hcell : Int.fract ((16 : ℝ) ^ t * S) ∈
      Set.Ico (((blockValue w s : ℝ) + 1 / 4) / (16 : ℝ) ^ w)
        (((blockValue w s : ℝ) + 3 / 4) / (16 : ℝ) ^ w))
    (z : ℤ) (δ : ℝ)
    (heq : (16 : ℝ) ^ (N + t) * y = (16 : ℝ) ^ t * S + (z : ℝ) + δ)
    (hδ : |δ| < 1 / (4 * (16 : ℝ) ^ w)) :
    ∀ i : Fin w, baseDigit 16 y (N + t + i.val) = (s i).val :=
  word_occurs_of_quarter_interior_perturbation y hy N t w S s hcell z δ heq hδ

example (N t w : ℕ) (hN : 16 ^ w ≤ N) (s : Fin w → Fin 16)
    (hcell : Int.fract ((16 : ℝ) ^ t * (bbpPartialSumRat N : ℝ)) ∈
      Set.Ico (((blockValue w s : ℝ) + 1 / 4) / (16 : ℝ) ^ w)
        (((blockValue w s : ℝ) + 3 / 4) / (16 : ℝ) ^ w))
    (z : ℤ)
    (hblock : |(bbpPartialSum (N + t) - (16 : ℝ) ^ t * bbpPartialSum N) - (z : ℝ)| <
      1 / (8 * (16 : ℝ) ^ w)) :
    ∀ i : Fin w, baseDigit 16 Real.pi (N + t + i.val) = (s i).val :=
  pi_word_of_bbpPrefix_block_perturbation N t w hN s hcell z hblock

example (x : ℝ) (hx : 0 ≤ x) (h : IsDisjunctive 16 x) : Irrational x :=
  irrational_of_isDisjunctive x hx h

example (k : ℕ) : 0 < dipole17Block k :=
  dipole17Block_pos k

example : Summable dipole17Block :=
  summable_dipole17Block

example : 0 < dipole17BBPConst ∧ Irrational dipole17BBPConst ∧
    IsDisjunctive 16 dipole17BBPConst ∧ ¬ Stoneham.IsNormalInBase 16 dipole17BBPConst :=
  ⟨dipole17BBPConst_pos, irrational_dipole17BBPConst,
    isDisjunctive_dipole17BBPConst, not_isNormalInBase_dipole17BBPConst⟩

-- Concrete boundary instantiations: empty word `w = 0`, single digit `w = 1` with both negative
-- and positive signed perturbations, and stage-0 anchor/span definitional checks.

example : dipole17Anchor 0 = 1 ∧ dipole17Span 0 = 68 ∧ dipole17Anchor 1 = 1136 :=
  ⟨rfl, rfl, rfl⟩

example : ∀ i : Fin 0,
    baseDigit 16 (3 / 8 : ℝ) (0 + 0 + i.val) = ((Fin.elim0 : Fin 0 → Fin 16) i).val :=
  word_occurs_of_quarter_interior_perturbation (3 / 8) (by norm_num) 0 0 0 (1 / 2) Fin.elim0
    (by
      rw [show blockValue 0 (Fin.elim0 : Fin 0 → Fin 16) = 0 from rfl, pow_zero, one_mul,
        Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
      exact ⟨by norm_num, by norm_num⟩)
    0 (-1 / 8) (by norm_num) (by norm_num)

example : (∃ n, ∀ i : Fin 2,
    baseDigit 16 dipole17BBPConst (n + i.val) = (fun _ : Fin 2 => (⟨0, by decide⟩ : Fin 16)) i) :=
  isDisjunctive_dipole17BBPConst 2 (fun _ => ⟨0, by decide⟩)

-- Concrete `w = 1` signed-perturbation boundary checks (negative and positive `δ`) for digit `12`.
example : baseDigit 16 ((12 + 1 / 2 - 1 / 8 : ℝ) / 16) 0 = 12 ∧
    baseDigit 16 ((12 + 1 / 2 + 1 / 8 : ℝ) / 16) 0 = 12 := by
  let s12 : Fin 1 → Fin 16 := fun _ => ⟨12, by decide⟩
  have hbv : blockValue 1 s12 = 12 := by decide
  have hcell : Int.fract ((16 : ℝ) ^ 0 * ((12 + 1 / 2 : ℝ) / 16)) ∈
      Set.Ico (((blockValue 1 s12 : ℝ) + 1 / 4) / (16 : ℝ) ^ 1)
        (((blockValue 1 s12 : ℝ) + 3 / 4) / (16 : ℝ) ^ 1) := by
    rw [hbv, pow_zero, one_mul, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
    exact ⟨by norm_num, by norm_num⟩
  have hneg := word_occurs_of_quarter_interior_perturbation
    ((12 + 1 / 2 - 1 / 8 : ℝ) / 16) (by norm_num) 0 0 1 ((12 + 1 / 2 : ℝ) / 16) s12 hcell
    0 (-1 / 128) (by norm_num) (by norm_num) ⟨0, by decide⟩
  have hpos := word_occurs_of_quarter_interior_perturbation
    ((12 + 1 / 2 + 1 / 8 : ℝ) / 16) (by norm_num) 0 0 1 ((12 + 1 / 2 : ℝ) / 16) s12 hcell
    0 (1 / 128) (by norm_num) (by norm_num) ⟨0, by decide⟩
  exact ⟨hneg, hpos⟩

-- Guarded axiom audits for OneSidedBBPDisjunctivity (12 declarations).

/--
info: 'PiDisjunctivity.quarter_interior_occurs_before_of_discrepancy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.quarter_interior_occurs_before_of_discrepancy

/--
info: 'PiDisjunctivity.grid17_mesh_lt_half_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.grid17_mesh_lt_half_cylinder

/--
info: 'PiDisjunctivity.bbpCover_prefix_quarter_interior_in_period' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpCover_prefix_quarter_interior_in_period

/--
info: 'PiDisjunctivity.word_occurs_of_quarter_interior_perturbation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.word_occurs_of_quarter_interior_perturbation

/--
info: 'PiDisjunctivity.pi_word_of_bbpPrefix_block_perturbation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.pi_word_of_bbpPrefix_block_perturbation

/--
info: 'PiDisjunctivity.irrational_of_isDisjunctive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_of_isDisjunctive

/--
info: 'PiDisjunctivity.dipole17Block_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.dipole17Block_pos

/--
info: 'PiDisjunctivity.summable_dipole17Block' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.summable_dipole17Block

/--
info: 'PiDisjunctivity.dipole17BBPConst_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.dipole17BBPConst_pos

/--
info: 'PiDisjunctivity.isDisjunctive_dipole17BBPConst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.isDisjunctive_dipole17BBPConst

/--
info: 'PiDisjunctivity.irrational_dipole17BBPConst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_dipole17BBPConst

/--
info: 'PiDisjunctivity.not_isNormalInBase_dipole17BBPConst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.not_isNormalInBase_dipole17BBPConst

end OneSidedBBPDisjunctivityAudit

namespace MultiShiftNonCollapseAudit

open PiDisjunctivity

-- Full theorem-type audits for MultiShiftNonCollapse (10 declarations).

example (d : ℕ) (u : Fin d → ℤ) (n : ℕ) :
    (16 : ℝ) ^ n * ((bbpMultiShiftMultiplier d u : ℝ) * Real.pi) =
      bbpMultiShiftPrefix d u n + bbpMultiShiftTail d u n :=
  bbpMultiShift_split d u n

example (d : ℕ) (u : Fin d → ℤ) :
    Filter.Tendsto (bbpMultiShiftTail d u) Filter.atTop (nhds 0) :=
  tendsto_bbpMultiShiftTail d u

example (d : ℕ) (u : Fin d → ℤ) (hM : bbpMultiShiftMultiplier d u ≠ 0) :
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, Int.fract (bbpMultiShiftPrefix d u n) ∈ Set.Ioo a b) ↔
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, bbpRecurrence (n + 1) ∈ Set.Ioo a b) :=
  bbpMultiShift_hitsOpenIntervals_late_iff d u hM

example (β : ℝ) (hβ : Irrational β) (δ : ℝ) (hδ : δ < 1 / 17) (N : ℕ) :
    ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * β) ∈ Set.Ioo δ (1 - δ) :=
  irrational_cofinal_fract_mem_Ioo β hβ δ hδ N

example (n : ℕ) :
    Int.fract ((16 : ℝ) ^ n * (1 / 17 : ℝ)) ∉ Set.Ioo (1 / 17 : ℝ) (16 / 17) :=
  rat_one_div_seventeen_fract_not_mem_Ioo n

example (d : ℕ) (u : Fin d → ℤ) (hM : bbpMultiShiftMultiplier d u ≠ 0)
    (δ : ℝ) (hδ : δ < 1 / 17) (N : ℕ) :
    ∃ n ≥ N, Int.fract (bbpMultiShiftPrefix d u n) ∈ Set.Ioo δ (1 - δ) :=
  bbpMultiShiftPrefix_cofinal_mem_Ioo d u hM δ hδ N

example (δ : ℝ) (hδ : δ < 1 / 17) (N : ℕ) :
    ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo δ (1 - δ) :=
  pi_orbit_cofinal_mem_Ioo δ hδ N

example (δ : ℝ) (hδ : δ < 1 / 17) (N : ℕ) :
    ∃ n ≥ N, bbpRecurrence (n + 1) ∈ Set.Ioo δ (1 - δ) :=
  bbpRecurrence_cofinal_mem_Ioo δ hδ N

example (n : ℕ) (hn : 1 ≤ n) :
    Int.fract ((nullBBPFourPartialSumRat (n + 1) : ℝ) - (nullBBPFourPartialSumRat n : ℝ)) ∉
      Set.Ioo (1 / 18 : ℝ) (17 / 18) :=
  nullBBPFour_shift1_not_mem_Ioo n hn

example (n : ℕ) (hn : 15 ≤ n) :
    Int.fract ((wallCFPartialSumRat (n + 3) : ℝ) - (wallCFPartialSumRat n : ℝ)) ∉
      Set.Ioo (1 / 18 : ℝ) (17 / 18) :=
  wallCF_shift3_not_mem_Ioo n hn

-- Concrete boundary instantiations: `d = 0` empty zero multiplier, nonempty zero multiplier
-- `u = (-16, 1)` (`M_u = 0`), negative multiplier `u = (-1)` (`M_u = -1`), and positive
-- multipliers `u = (-1, 1)` (`M_u = 15`) and `u = (-1, 0, 0, 1)` (`M_u = 4095`).

example : bbpMultiShiftMultiplier 0 Fin.elim0 = 0 := rfl

example : bbpMultiShiftMultiplier 2 ![(-16 : ℤ), 1] = 0 ∧
    bbpMultiShiftMultiplier 1 ![(-1 : ℤ)] = -1 ∧
    bbpMultiShiftMultiplier 2 ![(-1 : ℤ), 1] = 15 ∧
    bbpMultiShiftMultiplier 4 ![(-1 : ℤ), 0, 0, 1] = 4095 := by
  decide

example :
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, Int.fract (bbpMultiShiftPrefix 1 ![(-1 : ℤ)] n) ∈ Set.Ioo a b) ↔
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N : ℕ, ∃ n ≥ N, bbpRecurrence (n + 1) ∈ Set.Ioo a b) :=
  bbpMultiShift_hitsOpenIntervals_late_iff 1 ![(-1 : ℤ)] (by decide)

example (N : ℕ) :
    (∃ n ≥ N, bbpRecurrence (n + 1) ∈ Set.Ioo (1 / 18 : ℝ) (17 / 18)) ∧
    (∃ n ≥ N, Int.fract (bbpMultiShiftPrefix 1 ![(-1 : ℤ)] n) ∈
      Set.Ioo (1 / 18 : ℝ) (17 / 18)) ∧
    (∃ n ≥ N, Int.fract (bbpMultiShiftPrefix 2 ![(-1 : ℤ), 1] n) ∈
      Set.Ioo (1 / 18 : ℝ) (17 / 18)) ∧
    (∃ n ≥ N, Int.fract (bbpMultiShiftPrefix 4 ![(-1 : ℤ), 0, 0, 1] n) ∈
      Set.Ioo (1 / 18 : ℝ) (17 / 18)) := by
  rw [show (17 / 18 : ℝ) = 1 - 1 / 18 by norm_num]
  exact ⟨bbpRecurrence_cofinal_mem_Ioo (1 / 18) (by norm_num) N,
    bbpMultiShiftPrefix_cofinal_mem_Ioo 1 ![(-1 : ℤ)] (by decide) (1 / 18) (by norm_num) N,
    bbpMultiShiftPrefix_cofinal_mem_Ioo 2 ![(-1 : ℤ), 1] (by decide) (1 / 18) (by norm_num) N,
    bbpMultiShiftPrefix_cofinal_mem_Ioo 4 ![(-1 : ℤ), 0, 0, 1] (by decide)
      (1 / 18) (by norm_num) N⟩

example : Int.fract ((16 : ℝ) ^ 0 * (1 / 17 : ℝ)) ∉ Set.Ioo (1 / 17 : ℝ) (16 / 17) ∧
    Int.fract ((16 : ℝ) ^ 1 * (1 / 17 : ℝ)) ∉ Set.Ioo (1 / 17 : ℝ) (16 / 17) ∧
    Int.fract ((nullBBPFourPartialSumRat 2 : ℝ) - (nullBBPFourPartialSumRat 1 : ℝ)) ∉
      Set.Ioo (1 / 18 : ℝ) (17 / 18) ∧
    Int.fract ((wallCFPartialSumRat 18 : ℝ) - (wallCFPartialSumRat 15 : ℝ)) ∉
      Set.Ioo (1 / 18 : ℝ) (17 / 18) :=
  ⟨rat_one_div_seventeen_fract_not_mem_Ioo 0,
    rat_one_div_seventeen_fract_not_mem_Ioo 1,
    nullBBPFour_shift1_not_mem_Ioo 1 le_rfl,
    wallCF_shift3_not_mem_Ioo 15 le_rfl⟩

-- Guarded axiom audits for MultiShiftNonCollapse (10 declarations).

/--
info: 'PiDisjunctivity.bbpMultiShift_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpMultiShift_split

/--
info: 'PiDisjunctivity.tendsto_bbpMultiShiftTail' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.tendsto_bbpMultiShiftTail

/--
info: 'PiDisjunctivity.bbpMultiShift_hitsOpenIntervals_late_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpMultiShift_hitsOpenIntervals_late_iff

/--
info: 'PiDisjunctivity.irrational_cofinal_fract_mem_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_cofinal_fract_mem_Ioo

/--
info: 'PiDisjunctivity.rat_one_div_seventeen_fract_not_mem_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.rat_one_div_seventeen_fract_not_mem_Ioo

/--
info: 'PiDisjunctivity.bbpMultiShiftPrefix_cofinal_mem_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpMultiShiftPrefix_cofinal_mem_Ioo

/--
info: 'PiDisjunctivity.pi_orbit_cofinal_mem_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.pi_orbit_cofinal_mem_Ioo

/--
info: 'PiDisjunctivity.bbpRecurrence_cofinal_mem_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpRecurrence_cofinal_mem_Ioo

/--
info: 'PiDisjunctivity.nullBBPFour_shift1_not_mem_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.nullBBPFour_shift1_not_mem_Ioo

/--
info: 'PiDisjunctivity.wallCF_shift3_not_mem_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.wallCF_shift3_not_mem_Ioo

end MultiShiftNonCollapseAudit

section AcceleratedFiveAdicShadowAudit

open PiDisjunctivity

-- Full-type signature audits for all 20 public theorems in `AcceleratedFiveAdicShadow.lean`.

example (M r d a j : ℕ) (hM : M.Coprime 10) (hr : 1 ≤ r)
    (hb : ∀ p : ℕ, p.Prime → p ∣ M → (p - 1).factorization 5 ≤ r - 1)
    (ha : a.Coprime 5) :
    ∃ t : ℕ, Int.fract ((16 : ℝ) ^ t * ((a : ℝ) / (5 ^ (d + r) * M))) =
      Int.fract ((a : ℝ) / (5 ^ (d + r) * M) + j / (5 : ℝ) ^ d) :=
  PrimeGrid5.rationalGrid5 M r d a j hM hr hb ha

example (M r d a : ℕ) (hM : M.Coprime 10) (hr : 1 ≤ r)
    (hb : ∀ p : ℕ, p.Prime → p ∣ M → (p - 1).factorization 5 ≤ r - 1)
    (ha : a.Coprime (5 ^ (d + r) * M))
    (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    |(((Finset.range (orderOf (16 : ZMod (5 ^ (d + r) * M)))).filter
        (fun t => Int.fract ((16 : ℝ) ^ t * ((a : ℝ) / (5 ^ (d + r) * M : ℕ))) ∈
          Set.Ico u v)).card : ℝ) /
      (orderOf (16 : ZMod (5 ^ (d + r) * M)) : ℝ) - (v - u)| < 1 / (5 : ℝ) ^ d :=
  PrimeGrid5.rational_period_grid5_discrepancy M r d a hM hr hb ha u v hu huv hv

example (m : ℕ) :
    bbpTail m =
      ∫ x in (0 : ℝ)..1,
        x ^ (8 * m + 8) * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8) :=
  bbpTail_eq_integral m

example (N k : ℕ) (hk : k ≤ N) :
    (16 : ℝ) ^ N * Real.pi - (bbpAccelShadowRat N k : ℝ) =
      (16 / 15 : ℝ) ^ k * (-1 : ℝ) ^ k *
        ∫ x in (0 : ℝ)..1,
          x ^ (8 * (N - k) + 8) * (1 - x ^ 8) ^ k *
            (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8) :=
  bbpAccelShadow_error_eq_integral N k hk

example (N k : ℕ) (hk : 2 * k ≤ N + 1) :
    |(16 : ℝ) ^ N * Real.pi - (bbpAccelShadowRat N k : ℝ)| ≤ (4 / 15 : ℝ) ^ (k + 1) :=
  abs_pow_mul_pi_sub_bbpAccelShadow_le N k hk

example (N k t : ℕ) (hk : 2 * k ≤ N + 1) :
    |(16 : ℝ) ^ (N + t) * Real.pi - (16 : ℝ) ^ t * (bbpAccelShadowRat N k : ℝ)| ≤
      (16 : ℝ) ^ t * (4 / 15 : ℝ) ^ (k + 1) :=
  abs_shifted_pi_sub_bbpAccelShadow_le N k t hk

example (N k : ℕ) (hk : 2 * k ≤ N + 1) :
    0 < bbpAccelShadowRat N k :=
  bbpAccelShadowRat_pos N k hk

example (r : ℕ) :
    8 * ((5 ^ (2 * r) - 1) / 8) + 1 = 5 ^ (2 * r) :=
  bbpAnchor5_eq r

example (N k : ℕ) :
    (bbpAccelShadowRat N k).den ∣
      15 ^ k * ∏ j ∈ Finset.range (k + 1), (bbpPartialSumRat (N - j)).den :=
  bbpAccelShadowRat_den_dvd N k

example (N k : ℕ) :
    Odd (bbpAccelShadowRat N k).den :=
  bbpAccelShadowRat_den_odd N k

example (r k : ℕ) (hr : 1 ≤ r) (hk : k ≤ (5 ^ (2 * r) - 1) / 8) :
    padicValRat 5 (bbpAccelShadowRat ((5 ^ (2 * r) - 1) / 8) k) =
      -((2 * r + k : ℕ) : ℤ) :=
  bbpAccelShadowRat_val5 r k hr hk

example (r k : ℕ) (hr : 1 ≤ r) (hk : k ≤ (5 ^ (2 * r) - 1) / 8) :
    ∃ D : ℕ,
      (bbpAccelShadowRat ((5 ^ (2 * r) - 1) / 8) k).den = 5 ^ (2 * r + k) * D ∧
      D.Coprime 10 ∧
      (∀ p : ℕ, p.Prime → p ∣ D → (p - 1).factorization 5 ≤ 2 * r - 1) :=
  bbpAccelShadowRat_den_decomposition5 r k hr hk

example (r k j : ℕ) (hr : 1 ≤ r) (hk : 2 * k ≤ (5 ^ (2 * r) - 1) / 8 + 1) :
    let N := (5 ^ (2 * r) - 1) / 8
    let R := bbpAccelShadowRat N k
    ∃ t < orderOf (16 : ZMod R.den),
      Int.fract ((16 : ℝ) ^ t * (R : ℝ)) = Int.fract ((R : ℝ) + (j : ℝ) / (5 : ℝ) ^ k) :=
  bbpAccelShadow_grid_in_period r k j hr hk

example (r k : ℕ) (hr : 1 ≤ r) (hk : 2 * k ≤ (5 ^ (2 * r) - 1) / 8 + 1)
    (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    let N := (5 ^ (2 * r) - 1) / 8
    let R := bbpAccelShadowRat N k
    let P := orderOf (16 : ZMod R.den)
    |(((Finset.range P).filter
        (fun t => Int.fract ((16 : ℝ) ^ t * (R : ℝ)) ∈ Set.Ico u v)).card : ℝ) /
      (P : ℝ) - (v - u)| < 1 / (5 : ℝ) ^ k :=
  bbpAccelShadow_period_discrepancy r k hr hk u v hu huv hv

example (n : ℕ) :
    teleStarPartialSumRat n = (16 : ℚ) ^ (n + 1) - 1 / (8 * (n : ℚ) + 9) :=
  teleStarPartialSumRat_eq n

example (r : ℕ) (hr : 1 ≤ r) :
    let N := (5 ^ (2 * r) - 1) / 8
    let k := N / 2
    padicValRat 5 (teleStarShadowRat N k) = -((2 * r + k : ℕ) : ℤ) :=
  teleStarShadowRat_val5 r hr

example (N k : ℕ) (hkN : k ≤ N) (heven : Even k) :
    (teleStarShadowRat N k : ℝ) < (16 : ℝ) ^ (N + 1) :=
  teleStarShadow_lt_pow_of_even N k hkN heven

example {α : Type*} [DecidableEq α] (L : ℕ) (f : Fin L → α) :
    L ^ 2 ≤ (Finset.univ.image f).card * (L + 2 * strictCollisionCount L f) :=
  sq_le_card_image_mul_add_two_mul_strictCollisionCount L f

example (x y u v b : ℝ) (hx : Int.fract x ∈ Set.Ico u v) (hxy : |x - y| ≤ b) :
    circleThickenedIco u v b (Int.fract y) :=
  fract_mem_circleThickenedIco_of_abs_sub_le x y u v b hx hxy

example (m : ℕ) (x u v b : ℝ) [DecidablePred (circleThickenedIco u v b)]
    (huv : u ≤ v) (hb : 0 ≤ b) (hlen : (v - u) + 2 * b ≤ 1) :
    ((((Finset.range m).filter
        (fun j : ℕ => circleThickenedIco u v b (Int.fract (x + (j : ℝ) / m)))).card : ℝ)) <
      (m : ℝ) * ((v - u) + 2 * b) + 1 :=
  shiftedGrid_circleThickenedIco_count_lt m x u v b huv hb hlen

-- Concrete boundary instantiations: `k = 0` identity recovery, `r = 1` (`N = 3, k = 1`, `v_5 = -3`
-- on both `R_{3,1}` and `R^*_{3,1}`), even `k = 0, 2` on `A_*`, `L = 0, 4` on Cauchy-Schwarz
-- collision counting, and wrap-around `b`-thickened interval `[0, 1/8)` (`u - b = -1/16 < 0`).

example (N : ℕ) : bbpAccelShadowRat N 0 = bbpPartialSumRat N := by
  unfold bbpAccelShadowRat bbpBackwardDiffRat
  simp

example :
    padicValRat 5 (bbpAccelShadowRat 3 1) = -3 ∧
    padicValRat 5 (teleStarShadowRat 3 1) = -3 ∧
    |(16 : ℝ) ^ 3 * Real.pi - (bbpAccelShadowRat 3 1 : ℝ)| ≤ (4 / 15 : ℝ) ^ 2 ∧
    (teleStarShadowRat 0 0 : ℝ) < (16 : ℝ) ^ 1 ∧
    (teleStarShadowRat 4 2 : ℝ) < (16 : ℝ) ^ 5 :=
  ⟨bbpAccelShadowRat_val5 1 1 le_rfl (by decide),
    teleStarShadowRat_val5 1 le_rfl,
    abs_pow_mul_pi_sub_bbpAccelShadow_le 3 1 (by decide),
    teleStarShadow_lt_pow_of_even 0 0 le_rfl (by decide),
    teleStarShadow_lt_pow_of_even 4 2 (by decide) (by decide)⟩

example :
    let f0 : Fin 0 → ℕ := Fin.elim0
    let f4 : Fin 4 → ℕ := ![0, 1, 0, 1]
    strictCollisionCount 0 f0 = 0 ∧
    0 ^ 2 ≤ (Finset.univ.image f0).card * (0 + 2 * strictCollisionCount 0 f0) ∧
    strictCollisionCount 4 f4 = 2 ∧
    4 ^ 2 ≤ (Finset.univ.image f4).card * (4 + 2 * strictCollisionCount 4 f4) ∧
    circleThickenedIco 0 (1 / 8) (1 / 16) (Int.fract (-1 / 32 : ℝ)) := by
  refine ⟨by decide, sq_le_card_image_mul_add_two_mul_strictCollisionCount 0 Fin.elim0,
    by decide, sq_le_card_image_mul_add_two_mul_strictCollisionCount 4 ![0, 1, 0, 1], ?_⟩
  have hx : Int.fract (0 : ℝ) ∈ Set.Ico (0 : ℝ) (1 / 8) := by
    rw [Int.fract_zero]
    exact ⟨le_rfl, by norm_num⟩
  exact fract_mem_circleThickenedIco_of_abs_sub_le 0 (-1 / 32) 0 (1 / 8) (1 / 16) hx (by norm_num)

example :
    ((((@Finset.filter ℕ
        (fun j : ℕ => circleThickenedIco (0 : ℝ) (1 / 8) (1 / 16)
          (Int.fract ((0 : ℝ) + (j : ℝ) / 8)))
        (fun j => Classical.decPred (circleThickenedIco (0 : ℝ) (1 / 8) (1 / 16))
          (Int.fract ((0 : ℝ) + (j : ℝ) / 8)))
        (Finset.range 8)).card : ℝ)) <
      (8 : ℝ) * (((1 / 8 : ℝ) - 0) + 2 * (1 / 16)) + 1) :=
  @shiftedGrid_circleThickenedIco_count_lt 8 0 0 (1 / 8) (1 / 16)
    (Classical.decPred _) (by norm_num) (by norm_num) (by norm_num)

-- Guarded axiom audits for AcceleratedFiveAdicShadow (20 declarations).

/--
info: 'PiDisjunctivity.PrimeGrid5.rationalGrid5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.PrimeGrid5.rationalGrid5

/--
info: 'PiDisjunctivity.PrimeGrid5.rational_period_grid5_discrepancy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.PrimeGrid5.rational_period_grid5_discrepancy

/--
info: 'PiDisjunctivity.bbpTail_eq_integral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpTail_eq_integral

/--
info: 'PiDisjunctivity.bbpAccelShadow_error_eq_integral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpAccelShadow_error_eq_integral

/--
info: 'PiDisjunctivity.abs_pow_mul_pi_sub_bbpAccelShadow_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.abs_pow_mul_pi_sub_bbpAccelShadow_le

/--
info: 'PiDisjunctivity.abs_shifted_pi_sub_bbpAccelShadow_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.abs_shifted_pi_sub_bbpAccelShadow_le

/--
info: 'PiDisjunctivity.bbpAccelShadowRat_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpAccelShadowRat_pos

/--
info: 'PiDisjunctivity.bbpAnchor5_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpAnchor5_eq

/--
info: 'PiDisjunctivity.bbpAccelShadowRat_den_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpAccelShadowRat_den_dvd

/--
info: 'PiDisjunctivity.bbpAccelShadowRat_den_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpAccelShadowRat_den_odd

/--
info: 'PiDisjunctivity.bbpAccelShadowRat_val5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpAccelShadowRat_val5

/--
info: 'PiDisjunctivity.bbpAccelShadowRat_den_decomposition5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpAccelShadowRat_den_decomposition5

/--
info: 'PiDisjunctivity.bbpAccelShadow_grid_in_period' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpAccelShadow_grid_in_period

/--
info: 'PiDisjunctivity.bbpAccelShadow_period_discrepancy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpAccelShadow_period_discrepancy

/--
info: 'PiDisjunctivity.teleStarPartialSumRat_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.teleStarPartialSumRat_eq

/--
info: 'PiDisjunctivity.teleStarShadowRat_val5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.teleStarShadowRat_val5

/--
info: 'PiDisjunctivity.teleStarShadow_lt_pow_of_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.teleStarShadow_lt_pow_of_even

/--
info: 'PiDisjunctivity.sq_le_card_image_mul_add_two_mul_strictCollisionCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.sq_le_card_image_mul_add_two_mul_strictCollisionCount

/--
info: 'PiDisjunctivity.fract_mem_circleThickenedIco_of_abs_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.fract_mem_circleThickenedIco_of_abs_sub_le

/--
info: 'PiDisjunctivity.shiftedGrid_circleThickenedIco_count_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.shiftedGrid_circleThickenedIco_count_lt

end AcceleratedFiveAdicShadowAudit

/-! ## Collision-to-Visitation Bridge, `4 C` Non-Separation, Euler–Beta, Chord Slopes -/

section CollisionVisitationBridgeAudit

open PiDisjunctivity

example (B q c : ℕ) (hc : c < B) :
    ((Finset.range (B ^ q)).filter (fun u => ∀ s < q, (u / B ^ s) % B ≠ c)).card =
      (B - 1) ^ q :=
  card_filter_baseDigit_ne B q c hc

example (w m c : ℕ) (hc : c < 16 ^ w) :
    ((Finset.range (16 ^ m)).filter
      (fun u => ∀ s < m / w, ((u / 16 ^ (m % w)) / (16 ^ w) ^ s) % 16 ^ w ≠ c)).card ≤
      (16 ^ w - 1) ^ (m / w) * 16 ^ (m % w) :=
  card_filter_hexSubblock_ne_le w m c hc

example (R : ℚ) (L H : ℕ) (hH : 0 < H) :
    strictCollisionCount L
        (fun i : Fin L => ⌊(H : ℝ) * Int.fract ((16 : ℝ) ^ (i : ℕ) * (R : ℝ))⌋₊) ≤
      ratHexNearCollisionCount R L H :=
  strictCollisionCount_cell_le_ratHexNearCollisionCount R L H hH

example (N k L w m c : ℕ) (a b η : ℝ)
    (hk : 2 * k ≤ N + 1) (hc : c < 16 ^ w)
    (ha : 0 ≤ a) (hb : b ≤ 1)
    (hlo : a + η ≤ (c : ℝ) / (16 : ℝ) ^ w)
    (hhi : ((c : ℝ) + 1) / (16 : ℝ) ^ w ≤ b - η)
    (herr : (16 : ℝ) ^ (L + m) * (4 / 15 : ℝ) ^ (k + 1) +
      8 / (15 * (8 * (N : ℝ) + 9)) < η)
    (hcoll : ((16 ^ w - 1) ^ (m / w) * 16 ^ (m % w)) *
      (L + 2 * ratHexNearCollisionCount (bbpAccelShadowRat N k) L (16 ^ m)) < L ^ 2) :
    ∃ n ≥ N, n < N + L + m ∧ bbpRecurrence (n + 1) ∈ Set.Ioo a b :=
  bbpRecurrence_visit_of_ratHexNearCollisionCount_lt N k L w m c a b η
    hk hc ha hb hlo hhi herr hcoll

example
    (hcoll : ∀ ε : ℝ, 0 < ε → ∀ r₀ : ℕ, ∃ r ≥ r₀,
      let N := (5 ^ (2 * r) - 1) / 8
      let k := N / 2
      let L := N / 5
      let H := 16 ^ Nat.log 16 L
      (ratHexNearCollisionCount (bbpAccelShadowRat N k) L H : ℝ) ≤ (L : ℝ) ^ (1 + ε)) :
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N₀ : ℕ, ∃ n ≥ N₀, bbpRecurrence (n + 1) ∈ Set.Ioo a b :=
  bbpRecurrence_hitsOpenIntervals_late_of_subquadratic_collisions hcoll

example (N k : ℕ) (hk : k ≤ N) :
    bbpBackwardDiffRat N k =
      ∑ m ∈ Finset.range (N + 1), (bbpBackwardLinearCoeff k (N - m) : ℚ) * bbpCoeffRat m :=
  bbpBackwardDiffRat_eq_linearForm N k hk

example (N k p : ℕ)
    (hN : 1 ≤ N) (hk : k ≤ N) (hp : p.Prime)
    (hlo : 4 * N + 3 < p) (hhi : p ≤ 8 * N + 5) (hmod : p % 8 = 1 ∨ p % 8 = 5) :
    p ∣ (bbpAccelShadowRat N k).den ↔
      ¬ (p : ℤ) ∣ bbpBackwardLinearCoeff k (N - p / 8) :=
  topOctave_prime_dvd_bbpAccelShadowRat_den_iff N k p hN hk hp hlo hhi hmod

example :
    Nat.Prime 257 ∧ 4 * 33 + 3 < 257 ∧ 257 ≤ 8 * 33 + 5 ∧ 257 % 8 = 1 ∧
      bbpBackwardLinearCoeff (33 / 2) (33 - 257 / 8) = 0 ∧
      ¬ 257 ∣ (bbpAccelShadowRat 33 (33 / 2)).den :=
  bbpAccelShadowRat_halfOrder_vanishing_witness

example (N k : ℕ) (hk : k < N) :
    (bbpAccelShadowRat N (k + 1) : ℝ) - (bbpAccelShadowRat N k : ℝ) =
      (-1 : ℝ) ^ k * ((16 : ℝ) ^ k / (15 : ℝ) ^ (k + 1)) *
        ∫ x in (0 : ℝ)..1,
          x ^ (8 * (N - k)) * (1 - x ^ 8) ^ k * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) :=
  bbpAccelShadow_succ_sub_eq_integral N k hk

example (N k : ℕ) (hk : k ≤ N) (heven : Even k) :
    (bbpAccelShadowRat N k : ℝ) < (16 : ℝ) ^ N * Real.pi :=
  bbpAccelShadow_lt_pow_mul_pi_of_even N k hk heven

example (N k : ℕ) (hk : k ≤ N) (hodd : Odd k) :
    (16 : ℝ) ^ N * Real.pi < (bbpAccelShadowRat N k : ℝ) :=
  pow_mul_pi_lt_bbpAccelShadow_of_odd N k hk hodd

example (N k p : ℕ)
    (hN : 1 ≤ N) (hk : k ≤ N) (hp : p.Prime) (hlo : 4 * N + 3 < p) (hmod : p % 4 = 1) :
    ¬ p ∣ (bbpAccelShadowRat N k - nullBBPAccelShadowRat N k).den :=
  not_prime_dvd_bbp_sub_nullBBP_accelShadow_den N k p hN hk hp hlo hmod

example (N k p : ℕ)
    (hN : 1 ≤ N) (hk : k ≤ N) (hp : p.Prime) (hlo : 4 * N + 3 < p) (hmod : p % 4 = 1) :
    p ∣ (bbpAccelShadowRat N k).den ↔ p ∣ (nullBBPAccelShadowRat N k).den :=
  prime_dvd_bbpAccelShadowRat_den_iff_nullBBP N k p hN hk hp hlo hmod

example (N k : ℕ) (hk : 2 * k ≤ N + 1) :
    |(nullBBPAccelShadowRat N k : ℝ)| ≤ (1 / 2 : ℝ) * (4 / 15 : ℝ) ^ k :=
  abs_nullBBPAccelShadow_le N k hk

example (R : ℚ) (L H : ℕ) (hH : 0 < H)
    (hsmall : (16 : ℝ) ^ L * |(R : ℝ)| ≤ 1 / (2 * (H : ℝ))) :
    ratHexNearCollisionCount R L H = L * (L - 1) / 2 :=
  ratHexNearCollisionCount_eq_choose_two_of_abs_le R L H hH hsmall

example (N k L H : ℕ)
    (hk : 2 * k ≤ N + 1) (hH : 0 < H)
    (hscale : (16 : ℝ) ^ L * (4 / 15 : ℝ) ^ k ≤ 1 / (H : ℝ)) :
    ratHexNearCollisionCount (nullBBPAccelShadowRat N k) L H = L * (L - 1) / 2 :=
  nullBBPAccelShadow_all_pairs_collide N k L H hk hH hscale

example (M L K : ℕ) [NeZero M] (v : Fin L → ZMod M) :
    2 * modNearCollisionCount M L K v ≤
      (2 * K + 1) * (L + 2 * strictCollisionCount L v) :=
  two_mul_modNearCollisionCount_le M L K v

example (s : ℕ) {i j : ℕ} (hi : i < 5 ^ s) (hj : j < 5 ^ s)
    (heq : (fiveAdicChordX i : ZMod (5 ^ s)) = (fiveAdicChordX j : ZMod (5 ^ s))) : i = j :=
  fiveAdicChordX_mod_injective s hi hj heq

example (s L : ℕ) (hL : L ≤ 5 ^ s) (b : Fin L → ZMod (5 ^ s)) :
    (∑ c : ZMod (5 ^ s), chordSlopeCollisionCount s L b c) ≤ s * L ^ 2 :=
  sum_chordSlopeCollisionCount_le s L hL b

example {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (c₀ : ι) :
    (f c₀ - (∑ c : ι, f c) / (Fintype.card ι : ℝ)) ^ 2 ≤
      ∑ c : ι, (f c - (∑ c' : ι, f c') / (Fintype.card ι : ℝ)) ^ 2 :=
  sq_sub_mean_le_sum_sq_sub_mean f c₀

-- Concrete boundary instantiations for collision-bridge definitions and theorems (plus shadow
-- `teleStarCoeffRat 0` coverage).

example :
    teleStarCoeffRat 0 = 143 / 9 ∧
    ratCircleNorm (7 / 8 : ℚ) = 1 / 8 ∧
    ((Finset.range (4 ^ 2)).filter (fun u => ∀ s < 2, (u / 4 ^ s) % 4 ≠ 1)).card = 9 ∧
    ratHexNearCollisionCount 0 4 16 = 6 ∧
    bbpBackwardLinearCoeff 1 2 = 240 ∧
    (bbpAccelShadowRat 3 0 : ℝ) < (16 : ℝ) ^ 3 * Real.pi ∧
    (16 : ℝ) ^ 3 * Real.pi < (bbpAccelShadowRat 3 1 : ℝ) ∧
    |(nullBBPAccelShadowRat 3 1 : ℝ)| ≤ (1 / 2 : ℝ) * (4 / 15 : ℝ) ^ 1 ∧
    (29 ∣ (bbpAccelShadowRat 3 1).den ↔ 29 ∣ (nullBBPAccelShadowRat 3 1).den) ∧
    fiveAdicChordX 2 = 51 ∧
    (fiveAdicChordX 1 : ZMod (5 ^ 2)) ≠ (fiveAdicChordX 2 : ZMod (5 ^ 2)) ∧
    (∑ c : ZMod (5 ^ 1), chordSlopeCollisionCount 1 5 (fun _ => 0) c) ≤ 1 * 5 ^ 2 :=
  ⟨by unfold teleStarCoeffRat; norm_num,
    by
      unfold ratCircleNorm
      rw [Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
      norm_num,
    card_filter_baseDigit_ne 4 2 1 (by decide),
    ratHexNearCollisionCount_eq_choose_two_of_abs_le 0 4 16 (by decide) (by norm_num),
    by decide,
    bbpAccelShadow_lt_pow_mul_pi_of_even 3 0 (by decide) (by decide),
    pow_mul_pi_lt_bbpAccelShadow_of_odd 3 1 (by decide) (by decide),
    abs_nullBBPAccelShadow_le 3 1 (by decide),
    prime_dvd_bbpAccelShadowRat_den_iff_nullBBP 3 1 29 (by decide) (by decide)
      (by decide) (by decide) (by decide),
    by decide,
    fun h => absurd (fiveAdicChordX_mod_injective 2 (by decide) (by decide) h) (by decide),
    sum_chordSlopeCollisionCount_le 1 5 le_rfl (fun _ => 0)⟩

example :
    modNearCollisionCount 5 3 1 ![0, 1, 4] = 2 ∧
    2 * modNearCollisionCount 5 3 1 ![0, 1, 4] ≤
      (2 * 1 + 1) * (3 + 2 * strictCollisionCount 3 (![0, 1, 4] : Fin 3 → ZMod 5)) :=
  ⟨by decide, two_mul_modNearCollisionCount_le 5 3 1 ![0, 1, 4]⟩

example :
    ratHexNearCollisionCount (1 / 16) 2 16 = 1 ∧
    ratHexNearCollisionCount (1 / 16) 2 17 = 0 := by
  have hnorm15 : ratCircleNorm (15 / 16 : ℚ) = 1 / 16 := by
    unfold ratCircleNorm
    rw [Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
    norm_num
  have hnorm_inv : ratCircleNorm (1 - (16 : ℚ)⁻¹) = 1 / 16 := by
    rw [show (1 - (16 : ℚ)⁻¹) = (15 / 16 : ℚ) by norm_num]
    exact hnorm15
  have h16 :
      ((Finset.univ : Finset (Fin 2 × Fin 2)).filter
        (fun p => p.1 < p.2 ∧
          ratCircleNorm ((16 : ℚ) ^ (p.2 : ℕ) * (1 / 16) -
            (16 : ℚ) ^ (p.1 : ℕ) * (1 / 16)) ≤ 1 / ((16 : ℕ) : ℚ))) = {(0, 1)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp
    norm_num [hnorm_inv, hnorm15]
  have h17 :
      ((Finset.univ : Finset (Fin 2 × Fin 2)).filter
        (fun p => p.1 < p.2 ∧
          ratCircleNorm ((16 : ℚ) ^ (p.2 : ℕ) * (1 / 16) -
            (16 : ℚ) ^ (p.1 : ℕ) * (1 / 16)) ≤ 1 / ((17 : ℕ) : ℚ))) = ∅ := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp
    norm_num [hnorm_inv, hnorm15]
  exact ⟨by unfold ratHexNearCollisionCount; rw [h16]; rfl,
    by unfold ratHexNearCollisionCount; rw [h17]; rfl⟩

-- Guarded axiom audits for CollisionVisitationBridge (20 declarations).

/--
info: 'PiDisjunctivity.card_filter_baseDigit_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.card_filter_baseDigit_ne

/--
info: 'PiDisjunctivity.card_filter_hexSubblock_ne_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.card_filter_hexSubblock_ne_le

/--
info: 'PiDisjunctivity.strictCollisionCount_cell_le_ratHexNearCollisionCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.strictCollisionCount_cell_le_ratHexNearCollisionCount

/--
info: 'PiDisjunctivity.bbpRecurrence_visit_of_ratHexNearCollisionCount_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpRecurrence_visit_of_ratHexNearCollisionCount_lt

/--
info: 'PiDisjunctivity.bbpRecurrence_hitsOpenIntervals_late_of_subquadratic_collisions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpRecurrence_hitsOpenIntervals_late_of_subquadratic_collisions

/--
info: 'PiDisjunctivity.bbpBackwardDiffRat_eq_linearForm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpBackwardDiffRat_eq_linearForm

/--
info: 'PiDisjunctivity.topOctave_prime_dvd_bbpAccelShadowRat_den_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.topOctave_prime_dvd_bbpAccelShadowRat_den_iff

/--
info: 'PiDisjunctivity.bbpAccelShadowRat_halfOrder_vanishing_witness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpAccelShadowRat_halfOrder_vanishing_witness

/--
info: 'PiDisjunctivity.bbpAccelShadow_succ_sub_eq_integral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpAccelShadow_succ_sub_eq_integral

/--
info: 'PiDisjunctivity.bbpAccelShadow_lt_pow_mul_pi_of_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpAccelShadow_lt_pow_mul_pi_of_even

/--
info: 'PiDisjunctivity.pow_mul_pi_lt_bbpAccelShadow_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.pow_mul_pi_lt_bbpAccelShadow_of_odd

/--
info: 'PiDisjunctivity.not_prime_dvd_bbp_sub_nullBBP_accelShadow_den' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.not_prime_dvd_bbp_sub_nullBBP_accelShadow_den

/--
info: 'PiDisjunctivity.prime_dvd_bbpAccelShadowRat_den_iff_nullBBP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.prime_dvd_bbpAccelShadowRat_den_iff_nullBBP

/--
info: 'PiDisjunctivity.abs_nullBBPAccelShadow_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.abs_nullBBPAccelShadow_le

/--
info: 'PiDisjunctivity.ratHexNearCollisionCount_eq_choose_two_of_abs_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.ratHexNearCollisionCount_eq_choose_two_of_abs_le

/--
info: 'PiDisjunctivity.nullBBPAccelShadow_all_pairs_collide' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.nullBBPAccelShadow_all_pairs_collide

/--
info: 'PiDisjunctivity.two_mul_modNearCollisionCount_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.two_mul_modNearCollisionCount_le

/--
info: 'PiDisjunctivity.fiveAdicChordX_mod_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.fiveAdicChordX_mod_injective

/--
info: 'PiDisjunctivity.sum_chordSlopeCollisionCount_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.sum_chordSlopeCollisionCount_le

/--
info: 'PiDisjunctivity.sq_sub_mean_le_sum_sq_sub_mean' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.sq_sub_mean_le_sum_sq_sub_mean

end CollisionVisitationBridgeAudit

section ExceptionalDirectionLiftAudit

open PiDisjunctivity

-- Definitional exposure checks (`rfl`) for all 4 `@[expose]` definitions.
example (r L : ℕ) (h : ℤ) (Y : ℝ) (c : ℕ) :
    fiveAdicWindowExpSum r L h Y c =
      (∑ i ∈ Finset.range L,
        Stoneham.eCircle ((h : ℝ) * (16 : ℝ) ^ i * (Y + (c : ℝ) / (5 : ℝ) ^ (2 * r)))) /
        (L : ℂ) := rfl

example (r : ℕ) :
    bbpCutoffPrefixRat r =
      let N := (5 ^ (2 * r) - 1) / 8
      (∑ m ∈ Finset.range N, (16 : ℚ) ^ (N - m) * bbpCoeffRat m) +
        4 / (5 : ℚ) ^ (2 * r) := rfl

example (r : ℕ) :
    bbpPrimaryDir r =
      let q := ((5 : ℚ) ^ (2 * r)) * bbpCutoffPrefixRat r
      ((q.num : ZMod (5 ^ (2 * r))) * ((q.den : ZMod (5 ^ (2 * r))))⁻¹).val := rfl

example (N k ℓ : ℕ) :
    bbpPochhammerDen N k ℓ =
      ∏ j ∈ Finset.range (k + 1), (8 * (N - k + j) + ℓ) := rfl

-- Exact signature audits for all 15 public theorems in ExceptionalDirectionLift.
example :
    ∀ (r L : ℕ) (_hr : 1 ≤ r) (_hL : 1 ≤ L) (h : ℤ) (_hh : h ≠ 0) (Y : ℝ),
      (∑ c ∈ Finset.range (5 ^ (2 * r)), ‖fiveAdicWindowExpSum r L h Y c‖ ^ 2) ≤
        ((5 ^ (2 * r) : ℕ) : ℝ) / (L : ℝ) +
          5 * ((Nat.gcd h.natAbs (5 ^ (2 * r - 1)) : ℕ) : ℝ) :=
  @PiDisjunctivity.sum_norm_sq_fiveAdicWindowExpSum_le

example :
    ∀ (r L m : ℕ) (_hr : 1 ≤ r) (_hL : 1 ≤ L) {a b : ℝ}
      (_ha : 0 ≤ a) (_hab : a < b) (_hb : b ≤ 1)
      (_hm : 2 / (b - a) ^ 2 < (m : ℝ)) (Y : ℝ),
      (((Finset.range (5 ^ (2 * r))).filter
        (fun c : ℕ => ∀ i < L,
          Int.fract ((16 : ℝ) ^ i * (Y + (c : ℝ) / (5 : ℝ) ^ (2 * r))) ∉
            Set.Ioo a b)).card : ℝ) ≤
        4 * ((m : ℝ) - 1) ^ 2 * (((5 ^ (2 * r) : ℕ) : ℝ) / (L : ℝ) + 5 * ((m : ℝ) - 1)) :=
  @PiDisjunctivity.card_fiveAdicExceptionalDirections_le

example :
    ∀ {a b : ℝ} (_ha : 0 ≤ a) (_hab : a < b) (_hb : b ≤ 1),
      ∃ C : ℕ, ∀ r ≥ 2, ∀ Y : ℝ,
        let L := ((5 ^ (2 * r) - 1) / 8) / 5
        ((Finset.range (5 ^ (2 * r))).filter
          (fun c : ℕ => ∀ i < L,
            Int.fract ((16 : ℝ) ^ i * (Y + (c : ℝ) / (5 : ℝ) ^ (2 * r))) ∉
              Set.Ioo a b)).card ≤ C :=
  @PiDisjunctivity.exists_uniform_bound_fiveAdicExceptionalDirections

example :
    ∀ (r : ℕ),
      let N := (5 ^ (2 * r) - 1) / 8
      bbpPartialSumRat N - bbpCutoffPrefixRat r =
        -2 / (8 * (N : ℚ) + 4) - 1 / (8 * (N : ℚ) + 5) - 1 / (8 * (N : ℚ) + 6) :=
  @PiDisjunctivity.bbpPartialSumRat_sub_bbpCutoffPrefixRat

example :
    ∀ (r : ℕ), ¬ 5 ∣ (((5 : ℚ) ^ (2 * r)) * bbpCutoffPrefixRat r).den :=
  @PiDisjunctivity.not_five_dvd_mul_bbpCutoffPrefixRat_den

example :
    ∀ (r : ℕ),
      ((5 : ℤ) ^ (2 * r + 1)) ∣
        (((5 : ℚ) ^ (2 * (r + 1))) * bbpCutoffPrefixRat (r + 1) -
          ((5 : ℚ) ^ (2 * r)) * bbpCutoffPrefixRat r).num :=
  @PiDisjunctivity.five_pow_dvd_bbpCutoffPrefixRat_step_num

example : ∀ (r : ℕ), bbpPrimaryDir r < 5 ^ (2 * r) :=
  @PiDisjunctivity.bbpPrimaryDir_lt

example : bbpPrimaryDir 0 = 0 :=
  @PiDisjunctivity.bbpPrimaryDir_zero

example : bbpPrimaryDir 1 = 9 :=
  @PiDisjunctivity.bbpPrimaryDir_one

example :
    ∀ (r : ℕ), ¬ 5 ∣ (bbpCutoffPrefixRat r - (bbpPrimaryDir r : ℚ) / (5 : ℚ) ^ (2 * r)).den :=
  @PiDisjunctivity.not_five_dvd_sub_bbpPrimaryDir_den

example : ∀ (r : ℕ), bbpPrimaryDir (r + 1) % 5 ^ (2 * r) = bbpPrimaryDir r :=
  @PiDisjunctivity.bbpPrimaryDir_succ_mod

example : ∀ (r : ℕ) (_hr : 1 ≤ r), bbpPrimaryDir r % 5 = 4 :=
  @PiDisjunctivity.bbpPrimaryDir_mod_five

example :
    ∀ (r : ℕ) {a b η : ℝ} (_ha : 0 ≤ a) (_hb : b ≤ 1)
      (_herr :
        (16 : ℝ) ^ (((5 ^ (2 * r) - 1) / 8) / 5) *
            (4 / 15 : ℝ) ^ (((5 ^ (2 * r) - 1) / 8) / 2 + 1) +
          8 / (15 * (8 * (((5 ^ (2 * r) - 1) / 8 : ℕ) : ℝ) + 9)) ≤ η)
      (_hnonexc :
        let N := (5 ^ (2 * r) - 1) / 8
        let k := N / 2
        let L := N / 5
        let Y := (bbpAccelShadowRat N k : ℝ) - (bbpPrimaryDir r : ℝ) / (5 : ℝ) ^ (2 * r)
        bbpPrimaryDir r ∉
          (Finset.range (5 ^ (2 * r))).filter
            (fun c : ℕ => ∀ i < L,
              Int.fract ((16 : ℝ) ^ i * (Y + (c : ℝ) / (5 : ℝ) ^ (2 * r))) ∉
                Set.Ioo (a + η) (b - η))),
      let N := (5 ^ (2 * r) - 1) / 8
      let L := N / 5
      ∃ n, N ≤ n ∧ n < N + L ∧ bbpRecurrence (n + 1) ∈ Set.Ioo a b :=
  @PiDisjunctivity.bbpRecurrence_visit_of_bbpPrimaryDir_nonExceptional

example :
    ∀ (_hnonexc : ∀ a' b' : ℝ, 0 ≤ a' → a' < b' → b' ≤ 1 → ∀ r₀ : ℕ, ∃ r ≥ r₀,
        let N := (5 ^ (2 * r) - 1) / 8
        let k := N / 2
        let L := N / 5
        let Y := (bbpAccelShadowRat N k : ℝ) - (bbpPrimaryDir r : ℝ) / (5 : ℝ) ^ (2 * r)
        bbpPrimaryDir r ∉
          (Finset.range (5 ^ (2 * r))).filter
            (fun c : ℕ => ∀ i < L,
              Int.fract ((16 : ℝ) ^ i * (Y + (c : ℝ) / (5 : ℝ) ^ (2 * r))) ∉
                Set.Ioo a' b'))
      (a b : ℝ) (_ha : 0 ≤ a) (_hab : a < b) (_hb : b ≤ 1) (N₀ : ℕ),
      ∃ n ≥ N₀, bbpRecurrence (n + 1) ∈ Set.Ioo a b :=
  @PiDisjunctivity.bbpRecurrence_hitsOpenIntervals_late_of_cofinal_nonExceptional

example :
    ∀ (N k : ℕ) (_hk : k < N),
      bbpAccelShadowRat N (k + 1) - bbpAccelShadowRat N k =
        (-1 : ℚ) ^ k *
          (((16 : ℚ) ^ k * (8 : ℚ) ^ k * (Nat.factorial k : ℚ)) / (15 : ℚ) ^ (k + 1)) *
          (4 / (bbpPochhammerDen N k 1 : ℚ) -
            2 / (bbpPochhammerDen N k 4 : ℚ) -
            1 / (bbpPochhammerDen N k 5 : ℚ) -
            1 / (bbpPochhammerDen N k 6 : ℚ)) :=
  @PiDisjunctivity.bbpAccelShadowRat_succ_sub_eq_pochhammer

-- Non-vacuous boundary and concrete instantiations.
example : bbpCutoffPrefixRat 0 = 4 := by
  unfold bbpCutoffPrefixRat
  norm_num

example :
    bbpPrimaryDir 2 % 25 = 9 ∧ bbpPrimaryDir 3 % 5 = 4 ∧ bbpPrimaryDir 2 < 625 := by
  refine ⟨?_, bbpPrimaryDir_mod_five 3 (by decide), ?_⟩
  · simpa only [show 5 ^ (2 * 1) = 25 by norm_num, bbpPrimaryDir_one] using
      bbpPrimaryDir_succ_mod 1
  · simpa only [show 5 ^ (2 * 2) = 625 by norm_num] using bbpPrimaryDir_lt 2

example : bbpPochhammerDen 2 1 1 = 9 * 17 := by
  unfold bbpPochhammerDen
  norm_num [Finset.prod_range_succ]

example :
    bbpAccelShadowRat 2 1 - bbpAccelShadowRat 2 0 =
      (1 / 15 : ℚ) * (4 / 17 - 2 / 20 - 1 / 21 - 1 / 22) := by
  rw [bbpAccelShadowRat_succ_sub_eq_pochhammer 2 0 (by decide)]
  unfold bbpPochhammerDen
  norm_num

example :
    (∑ c ∈ Finset.range 25, ‖fiveAdicWindowExpSum 1 1 1 0 c‖ ^ 2) ≤ 30 := by
  have h := sum_norm_sq_fiveAdicWindowExpSum_le 1 1 (by decide) (by decide) 1 (by decide) 0
  norm_num at h ⊢
  exact h

example (Y : ℝ) :
    (∑ c ∈ Finset.range 625, ‖fiveAdicWindowExpSum 2 50 (-5) Y c‖ ^ 2) ≤ 75 / 2 := by
  have h :=
    sum_norm_sq_fiveAdicWindowExpSum_le 2 50 (by decide) (by decide) (-5) (by decide) Y
  have hgcd : Nat.gcd (-5 : ℤ).natAbs (5 ^ (2 * 2 - 1)) = 5 := by decide
  rw [hgcd] at h
  norm_num at h ⊢
  exact h

example (Y : ℝ) :
    (∑ c ∈ Finset.range 625, ‖fiveAdicWindowExpSum 2 20 (-5) Y c‖ ^ 2) ≤ 225 / 4 := by
  have h :=
    sum_norm_sq_fiveAdicWindowExpSum_le 2 20 (by decide) (by decide) (-5) (by decide) Y
  have hgcd : Nat.gcd (-5 : ℤ).natAbs (5 ^ (2 * 2 - 1)) = 5 := by decide
  rw [hgcd] at h
  norm_num at h ⊢
  exact h

example
    (hnonexc :
      let Y := (bbpAccelShadowRat 78 39 : ℝ) - (bbpPrimaryDir 2 : ℝ) / 625
      bbpPrimaryDir 2 ∉
        (Finset.range 625).filter
          (fun c : ℕ => ∀ i < 15,
            Int.fract ((16 : ℝ) ^ i * (Y + (c : ℝ) / 625)) ∉
              Set.Ioo (3 / 8 : ℝ) (5 / 8))) :
    ∃ n, 78 ≤ n ∧ n < 93 ∧ bbpRecurrence (n + 1) ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) := by
  have herr :
      (16 : ℝ) ^ (((5 ^ (2 * 2) - 1) / 8) / 5) *
          (4 / 15 : ℝ) ^ (((5 ^ (2 * 2) - 1) / 8) / 2 + 1) +
        8 / (15 * (8 * (((5 ^ (2 * 2) - 1) / 8 : ℕ) : ℝ) + 9)) ≤
      (1 / 8 : ℝ) := by
    norm_num
  have hnonexc' :
      let N := (5 ^ (2 * 2) - 1) / 8
      let k := N / 2
      let L := N / 5
      let Y := (bbpAccelShadowRat N k : ℝ) - (bbpPrimaryDir 2 : ℝ) / (5 : ℝ) ^ (2 * 2)
      bbpPrimaryDir 2 ∉
        (Finset.range (5 ^ (2 * 2))).filter
          (fun c : ℕ => ∀ i < L,
            Int.fract ((16 : ℝ) ^ i * (Y + (c : ℝ) / (5 : ℝ) ^ (2 * 2))) ∉
              Set.Ioo ((1 / 4 : ℝ) + 1 / 8) ((3 / 4 : ℝ) - 1 / 8)) := by
    norm_num at hnonexc ⊢
    exact hnonexc
  simpa using
    (bbpRecurrence_visit_of_bbpPrimaryDir_nonExceptional 2
      (a := (1 / 4 : ℝ)) (b := (3 / 4 : ℝ)) (η := (1 / 8 : ℝ))
      (by norm_num) (by norm_num) herr hnonexc')

example :
    ∃ C : ℕ, ∀ r ≥ 2, ∀ Y : ℝ,
      let L := ((5 ^ (2 * r) - 1) / 8) / 5
      ((Finset.range (5 ^ (2 * r))).filter
        (fun c : ℕ => ∀ i < L,
          Int.fract ((16 : ℝ) ^ i * (Y + (c : ℝ) / (5 : ℝ) ^ (2 * r))) ∉
            Set.Ioo (1 / 4 : ℝ) (3 / 4))).card ≤ C :=
  exists_uniform_bound_fiveAdicExceptionalDirections (by norm_num) (by norm_num) (by norm_num)

-- Concrete `r = 3, L = 390, (a, b) = (1/8, 7/8), m = 4` `card_fiveAdicExceptionalDirections_le`
-- instantiation proving the rounded integer bound `card ≤ 1982` (`< 2088 < 15625`)
-- for every `Y : ℝ` via `4 * (4 - 1)^2 * (15625 / 390 + 5 * (4 - 1)) = 25770 / 13 < 1983`.
example (Y : ℝ) :
    ((Finset.range 15625).filter
      (fun c : ℕ => ∀ i < 390,
        Int.fract ((16 : ℝ) ^ i * (Y + (c : ℝ) / 15625)) ∉
          Set.Ioo (1 / 8 : ℝ) (7 / 8))).card ≤ 1982 := by
  have h :=
    card_fiveAdicExceptionalDirections_le 3 390 4 (by decide) (by decide)
      (a := (1 / 8 : ℝ)) (b := (7 / 8 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Y
  have h15625 : 5 ^ (2 * 3) = 15625 := by norm_num
  have hreal : (5 : ℝ) ^ (2 * 3) = 15625 := by norm_num
  rw [h15625, hreal] at h
  have hlt :
      (((Finset.range 15625).filter
        (fun c : ℕ => ∀ i < 390,
          Int.fract ((16 : ℝ) ^ i * (Y + (c : ℝ) / 15625)) ∉
            Set.Ioo (1 / 8 : ℝ) (7 / 8))).card : ℝ) < ((1983 : ℕ) : ℝ) :=
    lt_of_le_of_lt h (by norm_num)
  exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)

-- Guarded axiom audits for ExceptionalDirectionLift (15 declarations).

/--
info: 'PiDisjunctivity.sum_norm_sq_fiveAdicWindowExpSum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.sum_norm_sq_fiveAdicWindowExpSum_le

/--
info: 'PiDisjunctivity.card_fiveAdicExceptionalDirections_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.card_fiveAdicExceptionalDirections_le

/--
info: 'PiDisjunctivity.exists_uniform_bound_fiveAdicExceptionalDirections' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.exists_uniform_bound_fiveAdicExceptionalDirections

/--
info: 'PiDisjunctivity.bbpPartialSumRat_sub_bbpCutoffPrefixRat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpPartialSumRat_sub_bbpCutoffPrefixRat

/--
info: 'PiDisjunctivity.not_five_dvd_mul_bbpCutoffPrefixRat_den' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.not_five_dvd_mul_bbpCutoffPrefixRat_den

/--
info: 'PiDisjunctivity.five_pow_dvd_bbpCutoffPrefixRat_step_num' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.five_pow_dvd_bbpCutoffPrefixRat_step_num

/--
info: 'PiDisjunctivity.bbpPrimaryDir_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpPrimaryDir_lt

/--
info: 'PiDisjunctivity.bbpPrimaryDir_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpPrimaryDir_zero

/--
info: 'PiDisjunctivity.bbpPrimaryDir_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpPrimaryDir_one

/--
info: 'PiDisjunctivity.not_five_dvd_sub_bbpPrimaryDir_den' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.not_five_dvd_sub_bbpPrimaryDir_den

/--
info: 'PiDisjunctivity.bbpPrimaryDir_succ_mod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpPrimaryDir_succ_mod

/--
info: 'PiDisjunctivity.bbpPrimaryDir_mod_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpPrimaryDir_mod_five

/--
info: 'PiDisjunctivity.bbpRecurrence_visit_of_bbpPrimaryDir_nonExceptional' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpRecurrence_visit_of_bbpPrimaryDir_nonExceptional

/--
info: 'PiDisjunctivity.bbpRecurrence_hitsOpenIntervals_late_of_cofinal_nonExceptional' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpRecurrence_hitsOpenIntervals_late_of_cofinal_nonExceptional

/--
info: 'PiDisjunctivity.bbpAccelShadowRat_succ_sub_eq_pochhammer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpAccelShadowRat_succ_sub_eq_pochhammer

end ExceptionalDirectionLiftAudit

section TwoOrderHeightRigidityAudit

open PiDisjunctivity

-- Definitional exposure checks (`rfl`) for all 4 `@[expose]` definitions.
example (r s : ℕ) :
    bbpDecimatedCutoffRat r s =
      let q := 5 ^ (2 * r)
      let qs := 5 ^ (2 * s)
      let N := (q - 1) / 8
      ∑ m ∈ Finset.range (N + 1),
        (16 : ℚ) ^ (N - m) *
          ((if 8 * m + 1 ≤ q ∧ qs ∣ 8 * m + 1 then 4 / (8 * (m : ℚ) + 1) else 0) +
            (if 8 * m + 4 ≤ q ∧ qs ∣ 8 * m + 4 then -2 / (8 * (m : ℚ) + 4) else 0) +
            (if 8 * m + 5 ≤ q ∧ qs ∣ 8 * m + 5 then -1 / (8 * (m : ℚ) + 5) else 0) +
            (if 8 * m + 6 ≤ q ∧ qs ∣ 8 * m + 6 then -1 / (8 * (m : ℚ) + 6) else 0)) := rfl

example (r : ℕ) : bbpTwoOrderLow r = 34 * 5 ^ (2 * r - 4) := rfl

example (r : ℕ) : bbpTwoOrderHigh r = 35 * 5 ^ (2 * r - 4) := rfl

example (S : ℕ → ℚ) (r k : ℕ) :
    fiveAdicShadowMeas S r k =
      (5 : ℚ) ^ (2 * r) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * S ((5 ^ (2 * r) - 1) / 8 - j) := rfl

-- Exact signature audits for all 17 public theorems in TwoOrderHeightRigidity.
example :
    ∀ (y : ℝ) (_hy : y ∈ Set.Icc (0 : ℝ) 1),
      (∫ z in (0 : ℝ)..y, 16 * nullBBPKernel z) =
        4 * Real.log ((2 - y ^ 2) / (y ^ 2 - 2 * y + 2)) :=
  @PiDisjunctivity.integral_sixteen_mul_nullBBPKernel_Icc

example :
    ∀ (y : ℝ) (_hy : y ∈ Set.Icc (0 : ℝ) 1),
      (∫ z in (0 : ℝ)..y, (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5) / (1 - z ^ 8 / 16)) =
        (1 / 2 : ℝ) * (∫ z in (0 : ℝ)..y, 16 * nullBBPKernel z) +
          4 * Real.arctan (y / (2 - y)) :=
  @PiDisjunctivity.integral_bbpKernel_eq_half_nullBBPKernel_add_arctan

example :
    ∀ (r s : ℕ) (_hs : s ≤ r),
      (5 ^ (2 * r) - 1) / 8 =
        5 ^ (2 * s) * ((5 ^ (2 * (r - s)) - 1) / 8) + (5 ^ (2 * s) - 1) / 8 :=
  @PiDisjunctivity.bbpAnchor5_comp

example : ∀ (r : ℕ), bbpDecimatedCutoffRat r 0 = bbpCutoffPrefixRat r :=
  @PiDisjunctivity.bbpDecimatedCutoffRat_zero

example : ∀ (r : ℕ), bbpDecimatedCutoffRat r r = 4 / (5 : ℚ) ^ (2 * r) :=
  @PiDisjunctivity.bbpDecimatedCutoffRat_self

example :
    ∀ (r s : ℕ) (_hs1 : 1 ≤ s) (_hsr : s ≤ r),
      let Nr := (5 ^ (2 * r) - 1) / 8
      let Ns := (5 ^ (2 * s) - 1) / 8
      |(bbpDecimatedCutoffRat r s : ℝ) -
          ((16 : ℝ) ^ Nr / (5 : ℝ) ^ (2 * s)) *
            ∫ z in (0 : ℝ)..(1 / 16 : ℝ) ^ Ns,
              (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5) / (1 - z ^ 8 / 16)| ≤
        (8 / (5 : ℝ) ^ (2 * r)) * (1 / 16 : ℝ) ^ (3 * Ns) :=
  @PiDisjunctivity.abs_bbpDecimatedCutoff_sub_integral_le

example :
    ∀ (r s : ℕ) (_hs1 : 1 ≤ s) (_hsr : s ≤ r),
      let Nr := (5 ^ (2 * r) - 1) / 8
      let Ns := (5 ^ (2 * s) - 1) / 8
      |((bbpCutoffPrefixRat r - bbpDecimatedCutoffRat r s : ℚ) : ℝ) -
          ((16 : ℝ) ^ Nr * Real.pi -
            ((16 : ℝ) ^ Nr / (5 : ℝ) ^ (2 * s)) *
              ∫ z in (0 : ℝ)..(1 / 16 : ℝ) ^ Ns,
                (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5) / (1 - z ^ 8 / 16))| ≤
        (68 / 15 : ℝ) / (5 : ℝ) ^ (2 * r) +
          (8 / (5 : ℝ) ^ (2 * r)) * (1 / 16 : ℝ) ^ (3 * Ns) :=
  @PiDisjunctivity.abs_bbpComplementaryCutoff_sub_pi_sub_integral_le

example :
    ∀ (r : ℕ) (_hr : 2 ≤ r),
      let N := (5 ^ (2 * r) - 1) / 8
      let L := N / 5
      2 * bbpTwoOrderLow r ≤ N + 1 ∧
        2 * bbpTwoOrderHigh r ≤ N + 1 ∧
        (16 : ℝ) ^ L * (4 / 15 : ℝ) ^ (bbpTwoOrderLow r + 1) ≤
          (4 / 15 : ℝ) * (3 / 5 : ℝ) ^ (5 ^ (2 * r - 4)) ∧
        (16 : ℝ) ^ L * (4 / 15 : ℝ) ^ (bbpTwoOrderHigh r + 1) ≤
          (4 / 15 : ℝ) * (3 / 5 : ℝ) ^ (5 ^ (2 * r - 4)) :=
  @PiDisjunctivity.bbpTwoOrder_window_bounds

example :
    ∀ (r k : ℕ),
      fiveAdicShadowMeas bbpPartialSumRat r k =
        (5 : ℚ) ^ (2 * r) * (15 / 16 : ℚ) ^ k * bbpAccelShadowRat ((5 ^ (2 * r) - 1) / 8) k :=
  @PiDisjunctivity.fiveAdicShadowMeas_bbp_eq

example :
    ∀ (r k : ℕ),
      fiveAdicShadowMeas bbpPartialSumRat r k =
        fiveAdicShadowMeas nullBBPFourPartialSumRat r k +
          fiveAdicShadowMeas mirrorBBPPartialSumRat r k :=
  @PiDisjunctivity.fiveAdicShadowMeas_bbp_eq_add

example :
    ∀ (r : ℕ) (_hr : 2 ≤ r),
      let Δ :=
        fiveAdicShadowMeas nullBBPFourPartialSumRat r (bbpTwoOrderLow r) *
            fiveAdicShadowMeas mirrorBBPPartialSumRat r (bbpTwoOrderHigh r) -
          fiveAdicShadowMeas nullBBPFourPartialSumRat r (bbpTwoOrderHigh r) *
            fiveAdicShadowMeas mirrorBBPPartialSumRat r (bbpTwoOrderLow r)
      ¬ 5 ∣ Δ.den ∧ (5 : ℤ) ∣ Δ.num ∧ ¬ (25 : ℤ) ∣ Δ.num :=
  @PiDisjunctivity.not_five_dvd_twoOrderDet_div_five

example :
    ∀ (r s : ℕ) (_hr : 2 ≤ r) (_hs : 1 ≤ s) {u w : ℚ}
      (_hu : ¬ 5 ∣ u.den) (_hw : ¬ 5 ∣ w.den)
      (_hlo :
        let diff :=
          fiveAdicShadowMeas
              (fun n => u * nullBBPFourPartialSumRat n + w * mirrorBBPPartialSumRat n)
              r (bbpTwoOrderLow r) -
            fiveAdicShadowMeas bbpPartialSumRat r (bbpTwoOrderLow r)
        ¬ 5 ∣ diff.den ∧ ((5 : ℤ) ^ s) ∣ diff.num)
      (_hhi :
        let diff :=
          fiveAdicShadowMeas
              (fun n => u * nullBBPFourPartialSumRat n + w * mirrorBBPPartialSumRat n)
              r (bbpTwoOrderHigh r) -
            fiveAdicShadowMeas bbpPartialSumRat r (bbpTwoOrderHigh r)
        ¬ 5 ∣ diff.den ∧ ((5 : ℤ) ^ s) ∣ diff.num),
      ((5 : ℤ) ^ s) ∣ (u - 1).num ∧ ((5 : ℤ) ^ (s - 1)) ∣ (w - 1).num :=
  @PiDisjunctivity.twoOrder_coeff_congruence_of_meas_congruence

example :
    ∀ (r s H : ℕ) (_hr : 2 ≤ r) (_hs : 1 ≤ s) (_hH : 2 * H < 5 ^ (s - 1))
      {u w : ℚ} (_hu : ¬ 5 ∣ u.den) (_hw : ¬ 5 ∣ w.den)
      (_hu_num : u.num.natAbs ≤ H) (_hu_den : u.den ≤ H)
      (_hw_num : w.num.natAbs ≤ H) (_hw_den : w.den ≤ H)
      (_hlo :
        let diff :=
          fiveAdicShadowMeas
              (fun n => u * nullBBPFourPartialSumRat n + w * mirrorBBPPartialSumRat n)
              r (bbpTwoOrderLow r) -
            fiveAdicShadowMeas bbpPartialSumRat r (bbpTwoOrderLow r)
        ¬ 5 ∣ diff.den ∧ ((5 : ℤ) ^ s) ∣ diff.num)
      (_hhi :
        let diff :=
          fiveAdicShadowMeas
              (fun n => u * nullBBPFourPartialSumRat n + w * mirrorBBPPartialSumRat n)
              r (bbpTwoOrderHigh r) -
            fiveAdicShadowMeas bbpPartialSumRat r (bbpTwoOrderHigh r)
        ¬ 5 ∣ diff.den ∧ ((5 : ℤ) ^ s) ∣ diff.num),
      u = 1 ∧ w = 1 :=
  @PiDisjunctivity.twoOrder_eq_bbp_of_height_lt

example :
    ∀ (r k : ℕ) (_hr : 1 ≤ r),
      let B := 4 * 5 ^ (2 * r - 1)
      let w : ℚ := 1 / (3 : ℚ) ^ B
      let diff :=
        fiveAdicShadowMeas
            (fun n => nullBBPFourPartialSumRat n + w * mirrorBBPPartialSumRat n) r k -
          fiveAdicShadowMeas bbpPartialSumRat r k
      ¬ 5 ∣ diff.den ∧ ((5 : ℤ) ^ (2 * r + 1)) ∣ diff.num :=
  @PiDisjunctivity.growingTwist_shadowMeas_congruence

example :
    ∀ (r i : ℕ) (_hr : 2 ≤ r) (_hi : i < ((5 ^ (2 * r) - 1) / 8) / 5),
      let N := (5 ^ (2 * r) - 1) / 8
      let k := N / 2
      let B := 4 * 5 ^ (2 * r - 1)
      let R_tw : ℚ :=
        nullBBPAccelShadowRat N k +
          (1 / (3 : ℚ) ^ B) * (bbpAccelShadowRat N k - nullBBPAccelShadowRat N k)
      |(16 : ℝ) ^ i * (R_tw : ℝ)| < 1 / 4 :=
  @PiDisjunctivity.growingTwist_accelShadow_window_lt_quarter

example :
    ∀ (r i : ℕ) (_hr : 2 ≤ r) (_hi : i < ((5 ^ (2 * r) - 1) / 8) / 5),
      let N := (5 ^ (2 * r) - 1) / 8
      let k := N / 2
      let B := 4 * 5 ^ (2 * r - 1)
      let R_tw : ℚ :=
        nullBBPAccelShadowRat N k +
          (1 / (3 : ℚ) ^ B) * (bbpAccelShadowRat N k - nullBBPAccelShadowRat N k)
      Int.fract ((16 : ℝ) ^ i * (R_tw : ℝ)) ∉ Set.Ioo (1 / 4 : ℝ) (3 / 4) :=
  @PiDisjunctivity.growingTwist_window_not_mem_Ioo_quarter_threeQuarters

example :
    ∀ (N : ℕ) (_hN : 1 ≤ N),
      nullBBPAccelShadowRat N 1 - nullBBPAccelShadowRat N 0 = nullBBPFourRat N / 15 ∧
        nullBBPAccelShadowRat N 1 - nullBBPAccelShadowRat N 0 < 0 :=
  @PiDisjunctivity.nullBBPAccelShadowRat_step_zero_neg

-- Non-vacuous concrete boundary and theorem-instantiating checks.
example :
    (∫ z in (0 : ℝ)..0, 16 * nullBBPKernel z) = 0 ∧
      (∫ z in (0 : ℝ)..1, 16 * nullBBPKernel z) = 0 ∧
      (∫ z in (0 : ℝ)..1, (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5) / (1 - z ^ 8 / 16)) = Real.pi := by
  have h0 := integral_sixteen_mul_nullBBPKernel_Icc 0 ⟨le_rfl, by norm_num⟩
  have h1 := integral_sixteen_mul_nullBBPKernel_Icc 1 ⟨by norm_num, le_rfl⟩
  have hA := integral_bbpKernel_eq_half_nullBBPKernel_add_arctan 1 ⟨by norm_num, le_rfl⟩
  rw [show ((2 : ℝ) - 0 ^ 2) / (0 ^ 2 - 2 * 0 + 2) = 1 by norm_num, Real.log_one, mul_zero] at h0
  rw [show ((2 : ℝ) - 1 ^ 2) / (1 ^ 2 - 2 * 1 + 2) = 1 by norm_num, Real.log_one, mul_zero] at h1
  rw [h1, show (1 : ℝ) / (2 - 1) = 1 by norm_num, Real.arctan_one] at hA
  exact ⟨h0, h1, by linarith⟩

example :
    (5 ^ (2 * 2) - 1) / 8 =
        5 ^ (2 * 1) * ((5 ^ (2 * (2 - 1)) - 1) / 8) + (5 ^ (2 * 1) - 1) / 8 ∧
      bbpDecimatedCutoffRat 1 0 = bbpCutoffPrefixRat 1 ∧
      bbpDecimatedCutoffRat 1 1 = 4 / 25 ∧
      bbpTwoOrderLow 2 = 34 ∧ bbpTwoOrderHigh 2 = 35 ∧
      bbpTwoOrderLow 3 = 850 ∧ bbpTwoOrderHigh 3 = 875 := by
  refine ⟨bbpAnchor5_comp 2 1 (by decide), bbpDecimatedCutoffRat_zero 1, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [show (5 : ℚ) ^ (2 * 1) = 25 by norm_num] using bbpDecimatedCutoffRat_self 1
  · unfold bbpTwoOrderLow; norm_num
  · unfold bbpTwoOrderHigh; norm_num
  · unfold bbpTwoOrderLow; norm_num
  · unfold bbpTwoOrderHigh; norm_num

example :
    |(bbpDecimatedCutoffRat 2 1 : ℝ) -
        ((16 : ℝ) ^ 78 / 25) *
          ∫ z in (0 : ℝ)..(1 / 16 : ℝ) ^ 3,
            (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5) / (1 - z ^ 8 / 16)| ≤
      (8 / 625 : ℝ) * (1 / 16 : ℝ) ^ 9 ∧
    |((bbpCutoffPrefixRat 2 - bbpDecimatedCutoffRat 2 1 : ℚ) : ℝ) -
        ((16 : ℝ) ^ 78 * Real.pi -
          ((16 : ℝ) ^ 78 / 25) *
            ∫ z in (0 : ℝ)..(1 / 16 : ℝ) ^ 3,
              (4 - 2 * z ^ 3 - z ^ 4 - z ^ 5) / (1 - z ^ 8 / 16))| ≤
      (68 / 15 : ℝ) / 625 + (8 / 625 : ℝ) * (1 / 16 : ℝ) ^ 9 := by
  have h1 := abs_bbpDecimatedCutoff_sub_integral_le 2 1 (by decide) (by decide)
  have h2 := abs_bbpComplementaryCutoff_sub_pi_sub_integral_le 2 1 (by decide) (by decide)
  dsimp only at h1 h2
  norm_num at h1 h2 ⊢
  exact ⟨h1, h2⟩

example :
    (16 : ℝ) ^ 15 * (4 / 15 : ℝ) ^ 35 ≤ 4 / 25 ∧
      (16 : ℝ) ^ 390 * (4 / 15 : ℝ) ^ 851 ≤ (4 / 15 : ℝ) * (3 / 5 : ℝ) ^ 25 := by
  have h2 := (bbpTwoOrder_window_bounds 2 (by decide)).2.2.1
  have h3 := (bbpTwoOrder_window_bounds 3 (by decide)).2.2.1
  refine ⟨?_, ?_⟩
  · unfold bbpTwoOrderLow at h2
    exact le_trans (by simpa only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow, Nat.reduceDiv,
      Nat.reduceAdd] using h2) (by norm_num)
  · unfold bbpTwoOrderLow at h3
    simpa only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow, Nat.reduceDiv, Nat.reduceAdd] using h3

example :
    let Δ2 :=
      fiveAdicShadowMeas nullBBPFourPartialSumRat 2 34 *
          fiveAdicShadowMeas mirrorBBPPartialSumRat 2 35 -
        fiveAdicShadowMeas nullBBPFourPartialSumRat 2 35 *
          fiveAdicShadowMeas mirrorBBPPartialSumRat 2 34
    ¬ 5 ∣ Δ2.den ∧ (5 : ℤ) ∣ Δ2.num ∧ ¬ (25 : ℤ) ∣ Δ2.num := by
  simpa only [bbpTwoOrderLow, bbpTwoOrderHigh, Nat.reduceMul, Nat.reduceSub, Nat.reducePow] using
    not_five_dvd_twoOrderDet_div_five 2 (by decide)

example
    {u w : ℚ} (hu : ¬ 5 ∣ u.den) (hw : ¬ 5 ∣ w.den)
    (hu_num : u.num.natAbs ≤ 12) (hu_den : u.den ≤ 12)
    (hw_num : w.num.natAbs ≤ 12) (hw_den : w.den ≤ 12)
    (hlo :
      let diff :=
        fiveAdicShadowMeas
            (fun n => u * nullBBPFourPartialSumRat n + w * mirrorBBPPartialSumRat n) 2 34 -
          fiveAdicShadowMeas bbpPartialSumRat 2 34
      ¬ 5 ∣ diff.den ∧ (125 : ℤ) ∣ diff.num)
    (hhi :
      let diff :=
        fiveAdicShadowMeas
            (fun n => u * nullBBPFourPartialSumRat n + w * mirrorBBPPartialSumRat n) 2 35 -
          fiveAdicShadowMeas bbpPartialSumRat 2 35
      ¬ 5 ∣ diff.den ∧ (125 : ℤ) ∣ diff.num) :
    u = 1 ∧ w = 1 :=
  twoOrder_eq_bbp_of_height_lt 2 3 12 (by decide) (by decide) (by decide)
    hu hw hu_num hu_den hw_num hw_den
    (by
      have h125 : ((5 : ℤ) ^ 3) = 125 := by norm_num
      rw [h125]
      simpa only [bbpTwoOrderLow, Nat.reduceMul, Nat.reduceSub, Nat.reducePow] using hlo)
    (by
      have h125 : ((5 : ℤ) ^ 3) = 125 := by norm_num
      rw [h125]
      simpa only [bbpTwoOrderHigh, Nat.reduceMul, Nat.reduceSub, Nat.reducePow] using hhi)

example :
    let w : ℚ := 1 / (3 : ℚ) ^ 500
    let diff :=
      fiveAdicShadowMeas
          (fun n => nullBBPFourPartialSumRat n + w * mirrorBBPPartialSumRat n) 2 39 -
        fiveAdicShadowMeas bbpPartialSumRat 2 39
    (¬ 5 ∣ diff.den ∧ (3125 : ℤ) ∣ diff.num) ∧
      (∀ i < 15,
        let R_tw : ℚ :=
          nullBBPAccelShadowRat 78 39 +
            w * (bbpAccelShadowRat 78 39 - nullBBPAccelShadowRat 78 39)
        Int.fract ((16 : ℝ) ^ i * (R_tw : ℝ)) ∉ Set.Ioo (1 / 4 : ℝ) (3 / 4)) ∧
      nullBBPAccelShadowRat 1 1 - nullBBPAccelShadowRat 1 0 < 0 := by
  refine ⟨?_, ?_, (nullBBPAccelShadowRat_step_zero_neg 1 le_rfl).2⟩
  · simpa using growingTwist_shadowMeas_congruence 2 39 (by decide)
  · intro i hi
    simpa using growingTwist_window_not_mem_Ioo_quarter_threeQuarters 2 i (by decide)
      (by simpa using hi)

-- Guarded axiom audits for TwoOrderHeightRigidity (17 declarations).

/--
info: 'PiDisjunctivity.integral_sixteen_mul_nullBBPKernel_Icc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.integral_sixteen_mul_nullBBPKernel_Icc

/--
info: 'PiDisjunctivity.integral_bbpKernel_eq_half_nullBBPKernel_add_arctan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.integral_bbpKernel_eq_half_nullBBPKernel_add_arctan

/--
info: 'PiDisjunctivity.bbpAnchor5_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpAnchor5_comp

/--
info: 'PiDisjunctivity.bbpDecimatedCutoffRat_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpDecimatedCutoffRat_zero

/--
info: 'PiDisjunctivity.bbpDecimatedCutoffRat_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpDecimatedCutoffRat_self

/--
info: 'PiDisjunctivity.abs_bbpDecimatedCutoff_sub_integral_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.abs_bbpDecimatedCutoff_sub_integral_le

/--
info: 'PiDisjunctivity.abs_bbpComplementaryCutoff_sub_pi_sub_integral_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.abs_bbpComplementaryCutoff_sub_pi_sub_integral_le

/--
info: 'PiDisjunctivity.bbpTwoOrder_window_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpTwoOrder_window_bounds

/--
info: 'PiDisjunctivity.fiveAdicShadowMeas_bbp_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.fiveAdicShadowMeas_bbp_eq

/--
info: 'PiDisjunctivity.fiveAdicShadowMeas_bbp_eq_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.fiveAdicShadowMeas_bbp_eq_add

/--
info: 'PiDisjunctivity.not_five_dvd_twoOrderDet_div_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.not_five_dvd_twoOrderDet_div_five

/--
info: 'PiDisjunctivity.twoOrder_coeff_congruence_of_meas_congruence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.twoOrder_coeff_congruence_of_meas_congruence

/--
info: 'PiDisjunctivity.twoOrder_eq_bbp_of_height_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.twoOrder_eq_bbp_of_height_lt

/--
info: 'PiDisjunctivity.growingTwist_shadowMeas_congruence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.growingTwist_shadowMeas_congruence

/--
info: 'PiDisjunctivity.growingTwist_accelShadow_window_lt_quarter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.growingTwist_accelShadow_window_lt_quarter

/--
info: 'PiDisjunctivity.growingTwist_window_not_mem_Ioo_quarter_threeQuarters' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.growingTwist_window_not_mem_Ioo_quarter_threeQuarters

/--
info: 'PiDisjunctivity.nullBBPAccelShadowRat_step_zero_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.nullBBPAccelShadowRat_step_zero_neg

end TwoOrderHeightRigidityAudit


namespace CrossAnchorObstructionAudit
open PiDisjunctivity

-- Definitional transparency (`@[expose]`) checks for all 14 public definitions.
example (n : ℕ) : seqPrefixFromCoeff bbpCoeffRat n = bbpPartialSumRat n := rfl
example (N k : ℕ) : seqAccelShadowRat bbpPartialSumRat N k = bbpAccelShadowRat N k := rfl
example : stripFiveAux 2 25 = 1 := rfl
example : stripFiveNat 45 = 9 := rfl
example : bbpCommonPrimeToFiveLcm 0 = 3 := rfl
example : bbpBlockFiveFiveLcm 0 = 1 := rfl
example (r : ℕ) : seqCutoffPrefixRat bbpCoeffRat r = bbpCutoffPrefixRat r := rfl
example (r : ℕ) : seqPrimaryDir bbpCoeffRat r = bbpPrimaryDir r := rfl
example (d : ℕ → ℕ) : prefixLcm d 0 = d 0 := rfl
example (d a : ℕ → ℕ) (z : ℤ) : solvePrefixLcm d a 0 z 1 = 0 := rfl
example (M : ℕ → ℚ) : blockStepPerturb 2 M 0 = 0 := rfl
example (m : ℕ) : stagePerturb 0 m = 0 := rfl
example : globalCrossAnchorCoeff 0 = bbpCoeffRat 0 + stagePerturb 0 0 := rfl
example : globalCrossAnchorReal = ∑' m : ℕ, (globalCrossAnchorCoeff m : ℝ) / (16 : ℝ) ^ m := rfl

-- Full `@` signature checks for all 18 public theorems.
example : ∀ (M : ℕ → ℚ) (n : ℕ),
    seqPrefixFromCoeff M (n + 1) = 16 * seqPrefixFromCoeff M n + M (n + 1) :=
  @seqPrefixFromCoeff_succ

example : ∀ (S : ℕ → ℚ) (N k : ℕ),
    seqAccelShadowRat S (N + 1) k - 16 * seqAccelShadowRat S N k =
      15 * (seqAccelShadowRat S (N + 1) (k + 1) - seqAccelShadowRat S (N + 1) k) :=
  @seqAccelShadowRat_succ_sub_sixteen_mul

example : ∀ (M : ℕ → ℚ) (N : ℕ), 1 ≤ N →
    seqAccelShadowRat (seqPrefixFromCoeff M) N 1 -
      seqAccelShadowRat (seqPrefixFromCoeff M) N 0 = M N / 15 :=
  @seqAccelShadowRat_step_zero_eq

example : ∀ (S₁ S₂ : ℕ → ℚ) (N : ℕ),
    (∀ k < N,
      seqAccelShadowRat S₁ N (k + 1) - seqAccelShadowRat S₁ N k =
        seqAccelShadowRat S₂ N (k + 1) - seqAccelShadowRat S₂ N k) ↔
    ∀ n ≤ N, S₁ n - S₂ n = (16 : ℚ) ^ n * (S₁ 0 - S₂ 0) :=
  @seqAccelShadowRat_steps_eq_iff_hom_shift

example : ∀ (S : ℕ → ℚ) (N : ℕ),
    S 0 = bbpPartialSumRat 0 →
    (∀ k < N,
      seqAccelShadowRat S N (k + 1) - seqAccelShadowRat S N k =
        bbpAccelShadowRat N (k + 1) - bbpAccelShadowRat N k) →
    ∀ n ≤ N, S n = bbpPartialSumRat n :=
  @seqPrefix_eq_bbp_of_all_steps_and_init

example : ∀ (P Q : Polynomial ℚ),
    (∀ m : ℕ, Q.eval (m : ℚ) ≠ 0) →
    (∀ N₀ : ℕ, ∃ N ≥ N₀, 1 ≤ N ∧
      seqAccelShadowRat (seqPrefixFromCoeff (fun m => P.eval (m : ℚ) / Q.eval (m : ℚ))) N 1 -
        seqAccelShadowRat (seqPrefixFromCoeff (fun m => P.eval (m : ℚ) / Q.eval (m : ℚ))) N 0 =
      bbpAccelShadowRat N 1 - bbpAccelShadowRat N 0) →
    ∀ m : ℕ, P.eval (m : ℚ) / Q.eval (m : ℚ) = bbpCoeffRat m :=
  @ratFunc_eq_bbpCoeffRat_of_cofinal_step_zero

example : ∀ (N k : ℕ), k ≤ N →
    stripFiveNat (bbpAccelShadowRat N k).den ∣ 3 ^ k * bbpCommonPrimeToFiveLcm N :=
  @bbpAccelShadowRat_oddCofactor_dvd_commonLcm

example : ∀ (L N : ℕ), 2 * L ≤ N →
    bbpBlockFiveFiveLcm L ∣ bbpCommonPrimeToFiveLcm N :=
  @bbpBlockFiveFiveLcm_dvd_commonLcm

example : ∀ (L : ℕ), 16 ^ L < 2 * bbpBlockFiveFiveLcm L :=
  @sixteen_pow_lt_two_mul_bbpBlockFiveFiveLcm

example : ∀ (L : ℕ), 15 ≤ L →
    145 * 16 ^ L < bbpBlockFiveFiveLcm L ∧ 8 * L * 16 ^ L < bbpBlockFiveFiveLcm L :=
  @bbpBlockFiveFiveLcm_gt_window_scale

example :
    globalCrossAnchorCoeff 0 = bbpCoeffRat 0 ∧
      (∀ m : ℕ, 0 < globalCrossAnchorCoeff m ∧ globalCrossAnchorCoeff m < 14) ∧
      (∀ N ≥ 1,
        0 < seqAccelShadowRat (seqPrefixFromCoeff globalCrossAnchorCoeff) N 1 -
          seqAccelShadowRat (seqPrefixFromCoeff globalCrossAnchorCoeff) N 0) ∧
      (∀ r ≥ 2,
        let L := ((5 ^ (2 * r) - 1) / 8) / 5
        bbpCoeffRat L + 5 ≤ globalCrossAnchorCoeff L) :=
  @globalCrossAnchorCoeff_bounds_and_ne_bbp

example : ∀ (r : ℕ), 2 ≤ r →
    let N := (5 ^ (2 * r) - 1) / 8
    let L := N / 5
    let S' := seqPrefixFromCoeff globalCrossAnchorCoeff
    ∀ k < N - 2 * L,
      seqAccelShadowRat S' N (k + 1) - seqAccelShadowRat S' N k =
        bbpAccelShadowRat N (k + 1) - bbpAccelShadowRat N k :=
  @globalCrossAnchor_pochhammer_steps_eq

example : ∀ (r k : ℕ),
    (let diff :=
        fiveAdicShadowMeas (seqPrefixFromCoeff globalCrossAnchorCoeff) r k -
          fiveAdicShadowMeas bbpPartialSumRat r k;
      ¬ 5 ∣ diff.den ∧ ((5 : ℤ) ^ (2 * r + 1)) ∣ diff.num) ∧
      seqPrimaryDir globalCrossAnchorCoeff r = bbpPrimaryDir r :=
  @globalCrossAnchor_shadowMeas_congruence_and_primaryDir

example : ∀ (r k : ℕ), 1 ≤ r → k ≤ (5 ^ (2 * r) - 1) / 8 →
    let N := (5 ^ (2 * r) - 1) / 8
    let R' := seqAccelShadowRat (seqPrefixFromCoeff globalCrossAnchorCoeff) N k
    ∃ D' : ℕ,
      R'.den = 5 ^ (2 * r + k) * D' ∧
        D'.Coprime 10 ∧
        D' ∣ 3 ^ k * bbpCommonPrimeToFiveLcm N :=
  @globalCrossAnchor_den_decomposition5

example : ∀ (r : ℕ), 2 ≤ r →
    let N := (5 ^ (2 * r) - 1) / 8
    let k := N / 2
    let L := N / 5
    let H := 16 ^ Nat.log 16 L
    let R' := seqAccelShadowRat (seqPrefixFromCoeff globalCrossAnchorCoeff) N k
    let Y' : ℝ := (R' : ℝ) - (bbpPrimaryDir r : ℝ) / (5 : ℝ) ^ (2 * r)
    (∀ i < L, Int.fract ((16 : ℝ) ^ i * (R' : ℝ)) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16)) ∧
      ratHexNearCollisionCount R' L H = L * (L - 1) / 2 ∧
      bbpPrimaryDir r ∈
        (Finset.range (5 ^ (2 * r))).filter
          (fun c : ℕ => ∀ i < L,
            Int.fract ((16 : ℝ) ^ i * (Y' + (c : ℝ) / (5 : ℝ) ^ (2 * r))) ∉
              Set.Ioo (1 / 4 : ℝ) (3 / 4)) :=
  @globalCrossAnchor_shadow_window_avoidance_and_collisions

example : ∀ (r : ℕ), 2 ≤ r → ∀ (h : ℤ),
    let N := (5 ^ (2 * r) - 1) / 8
    let k := N / 2
    let L := N / 5
    let R' := seqAccelShadowRat (seqPrefixFromCoeff globalCrossAnchorCoeff) N k
    let Y' : ℝ := (R' : ℝ) - (bbpPrimaryDir r : ℝ) / (5 : ℝ) ^ (2 * r)
    ‖fiveAdicWindowExpSum r L h Y' (bbpPrimaryDir r) - 1‖ ≤
      7 * |(h : ℝ)| / (4350 * (L : ℝ)) :=
  @globalCrossAnchor_windowExpSum_sub_one_le

example :
    HasSum (fun m : ℕ => (globalCrossAnchorCoeff m : ℝ) / (16 : ℝ) ^ m) globalCrossAnchorReal :=
  @hasSum_globalCrossAnchorCoeff

example : ∀ (r : ℕ), 2 ≤ r →
    let N := (5 ^ (2 * r) - 1) / 8
    let L := N / 5
    ∀ i < L,
      Int.fract ((16 : ℝ) ^ (N + i) * globalCrossAnchorReal) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16) :=
  @globalCrossAnchorReal_window_not_mem_Ioo

-- Concrete theorem-instantiating boundary checks.
-- 1. Nat.sub saturation boundary N = 0, k = 1 on shift/order tautology.
example (S : ℕ → ℚ) :
    seqAccelShadowRat S 1 1 - 16 * seqAccelShadowRat S 0 1 =
      15 * (seqAccelShadowRat S 1 2 - seqAccelShadowRat S 1 1) :=
  seqAccelShadowRat_succ_sub_sixteen_mul S 0 1

-- 2. Minimal N = 1 step-0 boundary and N = 2 homogeneous shift reconstruction.
example :
    seqAccelShadowRat bbpPartialSumRat 1 1 - seqAccelShadowRat bbpPartialSumRat 1 0 =
      bbpCoeffRat 1 / 15 :=
  seqAccelShadowRat_step_zero_eq bbpCoeffRat 1 le_rfl

example (c₀ : ℚ) :
    ∀ k < 2,
      seqAccelShadowRat (fun n => bbpPartialSumRat n + (16 : ℚ) ^ n * c₀) 2 (k + 1) -
          seqAccelShadowRat (fun n => bbpPartialSumRat n + (16 : ℚ) ^ n * c₀) 2 k =
        bbpAccelShadowRat 2 (k + 1) - bbpAccelShadowRat 2 k := by
  exact (seqAccelShadowRat_steps_eq_iff_hom_shift
    (fun n => bbpPartialSumRat n + (16 : ℚ) ^ n * c₀) bbpPartialSumRat 2).mpr
    (fun n _ => by ring)

-- 3. Exact equality thresholds L = 0, L = 15, 2 * L = N, and k = N.
example : 1 < 2 * bbpBlockFiveFiveLcm 0 ∧
    145 * 16 ^ 15 < bbpBlockFiveFiveLcm 15 ∧
    120 * 16 ^ 15 < bbpBlockFiveFiveLcm 15 ∧
    bbpBlockFiveFiveLcm 15 ∣ bbpCommonPrimeToFiveLcm 30 ∧
    stripFiveNat (bbpAccelShadowRat 3 3).den ∣ 27 * bbpCommonPrimeToFiveLcm 3 :=
  ⟨sixteen_pow_lt_two_mul_bbpBlockFiveFiveLcm 0,
    (bbpBlockFiveFiveLcm_gt_window_scale 15 le_rfl).1,
    by simpa using (bbpBlockFiveFiveLcm_gt_window_scale 15 le_rfl).2,
    bbpBlockFiveFiveLcm_dvd_commonLcm 15 30 (by decide),
    by simpa using bbpAccelShadowRat_oddCofactor_dvd_commonLcm 3 3 le_rfl⟩

-- 4. Anchor r = 2 (N_2 = 78, L_2 = 15, k_2 = 39) concrete multi-anchor obstruction instantiation.
example :
    let S' := seqPrefixFromCoeff globalCrossAnchorCoeff
    let R' := seqAccelShadowRat S' 78 39
    bbpCoeffRat 15 + 5 ≤ globalCrossAnchorCoeff 15 ∧
      (∀ k < 48,
        seqAccelShadowRat S' 78 (k + 1) - seqAccelShadowRat S' 78 k =
          bbpAccelShadowRat 78 (k + 1) - bbpAccelShadowRat 78 k) ∧
      seqPrimaryDir globalCrossAnchorCoeff 2 = bbpPrimaryDir 2 ∧
      (∃ D' : ℕ, R'.den = 5 ^ 43 * D' ∧ D'.Coprime 10 ∧ D' ∣ 3 ^ 39 * bbpCommonPrimeToFiveLcm 78) ∧
      ratHexNearCollisionCount R' 15 1 = 105 ∧
      (∀ i < 15,
        Int.fract ((16 : ℝ) ^ (78 + i) * globalCrossAnchorReal) ∉
          Set.Ioo (1 / 16 : ℝ) (15 / 16)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using globalCrossAnchorCoeff_bounds_and_ne_bbp.2.2.2 2 le_rfl
  · intro k hk
    simpa using globalCrossAnchor_pochhammer_steps_eq 2 le_rfl k (by simpa using hk)
  · exact (globalCrossAnchor_shadowMeas_congruence_and_primaryDir 2 39).2
  · simpa using globalCrossAnchor_den_decomposition5 2 39 (by decide) (by decide)
  · have hcoll := (globalCrossAnchor_shadow_window_avoidance_and_collisions 2 le_rfl).2.1
    have hlog : Nat.log 16 15 = 0 := by decide
    simpa [hlog] using hcoll
  · intro i hi
    simpa using globalCrossAnchorReal_window_not_mem_Ioo 2 le_rfl i (by simpa using hi)

-- 5. Discriminating r = 3 (N_3 = 1953, L_3 = 390, H_3 = 256, 75855 collisions) instantiation (I2),
-- equality-threshold ratHexNearCollisionCount check (D8), and non-coprime-moduli solvePrefixLcm
-- correspondence check against checker_v2.py (Q1).
example :
    let R₃ := seqAccelShadowRat (seqPrefixFromCoeff globalCrossAnchorCoeff) 1953 976
    let d_nc : ℕ → ℕ := fun i => if i = 0 then 6 else if i = 1 then 9 else 15
    let a_nc : ℕ → ℕ := fun i => if i = 0 then 5 else if i = 1 then 2 else 7
    ratHexNearCollisionCount R₃ 390 256 = 75855 ∧
      ratHexNearCollisionCount (1 / 240 : ℚ) 2 16 = 1 ∧
      (solvePrefixLcm d_nc a_nc 2 (-17) 0 = 7 ∧
        solvePrefixLcm d_nc a_nc 2 (-17) 1 = 5 ∧
        solvePrefixLcm d_nc a_nc 2 (-17) 2 = 4) := by
  refine ⟨?_, ?_, ?_⟩
  · have hcoll := (globalCrossAnchor_shadow_window_avoidance_and_collisions 3 (by decide)).2.1
    have hlog : Nat.log 16 390 = 2 := by decide
    simpa [hlog] using hcoll
  · have hfr : Int.fract ((16 : ℚ) ^ (1 : ℕ) * (1 / 240 : ℚ) -
        (16 : ℚ) ^ (0 : ℕ) * (1 / 240 : ℚ)) = 1 / 16 := by
      have heq : (16 : ℚ) ^ (1 : ℕ) * (1 / 240 : ℚ) - (16 : ℚ) ^ (0 : ℕ) * (1 / 240 : ℚ) =
          1 / 16 := by norm_num
      rw [heq]
      exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    unfold ratHexNearCollisionCount
    push_cast
    have hfilt :
        Finset.univ.filter (fun p : Fin 2 × Fin 2 =>
          p.1 < p.2 ∧ ratCircleNorm ((16 : ℚ) ^ (p.2 : ℕ) * (1 / 240 : ℚ) -
            (16 : ℚ) ^ (p.1 : ℕ) * (1 / 240 : ℚ)) ≤ 1 / (16 : ℚ)) = {(0, 1)} := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j
      · simp
      · simp [ratCircleNorm] at hfr ⊢
        rw [hfr]
        norm_num
      · simp
      · simp
    rw [hfilt]
    rfl
  · have ha56 : Nat.gcdA 5 6 = -1 := by
      unfold Nat.gcdA Nat.xgcd
      rw [Nat.xgcdAux_rec (by norm_num), Nat.xgcdAux_rec (by norm_num), Nat.xgcd_zero_left]
      norm_num
    have ha29 : Nat.gcdA 2 9 = -4 := by
      unfold Nat.gcdA Nat.xgcd
      rw [Nat.xgcdAux_rec (by norm_num), Nat.xgcdAux_rec (by norm_num), Nat.xgcd_zero_left]
      norm_num
    have ha715 : Nat.gcdA 7 15 = -2 := by
      unfold Nat.gcdA Nat.xgcd
      rw [Nat.xgcdAux_rec (by norm_num), Nat.xgcdAux_rec (by norm_num), Nat.xgcd_zero_left]
      norm_num
    have ha69 : Nat.gcdA 6 9 = -1 ∧ Nat.gcdB 6 9 = 1 := by
      unfold Nat.gcdA Nat.gcdB Nat.xgcd
      rw [Nat.xgcdAux_rec (by norm_num), Nat.xgcdAux_rec (by norm_num), Nat.xgcd_zero_left]
      norm_num
    have ha1815 : Nat.gcdA 18 15 = 1 ∧ Nat.gcdB 18 15 = -1 := by
      unfold Nat.gcdA Nat.gcdB Nat.xgcd
      rw [Nat.xgcdAux_rec (by norm_num), Nat.xgcdAux_rec (by norm_num),
        Nat.xgcdAux_rec (by norm_num), Nat.xgcd_zero_left]
      norm_num
    have hlcm1 : prefixLcm (fun i => if i = 0 then 6 else if i = 1 then 9 else 15) 1 = 18 := by
      decide
    have hlcm0 : prefixLcm (fun i => if i = 0 then 6 else if i = 1 then 9 else 15) 0 = 6 := rfl
    dsimp only [solvePrefixLcm]
    norm_num [hlcm1, hlcm0, ha1815.1, ha1815.2, ha69.1, ha69.2, ha56, ha29, ha715]

-- Guarded axiom audits for CrossAnchorObstruction (18 declarations).

/--
info: 'PiDisjunctivity.seqPrefixFromCoeff_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.seqPrefixFromCoeff_succ

/--
info: 'PiDisjunctivity.seqAccelShadowRat_succ_sub_sixteen_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.seqAccelShadowRat_succ_sub_sixteen_mul

/--
info: 'PiDisjunctivity.seqAccelShadowRat_step_zero_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.seqAccelShadowRat_step_zero_eq

/--
info: 'PiDisjunctivity.seqAccelShadowRat_steps_eq_iff_hom_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.seqAccelShadowRat_steps_eq_iff_hom_shift

/--
info: 'PiDisjunctivity.seqPrefix_eq_bbp_of_all_steps_and_init' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.seqPrefix_eq_bbp_of_all_steps_and_init

/--
info: 'PiDisjunctivity.ratFunc_eq_bbpCoeffRat_of_cofinal_step_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.ratFunc_eq_bbpCoeffRat_of_cofinal_step_zero

/--
info: 'PiDisjunctivity.bbpAccelShadowRat_oddCofactor_dvd_commonLcm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpAccelShadowRat_oddCofactor_dvd_commonLcm

/--
info: 'PiDisjunctivity.bbpBlockFiveFiveLcm_dvd_commonLcm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpBlockFiveFiveLcm_dvd_commonLcm

/--
info: 'PiDisjunctivity.sixteen_pow_lt_two_mul_bbpBlockFiveFiveLcm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.sixteen_pow_lt_two_mul_bbpBlockFiveFiveLcm

/--
info: 'PiDisjunctivity.bbpBlockFiveFiveLcm_gt_window_scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpBlockFiveFiveLcm_gt_window_scale

/--
info: 'PiDisjunctivity.globalCrossAnchorCoeff_bounds_and_ne_bbp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.globalCrossAnchorCoeff_bounds_and_ne_bbp

/--
info: 'PiDisjunctivity.globalCrossAnchor_pochhammer_steps_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.globalCrossAnchor_pochhammer_steps_eq

/--
info: 'PiDisjunctivity.globalCrossAnchor_shadowMeas_congruence_and_primaryDir' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.globalCrossAnchor_shadowMeas_congruence_and_primaryDir

/--
info: 'PiDisjunctivity.globalCrossAnchor_den_decomposition5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.globalCrossAnchor_den_decomposition5

/--
info: 'PiDisjunctivity.globalCrossAnchor_shadow_window_avoidance_and_collisions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.globalCrossAnchor_shadow_window_avoidance_and_collisions

/--
info: 'PiDisjunctivity.globalCrossAnchor_windowExpSum_sub_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.globalCrossAnchor_windowExpSum_sub_one_le

/--
info: 'PiDisjunctivity.hasSum_globalCrossAnchorCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.hasSum_globalCrossAnchorCoeff

/--
info: 'PiDisjunctivity.globalCrossAnchorReal_window_not_mem_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.globalCrossAnchorReal_window_not_mem_Ioo

end CrossAnchorObstructionAudit

section ThueMorseThresholdAudit

open PiDisjunctivity

-- Full-type signature and definitional `rfl` audits for all 4 public definitions, plus full-type
-- signature audits for all 17 public theorems in `PiDisjunctivity.BBP.ThueMorseThreshold`.
example : ℕ → ℕ := @PiDisjunctivity.thueMorseBit
noncomputable example : ℕ → ℝ := @PiDisjunctivity.thueMorseHexTerm
noncomputable example : ℝ := @PiDisjunctivity.thueMorseHexConst
noncomputable example : ℝ → ℝ := @PiDisjunctivity.realCircleNorm

example (n : ℕ) : thueMorseBit n = (Nat.digits 2 n).sum % 2 := rfl
example (j : ℕ) : thueMorseHexTerm j = (15 * (thueMorseBit j : ℝ)) / (16 : ℝ) ^ (j + 1) := rfl
example : thueMorseHexConst = ∑' j : ℕ, thueMorseHexTerm j := rfl
example (x : ℝ) : realCircleNorm x = min (Int.fract x) (1 - Int.fract x) := rfl

example : thueMorseBit 0 = 0 :=
  @PiDisjunctivity.thueMorseBit_zero

example : ∀ (n : ℕ), thueMorseBit n ≤ 1 :=
  @PiDisjunctivity.thueMorseBit_le_one

example : ∀ (n : ℕ), thueMorseBit (2 * n) = thueMorseBit n :=
  @PiDisjunctivity.thueMorseBit_two_mul

example : ∀ (n : ℕ), thueMorseBit (2 * n + 1) = 1 - thueMorseBit n :=
  @PiDisjunctivity.thueMorseBit_two_mul_add_one

example : HasSum thueMorseHexTerm thueMorseHexConst :=
  @PiDisjunctivity.hasSum_thueMorseHexTerm

example :
    (1 : ℝ) / 17 < 255 / 4096 ∧
      (255 : ℝ) / 4096 < 16 / 257 ∧
      (16 : ℝ) / 257 < thueMorseHexConst ∧
      thueMorseHexConst < 271 / 4352 ∧
      (271 : ℝ) / 4352 < 1 / 16 :=
  @PiDisjunctivity.thueMorseHexConst_rational_brackets

example :
    (6227016815 : ℝ) / 10 ^ 11 < thueMorseHexConst ∧
      thueMorseHexConst < (6227016825 : ℝ) / 10 ^ 11 :=
  @PiDisjunctivity.thueMorseHexConst_decimal_enclosure

example : Irrational thueMorseHexConst :=
  @PiDisjunctivity.irrational_thueMorseHexConst

example : ∀ (n : ℕ),
    Int.fract ((16 : ℝ) ^ n * thueMorseHexConst) ∉
      Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  @PiDisjunctivity.thueMorseHexConst_orbit_not_mem_Ioo

example : ∀ (β : ℝ), Irrational β → ∀ (δ : ℝ), δ < thueMorseHexConst → ∀ (N : ℕ),
    ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * β) ∈ Set.Ioo δ (1 - δ) :=
  @PiDisjunctivity.irrational_cofinal_fract_mem_Ioo_thueMorse

example : ∀ (d : ℕ) (u : Fin d → ℤ), bbpMultiShiftMultiplier d u ≠ 0 →
    ∀ (δ : ℝ), δ < thueMorseHexConst → ∀ (N : ℕ),
      ∃ n ≥ N, Int.fract (bbpMultiShiftPrefix d u n) ∈ Set.Ioo δ (1 - δ) :=
  @PiDisjunctivity.bbpMultiShiftPrefix_cofinal_mem_Ioo_thueMorse

example : ∀ (δ : ℝ), δ < thueMorseHexConst → ∀ (N : ℕ),
    ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo δ (1 - δ) :=
  @PiDisjunctivity.pi_orbit_cofinal_mem_Ioo_thueMorse

example : ∀ (δ : ℝ), δ < thueMorseHexConst → ∀ (N : ℕ),
    ∃ n ≥ N, bbpRecurrence (n + 1) ∈ Set.Ioo δ (1 - δ) :=
  @PiDisjunctivity.bbpRecurrence_cofinal_mem_Ioo_thueMorse

example : ∀ (q : ℚ), realCircleNorm (q : ℝ) = (ratCircleNorm q : ℝ) :=
  @PiDisjunctivity.realCircleNorm_ratCast

example : ∀ (x : ℝ), Irrational x →
    (∃ N₀ : ℕ, ∀ n ≥ N₀,
      Int.fract ((16 : ℝ) ^ n * x) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)) →
    ∀ (k : ℕ), 1 ≤ k →
      ∃ S : ℕ, ∀ j : ℕ,
        realCircleNorm (((16 : ℝ) ^ (2 ^ (k - 1)) + 1) * (16 : ℝ) ^ (S + j * 2 ^ k) * x) ≤
          1 / (16 : ℝ) ^ (2 ^ (k - 1)) :=
  @PiDisjunctivity.irrational_critical_avoidance_aligned_carry_le

example : ∀ (x : ℝ), Irrational x → ∀ (k : ℕ), 1 ≤ k →
    (∀ r < 2 ^ k, ∀ J : ℕ, ∃ j ≥ J,
      1 / (16 : ℝ) ^ (2 ^ (k - 1)) <
        realCircleNorm (((16 : ℝ) ^ (2 ^ (k - 1)) + 1) * (16 : ℝ) ^ (r + j * 2 ^ k) * x)) →
    ∀ (N : ℕ),
      ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * x) ∈
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  @PiDisjunctivity.irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_all_classes_carry_gt

example : ∀ (k : ℕ), 1 ≤ k → ∀ (ε : ℝ), 0 < ε →
    (∀ r < 2 ^ k, ∀ J : ℕ, ∃ j ≥ J,
      1 / (16 : ℝ) ^ (2 ^ (k - 1)) + ε ≤
        (ratCircleNorm (bbpPartialSumRat (r + j * 2 ^ k + 2 ^ (k - 1)) +
          bbpPartialSumRat (r + j * 2 ^ k)) : ℝ)) →
    ∀ (N : ℕ),
      ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  @PiDisjunctivity.pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_all_classes_bbpPrefix_gt

-- Concrete theorem-instantiating boundary checks.
-- 1. `n = 0` and odd/even parity boundaries on `thueMorseBit`.
example :
    thueMorseBit 0 = 0 ∧
      thueMorseBit 1 = 1 ∧
      thueMorseBit 2 = 1 ∧
      thueMorseBit 3 = 0 ∧
      thueMorseBit 7 = 1 ∧
      thueMorseBit (2 * 0) = thueMorseBit 0 ∧
      thueMorseBit (2 * 3 + 1) = 1 - thueMorseBit 3 ∧
      thueMorseBit 7 ≤ 1 :=
  ⟨thueMorseBit_zero, by decide, by decide, by decide, by decide,
    thueMorseBit_two_mul 0, thueMorseBit_two_mul_add_one 3, thueMorseBit_le_one 7⟩

-- 2. Sharpness and bracket boundaries: `1 / 17 < 16 / 257 < τ_TM < 1 / 16` and `τ_TM` avoidance
-- at `n = 0` and `n = 1`.
example :
    (1 : ℝ) / 17 < 16 / 257 ∧
      (16 : ℝ) / 257 < thueMorseHexConst ∧
      thueMorseHexConst < 1 / 16 ∧
      Int.fract ((16 : ℝ) ^ (0 : ℕ) * thueMorseHexConst) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) ∧
      Int.fract ((16 : ℝ) ^ (1 : ℕ) * thueMorseHexConst) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) := by
  have hb := thueMorseHexConst_rational_brackets
  refine ⟨by linarith [hb.1, hb.2.1], hb.2.2.1, by linarith [hb.2.2.2.1, hb.2.2.2.2],
    thueMorseHexConst_orbit_not_mem_Ioo 0, thueMorseHexConst_orbit_not_mem_Ioo 1⟩

-- 3. Explicit instantiation past the rational `1 / 17` and `255 / 4096` thresholds (`δ = 16 / 257`)
-- as well as negative `δ = -1` boundary on both generic irrational orbits (`thueMorseHexConst`) and
-- the `max δ 0` BBP transfers (`bbpRecurrence`, `M_u = 17` multi-shift).
example :
    (∃ n ≥ 10, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
      Set.Ioo ((16 : ℝ) / 257) (1 - (16 : ℝ) / 257)) ∧
    (∃ n ≥ 0, Int.fract ((16 : ℝ) ^ n * thueMorseHexConst) ∈ Set.Ioo (-1 : ℝ) 2) ∧
    (∃ n ≥ 10, bbpRecurrence (n + 1) ∈ Set.Ioo ((16 : ℝ) / 257) (1 - (16 : ℝ) / 257)) ∧
    (∃ n ≥ 0, bbpRecurrence (n + 1) ∈ Set.Ioo (-1 : ℝ) 2) ∧
    (∃ n ≥ 5, Int.fract (bbpMultiShiftPrefix 2 ![1, 1] n) ∈
      Set.Ioo ((16 : ℝ) / 257) (1 - (16 : ℝ) / 257)) ∧
    (∃ n ≥ 0, Int.fract (bbpMultiShiftPrefix 2 ![1, 1] n) ∈ Set.Ioo (-1 : ℝ) 2) := by
  have h16_257 : (16 : ℝ) / 257 < thueMorseHexConst :=
    thueMorseHexConst_rational_brackets.2.2.1
  have hneg1 : (-1 : ℝ) < thueMorseHexConst := by linarith
  have hM17 : bbpMultiShiftMultiplier 2 ![1, 1] ≠ 0 := by decide
  refine ⟨pi_orbit_cofinal_mem_Ioo_thueMorse (16 / 257) h16_257 10, ?_,
    bbpRecurrence_cofinal_mem_Ioo_thueMorse (16 / 257) h16_257 10, ?_,
    bbpMultiShiftPrefix_cofinal_mem_Ioo_thueMorse 2 ![1, 1] hM17 (16 / 257) h16_257 5, ?_⟩
  · obtain ⟨n, hn, hmem⟩ :=
      irrational_cofinal_fract_mem_Ioo_thueMorse thueMorseHexConst
        irrational_thueMorseHexConst (-1) hneg1 0
    exact ⟨n, hn, ⟨by linarith [hmem.1], by linarith [hmem.2]⟩⟩
  · obtain ⟨n, hn, hmem⟩ :=
      bbpRecurrence_cofinal_mem_Ioo_thueMorse (-1) hneg1 0
    exact ⟨n, hn, ⟨by linarith [hmem.1], by linarith [hmem.2]⟩⟩
  · obtain ⟨n, hn, hmem⟩ :=
      bbpMultiShiftPrefix_cofinal_mem_Ioo_thueMorse 2 ![1, 1] hM17 (-1) hneg1 0
    exact ⟨n, hn, ⟨by linarith [hmem.1], by linarith [hmem.2]⟩⟩

-- 4. `realCircleNorm_ratCast` boundaries (`0`, `1/2`, `-3/4`) and end-to-end instantiation of
-- `irrational_critical_avoidance_aligned_carry_le` on the extremal irrational `thueMorseHexConst`
-- at minimal depth `k = 1` (`ℓ = 1`) and `k = 2` (`ℓ = 2`).
example :
    realCircleNorm ((0 : ℚ) : ℝ) = 0 ∧
      realCircleNorm ((1 / 2 : ℚ) : ℝ) = 1 / 2 ∧
      realCircleNorm ((-3 / 4 : ℚ) : ℝ) = 1 / 4 ∧
      (∃ S : ℕ, ∀ j : ℕ,
        realCircleNorm (17 * (16 : ℝ) ^ (S + j * 2) * thueMorseHexConst) ≤ 1 / 16) ∧
      (∃ S : ℕ, ∀ j : ℕ,
        realCircleNorm (257 * (16 : ℝ) ^ (S + j * 4) * thueMorseHexConst) ≤ 1 / 256) := by
  have havoid : ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Int.fract ((16 : ℝ) ^ n * thueMorseHexConst) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
    ⟨0, fun n _ => thueMorseHexConst_orbit_not_mem_Ioo n⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [realCircleNorm_ratCast]; norm_num [ratCircleNorm, Int.fract]
  · rw [realCircleNorm_ratCast]
    have hfr : Int.fract (1 / 2 : ℚ) = 1 / 2 :=
      Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    rw [ratCircleNorm, hfr]
    norm_num
  · rw [realCircleNorm_ratCast]
    have hfr : Int.fract (-3 / 4 : ℚ) = 1 / 4 := by
      apply Int.fract_eq_iff.mpr
      exact ⟨by norm_num, by norm_num, -1, by norm_num⟩
    rw [ratCircleNorm, hfr]
    norm_num
  · obtain ⟨S, hS⟩ := irrational_critical_avoidance_aligned_carry_le
      thueMorseHexConst irrational_thueMorseHexConst havoid 1 le_rfl
    refine ⟨S, fun j => ?_⟩
    have hj := hS j
    norm_num at hj ⊢
    exact hj
  · obtain ⟨S, hS⟩ := irrational_critical_avoidance_aligned_carry_le
      thueMorseHexConst irrational_thueMorseHexConst havoid 2 (by decide)
    refine ⟨S, fun j => ?_⟩
    have hj := hS j
    norm_num at hj ⊢
    exact hj

-- 5. Minimal depth `k = 1` (`ℓ = 1`) boundary instantiation of the two contrapositive criteria.
example (x : ℝ) (hx : Irrational x)
    (hall_real : ∀ r < 2, ∀ J : ℕ, ∃ j ≥ J,
      (1 : ℝ) / 16 < realCircleNorm (17 * (16 : ℝ) ^ (r + j * 2) * x)) :
    ∃ n ≥ 0, Int.fract ((16 : ℝ) ^ n * x) ∈
      Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) := by
  apply irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_all_classes_carry_gt
    x hx 1 le_rfl _ 0
  intro r hr J
  obtain ⟨j, hj, hgt⟩ := hall_real r (by omega) J
  refine ⟨j, hj, ?_⟩
  norm_num at hgt ⊢
  exact hgt

example
    (hall_rat : ∀ r < 2, ∀ J : ℕ, ∃ j ≥ J,
      (1 : ℝ) / 16 + 1 / 1000 ≤
        (ratCircleNorm (bbpPartialSumRat (r + j * 2 + 1) +
          bbpPartialSumRat (r + j * 2)) : ℝ)) :
    ∃ n ≥ 0, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
      Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) := by
  simpa using pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_all_classes_bbpPrefix_gt
    1 le_rfl (1 / 1000) (by norm_num) (by simpa using hall_rat) 0

/--
info: 'PiDisjunctivity.thueMorseBit_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.thueMorseBit_zero

/--
info: 'PiDisjunctivity.thueMorseBit_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.thueMorseBit_le_one

/--
info: 'PiDisjunctivity.thueMorseBit_two_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.thueMorseBit_two_mul

/--
info: 'PiDisjunctivity.thueMorseBit_two_mul_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.thueMorseBit_two_mul_add_one

/--
info: 'PiDisjunctivity.hasSum_thueMorseHexTerm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.hasSum_thueMorseHexTerm

/--
info: 'PiDisjunctivity.thueMorseHexConst_rational_brackets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.thueMorseHexConst_rational_brackets

/--
info: 'PiDisjunctivity.thueMorseHexConst_decimal_enclosure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.thueMorseHexConst_decimal_enclosure

/--
info: 'PiDisjunctivity.irrational_thueMorseHexConst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_thueMorseHexConst

/--
info: 'PiDisjunctivity.thueMorseHexConst_orbit_not_mem_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.thueMorseHexConst_orbit_not_mem_Ioo

/--
info: 'PiDisjunctivity.irrational_cofinal_fract_mem_Ioo_thueMorse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_cofinal_fract_mem_Ioo_thueMorse

/--
info: 'PiDisjunctivity.bbpMultiShiftPrefix_cofinal_mem_Ioo_thueMorse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpMultiShiftPrefix_cofinal_mem_Ioo_thueMorse

/--
info: 'PiDisjunctivity.pi_orbit_cofinal_mem_Ioo_thueMorse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.pi_orbit_cofinal_mem_Ioo_thueMorse

/--
info: 'PiDisjunctivity.bbpRecurrence_cofinal_mem_Ioo_thueMorse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpRecurrence_cofinal_mem_Ioo_thueMorse

/--
info: 'PiDisjunctivity.realCircleNorm_ratCast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.realCircleNorm_ratCast

/--
info: 'PiDisjunctivity.irrational_critical_avoidance_aligned_carry_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_critical_avoidance_aligned_carry_le

/--
info: 'PiDisjunctivity.irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_all_classes_carry_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_all_classes_carry_gt

/--
info: 'PiDisjunctivity.pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_all_classes_bbpPrefix_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_all_classes_bbpPrefix_gt

end ThueMorseThresholdAudit

section ThueMorseSubshiftAudit

open PiDisjunctivity

-- Full-type signature and definitional `rfl` audits for all 3 public `@[expose]` definitions,
-- plus full-type `@` signature audits for all 18 public theorems in `ThueMorseSubshift`.
example : (ℕ → ℕ) → Prop := @PiDisjunctivity.isInTMSubshift
noncomputable example : (ℕ → ℕ) → ℝ := @PiDisjunctivity.tmHexVal
noncomputable example : ℝ := @PiDisjunctivity.lacunaryHexZeroFConst

example (w : ℕ → ℕ) :
    isInTMSubshift w =
      ((∀ n : ℕ, w n ≤ 1) ∧ ∀ L : ℕ, ∃ p : ℕ, ∀ i < L, w i = thueMorseBit (p + i)) := rfl
example (w : ℕ → ℕ) :
    tmHexVal w = ∑' j : ℕ, (15 * (w j : ℝ)) / (16 : ℝ) ^ (j + 1) := rfl
example : tmHexVal thueMorseBit = thueMorseHexConst := rfl
example : lacunaryHexZeroFConst = ∑' r : ℕ, (15 : ℝ) / (16 : ℝ) ^ ((r + 1) ^ 2) := rfl

example : isInTMSubshift thueMorseBit :=
  @PiDisjunctivity.isInTMSubshift_thueMorseBit

example : tmHexVal thueMorseBit = thueMorseHexConst :=
  @PiDisjunctivity.tmHexVal_thueMorseBit

example : ∀ {w : ℕ → ℕ}, isInTMSubshift w → ∀ (k : ℕ), isInTMSubshift (fun n => w (k + n)) :=
  @PiDisjunctivity.isInTMSubshift_shift

example : ∀ {w : ℕ → ℕ}, isInTMSubshift w → isInTMSubshift (fun n => 1 - w n) :=
  @PiDisjunctivity.isInTMSubshift_comp

example : ∀ {w : ℕ → ℕ}, isInTMSubshift w → Irrational (tmHexVal w) :=
  @PiDisjunctivity.irrational_tmHexVal_of_isInTMSubshift

example : ∀ {w : ℕ → ℕ}, isInTMSubshift w → ∀ (n : ℕ),
    Int.fract ((16 : ℝ) ^ n * tmHexVal w) ∉
      Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  @PiDisjunctivity.tmHexVal_orbit_not_mem_Ioo

example : ∀ {w₁ w₂ : ℕ → ℕ},
    isInTMSubshift w₁ → isInTMSubshift w₂ → tmHexVal w₁ = tmHexVal w₂ → w₁ = w₂ :=
  @PiDisjunctivity.tmHexVal_injOn_tmSubshift

example : ∀ (x : ℝ), Irrational x →
    (∃ N₀ : ℕ, ∀ n ≥ N₀,
      Int.fract ((16 : ℝ) ^ n * x) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)) →
    ∃ M₁ : ℕ,
      (∀ j : ℕ,
        (Int.fract ((16 : ℝ) ^ (M₁ + 2 * j) * x) ∈ Set.Ioc 0 thueMorseHexConst ∧
          Int.fract ((16 : ℝ) ^ (M₁ + 2 * j + 1) * x) ∈ Set.Ico (1 - thueMorseHexConst) 1) ∨
        (Int.fract ((16 : ℝ) ^ (M₁ + 2 * j) * x) ∈ Set.Ico (1 - thueMorseHexConst) 1 ∧
          Int.fract ((16 : ℝ) ^ (M₁ + 2 * j + 1) * x) ∈ Set.Ioc 0 thueMorseHexConst)) ∧
      (∀ n ≥ M₁,
        (∃ i < 3, Int.fract ((16 : ℝ) ^ (n + i) * x) ∈ Set.Ioc 0 thueMorseHexConst) ∧
        (∃ i < 3, Int.fract ((16 : ℝ) ^ (n + i) * x) ∈ Set.Ico (1 - thueMorseHexConst) 1)) ∧
      (∀ L : ℕ,
        ((Finset.range (2 * L)).filter
          (fun i => Int.fract ((16 : ℝ) ^ (M₁ + i) * x) ≤ thueMorseHexConst)).card = L ∧
        ((Finset.range (2 * L)).filter
          (fun i => 1 - thueMorseHexConst ≤ Int.fract ((16 : ℝ) ^ (M₁ + i) * x))).card = L) :=
  @PiDisjunctivity.irrational_critical_avoidance_pair_alternation_and_occupancy

example :
    (∀ n : ℕ, Int.fract ((16 : ℝ) ^ n * lacunaryHexZeroFConst) ∉
      Set.Ioo (1 / 16 : ℝ) (15 / 16)) ∧
    (∀ N : ℕ, ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * lacunaryHexZeroFConst) ∈
      Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)) :=
  @PiDisjunctivity.lacunaryHexZeroFConst_avoid_one_sixteenth_and_visit_thueMorse

example : ∀ (x : ℝ), Irrational x →
    (∃ N₀ : ℕ, ∀ n ≥ N₀,
      Int.fract ((16 : ℝ) ^ n * x) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)) →
    (∀ L : ℕ, ∃ M : ℕ, ∀ n ≥ M, ∃ p : ℕ, ∀ i < L,
      (Int.fract ((16 : ℝ) ^ (n + i) * x) < 1 / 16 ↔ thueMorseBit (p + i) = 0)) ∧
    (∀ w : ℕ → ℕ, isInTMSubshift w → ∀ ε > 0, ∀ N : ℕ,
      ∃ n ≥ N, |Int.fract ((16 : ℝ) ^ n * x) - tmHexVal w| < ε) :=
  @PiDisjunctivity.irrational_critical_avoidance_omega_limit_tmSubshift

example : ∀ (β : ℝ), Irrational β → ∀ (a : ℝ), a < thueMorseHexConst → ∀ (N : ℕ),
    ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * β) ∈ Set.Ioo a (1 - thueMorseHexConst) :=
  @PiDisjunctivity.irrational_cofinal_fract_mem_Ioo_left_thueMorse

example : ∀ (β : ℝ), Irrational β → ∀ (b : ℝ), 1 - thueMorseHexConst < b → ∀ (N : ℕ),
    ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * β) ∈ Set.Ioo thueMorseHexConst b :=
  @PiDisjunctivity.irrational_cofinal_fract_mem_Ioo_right_thueMorse

example :
    (∀ a < thueMorseHexConst, ∀ N : ℕ,
      ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo a (1 - thueMorseHexConst)) ∧
    (∀ b > 1 - thueMorseHexConst, ∀ N : ℕ,
      ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo thueMorseHexConst b) ∧
    (∀ a < thueMorseHexConst, ∀ N : ℕ,
      ∃ n ≥ N, bbpRecurrence (n + 1) ∈ Set.Ioo a (1 - thueMorseHexConst)) :=
  @PiDisjunctivity.pi_orbit_and_bbpRecurrence_cofinal_asymmetric_thueMorse

example : ∀ (s : ℕ),
    bbpPartialSumRat (s + 1) + bbpPartialSumRat s =
      17 * bbpPartialSumRat s + bbpCoeffRat (s + 1) :=
  @PiDisjunctivity.bbpPartialSumRat_succ_add_self

example : ∀ (x : ℝ), Irrational x → ∀ (τ' : ℝ), τ' < 271 / 4352 →
    (∃ N₀ : ℕ, ∀ n ≥ N₀, Int.fract ((16 : ℝ) ^ n * x) ∉ Set.Ioo τ' (1 - τ')) →
    ∃ M₀ : ℕ, ∀ s ≥ M₀,
      realCircleNorm (17 * (16 : ℝ) ^ s * x) ≤ 17 * τ' - 1 ∨
      realCircleNorm (17 * (16 : ℝ) ^ s * x) ∈
        Set.Icc (17 * (1 - 16 * τ')) (17 * τ' / 16) :=
  @PiDisjunctivity.irrational_avoid_supercritical_seventeen_norm_dichotomy

example : ∀ (x : ℝ), Irrational x →
    (∃ N₀ : ℕ, ∀ n ≥ N₀,
      Int.fract ((16 : ℝ) ^ n * x) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)) →
    ∃ r < 2,
      (∃ M₀ : ℕ, ∀ j ≥ M₀,
        realCircleNorm (17 * (16 : ℝ) ^ (r + 2 * j) * x) ≤ 17 * thueMorseHexConst - 1) ∧
      (∀ J : ℕ, ∃ j ≥ J,
        realCircleNorm (17 * (16 : ℝ) ^ ((1 - r) + 2 * j) * x) ∈
          Set.Icc (17 * (1 - 16 * thueMorseHexConst)) (17 * thueMorseHexConst / 16)) :=
  @PiDisjunctivity.irrational_critical_avoidance_parity_norm_split

example :
    (∀ r < 2, ∀ J : ℕ, ∃ j ≥ J,
      (15 / 256 : ℚ) ≤
        ratCircleNorm (17 * bbpPartialSumRat (r + 2 * j) + bbpCoeffRat (r + 2 * j + 1))) →
    ∀ (δ : ℝ), δ < 271 / 4352 → ∀ (N : ℕ),
      (∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo δ (1 - δ)) ∧
      (∃ n ≥ N, bbpRecurrence (n + 1) ∈ Set.Ioo δ (1 - δ)) :=
  @PiDisjunctivity.bbp_supercritical_mem_Ioo_of_two_parity_ge_15_div_256

example :
    ((∀ N₀ : ℕ, ∃ s ≥ N₀,
        ratCircleNorm (17 * bbpPartialSumRat s + bbpCoeffRat (s + 1)) ∈
          Set.Icc (15 / 256 : ℚ) (1 / 16)) ∨
      (∀ N₀ : ℕ, ∃ s ≥ N₀,
        (271 / 4096 : ℚ) ≤
          ratCircleNorm (17 * bbpPartialSumRat s + bbpCoeffRat (s + 1)))) →
    ∀ (δ : ℝ), δ < 271 / 4352 → ∀ (N : ℕ),
      (∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo δ (1 - δ)) ∧
      (∃ n ≥ N, bbpRecurrence (n + 1) ∈ Set.Ioo δ (1 - δ)) :=
  @PiDisjunctivity.bbp_supercritical_mem_Ioo_of_parity_free_gap_or_upper_wall

-- Concrete theorem-instantiating boundary checks.
-- 1. `Ω_TM` closure under shift + complement (`fun n => 1 - thueMorseBit (3 + n)`), irrationality,
-- critical-interval avoidance at `n = 0, 2`, and `tmHexVal` injectivity (`w ≠ thueMorseBit` at `0`
-- implies `tmHexVal w ≠ thueMorseHexConst`).
example :
    let w : ℕ → ℕ := fun n => 1 - thueMorseBit (3 + n)
    isInTMSubshift w ∧
      Irrational (tmHexVal w) ∧
      Int.fract ((16 : ℝ) ^ (0 : ℕ) * tmHexVal w) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) ∧
      Int.fract ((16 : ℝ) ^ (2 : ℕ) * tmHexVal w) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) ∧
      tmHexVal w ≠ thueMorseHexConst := by
  intro w
  have hw : isInTMSubshift w :=
    isInTMSubshift_comp (isInTMSubshift_shift isInTMSubshift_thueMorseBit 3)
  refine ⟨hw, irrational_tmHexVal_of_isInTMSubshift hw,
    tmHexVal_orbit_not_mem_Ioo hw 0, tmHexVal_orbit_not_mem_Ioo hw 2, ?_⟩
  intro heq
  rw [← tmHexVal_thueMorseBit] at heq
  have hw_eq := tmHexVal_injOn_tmSubshift hw isInTMSubshift_thueMorseBit heq
  have h0 : w 0 = thueMorseBit 0 := congrFun hw_eq 0
  have hdec : w 0 = 1 ∧ thueMorseBit 0 = 0 := by decide
  omega

-- 2. End-to-end instantiation of `irrational_critical_avoidance_pair_alternation_and_occupancy`,
-- `irrational_critical_avoidance_omega_limit_tmSubshift`, and
-- `irrational_critical_avoidance_parity_norm_split` on `thueMorseHexConst`, plus lacunary
-- `{0, F}` avoidance of `(1/16, 15/16)` at `n = 0, 1, 2, 3` alongside cofinal critical visits.
example :
    (∃ M₁ : ℕ,
      ((Finset.range 6).filter
        (fun i => Int.fract ((16 : ℝ) ^ (M₁ + i) * thueMorseHexConst) ≤
          thueMorseHexConst)).card = 3 ∧
      ((Finset.range 6).filter
        (fun i => 1 - thueMorseHexConst ≤
          Int.fract ((16 : ℝ) ^ (M₁ + i) * thueMorseHexConst))).card = 3) ∧
    (∃ n ≥ 4,
      |Int.fract ((16 : ℝ) ^ n * thueMorseHexConst) -
        tmHexVal (fun k => 1 - thueMorseBit (3 + k))| < 1 / 100) ∧
    (∃ r < 2,
      (∃ M₀ : ℕ, ∀ j ≥ M₀,
        realCircleNorm (17 * (16 : ℝ) ^ (r + 2 * j) * thueMorseHexConst) ≤
          17 * thueMorseHexConst - 1) ∧
      (∃ j ≥ 5,
        realCircleNorm (17 * (16 : ℝ) ^ ((1 - r) + 2 * j) * thueMorseHexConst) ∈
          Set.Icc (17 * (1 - 16 * thueMorseHexConst)) (17 * thueMorseHexConst / 16))) ∧
    Int.fract ((16 : ℝ) ^ (0 : ℕ) * lacunaryHexZeroFConst) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16) ∧
    Int.fract ((16 : ℝ) ^ (1 : ℕ) * lacunaryHexZeroFConst) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16) ∧
    Int.fract ((16 : ℝ) ^ (2 : ℕ) * lacunaryHexZeroFConst) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16) ∧
    Int.fract ((16 : ℝ) ^ (3 : ℕ) * lacunaryHexZeroFConst) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16) ∧
    (∃ n ≥ 10, Int.fract ((16 : ℝ) ^ n * lacunaryHexZeroFConst) ∈
      Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)) := by
  have havoid : ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Int.fract ((16 : ℝ) ^ n * thueMorseHexConst) ∉
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
    ⟨0, fun n _ => thueMorseHexConst_orbit_not_mem_Ioo n⟩
  refine ⟨?_, ?_, ?_,
    lacunaryHexZeroFConst_avoid_one_sixteenth_and_visit_thueMorse.1 0,
    lacunaryHexZeroFConst_avoid_one_sixteenth_and_visit_thueMorse.1 1,
    lacunaryHexZeroFConst_avoid_one_sixteenth_and_visit_thueMorse.1 2,
    lacunaryHexZeroFConst_avoid_one_sixteenth_and_visit_thueMorse.1 3,
    lacunaryHexZeroFConst_avoid_one_sixteenth_and_visit_thueMorse.2 10⟩
  · obtain ⟨M₁, _, _, hocc⟩ :=
      irrational_critical_avoidance_pair_alternation_and_occupancy
        thueMorseHexConst irrational_thueMorseHexConst havoid
    exact ⟨M₁, by simpa using hocc 3⟩
  · have hw : isInTMSubshift (fun k => 1 - thueMorseBit (3 + k)) :=
      isInTMSubshift_comp (isInTMSubshift_shift isInTMSubshift_thueMorseBit 3)
    exact (irrational_critical_avoidance_omega_limit_tmSubshift
      thueMorseHexConst irrational_thueMorseHexConst havoid).2 _ hw (1 / 100) (by norm_num) 4
  · obtain ⟨r, hr, hlo, hhi⟩ :=
      irrational_critical_avoidance_parity_norm_split
        thueMorseHexConst irrational_thueMorseHexConst havoid
    exact ⟨r, hr, hlo, hhi 5⟩

-- 3. One-sided asymmetric threshold instantiations (including `a = -1`, `a = 16 / 257`,
-- `b = 241 / 257`, `b = 2`) on `thueMorseHexConst`, `Real.pi`, and `bbpRecurrence (n + 1)`.
example :
    (∃ n ≥ 0, Int.fract ((16 : ℝ) ^ n * thueMorseHexConst) ∈
      Set.Ioo (-1 : ℝ) (1 - thueMorseHexConst)) ∧
    (∃ n ≥ 0, Int.fract ((16 : ℝ) ^ n * thueMorseHexConst) ∈
      Set.Ioo thueMorseHexConst (2 : ℝ)) ∧
    (∃ n ≥ 5, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
      Set.Ioo ((16 : ℝ) / 257) (1 - thueMorseHexConst)) ∧
    (∃ n ≥ 5, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
      Set.Ioo thueMorseHexConst ((241 : ℝ) / 257)) ∧
    (∃ n ≥ 5, bbpRecurrence (n + 1) ∈
      Set.Ioo ((16 : ℝ) / 257) (1 - thueMorseHexConst)) := by
  have h16_257 : (16 : ℝ) / 257 < thueMorseHexConst :=
    thueMorseHexConst_rational_brackets.2.2.1
  have h241_257 : 1 - thueMorseHexConst < (241 : ℝ) / 257 := by linarith
  refine ⟨irrational_cofinal_fract_mem_Ioo_left_thueMorse thueMorseHexConst
      irrational_thueMorseHexConst (-1) (by linarith) 0,
    irrational_cofinal_fract_mem_Ioo_right_thueMorse thueMorseHexConst
      irrational_thueMorseHexConst 2 (by linarith) 0,
    pi_orbit_and_bbpRecurrence_cofinal_asymmetric_thueMorse.1 (16 / 257) h16_257 5,
    pi_orbit_and_bbpRecurrence_cofinal_asymmetric_thueMorse.2.1 (241 / 257) h241_257 5,
    pi_orbit_and_bbpRecurrence_cofinal_asymmetric_thueMorse.2.2 (16 / 257) h16_257 5⟩

-- 4. Exact depth-`1` BBP prefix identity at `s = 0, 2` and supercritical instantiation at
-- `δ = 622701683 / 10 ^ 10` (strictly exceeding `thueMorseHexConst`, below `271 / 4352`) for
-- `irrational_avoid_supercritical_seventeen_norm_dichotomy`,
-- `bbp_supercritical_mem_Ioo_of_two_parity_ge_15_div_256`, and both branches of
-- `bbp_supercritical_mem_Ioo_of_parity_free_gap_or_upper_wall`.
example :
    thueMorseHexConst < (622701683 : ℝ) / 10 ^ 10 ∧
    (622701683 : ℝ) / 10 ^ 10 < 271 / 4352 ∧
    bbpPartialSumRat 1 + bbpPartialSumRat 0 = 17 * bbpPartialSumRat 0 + bbpCoeffRat 1 ∧
    bbpPartialSumRat 3 + bbpPartialSumRat 2 = 17 * bbpPartialSumRat 2 + bbpCoeffRat 3 ∧
    (∃ M₀ : ℕ, ∀ s ≥ M₀,
      realCircleNorm (17 * (16 : ℝ) ^ s * thueMorseHexConst) ≤
        17 * ((622701683 : ℝ) / 10 ^ 10) - 1 ∨
      realCircleNorm (17 * (16 : ℝ) ^ s * thueMorseHexConst) ∈
        Set.Icc (17 * (1 - 16 * ((622701683 : ℝ) / 10 ^ 10)))
          (17 * ((622701683 : ℝ) / 10 ^ 10) / 16)) := by
  have hdec := thueMorseHexConst_decimal_enclosure.2
  have hgt_tm : thueMorseHexConst < (622701683 : ℝ) / 10 ^ 10 := by linarith
  have hlt_sup : (622701683 : ℝ) / 10 ^ 10 < 271 / 4352 := by norm_num
  refine ⟨hgt_tm, hlt_sup, bbpPartialSumRat_succ_add_self 0, bbpPartialSumRat_succ_add_self 2, ?_⟩
  refine irrational_avoid_supercritical_seventeen_norm_dichotomy
    thueMorseHexConst irrational_thueMorseHexConst ((622701683 : ℝ) / 10 ^ 10) hlt_sup ⟨0, ?_⟩
  intro n _ hmem
  exact thueMorseHexConst_orbit_not_mem_Ioo n ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

example
    (hall : ∀ r < 2, ∀ J : ℕ, ∃ j ≥ J,
      (15 / 256 : ℚ) ≤
        ratCircleNorm (17 * bbpPartialSumRat (r + 2 * j) + bbpCoeffRat (r + 2 * j + 1)))
    (hgap : ∀ N₀ : ℕ, ∃ s ≥ N₀,
      ratCircleNorm (17 * bbpPartialSumRat s + bbpCoeffRat (s + 1)) ∈
        Set.Icc (15 / 256 : ℚ) (1 / 16))
    (hwall : ∀ N₀ : ℕ, ∃ s ≥ N₀,
      (271 / 4096 : ℚ) ≤
        ratCircleNorm (17 * bbpPartialSumRat s + bbpCoeffRat (s + 1))) :
    (∃ n ≥ 10, bbpRecurrence (n + 1) ∈
      Set.Ioo ((622701683 : ℝ) / 10 ^ 10) (1 - (622701683 : ℝ) / 10 ^ 10)) ∧
    (∃ n ≥ 10, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
      Set.Ioo ((622701683 : ℝ) / 10 ^ 10) (1 - (622701683 : ℝ) / 10 ^ 10)) ∧
    (∃ n ≥ 10, bbpRecurrence (n + 1) ∈
      Set.Ioo ((622701683 : ℝ) / 10 ^ 10) (1 - (622701683 : ℝ) / 10 ^ 10)) := by
  have hlt_sup : (622701683 : ℝ) / 10 ^ 10 < 271 / 4352 := by norm_num
  exact ⟨(bbp_supercritical_mem_Ioo_of_two_parity_ge_15_div_256 hall _ hlt_sup 10).2,
    (bbp_supercritical_mem_Ioo_of_parity_free_gap_or_upper_wall (Or.inl hgap) _ hlt_sup 10).1,
    (bbp_supercritical_mem_Ioo_of_parity_free_gap_or_upper_wall (Or.inr hwall) _ hlt_sup 10).2⟩

/--
info: 'PiDisjunctivity.isInTMSubshift_thueMorseBit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.isInTMSubshift_thueMorseBit

/--
info: 'PiDisjunctivity.tmHexVal_thueMorseBit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.tmHexVal_thueMorseBit

/--
info: 'PiDisjunctivity.isInTMSubshift_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.isInTMSubshift_shift

/--
info: 'PiDisjunctivity.isInTMSubshift_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.isInTMSubshift_comp

/--
info: 'PiDisjunctivity.irrational_tmHexVal_of_isInTMSubshift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_tmHexVal_of_isInTMSubshift

/--
info: 'PiDisjunctivity.tmHexVal_orbit_not_mem_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.tmHexVal_orbit_not_mem_Ioo

/--
info: 'PiDisjunctivity.tmHexVal_injOn_tmSubshift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.tmHexVal_injOn_tmSubshift

/--
info: 'PiDisjunctivity.irrational_critical_avoidance_pair_alternation_and_occupancy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_critical_avoidance_pair_alternation_and_occupancy

/--
info: 'PiDisjunctivity.lacunaryHexZeroFConst_avoid_one_sixteenth_and_visit_thueMorse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.lacunaryHexZeroFConst_avoid_one_sixteenth_and_visit_thueMorse

/--
info: 'PiDisjunctivity.irrational_critical_avoidance_omega_limit_tmSubshift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_critical_avoidance_omega_limit_tmSubshift

/--
info: 'PiDisjunctivity.irrational_cofinal_fract_mem_Ioo_left_thueMorse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_cofinal_fract_mem_Ioo_left_thueMorse

/--
info: 'PiDisjunctivity.irrational_cofinal_fract_mem_Ioo_right_thueMorse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_cofinal_fract_mem_Ioo_right_thueMorse

/--
info: 'PiDisjunctivity.pi_orbit_and_bbpRecurrence_cofinal_asymmetric_thueMorse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.pi_orbit_and_bbpRecurrence_cofinal_asymmetric_thueMorse

/--
info: 'PiDisjunctivity.bbpPartialSumRat_succ_add_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbpPartialSumRat_succ_add_self

/--
info: 'PiDisjunctivity.irrational_avoid_supercritical_seventeen_norm_dichotomy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_avoid_supercritical_seventeen_norm_dichotomy

/--
info: 'PiDisjunctivity.irrational_critical_avoidance_parity_norm_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_critical_avoidance_parity_norm_split

/--
info: 'PiDisjunctivity.bbp_supercritical_mem_Ioo_of_two_parity_ge_15_div_256' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbp_supercritical_mem_Ioo_of_two_parity_ge_15_div_256

/--
info: 'PiDisjunctivity.bbp_supercritical_mem_Ioo_of_parity_free_gap_or_upper_wall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.bbp_supercritical_mem_Ioo_of_parity_free_gap_or_upper_wall

end ThueMorseSubshiftAudit

section ThueMorseEndpointAudit

open PiDisjunctivity

-- Full-type signature and definitional `rfl` audit for `@[expose] SmoothPartBoundAt`,
-- plus full-type `@` signature audits for all 4 public theorems in `ThueMorseEndpoint`.
example : ℕ → ℝ → ℝ → Prop := @PiDisjunctivity.SmoothPartBoundAt

example (b : ℕ) (ε x : ℝ) :
    SmoothPartBoundAt b ε x =
      (∃ Q : ℕ, 1 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ n : ℕ, b ^ n ∣ q → ∀ p : ℤ,
        (b : ℝ) ^ n * (q : ℝ) ^ (-(2 + ε)) < |x - (p : ℝ) / (q : ℝ)|) := rfl

example : ∀ (x : ℝ), Irrational x → SmoothPartBoundAt 16 (1 / 150) x → ∀ (N : ℕ),
    ∃ n ≥ N,
      Int.fract ((16 : ℝ) ^ n * x) ∈
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  @PiDisjunctivity.irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt

example : SmoothPartBoundAt 16 (1 / 150) Real.pi → ∀ (N : ℕ),
    ∃ n ≥ N,
      Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  @PiDisjunctivity.pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt

example : ∀ {w : ℕ → ℕ}, isInTMSubshift w →
    ¬ SmoothPartBoundAt 16 (1 / 150) (tmHexVal w) :=
  @PiDisjunctivity.not_smoothPartBoundAt_tmHexVal

example : ¬ SmoothPartBoundAt 16 (1 / 150) thueMorseHexConst :=
  @PiDisjunctivity.not_smoothPartBoundAt_thueMorseHexConst

-- Concrete boundary instantiations: `Real.pi` at `N = 0` and `N = 10` (retaining explicit
-- `SmoothPartBoundAt 16 (1 / 150) Real.pi`), negative real `-x` (no `0 ≤ x` premise),
-- and unconditional exclusion of `thueMorseHexConst` and shifted-complement `Ω_TM` words.
example (hpi : SmoothPartBoundAt 16 (1 / 150) Real.pi) :
    (∃ n ≥ 0, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
      Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)) ∧
    (∃ n ≥ 10, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
      Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)) :=
  ⟨pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt hpi 0,
    pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt hpi 10⟩

example (x : ℝ) (hx : Irrational x) (hneg : SmoothPartBoundAt 16 (1 / 150) (-x)) :
    ∃ n ≥ 5, Int.fract ((16 : ℝ) ^ n * (-x)) ∈
      Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt
    (-x) hx.neg hneg 5

example :
    ¬ SmoothPartBoundAt 16 (1 / 150) thueMorseHexConst ∧
    ¬ SmoothPartBoundAt 16 (1 / 150) (tmHexVal (fun n => 1 - thueMorseBit (3 + n))) :=
  ⟨not_smoothPartBoundAt_thueMorseHexConst,
    not_smoothPartBoundAt_tmHexVal
      (isInTMSubshift_comp (isInTMSubshift_shift isInTMSubshift_thueMorseBit 3))⟩

/--
info: 'PiDisjunctivity.irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt

/--
info: 'PiDisjunctivity.pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt

/--
info: 'PiDisjunctivity.not_smoothPartBoundAt_tmHexVal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.not_smoothPartBoundAt_tmHexVal

/--
info: 'PiDisjunctivity.not_smoothPartBoundAt_thueMorseHexConst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.not_smoothPartBoundAt_thueMorseHexConst

end ThueMorseEndpointAudit

section DyadicFermatEndpointAudit

open PiDisjunctivity

-- Full-type signature and definitional `rfl` audits for `@[expose] DyadicFermatPlusBoundAt`
-- and `@[expose] thueMorseTwoThreeConst`, plus full-type `@` signature audits for all 12 public
-- theorems in `DyadicFermatEndpoint`.
example : ℕ → ℝ → ℝ → Prop := @PiDisjunctivity.DyadicFermatPlusBoundAt

example (b : ℕ) (ε x : ℝ) :
    DyadicFermatPlusBoundAt b ε x =
      (∃ Q : ℕ, 1 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ a m : ℕ, 1 ≤ m → q = b ^ a * (b ^ m + 1) → ∀ p : ℤ,
        (b : ℝ) ^ a * (q : ℝ) ^ (-(2 + ε)) < |x - (p : ℝ) / (q : ℝ)|) := rfl

noncomputable example : ℝ := @PiDisjunctivity.thueMorseTwoThreeConst

example : thueMorseTwoThreeConst = (2 : ℝ) / 15 + thueMorseHexConst / 15 := rfl

example : ∀ {b : ℕ} {ε x : ℝ}, SmoothPartBoundAt b ε x → DyadicFermatPlusBoundAt b ε x :=
  @PiDisjunctivity.DyadicFermatPlusBoundAt.of_smoothPartBoundAt

example : ∀ (x : ℝ), Irrational x → DyadicFermatPlusBoundAt 16 (1 / 150) x → ∀ (N : ℕ),
    ∃ n ≥ N,
      Int.fract ((16 : ℝ) ^ n * x) ∈
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  @PiDisjunctivity.irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_dyadicFermatPlusBoundAt

example : DyadicFermatPlusBoundAt 16 (1 / 150) Real.pi → ∀ (N : ℕ),
    ∃ n ≥ N,
      Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  @PiDisjunctivity.pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_dyadicFermatPlusBoundAt

example : ∀ {w : ℕ → ℕ}, isInTMSubshift w →
    ¬ DyadicFermatPlusBoundAt 16 (1 / 150) (tmHexVal w) :=
  @PiDisjunctivity.not_dyadicFermatPlusBoundAt_tmHexVal

example : ¬ DyadicFermatPlusBoundAt 16 (1 / 150) thueMorseHexConst :=
  @PiDisjunctivity.not_dyadicFermatPlusBoundAt_thueMorseHexConst

example : Irrational thueMorseTwoThreeConst :=
  @PiDisjunctivity.irrational_thueMorseTwoThreeConst

example : ∀ (n : ℕ), baseDigit 16 thueMorseTwoThreeConst n = 2 + thueMorseBit n :=
  @PiDisjunctivity.baseDigit_sixteen_thueMorseTwoThreeConst

example : ¬ IsDisjunctive 16 thueMorseTwoThreeConst :=
  @PiDisjunctivity.not_isDisjunctive_sixteen_thueMorseTwoThreeConst

example : ∀ {ε : ℝ}, 0 ≤ ε → DyadicFermatPlusBoundAt 16 ε thueMorseTwoThreeConst :=
  @PiDisjunctivity.dyadicFermatPlusBoundAt_thueMorseTwoThreeConst_of_nonneg

example : DyadicFermatPlusBoundAt 16 (1 / 150) thueMorseTwoThreeConst :=
  @PiDisjunctivity.dyadicFermatPlusBoundAt_thueMorseTwoThreeConst

example : ¬ SmoothPartBoundAt 16 (1 / 150) thueMorseTwoThreeConst :=
  @PiDisjunctivity.not_smoothPartBoundAt_thueMorseTwoThreeConst

example : ∃ x : ℝ,
    Irrational x ∧
    DyadicFermatPlusBoundAt 16 (1 / 150) x ∧
    ¬ SmoothPartBoundAt 16 (1 / 150) x ∧
    ∀ N : ℕ, ∃ n ≥ N,
      Int.fract ((16 : ℝ) ^ n * x) ∈
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  @PiDisjunctivity.exists_irrational_dyadicFermatPlusBoundAt_not_smoothPartBoundAt

-- Concrete boundary instantiations: conditional `Real.pi` visits at `N = 0` and `N = 10`
-- (retaining explicit `DyadicFermatPlusBoundAt 16 (1 / 150) Real.pi`), concrete `{2, 3}` digit
-- evaluations at `n = 0, 1, 2, 3`, and unconditional cofinal visits of `thueMorseTwoThreeConst`.
example (hpi : DyadicFermatPlusBoundAt 16 (1 / 150) Real.pi) :
    (∃ n ≥ 0, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
      Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)) ∧
    (∃ n ≥ 10, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
      Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)) :=
  ⟨pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_dyadicFermatPlusBoundAt hpi 0,
    pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_dyadicFermatPlusBoundAt hpi 10⟩

example :
    baseDigit 16 thueMorseTwoThreeConst 0 = 2 ∧
    baseDigit 16 thueMorseTwoThreeConst 1 = 3 ∧
    baseDigit 16 thueMorseTwoThreeConst 2 = 3 ∧
    baseDigit 16 thueMorseTwoThreeConst 3 = 2 := by
  simp [baseDigit_sixteen_thueMorseTwoThreeConst,
    show thueMorseBit 0 = 0 by decide,
    show thueMorseBit 1 = 1 by decide,
    show thueMorseBit 2 = 1 by decide,
    show thueMorseBit 3 = 0 by decide]

example :
    ∃ n ≥ 10,
      Int.fract ((16 : ℝ) ^ n * thueMorseTwoThreeConst) ∈
        Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_dyadicFermatPlusBoundAt
    thueMorseTwoThreeConst irrational_thueMorseTwoThreeConst
    dyadicFermatPlusBoundAt_thueMorseTwoThreeConst 10

/--
info: 'PiDisjunctivity.DyadicFermatPlusBoundAt.of_smoothPartBoundAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.DyadicFermatPlusBoundAt.of_smoothPartBoundAt

/--
info: 'PiDisjunctivity.irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_dyadicFermatPlusBoundAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_dyadicFermatPlusBoundAt

/--
info: 'PiDisjunctivity.pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_dyadicFermatPlusBoundAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_dyadicFermatPlusBoundAt

/--
info: 'PiDisjunctivity.not_dyadicFermatPlusBoundAt_tmHexVal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.not_dyadicFermatPlusBoundAt_tmHexVal

/--
info: 'PiDisjunctivity.not_dyadicFermatPlusBoundAt_thueMorseHexConst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.not_dyadicFermatPlusBoundAt_thueMorseHexConst

/--
info: 'PiDisjunctivity.irrational_thueMorseTwoThreeConst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_thueMorseTwoThreeConst

/--
info: 'PiDisjunctivity.baseDigit_sixteen_thueMorseTwoThreeConst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.baseDigit_sixteen_thueMorseTwoThreeConst

/--
info: 'PiDisjunctivity.not_isDisjunctive_sixteen_thueMorseTwoThreeConst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.not_isDisjunctive_sixteen_thueMorseTwoThreeConst

/--
info: 'PiDisjunctivity.dyadicFermatPlusBoundAt_thueMorseTwoThreeConst_of_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.dyadicFermatPlusBoundAt_thueMorseTwoThreeConst_of_nonneg

/--
info: 'PiDisjunctivity.dyadicFermatPlusBoundAt_thueMorseTwoThreeConst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.dyadicFermatPlusBoundAt_thueMorseTwoThreeConst

/--
info: 'PiDisjunctivity.not_smoothPartBoundAt_thueMorseTwoThreeConst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.not_smoothPartBoundAt_thueMorseTwoThreeConst

/--
info: 'PiDisjunctivity.exists_irrational_dyadicFermatPlusBoundAt_not_smoothPartBoundAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.exists_irrational_dyadicFermatPlusBoundAt_not_smoothPartBoundAt

end DyadicFermatEndpointAudit

section SupercriticalReductionAudit

open PiDisjunctivity
open MeasureTheory
open scoped ENNReal NNReal

-- Full-type `@` signature and definitional `rfl` audits for all 7 `@[expose]` definitions in
-- `PiDisjunctivity/BBP/SupercriticalReduction.lean`.
example : (ℕ → ℕ) → ℕ → ℕ := @PiDisjunctivity.supercritMu

example (w : ℕ → ℕ) (i : ℕ) :
    supercritMu w i = (if i % 2 = 0 then w (i / 2) else 1 - w (i / 2)) := rfl

example : ℕ → ℕ := @PiDisjunctivity.supercritSeedWord

example : supercritSeedWord 0 = 0 ∧ supercritSeedWord 1 = 1 ∧ supercritSeedWord 2 = 1 ∧
    supercritSeedWord 3 = 0 ∧ supercritSeedWord 4 = 1 ∧ supercritSeedWord 5 = 0 ∧
    supercritSeedWord 6 = 1 ∧ supercritSeedWord 7 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example (n : ℕ) : supercritSeedWord (n + 7) = 0 := rfl

example : ℕ → ℕ → ℕ := @PiDisjunctivity.supercritDeltaWord

example (j i : ℕ) :
    supercritDeltaWord j i =
      (if i < 7 * 2 ^ (j - 1) then (supercritMu^[j - 1] supercritSeedWord) i else 0) := rfl

noncomputable example : ℕ → ℝ := @PiDisjunctivity.supercritDelta

example (j : ℕ) : supercritDelta j = tmHexVal (supercritDeltaWord j) := rfl

example : ℕ → ℕ → ℕ := @PiDisjunctivity.supercritBlockDigit

example (j b : ℕ) :
    supercritBlockDigit j b =
      ∑ i ∈ Finset.range (2 ^ j),
        15 * (supercritMu^[j] (fun _ => b)) i * 16 ^ (2 ^ j - 1 - i) := rfl

example : ℕ → Set ℝ := @PiDisjunctivity.supercritCantorSet

example (j : ℕ) :
    supercritCantorSet j =
      { y : ℝ | ∃ d : ℕ → ℕ,
          (∀ t : ℕ, d t = supercritBlockDigit j 0 ∨ d t = supercritBlockDigit j 1) ∧
          y = ∑' t : ℕ, (d t : ℝ) / ((16 : ℝ) ^ (2 ^ j)) ^ (t + 1) } := rfl

example : (j : ℕ) → ℕ → Fin (2 ^ j) → Fin 16 := @PiDisjunctivity.supercritMuHexBlock

example (j b : ℕ) (r : Fin (2 ^ j)) :
    (supercritMuHexBlock j b r).val =
      (15 * (supercritMu^[j] (fun _ => b)) r.val) % 16 := rfl

-- Full-type `@` signature checks for all 21 public theorems in `SupercriticalReduction`.
example : supercritDelta 1 = 16715535 / 268435456 :=
  @PiDisjunctivity.supercritDelta_one

example : supercritDelta 2 = 280439906304255 / 4503599627370496 :=
  @PiDisjunctivity.supercritDelta_two

example : supercritBlockDigit 1 0 = 15 ∧ supercritBlockDigit 1 1 = 240 :=
  @PiDisjunctivity.supercritBlockDigit_one

example : supercritBlockDigit 2 0 = 4080 ∧ supercritBlockDigit 2 1 = 61455 :=
  @PiDisjunctivity.supercritBlockDigit_two

example : ∀ (j : ℕ),
    supercritBlockDigit j 0 + supercritBlockDigit j 1 = 16 ^ (2 ^ j) - 1 :=
  @PiDisjunctivity.supercritBlockDigit_add_symm

example : ∀ (j : ℕ), 1 ≤ j →
    14 / (16 : ℝ) ^ (6 * 2 ^ (j - 1) + 1) ≤ supercritDelta j - thueMorseHexConst :=
  @PiDisjunctivity.supercritDelta_sub_thueMorse_ge

example : ∀ (j : ℕ), 1 ≤ j →
    14 / (16 : ℝ) ^ (6 * 2 ^ (j - 1) + 1) ≤ supercritDelta j - supercritDelta (j + 1) :=
  @PiDisjunctivity.supercritDelta_sub_succ_ge

example : ∀ (j : ℕ), 1 ≤ j →
    thueMorseHexConst < supercritDelta (j + 1) ∧
      supercritDelta (j + 1) < supercritDelta j ∧
      supercritDelta j ≤ supercritDelta 1 ∧
      supercritDelta 1 < 271 / 4352 ∧
      (271 : ℝ) / 4352 < 1 / 16 :=
  @PiDisjunctivity.supercritDelta_strict_chain

example : ∀ {j₁ j₂ : ℕ}, 1 ≤ j₁ → j₁ ≤ j₂ →
    supercritDelta j₂ ≤ supercritDelta j₁ :=
  @PiDisjunctivity.supercritDelta_antitone

example : Filter.Tendsto supercritDelta Filter.atTop (nhds thueMorseHexConst) :=
  @PiDisjunctivity.tendsto_supercritDelta_thueMorse

example : ∀ (j : ℕ), 1 ≤ j → ∀ (x : ℝ), Irrational x →
    ∀ (δ : ℝ), δ < supercritDelta j → ∀ (N₀ : ℕ),
    (∀ n ≥ N₀, Int.fract ((16 : ℝ) ^ n * x) ∉ Set.Ioo δ (1 - δ)) →
    ∃ M ≥ N₀, ∀ N ≥ M, N ≡ M [MOD 2 ^ j] →
      Int.fract ((16 : ℝ) ^ N * x) ∈ supercritCantorSet j :=
  @PiDisjunctivity.irrational_avoid_supercritDelta_mem_cantorSet

example : ∀ (j : ℕ), 1 ≤ j → ∀ (x : ℝ), 0 ≤ x → Irrational x →
    ∀ (δ : ℝ), δ < supercritDelta j → ∀ (N₀ : ℕ),
    (∀ n ≥ N₀, Int.fract ((16 : ℝ) ^ n * x) ∉ Set.Ioo δ (1 - δ)) →
    ∃ M ≥ N₀,
      (∀ N ≥ M, N ≡ M [MOD 2 ^ j] →
        Int.fract ((16 : ℝ) ^ N * x) ∈ supercritCantorSet j) ∧
      (∀ t : ℕ,
        (fun r : Fin (2 ^ j) =>
          (⟨baseDigit 16 x (M + t * 2 ^ j + r.val),
            baseDigit_lt 16 (by decide) x _⟩ : Fin 16)) = supercritMuHexBlock j 0 ∨
        (fun r : Fin (2 ^ j) =>
          (⟨baseDigit 16 x (M + t * 2 ^ j + r.val),
            baseDigit_lt 16 (by decide) x _⟩ : Fin 16)) = supercritMuHexBlock j 1) :=
  @PiDisjunctivity.irrational_avoid_supercritDelta_two_block_values

example : ∀ (j : ℕ),
    μH[(1 : ℝ) / (4 * (2 : ℝ) ^ j)] (supercritCantorSet j) ≤ 1 :=
  @PiDisjunctivity.hausdorffMeasure_supercritCantorSet_le_one

example : ∀ (j : ℕ),
    dimH (supercritCantorSet j) ≤ ENNReal.ofReal (1 / (4 * (2 : ℝ) ^ j)) :=
  @PiDisjunctivity.dimH_supercritCantorSet_le

example : Filter.Tendsto (fun j : ℕ => dimH (supercritCantorSet j)) Filter.atTop (nhds 0) :=
  @PiDisjunctivity.tendsto_dimH_supercritCantorSet_zero

example : ∀ (j : ℕ), 1 ≤ j → ∀ {y : ℝ}, y ∈ supercritCantorSet (j + 1) → ∀ (n : ℕ),
    Int.fract ((16 : ℝ) ^ n * y) ∉ Set.Ioo (supercritDelta j) (1 - supercritDelta j) :=
  @PiDisjunctivity.mem_cantorSet_succ_orbit_not_mem_Ioo_supercritDelta

example : ∀ (x : ℝ) {δ : ℝ}, 0 < δ → δ ≤ 1 / 16 → ∀ (m : ℕ),
    Int.fract ((2 : ℝ) ^ m * x) ∈
      Set.Ioo (4 * δ) (1 / 2 - δ / 2) ∪ Set.Ioo (1 / 2 + δ / 2) (1 - 4 * δ) →
    Int.fract ((16 : ℝ) ^ (m / 4) * x) ∈ Set.Ioo δ (1 - δ) ∨
      Int.fract ((16 : ℝ) ^ (m / 4 + 1) * x) ∈ Set.Ioo δ (1 - δ) :=
  @PiDisjunctivity.mem_Ioo_of_binary_annular_hit

example : ∀ (x : ℝ) {δ : ℝ}, 0 < δ → δ ≤ 1 / 16 →
    (∀ M : ℕ, ∃ m ≥ M,
      Int.fract ((2 : ℝ) ^ m * x) ∈
        Set.Ioo (4 * δ) (1 / 2 - δ / 2) ∪ Set.Ioo (1 / 2 + δ / 2) (1 - 4 * δ)) →
    ∀ N : ℕ, ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * x) ∈ Set.Ioo δ (1 - δ) :=
  @PiDisjunctivity.cofinal_mem_Ioo_of_binary_annular_hits

example : ∀ (x : ℝ),
    (∀ M : ℕ, ∃ m ≥ M,
      Int.fract ((2 : ℝ) ^ m * x) ∈
        Set.Ioo (1 / 4 : ℝ) (15 / 32) ∪ Set.Ioo (17 / 32 : ℝ) (3 / 4)) →
    ∀ N : ℕ, ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * x) ∈ Set.Ioo (1 / 16 : ℝ) (15 / 16) :=
  @PiDisjunctivity.cofinal_mem_Ioo_one_sixteenth_of_binary_annular

example : ∀ (j : ℕ), 1 ≤ j →
    (∀ M : ℕ, ∃ N ≥ M, N ≡ M [MOD 2 ^ j] ∧
      Int.fract ((16 : ℝ) ^ N * Real.pi) ∉ supercritCantorSet j) →
    ∀ (δ : ℝ), δ < supercritDelta j → ∀ (N₀ : ℕ),
    ∃ n ≥ N₀, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo δ (1 - δ) :=
  @PiDisjunctivity.pi_orbit_cofinal_mem_Ioo_supercritDelta_of_not_mem_cantorSet

example :
    (∀ M : ℕ, ∃ m ≥ M,
      Int.fract ((2 : ℝ) ^ m * Real.pi) ∈
        Set.Ioo (1 / 4 : ℝ) (15 / 32) ∪ Set.Ioo (17 / 32 : ℝ) (3 / 4)) →
    ∀ N : ℕ, ∃ n ≥ N, Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo (1 / 16 : ℝ) (15 / 16) :=
  @PiDisjunctivity.pi_orbit_cofinal_mem_Ioo_one_sixteenth_of_binary_annular

-- Concrete end-to-end instantiations:
-- 1. Depth-3 alignment of `thueMorseHexConst` onto `supercritCantorSet 3`, Hausdorff dimension
--    upper bound `dimH (supercritCantorSet 3) ≤ 1 / 32`, permanent avoidance converse for the
--    explicit Cantor point `y = ∑' t, 4080 / 65536^(t + 1) ∈ supercritCantorSet 2` at `j = 1`,
--    and discriminating `m ≡ 3 (mod 4)` (`m = 7`) binary annular hit `x = 5 / 2048` whose first
--    candidate shift `m / 4 = 1` misses `(1/16, 15/16)` (`5 / 128 < 1 / 16`) while its second
--    shift `m / 4 + 1 = 2` enters `(1/16, 15/16)` (`5 / 8 ∈ (1/16, 15/16)`).
example :
    (∃ M ≥ 0, ∀ N ≥ M, N ≡ M [MOD 8] →
      Int.fract ((16 : ℝ) ^ N * thueMorseHexConst) ∈ supercritCantorSet 3) ∧
    dimH (supercritCantorSet 3) ≤ ENNReal.ofReal (1 / 32) ∧
    Int.fract ((16 : ℝ) ^ (5 : ℕ) *
      (∑' t : ℕ, (4080 : ℝ) / ((16 : ℝ) ^ (2 ^ 2)) ^ (t + 1))) ∉
        Set.Ioo (supercritDelta 1) (1 - supercritDelta 1) ∧
    (Int.fract ((16 : ℝ) ^ (7 / 4 : ℕ) * (5 / 2048 : ℝ)) ∉
        Set.Ioo (1 / 16 : ℝ) (15 / 16) ∧
      Int.fract ((16 : ℝ) ^ (7 / 4 + 1 : ℕ) * (5 / 2048 : ℝ)) ∈
        Set.Ioo (1 / 16 : ℝ) (15 / 16)) := by
  have havoid_tm : ∀ n ≥ 0,
      Int.fract ((16 : ℝ) ^ n * thueMorseHexConst) ∉
        Set.Ioo (supercritDelta 4) (1 - supercritDelta 4) := by
    intro n _ hmem
    have htm_lt4 : thueMorseHexConst < supercritDelta 4 :=
      (supercritDelta_strict_chain 3 (by decide)).1
    exact thueMorseHexConst_orbit_not_mem_Ioo n ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have h4_lt_3 : supercritDelta 4 < supercritDelta 3 :=
    (supercritDelta_strict_chain 3 (by decide)).2.1
  have hy_mem : (∑' t : ℕ, (4080 : ℝ) / ((16 : ℝ) ^ (2 ^ 2)) ^ (t + 1)) ∈
      supercritCantorSet 2 :=
    ⟨fun _ => 4080, fun _ => Or.inl supercritBlockDigit_two.1.symm, rfl⟩
  have hdim3 : dimH (supercritCantorSet 3) ≤ ENNReal.ofReal (1 / 32) := by
    simpa [(by norm_num : (1 : ℝ) / (4 * (2 : ℝ) ^ 3) = 1 / 32)] using
      dimH_supercritCantorSet_le 3
  have hbin7 : Int.fract ((2 : ℝ) ^ (7 : ℕ) * (5 / 2048 : ℝ)) ∈
      Set.Ioo (4 * (1 / 16 : ℝ)) (1 / 2 - (1 / 16 : ℝ) / 2) ∪
        Set.Ioo (1 / 2 + (1 / 16 : ℝ) / 2) (1 - 4 * (1 / 16 : ℝ)) := by
    left
    have hfr : Int.fract ((2 : ℝ) ^ (7 : ℕ) * (5 / 2048 : ℝ)) = 5 / 16 := by
      rw [show (2 : ℝ) ^ (7 : ℕ) * (5 / 2048 : ℝ) = 5 / 16 by norm_num]
      exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    rw [hfr]
    norm_num
  have hnot_first : Int.fract ((16 : ℝ) ^ (7 / 4 : ℕ) * (5 / 2048 : ℝ)) ∉
      Set.Ioo (1 / 16 : ℝ) (15 / 16) := by
    have hfr1 : Int.fract ((16 : ℝ) ^ (7 / 4 : ℕ) * (5 / 2048 : ℝ)) = 5 / 128 := by
      rw [show (7 / 4 : ℕ) = 1 by decide,
        show (16 : ℝ) ^ (1 : ℕ) * (5 / 2048 : ℝ) = 5 / 128 by norm_num]
      exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    rw [hfr1]
    intro hmem
    linarith [hmem.1]
  refine ⟨irrational_avoid_supercritDelta_mem_cantorSet 3 (by decide)
      thueMorseHexConst irrational_thueMorseHexConst (supercritDelta 4) h4_lt_3 0 havoid_tm,
    hdim3,
    mem_cantorSet_succ_orbit_not_mem_Ioo_supercritDelta 1 (by decide) hy_mem 5,
    ⟨hnot_first, ?_⟩⟩
  have h15 : (15 / 16 : ℝ) = 1 - 1 / 16 := by norm_num
  have hdisj := mem_Ioo_of_binary_annular_hit (5 / 2048 : ℝ) (by norm_num : (0 : ℝ) < 1 / 16)
    le_rfl 7 hbin7
  rw [← h15] at hdisj
  exact hdisj.resolve_left hnot_first

/--
info: 'PiDisjunctivity.supercritDelta_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.supercritDelta_one

/--
info: 'PiDisjunctivity.supercritDelta_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.supercritDelta_two

/--
info: 'PiDisjunctivity.supercritBlockDigit_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.supercritBlockDigit_one

/--
info: 'PiDisjunctivity.supercritBlockDigit_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.supercritBlockDigit_two

/--
info: 'PiDisjunctivity.supercritBlockDigit_add_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.supercritBlockDigit_add_symm

/--
info: 'PiDisjunctivity.supercritDelta_sub_thueMorse_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.supercritDelta_sub_thueMorse_ge

/--
info: 'PiDisjunctivity.supercritDelta_sub_succ_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.supercritDelta_sub_succ_ge

/--
info: 'PiDisjunctivity.supercritDelta_strict_chain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.supercritDelta_strict_chain

/--
info: 'PiDisjunctivity.supercritDelta_antitone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.supercritDelta_antitone

/--
info: 'PiDisjunctivity.tendsto_supercritDelta_thueMorse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.tendsto_supercritDelta_thueMorse

/--
info: 'PiDisjunctivity.irrational_avoid_supercritDelta_mem_cantorSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_avoid_supercritDelta_mem_cantorSet

/--
info: 'PiDisjunctivity.irrational_avoid_supercritDelta_two_block_values' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_avoid_supercritDelta_two_block_values

/--
info: 'PiDisjunctivity.hausdorffMeasure_supercritCantorSet_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.hausdorffMeasure_supercritCantorSet_le_one

/--
info: 'PiDisjunctivity.dimH_supercritCantorSet_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.dimH_supercritCantorSet_le

/--
info: 'PiDisjunctivity.tendsto_dimH_supercritCantorSet_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.tendsto_dimH_supercritCantorSet_zero

/--
info: 'PiDisjunctivity.mem_cantorSet_succ_orbit_not_mem_Ioo_supercritDelta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.mem_cantorSet_succ_orbit_not_mem_Ioo_supercritDelta

/--
info: 'PiDisjunctivity.mem_Ioo_of_binary_annular_hit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.mem_Ioo_of_binary_annular_hit

/--
info: 'PiDisjunctivity.cofinal_mem_Ioo_of_binary_annular_hits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.cofinal_mem_Ioo_of_binary_annular_hits

/--
info: 'PiDisjunctivity.cofinal_mem_Ioo_one_sixteenth_of_binary_annular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.cofinal_mem_Ioo_one_sixteenth_of_binary_annular

/--
info: 'PiDisjunctivity.pi_orbit_cofinal_mem_Ioo_supercritDelta_of_not_mem_cantorSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.pi_orbit_cofinal_mem_Ioo_supercritDelta_of_not_mem_cantorSet

/--
info: 'PiDisjunctivity.pi_orbit_cofinal_mem_Ioo_one_sixteenth_of_binary_annular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.pi_orbit_cofinal_mem_Ioo_one_sixteenth_of_binary_annular

end SupercriticalReductionAudit

section CriticalWaitingTimeAudit

open PiDisjunctivity

-- Full-type `@` signature and definitional `rfl` audit for `@[expose] SmoothPartBound`,
-- plus full-type `@` signature audits for all 10 public theorems in `CriticalWaitingTime`.
example : ℕ → ℝ → Prop := @PiDisjunctivity.SmoothPartBound

example (b : ℕ) (x : ℝ) :
    SmoothPartBound b x = (∀ ε : ℝ, 0 < ε → SmoothPartBoundAt b ε x) := rfl

example : ∀ (x : ℝ), Irrational x → SmoothPartBoundAt 16 (1 / 150) x →
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ n ≤ N ^ 2 ∧
        Int.fract ((16 : ℝ) ^ n * x) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  @PiDisjunctivity.quadratic_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt

example : ∀ (x : ℝ), Irrational x → SmoothPartBoundAt 16 (1 / 150) x →
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ n ≤ N ^ 3 ∧
        Int.fract ((16 : ℝ) ^ n * x) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  @PiDisjunctivity.cubic_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt

example : SmoothPartBoundAt 16 (1 / 150) Real.pi →
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ n ≤ N ^ 2 ∧
        Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  @PiDisjunctivity.pi_orbit_quadratic_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt

example : SmoothPartBoundAt 16 (1 / 150) Real.pi →
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ n ≤ N ^ 3 ∧
        Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  @PiDisjunctivity.pi_orbit_cubic_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt

example : ∀ (x : ℝ), Irrational x → SmoothPartBound 16 x →
    ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ n ≤ Nat.floor ((N : ℝ) ^ (1 + ε)) ∧
        Int.fract ((16 : ℝ) ^ n * x) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  @PiDisjunctivity.polynomial_waiting_floor_mem_Ioo_exact_thueMorse_of_smoothPartBound

example : ∀ (x : ℝ), Irrational x → SmoothPartBound 16 x →
    ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ (n : ℝ) ≤ (N : ℝ) ^ (1 + ε) ∧
        Int.fract ((16 : ℝ) ^ n * x) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  @PiDisjunctivity.polynomial_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBound

example : SmoothPartBound 16 Real.pi →
    ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ n ≤ Nat.floor ((N : ℝ) ^ (1 + ε)) ∧
        Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  @PiDisjunctivity.pi_orbit_polynomial_waiting_floor_mem_Ioo_exact_thueMorse_of_smoothPartBound

example : SmoothPartBound 16 Real.pi →
    ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ (n : ℝ) ≤ (N : ℝ) ^ (1 + ε) ∧
        Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  @PiDisjunctivity.pi_orbit_polynomial_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBound

example : ∀ {w : ℕ → ℕ}, isInTMSubshift w → ∀ (d : ℕ),
    ¬ ∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ n ≤ N ^ d ∧
        Int.fract ((16 : ℝ) ^ n * tmHexVal w) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  @PiDisjunctivity.tmHexVal_not_eventually_pow_waiting

example : ∀ {w : ℕ → ℕ}, isInTMSubshift w →
    ¬ SmoothPartBound 16 (tmHexVal w) :=
  @PiDisjunctivity.not_smoothPartBound_tmHexVal

-- Concrete boundary instantiations: conditional `Real.pi` at quadratic `[N, N ^ 2]`, cubic
-- `[N, N ^ 3]`, and exponent `1 + 1 / 10` (`ε = 1 / 10`); negative irrational `-x` (no `0 ≤ x`
-- premise); and unconditional exclusion of `thueMorseHexConst` at degree `d = 3`.
example (h150 : SmoothPartBoundAt 16 (1 / 150) Real.pi)
    (hall : SmoothPartBound 16 Real.pi) :
    (∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ n ≤ N ^ 2 ∧
        Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)) ∧
    (∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ n ≤ N ^ 3 ∧
        Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)) ∧
    (∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ (n : ℝ) ≤ (N : ℝ) ^ (1 + (1 / 10 : ℝ)) ∧
        Int.fract ((16 : ℝ) ^ n * Real.pi) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)) :=
  ⟨pi_orbit_quadratic_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt h150,
    pi_orbit_cubic_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt h150,
    pi_orbit_polynomial_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBound hall (by norm_num)⟩

example (x : ℝ) (hx : Irrational x) (hneg : SmoothPartBoundAt 16 (1 / 150) (-x)) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ n ≤ N ^ 3 ∧
        Int.fract ((16 : ℝ) ^ n * (-x)) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) :=
  cubic_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt (-x) hx.neg hneg

example :
    ¬ SmoothPartBound 16 thueMorseHexConst ∧
    ¬ ∀ᶠ N : ℕ in Filter.atTop,
      ∃ n : ℕ, N ≤ n ∧ n ≤ N ^ 3 ∧
        Int.fract ((16 : ℝ) ^ n * thueMorseHexConst) ∈
          Set.Ioo thueMorseHexConst (1 - thueMorseHexConst) := by
  rw [← tmHexVal_thueMorseBit]
  exact ⟨not_smoothPartBound_tmHexVal isInTMSubshift_thueMorseBit,
    tmHexVal_not_eventually_pow_waiting isInTMSubshift_thueMorseBit 3⟩

/--
info: 'PiDisjunctivity.quadratic_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.quadratic_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt

/--
info: 'PiDisjunctivity.cubic_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.cubic_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt

/--
info: 'PiDisjunctivity.pi_orbit_quadratic_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.pi_orbit_quadratic_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt

/--
info: 'PiDisjunctivity.pi_orbit_cubic_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.pi_orbit_cubic_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBoundAt

/--
info: 'PiDisjunctivity.polynomial_waiting_floor_mem_Ioo_exact_thueMorse_of_smoothPartBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.polynomial_waiting_floor_mem_Ioo_exact_thueMorse_of_smoothPartBound

/--
info: 'PiDisjunctivity.polynomial_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.polynomial_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBound

/--
info: 'PiDisjunctivity.pi_orbit_polynomial_waiting_floor_mem_Ioo_exact_thueMorse_of_smoothPartBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.pi_orbit_polynomial_waiting_floor_mem_Ioo_exact_thueMorse_of_smoothPartBound

/--
info: 'PiDisjunctivity.pi_orbit_polynomial_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.pi_orbit_polynomial_waiting_mem_Ioo_exact_thueMorse_of_smoothPartBound

/--
info: 'PiDisjunctivity.tmHexVal_not_eventually_pow_waiting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.tmHexVal_not_eventually_pow_waiting

/--
info: 'PiDisjunctivity.not_smoothPartBound_tmHexVal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.not_smoothPartBound_tmHexVal

end CriticalWaitingTimeAudit

/-! ## Adelic Product-Formula and Shift-Slack Conservation Audit -/

section AdelicShiftSlackAudit

open PiDisjunctivity

example : @ratOddDen = fun q : ℚ => ordCompl[2] q.den := rfl
example : @ratOddNum = fun q : ℚ => ordCompl[2] q.num.natAbs := rfl
example : @ratTwoVal = fun q : ℚ =>
    if q = 0 then 0 else (q.num.natAbs.factorization 2 : ℤ) - (q.den.factorization 2 : ℤ) := rfl
example : @ratTwoAdicAbs = fun q : ℚ =>
    if q = 0 then 0 else (2 : ℝ) ^ (-ratTwoVal q) := rfl
example : ratTwoVal 0 = 0 := rfl
example : ratTwoAdicAbs 0 = 0 := by simp [ratTwoAdicAbs]

example : ∀ (q : ℚ), 0 < ratOddDen q :=
  @PiDisjunctivity.ratOddDen_pos

example : ∀ (q : ℚ), Odd (ratOddDen q) :=
  @PiDisjunctivity.odd_ratOddDen

example : ∀ {q : ℚ}, q ≠ 0 → 0 < ratOddNum q :=
  @PiDisjunctivity.ratOddNum_pos

example : ∀ {q : ℚ}, q ≠ 0 → Odd (ratOddNum q) :=
  @PiDisjunctivity.odd_ratOddNum

example : ∀ {q : ℚ}, q ≠ 0 → 0 < ratTwoAdicAbs q :=
  @PiDisjunctivity.ratTwoAdicAbs_pos

example : ∀ {q : ℚ}, q ≠ 0 →
    |(q : ℝ)| * ratTwoAdicAbs q * ((ratOddDen q : ℝ) / (ratOddNum q : ℝ)) = 1 :=
  @PiDisjunctivity.rat_arch_twoAdic_odd_product_eq_one

example : ∀ {q : ℚ}, q ≠ 0 →
    1 / (|(q : ℝ)| * ratTwoAdicAbs q) ≤ (ratOddDen q : ℝ) :=
  @PiDisjunctivity.inv_arch_twoAdic_le_ratOddDen

example : ∀ (r₁ r₂ : ℚ),
    ratOddDen (r₂ - r₁) ∣ (ratOddDen r₁).lcm (ratOddDen r₂) :=
  @PiDisjunctivity.ratOddDen_sub_dvd_lcm

example : ∀ {r₁ r₂ : ℚ}, r₁ ≠ r₂ →
    1 / (|((r₂ - r₁ : ℚ) : ℝ)| * ratTwoAdicAbs (r₂ - r₁)) ≤
      ((ratOddDen r₁).lcm (ratOddDen r₂) : ℝ) :=
  @PiDisjunctivity.ratOddDen_lcm_ge_inv_arch_twoAdic

example : ∀ {r₁ r₂ : ℚ}, r₁ ≠ r₂ →
    1 / (|((r₂ - r₁ : ℚ) : ℝ)| * ratTwoAdicAbs (r₂ - r₁)) ≤
      (ratOddDen r₁ : ℝ) * (ratOddDen r₂ : ℝ) :=
  @PiDisjunctivity.ratOddDen_mul_ge_inv_arch_twoAdic

example : ∀ (ξ : ℝ) {r₁ r₂ : ℚ}, r₁ ≠ r₂ →
    0 < |ξ - (r₁ : ℝ)| → 0 < |ξ - (r₂ : ℝ)| →
    8 * min |ξ - (r₁ : ℝ)| |ξ - (r₂ : ℝ)| / ratTwoAdicAbs (r₂ - r₁) ≤
      16 * |ξ - (r₁ : ℝ)| * |ξ - (r₂ : ℝ)| /
        ((|ξ - (r₁ : ℝ)| + |ξ - (r₂ : ℝ)|) * ratTwoAdicAbs (r₂ - r₁)) ∧
    16 * |ξ - (r₁ : ℝ)| * |ξ - (r₂ : ℝ)| /
        ((|ξ - (r₁ : ℝ)| + |ξ - (r₂ : ℝ)|) * ratTwoAdicAbs (r₂ - r₁)) ≤
      (4 * (ratOddDen r₁ : ℝ) * |ξ - (r₁ : ℝ)|) *
        (4 * (ratOddDen r₂ : ℝ) * |ξ - (r₂ : ℝ)|) :=
  @PiDisjunctivity.adelic_shift_slack_conservation

example : ∀ (ξ : ℝ) {r₁ r₂ : ℚ}, r₁ ≠ r₂ →
    0 < |ξ - (r₁ : ℝ)| → 0 < |ξ - (r₂ : ℝ)| →
    ratTwoAdicAbs (r₂ - r₁) ≤ 8 * min |ξ - (r₁ : ℝ)| |ξ - (r₂ : ℝ)| →
    1 ≤ max (4 * (ratOddDen r₁ : ℝ) * |ξ - (r₁ : ℝ)|)
            (4 * (ratOddDen r₂ : ℝ) * |ξ - (r₂ : ℝ)|) :=
  @PiDisjunctivity.max_adelic_shift_slack_ge_one

example : ∀ (ξ : ℝ) {r₁ r₂ : ℚ}, r₁ ≠ r₂ →
    0 < |ξ - (r₁ : ℝ)| → 0 < |ξ - (r₂ : ℝ)| →
    ratTwoAdicAbs (r₂ - r₁) ≤ 8 * min |ξ - (r₁ : ℝ)| |ξ - (r₂ : ℝ)| →
    ∀ (b m : ℕ), 1 ≤ b →
    ¬ (4 * (ratOddDen r₁ : ℝ) * |ξ - (r₁ : ℝ)| * (b : ℝ) ^ m < 1) ∨
      ¬ (4 * (ratOddDen r₂ : ℝ) * |ξ - (r₂ : ℝ)| * (b : ℝ) ^ m < 1) :=
  @PiDisjunctivity.exists_neighbor_no_strict_shift

example : ∀ (ξ : ℝ) {r₁ r₂ : ℚ}, r₁ ≠ r₂ → ratOddDen r₁ ∣ ratOddDen r₂ →
    4 * |ξ - (r₂ : ℝ)| /
      ((|ξ - (r₁ : ℝ)| + |ξ - (r₂ : ℝ)|) * ratTwoAdicAbs (r₂ - r₁)) ≤
    4 * (ratOddDen r₂ : ℝ) * |ξ - (r₂ : ℝ)| :=
  @PiDisjunctivity.nested_adelic_shift_slack_ge

example : ∀ (ξ : ℝ) {r₁ r₂ : ℚ}, r₁ ≠ r₂ → ratOddDen r₁ = 1 → ratOddDen r₂ = 1 →
    1 / (|ξ - (r₁ : ℝ)| + |ξ - (r₂ : ℝ)|) ≤ ratTwoAdicAbs (r₂ - r₁) :=
  @PiDisjunctivity.pure_dyadic_ratTwoAdicAbs_ge

example : ∀ {r₁ r₂ : ℚ}, r₁ ≠ r₂ →
    8 * min |Real.pi - (r₁ : ℝ)| |Real.pi - (r₂ : ℝ)| / ratTwoAdicAbs (r₂ - r₁) ≤
      16 * |Real.pi - (r₁ : ℝ)| * |Real.pi - (r₂ : ℝ)| /
        ((|Real.pi - (r₁ : ℝ)| + |Real.pi - (r₂ : ℝ)|) * ratTwoAdicAbs (r₂ - r₁)) ∧
    16 * |Real.pi - (r₁ : ℝ)| * |Real.pi - (r₂ : ℝ)| /
        ((|Real.pi - (r₁ : ℝ)| + |Real.pi - (r₂ : ℝ)|) * ratTwoAdicAbs (r₂ - r₁)) ≤
      (4 * (ratOddDen r₁ : ℝ) * |Real.pi - (r₁ : ℝ)|) *
        (4 * (ratOddDen r₂ : ℝ) * |Real.pi - (r₂ : ℝ)|) :=
  @PiDisjunctivity.pi_adelic_shift_slack_conservation

example : ∀ {r₁ r₂ : ℚ}, r₁ ≠ r₂ →
    ratTwoAdicAbs (r₂ - r₁) ≤ 8 * min |Real.pi - (r₁ : ℝ)| |Real.pi - (r₂ : ℝ)| →
    ∀ (b m : ℕ), 1 ≤ b →
    ¬ (4 * (ratOddDen r₁ : ℝ) * |Real.pi - (r₁ : ℝ)| * (b : ℝ) ^ m < 1) ∨
      ¬ (4 * (ratOddDen r₂ : ℝ) * |Real.pi - (r₂ : ℝ)| * (b : ℝ) ^ m < 1) :=
  @PiDisjunctivity.pi_exists_neighbor_no_strict_shift

-- Concrete instantiation on 22/7 and 355/113 against Real.pi
example :
    |(355 / 113 - 22 / 7 : ℝ)| * ratTwoAdicAbs (355 / 113 - 22 / 7) *
      ((ratOddDen (355 / 113 - 22 / 7) : ℝ) / (ratOddNum (355 / 113 - 22 / 7) : ℝ)) = 1 := by
  simpa using rat_arch_twoAdic_odd_product_eq_one (q := (355 / 113 - 22 / 7 : ℚ)) (by norm_num)

example :
    8 * min |Real.pi - ((22 / 7 : ℚ) : ℝ)| |Real.pi - ((355 / 113 : ℚ) : ℝ)| /
        ratTwoAdicAbs (355 / 113 - 22 / 7) ≤
      (4 * (ratOddDen (22 / 7) : ℝ) * |Real.pi - ((22 / 7 : ℚ) : ℝ)|) *
        (4 * (ratOddDen (355 / 113) : ℝ) * |Real.pi - ((355 / 113 : ℚ) : ℝ)|) := by
  have h := pi_adelic_shift_slack_conservation (r₁ := 22 / 7) (r₂ := 355 / 113) (by norm_num)
  exact h.1.trans h.2

/--
info: 'PiDisjunctivity.ratOddDen_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.ratOddDen_pos

/--
info: 'PiDisjunctivity.odd_ratOddDen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.odd_ratOddDen

/--
info: 'PiDisjunctivity.ratOddNum_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.ratOddNum_pos

/--
info: 'PiDisjunctivity.odd_ratOddNum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.odd_ratOddNum

/--
info: 'PiDisjunctivity.ratTwoAdicAbs_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.ratTwoAdicAbs_pos

/--
info: 'PiDisjunctivity.rat_arch_twoAdic_odd_product_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.rat_arch_twoAdic_odd_product_eq_one

/--
info: 'PiDisjunctivity.inv_arch_twoAdic_le_ratOddDen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.inv_arch_twoAdic_le_ratOddDen

/--
info: 'PiDisjunctivity.ratOddDen_sub_dvd_lcm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.ratOddDen_sub_dvd_lcm

/--
info: 'PiDisjunctivity.ratOddDen_lcm_ge_inv_arch_twoAdic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.ratOddDen_lcm_ge_inv_arch_twoAdic

/--
info: 'PiDisjunctivity.ratOddDen_mul_ge_inv_arch_twoAdic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.ratOddDen_mul_ge_inv_arch_twoAdic

/--
info: 'PiDisjunctivity.adelic_shift_slack_conservation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.adelic_shift_slack_conservation

/--
info: 'PiDisjunctivity.max_adelic_shift_slack_ge_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.max_adelic_shift_slack_ge_one

/--
info: 'PiDisjunctivity.exists_neighbor_no_strict_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.exists_neighbor_no_strict_shift

/--
info: 'PiDisjunctivity.nested_adelic_shift_slack_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.nested_adelic_shift_slack_ge

/--
info: 'PiDisjunctivity.pure_dyadic_ratTwoAdicAbs_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.pure_dyadic_ratTwoAdicAbs_ge

/--
info: 'PiDisjunctivity.pi_adelic_shift_slack_conservation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.pi_adelic_shift_slack_conservation

/--
info: 'PiDisjunctivity.pi_exists_neighbor_no_strict_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.pi_exists_neighbor_no_strict_shift

end AdelicShiftSlackAudit

/-! ## Binary annular 5-bit short-run subshift and `{15, 17}` quadratic-distance audit -/

section BinaryAnnularSubshiftAudit

open PiDisjunctivity

-- Definitional checks on all 7 public definitions (including boundary and zero branches)
example : binaryAnnularBand =
    Set.Ioo (1 / 4 : ℝ) (15 / 32) ∪ Set.Ioo (17 / 32 : ℝ) (3 / 4) := rfl
example : isShortInteriorRun5 ⟨0, by decide⟩ = false := rfl
example : isShortInteriorRun5 ⟨8, by decide⟩ = true := rfl
example : isShortInteriorRun5 ⟨15, by decide⟩ = false := rfl
example : isShortInteriorRun5 ⟨17, by decide⟩ = true := rfl
example (x : ℝ) (k : ℕ) :
    binOrbitBit x k = ⌊2 * Int.fract ((2 : ℝ) ^ k * x)⌋.toNat := rfl
example (x : ℝ) (m : ℕ) :
    binWindow5 x m =
      16 * binOrbitBit x m + 8 * binOrbitBit x (m + 1) + 4 * binOrbitBit x (m + 2) +
        2 * binOrbitBit x (m + 3) + binOrbitBit x (m + 4) := rfl
example (u : ℝ) : distInt u = min (Int.fract u) (1 - Int.fract u) := rfl
example : distInt (0 : ℝ) = 0 := by simp [distInt]
example (u : ℝ) : hexEndBit u = (if u < 1 / 16 then 0 else 1) := rfl
example : hexEndBit (0 : ℝ) = 0 := by norm_num [hexEndBit]
example : hexEndBit (1 / 16 : ℝ) = 1 := by norm_num [hexEndBit]
example (u : ℝ) : hexEndSigned u = u - hexEndBit u := rfl

-- Full explicit `@` signature checks on all 22 public theorems
example :
    (Finset.univ.filter (fun w : Fin 32 => isShortInteriorRun5 w = true)).card = 14 :=
  @PiDisjunctivity.card_shortInteriorRun5

example :
    (Finset.univ.filter (fun w : Fin 32 => isShortInteriorRun5 w = false)).card = 18 :=
  @PiDisjunctivity.card_allowedAnnular5

example : ∀ (w : Fin 32),
    isShortInteriorRun5 w = true ↔
      (w.1 / 8 % 2 ≠ w.1 / 16 % 2 ∧
        (w.1 / 4 % 2 = w.1 / 16 % 2 ∨
          w.1 / 2 % 2 = w.1 / 16 % 2 ∨
          w.1 % 2 = w.1 / 16 % 2)) :=
  @PiDisjunctivity.isShortInteriorRun5_iff_interiorRunLtFour

example : ∀ {u : ℝ}, 0 ≤ u → u < 1 → ⌊32 * u⌋.toNat < 32 :=
  @PiDisjunctivity.floor_thirtyTwo_mul_toNat_lt

example : ∀ {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1),
    (∀ k : ℤ, u ≠ (k : ℝ) / 32) →
    (u ∈ binaryAnnularBand ↔
      isShortInteriorRun5 ⟨⌊32 * u⌋.toNat, floor_thirtyTwo_mul_toNat_lt hu0 hu1⟩ = true) :=
  @PiDisjunctivity.mem_binaryAnnularBand_iff_isShortInteriorRun5

example : ∀ (x : ℝ) (k : ℕ), binOrbitBit x k < 2 :=
  @PiDisjunctivity.binOrbitBit_lt_two

example : ∀ (x : ℝ) (m : ℕ), binWindow5 x m < 32 :=
  @PiDisjunctivity.binWindow5_lt

example : ∀ (x : ℝ) (m : ℕ),
    ⌊32 * Int.fract ((2 : ℝ) ^ m * x)⌋.toNat = binWindow5 x m :=
  @PiDisjunctivity.floor_thirtyTwo_fract_eq_binWindow5

example : ∀ {x : ℝ}, Irrational x → ∀ (m : ℕ) (k : ℤ),
    Int.fract ((2 : ℝ) ^ m * x) ≠ (k : ℝ) / 32 :=
  @PiDisjunctivity.irrational_fract_two_pow_ne_div_thirtyTwo

example : ∀ {x : ℝ}, Irrational x → ∀ (m : ℕ),
    (Int.fract ((2 : ℝ) ^ m * x) ∈ binaryAnnularBand ↔
      isShortInteriorRun5 ⟨binWindow5 x m, binWindow5_lt x m⟩ = true) :=
  @PiDisjunctivity.irrational_mem_binaryAnnularBand_iff_binWindow5

example : ∀ (x : ℝ) (N₀ : ℕ),
    (∀ n ≥ N₀, Int.fract ((16 : ℝ) ^ n * x) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16)) →
    ∀ m ≥ 4 * N₀, Int.fract ((2 : ℝ) ^ m * x) ∉ binaryAnnularBand :=
  @PiDisjunctivity.avoid_one_sixteenth_imp_avoid_binaryAnnularBand

example :
    (∀ m : ℕ, Int.fract ((2 : ℝ) ^ m * (2 / 17 : ℝ)) ∉ binaryAnnularBand) ∧
      (∀ n : ℕ, Int.fract ((16 : ℝ) ^ n * (2 / 17 : ℝ)) ∈
        Set.Ioo (1 / 16 : ℝ) (15 / 16)) :=
  @PiDisjunctivity.two_div_seventeen_avoids_binaryAnnularBand_and_hits_hex

example :
    (∀ m : ℕ, Int.fract ((2 : ℝ) ^ m * (1 / 33 : ℝ)) ∉ binaryAnnularBand) ∧
      (∀ q : ℕ, Int.fract ((16 : ℝ) ^ (5 * q + 1) * (1 / 33 : ℝ)) ∈
        Set.Ioo (1 / 16 : ℝ) (15 / 16)) :=
  @PiDisjunctivity.one_div_thirtyThree_avoids_binaryAnnularBand_and_hits_hex

example : ∀ (u : ℝ), 0 ≤ distInt u :=
  @PiDisjunctivity.distInt_nonneg

example : ∀ (u : ℝ), distInt u ≤ 1 / 2 :=
  @PiDisjunctivity.distInt_le_half

example : ∀ (u : ℝ) (z : ℤ), distInt (u + (z : ℝ)) = distInt u :=
  @PiDisjunctivity.distInt_add_intCast

example : ∀ (m : ℕ) (u : ℝ),
    distInt ((m : ℝ) * Int.fract u) = distInt ((m : ℝ) * u) :=
  @PiDisjunctivity.distInt_nat_mul_fract

example : ∀ (x : ℝ) (n : ℕ),
    (Int.fract ((16 : ℝ) ^ n * x) < 1 / 16 ∨ 15 / 16 < Int.fract ((16 : ℝ) ^ n * x)) →
    (Int.fract ((16 : ℝ) ^ (n + 1) * x) < 1 / 16 ∨
      15 / 16 < Int.fract ((16 : ℝ) ^ (n + 1) * x)) →
    289 * (distInt (15 * (16 : ℝ) ^ n * x)) ^ 2 +
        225 * (distInt (17 * (16 : ℝ) ^ n * x)) ^ 2 =
      4 * (hexEndBit (Int.fract ((16 : ℝ) ^ (n + 1) * x)) -
            hexEndBit (Int.fract ((16 : ℝ) ^ n * x))) ^ 2 +
        510 * ((hexEndSigned (Int.fract ((16 : ℝ) ^ (n + 1) * x))) ^ 2 -
            (hexEndSigned (Int.fract ((16 : ℝ) ^ n * x))) ^ 2) :=
  @PiDisjunctivity.joint_15_17_distInt_sq_step

example : ∀ {x : ℝ}, Irrational x → ∀ (N₀ N : ℕ),
    (∀ n ∈ Finset.Icc N₀ (N₀ + N),
      Int.fract ((16 : ℝ) ^ n * x) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16)) →
    ∑ n ∈ Finset.Ico N₀ (N₀ + N),
        (289 * (distInt (15 * (16 : ℝ) ^ n * x)) ^ 2 +
          225 * (distInt (17 * (16 : ℝ) ^ n * x)) ^ 2) <
      4 * (N : ℝ) + 255 / 128 :=
  @PiDisjunctivity.irrational_joint_15_17_distInt_sq_sum_lt

example : ∀ {x : ℝ}, Irrational x → ∀ (N₀ N : ℕ),
    4 * (N : ℝ) + 255 / 128 ≤
      ∑ n ∈ Finset.Ico N₀ (N₀ + N),
        (289 * (distInt (15 * (16 : ℝ) ^ n * x)) ^ 2 +
          225 * (distInt (17 * (16 : ℝ) ^ n * x)) ^ 2) →
    ∃ n ∈ Finset.Icc N₀ (N₀ + N),
      Int.fract ((16 : ℝ) ^ n * x) ∈ Set.Ioo (1 / 16 : ℝ) (15 / 16) :=
  @PiDisjunctivity.irrational_exists_mem_Ioo_one_sixteenth_of_joint_15_17_sum_ge

example : ∀ {x : ℝ}, Irrational x →
    (∀ M : ℕ, ∃ N₀ ≥ M, ∃ N : ℕ,
      4 * (N : ℝ) + 255 / 128 ≤
        ∑ n ∈ Finset.Ico N₀ (N₀ + N),
          (289 * (distInt (15 * (16 : ℝ) ^ n * x)) ^ 2 +
            225 * (distInt (17 * (16 : ℝ) ^ n * x)) ^ 2)) →
    ∀ M : ℕ, ∃ n ≥ M,
      Int.fract ((16 : ℝ) ^ n * x) ∈ Set.Ioo (1 / 16 : ℝ) (15 / 16) :=
  @PiDisjunctivity.irrational_cofinal_mem_Ioo_one_sixteenth_of_joint_15_17

example :
    (∀ M : ℕ, ∃ N₀ ≥ M, ∃ N : ℕ,
      4 * (N : ℝ) + 255 / 128 ≤
        ∑ n ∈ Finset.Ico N₀ (N₀ + N),
          (289 * (distInt (15 * (16 : ℝ) ^ n * Real.pi)) ^ 2 +
            225 * (distInt (17 * (16 : ℝ) ^ n * Real.pi)) ^ 2)) →
    ∀ M : ℕ, ∃ n ≥ M,
      Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo (1 / 16 : ℝ) (15 / 16) :=
  @PiDisjunctivity.pi_cofinal_mem_Ioo_one_sixteenth_of_joint_15_17

-- Individual guarded `#print axioms` checks on all 22 public theorems
/--
info: 'PiDisjunctivity.card_shortInteriorRun5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.card_shortInteriorRun5

/--
info: 'PiDisjunctivity.card_allowedAnnular5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.card_allowedAnnular5

/-- info: 'PiDisjunctivity.isShortInteriorRun5_iff_interiorRunLtFour' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.isShortInteriorRun5_iff_interiorRunLtFour

/--
info: 'PiDisjunctivity.floor_thirtyTwo_mul_toNat_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.floor_thirtyTwo_mul_toNat_lt

/--
info: 'PiDisjunctivity.mem_binaryAnnularBand_iff_isShortInteriorRun5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.mem_binaryAnnularBand_iff_isShortInteriorRun5

/--
info: 'PiDisjunctivity.binOrbitBit_lt_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.binOrbitBit_lt_two

/--
info: 'PiDisjunctivity.binWindow5_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.binWindow5_lt

/--
info: 'PiDisjunctivity.floor_thirtyTwo_fract_eq_binWindow5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.floor_thirtyTwo_fract_eq_binWindow5

/--
info: 'PiDisjunctivity.irrational_fract_two_pow_ne_div_thirtyTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_fract_two_pow_ne_div_thirtyTwo

/--
info: 'PiDisjunctivity.irrational_mem_binaryAnnularBand_iff_binWindow5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_mem_binaryAnnularBand_iff_binWindow5

/--
info: 'PiDisjunctivity.avoid_one_sixteenth_imp_avoid_binaryAnnularBand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.avoid_one_sixteenth_imp_avoid_binaryAnnularBand

/--
info: 'PiDisjunctivity.two_div_seventeen_avoids_binaryAnnularBand_and_hits_hex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.two_div_seventeen_avoids_binaryAnnularBand_and_hits_hex

/--
info: 'PiDisjunctivity.one_div_thirtyThree_avoids_binaryAnnularBand_and_hits_hex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.one_div_thirtyThree_avoids_binaryAnnularBand_and_hits_hex

/--
info: 'PiDisjunctivity.distInt_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.distInt_nonneg

/--
info: 'PiDisjunctivity.distInt_le_half' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.distInt_le_half

/--
info: 'PiDisjunctivity.distInt_add_intCast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.distInt_add_intCast

/--
info: 'PiDisjunctivity.distInt_nat_mul_fract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.distInt_nat_mul_fract

/--
info: 'PiDisjunctivity.joint_15_17_distInt_sq_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.joint_15_17_distInt_sq_step

/--
info: 'PiDisjunctivity.irrational_joint_15_17_distInt_sq_sum_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_joint_15_17_distInt_sq_sum_lt

/--
info: 'PiDisjunctivity.irrational_exists_mem_Ioo_one_sixteenth_of_joint_15_17_sum_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_exists_mem_Ioo_one_sixteenth_of_joint_15_17_sum_ge

/--
info: 'PiDisjunctivity.irrational_cofinal_mem_Ioo_one_sixteenth_of_joint_15_17' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_cofinal_mem_Ioo_one_sixteenth_of_joint_15_17

/--
info: 'PiDisjunctivity.pi_cofinal_mem_Ioo_one_sixteenth_of_joint_15_17' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.pi_cofinal_mem_Ioo_one_sixteenth_of_joint_15_17

end BinaryAnnularSubshiftAudit

/-! ## Cantor linear-form Borel–Cantelli barrier and Machin/Størmer/Gauss audit -/

section CantorLinearFormBarrierAudit

open PiDisjunctivity

-- Definitional checks on all 3 public definitions (including concrete evaluations)
example (a b c : ℤ) :
    maxCoeffHeight a b c = max (max a.natAbs b.natAbs) c.natAbs := rfl
example : maxCoeffHeight (-5) 3 (-12) = 12 := rfl
example : maxCoeffHeight 0 0 0 = 0 := rfl
example (b M : ℕ) :
    cantorRadixDim b M = Real.log (M : ℝ) / Real.log (b : ℝ) := rfl
example (δ : ℝ) :
    machinPerturb δ = 16 * Real.arctan (1 / 5 + δ) - 4 * Real.arctan (1 / 239) := rfl

-- Full explicit `@`-signature checks on all 24 public theorems
example : ∀ {a : ℤ} (b c : ℤ), a ≠ 0 → 0 < maxCoeffHeight a b c :=
  @PiDisjunctivity.maxCoeffHeight_pos_of_ne_zero

example : ∀ (a b : ℤ) (ξ β : ℝ),
    ‖(b : ℂ) * (β : ℂ) + (a : ℂ) * (ξ : ℂ) * Complex.I‖ =
      √(((b : ℝ) * β) ^ 2 + ((a : ℝ) * ξ) ^ 2) :=
  @PiDisjunctivity.complex_orthogonality_norm

example : ∀ {a b : ℤ} {ξ β : ℝ},
    (a ≠ 0 ∨ b ≠ 0) → 0 ≤ ξ → 0 ≤ β →
    min ξ β ≤ ‖(b : ℂ) * (β : ℂ) + (a : ℂ) * (ξ : ℂ) * Complex.I‖ :=
  @PiDisjunctivity.complex_orthogonality_ge_min

example : ∀ {a b : ℤ} {ξ : ℝ},
    (a ≠ 0 ∨ b ≠ 0) → Real.log 2 ≤ ξ →
    Real.log 2 ≤ ‖(b : ℂ) * (Real.log 2 : ℂ) + (a : ℂ) * (ξ : ℂ) * Complex.I‖ :=
  @PiDisjunctivity.complex_orthogonality_log_two_ge

example : ∀ {a b : ℤ},
    (a ≠ 0 ∨ b ≠ 0) →
    Real.log 2 ≤
      ‖(b : ℂ) * (Real.log 2 : ℂ) + (a : ℂ) * (Real.pi : ℂ) * Complex.I‖ :=
  @PiDisjunctivity.pi_complex_orthogonality_log_two_ge

example :
    ((5 : ℂ) + Complex.I) ^ 4 * ((239 : ℂ) - Complex.I) =
      ((2 : ℂ) ^ 2 * 13 ^ 4) * (1 + Complex.I) :=
  @PiDisjunctivity.machin_gaussian_factorization

example :
    ((8 : ℂ) + Complex.I) ^ 6 * ((57 : ℂ) + Complex.I) ^ 2 * ((239 : ℂ) + Complex.I) =
      ((2 : ℂ) * 5 ^ 6 * 13 ^ 6) * (1 + Complex.I) :=
  @PiDisjunctivity.stormer_gaussian_factorization

example :
    ((18 : ℂ) + Complex.I) ^ 12 * ((57 : ℂ) + Complex.I) ^ 8 *
        ((239 : ℂ) - Complex.I) ^ 5 =
      ((2 : ℂ) ^ 6 * 5 ^ 24 * 13 ^ 20) * (1 + Complex.I) :=
  @PiDisjunctivity.gauss_gaussian_factorization

example :
    6 * Real.arctan (1 / 8) + 2 * Real.arctan (1 / 57) + Real.arctan (1 / 239) =
      Real.pi / 4 :=
  @PiDisjunctivity.stormer_arctan_eq_pi_div_four

example :
    12 * Real.arctan (1 / 18) + 8 * Real.arctan (1 / 57) - 5 * Real.arctan (1 / 239) =
      Real.pi / 4 :=
  @PiDisjunctivity.gauss_arctan_eq_pi_div_four

example : machinPerturb 0 = Real.pi :=
  @PiDisjunctivity.machinPerturb_zero

example : ∀ (δ : ℝ),
    HasDerivAt machinPerturb (16 / (1 + (1 / 5 + δ) ^ 2)) δ :=
  @PiDisjunctivity.hasDerivAt_machinPerturb

example : HasDerivAt machinPerturb (200 / 13 : ℝ) 0 :=
  @PiDisjunctivity.hasDerivAt_machinPerturb_zero

example : StrictMono machinPerturb :=
  @PiDisjunctivity.strictMono_machinPerturb

example : ∀ {δ₀ : ℝ}, 0 ≤ δ₀ →
    Set.Icc (machinPerturb (-δ₀)) (machinPerturb δ₀) ⊆
      machinPerturb '' Set.Icc (-δ₀) δ₀ :=
  @PiDisjunctivity.machinPerturb_surjOn_Icc

example : ∀ {b M : ℕ}, 2 ≤ M → M < b →
    0 < cantorRadixDim b M ∧ cantorRadixDim b M < 1 :=
  @PiDisjunctivity.cantorRadixDim_pos_and_lt_one

example : cantorRadixDim 16 2 = 1 / 4 :=
  @PiDisjunctivity.cantorRadixDim_sixteen_two

example : 2 / cantorRadixDim 16 2 = 8 :=
  @PiDisjunctivity.sharpThreshold_sixteen_two

example : 2 / cantorRadixDim 16 15 ∈ Set.Ioo (43 / 21 : ℝ) (256 / 125) :=
  @PiDisjunctivity.sharpThreshold_sixteen_fifteen_mem_Ioo

example : ∀ {a c : ℤ} {u L b' ξ : ℝ},
    a ≠ 0 → 0 ≤ L → L ≤ 1 / |(a : ℝ)| →
    ξ ∈ Set.Icc u (u + L) →
    |(a : ℝ) * ξ + b' + (c : ℝ)| ≤ 1 →
    c ∈ Finset.Icc (⌊-(a : ℝ) * u - b'⌋ - 2) (⌊-(a : ℝ) * u - b'⌋ + 2) :=
  @PiDisjunctivity.resonant_c_mem_Icc_of_cylinder

example : ∀ {μ : MeasureTheory.Measure ℝ} {C₀ s : ℝ},
    0 < s →
    (∀ x y : ℝ, x ≤ y → μ (Set.Icc x y) ≤ ENNReal.ofReal (C₀ * (y - x) ^ s)) →
    ∀ x : ℝ, μ {x} = 0 :=
  @PiDisjunctivity.measure_singleton_eq_zero_of_ahlfors_upper

example : ∀ (μ : MeasureTheory.Measure ℝ) (K : Set ℝ) {b M : ℕ},
    2 ≤ M → M < b → ∀ {C₀ : ℝ}, 0 < C₀ → ∀ (β : ℝ) {κ : ℝ},
    2 / cantorRadixDim b M < κ →
    (∀ k : ℕ, ∃ S : Finset ℝ,
      S.card ≤ M ^ k ∧ K ⊆ ⋃ u ∈ S, Set.Icc u (u + ((b : ℝ) ^ k)⁻¹)) →
    (∀ x y : ℝ, x ≤ y →
      μ (Set.Icc x y) ≤ ENNReal.ofReal (C₀ * (y - x) ^ cantorRadixDim b M)) →
    ∀ᵐ ξ ∂μ, ξ ∈ K → ∃ c_ξ > 0, ∀ a b_coeff c : ℤ, a ≠ 0 →
      c_ξ * (maxCoeffHeight a b_coeff c : ℝ) ^ (-κ) ≤
        |(a : ℝ) * ξ + (b_coeff : ℝ) * β + (c : ℝ)| :=
  @PiDisjunctivity.ae_cantor_linear_form_lower_bound

example : ∀ (μ : MeasureTheory.Measure ℝ) (K : Set ℝ) {C₀ : ℝ},
    0 < C₀ → ∀ {κ : ℝ}, (256 / 125 : ℝ) ≤ κ →
    (∀ k : ℕ, ∃ S : Finset ℝ,
      S.card ≤ 15 ^ k ∧ K ⊆ ⋃ u ∈ S, Set.Icc u (u + ((16 : ℝ) ^ k)⁻¹)) →
    (∀ x y : ℝ, x ≤ y →
      μ (Set.Icc x y) ≤ ENNReal.ofReal (C₀ * (y - x) ^ cantorRadixDim 16 15)) →
    ∀ᵐ ξ ∂μ, ξ ∈ K → ∃ c_ξ > 0, ∀ a b_coeff c : ℤ, a ≠ 0 →
      c_ξ * (maxCoeffHeight a b_coeff c : ℝ) ^ (-κ) ≤
        |(a : ℝ) * ξ + (b_coeff : ℝ) * Real.log 2 + (c : ℝ)| :=
  @PiDisjunctivity.ae_missing_hex_cantor_log_two_linear_form_lower_bound

example : ∀ (μ : MeasureTheory.Measure ℝ) (K : Set ℝ) {C₀ : ℝ},
    0 < C₀ → ∀ {κ : ℝ}, (8 : ℝ) < κ →
    (∀ k : ℕ, ∃ S : Finset ℝ,
      S.card ≤ 2 ^ k ∧ K ⊆ ⋃ u ∈ S, Set.Icc u (u + ((16 : ℝ) ^ k)⁻¹)) →
    (∀ x y : ℝ, x ≤ y →
      μ (Set.Icc x y) ≤ ENNReal.ofReal (C₀ * (y - x) ^ cantorRadixDim 16 2)) →
    ∀ᵐ ξ ∂μ, ξ ∈ K → ∃ c_ξ > 0, ∀ a b_coeff c : ℤ, a ≠ 0 →
      c_ξ * (maxCoeffHeight a b_coeff c : ℝ) ^ (-κ) ≤
        |(a : ℝ) * ξ + (b_coeff : ℝ) * Real.log 2 + (c : ℝ)| :=
  @PiDisjunctivity.ae_zerof_hex_cantor_log_two_linear_form_lower_bound

-- Individual guarded `#print axioms` checks on all 24 public theorems
/--
info: 'PiDisjunctivity.maxCoeffHeight_pos_of_ne_zero' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.maxCoeffHeight_pos_of_ne_zero

/--
info: 'PiDisjunctivity.complex_orthogonality_norm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.complex_orthogonality_norm

/--
info: 'PiDisjunctivity.complex_orthogonality_ge_min' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.complex_orthogonality_ge_min

/--
info: 'PiDisjunctivity.complex_orthogonality_log_two_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.complex_orthogonality_log_two_ge

/--
info: 'PiDisjunctivity.pi_complex_orthogonality_log_two_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.pi_complex_orthogonality_log_two_ge

/--
info: 'PiDisjunctivity.machin_gaussian_factorization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.machin_gaussian_factorization

/--
info: 'PiDisjunctivity.stormer_gaussian_factorization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.stormer_gaussian_factorization

/--
info: 'PiDisjunctivity.gauss_gaussian_factorization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.gauss_gaussian_factorization

/--
info: 'PiDisjunctivity.stormer_arctan_eq_pi_div_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.stormer_arctan_eq_pi_div_four

/--
info: 'PiDisjunctivity.gauss_arctan_eq_pi_div_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.gauss_arctan_eq_pi_div_four

/--
info: 'PiDisjunctivity.machinPerturb_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.machinPerturb_zero

/--
info: 'PiDisjunctivity.hasDerivAt_machinPerturb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.hasDerivAt_machinPerturb

/--
info: 'PiDisjunctivity.hasDerivAt_machinPerturb_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.hasDerivAt_machinPerturb_zero

/--
info: 'PiDisjunctivity.strictMono_machinPerturb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.strictMono_machinPerturb

/--
info: 'PiDisjunctivity.machinPerturb_surjOn_Icc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.machinPerturb_surjOn_Icc

/--
info: 'PiDisjunctivity.cantorRadixDim_pos_and_lt_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.cantorRadixDim_pos_and_lt_one

/--
info: 'PiDisjunctivity.cantorRadixDim_sixteen_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.cantorRadixDim_sixteen_two

/--
info: 'PiDisjunctivity.sharpThreshold_sixteen_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.sharpThreshold_sixteen_two

/--
info: 'PiDisjunctivity.sharpThreshold_sixteen_fifteen_mem_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.sharpThreshold_sixteen_fifteen_mem_Ioo

/--
info: 'PiDisjunctivity.resonant_c_mem_Icc_of_cylinder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.resonant_c_mem_Icc_of_cylinder

/--
info: 'PiDisjunctivity.measure_singleton_eq_zero_of_ahlfors_upper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.measure_singleton_eq_zero_of_ahlfors_upper

/--
info: 'PiDisjunctivity.ae_cantor_linear_form_lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.ae_cantor_linear_form_lower_bound

/--
info: 'PiDisjunctivity.ae_missing_hex_cantor_log_two_linear_form_lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.ae_missing_hex_cantor_log_two_linear_form_lower_bound

/--
info: 'PiDisjunctivity.ae_zerof_hex_cantor_log_two_linear_form_lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.ae_zerof_hex_cantor_log_two_linear_form_lower_bound

end CantorLinearFormBarrierAudit

/-! ## Universal Farkas Coboundary Ceilings, Pisot Annular SFT, and `{1, 17}` `0.9514` Threshold -/

section FarkasCoboundaryThresholdAudit

open PiDisjunctivity

-- Definitional exposure checks (`rfl`) for all 6 `@[expose]` definitions.
example (u v : Fin 16) :
    annularTrans4 u v =
      ((v.1 / 2 == u.1 % 8) &&
        !isShortInteriorRun5 ⟨2 * u.1 + v.1 % 2, by omega⟩) := rfl

example (u : Fin 16) :
    isRecurrentAnnular4 u =
      (u.1 == 0 || u.1 == 1 || u.1 == 3 || u.1 == 7 ||
        u.1 == 8 || u.1 == 12 || u.1 == 14 || u.1 == 15) := rfl

example (t : ℝ) :
    annularPisotQuartic t = t ^ 4 - t ^ 3 - 1 := rfl

example (H : Finset ℕ) (a b : ℕ → ℝ) (x : ℝ) :
    trigCosSinSum H a b x =
      ∑ h ∈ H,
        (a h * Real.cos (2 * Real.pi * (h : ℝ) * x) +
          b h * Real.sin (2 * Real.pi * (h : ℝ) * x)) := rfl

example (H : Finset ℕ) (a b : ℕ → ℝ) :
    trigAmpSum H a b = ∑ h ∈ H, Real.sqrt ((a h) ^ 2 + (b h) ^ 2) := rfl

example (x : ℝ) :
    twoModeCoboundary3 x =
      -(3815 / 10000 : ℝ) * Real.cos (2 * Real.pi * x) -
        (614 / 10000 : ℝ) * Real.cos (32 * Real.pi * x) -
        (46 / 10000 : ℝ) * Real.cos (512 * Real.pi * x) := rfl

-- Exact `@`-type checks for all 21 public theorems in FarkasCoboundaryThreshold.
example :
    (Finset.univ.filter (fun u : Fin 16 => isRecurrentAnnular4 u = true)).card = 8 :=
  @PiDisjunctivity.card_recurrentAnnular4

example :
    ∀ (u v w : Fin 16), isRecurrentAnnular4 u = false →
      ¬ (annularTrans4 u v = true ∧ annularTrans4 v w = true) :=
  @PiDisjunctivity.transientAnnular4_dies_in_two_steps

example :
    ∀ (u v : Fin 16), isRecurrentAnnular4 u = true → isRecurrentAnnular4 v = true →
      (annularTrans4 u v = true ↔
        (u.1 = 0 ∧ (v.1 = 0 ∨ v.1 = 1)) ∨
        (u.1 = 1 ∧ v.1 = 3) ∨
        (u.1 = 3 ∧ v.1 = 7) ∨
        (u.1 = 7 ∧ v.1 = 15) ∨
        (u.1 = 15 ∧ (v.1 = 14 ∨ v.1 = 15)) ∨
        (u.1 = 14 ∧ v.1 = 12) ∨
        (u.1 = 12 ∧ v.1 = 8) ∨
        (u.1 = 8 ∧ v.1 = 0)) :=
  @PiDisjunctivity.recurrentAnnular4_transitions

example :
    ∀ (p : ℕ), 2 ≤ p → p ≤ 7 →
      ∀ (mask : Fin 128), mask.1 < 2 ^ p → 0 < mask.1 → mask.1 ≠ 2 ^ p - 1 →
        ∃ i < p,
          isShortInteriorRun5
            ⟨16 * ((mask.1 / 2 ^ (i % p)) % 2) +
              8 * ((mask.1 / 2 ^ ((i + 1) % p)) % 2) +
              4 * ((mask.1 / 2 ^ ((i + 2) % p)) % 2) +
              2 * ((mask.1 / 2 ^ ((i + 3) % p)) % 2) +
              ((mask.1 / 2 ^ ((i + 4) % p)) % 2), by omega⟩ = true :=
  @PiDisjunctivity.annular_no_nonconstant_period_two_to_seven

example :
    ∀ {u : ℝ}, 0 ≤ u → u < 1 → ⌊16 * u⌋.toNat < 16 :=
  @PiDisjunctivity.floor_sixteen_mul_toNat_lt

example :
    ∀ {x : ℝ}, Irrational x → ∀ (M₀ : ℕ),
      (∀ m ≥ M₀, Int.fract ((2 : ℝ) ^ m * x) ∉ binaryAnnularBand) →
      ∀ m ≥ M₀,
        isRecurrentAnnular4
          ⟨⌊16 * Int.fract ((2 : ℝ) ^ m * x)⌋.toNat,
            floor_sixteen_mul_toNat_lt (Int.fract_nonneg _) (Int.fract_lt_one _)⟩ = true :=
  @PiDisjunctivity.irrational_avoid_binaryAnnularBand_four_bit_recurrent

example :
    ∀ {lam : ℝ}, 0 < lam → annularPisotQuartic lam = 0 →
      lam ∈ Set.Ioo (1380277 / 1000000 : ℝ) (1380278 / 1000000) :=
  @PiDisjunctivity.annularPisotRoot_mem_Ioo

example :
    ∃! lam : ℝ, 0 < lam ∧ annularPisotQuartic lam = 0 :=
  @PiDisjunctivity.existsUnique_pos_root_annularPisotQuartic

example :
    ∀ {r₂ : ℝ}, r₂ < 0 → annularPisotQuartic r₂ = 0 →
      r₂ ∈ Set.Ioo (-819173 / 1000000 : ℝ) (-819172 / 1000000) :=
  @PiDisjunctivity.annularNegRoot_mem_Ioo

example :
    ∃! r₂ : ℝ, r₂ < 0 ∧ annularPisotQuartic r₂ = 0 :=
  @PiDisjunctivity.existsUnique_neg_root_annularPisotQuartic

example :
    ∀ {lam : ℝ}, 0 < lam → annularPisotQuartic lam = 0 →
      ∀ {z : ℂ}, z ^ 4 - z ^ 3 - 1 = 0 → z ≠ (lam : ℂ) → ‖z‖ ^ 2 < 885 / 1000 :=
  @PiDisjunctivity.annularPisotQuartic_complex_root_pisot

example :
    ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
      {T : ℝ → ℝ}, MeasureTheory.MeasurePreserving T μ μ →
      ∀ {K : Set ℝ}, μ Kᶜ = 0 →
      ∀ {φ : ℝ → ℝ}, MeasureTheory.Integrable φ μ →
      ∀ (H : Finset ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (M : ℝ),
        (∀ x ∈ K, a₀ + trigCosSinSum H a b x + φ (T x) - φ x ≤ 0) →
        (∀ h ∈ H,
          Real.sqrt
            ((∫ x, Real.cos (2 * Real.pi * (h : ℝ) * x) ∂μ) ^ 2 +
              (∫ x, Real.sin (2 * Real.pi * (h : ℝ) * x) ∂μ) ^ 2) ≤ M) →
        a₀ ≤ M * trigAmpSum H a b :=
  @PiDisjunctivity.farkas_coboundary_measure_ceiling

example :
    ∀ (φ : ℝ → ℝ) (a₀ : ℝ) (a b : ℕ → ℝ),
      (∀ x ∈ Set.Icc (0 : ℝ) (1 / 16) ∪ Set.Ico (15 / 16 : ℝ) 1,
        a₀ + trigCosSinSum ({1, 17} : Finset ℕ) a b x + φ (Int.fract (16 * x)) - φ x ≤ 0) →
      a₀ ≤ (951481 / 1000000 : ℝ) * trigAmpSum ({1, 17} : Finset ℕ) a b :=
  @PiDisjunctivity.farkas_two_mode_1_17_ceiling_951481

example :
    ∀ (φ : ℝ → ℝ) (a₀ : ℝ) (a b : ℕ → ℝ),
      (∀ u ∈ Set.Ico (0 : ℝ) 1,
        (∀ j < 4, Int.fract ((16 : ℝ) ^ j * u) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16)) →
        a₀ + trigCosSinSum ({1, 17} : Finset ℕ) a b u + φ (Int.fract (16 * u)) - φ u ≤ 0) →
      a₀ ≤ (951481 / 1000000 : ℝ) * trigAmpSum ({1, 17} : Finset ℕ) a b :=
  @PiDisjunctivity.farkas_two_mode_1_17_four_step_ceiling_951481

example :
    ∀ (x : ℝ), |twoModeCoboundary3 x| ≤ 4475 / 10000 :=
  @PiDisjunctivity.abs_twoModeCoboundary3_le

example :
    ∀ (k : ℕ) (H : Finset ℕ) (a₀ B : ℝ) (a b : ℕ → ℝ) (φ : ℝ → ℝ),
      (∀ u ∈ Set.Ico (0 : ℝ) 1, |φ u| ≤ B) →
      (∀ u ∈ Set.Ico (0 : ℝ) 1,
        (∀ j < k, Int.fract ((16 : ℝ) ^ j * u) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16)) →
        a₀ + trigCosSinSum H a b u + φ (Int.fract (16 * u)) - φ u ≤ 0) →
      ∀ (x : ℝ),
        (∀ M : ℕ, ∃ N₀ ≥ M, ∃ N : ℕ, ∃ ρ : ℝ,
          0 ≤ ρ ∧
          ρ * trigAmpSum H a b * (N : ℝ) + 2 * B < a₀ * (N : ℝ) ∧
          ∀ h ∈ H,
            ‖∑ n ∈ Finset.Ico N₀ (N₀ + N),
              Complex.exp (((2 * Real.pi * (h : ℝ) * ((16 : ℝ) ^ n * x) : ℝ) : ℂ) *
                Complex.I)‖ ≤ ρ * (N : ℝ)) →
        ∀ M : ℕ, ∃ n ≥ M, Int.fract ((16 : ℝ) ^ n * x) ∈ Set.Ioo (1 / 16 : ℝ) (15 / 16) :=
  @PiDisjunctivity.cofinal_mem_Ioo_of_k_step_trig_coboundary

example :
    (923879 / 1000000 : ℝ) < Real.cos (Real.pi / 8) :=
  @PiDisjunctivity.cos_pi_div_eight_gt_923879

example :
    ∀ {u : ℝ}, u ∈ Set.Icc (0 : ℝ) (1 / 16) ∪ Set.Icc (15 / 16 : ℝ) 1 →
      Real.cos (Real.pi / 8) - Real.cos (2 * Real.pi * u) ≤ 0 :=
  @PiDisjunctivity.one_step_cos_pi_div_eight_minorant

example :
    ∀ {u : ℝ}, u ∈ Set.Ico (0 : ℝ) 1 →
      (∀ j < 4, Int.fract ((16 : ℝ) ^ j * u) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16)) →
      (9514 / 10000 : ℝ) -
          (7190 / 10000 : ℝ) * Real.cos (2 * Real.pi * u) -
          (2810 / 10000 : ℝ) * Real.cos (34 * Real.pi * u) +
          twoModeCoboundary3 (Int.fract (16 * u)) - twoModeCoboundary3 u ≤ 0 :=
  @PiDisjunctivity.two_mode_four_step_minorant_9514

example :
    ∀ (x : ℝ) {ρ : ℝ}, 0 ≤ ρ → ρ < 9514 / 10000 →
      (∀ M N_min : ℕ, ∃ N₀ ≥ M, ∃ N ≥ N_min,
        ‖∑ n ∈ Finset.Ico N₀ (N₀ + N),
          Complex.exp (((2 * Real.pi * ((16 : ℝ) ^ n * x) : ℝ) : ℂ) * Complex.I)‖ ≤
            ρ * (N : ℝ) ∧
        ‖∑ n ∈ Finset.Ico N₀ (N₀ + N),
          Complex.exp (((2 * Real.pi * 17 * ((16 : ℝ) ^ n * x) : ℝ) : ℂ) * Complex.I)‖ ≤
            ρ * (N : ℝ)) →
      ∀ M : ℕ, ∃ n ≥ M, Int.fract ((16 : ℝ) ^ n * x) ∈ Set.Ioo (1 / 16 : ℝ) (15 / 16) :=
  @PiDisjunctivity.cofinal_mem_Ioo_one_sixteenth_of_two_mode_9514

example :
    ∀ {ρ : ℝ}, 0 ≤ ρ → ρ < 9514 / 10000 →
      (∀ M N_min : ℕ, ∃ N₀ ≥ M, ∃ N ≥ N_min,
        ‖∑ n ∈ Finset.Ico N₀ (N₀ + N),
          Complex.exp (((2 * Real.pi * ((16 : ℝ) ^ n * Real.pi) : ℝ) : ℂ) * Complex.I)‖ ≤
            ρ * (N : ℝ) ∧
        ‖∑ n ∈ Finset.Ico N₀ (N₀ + N),
          Complex.exp (((2 * Real.pi * 17 * ((16 : ℝ) ^ n * Real.pi) : ℝ) : ℂ) * Complex.I)‖ ≤
            ρ * (N : ℝ)) →
      ∀ M : ℕ, ∃ n ≥ M,
        Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo (1 / 16 : ℝ) (15 / 16) :=
  @PiDisjunctivity.pi_cofinal_mem_Ioo_one_sixteenth_of_two_mode_9514

-- Concrete non-vacuous boundary and witness instantiations.
example :
    isRecurrentAnnular4 0 = true ∧
    isRecurrentAnnular4 2 = false ∧
    annularTrans4 0 1 = true ∧
    annularTrans4 1 3 = true ∧
    ¬ (annularTrans4 2 4 = true ∧ annularTrans4 4 8 = true) :=
  ⟨by decide, by decide, by decide, by decide,
    transientAnnular4_dies_in_two_steps 2 4 8 (by decide)⟩

example :
    (9514 / 10000 : ℝ) -
        (7190 / 10000 : ℝ) * Real.cos (2 * Real.pi * (1 / 17 : ℝ)) -
        (2810 / 10000 : ℝ) * Real.cos (34 * Real.pi * (1 / 17 : ℝ)) +
        twoModeCoboundary3 (Int.fract (16 * (1 / 17 : ℝ))) - twoModeCoboundary3 (1 / 17 : ℝ) ≤ 0 := by
  apply two_mode_four_step_minorant_9514 ⟨by norm_num, by norm_num⟩
  intro j hj
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj_cases with rfl | rfl | rfl | rfl <;> norm_num [Int.fract, Set.mem_Ioo]

example :
    Real.cos (Real.pi / 8) ≤ 951481 / 1000000 := by
  let a : ℕ → ℝ := fun h => if h = 1 then -1 else 0
  let b : ℕ → ℝ := fun _ => 0
  have hceil := farkas_two_mode_1_17_ceiling_951481 (fun _ => 0) (Real.cos (Real.pi / 8)) a b (by
    intro x hx
    have hne : (1 : ℕ) ≠ 17 := by decide
    have htrig : trigCosSinSum ({1, 17} : Finset ℕ) a b x = -Real.cos (2 * Real.pi * x) := by
      unfold trigCosSinSum
      rw [Finset.sum_pair hne]
      simp only [a, b, ↓reduceIte]
      norm_num
    rw [htrig]
    have hx' : x ∈ Set.Icc (0 : ℝ) (1 / 16) ∪ Set.Icc (15 / 16 : ℝ) 1 := by
      rcases hx with h | ⟨h0, h1⟩
      · exact Or.inl h
      · exact Or.inr ⟨h0, h1.le⟩
    linarith [one_step_cos_pi_div_eight_minorant hx'])
  have hne : (1 : ℕ) ≠ 17 := by decide
  have hamp : trigAmpSum ({1, 17} : Finset ℕ) a b = 1 := by
    unfold trigAmpSum
    rw [Finset.sum_pair hne]
    simp only [a, b, ↓reduceIte]
    norm_num
  linarith

-- Common-domain `E_4` primal-dual sandwich instantiation linking `two_mode_four_step_minorant_9514`
-- directly into `farkas_two_mode_1_17_four_step_ceiling_951481`.
example :
    let a : ℕ → ℝ := fun h =>
      if h = 1 then -(7190 / 10000) else if h = 17 then -(2810 / 10000) else 0
    let b : ℕ → ℝ := fun _ => 0
    (9514 / 10000 : ℝ) ≤ (951481 / 1000000 : ℝ) * trigAmpSum ({1, 17} : Finset ℕ) a b := by
  intro a b
  apply farkas_two_mode_1_17_four_step_ceiling_951481 twoModeCoboundary3 (9514 / 10000) a b
  intro u hu havoid
  have hne : (1 : ℕ) ≠ 17 := by decide
  have htrig : trigCosSinSum ({1, 17} : Finset ℕ) a b u =
      -(7190 / 10000 : ℝ) * Real.cos (2 * Real.pi * u) -
        (2810 / 10000 : ℝ) * Real.cos (34 * Real.pi * u) := by
    unfold trigCosSinSum
    rw [Finset.sum_pair hne]
    simp only [a, b, ↓reduceIte]
    norm_num
    have h17 : 2 * Real.pi * 17 * u = 34 * Real.pi * u := by ring
    rw [h17]
    ring
  linarith [two_mode_four_step_minorant_9514 hu havoid]

-- Guarded axiom audits for FarkasCoboundaryThreshold (21 declarations).

/--
info: 'PiDisjunctivity.card_recurrentAnnular4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.card_recurrentAnnular4

/--
info: 'PiDisjunctivity.transientAnnular4_dies_in_two_steps' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.transientAnnular4_dies_in_two_steps

/--
info: 'PiDisjunctivity.recurrentAnnular4_transitions' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.recurrentAnnular4_transitions

/--
info: 'PiDisjunctivity.annular_no_nonconstant_period_two_to_seven' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.annular_no_nonconstant_period_two_to_seven

/--
info: 'PiDisjunctivity.floor_sixteen_mul_toNat_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.floor_sixteen_mul_toNat_lt

/--
info: 'PiDisjunctivity.irrational_avoid_binaryAnnularBand_four_bit_recurrent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.irrational_avoid_binaryAnnularBand_four_bit_recurrent

/--
info: 'PiDisjunctivity.annularPisotRoot_mem_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.annularPisotRoot_mem_Ioo

/--
info: 'PiDisjunctivity.existsUnique_pos_root_annularPisotQuartic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.existsUnique_pos_root_annularPisotQuartic

/--
info: 'PiDisjunctivity.annularNegRoot_mem_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.annularNegRoot_mem_Ioo

/--
info: 'PiDisjunctivity.existsUnique_neg_root_annularPisotQuartic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.existsUnique_neg_root_annularPisotQuartic

/--
info: 'PiDisjunctivity.annularPisotQuartic_complex_root_pisot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.annularPisotQuartic_complex_root_pisot

/--
info: 'PiDisjunctivity.farkas_coboundary_measure_ceiling' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.farkas_coboundary_measure_ceiling

/--
info: 'PiDisjunctivity.farkas_two_mode_1_17_ceiling_951481' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.farkas_two_mode_1_17_ceiling_951481

/--
info: 'PiDisjunctivity.farkas_two_mode_1_17_four_step_ceiling_951481' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.farkas_two_mode_1_17_four_step_ceiling_951481

/--
info: 'PiDisjunctivity.abs_twoModeCoboundary3_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.abs_twoModeCoboundary3_le

/--
info: 'PiDisjunctivity.cofinal_mem_Ioo_of_k_step_trig_coboundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.cofinal_mem_Ioo_of_k_step_trig_coboundary

/--
info: 'PiDisjunctivity.cos_pi_div_eight_gt_923879' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.cos_pi_div_eight_gt_923879

/--
info: 'PiDisjunctivity.one_step_cos_pi_div_eight_minorant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.one_step_cos_pi_div_eight_minorant

/--
info: 'PiDisjunctivity.two_mode_four_step_minorant_9514' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.two_mode_four_step_minorant_9514

/--
info: 'PiDisjunctivity.cofinal_mem_Ioo_one_sixteenth_of_two_mode_9514' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.cofinal_mem_Ioo_one_sixteenth_of_two_mode_9514

/--
info: 'PiDisjunctivity.pi_cofinal_mem_Ioo_one_sixteenth_of_two_mode_9514' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.pi_cofinal_mem_Ioo_one_sixteenth_of_two_mode_9514

end FarkasCoboundaryThresholdAudit

/-! ## LeVeque `L²` Discrepancy Inequality, Hexadecimal Word Consumers, and `6 / π²` Sharpness -/

namespace LeVequeDiscrepancyAudit

open PiDisjunctivity

-- Definitional exposure checks (`rfl`) for all 4 `@[expose]` definitions.
example {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h : ℕ) :
    finsetWeylMean s x h =
      (1 / (s.card : ℂ)) *
        ∑ t ∈ s, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x t : ℂ)) := rfl

example (x : ℕ → ℝ) (P h : ℕ) :
    prefixWeylMean x P h =
      (1 / (P : ℂ)) *
        ∑ t ∈ Finset.range P,
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x t : ℂ)) := rfl

example {ι : Type*} (s : Finset ι) (x : ι → ℝ) (u v : ℝ) :
    finsetFractIcoCount s x u v =
      (by classical exact (s.filter (fun t : ι => Int.fract (x t) ∈ Set.Ico u v)).card) := rfl

example (x : ℕ → ℝ) (P : ℕ) (u v : ℝ) :
    prefixFractIcoCount x P u v =
      (by classical
          exact ((Finset.range P).filter (fun t : ℕ => Int.fract (x t) ∈ Set.Ico u v)).card) := rfl

-- Exact `@`-type checks for all 19 public theorems in LeVequeDiscrepancy.
example :
    ∀ (x : ℕ → ℝ) (P h : ℕ),
      prefixWeylMean x P h = finsetWeylMean (Finset.range P) x h :=
  @PiDisjunctivity.prefixWeylMean_eq_finsetWeylMean

example :
    ∀ (x : ℕ → ℝ) (P : ℕ) (u v : ℝ),
      prefixFractIcoCount x P u v = finsetFractIcoCount (Finset.range P) x u v :=
  @PiDisjunctivity.prefixFractIcoCount_eq_finsetFractIcoCount

example :
    ∀ (x : ℝ) (P : ℕ) (u v : ℝ),
      hexadecimalPrefixIcoCount x P u v =
        prefixFractIcoCount (fun t : ℕ => (16 : ℝ) ^ t * x) P u v :=
  @PiDisjunctivity.hexadecimalPrefixIcoCount_eq_prefixFractIcoCount

example :
    ∀ {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h : ℕ),
      ‖finsetWeylMean s x h‖ ≤ 1 :=
  @PiDisjunctivity.norm_finsetWeylMean_le

example :
    ∀ (x : ℕ → ℝ) (P h : ℕ),
      ‖prefixWeylMean x P h‖ ≤ 1 :=
  @PiDisjunctivity.norm_prefixWeylMean_le

example :
    ∀ {ι : Type*} (s : Finset ι), s.Nonempty →
      ∀ (x : ι → ℝ) {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
        |(finsetFractIcoCount s x u v : ℝ) / (s.card : ℝ) - (v - u)| ^ 3 ≤
          (6 / Real.pi ^ 2) *
            ∑' k : ℕ, ‖finsetWeylMean s x (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
  @PiDisjunctivity.finset_leveque_discrepancy_cubed_le_tsum

example :
    ∀ {ι : Type*} (s : Finset ι), s.Nonempty →
      ∀ (x : ι → ℝ) (H : ℕ) {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
        |(finsetFractIcoCount s x u v : ℝ) / (s.card : ℝ) - (v - u)| ^ 3 ≤
          (6 / Real.pi ^ 2) *
            (∑ h ∈ Finset.Icc 1 H, ‖finsetWeylMean s x h‖ ^ 2 / (h : ℝ) ^ 2) +
          6 / (Real.pi ^ 2 * ((H : ℝ) + 1 / 2)) :=
  @PiDisjunctivity.finset_leveque_discrepancy_cubed_le

example :
    ∀ (x : ℕ → ℝ) (P : ℕ), 0 < P →
      ∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
        |(prefixFractIcoCount x P u v : ℝ) / (P : ℝ) - (v - u)| ^ 3 ≤
          (6 / Real.pi ^ 2) *
            ∑' k : ℕ, ‖prefixWeylMean x P (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
  @PiDisjunctivity.prefix_leveque_discrepancy_cubed_le_tsum

example :
    ∀ (x : ℕ → ℝ) (P : ℕ), 0 < P → ∀ (H : ℕ) {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      |(prefixFractIcoCount x P u v : ℝ) / (P : ℝ) - (v - u)| ^ 3 ≤
        (6 / Real.pi ^ 2) *
          (∑ h ∈ Finset.Icc 1 H, ‖prefixWeylMean x P h‖ ^ 2 / (h : ℝ) ^ 2) +
        6 / (Real.pi ^ 2 * ((H : ℝ) + 1 / 2)) :=
  @PiDisjunctivity.prefix_leveque_discrepancy_cubed_le

example :
    ∀ (x : ℕ → ℝ) (P : ℕ), 0 < P → ∀ (H : ℕ) {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      |(((Finset.range P).filter
            (fun t : ℕ => Int.fract (x t) ∈ Set.Ico u v)).card : ℝ) / (P : ℝ) -
          (v - u)| ^ 3 ≤
        (6 / Real.pi ^ 2) *
          (∑ h ∈ Finset.Icc 1 H,
            ‖(1 / (P : ℂ)) *
              ∑ t ∈ Finset.range P,
                Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x t : ℂ))‖ ^ 2 /
              (h : ℝ) ^ 2) +
        6 / (Real.pi ^ 2 * ((H : ℝ) + 1 / 2)) :=
  @PiDisjunctivity.leveque_discrepancy_cubed_le

example :
    ∀ (x : ℝ) (P : ℕ), 0 < P → ∀ (H : ℕ) {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      |(hexadecimalPrefixIcoCount x P u v : ℝ) / (P : ℝ) - (v - u)| ^ 3 ≤
        (6 / Real.pi ^ 2) *
          (∑ h ∈ Finset.Icc 1 H,
            ‖prefixWeylMean (fun t : ℕ => (16 : ℝ) ^ t * x) P h‖ ^ 2 / (h : ℝ) ^ 2) +
        6 / (Real.pi ^ 2 * ((H : ℝ) + 1 / 2)) :=
  @PiDisjunctivity.hexadecimalPrefixIcoCount_leveque_discrepancy_cubed_le

example :
    ∀ (x : ℝ), 0 ≤ x → ∀ (P : ℕ), 0 < P → ∀ (H w : ℕ),
      (6 / Real.pi ^ 2) *
          (∑ h ∈ Finset.Icc 1 H,
            ‖prefixWeylMean (fun t : ℕ => (16 : ℝ) ^ t * x) P h‖ ^ 2 / (h : ℝ) ^ 2) +
        6 / (Real.pi ^ 2 * ((H : ℝ) + 1 / 2)) < (1 / (16 : ℝ) ^ w) ^ 3 →
      ∀ (s : Fin w → Fin 16),
        ∃ t < P, ∀ i : Fin w, baseDigit 16 x (t + i.val) = (s i).val :=
  @PiDisjunctivity.word_occurs_before_of_leveque_discrepancy

example :
    ∀ (P : ℕ), 0 < P → ∀ (H w : ℕ),
      (6 / Real.pi ^ 2) *
          (∑ h ∈ Finset.Icc 1 H,
            ‖prefixWeylMean (fun t : ℕ => (16 : ℝ) ^ t * Real.pi) P h‖ ^ 2 / (h : ℝ) ^ 2) +
        6 / (Real.pi ^ 2 * ((H : ℝ) + 1 / 2)) < (1 / (16 : ℝ) ^ w) ^ 3 →
      ∀ (s : Fin w → Fin 16),
        ∃ t < P, ∀ i : Fin w, baseDigit 16 Real.pi (t + i.val) = (s i).val :=
  @PiDisjunctivity.pi_word_occurs_before_of_leveque_discrepancy

example :
    (∀ w : ℕ, ∃ P H : ℕ, 0 < P ∧
      (6 / Real.pi ^ 2) *
          (∑ h ∈ Finset.Icc 1 H,
            ‖prefixWeylMean (fun t : ℕ => (16 : ℝ) ^ t * Real.pi) P h‖ ^ 2 / (h : ℝ) ^ 2) +
        6 / (Real.pi ^ 2 * ((H : ℝ) + 1 / 2)) < (1 / (16 : ℝ) ^ w) ^ 3) →
      PiHexadecimalDisjunctivity :=
  @PiDisjunctivity.piHexadecimalDisjunctivity_of_leveque_discrepancy

example :
    ∀ (h : ℕ), prefixWeylMean (fun _ : ℕ => (0 : ℝ)) 1 h = 1 :=
  @PiDisjunctivity.prefixWeylMean_zero_one

example :
    (∑' k : ℕ,
        ‖prefixWeylMean (fun _ : ℕ => (0 : ℝ)) 1 (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) =
      Real.pi ^ 2 / 6 :=
  @PiDisjunctivity.tsum_norm_sq_prefixWeylMean_zero_one

example :
    (6 / Real.pi ^ 2) *
        (∑' k : ℕ,
          ‖prefixWeylMean (fun _ : ℕ => (0 : ℝ)) 1 (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) =
      1 :=
  @PiDisjunctivity.six_div_pi_sq_mul_tsum_zero_one

example :
    ∀ (C : ℝ),
      (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
        |(prefixFractIcoCount (fun _ : ℕ => (0 : ℝ)) 1 u v : ℝ) / (1 : ℝ) - (v - u)| ^ 3 ≤
          C * ∑' k : ℕ,
            ‖prefixWeylMean (fun _ : ℕ => (0 : ℝ)) 1 (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) →
      6 / Real.pi ^ 2 ≤ C :=
  @PiDisjunctivity.leveque_constant_six_div_pi_sq_sharp

example :
    ∀ (C : ℝ),
      (∀ (H : ℕ) (u v : ℝ), 0 ≤ u → u < v → v ≤ 1 →
        |(prefixFractIcoCount (fun _ : ℕ => (0 : ℝ)) 1 u v : ℝ) / (1 : ℝ) - (v - u)| ^ 3 ≤
          C * (∑ h ∈ Finset.Icc 1 H,
            ‖prefixWeylMean (fun _ : ℕ => (0 : ℝ)) 1 h‖ ^ 2 / (h : ℝ) ^ 2) +
          6 / (Real.pi ^ 2 * ((H : ℝ) + 1 / 2))) →
      6 / Real.pi ^ 2 ≤ C :=
  @PiDisjunctivity.leveque_truncated_constant_six_div_pi_sq_sharp

-- Concrete non-vacuous instantiations:
-- 1. Two-point uniform grid `x(t) = t / 2` (`P = 2, H = 1`): vanishing first harmonic
--    `prefixWeylMean x 2 1 = 0` yields cubed discrepancy `≤ 4 / π²` on every `[u, v) ⊆ [0, 1)`.
example {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    |(prefixFractIcoCount (fun t : ℕ => (t : ℝ) / 2) 2 u v : ℝ) / 2 - (v - u)| ^ 3 ≤
      4 / Real.pi ^ 2 := by
  have hlev :=
    prefix_leveque_discrepancy_cubed_le (fun t : ℕ => (t : ℝ) / 2) 2 (by decide) 1 hu huv hv
  have hmean : prefixWeylMean (fun t : ℕ => (t : ℝ) / 2) 2 1 = 0 := by
    unfold prefixWeylMean
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) * (((0 : ℕ) / 2 : ℝ) : ℂ) = 0 := by
      push_cast
      ring
    have h1 :
        2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) * (((1 : ℕ) / 2 : ℝ) : ℂ) =
          (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h0, h1, Complex.exp_zero, Complex.exp_pi_mul_I]
    ring
  have hsum :
      (∑ h ∈ Finset.Icc 1 1,
          ‖prefixWeylMean (fun t : ℕ => (t : ℝ) / 2) 2 h‖ ^ 2 / (h : ℝ) ^ 2) = 0 := by
    rw [Finset.Icc_self, Finset.sum_singleton, hmean, norm_zero]
    norm_num
  rw [hsum] at hlev
  have htail :
      (6 / Real.pi ^ 2) * 0 + 6 / (Real.pi ^ 2 * (((1 : ℕ) : ℝ) + 1 / 2)) =
        4 / Real.pi ^ 2 := by
    push_cast
    ring
  linarith

-- 2. Concrete non-vacuous consumer execution of `word_occurs_before_of_leveque_discrepancy`
--    on `x = 1 / 2, P = 2, H = 1, w = 0`.
example (s : Fin 0 → Fin 16) :
    ∃ t < 2, ∀ i : Fin 0, baseDigit 16 (1 / 2 : ℝ) (t + i.val) = (s i).val := by
  apply word_occurs_before_of_leveque_discrepancy (1 / 2) (by norm_num) 2 (by decide) 1 0
  have hmean : prefixWeylMean (fun t : ℕ => (16 : ℝ) ^ t * (1 / 2)) 2 1 = 0 := by
    unfold prefixWeylMean
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 :
        2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) * (((16 : ℝ) ^ 0 * (1 / 2) : ℝ) : ℂ) =
          (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    have h1 :
        2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) * (((16 : ℝ) ^ 1 * (1 / 2) : ℝ) : ℂ) =
          (8 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [h0, h1, Complex.exp_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I]
    ring
  have hsum :
      (∑ h ∈ Finset.Icc 1 1,
          ‖prefixWeylMean (fun t : ℕ => (16 : ℝ) ^ t * (1 / 2)) 2 h‖ ^ 2 / (h : ℝ) ^ 2) = 0 := by
    rw [Finset.Icc_self, Finset.sum_singleton, hmean, norm_zero]
    norm_num
  rw [hsum]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hlt : 4 / Real.pi ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hval :
      (6 / Real.pi ^ 2) * 0 + 6 / (Real.pi ^ 2 * (((1 : ℕ) : ℝ) + 1 / 2)) =
        4 / Real.pi ^ 2 := by
    push_cast
    ring
  rw [hval]
  norm_num
  exact hlt

-- 3. Primal-dual constant-sharpness check feeding `prefix_leveque_discrepancy_cubed_le` directly
--    into `leveque_truncated_constant_six_div_pi_sq_sharp`.
example : 6 / Real.pi ^ 2 ≤ 6 / Real.pi ^ 2 :=
  leveque_truncated_constant_six_div_pi_sq_sharp (6 / Real.pi ^ 2) fun H _u _v hu huv hv => by
    simpa only [Nat.cast_one] using
      prefix_leveque_discrepancy_cubed_le (fun _ : ℕ => (0 : ℝ)) 1 (by decide) H hu huv hv

-- Guarded axiom audits for LeVequeDiscrepancy (19 public theorems).

/--
info: 'PiDisjunctivity.prefixWeylMean_eq_finsetWeylMean' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.prefixWeylMean_eq_finsetWeylMean

/--
info: 'PiDisjunctivity.prefixFractIcoCount_eq_finsetFractIcoCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.prefixFractIcoCount_eq_finsetFractIcoCount

/--
info: 'PiDisjunctivity.hexadecimalPrefixIcoCount_eq_prefixFractIcoCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.hexadecimalPrefixIcoCount_eq_prefixFractIcoCount

/--
info: 'PiDisjunctivity.norm_finsetWeylMean_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.norm_finsetWeylMean_le

/--
info: 'PiDisjunctivity.norm_prefixWeylMean_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.norm_prefixWeylMean_le

/--
info: 'PiDisjunctivity.finset_leveque_discrepancy_cubed_le_tsum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.finset_leveque_discrepancy_cubed_le_tsum

/--
info: 'PiDisjunctivity.finset_leveque_discrepancy_cubed_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.finset_leveque_discrepancy_cubed_le

/--
info: 'PiDisjunctivity.prefix_leveque_discrepancy_cubed_le_tsum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.prefix_leveque_discrepancy_cubed_le_tsum

/--
info: 'PiDisjunctivity.prefix_leveque_discrepancy_cubed_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.prefix_leveque_discrepancy_cubed_le

/--
info: 'PiDisjunctivity.leveque_discrepancy_cubed_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.leveque_discrepancy_cubed_le

/--
info: 'PiDisjunctivity.hexadecimalPrefixIcoCount_leveque_discrepancy_cubed_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.hexadecimalPrefixIcoCount_leveque_discrepancy_cubed_le

/--
info: 'PiDisjunctivity.word_occurs_before_of_leveque_discrepancy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.word_occurs_before_of_leveque_discrepancy

/--
info: 'PiDisjunctivity.pi_word_occurs_before_of_leveque_discrepancy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.pi_word_occurs_before_of_leveque_discrepancy

/--
info: 'PiDisjunctivity.piHexadecimalDisjunctivity_of_leveque_discrepancy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.piHexadecimalDisjunctivity_of_leveque_discrepancy

/--
info: 'PiDisjunctivity.prefixWeylMean_zero_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.prefixWeylMean_zero_one

/--
info: 'PiDisjunctivity.tsum_norm_sq_prefixWeylMean_zero_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.tsum_norm_sq_prefixWeylMean_zero_one

/--
info: 'PiDisjunctivity.six_div_pi_sq_mul_tsum_zero_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.six_div_pi_sq_mul_tsum_zero_one

/--
info: 'PiDisjunctivity.leveque_constant_six_div_pi_sq_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.leveque_constant_six_div_pi_sq_sharp

/--
info: 'PiDisjunctivity.leveque_truncated_constant_six_div_pi_sq_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PiDisjunctivity.leveque_truncated_constant_six_div_pi_sq_sharp

end LeVequeDiscrepancyAudit
