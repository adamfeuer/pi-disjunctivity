/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PiDisjunctivity.BBP.AcceleratedFiveAdicShadow
public import PiDisjunctivity.BBP.Orbit
public import PiDisjunctivity.BBP.WallCAvoidingModels

import Mathlib.Data.Nat.Multiplicity
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

/-!
# Collision-to-visitation bridge, top-octave `4 C` non-separation, Euler–Beta steps,
# and `5^s` chord slopes

This module formalizes four results linking near-collisions, top-octave poles, and `5^s` chords:

1. **Quantitative and asymptotic collision-complexity sufficiency for `V`:**
   `card_filter_baseDigit_ne`, `card_filter_hexSubblock_ne_le`,
   `strictCollisionCount_cell_le_ratHexNearCollisionCount`,
   `bbpRecurrence_visit_of_ratHexNearCollisionCount_lt`, and
   `bbpRecurrence_hitsOpenIntervals_late_of_subquadratic_collisions` prove that cofinal
   arbitrarily-small-exponent control
   `ratHexNearCollisionCount (bbpAccelShadowRat N k) L H ≤ L^(1+ε)`
   along the `5`-adic accelerated anchors `N = (5^(2r) - 1) / 8`, `k = N / 2`, `L = N / 5`,
   `H = 16 ^ Nat.log 16 L` unconditionally discharges universal late visitation `V`.
2. **Linear-form top-octave pole survival, half-order sporadic cancellation, and Euler–Beta step
   cancellation:** `bbpBackwardDiffRat_eq_linearForm` and
   `topOctave_prime_dvd_bbpAccelShadowRat_den_iff` prove `∇^k S_N = ∑_{m=0}^N F_k(N - m) A(m)` and
   `p ∣ den(R_{N,k}) ↔ ¬ p ∣ F_k(N - p / 8)` for primes `p ∈ (4N + 3, 8N + 5]` with
   `p % 8 ∈ {1, 5}`; `bbpAccelShadowRat_halfOrder_vanishing_witness` certifies sporadic half-order
   cancellation at `(N, k, p) = (33, 16, 257)`; and `bbpAccelShadow_succ_sub_eq_integral`,
   `bbpAccelShadow_lt_pow_mul_pi_of_even`, and `pow_mul_pi_lt_bbpAccelShadow_of_odd` cancel the
   `1 / (16 - x^8)` pole across adjacent orders `R_{N, k+1} - R_{N, k}` (`k < N`) and establish
   strict alternating bracketing `R_{N, 2j} < 16^N * π < R_{N, 2j+1}`.
3. **Null-BBP (`4 C`) top-octave local isomorphism and maximal collision collapse:**
   `not_prime_dvd_bbp_sub_nullBBP_accelShadow_den` and
   `prime_dvd_bbpAccelShadowRat_den_iff_nullBBP` prove that actual BBP and Null BBP `4 C` have
   identical top-octave `1 mod 4` prime pole survival at every anchor `N ≥ 1` and order `k ≤ N`,
   while `abs_nullBBPAccelShadow_le`, `ratHexNearCollisionCount_eq_choose_two_of_abs_le`, and
   `nullBBPAccelShadow_all_pairs_collide` prove `|R_{N,k}^(4C)| ≤ (1 / 2) * (4 / 15)^k` and
   `ratHexNearCollisionCount (nullBBPAccelShadowRat N k) L H = L * (L - 1) / 2` once
   `16^L * (4 / 15)^k ≤ 1 / H`, retiring top-octave `{1, 5} mod 8` pole survival alone as a
   collision discriminator.
4. **`ZMod M` neighbor-shift domination and unconditional `5^s` chord-slope first-moment bound:**
   `two_mul_modNearCollisionCount_le`, `fiveAdicChordX_mod_injective`,
   `sum_chordSlopeCollisionCount_le`, and `sq_sub_mean_le_sum_sq_sub_mean` establish the discrete
   neighbor-shift Cauchy–Schwarz bound `2 * modNearCollisionCount M L K v ≤ (2K + 1)(L + 2 * C)`,
   pairwise injectivity of `x_i = (16^i - 1) / 5 mod 5^s` for `i < 5^s`, and the unconditional
   first-moment bound `∑_{c : ZMod (5^s)} chordSlopeCollisionCount s L b c ≤ s * L^2` (`L ≤ 5^s`).

`V`, `H(Real.pi)`, and `PiHexadecimalDisjunctivity` remain open: proving the cofinal chord-slope
variance or direction-`4` collision bound for the actual initialized BBP quotient sequence remains
an unproved obligation.
-/

public section

namespace PiDisjunctivity

/-! ## Part 1: Base-`B` digit avoidance, computable near-collisions, and sufficiency for `V` -/

private lemma int_floor_eq_nat_floor {z : ℝ} (hz : 0 ≤ z) : (⌊z⌋ : ℝ) = (⌊z⌋₊ : ℝ) := by
  have h : ⌊z⌋ = (⌊z⌋₊ : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hz,
      by exact_mod_cast Nat.lt_floor_add_one z⟩
  exact_mod_cast h

private lemma nat_floor_mul_div (z : ℝ) (hz : 0 ≤ z) (M : ℕ) (hM : 0 < M) :
    ⌊(M : ℝ) * z⌋₊ / M = ⌊z⌋₊ := by
  have hdecomp : z = (⌊z⌋₊ : ℝ) + Int.fract z := by
    linarith [Int.floor_add_fract z, int_floor_eq_nat_floor hz]
  have hf0 : 0 ≤ (M : ℝ) * Int.fract z := mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg z)
  have hf1 : (M : ℝ) * Int.fract z < (M : ℝ) :=
    mul_lt_of_lt_one_right (by exact_mod_cast hM) (Int.fract_lt_one z)
  have hfl_prod : ⌊(M : ℝ) * z⌋₊ = M * ⌊z⌋₊ + ⌊(M : ℝ) * Int.fract z⌋₊ := by
    have hrew : (M : ℝ) * z = (M : ℝ) * Int.fract z + ((M * ⌊z⌋₊ : ℕ) : ℝ) := by
      push_cast
      conv_lhs => rw [hdecomp]
      ring
    rw [hrew, Nat.floor_add_natCast hf0, Nat.add_comm]
  have hrem_lt : ⌊(M : ℝ) * Int.fract z⌋₊ < M := (Nat.floor_lt hf0).mpr hf1
  rw [hfl_prod, Nat.add_comm, Nat.add_mul_div_left _ _ hM,
    Nat.div_eq_zero_iff.mpr (Or.inr hrem_lt), Nat.zero_add]

private lemma nat_floor_mul_mod (y : ℝ) (hy : 0 ≤ y) (B : ℕ) (hB : 0 < B) :
    ⌊(B : ℝ) * y⌋₊ % B = ⌊(B : ℝ) * Int.fract y⌋₊ := by
  have hdecomp : y = (⌊y⌋₊ : ℝ) + Int.fract y := by
    linarith [Int.floor_add_fract y, int_floor_eq_nat_floor hy]
  have hf0 : 0 ≤ (B : ℝ) * Int.fract y := mul_nonneg (Nat.cast_nonneg B) (Int.fract_nonneg y)
  have hf1 : (B : ℝ) * Int.fract y < (B : ℝ) :=
    mul_lt_of_lt_one_right (by exact_mod_cast hB) (Int.fract_lt_one y)
  have hfl_prod : ⌊(B : ℝ) * y⌋₊ = ⌊(B : ℝ) * Int.fract y⌋₊ + B * ⌊y⌋₊ := by
    have hrew : (B : ℝ) * y = (B : ℝ) * Int.fract y + ((B * ⌊y⌋₊ : ℕ) : ℝ) := by
      push_cast
      conv_lhs => rw [hdecomp]
      ring
    rw [hrew, Nat.floor_add_natCast hf0]
  have hrem_lt : ⌊(B : ℝ) * Int.fract y⌋₊ < B := (Nat.floor_lt hf0).mpr hf1
  rw [hfl_prod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]

/-- Exact count of integers `u < B ^ q` avoiding a fixed base-`B` digit `c < B` across all `q`
positions `0 ≤ s < q`. -/
theorem card_filter_baseDigit_ne (B q c : ℕ) (hc : c < B) :
    ((Finset.range (B ^ q)).filter (fun u => ∀ s < q, (u / B ^ s) % B ≠ c)).card =
      (B - 1) ^ q := by
  have hB : 0 < B := Nat.zero_lt_of_lt hc
  induction q with
  | zero =>
    simp
  | succ q ih =>
    let S := (Finset.range (B ^ q)).filter (fun a => ∀ s < q, (a / B ^ s) % B ≠ c)
    let D := (Finset.range B).erase c
    let T := (Finset.range (B ^ (q + 1))).filter (fun u => ∀ s < q + 1, (u / B ^ s) % B ≠ c)
    have hcardD : D.card = B - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hc), Finset.card_range]
    have hbij : T.card = (S ×ˢ D).card := by
      refine Finset.card_bij (fun u _ => (u / B, u % B)) ?_ ?_ ?_
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu_lt, hu_av⟩
        rw [Finset.mem_range, pow_succ] at hu_lt
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
        · exact Nat.div_lt_of_lt_mul (by linarith)
        · intro s hs
          have hstep := hu_av (s + 1) (by omega)
          rw [pow_succ', ← Nat.div_div_eq_div_mul] at hstep
          exact hstep
        · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (Nat.mod_lt u hB)⟩
          have h0 := hu_av 0 (by omega)
          simpa using h0
      · intro u₁ _ u₂ _ hpair
        have h1 : B * (u₁ / B) + u₁ % B = u₁ := Nat.div_add_mod u₁ B
        have h2 : B * (u₂ / B) + u₂ % B = u₂ := Nat.div_add_mod u₂ B
        have hq : u₁ / B = u₂ / B := (Prod.mk.inj hpair).1
        have hr : u₁ % B = u₂ % B := (Prod.mk.inj hpair).2
        rw [← h1, ← h2, hq, hr]
      · rintro ⟨a, d⟩ had
        rcases Finset.mem_product.mp had with ⟨ha, hd⟩
        rcases Finset.mem_filter.mp ha with ⟨ha_lt, ha_av⟩
        rcases Finset.mem_erase.mp hd with ⟨hd_ne, hd_lt⟩
        rw [Finset.mem_range] at ha_lt hd_lt
        refine ⟨a * B + d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
        · rw [pow_succ]
          nlinarith
        · intro s hs
          cases s with
          | zero =>
            simp only [pow_zero, Nat.div_one]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd_lt]
            exact hd_ne
          | succ s' =>
            rw [pow_succ', ← Nat.div_div_eq_div_mul]
            have hdiv : (a * B + d) / B = a := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB,
                Nat.div_eq_zero_iff.mpr (Or.inr hd_lt), Nat.zero_add]
            rw [hdiv]
            exact ha_av s' (by omega)
        · apply Prod.ext
          · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB,
              Nat.div_eq_zero_iff.mpr (Or.inr hd_lt), Nat.zero_add]
          · rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd_lt]
    calc
      T.card = (S ×ˢ D).card := hbij
      _ = S.card * D.card := Finset.card_product S D
      _ = (B - 1) ^ q * (B - 1) := by rw [ih, hcardD]
      _ = (B - 1) ^ (q + 1) := by rw [pow_succ]

/-- Remainder-padded hexadecimal cell bound: at most `(16^w - 1)^(m / w) * 16^(m % w)` cells
`u < 16^m` avoid a length-`w` block value `c < 16^w` across all `m / w` aligned sub-blocks. -/
theorem card_filter_hexSubblock_ne_le (w m c : ℕ) (hc : c < 16 ^ w) :
    ((Finset.range (16 ^ m)).filter
      (fun u => ∀ s < m / w, ((u / 16 ^ (m % w)) / (16 ^ w) ^ s) % 16 ^ w ≠ c)).card ≤
      (16 ^ w - 1) ^ (m / w) * 16 ^ (m % w) := by
  let B := 16 ^ w
  let q := m / w
  let rem := m % w
  let S := (Finset.range (B ^ q)).filter (fun a => ∀ s < q, (a / B ^ s) % B ≠ c)
  let R := Finset.range (16 ^ rem)
  have hpow : 16 ^ m = B ^ q * 16 ^ rem := by
    dsimp only [B, q, rem]
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have hinj :
      ((Finset.range (16 ^ m)).filter
        (fun u => ∀ s < q, ((u / 16 ^ rem) / B ^ s) % B ≠ c)).card ≤ (S ×ˢ R).card := by
    refine Finset.card_le_card_of_injOn (fun u => (u / 16 ^ rem, u % 16 ^ rem)) ?_ ?_
    · intro u hu
      rw [Finset.mem_coe] at hu
      rcases Finset.mem_filter.mp hu with ⟨hu_lt, hu_av⟩
      rw [Finset.mem_range, hpow] at hu_lt
      rw [Finset.mem_coe, Finset.mem_product]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hu_av⟩,
        Finset.mem_range.mpr (Nat.mod_lt u (by positivity))⟩
      exact Nat.div_lt_of_lt_mul (by linarith)
    · intro u₁ _ u₂ _ hpair
      have h1 : 16 ^ rem * (u₁ / 16 ^ rem) + u₁ % 16 ^ rem = u₁ := Nat.div_add_mod u₁ (16 ^ rem)
      have h2 : 16 ^ rem * (u₂ / 16 ^ rem) + u₂ % 16 ^ rem = u₂ := Nat.div_add_mod u₂ (16 ^ rem)
      have hq : u₁ / 16 ^ rem = u₂ / 16 ^ rem := (Prod.mk.inj hpair).1
      have hr : u₁ % 16 ^ rem = u₂ % 16 ^ rem := (Prod.mk.inj hpair).2
      rw [← h1, ← h2, hq, hr]
  calc
    ((Finset.range (16 ^ m)).filter
        (fun u => ∀ s < m / w, ((u / 16 ^ (m % w)) / (16 ^ w) ^ s) % 16 ^ w ≠ c)).card
      ≤ (S ×ˢ R).card := hinj
    _ = S.card * R.card := Finset.card_product S R
    _ = (16 ^ w - 1) ^ (m / w) * 16 ^ (m % w) := by
      rw [card_filter_baseDigit_ne B q c hc, Finset.card_range]

private lemma hexCell_subblock_eq_floor_shifted_fract (x : ℝ) (w m r : ℕ) (hr : r < m / w) :
    ((⌊(16 : ℝ) ^ m * Int.fract x⌋₊ / 16 ^ (m % w)) / (16 ^ w) ^ (m / w - 1 - r)) % 16 ^ w =
      ⌊(16 : ℝ) ^ w * Int.fract ((16 : ℝ) ^ (r * w) * x)⌋₊ := by
  set q := m / w
  set rem := m % w
  set s := q - 1 - r
  have hm_eq : m = (w * s + rem) + (r * w + w) := by
    have hdiv : w * q + rem = m := Nat.div_add_mod m w
    have hq_eq : q = r + 1 + s := by omega
    calc
      m = w * q + rem := hdiv.symm
      _ = w * (r + 1 + s) + rem := by rw [hq_eq]
      _ = (w * s + rem) + (r * w + w) := by ring
  have hdiv_combine :
      (⌊(16 : ℝ) ^ m * Int.fract x⌋₊ / 16 ^ rem) / (16 ^ w) ^ s =
        ⌊(16 : ℝ) ^ m * Int.fract x⌋₊ / 16 ^ (w * s + rem) := by
    rw [Nat.div_div_eq_div_mul, ← pow_mul, ← pow_add, Nat.add_comm]
  rw [hdiv_combine]
  have hmul1 :
      (16 : ℝ) ^ m * Int.fract x =
        ((16 ^ (w * s + rem) : ℕ) : ℝ) * ((16 : ℝ) ^ (r * w + w) * Int.fract x) := by
    push_cast
    rw [hm_eq, pow_add]
    ring
  rw [hmul1,
    nat_floor_mul_div _ (mul_nonneg (by positivity) (Int.fract_nonneg x)) _ (by positivity)]
  have hmul2 :
      (16 : ℝ) ^ (r * w + w) * Int.fract x =
        ((16 ^ w : ℕ) : ℝ) * ((16 : ℝ) ^ (r * w) * Int.fract x) := by
    push_cast
    rw [pow_add]
    ring
  rw [hmul2,
    nat_floor_mul_mod _ (mul_nonneg (by positivity) (Int.fract_nonneg x)) _ (by positivity)]
  have hfract_shift :
      Int.fract ((16 : ℝ) ^ (r * w) * Int.fract x) = Int.fract ((16 : ℝ) ^ (r * w) * x) := by
    have hx_split :
        (16 : ℝ) ^ (r * w) * x =
          (16 : ℝ) ^ (r * w) * Int.fract x + (((16 : ℤ) ^ (r * w) * ⌊x⌋ : ℤ) : ℝ) := by
      push_cast
      have hfl := Int.floor_add_fract x
      calc
        (16 : ℝ) ^ (r * w) * x = (16 : ℝ) ^ (r * w) * (↑⌊x⌋ + Int.fract x) := by rw [hfl]
        _ = (16 : ℝ) ^ (r * w) * Int.fract x + (16 : ℝ) ^ (r * w) * ↑⌊x⌋ := by ring
    rw [hx_split, Int.fract_add_intCast]
  push_cast
  rw [hfract_shift]

/-- Distance of a rational number `q` to the nearest integer (`‖q‖` on `ℚ / ℤ`). -/
@[expose] def ratCircleNorm (q : ℚ) : ℚ :=
  min (Int.fract q) (1 - Int.fract q)

/-- Exact computable near-collision functional `E(R, L, H)` counting pairs `0 ≤ i < j < L` along
the base-`16` orbit of `R : ℚ` within circular distance `≤ 1 / H`. -/
@[expose] def ratHexNearCollisionCount (R : ℚ) (L H : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin L × Fin L)).filter
    (fun p => p.1 < p.2 ∧
      ratCircleNorm ((16 : ℚ) ^ (p.2 : ℕ) * R - (16 : ℚ) ^ (p.1 : ℕ) * R) ≤
        1 / (H : ℚ))).card

/-- Every `1 / H`-cell collision on `0 ≤ i < j < L` is counted inside
`ratHexNearCollisionCount R L H`. -/
theorem strictCollisionCount_cell_le_ratHexNearCollisionCount (R : ℚ) (L H : ℕ) (hH : 0 < H) :
    strictCollisionCount L
        (fun i : Fin L => ⌊(H : ℝ) * Int.fract ((16 : ℝ) ^ (i : ℕ) * (R : ℝ))⌋₊) ≤
      ratHexNearCollisionCount R L H := by
  unfold strictCollisionCount ratHexNearCollisionCount
  apply Finset.card_le_card
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hp_univ, hlt, heq⟩
  refine Finset.mem_filter.mpr ⟨hp_univ, hlt, ?_⟩
  set x : ℚ := (16 : ℚ) ^ (p.2 : ℕ) * R
  set y : ℚ := (16 : ℚ) ^ (p.1 : ℕ) * R
  have hx_cast : (x : ℝ) = (16 : ℝ) ^ (p.2 : ℕ) * (R : ℝ) := by push_cast [x]; rfl
  have hy_cast : (y : ℝ) = (16 : ℝ) ^ (p.1 : ℕ) * (R : ℝ) := by push_cast [y]; rfl
  dsimp only at heq
  rw [← hx_cast, ← hy_cast] at heq
  set k : ℕ := ⌊(H : ℝ) * Int.fract (x : ℝ)⌋₊
  have hHx0 : 0 ≤ (H : ℝ) * Int.fract (x : ℝ) :=
    mul_nonneg (Nat.cast_nonneg H) (Int.fract_nonneg _)
  have hHy0 : 0 ≤ (H : ℝ) * Int.fract (y : ℝ) :=
    mul_nonneg (Nat.cast_nonneg H) (Int.fract_nonneg _)
  have hkx_lo : (k : ℝ) ≤ (H : ℝ) * Int.fract (x : ℝ) := Nat.floor_le hHx0
  have hkx_hi : (H : ℝ) * Int.fract (x : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hky_lo : (k : ℝ) ≤ (H : ℝ) * Int.fract (y : ℝ) := by
    have : ⌊(H : ℝ) * Int.fract (y : ℝ)⌋₊ = k := heq
    rw [← this]
    exact Nat.floor_le hHy0
  have hky_hi : (H : ℝ) * Int.fract (y : ℝ) < (k : ℝ) + 1 := by
    have : ⌊(H : ℝ) * Int.fract (y : ℝ)⌋₊ = k := heq
    rw [← this]
    exact Nat.lt_floor_add_one _
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hdiff_upper : Int.fract (x : ℝ) - Int.fract (y : ℝ) < 1 / (H : ℝ) := by
    rw [lt_div_iff₀ hHpos]
    linarith
  have hdiff_lower : -(1 / (H : ℝ)) < Int.fract (x : ℝ) - Int.fract (y : ℝ) := by
    rw [← neg_div, div_lt_iff₀ hHpos]
    linarith
  have hdiff_q_up : Int.fract x - Int.fract y < 1 / (H : ℚ) := by
    have : ((Int.fract x - Int.fract y : ℚ) : ℝ) < ((1 / (H : ℚ) : ℚ) : ℝ) := by
      push_cast
      exact hdiff_upper
    exact_mod_cast this
  have hdiff_q_lo : -(1 / (H : ℚ)) < Int.fract x - Int.fract y := by
    have : ((-(1 / (H : ℚ)) : ℚ) : ℝ) < ((Int.fract x - Int.fract y : ℚ) : ℝ) := by
      push_cast
      exact hdiff_lower
    exact_mod_cast this
  have h1Hq_le : (1 : ℚ) / (H : ℚ) ≤ 1 := by
    have hHq : (1 : ℚ) ≤ (H : ℚ) := by exact_mod_cast hH
    exact div_le_one_of_le₀ hHq (Nat.cast_nonneg H)
  unfold ratCircleNorm
  by_cases hge : Int.fract y ≤ Int.fract x
  · have hfr_eq : Int.fract (x - y) = Int.fract x - Int.fract y := by
      have hdecomp : x - y = (Int.fract x - Int.fract y) + ((⌊x⌋ - ⌊y⌋ : ℤ) : ℚ) := by
        push_cast
        linarith [Int.floor_add_fract x, Int.floor_add_fract y]
      rw [hdecomp, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    exact le_trans (min_le_left _ _) (by linarith)
  · have hlt_fr : Int.fract x < Int.fract y := lt_of_not_ge hge
    have hfr_eq : Int.fract (x - y) = 1 + (Int.fract x - Int.fract y) := by
      have hdecomp : x - y = (1 + (Int.fract x - Int.fract y)) + ((⌊x⌋ - ⌊y⌋ - 1 : ℤ) : ℚ) := by
        push_cast
        linarith [Int.floor_add_fract x, Int.floor_add_fract y]
      rw [hdecomp, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    exact le_trans (min_le_right _ _) (by linarith)

/-- Quantitative single-anchor collision-to-recurrence transfer: if the `16^m`-cell collision count
on `[N, N + L)` forces more occupied `16^m`-cells than can avoid a length-`w` sub-cylinder
`[c / 16^w, (c + 1) / 16^w)` strictly inside `(a + η, b - η)`, and the combined shadow + `bbpTail`
error is `< η`, then `bbpRecurrence (n + 1) ∈ Set.Ioo a b` for some `N ≤ n < N + L + m`. -/
theorem bbpRecurrence_visit_of_ratHexNearCollisionCount_lt
    (N k L w m c : ℕ) (a b η : ℝ)
    (hk : 2 * k ≤ N + 1) (hc : c < 16 ^ w)
    (ha : 0 ≤ a) (hb : b ≤ 1)
    (hlo : a + η ≤ (c : ℝ) / (16 : ℝ) ^ w)
    (hhi : ((c : ℝ) + 1) / (16 : ℝ) ^ w ≤ b - η)
    (herr : (16 : ℝ) ^ (L + m) * (4 / 15 : ℝ) ^ (k + 1) +
      8 / (15 * (8 * (N : ℝ) + 9)) < η)
    (hcoll : ((16 ^ w - 1) ^ (m / w) * 16 ^ (m % w)) *
      (L + 2 * ratHexNearCollisionCount (bbpAccelShadowRat N k) L (16 ^ m)) < L ^ 2) :
    ∃ n ≥ N, n < N + L + m ∧ bbpRecurrence (n + 1) ∈ Set.Ioo a b := by
  let R := bbpAccelShadowRat N k
  let cell : Fin L → ℕ :=
    fun t => ⌊(16 : ℝ) ^ m * Int.fract ((16 : ℝ) ^ (t : ℕ) * (R : ℝ))⌋₊
  have hcs := sq_le_card_image_mul_add_two_mul_strictCollisionCount L cell
  have hdom := strictCollisionCount_cell_le_ratHexNearCollisionCount R L (16 ^ m) (by positivity)
  have hdom' : strictCollisionCount L cell ≤ ratHexNearCollisionCount R L (16 ^ m) := by
    convert hdom using 2
    ext i
    dsimp [cell]
    push_cast
    rfl
  have hprod_lt :
      ((16 ^ w - 1) ^ (m / w) * 16 ^ (m % w)) *
        (L + 2 * ratHexNearCollisionCount R L (16 ^ m)) <
      (Finset.univ.image cell).card *
        (L + 2 * ratHexNearCollisionCount R L (16 ^ m)) :=
    lt_of_lt_of_le hcoll
      (le_trans hcs (Nat.mul_le_mul_left _ (by omega)))
  have hcard_gt : (16 ^ w - 1) ^ (m / w) * 16 ^ (m % w) < (Finset.univ.image cell).card :=
    Nat.lt_of_mul_lt_mul_right hprod_lt
  let avoidSet := (Finset.range (16 ^ m)).filter
    (fun u => ∀ s < m / w, ((u / 16 ^ (m % w)) / (16 ^ w) ^ s) % 16 ^ w ≠ c)
  have hnot_sub : ¬ Finset.univ.image cell ⊆ avoidSet := by
    intro hsub
    have hle := le_trans (Finset.card_le_card hsub) (card_filter_hexSubblock_ne_le w m c hc)
    omega
  obtain ⟨u, hu_im, hu_nav⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu_im
  have hcell_lt : cell t ∈ Finset.range (16 ^ m) := by
    rw [Finset.mem_range]
    dsimp [cell]
    have h0 : 0 ≤ (16 : ℝ) ^ m * Int.fract ((16 : ℝ) ^ (t : ℕ) * (R : ℝ)) :=
      mul_nonneg (by positivity) (Int.fract_nonneg _)
    rw [Nat.floor_lt h0]
    push_cast
    nlinarith [Int.fract_lt_one ((16 : ℝ) ^ (t : ℕ) * (R : ℝ)),
      (by positivity : (0 : ℝ) < (16 : ℝ) ^ m)]
  have hhit : ∃ s < m / w, ((cell t / 16 ^ (m % w)) / (16 ^ w) ^ s) % 16 ^ w = c := by
    by_contra hall
    apply hu_nav
    refine Finset.mem_filter.mpr ⟨hcell_lt, ?_⟩
    intro s hs h_eq
    exact hall ⟨s, hs, h_eq⟩
  obtain ⟨s, hs_lt, hs_eq⟩ := hhit
  set r := m / w - 1 - s
  have hr_lt : r < m / w := by omega
  have hs_rev : m / w - 1 - r = s := by omega
  have hsub_eq := hexCell_subblock_eq_floor_shifted_fract
    ((16 : ℝ) ^ (t : ℕ) * (R : ℝ)) w m r hr_lt
  rw [hs_rev] at hsub_eq
  have hcell_eq :
      ⌊(16 : ℝ) ^ w * Int.fract ((16 : ℝ) ^ ((t : ℕ) + r * w) * (R : ℝ))⌋₊ = c := by
    rw [← hs_eq]
    convert hsub_eq.symm using 2
    rw [pow_add]
    congr 2
    ring
  set d := (t : ℕ) + r * w
  have hd_lt : d < L + m := by
    have htw : (t : ℕ) < L := t.isLt
    have hrw : r * w < m := by
      have h1 : (r + 1) * w ≤ (m / w) * w := Nat.mul_le_mul_right w (by omega)
      have h2 : (m / w) * w ≤ m := Nat.div_mul_le_self m w
      have hpos_w : 0 < w := by
        by_contra hw0
        have : w = 0 := by omega
        rw [this, Nat.div_zero] at hs_lt
        omega
      nlinarith
    omega
  set n := N + d
  refine ⟨n, by omega, by omega, ?_⟩
  set y : ℝ := (16 : ℝ) ^ d * (R : ℝ)
  have hy0 : 0 ≤ (16 : ℝ) ^ w * Int.fract y := mul_nonneg (by positivity) (Int.fract_nonneg y)
  have hfy_lo : (c : ℝ) / (16 : ℝ) ^ w ≤ Int.fract y := by
    rw [div_le_iff₀ (by positivity)]
    have hfl := Nat.floor_le hy0
    rw [hcell_eq] at hfl
    linarith
  have hfy_hi : Int.fract y < ((c : ℝ) + 1) / (16 : ℝ) ^ w := by
    rw [lt_div_iff₀ (by positivity)]
    have hfl := Nat.lt_floor_add_one ((16 : ℝ) ^ w * Int.fract y)
    rw [hcell_eq] at hfl
    linarith
  have hsh_err : |(16 : ℝ) ^ n * Real.pi - y| ≤ (16 : ℝ) ^ (L + m) * (4 / 15 : ℝ) ^ (k + 1) := by
    have h1 := abs_shifted_pi_sub_bbpAccelShadow_le N k d hk
    have hpow_le : (16 : ℝ) ^ d ≤ (16 : ℝ) ^ (L + m) :=
      pow_le_pow_right₀ (by norm_num) (le_of_lt hd_lt)
    exact le_trans h1 (mul_le_mul_of_nonneg_right hpow_le (by positivity))
  have htail_err : |(16 : ℝ) ^ n * Real.pi - bbpPartialSum n| ≤
      8 / (15 * (8 * (N : ℝ) + 9)) := by
    have hsplit : (16 : ℝ) ^ n * Real.pi - bbpPartialSum n = bbpTail n := by
      linarith [pow_mul_pi_eq_bbpPartialSum_add_bbpTail n]
    rw [hsplit]
    have htb := abs_bbpTail_le n
    have hN_le_n : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : N ≤ n)
    exact le_trans htb (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
  set δ := bbpPartialSum n - y
  have hδ_lt : |δ| < η := by
    have htri : |δ| ≤ |(16 : ℝ) ^ n * Real.pi - bbpPartialSum n| +
        |(16 : ℝ) ^ n * Real.pi - y| := by
      have : δ = ((16 : ℝ) ^ n * Real.pi - y) - ((16 : ℝ) ^ n * Real.pi - bbpPartialSum n) := by
        dsimp [δ]; ring
      rw [this]
      exact le_trans (abs_sub _ _) (by rw [add_comm])
    linarith
  have hδ_bounds := abs_lt.mp hδ_lt
  have ha_lt : a < Int.fract y + δ := by linarith
  have hb_gt : Int.fract y + δ < b := by linarith
  have hdecomp : bbpPartialSum n = (Int.fract y + δ) + ((⌊y⌋ : ℤ) : ℝ) := by
    dsimp [δ]
    linarith [Int.floor_add_fract y]
  rw [bbpRecurrence_succ_eq_fract_bbpPartialSum n, hdecomp, Int.fract_add_intCast,
    Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  exact ⟨ha_lt, hb_gt⟩

private lemma sixteen_mul_le_pow (m : ℕ) : 16 * m ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ m' =>
      rw [pow_succ]
      omega

private lemma bernoulli_one_add_pow (δ : ℝ) (hδ : 0 ≤ δ) (q : ℕ) :
    1 + (q : ℝ) * δ ≤ (1 + δ) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    push_cast
    rw [pow_succ]
    calc
      1 + ((q : ℝ) + 1) * δ
        ≤ 1 + (q : ℝ) * δ + δ + (q : ℝ) * δ ^ 2 := by
            nlinarith [Nat.cast_nonneg (α := ℝ) q, sq_nonneg δ]
      _ = (1 + (q : ℝ) * δ) * (1 + δ) := by ring
      _ ≤ (1 + δ) ^ q * (1 + δ) := mul_le_mul_of_nonneg_right ih (by linarith)

private lemma nat_lt_sixteen_pow (m : ℕ) : m < 16 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    omega

private lemma twentyfive_pow_ge (r : ℕ) : 1 + 24 * r ≤ 5 ^ (2 * r) := by
  have haux : 1 + 24 * r ≤ 25 ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ]
      have h1 : 1 ≤ 25 ^ r := Nat.one_le_pow r 25 (by norm_num)
      omega
  have h25 : 5 ^ (2 * r) = 25 ^ r := by rw [pow_mul]; norm_num
  rw [h25]
  exact haux

private lemma exists_interior_hex_cylinder {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ (w c : ℕ) (η : ℝ), 1 ≤ w ∧ c < 16 ^ w ∧ 0 < η ∧
      a + η ≤ (c : ℝ) / (16 : ℝ) ^ w ∧ ((c : ℝ) + 1) / (16 : ℝ) ^ w ≤ b - η := by
  let η : ℝ := (b - a) / 8
  have hη : 0 < η := by dsimp only [η]; linarith
  obtain ⟨w0, hw0_gt⟩ := exists_nat_gt (4 / (b - a))
  let w : ℕ := w0 + 1
  have hw_pos : 1 ≤ w := Nat.succ_le_succ (Nat.zero_le w0)
  have hw_gt : 4 / (b - a) < (w : ℝ) := by
    dsimp only [w]
    push_cast
    linarith
  have hw_inv : 1 / (16 : ℝ) ^ w < 2 * η := by
    have hlt2 : (w : ℝ) < (16 : ℝ) ^ w := by exact_mod_cast nat_lt_sixteen_pow w
    have hba : 0 < b - a := by linarith
    rw [div_lt_iff₀ (by positivity)]
    have h4 : 4 < (16 : ℝ) ^ w * (b - a) := (div_lt_iff₀ hba).mp (lt_trans hw_gt hlt2)
    dsimp only [η]
    linarith
  have ha2 : 0 ≤ (16 : ℝ) ^ w * (a + 2 * η) := mul_nonneg (by positivity) (by linarith)
  obtain ⟨c0, hc0_le, hc0_lt⟩ :
      ∃ c0 : ℕ, (c0 : ℝ) ≤ (16 : ℝ) ^ w * (a + 2 * η) ∧
        (16 : ℝ) ^ w * (a + 2 * η) < (c0 : ℝ) + 1 :=
    ⟨⌊(16 : ℝ) ^ w * (a + 2 * η)⌋₊, Nat.floor_le ha2, Nat.lt_floor_add_one _⟩
  let c : ℕ := c0 + 1
  have hc_lo : a + 2 * η < (c : ℝ) / (16 : ℝ) ^ w := by
    rw [lt_div_iff₀ (by positivity)]
    dsimp only [c]
    push_cast
    linarith
  have hc_hi : ((c : ℝ) + 1) / (16 : ℝ) ^ w < b - 2 * η := by
    have hdiv : ((c : ℝ) + 1) / (16 : ℝ) ^ w ≤ (a + 2 * η) + 2 * (1 / (16 : ℝ) ^ w) := by
      rw [div_le_iff₀ (by positivity)]
      dsimp only [c]
      push_cast
      have hrew : ((a + 2 * η) + 2 * (1 / (16 : ℝ) ^ w)) * (16 : ℝ) ^ w =
          (16 : ℝ) ^ w * (a + 2 * η) + 2 := by
        have hne : (16 : ℝ) ^ w ≠ 0 := by positivity
        field_simp
      linarith
    have hsum_eta : a + 2 * η + 2 * (2 * η) = b - 2 * η := by dsimp only [η]; ring
    linarith
  have hc_lt : c < 16 ^ w := by
    have h1 : ((c : ℝ) + 1) / (16 : ℝ) ^ w < 1 := by linarith
    have h16pos : (0 : ℝ) < (16 : ℝ) ^ w := by positivity
    have h2 : (c : ℝ) + 1 < (16 : ℝ) ^ w := (div_lt_one h16pos).mp h1
    have h3 : ((c + 1 : ℕ) : ℝ) < ((16 ^ w : ℕ) : ℝ) := by push_cast; exact h2
    have h4 : c + 1 < 16 ^ w := Nat.cast_lt.mp h3
    omega
  exact ⟨w, c, η, hw_pos, hc_lt, hη, by linarith, by linarith⟩

private lemma exists_exponent_and_threshold (w : ℕ) (hw : 1 ≤ w) :
    ∃ (ε γ : ℝ) (q₀ : ℕ), 0 < ε ∧ 1 < γ ∧ ((16 : ℝ) ^ w) ^ ε = γ ∧
      ((((16 : ℝ) ^ w) - 1) / (16 : ℝ) ^ w) * γ = 1 / γ ∧
      ∀ q ≥ q₀, 3 * γ * (1 / γ) ^ q < 1 := by
  have hBr16 : (16 : ℝ) ≤ (16 : ℝ) ^ w := by
    have h1 : 16 ≤ 16 ^ w := by
      calc 16 = 16 ^ 1 := by norm_num
        _ ≤ 16 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    exact_mod_cast h1
  set Br : ℝ := (16 : ℝ) ^ w
  have hlogB_pos : 0 < Real.log Br := Real.log_pos (by linarith)
  have hratio_gt1 : 1 < Br / (Br - 1) := (one_lt_div (by linarith)).mpr (by linarith)
  let ε : ℝ := Real.log (Br / (Br - 1)) / (2 * Real.log Br)
  have hε_pos : 0 < ε := div_pos (Real.log_pos hratio_gt1) (by linarith)
  let γ : ℝ := Br ^ ε
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos (by linarith) ε
  have hγ_sq : γ ^ 2 = Br / (Br - 1) := by
    change (Br ^ ε) ^ (2 : ℕ) = Br / (Br - 1)
    rw [← Real.rpow_natCast (Br ^ ε) 2, ← Real.rpow_mul (by linarith)]
    have hexp : ε * ((2 : ℕ) : ℝ) = Real.log (Br / (Br - 1)) / Real.log Br := by
      dsimp only [ε]; push_cast; field_simp
    rw [hexp, Real.rpow_def_of_pos (by linarith),
      mul_div_cancel₀ _ (ne_of_gt hlogB_pos), Real.exp_log (by linarith)]
  have hγ_gt1 : 1 < γ := by nlinarith [hγ_pos, hγ_sq, hratio_gt1]
  have hρ_mul_γ : ((Br - 1) / Br) * γ = 1 / γ := by
    have h1 : ((Br - 1) / Br) * γ ^ 2 = 1 := by
      rw [hγ_sq]
      field_simp [show Br - 1 ≠ 0 by linarith, show Br ≠ 0 by linarith]
    have hne : γ ≠ 0 := ne_of_gt hγ_pos
    calc ((Br - 1) / Br) * γ = (((Br - 1) / Br) * γ ^ 2) / γ := by field_simp
      _ = 1 / γ := by rw [h1]
  obtain ⟨q₀, hq0_gt⟩ := exists_nat_gt ((3 * γ) / (γ - 1))
  refine ⟨ε, γ, q₀, hε_pos, hγ_gt1, rfl, hρ_mul_γ, ?_⟩
  intro q hq
  have hbern := bernoulli_one_add_pow (γ - 1) (by linarith) q
  rw [show 1 + (γ - 1) = γ by ring] at hbern
  have hq_ge_r : (q₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h3γ_lt : 3 * γ < (q : ℝ) * (γ - 1) :=
    (div_lt_iff₀ (by linarith)).mp (lt_of_lt_of_le hq0_gt hq_ge_r)
  rw [one_div_pow]
  calc 3 * γ * (1 / γ ^ q) = (3 * γ) / γ ^ q := by ring
    _ < 1 := (div_lt_one (pow_pos hγ_pos q)).mpr (by linarith)

/-- **Asymptotic collision-complexity sufficiency for universal visitation (`V`):**
If for every `ε > 0` and `r₀ : ℕ` there exists `r ≥ r₀` such that the half-order `5`-adic
accelerated BBP shadow `R_{N, k}` (`N = (5^(2r) - 1) / 8`, `k = N / 2`, `L = N / 5`,
`H = 16 ^ Nat.log 16 L`) satisfies `ratHexNearCollisionCount R_{N, k} L H ≤ L ^ (1 + ε)`, then the
universal late open-interval visitation statement `V` holds unconditionally. -/
theorem bbpRecurrence_hitsOpenIntervals_late_of_subquadratic_collisions
    (hcoll : ∀ ε : ℝ, 0 < ε → ∀ r₀ : ℕ, ∃ r ≥ r₀,
      let N := (5 ^ (2 * r) - 1) / 8
      let k := N / 2
      let L := N / 5
      let H := 16 ^ Nat.log 16 L
      (ratHexNearCollisionCount (bbpAccelShadowRat N k) L H : ℝ) ≤ (L : ℝ) ^ (1 + ε)) :
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ N₀ : ℕ, ∃ n ≥ N₀, bbpRecurrence (n + 1) ∈ Set.Ioo a b := by
  intro a b ha hab hb N₀
  obtain ⟨w, c, η, hw_pos, hc_lt, hη, hc_lo, hc_hi⟩ := exists_interior_hex_cylinder ha hab hb
  obtain ⟨ε, γ, q₀, hε_pos, hγ_gt1, hBr_ε, hρ_mul_γ, hdecay⟩ :=
    exists_exponent_and_threshold w hw_pos
  obtain ⟨E_target, hEt_gt⟩ := exists_nat_gt (2 / η)
  let L_min : ℕ := max 1 (max (16 ^ (w * q₀)) (3 * E_target))
  let N_min : ℕ := max N₀ (5 * L_min + 5)
  obtain ⟨r, _hr_ge, hcoll_r⟩ := hcoll ε hε_pos (N_min + 2)
  dsimp only at hcoll_r
  let N := (5 ^ (2 * r) - 1) / 8
  let k := N / 2
  let L := N / 5
  let m := Nat.log 16 L
  have hN_ge : N_min ≤ N := by
    have h5pow := twentyfive_pow_ge r
    dsimp only [N]
    omega
  have hL_ge : L_min ≤ L := by dsimp only [L]; omega
  have hL_ge1 : 1 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_ge_pow : 16 ^ (w * q₀) ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL_ge)
  have hL_ge_3E : 3 * E_target ≤ L :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL_ge)
  have herr_r :
      (16 : ℝ) ^ (L + m) * (4 / 15 : ℝ) ^ (k + 1) + 8 / (15 * (8 * (N : ℝ) + 9)) < η := by
    have hm_le : 16 * m ≤ L :=
      le_trans (sixteen_mul_le_pow m) (Nat.pow_log_le_self 16 (by omega))
    have hexp_bound : 7 * (L + m) ≤ 3 * (k + 1) := by dsimp only [L, k]; omega
    have hcube :
        ((16 : ℝ) ^ (L + m) * (4 / 15 : ℝ) ^ (k + 1)) ^ 3 ≤ ((1 / 2 : ℝ) ^ (L / 3)) ^ 3 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have h1 : (4 / 15 : ℝ) ^ ((k + 1) * 3) ≤ (4 / 15 : ℝ) ^ (7 * (L + m)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h2 : (16 : ℝ) ^ ((L + m) * 3) * (4 / 15 : ℝ) ^ ((k + 1) * 3) ≤
          (16 : ℝ) ^ (3 * (L + m)) * (4 / 15 : ℝ) ^ (7 * (L + m)) := by
        rw [show (L + m) * 3 = 3 * (L + m) by ring]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (16 : ℝ) ^ (3 * (L + m)) * (4 / 15 : ℝ) ^ (7 * (L + m)) =
          ((16 : ℝ) ^ 3 * (4 / 15 : ℝ) ^ 7) ^ (L + m) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
      have h4 : ((16 : ℝ) ^ 3 * (4 / 15 : ℝ) ^ 7) ^ (L + m) ≤ (1 / 2 : ℝ) ^ (L + m) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) (L + m)
      have h5 : (1 / 2 : ℝ) ^ (L + m) ≤ (1 / 2 : ℝ) ^ (L / 3 * 3) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact le_trans h2 (by rw [h3]; exact le_trans h4 h5)
    have hsh_le_half : (16 : ℝ) ^ (L + m) * (4 / 15 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (L / 3) := by
      by_contra hgt
      have hgt' : (1 / 2 : ℝ) ^ (L / 3) < (16 : ℝ) ^ (L + m) * (4 / 15 : ℝ) ^ (k + 1) :=
        lt_of_not_ge hgt
      have hc_lt' : ((1 / 2 : ℝ) ^ (L / 3)) ^ 3 <
          ((16 : ℝ) ^ (L + m) * (4 / 15 : ℝ) ^ (k + 1)) ^ 3 :=
        pow_lt_pow_left₀ hgt' (by positivity) (by norm_num)
      linarith
    have hL3_ge : E_target ≤ L / 3 := by omega
    have hhalf_inv : (1 / 2 : ℝ) ^ (L / 3) < η / 2 := by
      have hpow2 : (E_target : ℝ) < (2 : ℝ) ^ (L / 3) := by
        have hb1 := bernoulli_one_add_pow 1 (by norm_num) (L / 3)
        have hEt : (E_target : ℝ) ≤ ((L / 3 : ℕ) : ℝ) := by exact_mod_cast hL3_ge
        norm_num at hb1
        linarith
      rw [one_div_pow 2 (L / 3), div_lt_iff₀ (by positivity)]
      have hmul_eta : 2 < (2 : ℝ) ^ (L / 3) * η :=
        (div_lt_iff₀ hη).mp (lt_trans hEt_gt hpow2)
      linarith
    have htail_lt : 8 / (15 * (8 * (N : ℝ) + 9)) < η / 2 := by
      have hN_ge_Et : E_target ≤ N := by dsimp only [L] at hL_ge_3E; omega
      have hN_gt : 2 / η < (N : ℝ) := lt_of_lt_of_le hEt_gt (by exact_mod_cast hN_ge_Et)
      have hmul_N : 2 < (N : ℝ) * η := (div_lt_iff₀ hη).mp hN_gt
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hcoll_nat :
      ((16 ^ w - 1) ^ (m / w) * 16 ^ (m % w)) *
        (L + 2 * ratHexNearCollisionCount (bbpAccelShadowRat N k) L (16 ^ m)) < L ^ 2 := by
    let q := m / w
    let rem := m % w
    let Br : ℝ := (16 : ℝ) ^ w
    have hBr_pos : 0 < Br := by positivity
    have hq_ge : q₀ ≤ q := by
      have hlog_ge : w * q₀ ≤ m := Nat.le_log_of_pow_le (by norm_num) hL_ge_pow
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hlog_ge)
    have hH_le_L : ((16 ^ m : ℕ) : ℝ) ≤ (L : ℝ) :=
      by exact_mod_cast Nat.pow_log_le_self 16 (by omega : L ≠ 0)
    have hL_lt_Bq1 : (L : ℝ) ≤ Br ^ (q + 1) := by
      have h1 : L < 16 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
      have hm_lt : m + 1 ≤ w * (q + 1) := by
        have hdiv := Nat.div_add_mod m w
        have hrem_lt : m % w < w := Nat.mod_lt m (by omega)
        dsimp only [q]
        nlinarith
      have h2 : L ≤ 16 ^ (w * (q + 1)) :=
        le_trans (le_of_lt h1) (Nat.pow_le_pow_right (by norm_num) hm_lt)
      have h3 : ((16 ^ (w * (q + 1)) : ℕ) : ℝ) = Br ^ (q + 1) := by
        dsimp only [Br]
        push_cast
        rw [pow_mul]
      rw [← h3]
      exact_mod_cast h2
    have hLε_le : (L : ℝ) ^ ε ≤ γ ^ (q + 1) := by
      calc (L : ℝ) ^ ε ≤ (Br ^ (q + 1)) ^ ε :=
            Real.rpow_le_rpow (Nat.cast_nonneg L) hL_lt_Bq1 (le_of_lt hε_pos)
        _ = (Br ^ ε) ^ (q + 1) := by
            rw [← Real.rpow_natCast Br (q + 1), ← Real.rpow_mul (le_of_lt hBr_pos),
              mul_comm ((q + 1 : ℕ) : ℝ) ε, Real.rpow_mul (le_of_lt hBr_pos), Real.rpow_natCast]
        _ = γ ^ (q + 1) := by rw [hBr_ε]
    have hcell_factor :
        (((16 ^ w - 1) ^ q * 16 ^ rem : ℕ) : ℝ) =
          ((16 ^ m : ℕ) : ℝ) * ((Br - 1) / Br) ^ q := by
      have h1w : 1 ≤ 16 ^ w := Nat.one_le_pow w 16 (by norm_num)
      have hsub_cast : ((16 ^ w - 1 : ℕ) : ℝ) = Br - 1 := by
        dsimp only [Br]
        rw [Nat.cast_sub h1w]
        push_cast
        rfl
      have hm_eq : ((16 ^ m : ℕ) : ℝ) = Br ^ q * (16 : ℝ) ^ rem := by
        push_cast
        dsimp only [Br, q, rem]
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [Nat.cast_mul, Nat.cast_pow, hsub_cast, Nat.cast_pow, Nat.cast_ofNat, hm_eq, div_pow]
      have hBr_ne : Br ^ q ≠ 0 := pow_ne_zero q (ne_of_gt hBr_pos)
      field_simp
    have hL1ε : (L : ℝ) ^ (1 + ε) = (L : ℝ) * (L : ℝ) ^ ε := by
      have hLpos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_ge1
      rw [Real.rpow_add hLpos_r, Real.rpow_one]
    have hLε_ge1 : 1 ≤ (L : ℝ) ^ ε :=
      Real.one_le_rpow (by exact_mod_cast hL_ge1) (le_of_lt hε_pos)
    have hsum_le :
        ((L + 2 * ratHexNearCollisionCount (bbpAccelShadowRat N k) L (16 ^ m) : ℕ) : ℝ) ≤
          3 * (L : ℝ) * (L : ℝ) ^ ε := by
      push_cast
      linarith [hcoll_r, hL1ε, mul_le_mul_of_nonneg_left hLε_ge1 (Nat.cast_nonneg L)]
    have hBr_sub_nonneg : 0 ≤ (Br - 1) / Br := by
      have h1 : (1 : ℝ) ≤ Br := by
        dsimp only [Br]
        exact one_le_pow₀ (by norm_num)
      exact div_nonneg (by linarith) (le_of_lt hBr_pos)
    have hreal_lt :
        ((((16 ^ w - 1) ^ q * 16 ^ rem) *
          (L + 2 * ratHexNearCollisionCount (bbpAccelShadowRat N k) L (16 ^ m)) : ℕ) : ℝ) <
        ((L ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, hcell_factor]
      have hstep1 :
          ((16 ^ m : ℕ) : ℝ) * ((Br - 1) / Br) ^ q *
            ((L + 2 * ratHexNearCollisionCount (bbpAccelShadowRat N k) L (16 ^ m) : ℕ) : ℝ) ≤
          (L : ℝ) * ((Br - 1) / Br) ^ q * (3 * (L : ℝ) * (L : ℝ) ^ ε) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right hH_le_L (pow_nonneg hBr_sub_nonneg q)
        · exact hsum_le
        · positivity
        · exact mul_nonneg (Nat.cast_nonneg L) (pow_nonneg hBr_sub_nonneg q)
      have hstep2 :
          (L : ℝ) * ((Br - 1) / Br) ^ q * (3 * (L : ℝ) * (L : ℝ) ^ ε) ≤
          (L : ℝ) ^ 2 * (3 * γ * (1 / γ) ^ q) := by
        have hmul_ε :
            (L : ℝ) * ((Br - 1) / Br) ^ q * (3 * (L : ℝ) * (L : ℝ) ^ ε) ≤
            (L : ℝ) * ((Br - 1) / Br) ^ q * (3 * (L : ℝ) * γ ^ (q + 1)) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_left hLε_le (by positivity)
          · exact mul_nonneg (Nat.cast_nonneg L) (pow_nonneg hBr_sub_nonneg q)
        have hrew_γ :
            (L : ℝ) * ((Br - 1) / Br) ^ q * (3 * (L : ℝ) * γ ^ (q + 1)) =
            (L : ℝ) ^ 2 * (3 * γ * (((Br - 1) / Br) * γ) ^ q) := by
          rw [pow_succ, mul_pow]
          ring
        rw [hrew_γ] at hmul_ε
        dsimp only [Br] at hmul_ε
        rw [hρ_mul_γ] at hmul_ε
        exact hmul_ε
      have hL2_pos : 0 < (L : ℝ) ^ 2 := by
        have : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_ge1
        positivity
      calc
        ((16 ^ m : ℕ) : ℝ) * ((Br - 1) / Br) ^ q *
            ((L + 2 * ratHexNearCollisionCount (bbpAccelShadowRat N k) L (16 ^ m) : ℕ) : ℝ)
          ≤ (L : ℝ) ^ 2 * (3 * γ * (1 / γ) ^ q) := le_trans hstep1 hstep2
        _ < (L : ℝ) ^ 2 * 1 := mul_lt_mul_of_pos_left (hdecay q hq_ge) hL2_pos
        _ = ((L ^ 2 : ℕ) : ℝ) := by push_cast; ring
    exact_mod_cast hreal_lt
  obtain ⟨n, hn_ge_N, _, hn_mem⟩ :=
    bbpRecurrence_visit_of_ratHexNearCollisionCount_lt N k L w m c a b η
      (by dsimp only [k]; omega) hc_lt ha hb hc_lo hc_hi herr_r hcoll_nat
  exact ⟨n, le_trans (le_max_left _ _) (le_trans hN_ge hn_ge_N), hn_mem⟩

/-! ## Part 2: Linear-form top-octave pole survival, `(33, 16, 257)` witness, and Euler–Beta step -/

private lemma not_prime_dvd_add_den {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den) : ¬ p ∣ (q₁ + q₂).den :=
  fun h => (hp.dvd_mul.mp (dvd_trans h (Rat.add_den_dvd q₁ q₂))).elim h₁ h₂

private lemma not_prime_dvd_sub_den {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den) : ¬ p ∣ (q₁ - q₂).den := by
  rw [sub_eq_add_neg]
  exact not_prime_dvd_add_den hp h₁ (by simpa only [Rat.neg_den] using h₂)

private lemma not_prime_dvd_mul_den {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den) : ¬ p ∣ (q₁ * q₂).den :=
  fun h => (hp.dvd_mul.mp (dvd_trans h (Rat.mul_den_dvd q₁ q₂))).elim h₁ h₂

private lemma not_prime_dvd_sum_den {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (f : ι → ℚ) (hf : ∀ i ∈ s, ¬ p ∣ (f i).den) : ¬ p ∣ (∑ i ∈ s, f i).den := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [hp.not_dvd_one]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact not_prime_dvd_add_den hp (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma prime_dvd_add_den_iff_of_not_dvd_right {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₂ : ¬ p ∣ q₂.den) : p ∣ (q₁ + q₂).den ↔ p ∣ q₁.den := by
  constructor
  · intro h
    by_contra h₁
    exact not_prime_dvd_add_den hp h₁ h₂ h
  · intro h₁
    by_contra h
    have heq : q₁ = (q₁ + q₂) - q₂ := by ring
    rw [heq] at h₁
    exact not_prime_dvd_sub_den hp h h₂ h₁

private lemma not_prime_dvd_int_div_nat_den {p d : ℕ} (hp : p.Prime) (a : ℤ) (hd : ¬ p ∣ d) :
    ¬ p ∣ ((a : ℚ) / (d : ℚ)).den := by
  by_cases hd0 : d = 0
  · subst hd0
    simp at hd
  · have hmul : ((a : ℚ) / (d : ℚ)) = (a : ℚ) * ((d : ℚ)⁻¹) := div_eq_mul_inv _ _
    rw [hmul]
    apply not_prime_dvd_mul_den hp (by simp [hp.not_dvd_one])
    have hinv : ((d : ℚ)⁻¹).den ∣ d := by
      have h1 : ((d : ℚ)⁻¹) = Rat.divInt 1 (d : ℤ) := by
        rw [Rat.divInt_eq_div]
        push_cast
        simp
      rw [h1, Rat.den_divInt 1 (d : ℤ)]
      have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
      simp only [hd_ne, ↓reduceIte]
      have hna : (d : ℤ).natAbs = d := rfl
      rw [hna]
      exact Nat.div_dvd_of_dvd (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (d : ℤ) 1))
    exact fun h => hd (dvd_trans h hinv)

private lemma prime_dvd_int_div_prime_den_iff {p : ℕ} (hp : p.Prime) (a : ℤ) :
    p ∣ ((a : ℚ) / (p : ℚ)).den ↔ ¬ (p : ℤ) ∣ a := by
  constructor
  · intro hdvd hpa
    obtain ⟨z, rfl⟩ := hpa
    have heq : (((p : ℤ) * z : ℤ) : ℚ) / (p : ℚ) = (z : ℚ) := by
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      push_cast
      exact mul_div_cancel_left₀ (z : ℚ) hp0
    rw [heq, Rat.den_intCast] at hdvd
    exact hp.not_dvd_one hdvd
  · intro hndvd
    have hcop : Nat.Coprime p a.natAbs := by
      refine hp.coprime_iff_not_dvd.mpr ?_
      intro hpn
      exact hndvd (Int.natCast_dvd.mpr hpn)
    have hdiv : ((a : ℚ) / (p : ℚ)) = Rat.divInt a (p : ℤ) := by
      rw [Rat.divInt_eq_div]
      push_cast
      rfl
    rw [hdiv, Rat.den_divInt a (p : ℤ)]
    have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    simp only [hp_ne, ↓reduceIte]
    have hgcd : (p : ℤ).gcd a = 1 := by
      change Nat.gcd p a.natAbs = 1
      exact hcop.gcd_eq_one
    have hna : (p : ℤ).natAbs = p := rfl
    rw [hna, hgcd, Nat.div_one]

/-- Integer coefficient `F_k(t) = ∑_{j=0}^{min(k,t)} (-1)^j C(k, j) 16^(t - j)` multiplying
`A(N - t)` in `∇^k S_N`. -/
@[expose] def bbpBackwardLinearCoeff (k t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (min k t + 1), (-1 : ℤ) ^ j * (Nat.choose k j : ℤ) * (16 : ℤ) ^ (t - j)

/-- Explicit linear-form decomposition `∇^k S_N = ∑_{m=0}^N F_k(N - m) A(m)` for `k ≤ N`. -/
theorem bbpBackwardDiffRat_eq_linearForm (N k : ℕ) (hk : k ≤ N) :
    bbpBackwardDiffRat N k =
      ∑ m ∈ Finset.range (N + 1), (bbpBackwardLinearCoeff k (N - m) : ℚ) * bbpCoeffRat m := by
  unfold bbpBackwardDiffRat bbpPartialSumRat
  have hexpand (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
      (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) *
        (∑ m ∈ Finset.range (N - j + 1), (16 : ℚ) ^ (N - j - m) * bbpCoeffRat m) =
      ∑ m ∈ Finset.range (N + 1),
        (if j ≤ N - m then
          (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) * (16 : ℚ) ^ (N - m - j) * bbpCoeffRat m
        else 0) := by
    have _hjk : j ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hk
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : (Finset.range (N + 1)).filter (fun m => j ≤ N - m) =
        Finset.range (N - j + 1) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
    apply Finset.sum_congr rfl
    intro m hm
    have _hmj : m ≤ N - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [show N - j - m = N - m - j by omega]
    ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  have _hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← Finset.sum_filter]
  have hfilt2 : (Finset.range (k + 1)).filter (fun j => j ≤ N - m) =
      Finset.range (min k (N - m) + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt2]
  unfold bbpBackwardLinearCoeff
  push_cast
  rw [Finset.sum_mul]

/-- Exact top-octave `{1, 5} mod 8` prime survival criterion: for `N ≥ 1`, `k ≤ N`, and any prime
`p ∈ (4N + 3, 8N + 5]` with `p % 8 ∈ {1, 5}`, `p` divides `(bbpAccelShadowRat N k).den` if and
only if `p` does not divide `bbpBackwardLinearCoeff k (N - p / 8)`. -/
theorem topOctave_prime_dvd_bbpAccelShadowRat_den_iff (N k p : ℕ)
    (hN : 1 ≤ N) (hk : k ≤ N) (hp : p.Prime)
    (hlo : 4 * N + 3 < p) (hhi : p ≤ 8 * N + 5) (hmod : p % 8 = 1 ∨ p % 8 = 5) :
    p ∣ (bbpAccelShadowRat N k).den ↔
      ¬ (p : ℤ) ∣ bbpBackwardLinearCoeff k (N - p / 8) := by
  have hp8 : 8 ≤ p := lt_of_le_of_lt (by omega : 7 ≤ 4 * N + 3) hlo
  have hp_not_2 : p ≠ 2 := by linarith
  have hp_not_3 : p ≠ 3 := by linarith
  have hp_not_5 : p ≠ 5 := by linarith
  have hp_ndvd_15k : ¬ p ∣ 15 ^ k := by
    intro h
    have hp15 : p ∣ 15 := hp.dvd_of_dvd_pow h
    have hp35 : p ∣ 3 * 5 := by simpa using hp15
    rcases hp.dvd_mul.mp hp35 with h3 | h5
    · have := Nat.le_of_dvd (by norm_num) h3; linarith
    · have := Nat.le_of_dvd (by norm_num) h5; linarith
  have hp_ndvd_16k : ¬ (p : ℤ) ∣ (16 : ℤ) ^ k := by
    intro h
    have hnat : p ∣ 16 ^ k := Int.natCast_dvd_natCast.mp (by simpa using h)
    have hp16 : p ∣ 2 ^ 4 := by simpa using hp.dvd_of_dvd_pow hnat
    have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hp16
    exact hp_not_2 (le_antisymm (Nat.le_of_dvd (by norm_num) hp2) hp.two_le)
  let mp := p / 8
  have hmp_le : mp ≤ N := by dsimp [mp]; omega
  have hmp_mem : mp ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have hno_even (m : ℕ) (hm : m ≤ N) :
      ¬ p ∣ (8 * m + 4) ∧ ¬ p ∣ (8 * m + 6) := by
    constructor
    · intro h
      have h1 : p ∣ 4 * (2 * m + 1) := by simpa [show 4 * (2 * m + 1) = 8 * m + 4 by ring] using h
      rcases hp.dvd_mul.mp h1 with h4 | h2m
      · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa : p ∣ 2 ^ 2)
        have := Nat.le_of_dvd (by norm_num) hp2; linarith
      · have := Nat.le_of_dvd (by omega) h2m; linarith
    · intro h
      have h1 : p ∣ 2 * (4 * m + 3) := by simpa [show 2 * (4 * m + 3) = 8 * m + 6 by ring] using h
      rcases hp.dvd_mul.mp h1 with h2 | h4m
      · have := Nat.le_of_dvd (by norm_num) h2; linarith
      · have := Nat.le_of_dvd (by omega) h4m; linarith
  have hodd_dvd_eq (m r : ℕ) (hm : m ≤ N) (hr : r = 1 ∨ r = 5) (hd : p ∣ 8 * m + r) :
      8 * m + r = p := by
    obtain ⟨t, ht⟩ := hd
    have hpos_lhs : 1 ≤ 8 * m + r := by rcases hr with rfl | rfl <;> omega
    have ht_pos : 1 ≤ t := by
      by_contra ht0
      have : t = 0 := by omega
      rw [this, mul_zero] at ht
      omega
    have ht_le1 : t ≤ 1 := by
      by_contra ht2
      have : 2 ≤ t := by omega
      have hge : p * 2 ≤ p * t := Nat.mul_le_mul_left p this
      have hle_lhs : 8 * m + r ≤ 8 * N + 5 := by rcases hr with rfl | rfl <;> omega
      linarith
    have ht1 : t = 1 := by omega
    rw [ht1, mul_one] at ht
    exact ht
  let scale : ℚ := (16 / 15 : ℚ) ^ k
  have hscale_eq : scale = ((16 ^ k : ℤ) : ℚ) / ((15 ^ k : ℕ) : ℚ) := by
    dsimp [scale]; push_cast; rw [div_pow]
  have hscale_den : ¬ p ∣ scale.den := by
    rw [hscale_eq]
    exact not_prime_dvd_int_div_nat_den hp (16 ^ k) hp_ndvd_15k
  have hcoeff_other (m : ℕ) (hm_mem : m ∈ (Finset.range (N + 1)).erase mp) :
      ¬ p ∣ (scale * ((bbpBackwardLinearCoeff k (N - m) : ℚ) * bbpCoeffRat m)).den := by
    rcases Finset.mem_erase.mp hm_mem with ⟨hm_ne, hm_r⟩
    have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_r)
    apply not_prime_dvd_mul_den hp hscale_den
    apply not_prime_dvd_mul_den hp (by simp [hp.not_dvd_one])
    have hnd1 : ¬ p ∣ 8 * m + 1 := by
      intro h; have heq := hodd_dvd_eq m 1 hm_le (Or.inl rfl) h; dsimp [mp] at hm_ne; omega
    have hnd5 : ¬ p ∣ 8 * m + 5 := by
      intro h; have heq := hodd_dvd_eq m 5 hm_le (Or.inr rfl) h; dsimp [mp] at hm_ne; omega
    obtain ⟨hnd4, hnd6⟩ := hno_even m hm_le
    have hrew : bbpCoeffRat m =
        ((4 : ℤ) : ℚ) / ((8 * m + 1 : ℕ) : ℚ) -
        ((2 : ℤ) : ℚ) / ((8 * m + 4 : ℕ) : ℚ) -
        ((1 : ℤ) : ℚ) / ((8 * m + 5 : ℕ) : ℚ) -
        ((1 : ℤ) : ℚ) / ((8 * m + 6 : ℕ) : ℚ) := by
      unfold bbpCoeffRat; push_cast; ring
    rw [hrew]
    exact not_prime_dvd_sub_den hp
      (not_prime_dvd_sub_den hp
        (not_prime_dvd_sub_den hp
          (not_prime_dvd_int_div_nat_den hp 4 hnd1)
          (not_prime_dvd_int_div_nat_den hp 2 hnd4))
        (not_prime_dvd_int_div_nat_den hp 1 hnd5))
      (not_prime_dvd_int_div_nat_den hp 1 hnd6)
  have hshadow_split :
      bbpAccelShadowRat N k =
        scale * ((bbpBackwardLinearCoeff k (N - mp) : ℚ) * bbpCoeffRat mp) +
        ∑ m ∈ (Finset.range (N + 1)).erase mp,
          scale * ((bbpBackwardLinearCoeff k (N - m) : ℚ) * bbpCoeffRat m) := by
    unfold bbpAccelShadowRat
    rw [bbpBackwardDiffRat_eq_linearForm N k hk, ← Finset.add_sum_erase _ _ hmp_mem, mul_add,
      Finset.mul_sum]
  rw [hshadow_split,
    prime_dvd_add_den_iff_of_not_dvd_right hp (not_prime_dvd_sum_den hp _ _ hcoeff_other)]
  obtain ⟨hnd4_mp, hnd6_mp⟩ := hno_even mp hmp_le
  set F_val : ℤ := bbpBackwardLinearCoeff k (N - mp)
  rcases hmod with hmod1 | hmod5
  · have hp_eq : 8 * mp + 1 = p := by dsimp [mp]; omega
    have hnd5_mp : ¬ p ∣ 8 * mp + 5 := by
      rw [show 8 * mp + 5 = p + 4 by omega]
      intro h
      have h4 : p ∣ 4 := (Nat.dvd_add_right (dvd_refl p)).mp h
      have := Nat.le_of_dvd (by norm_num) h4; linarith
    have hterm_split :
        scale * ((F_val : ℚ) * bbpCoeffRat mp) =
          (((4 * (16 : ℤ) ^ k * F_val : ℤ) : ℚ) / (p : ℚ)) * (1 / ((15 ^ k : ℕ) : ℚ)) +
          scale * ((F_val : ℚ) *
            (-((2 : ℤ) : ℚ) / ((8 * mp + 4 : ℕ) : ℚ) -
              ((1 : ℤ) : ℚ) / ((8 * mp + 5 : ℕ) : ℚ) -
              ((1 : ℤ) : ℚ) / ((8 * mp + 6 : ℕ) : ℚ))) := by
      unfold bbpCoeffRat
      rw [hscale_eq, show (8 : ℚ) * (mp : ℚ) + 1 = (p : ℚ) by exact_mod_cast hp_eq]
      push_cast
      ring
    have htail_nd :
        ¬ p ∣ (scale * ((F_val : ℚ) *
          (-((2 : ℤ) : ℚ) / ((8 * mp + 4 : ℕ) : ℚ) -
            ((1 : ℤ) : ℚ) / ((8 * mp + 5 : ℕ) : ℚ) -
            ((1 : ℤ) : ℚ) / ((8 * mp + 6 : ℕ) : ℚ)))).den := by
      apply not_prime_dvd_mul_den hp hscale_den
      apply not_prime_dvd_mul_den hp (by simp [hp.not_dvd_one])
      have hneg2 : -((2 : ℤ) : ℚ) / ((8 * mp + 4 : ℕ) : ℚ) =
          ((-2 : ℤ) : ℚ) / ((8 * mp + 4 : ℕ) : ℚ) := by push_cast; ring
      rw [hneg2]
      exact not_prime_dvd_sub_den hp
        (not_prime_dvd_sub_den hp
          (not_prime_dvd_int_div_nat_den hp (-2) hnd4_mp)
          (not_prime_dvd_int_div_nat_den hp 1 hnd5_mp))
        (not_prime_dvd_int_div_nat_den hp 1 hnd6_mp)
    rw [hterm_split, prime_dvd_add_den_iff_of_not_dvd_right hp htail_nd]
    constructor
    · intro hdvd hF_dvd
      obtain ⟨z, hz⟩ := hF_dvd
      have hrew_int :
          (((4 * (16 : ℤ) ^ k * F_val : ℤ) : ℚ) / (p : ℚ)) * (1 / ((15 ^ k : ℕ) : ℚ)) =
            ((4 * (16 : ℤ) ^ k * z : ℤ) : ℚ) / ((15 ^ k : ℕ) : ℚ) := by
        rw [hz]
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        push_cast
        field_simp
      rw [hrew_int] at hdvd
      exact not_prime_dvd_int_div_nat_den hp _ hp_ndvd_15k hdvd
    · intro hF_ndvd
      by_contra hnot_dvd
      have hrecover :
          (((4 * (16 : ℤ) ^ k * F_val : ℤ) : ℚ) / (p : ℚ)) =
            ((((4 * (16 : ℤ) ^ k * F_val : ℤ) : ℚ) / (p : ℚ)) * (1 / ((15 ^ k : ℕ) : ℚ))) *
              (((15 ^ k : ℕ) : ℤ) : ℚ) := by
        have h15_ne : ((15 ^ k : ℕ) : ℚ) ≠ 0 := by positivity
        push_cast
        field_simp
      have hnot_main : ¬ p ∣ (((4 * (16 : ℤ) ^ k * F_val : ℤ) : ℚ) / (p : ℚ)).den := by
        rw [hrecover]
        exact not_prime_dvd_mul_den hp hnot_dvd (by simp [hp.not_dvd_one])
      have hp_dvd_prod : (p : ℤ) ∣ 4 * (16 : ℤ) ^ k * F_val := by
        by_contra hnd
        exact hnot_main ((prime_dvd_int_div_prime_den_iff hp _).mpr hnd)
      have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hp_prime_int.dvd_mul.mp hp_dvd_prod with h416 | hF
      · rcases hp_prime_int.dvd_mul.mp h416 with h4 | h16
        · have h4nat : p ∣ 4 := Int.natCast_dvd_natCast.mp (by simpa using h4)
          have := Nat.le_of_dvd (by norm_num) h4nat; linarith
        · exact hp_ndvd_16k h16
      · exact hF_ndvd hF
  · have hp_eq : 8 * mp + 5 = p := by dsimp [mp]; omega
    have hnd1_mp : ¬ p ∣ 8 * mp + 1 := by
      intro h
      have h4 : p ∣ 4 := by
        have hadd : (8 * mp + 1) + 4 = p := by omega
        have hd : p ∣ (8 * mp + 1) + 4 := hadd ▸ dvd_refl p
        exact (Nat.dvd_add_right h).mp hd
      have := Nat.le_of_dvd (by norm_num) h4; linarith
    have hterm_split :
        scale * ((F_val : ℚ) * bbpCoeffRat mp) =
          (((-1 * (16 : ℤ) ^ k * F_val : ℤ) : ℚ) / (p : ℚ)) * (1 / ((15 ^ k : ℕ) : ℚ)) +
          scale * ((F_val : ℚ) *
            (((4 : ℤ) : ℚ) / ((8 * mp + 1 : ℕ) : ℚ) -
              ((2 : ℤ) : ℚ) / ((8 * mp + 4 : ℕ) : ℚ) -
              ((1 : ℤ) : ℚ) / ((8 * mp + 6 : ℕ) : ℚ))) := by
      unfold bbpCoeffRat
      rw [hscale_eq, show (8 : ℚ) * (mp : ℚ) + 5 = (p : ℚ) by exact_mod_cast hp_eq]
      push_cast
      ring
    have htail_nd :
        ¬ p ∣ (scale * ((F_val : ℚ) *
          (((4 : ℤ) : ℚ) / ((8 * mp + 1 : ℕ) : ℚ) -
            ((2 : ℤ) : ℚ) / ((8 * mp + 4 : ℕ) : ℚ) -
            ((1 : ℤ) : ℚ) / ((8 * mp + 6 : ℕ) : ℚ)))).den := by
      apply not_prime_dvd_mul_den hp hscale_den
      apply not_prime_dvd_mul_den hp (by simp [hp.not_dvd_one])
      exact not_prime_dvd_sub_den hp
        (not_prime_dvd_sub_den hp
          (not_prime_dvd_int_div_nat_den hp 4 hnd1_mp)
          (not_prime_dvd_int_div_nat_den hp 2 hnd4_mp))
        (not_prime_dvd_int_div_nat_den hp 1 hnd6_mp)
    rw [hterm_split, prime_dvd_add_den_iff_of_not_dvd_right hp htail_nd]
    constructor
    · intro hdvd hF_dvd
      obtain ⟨z, hz⟩ := hF_dvd
      have hrew_int :
          (((-1 * (16 : ℤ) ^ k * F_val : ℤ) : ℚ) / (p : ℚ)) * (1 / ((15 ^ k : ℕ) : ℚ)) =
            ((-1 * (16 : ℤ) ^ k * z : ℤ) : ℚ) / ((15 ^ k : ℕ) : ℚ) := by
        rw [hz]
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        push_cast
        field_simp
      rw [hrew_int] at hdvd
      exact not_prime_dvd_int_div_nat_den hp _ hp_ndvd_15k hdvd
    · intro hF_ndvd
      by_contra hnot_dvd
      have hrecover :
          (((-1 * (16 : ℤ) ^ k * F_val : ℤ) : ℚ) / (p : ℚ)) =
            ((((-1 * (16 : ℤ) ^ k * F_val : ℤ) : ℚ) / (p : ℚ)) * (1 / ((15 ^ k : ℕ) : ℚ))) *
              (((15 ^ k : ℕ) : ℤ) : ℚ) := by
        have h15_ne : ((15 ^ k : ℕ) : ℚ) ≠ 0 := by positivity
        push_cast
        field_simp
      have hnot_main : ¬ p ∣ (((-1 * (16 : ℤ) ^ k * F_val : ℤ) : ℚ) / (p : ℚ)).den := by
        rw [hrecover]
        exact not_prime_dvd_mul_den hp hnot_dvd (by simp [hp.not_dvd_one])
      have hp_dvd_prod : (p : ℤ) ∣ -1 * (16 : ℤ) ^ k * F_val := by
        by_contra hnd
        exact hnot_main ((prime_dvd_int_div_prime_den_iff hp _).mpr hnd)
      have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hp_prime_int.dvd_mul.mp hp_dvd_prod with h116 | hF
      · rcases hp_prime_int.dvd_mul.mp h116 with h1 | h16
        · have h1nat : p ∣ 1 := Int.natCast_dvd.mp (dvd_neg.mpr (by simpa using h1))
          exact hp.not_dvd_one h1nat
        · exact hp_ndvd_16k h16
      · exact hF_ndvd hF

/-- Explicit half-order sporadic top-octave pole cancellation: at `N = 33`, `k = 33 / 2 = 16`, the
top-octave `1 mod 8` prime `p = 257 = 8 * 32 + 1 ∈ (135, 269]` vanishes in `F_16(1) = 0` and does
not divide `(bbpAccelShadowRat 33 16).den`. -/
theorem bbpAccelShadowRat_halfOrder_vanishing_witness :
    Nat.Prime 257 ∧ 4 * 33 + 3 < 257 ∧ 257 ≤ 8 * 33 + 5 ∧ 257 % 8 = 1 ∧
      bbpBackwardLinearCoeff (33 / 2) (33 - 257 / 8) = 0 ∧
      ¬ 257 ∣ (bbpAccelShadowRat 33 (33 / 2)).den := by
  have hp : Nat.Prime 257 := by norm_num
  have hF0 : bbpBackwardLinearCoeff (33 / 2) (33 - 257 / 8) = 0 := by decide
  refine ⟨hp, by decide, by decide, by decide, hF0, ?_⟩
  rw [topOctave_prime_dvd_bbpAccelShadowRat_den_iff 33 (33 / 2) 257
    (by decide) (by decide) hp (by decide) (by decide) (Or.inl (by decide)), hF0]
  exact not_not.mpr (dvd_zero (257 : ℤ))

/-- Exact Euler–Beta step identity: subtracting adjacent accelerated shadows `R_{N, k+1} - R_{N, k}`
(`k < N`) cancels `1 / (16 - x^8)` identically, leaving a polynomial Euler–Beta integral supported
exclusively on `[N - k, N]`. -/
theorem bbpAccelShadow_succ_sub_eq_integral (N k : ℕ) (hk : k < N) :
    (bbpAccelShadowRat N (k + 1) : ℝ) - (bbpAccelShadowRat N k : ℝ) =
      (-1 : ℝ) ^ k * ((16 : ℝ) ^ k / (15 : ℝ) ^ (k + 1)) *
        ∫ x in (0 : ℝ)..1,
          x ^ (8 * (N - k)) * (1 - x ^ 8) ^ k * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) := by
  have hrew_diff :
      (bbpAccelShadowRat N (k + 1) : ℝ) - (bbpAccelShadowRat N k : ℝ) =
        ((16 : ℝ) ^ N * Real.pi - (bbpAccelShadowRat N k : ℝ)) -
          ((16 : ℝ) ^ N * Real.pi - (bbpAccelShadowRat N (k + 1) : ℝ)) := by ring
  rw [hrew_diff, bbpAccelShadow_error_eq_integral N k (le_of_lt hk),
    bbpAccelShadow_error_eq_integral N (k + 1) hk]
  let g0 : ℝ → ℝ := fun x =>
    (16 / 15 : ℝ) ^ k * (-1 : ℝ) ^ k *
      (x ^ (8 * (N - k) + 8) * (1 - x ^ 8) ^ k *
        (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8))
  let g1 : ℝ → ℝ := fun x =>
    (16 / 15 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) *
      (x ^ (8 * (N - (k + 1)) + 8) * (1 - x ^ 8) ^ (k + 1) *
        (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8))
  have hint_gen (m r : ℕ) :
      IntervalIntegrable
        (fun x : ℝ =>
          x ^ m * (1 - x ^ 8) ^ r * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8))
        MeasureTheory.volume 0 1 := by
    have hnum_cont : Continuous (fun x : ℝ =>
        x ^ m * (1 - x ^ 8) ^ r * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5)) :=
      ((continuous_pow m).mul ((continuous_const.sub (continuous_pow 8)).pow r)).mul
        (((continuous_const.sub (continuous_const.mul (continuous_pow 3))).sub
          (continuous_pow 4)).sub (continuous_pow 5))
    have hden_cont : Continuous (fun x : ℝ => (16 : ℝ) - x ^ 8) :=
      continuous_const.sub (continuous_pow 8)
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num)]
    apply ContinuousOn.div hnum_cont.continuousOn hden_cont.continuousOn
    intro x hx
    linarith [pow_le_one₀ hx.1 hx.2 (n := 8)]
  have hg0 : IntervalIntegrable g0 MeasureTheory.volume 0 1 :=
    (hint_gen (8 * (N - k) + 8) k).const_mul _
  have hg1 : IntervalIntegrable g1 MeasureTheory.volume 0 1 :=
    (hint_gen (8 * (N - (k + 1)) + 8) (k + 1)).const_mul _
  rw [← intervalIntegral.integral_const_mul ((16 / 15 : ℝ) ^ k * (-1 : ℝ) ^ k),
    ← intervalIntegral.integral_const_mul ((16 / 15 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1))]
  change (∫ x in (0 : ℝ)..1, g0 x) - (∫ x in (0 : ℝ)..1, g1 x) = _
  rw [← intervalIntegral.integral_sub hg0 hg1,
    ← intervalIntegral.integral_const_mul ((-1 : ℝ) ^ k * ((16 : ℝ) ^ k / (15 : ℝ) ^ (k + 1)))]
  refine intervalIntegral.integral_congr ?_
  intro x hx
  rw [Set.uIcc_of_le (by norm_num)] at hx
  dsimp only [g0, g1]
  have hden_ne : (16 : ℝ) - x ^ 8 ≠ 0 := by
    have h8 := pow_le_one₀ hx.1 hx.2 (n := 8)
    linarith
  have hexp0 : x ^ (8 * (N - k) + 8) = x ^ (8 * (N - k)) * x ^ 8 := pow_add _ _ _
  have hexp1 : 8 * (N - (k + 1)) + 8 = 8 * (N - k) := by omega
  rw [hexp0, hexp1, div_pow, div_pow, pow_succ (16 : ℝ) k, pow_succ (15 : ℝ) k,
    pow_succ (-1 : ℝ) k, pow_succ (1 - x ^ 8) k]
  have h15_ne : (15 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [hden_ne, h15_ne]
  ring

private lemma bbpAccelShadow_error_integral_pos (N k : ℕ) :
    0 < ∫ x in (0 : ℝ)..1,
      x ^ (8 * (N - k) + 8) * (1 - x ^ 8) ^ k *
        (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8) := by
  let g : ℝ → ℝ := fun x =>
    x ^ (8 * (N - k) + 8) * (1 - x ^ 8) ^ k *
      (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8)
  have hnum_cont : Continuous (fun x : ℝ =>
      x ^ (8 * (N - k) + 8) * (1 - x ^ 8) ^ k * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5)) :=
    ((continuous_pow (8 * (N - k) + 8)).mul
      ((continuous_const.sub (continuous_pow 8)).pow k)).mul
      (((continuous_const.sub (continuous_const.mul (continuous_pow 3))).sub
        (continuous_pow 4)).sub (continuous_pow 5))
  have hden_cont : Continuous (fun x : ℝ => (16 : ℝ) - x ^ 8) :=
    continuous_const.sub (continuous_pow 8)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    apply ContinuousOn.div hnum_cont.continuousOn hden_cont.continuousOn
    intro x hx
    linarith [pow_le_one₀ hx.1 hx.2 (n := 8)]
  apply intervalIntegral.integral_pos (by norm_num) hg_cont
  · intro x hx
    dsimp [g]
    have hx0 : 0 ≤ x := le_of_lt hx.1
    have hx1 : x ≤ 1 := hx.2
    have h8 : x ^ 8 ≤ 1 := pow_le_one₀ hx0 hx1
    have h3 : x ^ 3 ≤ 1 := pow_le_one₀ hx0 hx1
    have h4 : x ^ 4 ≤ 1 := pow_le_one₀ hx0 hx1
    have h5 : x ^ 5 ≤ 1 := pow_le_one₀ hx0 hx1
    exact div_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg hx0 _) (pow_nonneg (by linarith) _)) (by linarith))
      (by linarith)
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp [g]
    exact div_pos
      (mul_pos (mul_pos (by positivity) (pow_pos (by norm_num) k)) (by norm_num))
      (by norm_num)

/-- Even-order accelerated shadows strictly underestimate `16^N * π` (`k ≤ N`). -/
theorem bbpAccelShadow_lt_pow_mul_pi_of_even (N k : ℕ) (hk : k ≤ N) (heven : Even k) :
    (bbpAccelShadowRat N k : ℝ) < (16 : ℝ) ^ N * Real.pi := by
  have herr := bbpAccelShadow_error_eq_integral N k hk
  rw [heven.neg_one_pow, mul_one] at herr
  have hpos : 0 < (16 / 15 : ℝ) ^ k *
      ∫ x in (0 : ℝ)..1,
        x ^ (8 * (N - k) + 8) * (1 - x ^ 8) ^ k *
          (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8) :=
    mul_pos (by positivity) (bbpAccelShadow_error_integral_pos N k)
  linarith

/-- Odd-order accelerated shadows strictly overestimate `16^N * π` (`k ≤ N`). -/
theorem pow_mul_pi_lt_bbpAccelShadow_of_odd (N k : ℕ) (hk : k ≤ N) (hodd : Odd k) :
    (16 : ℝ) ^ N * Real.pi < (bbpAccelShadowRat N k : ℝ) := by
  have herr := bbpAccelShadow_error_eq_integral N k hk
  rw [hodd.neg_one_pow] at herr
  have hpos : 0 < (16 / 15 : ℝ) ^ k *
      ∫ x in (0 : ℝ)..1,
        x ^ (8 * (N - k) + 8) * (1 - x ^ 8) ^ k *
          (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8) :=
    mul_pos (by positivity) (bbpAccelShadow_error_integral_pos N k)
  linarith

/-! ## Part 3: Null-BBP (`4 C`) top-octave local isomorphism and maximal collision collapse -/

/-- Normalized order-`k` backward-difference shadow `R_{N,k}^(4C)` of the null-BBP series
`4 C(n)`. -/
@[expose] def nullBBPAccelShadowRat (N k : ℕ) : ℚ :=
  (16 / 15 : ℚ) ^ k *
    ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (Nat.choose k j : ℚ) *
      nullBBPFourPartialSumRat (N - j)

private lemma bbpPartialSumRat_sub_nullBBPFourPartialSumRat (m : ℕ) :
    bbpPartialSumRat m - nullBBPFourPartialSumRat m = mirrorBBPPartialSumRat m := by
  unfold bbpPartialSumRat nullBBPFourPartialSumRat mirrorBBPPartialSumRat
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_sub, bbpCoeffRat_sub_nullBBPFourRat j]

/-- Top-octave `1 mod 4` (`{1, 5} mod 8`) local isomorphism: no prime `p > 4N + 3` with
`p % 4 = 1` divides the reduced denominator of `R_{N,k}^(A) - R_{N,k}^(4C)` (`N ≥ 1`, `k ≤ N`). -/
theorem not_prime_dvd_bbp_sub_nullBBP_accelShadow_den (N k p : ℕ)
    (hN : 1 ≤ N) (hk : k ≤ N) (hp : p.Prime) (hlo : 4 * N + 3 < p) (hmod : p % 4 = 1) :
    ¬ p ∣ (bbpAccelShadowRat N k - nullBBPAccelShadowRat N k).den := by
  have _hk : k ≤ N := hk
  have hp8 : 8 ≤ p := lt_of_le_of_lt (by omega : 7 ≤ 4 * N + 3) hlo
  have hp_ndvd_15k : ¬ p ∣ 15 ^ k := by
    intro h
    rcases hp.dvd_mul.mp (by simpa using hp.dvd_of_dvd_pow h : p ∣ 3 * 5) with h3 | h5
    · have := Nat.le_of_dvd (by norm_num) h3; linarith
    · have := Nat.le_of_dvd (by norm_num) h5; linarith
  have hdiff :
      bbpAccelShadowRat N k - nullBBPAccelShadowRat N k =
        (((16 ^ k : ℤ) : ℚ) / ((15 ^ k : ℕ) : ℚ)) *
          ∑ j ∈ Finset.range (k + 1),
            ((-1 : ℤ) ^ j * (Nat.choose k j : ℤ) : ℚ) * mirrorBBPPartialSumRat (N - j) := by
    unfold bbpAccelShadowRat bbpBackwardDiffRat nullBBPAccelShadowRat
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    · push_cast; rw [div_pow]
    · apply Finset.sum_congr rfl
      intro j _
      rw [← mul_sub, bbpPartialSumRat_sub_nullBBPFourPartialSumRat (N - j)]
      push_cast
      rfl
  rw [hdiff]
  apply not_prime_dvd_mul_den hp (not_prime_dvd_int_div_nat_den hp _ hp_ndvd_15k)
  apply not_prime_dvd_sum_den hp
  intro j _
  apply not_prime_dvd_mul_den hp
  · have hcast : (((-1 : ℤ) ^ j * (Nat.choose k j : ℤ) : ℤ) : ℚ) =
        ((-1 : ℤ) ^ j * (Nat.choose k j : ℤ) : ℚ) := by push_cast; rfl
    rw [← hcast, Rat.den_intCast]
    exact hp.not_dvd_one
  · exact not_prime_dvd_mirrorBBPPartialSumRat_den_of_top_octave_one_mod_four
      (N - j) p hp (by omega) hmod

/-- Actual BBP `R_{N,k}` and Null BBP `R_{N,k}^(4C)` share identical pole survival at every
top-octave `1 mod 4` prime `p > 4N + 3` (`N ≥ 1`, `k ≤ N`). -/
theorem prime_dvd_bbpAccelShadowRat_den_iff_nullBBP (N k p : ℕ)
    (hN : 1 ≤ N) (hk : k ≤ N) (hp : p.Prime) (hlo : 4 * N + 3 < p) (hmod : p % 4 = 1) :
    p ∣ (bbpAccelShadowRat N k).den ↔ p ∣ (nullBBPAccelShadowRat N k).den := by
  have hnd := not_prime_dvd_bbp_sub_nullBBP_accelShadow_den N k p hN hk hp hlo hmod
  have heq : bbpAccelShadowRat N k =
      nullBBPAccelShadowRat N k + (bbpAccelShadowRat N k - nullBBPAccelShadowRat N k) := by ring
  conv_lhs => rw [heq]
  exact prime_dvd_add_den_iff_of_not_dvd_right hp hnd

private lemma alternating_binomial_pow_real (y : ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * y ^ (k - j)) =
      (y - 1) ^ k := by
  have h := add_pow (-1 : ℝ) y k
  rw [show (-1 : ℝ) + y = y - 1 by ring] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Exponential collapse of the null-BBP accelerated shadow: `|R_{N,k}^(4C)| ≤ (1 / 2) * (4 / 15)^k`
for all `2 * k ≤ N + 1`. -/
theorem abs_nullBBPAccelShadow_le (N k : ℕ) (hk : 2 * k ≤ N + 1) :
    |(nullBBPAccelShadowRat N k : ℝ)| ≤ (1 / 2 : ℝ) * (4 / 15 : ℝ) ^ k := by
  have _hkN : k ≤ N := by omega
  have hker_cont : ContinuousOn nullBBPKernel (Set.Icc 0 1) := by
    unfold nullBBPKernel
    have hnum : Continuous (fun z : ℝ => z ^ 2 - 4 * z + 2) :=
      ((continuous_pow 2).sub (continuous_const.mul continuous_id)).add continuous_const
    have hden : Continuous (fun z : ℝ => 2 * (2 - z ^ 2) * (z ^ 2 - 2 * z + 2)) :=
      (continuous_const.mul (continuous_const.sub (continuous_pow 2))).mul
        (((continuous_pow 2).sub (continuous_const.mul continuous_id)).add continuous_const)
    apply ContinuousOn.div hnum.continuousOn hden.continuousOn
    intro z hz
    have h1 : 1 ≤ 2 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have h2 : 1 ≤ z ^ 2 - 2 * z + 2 := by nlinarith [sq_nonneg (z - 1)]
    nlinarith
  have hint_j (j : ℕ) :
      IntervalIntegrable
        (fun z : ℝ => (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
          (z ^ (8 * (N - j) + 8) * (-nullBBPKernel z)))
        MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num)]
    exact continuousOn_const.mul
      (((continuous_pow (8 * (N - j) + 8)).continuousOn).mul hker_cont.neg)
  have hrep :
      (nullBBPAccelShadowRat N k : ℝ) =
        (16 / 15 : ℝ) ^ k * (-1 : ℝ) ^ k *
          ∫ z in (0 : ℝ)..1, z ^ (8 * (N - k) + 8) * (1 - z ^ 8) ^ k * (-nullBBPKernel z) := by
    have hsum_int :
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (nullBBPFourPartialSumRat (N - j) : ℝ)) =
        (-1 : ℝ) ^ k *
          ∫ z in (0 : ℝ)..1, z ^ (8 * (N - k) + 8) * (1 - z ^ 8) ^ k * (-nullBBPKernel z) := by
      have hterm (j : ℕ) :
          (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (nullBBPFourPartialSumRat (N - j) : ℝ) =
            ∫ z in (0 : ℝ)..1,
              (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
                (z ^ (8 * (N - j) + 8) * (-nullBBPKernel z)) := by
        rw [nullBBPFourPartialSum_eq_integral, ← intervalIntegral.integral_const_mul]
      rw [Finset.sum_congr rfl (fun j _ => hterm j),
        ← intervalIntegral.integral_finsetSum (fun j _ => hint_j j),
        ← intervalIntegral.integral_const_mul ((-1 : ℝ) ^ k)]
      apply intervalIntegral.integral_congr
      intro z _
      dsimp only
      have hpt :
          (∑ j ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
              (z ^ (8 * (N - j) + 8) * (-nullBBPKernel z))) =
          (z ^ (8 * (N - k) + 8) * (-nullBBPKernel z)) *
            (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
              (z ^ 8) ^ (k - j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have _hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpow : z ^ (8 * (N - j) + 8) = z ^ (8 * (N - k) + 8) * (z ^ 8) ^ (k - j) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
        rw [hpow]
        ring
      rw [hpt, alternating_binomial_pow_real (z ^ 8) k]
      have hsign : (z ^ 8 - 1) ^ k = (-1 : ℝ) ^ k * (1 - z ^ 8) ^ k := by
        rw [← mul_pow]; congr 1; ring
      rw [hsign]
      ring
    unfold nullBBPAccelShadowRat
    push_cast
    rw [hsum_int, ← mul_assoc]
  rw [hrep, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16 / 15)]
  have hker_abs : ∀ z ∈ Set.Icc (0 : ℝ) 1, |-nullBBPKernel z| ≤ 1 / 2 := by
    intro z hz
    rw [abs_neg]
    unfold nullBBPKernel
    have hden_pos : 0 < 2 * (2 - z ^ 2) * (z ^ 2 - 2 * z + 2) := by
      have h1 : 1 ≤ 2 - z ^ 2 := by nlinarith [hz.1, hz.2]
      have h2 : 1 ≤ z ^ 2 - 2 * z + 2 := by nlinarith [sq_nonneg (z - 1)]
      nlinarith
    have habs_num : |z ^ 2 - 4 * z + 2| ≤ (2 - z ^ 2) * (z ^ 2 - 2 * z + 2) := by
      rw [abs_le]
      constructor
      · have : 0 ≤ (1 - z) * (6 - 2 * z - z ^ 2 + z ^ 3) :=
          mul_nonneg (by linarith [hz.2]) (by nlinarith [hz.1, hz.2, pow_nonneg hz.1 3])
        nlinarith
      · have : 0 ≤ (2 - z ^ 2) + z ^ 3 * (2 - z) :=
          add_nonneg (by nlinarith [hz.1, hz.2])
            (mul_nonneg (pow_nonneg hz.1 3) (by linarith [hz.2]))
        nlinarith
    rw [abs_div, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos (by norm_num)]
    linarith
  have hint_norm :
      ‖∫ z in (0 : ℝ)..1, z ^ (8 * (N - k) + 8) * (1 - z ^ 8) ^ k * (-nullBBPKernel z)‖ ≤
        ((1 / 4 : ℝ) ^ k * (1 / 2)) * |1 - (0 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro z hz
    rw [Set.uIoc_of_le (by norm_num)] at hz
    have hz0 : 0 ≤ z := le_of_lt hz.1
    have hz1 : z ≤ 1 := hz.2
    have h8_0 : 0 ≤ z ^ 8 := pow_nonneg hz0 8
    have h8_1 : z ^ 8 ≤ 1 := pow_le_one₀ hz0 hz1
    have hpow_mono : z ^ (8 * (N - k) + 8) ≤ (z ^ 8) ^ k := by
      rw [show 8 * (N - k) + 8 = 8 * (N - k + 1) by omega, pow_mul]
      exact pow_le_pow_of_le_one h8_0 h8_1 (by omega)
    have hprod_quarter : (z ^ 8) ^ k * (1 - z ^ 8) ^ k ≤ (1 / 4 : ℝ) ^ k := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (mul_nonneg h8_0 (by linarith))
      nlinarith [sq_nonneg (z ^ 8 - 1 / 2)]
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (pow_nonneg hz0 _) (pow_nonneg (by linarith) _))]
    calc
      (z ^ (8 * (N - k) + 8) * (1 - z ^ 8) ^ k) * |-nullBBPKernel z|
        ≤ ((z ^ 8) ^ k * (1 - z ^ 8) ^ k) * (1 / 2) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_right hpow_mono (pow_nonneg (by linarith) k)
            · exact hker_abs z ⟨hz0, hz1⟩
            · exact abs_nonneg _
            · exact mul_nonneg (pow_nonneg h8_0 k) (pow_nonneg (by linarith) k)
      _ ≤ (1 / 4 : ℝ) ^ k * (1 / 2) :=
            mul_le_mul_of_nonneg_right hprod_quarter (by norm_num)
  rw [Real.norm_eq_abs] at hint_norm
  have hint_abs :
      |∫ z in (0 : ℝ)..1, z ^ (8 * (N - k) + 8) * (1 - z ^ 8) ^ k * (-nullBBPKernel z)| ≤
        (1 / 4 : ℝ) ^ k * (1 / 2) := by
    rw [sub_zero, abs_one, mul_one] at hint_norm
    exact hint_norm
  calc
    (16 / 15 : ℝ) ^ k *
        |∫ z in (0 : ℝ)..1, z ^ (8 * (N - k) + 8) * (1 - z ^ 8) ^ k * (-nullBBPKernel z)|
      ≤ (16 / 15 : ℝ) ^ k * ((1 / 4 : ℝ) ^ k * (1 / 2)) :=
          mul_le_mul_of_nonneg_left hint_abs (by positivity)
    _ = (1 / 2 : ℝ) * ((16 / 15 : ℝ) * (1 / 4)) ^ k := by rw [mul_pow]; ring
    _ = (1 / 2 : ℝ) * (4 / 15 : ℝ) ^ k := by norm_num

private lemma card_refl_symm_eq_add_two_mul_lt (L : ℕ) (P : Fin L → Fin L → Prop)
    [DecidablePred (fun p : Fin L × Fin L => P p.1 p.2)]
    (hrefl : ∀ i, P i i) (hsymm : ∀ i j, P i j → P j i) :
    ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => P p.1 p.2)).card =
      L + 2 * ((Finset.univ : Finset (Fin L × Fin L)).filter
        (fun p => p.1 < p.2 ∧ P p.1 p.2)).card := by
  let allPairs := (Finset.univ : Finset (Fin L × Fin L)).filter (fun p => P p.1 p.2)
  let diag := (Finset.univ : Finset (Fin L × Fin L)).filter (fun p => p.1 = p.2)
  let ltPairs := (Finset.univ : Finset (Fin L × Fin L)).filter (fun p => p.1 < p.2 ∧ P p.1 p.2)
  let gtPairs := (Finset.univ : Finset (Fin L × Fin L)).filter (fun p => p.2 < p.1 ∧ P p.1 p.2)
  have hpart : allPairs = diag ∪ (ltPairs ∪ gtPairs) := by
    ext ⟨i, j⟩
    simp only [allPairs, diag, ltPairs, gtPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · constructor
      · intro h; exact Or.inr (Or.inl ⟨hlt, h⟩)
      · rintro (h1 | (h2 | h3))
        · omega
        · exact h2.2
        · omega
    · exact ⟨fun _ => Or.inl rfl, fun _ => hrefl i⟩
    · constructor
      · intro h; exact Or.inr (Or.inr ⟨hgt, h⟩)
      · rintro (h1 | (h2 | h3))
        · omega
        · omega
        · exact h3.2
  have hdisj1 : Disjoint diag (ltPairs ∪ gtPairs) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    have heq : i = j := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with hlt | hgt
    · have : i < j := (Finset.mem_filter.mp hlt).2.1; omega
    · have : j < i := (Finset.mem_filter.mp hgt).2.1; omega
  have hdisj2 : Disjoint ltPairs gtPairs := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    have : i < j := (Finset.mem_filter.mp h1).2.1
    have : j < i := (Finset.mem_filter.mp h2).2.1
    omega
  have hdiag_eq : diag = Finset.univ.image (fun i : Fin L => (i, i)) := by
    ext ⟨i, j⟩
    simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; subst h; exact ⟨i, rfl⟩
    · rintro ⟨k, hk⟩; rcases Prod.mk.inj hk with ⟨rfl, rfl⟩; rfl
  have hcard_diag : diag.card = L := by
    rw [hdiag_eq, Finset.card_image_of_injective _ (fun i j h => (Prod.mk.inj h).1),
      Finset.card_fin]
  have hcard_gt : gtPairs.card = ltPairs.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨i, j⟩ h
      rcases (Finset.mem_filter.mp h).2 with ⟨hgt, hp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hsymm i j hp⟩
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      dsimp at h1 h2
      subst h1 h2
      rfl
    · intro ⟨i, j⟩ h
      rcases (Finset.mem_filter.mp h).2 with ⟨hlt, hp⟩
      exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hsymm i j hp⟩, rfl⟩
  change allPairs.card = _
  rw [hpart, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
    hcard_diag, hcard_gt]
  ring

private lemma card_strictPairs_eq (L : ℕ) :
    ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => p.1 < p.2)).card =
      L * (L - 1) / 2 := by
  let ltPairs := (Finset.univ : Finset (Fin L × Fin L)).filter (fun p => p.1 < p.2)
  have hsum : L * L = L + 2 * ltPairs.card := by
    have hgen := card_refl_symm_eq_add_two_mul_lt L (fun _ _ => True)
      (fun _ => trivial) (fun _ _ h => h)
    simp only [Finset.filter_true, and_true] at hgen
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hgen
    exact hgen
  cases L with
  | zero =>
    change ltPairs.card = 0
    omega
  | succ m =>
    change ltPairs.card = (m + 1) * m / 2
    have h2 : 2 * ltPairs.card = (m + 1) * m := by nlinarith
    omega

/-- Any rational `R` with `16^L * |R| ≤ 1 / (2 * H)` (`H > 0`) undergoes complete pair collision
`ratHexNearCollisionCount R L H = L * (L - 1) / 2`. -/
theorem ratHexNearCollisionCount_eq_choose_two_of_abs_le (R : ℚ) (L H : ℕ) (hH : 0 < H)
    (hsmall : (16 : ℝ) ^ L * |(R : ℝ)| ≤ 1 / (2 * (H : ℝ))) :
    ratHexNearCollisionCount R L H = L * (L - 1) / 2 := by
  have hall (p : Fin L × Fin L) (hlt : p.1 < p.2) :
      ratCircleNorm ((16 : ℚ) ^ (p.2 : ℕ) * R - (16 : ℚ) ^ (p.1 : ℕ) * R) ≤ 1 / (H : ℚ) := by
    set q : ℚ := (16 : ℚ) ^ (p.2 : ℕ) * R - (16 : ℚ) ^ (p.1 : ℕ) * R
    have hqr_abs : |(q : ℝ)| ≤ 1 / (H : ℝ) := by
      have hcast : (q : ℝ) = (16 : ℝ) ^ (p.2 : ℕ) * (R : ℝ) - (16 : ℝ) ^ (p.1 : ℕ) * (R : ℝ) := by
        dsimp [q]; push_cast; rfl
      have hp1 : (16 : ℝ) ^ (p.1 : ℕ) ≤ (16 : ℝ) ^ L :=
        pow_le_pow_right₀ (by norm_num) (le_of_lt p.1.isLt)
      have hp2 : (16 : ℝ) ^ (p.2 : ℕ) ≤ (16 : ℝ) ^ L :=
        pow_le_pow_right₀ (by norm_num) (le_of_lt p.2.isLt)
      rw [hcast]
      calc
        |(16 : ℝ) ^ (p.2 : ℕ) * (R : ℝ) - (16 : ℝ) ^ (p.1 : ℕ) * (R : ℝ)|
          ≤ |(16 : ℝ) ^ (p.2 : ℕ) * (R : ℝ)| + |(16 : ℝ) ^ (p.1 : ℕ) * (R : ℝ)| := abs_sub _ _
        _ = (16 : ℝ) ^ (p.2 : ℕ) * |(R : ℝ)| + (16 : ℝ) ^ (p.1 : ℕ) * |(R : ℝ)| := by
            rw [abs_mul, abs_mul,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (16 : ℝ) ^ (p.2 : ℕ)),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (16 : ℝ) ^ (p.1 : ℕ))]
        _ ≤ (16 : ℝ) ^ L * |(R : ℝ)| + (16 : ℝ) ^ L * |(R : ℝ)| :=
            add_le_add (mul_le_mul_of_nonneg_right hp2 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hp1 (abs_nonneg _))
        _ ≤ 1 / (2 * (H : ℝ)) + 1 / (2 * (H : ℝ)) := add_le_add hsmall hsmall
        _ = 1 / (H : ℝ) := by ring
    have hq_abs : |q| ≤ 1 / (H : ℚ) := by
      have : ((|q| : ℚ) : ℝ) ≤ ((1 / (H : ℚ) : ℚ) : ℝ) := by push_cast; exact hqr_abs
      exact_mod_cast this
    have h1H_le1 : (1 : ℚ) / (H : ℚ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast hH) (Nat.cast_nonneg H)
    have hbounds := abs_le.mp hq_abs
    unfold ratCircleNorm
    by_cases hq0 : 0 ≤ q
    · by_cases hq1 : q = 1
      · rw [hq1, Int.fract_one]
        exact le_trans (min_le_left _ _) (by positivity)
      · have hq_lt1 : q < 1 := lt_of_le_of_ne (by linarith) hq1
        rw [Int.fract_eq_self.mpr ⟨hq0, hq_lt1⟩]
        exact le_trans (min_le_left _ _) hbounds.2
    · have hq_neg : q < 0 := lt_of_not_ge hq0
      have hfr : Int.fract q = 1 + q := by
        have hrew : q = (1 + q) + ((-1 : ℤ) : ℚ) := by push_cast; ring
        conv_lhs => rw [hrew]
        rw [Int.fract_add_intCast]
        exact Int.fract_eq_self.mpr ⟨by linarith [hbounds.1, h1H_le1], by linarith [hq_neg]⟩
      exact le_trans (min_le_right _ _) (by linarith)
  unfold ratHexNearCollisionCount
  have hfilt :
      ((Finset.univ : Finset (Fin L × Fin L)).filter
        (fun p => p.1 < p.2 ∧
          ratCircleNorm ((16 : ℚ) ^ (p.2 : ℕ) * R - (16 : ℚ) ^ (p.1 : ℕ) * R) ≤ 1 / (H : ℚ))) =
      (Finset.univ : Finset (Fin L × Fin L)).filter (fun p => p.1 < p.2) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    exact hall p
  rw [hfilt, card_strictPairs_eq]

/-- Complete `100%` quadratic collision collapse for Null BBP `R_{N,k}^(4C)` whenever
`16^L * (4 / 15)^k ≤ 1 / H` (`2k ≤ N + 1`, `H > 0`), despite identical top-octave `1 mod 4`
prime pole survival to actual BBP `R_{N,k}`. -/
theorem nullBBPAccelShadow_all_pairs_collide (N k L H : ℕ)
    (hk : 2 * k ≤ N + 1) (hH : 0 < H)
    (hscale : (16 : ℝ) ^ L * (4 / 15 : ℝ) ^ k ≤ 1 / (H : ℝ)) :
    ratHexNearCollisionCount (nullBBPAccelShadowRat N k) L H = L * (L - 1) / 2 := by
  apply ratHexNearCollisionCount_eq_choose_two_of_abs_le _ L H hH
  have habs := abs_nullBBPAccelShadow_le N k hk
  calc
    (16 : ℝ) ^ L * |(nullBBPAccelShadowRat N k : ℝ)|
      ≤ (16 : ℝ) ^ L * ((1 / 2 : ℝ) * (4 / 15 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
    _ = (1 / 2 : ℝ) * ((16 : ℝ) ^ L * (4 / 15 : ℝ) ^ k) := by ring
    _ ≤ (1 / 2 : ℝ) * (1 / (H : ℝ)) := mul_le_mul_of_nonneg_left hscale (by norm_num)
    _ = 1 / (2 * (H : ℝ)) := by ring

/-! ## Part 4: `ZMod M` neighbor-shift domination and `5^s` chord-slope first moment -/

/-- Count of pairs `0 ≤ i < j < L` whose residues `v : Fin L → ZMod M` differ by an integer step
`d ∈ [-K, K]` modulo `M`. -/
@[expose] def modNearCollisionCount (M L K : ℕ) (v : Fin L → ZMod M) : ℕ :=
  ((Finset.univ : Finset (Fin L × Fin L)).filter
    (fun p => p.1 < p.2 ∧
      ∃ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), v p.2 - v p.1 = (d : ZMod M))).card

/-- Discrete neighbor-shift Cauchy–Schwarz bound on `ZMod M`:
`2 * modNearCollisionCount M L K v ≤ (2 * K + 1) * (L + 2 * strictCollisionCount L v)`. -/
theorem two_mul_modNearCollisionCount_le (M L K : ℕ) [NeZero M] (v : Fin L → ZMod M) :
    2 * modNearCollisionCount M L K v ≤
      (2 * K + 1) * (L + 2 * strictCollisionCount L v) := by
  classical
  let mult : ZMod M → ℕ := fun u => (Finset.univ.filter (fun i : Fin L => v i = u)).card
  have hsum_sq : (∑ u : ZMod M, mult u ^ 2) = L + 2 * strictCollisionCount L v := by
    have hdiag :
        (∑ u : ZMod M, mult u ^ 2) =
          ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => v p.1 = v p.2)).card := by
      have hprod (u : ZMod M) :
          mult u ^ 2 =
            ((Finset.univ : Finset (Fin L × Fin L)).filter
              (fun p => v p.1 = u ∧ v p.2 = u)).card := by
        dsimp [mult]
        rw [sq, ← Finset.card_product]
        congr 1
        ext ⟨i, j⟩
        simp
      have hdisj_u :
          ((Finset.univ : Finset (ZMod M)) : Set (ZMod M)).PairwiseDisjoint
            (fun u => (Finset.univ : Finset (Fin L × Fin L)).filter
              (fun p => v p.1 = u ∧ v p.2 = u)) := by
        intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        exact hne ((Finset.mem_filter.mp hp₁).2.1.symm.trans (Finset.mem_filter.mp hp₂).2.1)
      simp_rw [hprod]
      rw [← Finset.card_biUnion hdisj_u]
      congr 1
      ext ⟨i, j⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨u, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨v i, rfl, h.symm⟩⟩
    rw [hdiag,
      card_refl_symm_eq_add_two_mul_lt L (fun i j => v i = v j)
        (fun _ => rfl) (fun _ _ h => h.symm)]
    unfold strictCollisionCount
    rw [Finset.univ_product_univ]
  have hshift_le (d : ℤ) :
      ((Finset.univ : Finset (Fin L × Fin L)).filter
        (fun p => v p.2 - v p.1 = (d : ZMod M))).card ≤ L + 2 * strictCollisionCount L v := by
    have hfiber :
        ((Finset.univ : Finset (Fin L × Fin L)).filter
          (fun p => v p.2 - v p.1 = (d : ZMod M))).card =
        ∑ u : ZMod M, mult u * mult (u + (d : ZMod M)) := by
      have hprod (u : ZMod M) :
          mult u * mult (u + (d : ZMod M)) =
            ((Finset.univ : Finset (Fin L × Fin L)).filter
              (fun p => v p.1 = u ∧ v p.2 = u + (d : ZMod M))).card := by
        dsimp [mult]
        rw [← Finset.card_product]
        congr 1
        ext ⟨i, j⟩
        simp
      have hdisj_d :
          ((Finset.univ : Finset (ZMod M)) : Set (ZMod M)).PairwiseDisjoint
            (fun u => (Finset.univ : Finset (Fin L × Fin L)).filter
              (fun p => v p.1 = u ∧ v p.2 = u + (d : ZMod M))) := by
        intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        exact hne ((Finset.mem_filter.mp hp₁).2.1.symm.trans (Finset.mem_filter.mp hp₂).2.1)
      simp_rw [hprod]
      rw [← Finset.card_biUnion hdisj_d]
      congr 1
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h
        exact ⟨v i, rfl, by rw [← h]; ring⟩
      · rintro ⟨u, rfl, hj⟩
        rw [hj]
        ring
    rw [hfiber, ← hsum_sq]
    have h2 :
        2 * (∑ u : ZMod M, mult u * mult (u + (d : ZMod M))) ≤
          (∑ u : ZMod M, mult u ^ 2) + (∑ u : ZMod M, mult (u + (d : ZMod M)) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro u _
      have hsq : 0 ≤ ((mult u : ℤ) - (mult (u + (d : ZMod M)) : ℤ)) ^ 2 := sq_nonneg _
      zify
      nlinarith
    have htrans_eq :
        (∑ u : ZMod M, mult (u + (d : ZMod M)) ^ 2) = ∑ u : ZMod M, mult u ^ 2 :=
      Fintype.sum_equiv (Equiv.addRight (d : ZMod M)) _ _ (fun _ => rfl)
    rw [htrans_eq] at h2
    omega
  let nearLt := (Finset.univ : Finset (Fin L × Fin L)).filter
    (fun p => p.1 < p.2 ∧ ∃ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), v p.2 - v p.1 = (d : ZMod M))
  let nearGt := (Finset.univ : Finset (Fin L × Fin L)).filter
    (fun p => p.2 < p.1 ∧ ∃ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), v p.2 - v p.1 = (d : ZMod M))
  have hdisj : Disjoint nearLt nearGt := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    have : i < j := (Finset.mem_filter.mp h1).2.1
    have : j < i := (Finset.mem_filter.mp h2).2.1
    omega
  have hsymm : nearGt.card = nearLt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨i, j⟩ h
      rcases (Finset.mem_filter.mp h).2 with ⟨hgt, d, hd_mem, hd_eq⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, -d, ?_, ?_⟩
      · rw [Finset.mem_Icc] at hd_mem ⊢; omega
      · push_cast; rw [← hd_eq]; ring
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      dsimp at h1 h2
      subst h1 h2
      rfl
    · intro ⟨i, j⟩ h
      rcases (Finset.mem_filter.mp h).2 with ⟨hlt, d, hd_mem, hd_eq⟩
      refine ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, -d, ?_, ?_⟩, rfl⟩
      · rw [Finset.mem_Icc] at hd_mem ⊢; omega
      · push_cast; rw [← hd_eq]; ring
  have hunion_sub :
      nearLt ∪ nearGt ⊆
        (Finset.Icc (-(K : ℤ)) (K : ℤ)).biUnion
          (fun d => (Finset.univ : Finset (Fin L × Fin L)).filter
            (fun p => v p.2 - v p.1 = (d : ZMod M))) := by
    intro p hp
    rw [Finset.mem_biUnion]
    rcases Finset.mem_union.mp hp with h1 | h2
    · rcases (Finset.mem_filter.mp h1).2.2 with ⟨d, hd, heq⟩
      exact ⟨d, hd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
    · rcases (Finset.mem_filter.mp h2).2.2 with ⟨d, hd, heq⟩
      exact ⟨d, hd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
  have hcard_Icc : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
    rw [Int.card_Icc]
    omega
  calc
    2 * modNearCollisionCount M L K v = nearLt.card + nearGt.card := by
      change 2 * nearLt.card = _
      rw [hsymm]
      ring
    _ = (nearLt ∪ nearGt).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ ((Finset.Icc (-(K : ℤ)) (K : ℤ)).biUnion
          (fun d => (Finset.univ : Finset (Fin L × Fin L)).filter
            (fun p => v p.2 - v p.1 = (d : ZMod M)))).card := Finset.card_le_card hunion_sub
    _ ≤ ∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          ((Finset.univ : Finset (Fin L × Fin L)).filter
            (fun p => v p.2 - v p.1 = (d : ZMod M))).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (L + 2 * strictCollisionCount L v) :=
          Finset.sum_le_sum (fun d _ => hshift_le d)
    _ = (2 * K + 1) * (L + 2 * strictCollisionCount L v) := by
          rw [Finset.sum_const, hcard_Icc, smul_eq_mul]

/-- Exact integer `5`-adic chord abscissa `x_i = (16^i - 1) / 5`. -/
@[expose] def fiveAdicChordX (i : ℕ) : ℕ :=
  (16 ^ i - 1) / 5

/-- Chord-slope collision count `C(c)` on `(ZMod (5^s))^2` for ordinate sequence `b` along slope
`-c` (`b_i + c * x_i = b_j + c * x_j`). -/
@[expose] def chordSlopeCollisionCount (s L : ℕ) (b : Fin L → ZMod (5 ^ s))
    (c : ZMod (5 ^ s)) : ℕ :=
  strictCollisionCount L (fun i => b i + c * (fiveAdicChordX (i : ℕ) : ZMod (5 ^ s)))

private lemma five_dvd_sixteen_pow_sub_one (i : ℕ) : 5 ∣ 16 ^ i - 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨k, hk⟩ := ih
    have _h1 : 1 ≤ 16 ^ i := Nat.one_le_pow i 16 (by norm_num)
    refine ⟨16 * k + 3, ?_⟩
    rw [pow_succ']
    omega

private lemma five_mul_fiveAdicChordX (i : ℕ) : 5 * fiveAdicChordX i = 16 ^ i - 1 :=
  Nat.mul_div_cancel' (five_dvd_sixteen_pow_sub_one i)

private lemma multiplicity_five_chordX_sub {i j : ℕ} (hij : i < j) :
    multiplicity 5 (fiveAdicChordX j - fiveAdicChordX i) = multiplicity 5 (j - i) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  set h := j - i
  have hh0 : h ≠ 0 := by omega
  have h1i : 1 ≤ 16 ^ i := Nat.one_le_pow i 16 (by norm_num)
  have _h1j : 1 ≤ 16 ^ j := Nat.one_le_pow j 16 (by norm_num)
  have hdiff5 : 5 * (fiveAdicChordX j - fiveAdicChordX i) = 16 ^ i * (16 ^ h - 1) := by
    have hj_eq : j = i + h := by omega
    have hpow : 16 ^ j = 16 ^ i * 16 ^ h := by rw [hj_eq, pow_add]
    have h5j := five_mul_fiveAdicChordX j
    have h5i := five_mul_fiveAdicChordX i
    have hsub : 5 * (fiveAdicChordX j - fiveAdicChordX i) =
        5 * fiveAdicChordX j - 5 * fiveAdicChordX i :=
      Nat.mul_sub_left_distrib 5 _ _
    rw [hsub, h5j, h5i, hpow]
    have _h1h : 1 ≤ 16 ^ h := Nat.one_le_pow h 16 (by norm_num)
    rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  have _h1h_lt : 1 < 16 ^ h := one_lt_pow₀ (by norm_num) hh0
  have hne_rhs : 16 ^ i * (16 ^ h - 1) ≠ 0 := mul_ne_zero (by positivity) (by omega)
  have hne_dx : fiveAdicChordX j - fiveAdicChordX i ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdiff5
    exact hne_rhs hdiff5.symm
  have hm5_self : multiplicity 5 5 = 1 := by
    simpa only [pow_one] using (Nat.multiplicity_prime_pow (p := 5) 1)
  have hm_lhs :
      multiplicity 5 (5 * (fiveAdicChordX j - fiveAdicChordX i)) =
        1 + multiplicity 5 (fiveAdicChordX j - fiveAdicChordX i) := by
    rw [Nat.multiplicity_mul (by norm_num) hne_dx, hm5_self]
  have hm_16i : multiplicity 5 (16 ^ i) = 0 := by
    rw [Nat.multiplicity_pow]
    have h0 : multiplicity 5 16 = 0 := multiplicity_eq_zero_of_not_dvd (by norm_num)
    rw [h0, mul_zero]
  have hm_lte : multiplicity 5 (16 ^ h - 1) = 1 + multiplicity 5 h := by
    have hlte := Nat.multiplicity_pow_sub_pow (p := 5) (x := 16) (y := 1)
      (by decide) (by norm_num) (by norm_num) (by norm_num) hh0
    have hm15 : multiplicity 5 (16 - 1) = 1 := by
      have h15 : (16 - 1 : ℕ) = 3 * 5 := by norm_num
      rw [h15, Nat.multiplicity_mul (by norm_num) (by norm_num),
        multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 3), zero_add, hm5_self]
    simpa only [one_pow, hm15] using hlte
  have hm_rhs :
      multiplicity 5 (16 ^ i * (16 ^ h - 1)) = 1 + multiplicity 5 h := by
    rw [Nat.multiplicity_mul (by positivity) (by omega), hm_16i, zero_add, hm_lte]
  rw [hdiff5] at hm_lhs
  omega

/-- All `5`-adic chord abscissae `x_i = (16^i - 1) / 5 mod 5^s` (`i < 5^s`) are pairwise
distinct. -/
theorem fiveAdicChordX_mod_injective (s : ℕ) {i j : ℕ} (hi : i < 5 ^ s) (hj : j < 5 ^ s)
    (heq : (fiveAdicChordX i : ZMod (5 ^ s)) = (fiveAdicChordX j : ZMod (5 ^ s))) : i = j := by
  have : NeZero (5 ^ s) := ⟨by positivity⟩
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi heq.symm (le_of_not_ge hij)).symm
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rfl
  · exfalso
    have hxi_le : fiveAdicChordX i ≤ fiveAdicChordX j := by
      unfold fiveAdicChordX
      exact Nat.div_le_div_right (Nat.sub_le_sub_right
        (Nat.pow_le_pow_right (by norm_num) (le_of_lt hlt)) 1)
    have hsub_cast : ((fiveAdicChordX j - fiveAdicChordX i : ℕ) : ZMod (5 ^ s)) = 0 := by
      rw [Nat.cast_sub hxi_le, heq, sub_self]
    have hdvd : 5 ^ s ∣ fiveAdicChordX j - fiveAdicChordX i :=
      (ZMod.natCast_eq_zero_iff _ _).mp hsub_cast
    have _hdx_pos : 0 < fiveAdicChordX j - fiveAdicChordX i := by
      have _h5 := five_mul_fiveAdicChordX j
      have _h5i := five_mul_fiveAdicChordX i
      have _hpow_lt : 16 ^ i < 16 ^ j := Nat.pow_lt_pow_right (by norm_num) hlt
      have _h1i : 1 ≤ 16 ^ i := Nat.one_le_pow i 16 (by norm_num)
      omega
    have hm_ge : s ≤ multiplicity 5 (fiveAdicChordX j - fiveAdicChordX i) := by
      have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      exact (multiplicity_dvd_iff_le (by omega)).mp hdvd
    rw [multiplicity_five_chordX_sub hlt] at hm_ge
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have hdvd_h : 5 ^ s ∣ j - i := (multiplicity_dvd_iff_le (by omega)).mpr hm_ge
    have _hle_h : 5 ^ s ≤ j - i := Nat.le_of_dvd (by omega) hdvd_h
    omega

/-- **Unconditional `5^s` chord-slope first-moment bound:** for every `s`, `L ≤ 5^s`, and
*every* ordinate sequence `b : Fin L → ZMod (5^s)`, summing `chordSlopeCollisionCount s L b c`
over all `5^s` directions `c : ZMod (5^s)` is at most `s * L ^ 2`. -/
theorem sum_chordSlopeCollisionCount_le (s L : ℕ) (hL : L ≤ 5 ^ s)
    (b : Fin L → ZMod (5 ^ s)) :
    (∑ c : ZMod (5 ^ s), chordSlopeCollisionCount s L b c) ≤ s * L ^ 2 := by
  classical
  have : NeZero (5 ^ s) := ⟨by positivity⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let pairs := (Finset.univ : Finset (Fin L × Fin L)).filter (fun p => p.1 < p.2)
  let xMod : Fin L → ZMod (5 ^ s) := fun i => (fiveAdicChordX (i : ℕ) : ZMod (5 ^ s))
  have hswap :
      (∑ c : ZMod (5 ^ s), chordSlopeCollisionCount s L b c) =
        ∑ p ∈ pairs,
          ((Finset.univ : Finset (ZMod (5 ^ s))).filter
            (fun c => b p.1 + c * xMod p.1 = b p.2 + c * xMod p.2)).card := by
    unfold chordSlopeCollisionCount strictCollisionCount
    simp_rw [Finset.univ_product_univ]
    have hrew (c : ZMod (5 ^ s)) :
        ((Finset.univ : Finset (Fin L × Fin L)).filter
          (fun p => p.1 < p.2 ∧ b p.1 + c * xMod p.1 = b p.2 + c * xMod p.2)).card =
        ∑ p ∈ pairs, if b p.1 + c * xMod p.1 = b p.2 + c * xMod p.2 then 1 else 0 := by
      rw [← Finset.card_filter, Finset.filter_filter]
    rw [Finset.sum_congr rfl (fun c _ => hrew c), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Finset.card_filter]
  rw [hswap]
  have hpair_bound (p : Fin L × Fin L) (hp : p ∈ pairs) :
      ((Finset.univ : Finset (ZMod (5 ^ s))).filter
        (fun c => b p.1 + c * xMod p.1 = b p.2 + c * xMod p.2)).card ≤
      5 ^ multiplicity 5 ((p.2 : ℕ) - (p.1 : ℕ)) := by
    have hlt : (p.1 : ℕ) < (p.2 : ℕ) := (Finset.mem_filter.mp hp).2
    let h := (p.2 : ℕ) - (p.1 : ℕ)
    let e := multiplicity 5 h
    let dx := fiveAdicChordX (p.2 : ℕ) - fiveAdicChordX (p.1 : ℕ)
    have hxi_le : fiveAdicChordX (p.1 : ℕ) ≤ fiveAdicChordX (p.2 : ℕ) :=
      Nat.div_le_div_right (Nat.sub_le_sub_right
        (Nat.pow_le_pow_right (by norm_num) (le_of_lt hlt)) 1)
    have hdx_pos : 0 < dx := by
      dsimp [dx]
      have _h5j := five_mul_fiveAdicChordX (p.2 : ℕ)
      have _h5i := five_mul_fiveAdicChordX (p.1 : ℕ)
      have _hpow_lt : 16 ^ (p.1 : ℕ) < 16 ^ (p.2 : ℕ) := Nat.pow_lt_pow_right (by norm_num) hlt
      have _h1i : 1 ≤ 16 ^ (p.1 : ℕ) := Nat.one_le_pow (p.1 : ℕ) 16 (by norm_num)
      omega
    have hm_dx : multiplicity 5 dx = e := multiplicity_five_chordX_sub hlt
    have he_lt : e < s := by
      have hdvd_h : 5 ^ e ∣ h := pow_multiplicity_dvd 5 h
      have h5e_le : 5 ^ e ≤ h := Nat.le_of_dvd (by omega) hdvd_h
      have hh_lt : h < 5 ^ s := by
        have hp2 : (p.2 : ℕ) < L := p.2.isLt
        omega
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt h5e_le hh_lt)
    have hdvd_dx : 5 ^ e ∣ dx := hm_dx ▸ pow_multiplicity_dvd 5 dx
    let u := dx / 5 ^ e
    have hdx_eq : dx = 5 ^ e * u := (Nat.mul_div_cancel' hdvd_dx).symm
    have hu_ndvd : ¬ 5 ∣ u := by
      intro h5u
      have hdvd_succ : 5 ^ (e + 1) ∣ dx := by
        obtain ⟨w, hw⟩ := h5u
        refine ⟨w, ?_⟩
        rw [hdx_eq, hw, pow_succ]
        ring
      have _hle_succ : e + 1 ≤ multiplicity 5 dx :=
        (multiplicity_dvd_iff_le (by omega)).mp hdvd_succ
      omega
    have hcop_u : Nat.Coprime (5 ^ (s - e)) u :=
      ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hu_ndvd).pow_left (s - e)
    let solSet := (Finset.univ : Finset (ZMod (5 ^ s))).filter
      (fun c => b p.1 + c * xMod p.1 = b p.2 + c * xMod p.2)
    by_cases hempty : solSet = ∅
    · change solSet.card ≤ _
      rw [hempty, Finset.card_empty]
      positivity
    · obtain ⟨c₀, hc₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hc₀_eq : b p.1 + c₀ * xMod p.1 = b p.2 + c₀ * xMod p.2 :=
        (Finset.mem_filter.mp hc₀).2
      have hstep_dvd (c : ZMod (5 ^ s)) (hc : c ∈ solSet) :
          5 ^ (s - e) ∣ (c - c₀).val := by
        have hc_eq : b p.1 + c * xMod p.1 = b p.2 + c * xMod p.2 :=
          (Finset.mem_filter.mp hc).2
        have hkill : (c - c₀) * (dx : ZMod (5 ^ s)) = 0 := by
          have hdx_cast : (dx : ZMod (5 ^ s)) = xMod p.2 - xMod p.1 := by
            dsimp [dx, xMod]
            rw [Nat.cast_sub hxi_le]
          rw [hdx_cast]
          linear_combination hc₀_eq - hc_eq
        have hnat_cast : (((c - c₀).val * dx : ℕ) : ZMod (5 ^ s)) = 0 := by
          push_cast
          rwa [ZMod.natCast_zmod_val]
        have h5s_dvd : 5 ^ s ∣ (c - c₀).val * dx :=
          (ZMod.natCast_eq_zero_iff _ _).mp hnat_cast
        have h5s_eq : 5 ^ s = 5 ^ e * 5 ^ (s - e) := by
          rw [← pow_add, show e + (s - e) = s by omega]
        have harrange : 5 ^ e * 5 ^ (s - e) ∣ 5 ^ e * ((c - c₀).val * u) := by
          have h1 : 5 ^ e * 5 ^ (s - e) = 5 ^ s := h5s_eq.symm
          have h2 : 5 ^ e * ((c - c₀).val * u) = (c - c₀).val * dx := by
            rw [hdx_eq]
            ring
          rw [h1, h2]
          exact h5s_dvd
        have hred : 5 ^ (s - e) ∣ (c - c₀).val * u :=
          (Nat.mul_dvd_mul_iff_left (by positivity)).mp harrange
        exact hcop_u.dvd_of_dvd_mul_right hred
      change solSet.card ≤ _
      rw [← Finset.card_range (5 ^ e)]
      refine Finset.card_le_card_of_injOn (fun c => (c - c₀).val / 5 ^ (s - e)) ?_ ?_
      · intro c hc
        rw [Finset.mem_coe] at hc
        rw [Finset.mem_coe, Finset.mem_range]
        have hlt_val : (c - c₀).val < 5 ^ (s - e) * 5 ^ e := by
          rw [← pow_add, show s - e + e = s by omega]
          exact ZMod.val_lt (c - c₀)
        exact Nat.div_lt_of_lt_mul (by linarith)
      · intro c₁ hc₁ c₂ hc₂ hq_eq
        dsimp only at hq_eq
        rw [Finset.mem_coe] at hc₁ hc₂
        have hd1 := hstep_dvd c₁ hc₁
        have hd2 := hstep_dvd c₂ hc₂
        have hv_eq : (c₁ - c₀).val = (c₂ - c₀).val := by
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hq_eq]
        have hsub_eq : c₁ - c₀ = c₂ - c₀ := ZMod.val_injective (5 ^ s) hv_eq
        exact sub_left_inj.mp hsub_eq
  have hsum_pairs :
      (∑ p ∈ pairs,
        ((Finset.univ : Finset (ZMod (5 ^ s))).filter
          (fun c => b p.1 + c * xMod p.1 = b p.2 + c * xMod p.2)).card) ≤
      ∑ p ∈ pairs, 5 ^ multiplicity 5 ((p.2 : ℕ) - (p.1 : ℕ)) :=
    Finset.sum_le_sum hpair_bound
  refine le_trans hsum_pairs ?_
  have hto_rect :
      (∑ p ∈ pairs, 5 ^ multiplicity 5 ((p.2 : ℕ) - (p.1 : ℕ))) ≤
        ∑ x ∈ Finset.range L ×ˢ Finset.Ico 1 L, 5 ^ multiplicity 5 x.2 := by
    let φ : Fin L × Fin L → ℕ × ℕ := fun p => ((p.1 : ℕ), (p.2 : ℕ) - (p.1 : ℕ))
    have hmaps : ∀ p ∈ pairs, φ p ∈ Finset.range L ×ˢ Finset.Ico 1 L := by
      intro p hp
      have hlt : (p.1 : ℕ) < (p.2 : ℕ) := (Finset.mem_filter.mp hp).2
      have hp1 : (p.1 : ℕ) < L := p.1.isLt
      have hp2 : (p.2 : ℕ) < L := p.2.isLt
      dsimp only [φ]
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hp1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    have hinj : Set.InjOn φ ↑pairs := by
      intro p₁ hp₁ p₂ hp₂ hφ
      rw [Finset.mem_coe] at hp₁ hp₂
      have _hlt₁ : (p₁.1 : ℕ) < (p₁.2 : ℕ) := (Finset.mem_filter.mp hp₁).2
      have _hlt₂ : (p₂.1 : ℕ) < (p₂.2 : ℕ) := (Finset.mem_filter.mp hp₂).2
      have h1 : (p₁.1 : ℕ) = (p₂.1 : ℕ) := (Prod.mk.inj hφ).1
      have h2 : (p₁.2 : ℕ) - (p₁.1 : ℕ) = (p₂.2 : ℕ) - (p₂.1 : ℕ) := (Prod.mk.inj hφ).2
      ext
      · exact h1
      · omega
    calc
      (∑ p ∈ pairs, 5 ^ multiplicity 5 ((p.2 : ℕ) - (p.1 : ℕ)))
        = ∑ x ∈ pairs.image φ, 5 ^ multiplicity 5 x.2 := by
            rw [Finset.sum_image hinj]
      _ ≤ ∑ x ∈ Finset.range L ×ˢ Finset.Ico 1 L, 5 ^ multiplicity 5 x.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
              (fun _ _ _ => Nat.zero_le _)
  refine le_trans hto_rect ?_
  rw [Finset.sum_product]
  dsimp only
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hlag_sum : (∑ h ∈ Finset.Ico 1 L, 5 ^ multiplicity 5 h) ≤ s * L := by
    have hmem_range (h : ℕ) (hh : h ∈ Finset.Ico 1 L) :
        multiplicity 5 h ∈ Finset.range s := by
      rcases Finset.mem_Ico.mp hh with ⟨hh1, hhL⟩
      rw [Finset.mem_range]
      have hdvd : 5 ^ multiplicity 5 h ∣ h := pow_multiplicity_dvd 5 h
      have hle : 5 ^ multiplicity 5 h ≤ h := Nat.le_of_dvd hh1 hdvd
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp
        (lt_of_le_of_lt hle (lt_of_lt_of_le hhL hL))
    have hpart_sum :
        (∑ h ∈ Finset.Ico 1 L, 5 ^ multiplicity 5 h) =
          ∑ e ∈ Finset.range s,
            ((Finset.Ico 1 L).filter (fun h => multiplicity 5 h = e)).card * 5 ^ e := by
      rw [← Finset.sum_fiberwise_of_maps_to hmem_range]
      apply Finset.sum_congr rfl
      intro e _
      have hcongr :
          (∑ h ∈ (Finset.Ico 1 L).filter (fun h => multiplicity 5 h = e),
            5 ^ multiplicity 5 h) =
          ∑ _h ∈ (Finset.Ico 1 L).filter (fun h => multiplicity 5 h = e), 5 ^ e := by
        apply Finset.sum_congr rfl
        intro h hh
        rw [(Finset.mem_filter.mp hh).2]
      rw [hcongr, Finset.sum_const, smul_eq_mul]
    rw [hpart_sum]
    have hstratum (e : ℕ) :
        ((Finset.Ico 1 L).filter (fun h => multiplicity 5 h = e)).card * 5 ^ e ≤ L := by
      have hcard_le :
          ((Finset.Ico 1 L).filter (fun h => multiplicity 5 h = e)).card ≤
            (Finset.Icc 1 (L / 5 ^ e)).card := by
        refine Finset.card_le_card_of_injOn (fun h => h / 5 ^ e) ?_ ?_
        · intro h hh
          rw [Finset.mem_coe] at hh
          rcases Finset.mem_filter.mp hh with ⟨hh_Ico, hm_eq⟩
          rcases Finset.mem_Ico.mp hh_Ico with ⟨hh1, hhL⟩
          have hdvd : 5 ^ e ∣ h := hm_eq ▸ pow_multiplicity_dvd 5 h
          have hq_mul : (h / 5 ^ e) * 5 ^ e = h := Nat.div_mul_cancel hdvd
          have hq1 : 1 ≤ h / 5 ^ e := by
            by_contra h0
            have hzero : h / 5 ^ e = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
            rw [hzero, zero_mul] at hq_mul
            omega
          have hq_hi : h / 5 ^ e ≤ L / 5 ^ e := Nat.div_le_div_right (le_of_lt hhL)
          rw [Finset.mem_coe, Finset.mem_Icc]
          exact ⟨hq1, hq_hi⟩
        · intro h₁ hh₁ h₂ hh₂ hq_eq
          dsimp only at hq_eq
          rw [Finset.mem_coe] at hh₁ hh₂
          have hd₁ : 5 ^ e ∣ h₁ := (Finset.mem_filter.mp hh₁).2 ▸ pow_multiplicity_dvd 5 h₁
          have hd₂ : 5 ^ e ∣ h₂ := (Finset.mem_filter.mp hh₂).2 ▸ pow_multiplicity_dvd 5 h₂
          rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, hq_eq]
      have hIcc_card : (Finset.Icc 1 (L / 5 ^ e)).card = L / 5 ^ e := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [hIcc_card] at hcard_le
      exact le_trans (Nat.mul_le_mul_right (5 ^ e) hcard_le) (Nat.div_mul_le_self L (5 ^ e))
    calc
      (∑ e ∈ Finset.range s,
          ((Finset.Ico 1 L).filter (fun h => multiplicity 5 h = e)).card * 5 ^ e)
        ≤ ∑ _e ∈ Finset.range s, L := Finset.sum_le_sum (fun e _ => hstratum e)
      _ = s * L := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  calc
    L * (∑ h ∈ Finset.Ico 1 L, 5 ^ multiplicity 5 h) ≤ L * (s * L) :=
      Nat.mul_le_mul_left L hlag_sum
    _ = s * L ^ 2 := by ring

/-- Pointwise variance bound: the squared deviation of any single direction `c₀` from the mean
across `ι` is bounded by the total direction variance `∑_{c : ι} (f c - mean)^2`. -/
theorem sq_sub_mean_le_sum_sq_sub_mean {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (c₀ : ι) :
    (f c₀ - (∑ c : ι, f c) / (Fintype.card ι : ℝ)) ^ 2 ≤
      ∑ c : ι, (f c - (∑ c' : ι, f c') / (Fintype.card ι : ℝ)) ^ 2 :=
  Finset.single_le_sum (fun c _ => sq_nonneg (f c - (∑ c' : ι, f c') / (Fintype.card ι : ℝ)))
    (Finset.mem_univ c₀)

end PiDisjunctivity
