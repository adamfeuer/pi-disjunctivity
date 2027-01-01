/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import Mathlib.Analysis.Real.Pi.Irrational
public import PiDisjunctivity.BBP.SupercriticalReduction

import Mathlib.Tactic

/-!
# Binary annular 5-bit short-run subshift and joint `{15, 17}` telescoping distance criterion

This module formalizes two complementary reductions for central hexadecimal visitation
`Int.fract (16 ^ n * x) ∈ Set.Ioo (1 / 16) (15 / 16)`:

1. **Exact 5-bit forbidden-window characterization of binary annular avoidance:**
   Defining `binaryAnnularBand := Set.Ioo (1 / 4) (15 / 32) ∪ Set.Ioo (17 / 32) (3 / 4)` and the
   14 short-interior-run 5-bit words `isShortInteriorRun5 : Fin 32 → Bool`
   (`{8..14} ∪ {17..23}`, `card_shortInteriorRun5 = 14`, `card_allowedAnnular5 = 18`, equivalent
   via `isShortInteriorRun5_iff_interiorRunLtFour` to starting a completed interior binary run of
   length `1`, `2`, or `3`), every non-`1/32`-grid real `u ∈ [0, 1)` lands in `binaryAnnularBand`
   if and only if `⌊32 * u⌋.toNat` satisfies `isShortInteriorRun5`
   (`mem_binaryAnnularBand_iff_isShortInteriorRun5`). Along any binary orbit, `⌊32 * Int.fract
   (2 ^ m * x)⌋.toNat` equals the 5-bit binary window `binWindow5 x m`
   (`floor_thirtyTwo_fract_eq_binWindow5`), giving an exact symbolic characterization for every
   irrational target (`irrational_mem_binaryAnnularBand_iff_binWindow5`). Eventual hexadecimal
   avoidance of `Set.Ioo (1 / 16) (15 / 16)` implies eventual avoidance of `binaryAnnularBand` for
   all reals (`avoid_one_sixteenth_imp_avoid_binaryAnnularBand`), while the periodic witnesses
   `2 / 17` and `1 / 33` prove the implication is strictly one-way
   (`two_div_seventeen_avoids_binaryAnnularBand_and_hits_hex`,
   `one_div_thirtyThree_avoids_binaryAnnularBand_and_hits_hex`).

2. **Exact telescoping `{15, 17}` quadratic-distance identity and cofinal `(1 / 16, 15 / 16)`
   crossing criterion:**
   Writing `distInt u := min (Int.fract u) (1 - Int.fract u)`, whenever two consecutive
   hexadecimal shifts `t_n = Int.fract (16 ^ n * x)` and `t_{n+1} = Int.fract (16 ^ (n + 1) * x)`
   both avoid `[1 / 16, 15 / 16]`, their `{15, 17}` integer-distance squares obey the exact
   polynomial telescoping identity (`joint_15_17_distInt_sq_step`)
   `289 * (distInt (15 * 16 ^ n * x)) ^ 2 + 225 * (distInt (17 * 16 ^ n * x)) ^ 2`
   `= 4 * (hexEndBit t_{n+1} - hexEndBit t_n) ^ 2 + 510 * ((hexEndSigned t_{n+1}) ^ 2`
   `- (hexEndSigned t_n) ^ 2)`.
   Consequently, any irrational `x` (and specifically `Real.pi`) satisfying the finitary window
   lower bound `4 * N + 255 / 128 ≤ ∑ n ∈ Finset.Ico N₀ (N₀ + N),`
   `(289 * distInt (15 * 16 ^ n * x) ^ 2 + 225 * distInt (17 * 16 ^ n * x) ^ 2)` at arbitrarily
   late `N₀` visits `Set.Ioo (1 / 16) (15 / 16)` cofinally
   (`irrational_cofinal_mem_Ioo_one_sixteenth_of_joint_15_17`,
   `pi_cofinal_mem_Ioo_one_sixteenth_of_joint_15_17`).

Universal base-`16` visitation `V`, `H(Real.pi)`, discharging the `{15, 17}` quadratic-distance
or binary-annular premise for `Real.pi`, M4, and `PiHexadecimalDisjunctivity` remain open.
-/

public section

namespace PiDisjunctivity

/-! ## Section 1: Binary annular 5-bit short-run subshift and strict one-way separation -/

/-- The measure-`7 / 16` binary annular band `(1 / 4, 15 / 32) ∪ (17 / 32, 3 / 4)`. -/
@[expose] noncomputable def binaryAnnularBand : Set ℝ :=
  Set.Ioo (1 / 4 : ℝ) (15 / 32) ∪ Set.Ioo (17 / 32 : ℝ) (3 / 4)

/-- The `14` forbidden 5-bit integer windows `{8..14} ∪ {17..23}` encoding completed interior
binary runs of length `1`, `2`, or `3`. -/
@[expose] def isShortInteriorRun5 (w : Fin 32) : Bool :=
  (8 ≤ w.1 && w.1 ≤ 14) || (17 ≤ w.1 && w.1 ≤ 23)

/-- Exactly `14` of the `32` 5-bit binary windows lie in `isShortInteriorRun5`. -/
theorem card_shortInteriorRun5 :
    (Finset.univ.filter (fun w : Fin 32 => isShortInteriorRun5 w = true)).card = 14 := by
  decide

/-- Exactly `18` of the `32` 5-bit binary windows avoid `isShortInteriorRun5`. -/
theorem card_allowedAnnular5 :
    (Finset.univ.filter (fun w : Fin 32 => isShortInteriorRun5 w = false)).card = 18 := by
  decide

/-- Bit-level characterization of `isShortInteriorRun5`: a 5-bit word `w = b₀ b₁ b₂ b₃ b₄`
lies in `{8..14} ∪ {17..23}` iff `b₁ ≠ b₀` and at least one of `b₂, b₃, b₄` returns to `b₀`
(a completed interior run of length `1`, `2`, or `3`). -/
theorem isShortInteriorRun5_iff_interiorRunLtFour (w : Fin 32) :
    isShortInteriorRun5 w = true ↔
      (w.1 / 8 % 2 ≠ w.1 / 16 % 2 ∧
        (w.1 / 4 % 2 = w.1 / 16 % 2 ∨
          w.1 / 2 % 2 = w.1 / 16 % 2 ∨
          w.1 % 2 = w.1 / 16 % 2)) := by
  revert w
  decide

/-- For `u ∈ [0, 1)`, the non-negative integer index `⌊32 * u⌋.toNat` is strictly below `32`.
-/
theorem floor_thirtyTwo_mul_toNat_lt {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ⌊32 * u⌋.toNat < 32 := by
  have h0 : (0 : ℤ) ≤ ⌊32 * u⌋ := Int.floor_nonneg.mpr (by linarith)
  have hlt : ⌊32 * u⌋ < (32 : ℤ) := Int.floor_lt.mpr (by norm_num; linarith)
  omega

/-- Away from the `1 / 32` dyadic grid, membership of `u ∈ [0, 1)` in `binaryAnnularBand` depends
solely on the 5-bit prefix `⌊32 * u⌋.toNat ∈ Fin 32`. -/
theorem mem_binaryAnnularBand_iff_isShortInteriorRun5 {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hgrid : ∀ k : ℤ, u ≠ (k : ℝ) / 32) :
    u ∈ binaryAnnularBand ↔
      isShortInteriorRun5 ⟨⌊32 * u⌋.toNat, floor_thirtyTwo_mul_toNat_lt hu0 hu1⟩ =
        true := by
  set k : ℤ := ⌊32 * u⌋
  have hk0 : 0 ≤ k := Int.floor_nonneg.mpr (by linarith)
  have hk_le : (k : ℝ) ≤ 32 * u := Int.floor_le (32 * u)
  have hk_lt_hi : 32 * u < (k : ℝ) + 1 := Int.lt_floor_add_one (32 * u)
  have hk_ne : (k : ℝ) ≠ 32 * u := by
    intro heq
    apply hgrid k
    linarith
  have hk_lt : (k : ℝ) < 32 * u := lt_of_le_of_ne hk_le hk_ne
  have htoNat_cast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
    have hZ : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
    exact_mod_cast hZ
  have hband : u ∈ binaryAnnularBand ↔
      (8 < 32 * u ∧ 32 * u < 15) ∨ (17 < 32 * u ∧ 32 * u < 24) := by
    simp only [binaryAnnularBand, Set.mem_union, Set.mem_Ioo]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
  have hbool : isShortInteriorRun5 ⟨k.toNat, floor_thirtyTwo_mul_toNat_lt hu0 hu1⟩ = true ↔
      (8 ≤ k.toNat ∧ k.toNat ≤ 14) ∨ (17 ≤ k.toNat ∧ k.toNat ≤ 23) := by
    simp [isShortInteriorRun5, Bool.or_eq_true, Bool.and_eq_true]
  rw [hband, hbool]
  have hleft : (8 < 32 * u ∧ 32 * u < 15) ↔ (8 ≤ k.toNat ∧ k.toNat ≤ 14) := by
    constructor
    · rintro ⟨h1, h2⟩
      have ha : (8 : ℝ) < ((k.toNat : ℕ) : ℝ) + 1 := by linarith
      have hb : ((k.toNat : ℕ) : ℝ) < 15 := by linarith
      have haN : 8 < k.toNat + 1 := by exact_mod_cast ha
      have hbN : k.toNat < 15 := by exact_mod_cast hb
      omega
    · rintro ⟨h1, h2⟩
      have ha : (8 : ℝ) ≤ ((k.toNat : ℕ) : ℝ) := by exact_mod_cast h1
      have hb : ((k.toNat : ℕ) : ℝ) ≤ 14 := by exact_mod_cast h2
      exact ⟨by linarith, by linarith⟩
  have hright : (17 < 32 * u ∧ 32 * u < 24) ↔ (17 ≤ k.toNat ∧ k.toNat ≤ 23) := by
    constructor
    · rintro ⟨h1, h2⟩
      have ha : (17 : ℝ) < ((k.toNat : ℕ) : ℝ) + 1 := by linarith
      have hb : ((k.toNat : ℕ) : ℝ) < 24 := by linarith
      have haN : 17 < k.toNat + 1 := by exact_mod_cast ha
      have hbN : k.toNat < 24 := by exact_mod_cast hb
      omega
    · rintro ⟨h1, h2⟩
      have ha : (17 : ℝ) ≤ ((k.toNat : ℕ) : ℝ) := by exact_mod_cast h1
      have hb : ((k.toNat : ℕ) : ℝ) ≤ 23 := by exact_mod_cast h2
      exact ⟨by linarith, by linarith⟩
  rw [hleft, hright]

/-- The `k`-th binary orbit bit `⌊2 * Int.fract (2 ^ k * x)⌋.toNat ∈ {0, 1}` of `x : ℝ`. -/
@[expose] noncomputable def binOrbitBit (x : ℝ) (k : ℕ) : ℕ :=
  ⌊2 * Int.fract ((2 : ℝ) ^ k * x)⌋.toNat

/-- The 5-bit binary integer window `(b_m b_{m+1} b_{m+2} b_{m+3} b_{m+4})₂ < 32` along the binary
orbit of `x : ℝ`. -/
@[expose] noncomputable def binWindow5 (x : ℝ) (m : ℕ) : ℕ :=
  16 * binOrbitBit x m + 8 * binOrbitBit x (m + 1) + 4 * binOrbitBit x (m + 2) +
    2 * binOrbitBit x (m + 3) + binOrbitBit x (m + 4)

/-- Every binary orbit bit lies in `{0, 1}`. -/
theorem binOrbitBit_lt_two (x : ℝ) (k : ℕ) : binOrbitBit x k < 2 := by
  unfold binOrbitBit
  have h0 : 0 ≤ Int.fract ((2 : ℝ) ^ k * x) := Int.fract_nonneg _
  have h1 : Int.fract ((2 : ℝ) ^ k * x) < 1 := Int.fract_lt_one _
  have hfl0 : (0 : ℤ) ≤ ⌊2 * Int.fract ((2 : ℝ) ^ k * x)⌋ :=
    Int.floor_nonneg.mpr (by linarith)
  have hfl2 : ⌊2 * Int.fract ((2 : ℝ) ^ k * x)⌋ < 2 :=
    Int.floor_lt.mpr (by norm_num; linarith)
  omega

/-- Every 5-bit binary window `binWindow5 x m` is strictly less than `32`. -/
theorem binWindow5_lt (x : ℝ) (m : ℕ) : binWindow5 x m < 32 := by
  unfold binWindow5
  have h0 := binOrbitBit_lt_two x m
  have h1 := binOrbitBit_lt_two x (m + 1)
  have h2 := binOrbitBit_lt_two x (m + 2)
  have h3 := binOrbitBit_lt_two x (m + 3)
  have h4 := binOrbitBit_lt_two x (m + 4)
  omega

private lemma fract_two_pow_succ_eq (x : ℝ) (k : ℕ) :
    2 * Int.fract ((2 : ℝ) ^ k * x) =
      (binOrbitBit x k : ℝ) + Int.fract ((2 : ℝ) ^ (k + 1) * x) := by
  have hpow : (2 : ℝ) ^ (k + 1) * x =
      2 * Int.fract ((2 : ℝ) ^ k * x) + (((2 : ℤ) * ⌊(2 : ℝ) ^ k * x⌋ : ℤ) : ℝ) := by
    have hf := Int.floor_add_fract ((2 : ℝ) ^ k * x)
    rw [pow_succ']
    push_cast
    linear_combination -2 * hf
  have hfr : Int.fract ((2 : ℝ) ^ (k + 1) * x) =
      Int.fract (2 * Int.fract ((2 : ℝ) ^ k * x)) := by
    rw [hpow, Int.fract_add_intCast]
  rw [hfr]
  have h0 : 0 ≤ Int.fract ((2 : ℝ) ^ k * x) := Int.fract_nonneg _
  have hfl0 : (0 : ℤ) ≤ ⌊2 * Int.fract ((2 : ℝ) ^ k * x)⌋ :=
    Int.floor_nonneg.mpr (by linarith)
  have hcast :
      ((binOrbitBit x k : ℕ) : ℝ) = (⌊2 * Int.fract ((2 : ℝ) ^ k * x)⌋ : ℝ) := by
    unfold binOrbitBit
    have hZ : ((⌊2 * Int.fract ((2 : ℝ) ^ k * x)⌋.toNat : ℕ) : ℤ) =
        ⌊2 * Int.fract ((2 : ℝ) ^ k * x)⌋ := Int.toNat_of_nonneg hfl0
    exact_mod_cast hZ
  rw [hcast]
  linarith [Int.floor_add_fract (2 * Int.fract ((2 : ℝ) ^ k * x))]

/-- Exact 5-step binary shift expansion:
`⌊32 * Int.fract (2 ^ m * x)⌋.toNat = binWindow5 x m` for every `x : ℝ` and `m : ℕ`. -/
theorem floor_thirtyTwo_fract_eq_binWindow5 (x : ℝ) (m : ℕ) :
    ⌊32 * Int.fract ((2 : ℝ) ^ m * x)⌋.toNat = binWindow5 x m := by
  have s0 := fract_two_pow_succ_eq x m
  have s1 := fract_two_pow_succ_eq x (m + 1)
  have s2 := fract_two_pow_succ_eq x (m + 2)
  have s3 := fract_two_pow_succ_eq x (m + 3)
  have s4 := fract_two_pow_succ_eq x (m + 4)
  have hexp : 32 * Int.fract ((2 : ℝ) ^ m * x) =
      ((binWindow5 x m : ℕ) : ℝ) + Int.fract ((2 : ℝ) ^ (m + 5) * x) := by
    unfold binWindow5
    push_cast
    linarith
  have hrem0 : 0 ≤ Int.fract ((2 : ℝ) ^ (m + 5) * x) := Int.fract_nonneg _
  have hrem1 : Int.fract ((2 : ℝ) ^ (m + 5) * x) < 1 := Int.fract_lt_one _
  have hfl : ⌊32 * Int.fract ((2 : ℝ) ^ m * x)⌋ = (binWindow5 x m : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨by linarith, by linarith⟩
  rw [hfl]
  exact Int.toNat_natCast (binWindow5 x m)

/-- No binary shift `Int.fract (2 ^ m * x)` of an irrational `x` hits a `1 / 32` dyadic point. -/
theorem irrational_fract_two_pow_ne_div_thirtyTwo {x : ℝ} (hx : Irrational x)
    (m : ℕ) (k : ℤ) :
    Int.fract ((2 : ℝ) ^ m * x) ≠ (k : ℝ) / 32 := by
  intro heq
  apply hx
  refine ⟨((32 : ℤ) * ⌊(2 : ℝ) ^ m * x⌋ + k : ℚ) / (32 * (2 : ℚ) ^ m), ?_⟩
  have hf := Int.floor_add_fract ((2 : ℝ) ^ m * x)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  push_cast
  field_simp
  linarith

/-- Exact symbolic characterization of binary annular visits for every irrational `x : ℝ`:
`Int.fract (2 ^ m * x) ∈ binaryAnnularBand` if and only if the 5-bit orbit window `binWindow5 x m`
satisfies `isShortInteriorRun5`. -/
theorem irrational_mem_binaryAnnularBand_iff_binWindow5 {x : ℝ} (hx : Irrational x) (m : ℕ) :
    Int.fract ((2 : ℝ) ^ m * x) ∈ binaryAnnularBand ↔
      isShortInteriorRun5 ⟨binWindow5 x m, binWindow5_lt x m⟩ = true := by
  have hiff := mem_binaryAnnularBand_iff_isShortInteriorRun5
    (Int.fract_nonneg ((2 : ℝ) ^ m * x))
    (Int.fract_lt_one ((2 : ℝ) ^ m * x))
    (irrational_fract_two_pow_ne_div_thirtyTwo hx m)
  simpa only [floor_thirtyTwo_fract_eq_binWindow5] using hiff

/-- Eventual hexadecimal avoidance of `Set.Ioo (1 / 16) (15 / 16)` implies eventual binary
avoidance of `binaryAnnularBand` for every real `x : ℝ` (including rational targets). -/
theorem avoid_one_sixteenth_imp_avoid_binaryAnnularBand (x : ℝ) (N₀ : ℕ)
    (havoid : ∀ n ≥ N₀, Int.fract ((16 : ℝ) ^ n * x) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16)) :
    ∀ m ≥ 4 * N₀, Int.fract ((2 : ℝ) ^ m * x) ∉ binaryAnnularBand := by
  intro m hm hmem
  unfold binaryAnnularBand at hmem
  have hband : Int.fract ((2 : ℝ) ^ m * x) ∈
      Set.Ioo (4 * (1 / 16 : ℝ)) (1 / 2 - (1 / 16 : ℝ) / 2) ∪
        Set.Ioo (1 / 2 + (1 / 16 : ℝ) / 2) (1 - 4 * (1 / 16 : ℝ)) := by
    convert hmem using 2 <;> norm_num
  have hhit := mem_Ioo_of_binary_annular_hit x (by norm_num : (0 : ℝ) < 1 / 16) le_rfl m hband
  have h15 : (1 : ℝ) - 1 / 16 = 15 / 16 := by norm_num
  rw [h15] at hhit
  rcases hhit with h0 | h1
  · exact havoid (m / 4) (by omega) h0
  · exact havoid (m / 4 + 1) (by omega) h1

private lemma dvd_pow_sub_one_of_dvd {M d : ℕ} (hd : d ∣ M - 1) (hM : 1 ≤ M) :
    ∀ q : ℕ, d ∣ M ^ q - 1
  | 0 => by simp
  | q + 1 => by
      have hq : 1 ≤ M ^ q := Nat.one_le_pow q M hM
      have hM_le : M ≤ M * M ^ q := Nat.le_mul_of_pos_right M hq
      have hsplit : M ^ (q + 1) - 1 = M * (M ^ q - 1) + (M - 1) := by
        rw [pow_succ', Nat.mul_sub_left_distrib, Nat.mul_one]
        omega
      rw [hsplit]
      exact Nat.dvd_add (dvd_mul_of_dvd_right (dvd_pow_sub_one_of_dvd hd hM q) M) hd

/-- Strict one-way separation witness `2 / 17 = 0.(1E)₁₆`: every binary shift `m : ℕ` avoids
`binaryAnnularBand`, while every hexadecimal shift `n : ℕ` lands inside
`Set.Ioo (1 / 16) (15 / 16)`. -/
theorem two_div_seventeen_avoids_binaryAnnularBand_and_hits_hex :
    (∀ m : ℕ, Int.fract ((2 : ℝ) ^ m * (2 / 17 : ℝ)) ∉ binaryAnnularBand) ∧
      (∀ n : ℕ, Int.fract ((16 : ℝ) ^ n * (2 / 17 : ℝ)) ∈
        Set.Ioo (1 / 16 : ℝ) (15 / 16)) := by
  refine ⟨?_, ?_⟩
  · intro m
    let q : ℕ := m / 8
    let r : ℕ := m % 8
    have hm : m = 8 * q + r := by dsimp [q, r]; omega
    obtain ⟨k, hk⟩ := dvd_pow_sub_one_of_dvd (M := 256) (d := 17) (by decide) (by decide) q
    have hpow1 : 1 ≤ 256 ^ q := Nat.one_le_pow q 256 (by decide)
    have h256 : ((256 : ℝ) ^ q - 1) / 17 = (k : ℝ) := by
      have hkR : ((256 ^ q - 1 : ℕ) : ℝ) = 17 * (k : ℝ) := by exact_mod_cast hk
      rw [Nat.cast_sub hpow1] at hkR
      norm_num at hkR ⊢
      linarith
    have hper : Int.fract ((2 : ℝ) ^ m * (2 / 17 : ℝ)) =
        Int.fract ((2 : ℝ) ^ r * (2 / 17 : ℝ)) := by
      rw [hm]
      have hsplit : (2 : ℝ) ^ (8 * q + r) * (2 / 17 : ℝ) =
          (2 : ℝ) ^ r * (2 / 17 : ℝ) + ((((2 : ℤ) ^ r * 2 * (k : ℤ)) : ℤ) : ℝ) := by
        rw [pow_add, pow_mul]
        norm_num
        linear_combination (2 : ℝ) ^ r * 2 * h256
      rw [hsplit, Int.fract_add_intCast]
    rw [hper]
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by
      dsimp [r]; omega
    rcases hr with h | h | h | h | h | h | h | h <;>
      · rw [h]
        simp only [binaryAnnularBand, Set.mem_union, Set.mem_Ioo]
        norm_num [Int.fract]
  · intro n
    let q : ℕ := n / 2
    let r : ℕ := n % 2
    have hn : n = 2 * q + r := by dsimp [q, r]; omega
    obtain ⟨k, hk⟩ := dvd_pow_sub_one_of_dvd (M := 256) (d := 17) (by decide) (by decide) q
    have hpow1 : 1 ≤ 256 ^ q := Nat.one_le_pow q 256 (by decide)
    have h256 : ((256 : ℝ) ^ q - 1) / 17 = (k : ℝ) := by
      have hkR : ((256 ^ q - 1 : ℕ) : ℝ) = 17 * (k : ℝ) := by exact_mod_cast hk
      rw [Nat.cast_sub hpow1] at hkR
      norm_num at hkR ⊢
      linarith
    have hper : Int.fract ((16 : ℝ) ^ n * (2 / 17 : ℝ)) =
        Int.fract ((16 : ℝ) ^ r * (2 / 17 : ℝ)) := by
      rw [hn]
      have hsplit : (16 : ℝ) ^ (2 * q + r) * (2 / 17 : ℝ) =
          (16 : ℝ) ^ r * (2 / 17 : ℝ) + ((((16 : ℤ) ^ r * 2 * (k : ℤ)) : ℤ) : ℝ) := by
        rw [pow_add, pow_mul]
        norm_num
        linear_combination (16 : ℝ) ^ r * 2 * h256
      rw [hsplit, Int.fract_add_intCast]
    rw [hper]
    have hr : r = 0 ∨ r = 1 := by dsimp [r]; omega
    rcases hr with h | h <;>
      · rw [h]
        simp only [Set.mem_Ioo]
        norm_num [Int.fract]

/-- Second periodic separation witness `1 / 33 = 0.(0000011111)₂`: every binary shift `m : ℕ`
avoids `binaryAnnularBand`, while every hexadecimal shift `5 * q + 1` equals `16 / 33 ∈
Set.Ioo (1 / 16) (15 / 16)`. -/
theorem one_div_thirtyThree_avoids_binaryAnnularBand_and_hits_hex :
    (∀ m : ℕ, Int.fract ((2 : ℝ) ^ m * (1 / 33 : ℝ)) ∉ binaryAnnularBand) ∧
      (∀ q : ℕ, Int.fract ((16 : ℝ) ^ (5 * q + 1) * (1 / 33 : ℝ)) ∈
        Set.Ioo (1 / 16 : ℝ) (15 / 16)) := by
  refine ⟨?_, ?_⟩
  · intro m
    let q : ℕ := m / 10
    let r : ℕ := m % 10
    have hm : m = 10 * q + r := by dsimp [q, r]; omega
    obtain ⟨k, hk⟩ := dvd_pow_sub_one_of_dvd (M := 1024) (d := 33) (by decide) (by decide) q
    have hpow1 : 1 ≤ 1024 ^ q := Nat.one_le_pow q 1024 (by decide)
    have h1024 : ((1024 : ℝ) ^ q - 1) / 33 = (k : ℝ) := by
      have hkR : ((1024 ^ q - 1 : ℕ) : ℝ) = 33 * (k : ℝ) := by exact_mod_cast hk
      rw [Nat.cast_sub hpow1] at hkR
      norm_num at hkR ⊢
      linarith
    have hper : Int.fract ((2 : ℝ) ^ m * (1 / 33 : ℝ)) =
        Int.fract ((2 : ℝ) ^ r * (1 / 33 : ℝ)) := by
      rw [hm]
      have hsplit : (2 : ℝ) ^ (10 * q + r) * (1 / 33 : ℝ) =
          (2 : ℝ) ^ r * (1 / 33 : ℝ) + ((((2 : ℤ) ^ r * (k : ℤ)) : ℤ) : ℝ) := by
        rw [pow_add, pow_mul]
        norm_num
        linear_combination (2 : ℝ) ^ r * h1024
      rw [hsplit, Int.fract_add_intCast]
    rw [hper]
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨
        r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by
      dsimp [r]; omega
    rcases hr with h | h | h | h | h | h | h | h | h | h <;>
      · rw [h]
        simp only [binaryAnnularBand, Set.mem_union, Set.mem_Ioo]
        norm_num [Int.fract]
  · intro q
    obtain ⟨k, hk⟩ :=
      dvd_pow_sub_one_of_dvd (M := 1048576) (d := 33) (by decide) (by decide) q
    have hpow1 : 1 ≤ 1048576 ^ q := Nat.one_le_pow q 1048576 (by decide)
    have h16_5 : ((1048576 : ℝ) ^ q - 1) / 33 = (k : ℝ) := by
      have hkR : ((1048576 ^ q - 1 : ℕ) : ℝ) = 33 * (k : ℝ) := by exact_mod_cast hk
      rw [Nat.cast_sub hpow1] at hkR
      norm_num at hkR ⊢
      linarith
    have hper : Int.fract ((16 : ℝ) ^ (5 * q + 1) * (1 / 33 : ℝ)) =
        Int.fract ((16 : ℝ) * (1 / 33 : ℝ)) := by
      have hsplit : (16 : ℝ) ^ (5 * q + 1) * (1 / 33 : ℝ) =
          (16 : ℝ) * (1 / 33 : ℝ) + ((((16 : ℤ) * (k : ℤ)) : ℤ) : ℝ) := by
        rw [pow_add, pow_mul, pow_one]
        norm_num
        linear_combination (16 : ℝ) * h16_5
      rw [hsplit, Int.fract_add_intCast]
    rw [hper]
    simp only [Set.mem_Ioo]
    norm_num [Int.fract]

/-! ## Section 2: Exact telescoping `{15, 17}` quadratic-distance identity and cofinal criterion -/

/-- Distance `‖u‖ := min (Int.fract u) (1 - Int.fract u) ∈ [0, 1 / 2]` from `u : ℝ` to the
nearest integer. -/
@[expose] noncomputable def distInt (u : ℝ) : ℝ :=
  min (Int.fract u) (1 - Int.fract u)

/-- Endpoint indicator `0` on `(-∞, 1 / 16)` and `1` on `[1 / 16, ∞)` for a hexadecimal orbit
point. -/
@[expose] noncomputable def hexEndBit (u : ℝ) : ℝ :=
  if u < 1 / 16 then 0 else 1

/-- Signed offset `u - hexEndBit u` (equal to the signed displacement from the nearest endpoint in
`{0, 1}` whenever `u ∈ [0, 1 / 16) ∪ (15 / 16, 1)`). -/
@[expose] noncomputable def hexEndSigned (u : ℝ) : ℝ :=
  u - hexEndBit u

/-- `distInt u` is always non-negative. -/
theorem distInt_nonneg (u : ℝ) : 0 ≤ distInt u := by
  unfold distInt
  have h0 : 0 ≤ Int.fract u := Int.fract_nonneg u
  have h1 : Int.fract u < 1 := Int.fract_lt_one u
  exact le_min h0 (by linarith)

/-- `distInt u` never exceeds `1 / 2`. -/
theorem distInt_le_half (u : ℝ) : distInt u ≤ 1 / 2 := by
  unfold distInt
  by_cases h : Int.fract u ≤ 1 / 2
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (by linarith)

/-- `distInt` is invariant under integer translations. -/
theorem distInt_add_intCast (u : ℝ) (z : ℤ) : distInt (u + (z : ℝ)) = distInt u := by
  simp [distInt, Int.fract_add_intCast]

/-- Multiplying inside `distInt` by a natural number depends only on `Int.fract u`. -/
theorem distInt_nat_mul_fract (m : ℕ) (u : ℝ) :
    distInt ((m : ℝ) * Int.fract u) = distInt ((m : ℝ) * u) := by
  have hf := Int.floor_add_fract u
  have hsplit : (m : ℝ) * u =
      (m : ℝ) * Int.fract u + ((((m : ℤ) * ⌊u⌋ : ℤ)) : ℝ) := by
    push_cast
    linear_combination -(m : ℝ) * hf
  rw [hsplit, distInt_add_intCast]

private lemma distInt_eq_of_mem_Ico_half {u : ℝ} (hu0 : 0 ≤ u) (huh : u ≤ 1 / 2) :
    distInt u = u := by
  unfold distInt
  have hfr : Int.fract u = u := Int.fract_eq_self.mpr ⟨hu0, by linarith⟩
  rw [hfr]
  exact min_eq_left (by linarith)

private lemma distInt_eq_one_sub_of_mem_Ico_half_one {u : ℝ} (huh : 1 / 2 ≤ u) (hu1 : u < 1) :
    distInt u = 1 - u := by
  unfold distInt
  have hfr : Int.fract u = u := Int.fract_eq_self.mpr ⟨by linarith, hu1⟩
  rw [hfr]
  exact min_eq_right (by linarith)

/-- **Exact `{15, 17}` quadratic-distance telescoping step identity:** Whenever two consecutive
hexadecimal shifts `t₀ = Int.fract (16 ^ n * x)` and `t₁ = Int.fract (16 ^ (n + 1) * x)` both
avoid `[1 / 16, 15 / 16]`, their `{15, 17}` distances to `ℤ` satisfy
`289 * distInt (15 * 16 ^ n * x) ^ 2 + 225 * distInt (17 * 16 ^ n * x) ^ 2`
`= 4 * (hexEndBit t₁ - hexEndBit t₀) ^ 2`
`+ 510 * (hexEndSigned t₁ ^ 2 - hexEndSigned t₀ ^ 2)`. -/
theorem joint_15_17_distInt_sq_step (x : ℝ) (n : ℕ)
    (ht₀ : Int.fract ((16 : ℝ) ^ n * x) < 1 / 16 ∨ 15 / 16 < Int.fract ((16 : ℝ) ^ n * x))
    (ht₁ : Int.fract ((16 : ℝ) ^ (n + 1) * x) < 1 / 16 ∨
      15 / 16 < Int.fract ((16 : ℝ) ^ (n + 1) * x)) :
    289 * (distInt (15 * (16 : ℝ) ^ n * x)) ^ 2 +
        225 * (distInt (17 * (16 : ℝ) ^ n * x)) ^ 2 =
      4 * (hexEndBit (Int.fract ((16 : ℝ) ^ (n + 1) * x)) -
            hexEndBit (Int.fract ((16 : ℝ) ^ n * x))) ^ 2 +
        510 * ((hexEndSigned (Int.fract ((16 : ℝ) ^ (n + 1) * x))) ^ 2 -
            (hexEndSigned (Int.fract ((16 : ℝ) ^ n * x))) ^ 2) := by
  set t₀ : ℝ := Int.fract ((16 : ℝ) ^ n * x)
  set t₁ : ℝ := Int.fract ((16 : ℝ) ^ (n + 1) * x)
  have ht₀_0 : 0 ≤ t₀ := Int.fract_nonneg _
  have ht₀_1 : t₀ < 1 := Int.fract_lt_one _
  have ht₁_eq : t₁ = Int.fract (16 * t₀) := by
    dsimp [t₁, t₀]
    have hf := Int.floor_add_fract ((16 : ℝ) ^ n * x)
    have hsplit : (16 : ℝ) ^ (n + 1) * x =
        16 * Int.fract ((16 : ℝ) ^ n * x) +
          ((((16 : ℤ) * ⌊(16 : ℝ) ^ n * x⌋ : ℤ)) : ℝ) := by
      rw [pow_succ']
      push_cast
      linear_combination -(16 : ℝ) * hf
    rw [hsplit, Int.fract_add_intCast]
  have hd15 : distInt (15 * (16 : ℝ) ^ n * x) = distInt (15 * t₀) := by
    have h := (distInt_nat_mul_fract 15 ((16 : ℝ) ^ n * x)).symm
    norm_num at h
    simpa only [t₀, mul_assoc] using h
  have hd17 : distInt (17 * (16 : ℝ) ^ n * x) = distInt (17 * t₀) := by
    have h := (distInt_nat_mul_fract 17 ((16 : ℝ) ^ n * x)).symm
    norm_num at h
    simpa only [t₀, mul_assoc] using h
  rw [hd15, hd17]
  have hbit_zero : ∀ {u : ℝ}, u < 1 / 16 → hexEndBit u = 0 := by
    intro u hu
    unfold hexEndBit
    split_ifs with h
    · rfl
    · exact False.elim (h hu)
  have hbit_one : ∀ {u : ℝ}, ¬ (u < 1 / 16) → hexEndBit u = 1 := by
    intro u hu
    unfold hexEndBit
    split_ifs with h
    · exact False.elim (hu h)
    · rfl
  rcases ht₀ with h0_lo | h0_hi
  · have h16_t₀ : t₁ = 16 * t₀ := by
      rw [ht₁_eq]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    have hb₀ : hexEndBit t₀ = 0 := hbit_zero h0_lo
    have hs₀ : hexEndSigned t₀ = t₀ := by unfold hexEndSigned; rw [hb₀]; ring
    rcases ht₁ with h1_lo | h1_hi
    · have ht₀_256 : t₀ < 1 / 256 := by linarith
      have hb₁ : hexEndBit t₁ = 0 := hbit_zero h1_lo
      have hs₁ : hexEndSigned t₁ = 16 * t₀ := by
        unfold hexEndSigned; rw [hb₁, h16_t₀]; ring
      have hv15 : distInt (15 * t₀) = 15 * t₀ :=
        distInt_eq_of_mem_Ico_half (by linarith) (by linarith)
      have hv17 : distInt (17 * t₀) = 17 * t₀ :=
        distInt_eq_of_mem_Ico_half (by linarith) (by linarith)
      rw [hv15, hv17, hb₀, hb₁, hs₀, hs₁]
      ring
    · have ht₀_256 : 15 / 256 < t₀ := by linarith
      have hb₁ : hexEndBit t₁ = 1 := hbit_one (by linarith)
      have hs₁ : hexEndSigned t₁ = 16 * t₀ - 1 := by unfold hexEndSigned; rw [hb₁, h16_t₀]
      have hv15 : distInt (15 * t₀) = 1 - 15 * t₀ :=
        distInt_eq_one_sub_of_mem_Ico_half_one (by linarith) (by linarith)
      have hv17_sq : (distInt (17 * t₀)) ^ 2 = (1 - 17 * t₀) ^ 2 := by
        by_cases h17 : 17 * t₀ < 1
        · rw [distInt_eq_one_sub_of_mem_Ico_half_one (by linarith) h17]
        · have hsh : 17 * t₀ = (17 * t₀ - 1) + ((1 : ℤ) : ℝ) := by push_cast; ring
          rw [hsh, distInt_add_intCast,
            distInt_eq_of_mem_Ico_half (by linarith) (by linarith)]
          ring
      rw [hv15, hv17_sq, hb₀, hb₁, hs₀, hs₁]
      ring
  · set s : ℝ := 1 - t₀
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hs_16 : s < 1 / 16 := by dsimp [s]; linarith
    have h16_t₀ : t₁ = 1 - 16 * s := by
      rw [ht₁_eq]
      have hsh : 16 * t₀ = (1 - 16 * s) + ((15 : ℤ) : ℝ) := by dsimp [s]; push_cast; ring
      rw [hsh, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    have hb₀ : hexEndBit t₀ = 1 := hbit_one (by linarith)
    have hs₀ : hexEndSigned t₀ = -s := by dsimp [hexEndSigned, s]; rw [hb₀]; ring
    rcases ht₁ with h1_lo | h1_hi
    · have hs_256 : 15 / 256 < s := by linarith
      have hb₁ : hexEndBit t₁ = 0 := hbit_zero h1_lo
      have hs₁ : hexEndSigned t₁ = 1 - 16 * s := by
        unfold hexEndSigned; rw [hb₁, h16_t₀]; ring
      have hv15 : distInt (15 * t₀) = 1 - 15 * s := by
        have hsh : 15 * t₀ = (1 - 15 * s) + ((14 : ℤ) : ℝ) := by dsimp [s]; push_cast; ring
        rw [hsh, distInt_add_intCast]
        exact distInt_eq_of_mem_Ico_half (by linarith) (by linarith)
      have hv17_sq : (distInt (17 * t₀)) ^ 2 = (1 - 17 * s) ^ 2 := by
        by_cases h17 : 17 * s ≤ 1
        · have hsh : 17 * t₀ = (1 - 17 * s) + ((16 : ℤ) : ℝ) := by dsimp [s]; push_cast; ring
          rw [hsh, distInt_add_intCast,
            distInt_eq_of_mem_Ico_half (by linarith) (by linarith)]
        · have hsh : 17 * t₀ = (2 - 17 * s) + ((15 : ℤ) : ℝ) := by dsimp [s]; push_cast; ring
          rw [hsh, distInt_add_intCast,
            distInt_eq_one_sub_of_mem_Ico_half_one (by linarith) (by linarith)]
          ring
      rw [hv15, hv17_sq, hb₀, hb₁, hs₀, hs₁]
      ring
    · have hs_256 : s < 1 / 256 := by linarith
      have hb₁ : hexEndBit t₁ = 1 := hbit_one (by linarith)
      have hs₁ : hexEndSigned t₁ = -16 * s := by
        dsimp [hexEndSigned]; rw [hb₁, h16_t₀]; ring
      have hv15 : distInt (15 * t₀) = 15 * s := by
        have hsh : 15 * t₀ = (1 - 15 * s) + ((14 : ℤ) : ℝ) := by dsimp [s]; push_cast; ring
        rw [hsh, distInt_add_intCast,
          distInt_eq_one_sub_of_mem_Ico_half_one (by linarith) (by linarith)]
        ring
      have hv17 : distInt (17 * t₀) = 17 * s := by
        have hsh : 17 * t₀ = (1 - 17 * s) + ((16 : ℤ) : ℝ) := by dsimp [s]; push_cast; ring
        rw [hsh, distInt_add_intCast,
          distInt_eq_one_sub_of_mem_Ico_half_one (by linarith) (by linarith)]
        ring
      rw [hv15, hv17, hb₀, hb₁, hs₀, hs₁]
      ring

private lemma irrational_fract_sixteen_pow_avoid_endpoints {x : ℝ} (hx : Irrational x) (n : ℕ)
    (havoid : Int.fract ((16 : ℝ) ^ n * x) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16)) :
    Int.fract ((16 : ℝ) ^ n * x) < 1 / 16 ∧ 0 < Int.fract ((16 : ℝ) ^ n * x) ∨
      15 / 16 < Int.fract ((16 : ℝ) ^ n * x) := by
  have hne : ∀ k : ℤ, Int.fract ((16 : ℝ) ^ n * x) ≠ (k : ℝ) / 16 := by
    intro k heq
    apply hx
    refine ⟨((16 : ℤ) * ⌊(16 : ℝ) ^ n * x⌋ + k : ℚ) / (16 * (16 : ℚ) ^ n), ?_⟩
    have hf := Int.floor_add_fract ((16 : ℝ) ^ n * x)
    have hpow : (0 : ℝ) < (16 : ℝ) ^ n := by positivity
    push_cast
    field_simp
    linarith
  have h0 : 0 ≤ Int.fract ((16 : ℝ) ^ n * x) := Int.fract_nonneg _
  have hne0 : Int.fract ((16 : ℝ) ^ n * x) ≠ 0 := by simpa using hne 0
  have hne1 : Int.fract ((16 : ℝ) ^ n * x) ≠ 1 / 16 := by simpa using hne 1
  have hne15 : Int.fract ((16 : ℝ) ^ n * x) ≠ 15 / 16 := by simpa using hne 15
  by_cases hlt : Int.fract ((16 : ℝ) ^ n * x) ≤ 1 / 16
  · exact Or.inl ⟨lt_of_le_of_ne hlt hne1, lt_of_le_of_ne h0 hne0.symm⟩
  · right
    by_contra hle
    push Not at hlt hle
    exact havoid ⟨hlt, lt_of_le_of_ne hle hne15⟩

/-- **Finitary `{15, 17}` telescoping window upper bound:** If an irrational `x` avoids
`Set.Ioo (1 / 16) (15 / 16)` across all shifts `n ∈ [N₀, N₀ + N]`, then the window sum of
`289 * distInt (15 * 16 ^ n * x) ^ 2 + 225 * distInt (17 * 16 ^ n * x) ^ 2` over `[N₀, N₀ + N)`
is strictly below `4 * N + 255 / 128`. -/
theorem irrational_joint_15_17_distInt_sq_sum_lt {x : ℝ} (hx : Irrational x) (N₀ N : ℕ)
    (havoid : ∀ n ∈ Finset.Icc N₀ (N₀ + N),
      Int.fract ((16 : ℝ) ^ n * x) ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16)) :
    ∑ n ∈ Finset.Ico N₀ (N₀ + N),
        (289 * (distInt (15 * (16 : ℝ) ^ n * x)) ^ 2 +
          225 * (distInt (17 * (16 : ℝ) ^ n * x)) ^ 2) <
      4 * (N : ℝ) + 255 / 128 := by
  have hstep : ∀ n ∈ Finset.Ico N₀ (N₀ + N),
      289 * (distInt (15 * (16 : ℝ) ^ n * x)) ^ 2 +
          225 * (distInt (17 * (16 : ℝ) ^ n * x)) ^ 2 =
        4 * (hexEndBit (Int.fract ((16 : ℝ) ^ (n + 1) * x)) -
              hexEndBit (Int.fract ((16 : ℝ) ^ n * x))) ^ 2 +
          510 * ((hexEndSigned (Int.fract ((16 : ℝ) ^ (n + 1) * x))) ^ 2 -
              (hexEndSigned (Int.fract ((16 : ℝ) ^ n * x))) ^ 2) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have h0 := irrational_fract_sixteen_pow_avoid_endpoints hx n
      (havoid n (Finset.mem_Icc.mpr ⟨hn.1, by omega⟩))
    have h1 := irrational_fract_sixteen_pow_avoid_endpoints hx (n + 1)
      (havoid (n + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    exact joint_15_17_distInt_sq_step x n
      (h0.imp And.left id) (h1.imp And.left id)
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
  have hbit_le : ∀ n ∈ Finset.Ico N₀ (N₀ + N),
      4 * (hexEndBit (Int.fract ((16 : ℝ) ^ (n + 1) * x)) -
            hexEndBit (Int.fract ((16 : ℝ) ^ n * x))) ^ 2 ≤ 4 := by
    intro n _
    unfold hexEndBit
    split_ifs <;> norm_num
  have hsum_bit :
      ∑ n ∈ Finset.Ico N₀ (N₀ + N),
        4 * (hexEndBit (Int.fract ((16 : ℝ) ^ (n + 1) * x)) -
              hexEndBit (Int.fract ((16 : ℝ) ^ n * x))) ^ 2 ≤ 4 * (N : ℝ) := by
    calc
      ∑ n ∈ Finset.Ico N₀ (N₀ + N),
          4 * (hexEndBit (Int.fract ((16 : ℝ) ^ (n + 1) * x)) -
                hexEndBit (Int.fract ((16 : ℝ) ^ n * x))) ^ 2
        ≤ ∑ _n ∈ Finset.Ico N₀ (N₀ + N), (4 : ℝ) := Finset.sum_le_sum hbit_le
      _ = 4 * (N : ℝ) := by
        simp [mul_comm]
  have htele : ∀ m : ℕ,
      ∑ n ∈ Finset.Ico N₀ (N₀ + m),
        510 * ((hexEndSigned (Int.fract ((16 : ℝ) ^ (n + 1) * x))) ^ 2 -
            (hexEndSigned (Int.fract ((16 : ℝ) ^ n * x))) ^ 2) =
      510 * ((hexEndSigned (Int.fract ((16 : ℝ) ^ (N₀ + m) * x))) ^ 2 -
          (hexEndSigned (Int.fract ((16 : ℝ) ^ N₀ * x))) ^ 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
        ring
  rw [htele N]
  have hend_N : (hexEndSigned (Int.fract ((16 : ℝ) ^ (N₀ + N) * x))) ^ 2 < 1 / 256 := by
    have hN := irrational_fract_sixteen_pow_avoid_endpoints hx (N₀ + N)
      (havoid (N₀ + N) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
    have h1 : Int.fract ((16 : ℝ) ^ (N₀ + N) * x) < 1 := Int.fract_lt_one _
    unfold hexEndSigned hexEndBit
    rcases hN with ⟨hlo, hpos⟩ | hhi
    · split_ifs with h
      · nlinarith
      · exact False.elim (h hlo)
    · split_ifs with h
      · linarith
      · nlinarith
  have hend_0 : 0 ≤ (hexEndSigned (Int.fract ((16 : ℝ) ^ N₀ * x))) ^ 2 := sq_nonneg _
  linarith

/-- Contrapositive finitary `{15, 17}` window visitation criterion: if the `{15, 17}`
quadratic-distance sum on `[N₀, N₀ + N)` is at least `4 * N + 255 / 128`, then an irrational `x`
visits `Set.Ioo (1 / 16) (15 / 16)` at some shift `n ∈ [N₀, N₀ + N]`. -/
theorem irrational_exists_mem_Ioo_one_sixteenth_of_joint_15_17_sum_ge
    {x : ℝ} (hx : Irrational x) (N₀ N : ℕ)
    (hsum : 4 * (N : ℝ) + 255 / 128 ≤
      ∑ n ∈ Finset.Ico N₀ (N₀ + N),
        (289 * (distInt (15 * (16 : ℝ) ^ n * x)) ^ 2 +
          225 * (distInt (17 * (16 : ℝ) ^ n * x)) ^ 2)) :
    ∃ n ∈ Finset.Icc N₀ (N₀ + N),
      Int.fract ((16 : ℝ) ^ n * x) ∈ Set.Ioo (1 / 16 : ℝ) (15 / 16) := by
  by_contra hnot
  push Not at hnot
  exact not_lt_of_ge hsum (irrational_joint_15_17_distInt_sq_sum_lt hx N₀ N hnot)

/-- Conditional cofinal `(1 / 16, 15 / 16)` visitation criterion from `{15, 17}` quadratic
distances for any irrational `x : ℝ`. -/
theorem irrational_cofinal_mem_Ioo_one_sixteenth_of_joint_15_17
    {x : ℝ} (hx : Irrational x)
    (havg : ∀ M : ℕ, ∃ N₀ ≥ M, ∃ N : ℕ,
      4 * (N : ℝ) + 255 / 128 ≤
        ∑ n ∈ Finset.Ico N₀ (N₀ + N),
          (289 * (distInt (15 * (16 : ℝ) ^ n * x)) ^ 2 +
            225 * (distInt (17 * (16 : ℝ) ^ n * x)) ^ 2)) :
    ∀ M : ℕ, ∃ n ≥ M,
      Int.fract ((16 : ℝ) ^ n * x) ∈ Set.Ioo (1 / 16 : ℝ) (15 / 16) := by
  intro M
  obtain ⟨N₀, hN₀, N, hsum⟩ := havg M
  obtain ⟨n, hn_mem, hhit⟩ :=
    irrational_exists_mem_Ioo_one_sixteenth_of_joint_15_17_sum_ge hx N₀ N hsum
  rw [Finset.mem_Icc] at hn_mem
  exact ⟨n, le_trans hN₀ hn_mem.1, hhit⟩

/-- Conditional `Real.pi` instantiation of
`irrational_cofinal_mem_Ioo_one_sixteenth_of_joint_15_17` via `irrational_pi`. -/
theorem pi_cofinal_mem_Ioo_one_sixteenth_of_joint_15_17
    (havg : ∀ M : ℕ, ∃ N₀ ≥ M, ∃ N : ℕ,
      4 * (N : ℝ) + 255 / 128 ≤
        ∑ n ∈ Finset.Ico N₀ (N₀ + N),
          (289 * (distInt (15 * (16 : ℝ) ^ n * Real.pi)) ^ 2 +
            225 * (distInt (17 * (16 : ℝ) ^ n * Real.pi)) ^ 2)) :
    ∀ M : ℕ, ∃ n ≥ M,
      Int.fract ((16 : ℝ) ^ n * Real.pi) ∈ Set.Ioo (1 / 16 : ℝ) (15 / 16) :=
  irrational_cofinal_mem_Ioo_one_sixteenth_of_joint_15_17 irrational_pi havg

end PiDisjunctivity
