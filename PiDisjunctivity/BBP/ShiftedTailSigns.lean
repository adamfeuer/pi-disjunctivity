/-
Copyright (c) 2026 Adam Feuer. All rights reserved.
SPDX-License-Identifier: MIT
Authors: Adam Feuer
-/
module

public import PiDisjunctivity.BBP.ShiftedTailExpansion
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

/-! Signs of the shifted BBP remainders at the two endpoint shifts. -/
public section
namespace PiDisjunctivity.BBPAsymptotics

private theorem shiftedTailRemainderTerm_factored (K N D r : ℕ) :
    let X : ℝ := 8 * N
    let f : ℝ → ℝ := fun c =>
      (8 * (D : ℝ) - (8 * (r : ℝ) + c)) ^ K /
        (X - (8 * (D : ℝ) - (8 * (r : ℝ) + c)))
    shiftedTailRemainderTerm K N D r =
      (4 * f 9 - 2 * f 12 - f 13 - f 14) / (X ^ K * (16 : ℝ) ^ (r + 1)) := by
  dsimp only [shiftedTailRemainderTerm, bbpMomentNumerator]
  push_cast
  simp only [mul_comm ((8 * (N : ℝ)) ^ K), ← div_div, sub_div, mul_div_assoc]
  ring

private theorem pow_div_add_lt (K : ℕ) (hK : 0 < K) (X u v : ℝ)
    (hX : 0 < X) (hu : 0 < u) (huv : u < v) :
    u ^ K / (X + u) < v ^ K / (X + v) := by
  have hv := hu.trans huv
  have h : u / (X + u) < v / (X + v) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [mul_pos hX (sub_pos.mpr huv)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hK)
  simp only [pow_succ, mul_div_assoc]
  calc
    _ ≤ v ^ k * (u / (X + u)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le huv.le _) (by positivity)
    _ < _ := mul_lt_mul_of_pos_left h (by positivity)

/-- At shift one, a positive even-order remainder is strictly negative term by term. -/
theorem shiftedTailRemainderTerm_one_lt_zero (K N r : ℕ) (hK : 0 < K)
    (hEven : Even K) (hN : 0 < N) : shiftedTailRemainderTerm K N 1 r < 0 := by
  rw [shiftedTailRemainderTerm_factored]
  simp only [Nat.cast_one]
  let X : ℝ := 8 * N
  let f : ℝ → ℝ := fun u => u ^ K / (X + u)
  let w : ℝ := 8 * r
  have he (c : ℝ) : (8 * 1 - (8 * (r : ℝ) + c)) ^ K /
      (X - (8 * 1 - (8 * (r : ℝ) + c))) = f (w + c - 8) := by
    rw [show 8 * 1 - (8 * (r : ℝ) + c) = -(w + c - 8) by dsimp [w]; ring,
      hEven.neg_pow, sub_neg_eq_add]
  rw [he 9, he 12, he 13, he 14]
  apply div_neg_of_neg_of_pos _ (by positivity)
  have hX : 0 < X := by dsimp [X]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hf (c : ℝ) (hc : 9 < c) : f (w + 9 - 8) < f (w + c - 8) :=
    pow_div_add_lt K hK X _ _ hX (by linarith) (by linarith)
  linarith only [hf 12 (by norm_num), hf 13 (by norm_num), hf 14 (by norm_num)]

/-- The full shifted remainder at shift one is strictly negative at positive even order. -/
theorem shiftedTailRemainder_one_lt_zero (K N : ℕ) (hK : 0 < K)
    (hEven : Even K) (hN : 0 < N) : shiftedTailRemainder K N 1 < 0 := by
  have hs := hasSum_shiftedTailRemainder K N 1 hN (by omega)
  have ht (r : ℕ) := shiftedTailRemainderTerm_one_lt_zero K N r hK hEven hN
  have hp := hs.neg.summable.tsum_pos (fun r => (neg_pos.mpr (ht r)).le) 0
    (neg_pos.mpr (ht 0))
  rw [hs.neg.tsum_eq] at hp
  exact neg_pos.mp hp

private theorem pow_gap_ge (K : ℕ) (hK : 2 ≤ K) (u v : ℝ)
    (hv : 0 ≤ v) (hvu : v ≤ u) :
    2 * (u - v) * v ^ (K - 1) ≤ u ^ K - v ^ K := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, K = k + 2 := ⟨K - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega, pow_succ v k, pow_add u k 2, pow_add v k 2]
  calc
    _ ≤ v ^ k * u ^ 2 - v ^ k * v ^ 2 := by
      nlinarith only [mul_nonneg (pow_nonneg hv k) (sq_nonneg (u - v))]
    _ ≤ _ :=
      sub_le_sub_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hvu k)
        (sq_nonneg u)) _

private theorem pow_div_sub_gap_ge (K : ℕ) (hK : 2 ≤ K) (X u v : ℝ)
    (hv : 0 ≤ v) (hvu : v ≤ u) (huX : u < X) :
    2 * (u - v) * v ^ (K - 1) / X ≤ u ^ K / (X - u) - v ^ K / (X - v) := by
  have hu := hv.trans hvu
  have hX := hu.trans_lt huX
  have hXu := sub_pos.mpr huX
  have hXv := sub_pos.mpr (hvu.trans_lt huX)
  have hpow := pow_le_pow_left₀ hv hvu K
  calc
    _ ≤ (u ^ K - v ^ K) / X :=
      div_le_div_of_nonneg_right (pow_gap_ge K hK u v hv hvu) hX.le
    _ ≤ (u ^ K - v ^ K) / (X - v) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hpow) hXv (by linarith)
    _ = u ^ K / (X - v) - v ^ K / (X - v) := sub_div _ _ _
    _ ≤ _ := sub_le_sub_right
      (div_le_div_of_nonneg_left (pow_nonneg hu K) hXu (by linarith)) _

private theorem shiftedTailRemainderTerm_prefix_lower (K N D r : ℕ) (hK : 2 ≤ K)
    (hD : D ≤ N) (hr : r + 2 ≤ D) :
    30 * (8 * (D : ℝ) - (8 * (r : ℝ) + 14)) ^ (K - 1) /
        ((8 * (N : ℝ)) ^ (K + 1) * (16 : ℝ) ^ (r + 1)) ≤
      shiftedTailRemainderTerm K N D r := by
  let X : ℝ := 8 * N
  let w : ℝ := 8 * (D : ℝ) - 8 * (r : ℝ)
  let f : ℝ → ℝ := fun c => (w - c) ^ K / (X - (w - c))
  let b : ℝ := w - 14
  have hN : 0 < N := by omega
  have hX : 0 < X := by dsimp [X]; positivity
  have hD' : (D : ℝ) ≤ N := by exact_mod_cast hD
  have hr' : (r : ℝ) + 2 ≤ D := by exact_mod_cast hr
  have hb : 0 ≤ b := by dsimp [b, w]; linarith
  have hwX : w - 9 < X := by dsimp [w, X]; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hf (c : ℝ) (hc9 : 9 ≤ c) (hc14 : c ≤ 14) :
      2 * (c - 9) * b ^ (K - 1) / X ≤ f 9 - f c := by
    have hbase : 0 ≤ w - c := by dsimp [b] at hb; linarith
    have hgap := pow_div_sub_gap_ge K hK X (w - 9) (w - c)
      hbase (by linarith) hwX
    calc
      _ ≤ 2 * (c - 9) * (w - c) ^ (K - 1) / X := by
        apply div_le_div_of_nonneg_right _ hX.le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb (by dsimp [b]; linarith) _)
          (by linarith)
      _ = 2 * ((w - 9) - (w - c)) * (w - c) ^ (K - 1) / X := by ring
      _ ≤ _ := hgap
  have hnumer : 30 * b ^ (K - 1) / X ≤ 4 * f 9 - 2 * f 12 - f 13 - f 14 := by
    have h12 := hf 12 (by norm_num) (by norm_num)
    have h13 := hf 13 (by norm_num) (by norm_num)
    have h14 := hf 14 (by norm_num) (by norm_num)
    ring_nf at h12 h13 h14 ⊢
    linarith only [h12, h13, h14]
  have hp (c : ℝ) : 8 * (D : ℝ) - (8 * (r : ℝ) + c) = w - c := by dsimp [w]; ring
  rw [shiftedTailRemainderTerm_factored]
  dsimp only []
  rw [hp 9, hp 12, hp 13, hp 14]
  change 30 * (w - 14) ^ (K - 1) / (X ^ (K + 1) * 16 ^ (r + 1)) ≤
    (4 * f 9 - 2 * f 12 - f 13 - f 14) / (X ^ K * 16 ^ (r + 1))
  calc
    _ = (30 * b ^ (K - 1) / X) / (X ^ K * 16 ^ (r + 1)) := by
      rw [div_div, pow_succ]
      congr 1
      ring
    _ ≤ _ := div_le_div_of_nonneg_right hnumer (by positivity)

private theorem shiftedTailRemainderTerm_add_sub_one (K N D r : ℕ) (hD : 1 ≤ D) :
    shiftedTailRemainderTerm K N D (r + (D - 1)) =
      shiftedTailRemainderTerm K N 1 r / (16 : ℝ) ^ (D - 1) := by
  have hdCast : (D : ℝ) = ((D - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show D = D - 1 + 1 by omega)
  rw [shiftedTailRemainderTerm_factored, shiftedTailRemainderTerm_factored]
  dsimp only []
  simp only [Nat.cast_add, Nat.cast_one]
  have hp (c : ℝ) :
      8 * (D : ℝ) - (8 * ((r : ℝ) + ((D - 1 : ℕ) : ℝ)) + c) =
        8 * 1 - (8 * (r : ℝ) + c) := by linarith only [hdCast]
  rw [hp 9, hp 12, hp 13, hp 14, show r + (D - 1) + 1 = r + 1 + (D - 1) by omega,
    pow_add, div_div, mul_assoc]

private theorem shiftedTailRemainder_split (K N D : ℕ) (hN : 0 < N)
    (hD : D ≤ N) (hD1 : 1 ≤ D) :
    shiftedTailRemainder K N D =
      (∑ r ∈ Finset.range (D - 1), shiftedTailRemainderTerm K N D r) +
        shiftedTailRemainder K N 1 / (16 : ℝ) ^ (D - 1) := by
  have hs := (hasSum_shiftedTailRemainder K N D hN hD).summable.sum_add_tsum_nat_add (D - 1)
  simp only [shiftedTailRemainderTerm_add_sub_one K N D _ hD1, tsum_div_const] at hs
  exact hs.symm

private theorem twice_nat_le_sixteen_pow (D : ℕ) (hD : 3 ≤ D) :
    2 * (D : ℝ) ≤ (16 : ℝ) ^ (D - 2) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, D = d + 3 := ⟨D - 3, by omega⟩
  rw [show d + 3 - 2 = d + 1 by omega]
  push_cast
  clear hD
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Nat.cast_succ, pow_succ (16 : ℝ) (d + 1)]
    linarith only [ih, Nat.cast_nonneg (α := ℝ) d]

private theorem shiftedTailRemainder_suffix_bound (K N D : ℕ) (hK : 2 ≤ K)
    (hKD : K + 5 ≤ D) (hN : 0 < N) (hD : 2 * D ≤ N) :
    |shiftedTailRemainder K N 1 / (16 : ℝ) ^ (D - 1)| ≤
      (8 * (D : ℝ) - 14) ^ (K - 1) / (2 * (8 * (N : ℝ)) ^ (K + 1)) := by
  let b : ℝ := 8 * (D : ℝ) - 14
  let A : ℝ := 8 * ((1 : ℝ) + K + 2)
  let Q : ℝ := (16 : ℝ) ^ (D - 1)
  let X : ℝ := 8 * N
  have hKD' : (K : ℝ) + 5 ≤ D := by exact_mod_cast hKD
  have hAb : A ≤ b := by dsimp [A, b]; linarith only [hKD']
  have hb : 0 ≤ b := (by dsimp [A]; positivity : 0 ≤ A).trans hAb
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hX : 0 < X := by dsimp [X]; positivity
  have hbQ : 4 * b ≤ Q := by
    calc
      4 * b ≤ 2 * (D : ℝ) * 16 := by dsimp [b]; linarith
      _ ≤ (16 : ℝ) ^ (D - 2) * 16 :=
        mul_le_mul_of_nonneg_right (twice_nat_le_sixteen_pow D (by omega)) (by norm_num)
      _ = Q := by rw [← pow_succ, show D - 2 + 1 = D - 1 by omega]
  have hhalf : 2 * b / Q ≤ 1 / 2 := by
    apply (div_le_iff₀ hQ).2
    linarith only [hbQ]
  have hA_pow := pow_le_pow_left₀ (by dsimp [A]; positivity : 0 ≤ A) hAb K
  have hbp : b ^ K = b ^ (K - 1) * b := by
    rw [← pow_succ, show K - 1 + 1 = K by omega]
  change |shiftedTailRemainder K N 1 / Q| ≤ b ^ (K - 1) / (2 * X ^ (K + 1))
  rw [abs_div, abs_of_pos hQ]
  calc
    _ ≤ (2 * A ^ K / X ^ (K + 1)) / Q := by
      apply div_le_div_of_nonneg_right _ hQ.le
      simpa only [A, X, Nat.cast_one] using shiftedTail_remainder_bound K N 1 hN (by omega)
    _ ≤ (2 * b ^ K / X ^ (K + 1)) / Q := by
      apply div_le_div_of_nonneg_right _ hQ.le
      apply div_le_div_of_nonneg_right _ (pow_nonneg hX.le _)
      exact mul_le_mul_of_nonneg_left hA_pow (by norm_num)
    _ = (2 * b / Q) * (b ^ (K - 1) / X ^ (K + 1)) := by rw [hbp]; ring
    _ ≤ (1 / 2) * (b ^ (K - 1) / X ^ (K + 1)) :=
      mul_le_mul_of_nonneg_right hhalf (by positivity)
    _ = _ := by ring

/-- For order at least two and a sufficiently large shift, the actual remainder
is at least one reciprocal power of the expansion anchor. -/
theorem shiftedTailRemainder_lower (K N D : ℕ) (hK : 2 ≤ K) (hKD : K + 5 ≤ D)
    (hD : 2 * D ≤ N) :
    1 / (8 * (N : ℝ)) ^ (K + 1) ≤ shiftedTailRemainder K N D := by
  have hN : 0 < N := by omega
  have hDN : D ≤ N := by omega
  let b : ℝ := 8 * (D : ℝ) - 14
  let X : ℝ := 8 * N
  let C : ℝ := b ^ (K - 1) / X ^ (K + 1)
  let S : ℝ := ∑ r ∈ Finset.range (D - 1), shiftedTailRemainderTerm K N D r
  let T : ℝ := shiftedTailRemainder K N 1 / (16 : ℝ) ^ (D - 1)
  have hX : 0 < X := by dsimp [X]; positivity
  have hD' : (7 : ℝ) ≤ D := by exact_mod_cast (show 7 ≤ D by omega)
  have hb : 1 ≤ b := by dsimp [b]; linarith only [hD']
  have hC : 0 ≤ C := by
    have hb0 := zero_le_one.trans hb
    dsimp [C]
    positivity
  have hCS : 3 / 2 * C ≤ S := by
    have h0 : shiftedTailRemainderTerm K N D 0 ≤ S := by
      apply Finset.single_le_sum _ (Finset.mem_range.mpr (by omega))
      intro r hr
      refine le_trans ?_ (shiftedTailRemainderTerm_prefix_lower K N D r hK hDN
        (by have := Finset.mem_range.mp hr; omega))
      have hr' : (r : ℝ) + 2 ≤ D := by
        exact_mod_cast (show r + 2 ≤ D by have := Finset.mem_range.mp hr; omega)
      have hbase : 0 ≤ 8 * (D : ℝ) - (8 * (r : ℝ) + 14) := by linarith only [hr']
      positivity
    have hhead := shiftedTailRemainderTerm_prefix_lower K N D 0 hK hDN (by omega)
    norm_num only [Nat.cast_zero, mul_zero, zero_add, Nat.zero_add, pow_one] at hhead
    change 30 * b ^ (K - 1) / (X ^ (K + 1) * 16) ≤ _ at hhead
    have hhead' : (30 / 16) * C ≤ S := by
      calc
        _ = 30 * b ^ (K - 1) / (X ^ (K + 1) * 16) := by dsimp [C]; ring
        _ ≤ _ := hhead.trans h0
    exact (mul_le_mul_of_nonneg_right (by norm_num) hC).trans hhead'
  have hCT : -(C / 2) ≤ T := by
    have hsuf := (abs_le.mp (shiftedTailRemainder_suffix_bound K N D hK hKD hN hD)).1
    change -(b ^ (K - 1) / (2 * X ^ (K + 1))) ≤ T at hsuf
    have he : C / 2 = b ^ (K - 1) / (2 * X ^ (K + 1)) := by dsimp [C]; ring
    rwa [he]
  rw [shiftedTailRemainder_split K N D hN hDN (by omega)]
  change 1 / X ^ (K + 1) ≤ S + T
  calc
    _ ≤ C := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hX.le _)
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hb (K - 1)
    _ ≤ _ := by linarith only [hCS, hCT]

end PiDisjunctivity.BBPAsymptotics
