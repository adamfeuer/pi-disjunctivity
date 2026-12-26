# Minimal Thue–Morse subshift dynamics, one-sided thresholds, and depth-one supercritical `271 / 4352` BBP criteria

**Research Cycle 11 (`K = 2` Portfolio — 2026-12-26 UTC):**
- **Core (`~80%`, `Traction-Ladder Rung 2` + depth-`k = 1` supercritical `271 / 4352` rational BBP-prefix criteria, explicitly distinct from universal visitation `V`):** Kernel-checked in [`PiDisjunctivity/BBP/ThueMorseSubshift.lean`](../PiDisjunctivity/BBP/ThueMorseSubshift.lean) (`2,657` LOC, `3` `@[expose]` definitions + `18` public theorems + `8` private definitions + `61` private lemmas = `90` declarations, `0` unreachable private declarations under directed call-graph audit, `0` `WeylDifferencing` or `Stoneham` modules in its `20`-module transitive project closure, root-exported via [`PiDisjunctivity.lean`](../PiDisjunctivity.lean), and audited with `3` definition type checks + `4` definitional `rfl` checks, `18` full-type `@` theorem signature checks, `5` concrete theorem-instantiating boundary `example` blocks, and `18` `#print axioms` guards in [`Test.lean`](../Test.lean)).
- **`#2` Scout (`~20%`, `Gate 0`–`Gate 1` paper & exact arithmetic, `0` Lean spend):** Paper proofs and finite-prefix exact-arithmetic verification of `(S3)` (`Ω_TM` closure and self-contained uniform `μ(H(u)) ≤ 6` Diophantine upper bound across all `u ∈ Ω_TM`, giving `2^{\aleph_0}` non-`2`-automatic, non-`2`-Mahler transcendental critical avoiders with `μ(x) ≤ 6 < 7.10321` under `S_k^min < 2^k`; canonical minimal-offset decomposition `v = a^{S_1^min(v)} μ(v')` with `S_k^min(u) = ∑_{i < k} m_i 2^i` and 4-way disjoint offset partition; explicit regime-*(iii)* `sup_k (S_k^min - 2^k) = ∞` concatenation family `u_*(m) = ∏_{k ≥ 0} (μ^k(0))^{m_k}` separating individual `2`-automatic / `𝓜_2` examples `u_*(2)` and run-bounded `u_*(1, 2, 2, ...)` and the individual non-`2`-automatic superlinear witness `u_*(k + 2)` from `2^{\aleph_0}` non-`2`-automatic, non-`2`-Mahler run-bounded `μ(x) ≤ 5 < 7.10321` (`m_0 = 1, m_2 = 3, m_i ∈ {2, 3}`) and arbitrarily fast-growing subfamilies; and uniform prefix-square stammering `|U_k| < 3 |V_k|` on `Ω_TM`; [`m4-non-bbp-candidate-bases.md` §7](m4-non-bbp-candidate-bases.md#7-research-cycle-11-s3-thuemorse-subshift-closure-canonical-minimal-offset-decomposition-and-gate-1-parking-2026-12-26-utc)), parking the tested standalone and joint `(S3)` exclusions at `Gate 1`.
- **Open-problem boundary:** `V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain **open**. Because `ThueMorseSubshift.lean` studies the critical Thue–Morse barrier `τ_TM` and its supercritical depth-one `271 / 4352` neighborhood (`Traction-Ladder Rung 2` / critical-endpoint bridge), completing it does **not** claim unconditional progress on `V` and does **not** reset BBP's direct-`V` `R_same = 2` counter ahead of the scheduled Cycle 12 Strategy Review & Level `2.5` Basis-Point Audit.

---

## 1. Kernel-checked Lean formalization (`PiDisjunctivity/BBP/ThueMorseSubshift.lean`)

Building on [`PiDisjunctivity/BBP/ThueMorseThreshold.lean`](../PiDisjunctivity/BBP/ThueMorseThreshold.lean) without modifying any Cycle 10 declaration, `ThueMorseSubshift.lean` formalizes four layers of symbolic, dynamical, one-sided, and supercritical depth-one BBP arithmetic:

### 1.1 Public definitions and theorems (`3` `@[expose]` definitions, `18` public theorems)

1. **Minimal Thue–Morse subshift `Ω_TM` (`isInTMSubshift`, `tmHexVal`):**
   - `isInTMSubshift (w : ℕ → ℕ) : Prop := (∀ n : ℕ, w n ≤ 1) ∧ ∀ L : ℕ, ∃ p : ℕ, ∀ i < L, w i = thueMorseBit (p + i)` and `tmHexVal (w : ℕ → ℕ) : ℝ := ∑' j : ℕ, (15 * (w j : ℝ)) / (16 : ℝ) ^ (j + 1)`.
   - `isInTMSubshift_thueMorseBit : isInTMSubshift thueMorseBit`, `tmHexVal_thueMorseBit : tmHexVal thueMorseBit = thueMorseHexConst`, `isInTMSubshift_shift` (closure under `fun n => w (k + n)`), and `isInTMSubshift_comp` (closure under `fun n => 1 - w n`, proved via `thueMorseBit (2 ^ m + j) = 1 - thueMorseBit j` for `j < 2 ^ m`).
   - `irrational_tmHexVal_of_isInTMSubshift`: every `w ∈ Ω_TM` maps to an irrational real `tmHexVal w` (proved via a uniform `9 * P`-window non-periodicity bound on `thueMorseBit`: any period `P > 0` on a factor of length `9 * P` reduces by `2`-adic valuation descent `P = 2 * P'` or odd-period `8 * P`-window parity clash to a contradiction, simultaneously guaranteeing aperiodicity and cofinally many `0` and `1` digits).
   - `tmHexVal_orbit_not_mem_Ioo` and `tmHexVal_injOn_tmSubshift`: for every `w ∈ Ω_TM` and every `n : ℕ`, `Int.fract (16 ^ n * tmHexVal w) ∉ Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)`, and `tmHexVal` is injective on `Ω_TM`.
2. **Balanced `{0, F}` pair-alternation, `≤ 2` run bound, lacunary separation, and necessary `Ω_TM` `ω`-limit consequences:**
   - `irrational_critical_avoidance_pair_alternation_and_occupancy`: for any irrational `x` eventually avoiding `Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)`, there exists an aligned threshold `M₁ : ℕ` such that:
     1. every aligned pair `(M₁ + 2 * j, M₁ + 2 * j + 1)` splits between `Set.Ioc 0 thueMorseHexConst` and `Set.Ico (1 - thueMorseHexConst) 1` in opposite halves;
     2. every `3` consecutive steps from `n ≥ M₁` visit **both** `Set.Ioc 0 thueMorseHexConst` and `Set.Ico (1 - thueMorseHexConst) 1` (eliminating all irrational boundary orbits that spend `≥ 3` consecutive late steps in `(0, τ_TM]` or in `[1 - τ_TM, 1)`—such as `{0, F}` series with arbitrarily long `0`-runs or `F`-runs; note that [`CancellingDipoleCountermodel.lean`](../PiDisjunctivity/BBP/CancellingDipoleCountermodel.lean)'s `dipoleLimit K b` satisfies `dipoleLimit_fract_mem_Icc : Int.fract (16 ^ n * dipoleLimit K b) ∈ Set.Icc (1 / 5) (4 / 15) ⊂ Set.Ioo τ_TM (1 - τ_TM)` and is therefore already excluded directly from critical avoidance); and
     3. across every even horizon `[M₁, M₁ + 2 * L)`, exact occupancy holds (`L` steps `≤ thueMorseHexConst` and `L` steps `≥ 1 - thueMorseHexConst`).
   - `lacunaryHexZeroFConst : ℝ := ∑' r : ℕ, (15 : ℝ) / (16 : ℝ) ^ ((r + 1) ^ 2)` and `lacunaryHexZeroFConst_avoid_one_sixteenth_and_visit_thueMorse`: permanently avoids `Set.Ioo (1 / 16) (15 / 16)` across **all** `n : ℕ`, yet visits `Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)` cofinally along square-predecessor shifts `n = (m + 1) ^ 2 - 1` (`m ≥ 1`, where `Int.fract (16 ^ n * lacunaryHexZeroFConst) ∈ (15 / 16, 61441 / 65536] ⊂ (τ_TM, 1 - τ_TM)`), separating `{0, F}` digit restriction (`∉ (1/16, 15/16)`) from critical avoidance (`∉ (τ_TM, 1 - τ_TM)`).
   - `irrational_critical_avoidance_omega_limit_tmSubshift`: proves two **necessary** forward `ω`-limit consequences for any irrational `x` satisfying eventual critical avoidance `A(x)`: (1) every finite `< 1 / 16` threshold factor of length `L` eventually occurs in `thueMorseBit` (`∀ L, ∃ M, ∀ n ≥ M, ∃ p, ∀ i < L, (Int.fract (16 ^ (n + i) * x) < 1 / 16 ↔ thueMorseBit (p + i) = 0)`), and (2) **every** `tmHexVal w` (`w ∈ Ω_TM`) is a cofinal cluster point of `Int.fract (16 ^ n * x)` (so the `ω`-limit set of `x` contains the entire uncountable Cantor image `tmHexVal '' Ω_TM`). *(Note: the converse implication is **false**—for example, `u = ∏_{k ≥ 1} μ^k(0111)` is aperiodic, has every fixed-length factor eventually inside two aligned `μ^K`-blocks and hence in the Thue–Morse factor language, and clusters at every `tmHexVal w` for `w ∈ Ω_TM`, yet each block start `μ^k(0111) >_lex μ^k(0110)` yields cofinally many critical-interval visits in `(τ_TM, 1 - τ_TM)`.)*
3. **Sharp one-sided asymmetric thresholds & `0 ≤ bbpTail n` transfer:**
   - `irrational_cofinal_fract_mem_Ioo_left_thueMorse` and `irrational_cofinal_fract_mem_Ioo_right_thueMorse`: for every irrational `β`, every `a < thueMorseHexConst`, every `b > 1 - thueMorseHexConst`, and every `N : ℕ`, `Int.fract (16 ^ n * β)` visits `Set.Ioo a (1 - thueMorseHexConst)` cofinally and `Set.Ioo thueMorseHexConst b` cofinally.
     *(Kernel-checked mechanism:* if `Int.fract (16 ^ n * β)` missed `Set.Ioo a (1 - τ_TM)` from `N` onward (`a < τ_TM`), containment `(τ_TM, 1 - τ_TM) ⊂ (a, 1 - τ_TM)` immediately gives eventual critical avoidance from `N` onward. Because `τ_TM < 1 / 16 < 1 / 2` makes `τ_TM` an **interior point** of `Set.Ioo a (1 - τ_TM)`, applying `(irrational_critical_avoidance_omega_limit_tmSubshift β hβ havoid).2` to `w = thueMorseBit ∈ Ω_TM` with radius `ε = min (τ_TM - a) (1 - 2 * τ_TM) > 0` produces `n ≥ N` inside `Set.Ioo a (1 - τ_TM)`, contradiction. Symmetrically, `1 - τ_TM = tmHexVal (wordComp thueMorseBit)` is an interior point of `Set.Ioo τ_TM b` (`1 - τ_TM < b`), so clustering at `wordComp thueMorseBit ∈ Ω_TM` with `ε = min (1 - 2 * τ_TM) (b - (1 - τ_TM)) > 0` proves `irrational_cofinal_fract_mem_Ioo_right_thueMorse` directly.)*
   - `pi_orbit_and_bbpRecurrence_cofinal_asymmetric_thueMorse`: specializes both one-sided thresholds unconditionally to `Int.fract (16 ^ n * Real.pi)` and—using `0 ≤ bbpTail n` (via `bbpCoeffRat_pos` and `hasSum_bbpTail`, so `bbpRecurrence (n + 1) = Int.fract (16 ^ n * Real.pi) - bbpTail n` never crosses the unrelaxed upper endpoint `1 - thueMorseHexConst` from below)—transfers `Set.Ioo a (1 - thueMorseHexConst)` unconditionally to `bbpRecurrence (n + 1)` for every `a < thueMorseHexConst`.
4. **Supercritical `271 / 4352` depth-one circle-norm dichotomy & parity-free zero-`ε` BBP criteria:**
   - `bbpPartialSumRat_succ_add_self (s : ℕ) : bbpPartialSumRat (s + 1) + bbpPartialSumRat s = 17 * bbpPartialSumRat s + bbpCoeffRat (s + 1)`.
   - `irrational_avoid_supercritical_seventeen_norm_dichotomy`: for **every** irrational `x` and **every** `τ' < 271 / 4352` (covering `τ_TM` **and** every supercritical `τ' ∈ (τ_TM, 271 / 4352)`, since `271 / 4352 = wordHexVal (0 1 1 (0 1)^∞) = 255 / 4096 + 1 / (17 * 4096)`), eventual avoidance of `Set.Ioo τ' (1 - τ')` implies `∃ M₀ : ℕ, ∀ s ≥ M₀`:
     `realCircleNorm (17 * 16 ^ s * x) ≤ 17 * τ' - 1` **or** `realCircleNorm (17 * 16 ^ s * x) ∈ Set.Icc (17 * (1 - 16 * τ')) (17 * τ' / 16)`.
     In particular, `Irrational x` combined with eventual avoidance forces `τ_TM ≤ τ'` (via `irrational_cofinal_fract_mem_Ioo_thueMorse`), and for `τ_TM ≤ τ' < 271 / 4352` we have `0 < 17 * τ_TM - 1 ≤ 17 * τ' - 1 < 15 / 256 < 1 / 16 < 17 * (1 - 16 * τ') ≤ 17 * (1 - 16 * τ_TM) < 17 * τ_TM / 16 ≤ 17 * τ' / 16 < 271 / 4096`, so for all sufficiently late `s ≥ M₀`, `realCircleNorm (17 * 16 ^ s * x)` avoids BOTH the macroscopic **forbidden gap** `[15 / 256, 1 / 16]` AND the **upper wall** `[271 / 4096, 1 / 2]` across **both** parities!
   - `irrational_critical_avoidance_parity_norm_split`: under `Irrational x` and eventual critical avoidance `A(x)`, one parity class `r < 2` eventually stays in `[0, 17 * τ_TM - 1]` for all `j ≥ M₀`, while the opposite parity class `1 - r` visits `[17 * (1 - 16 * τ_TM), 17 * τ_TM / 16]` cofinally (`∀ J, ∃ j ≥ J`, triggered whenever the desubstituted word `v₁` has a transition `v₁ (q + 1) ≠ v₁ q`, which makes the cross-boundary pair `(1 - v₁ q, v₁ (q + 1))` in `μ(v₁)` a doublet `(0, 0)` or `(1, 1)`).
   - `bbp_supercritical_mem_Ioo_of_two_parity_ge_15_div_256`: **eliminates the `+ ε` margin** from Cycle 10's depth-`1` BBP criterion **and** upgrades the conclusion strictly above `τ_TM` to **every `δ < 271 / 4352`** on **both** `Int.fract (16 ^ n * Real.pi)` and `bbpRecurrence (n + 1)` under two-parity zero-`ε` exceedance `(15 / 256 : ℚ) ≤ ratCircleNorm (17 * bbpPartialSumRat (r + 2 * j) + bbpCoeffRat (r + 2 * j + 1))`.
     *(Proved without `sorry` via `supercritical_parity_switch_sum_id`: any parity-switching alternating chain `0 1 1 (0 1)^m 0 1 1` has finite prefix value `271 / 4352 + 239 / (17 * 16 ^ (2 * m + 6)) > 271 / 4352`, so doublet parity locks to one single parity class even for supercritical `τ' < 271 / 4352`!)*
   - `bbp_supercritical_mem_Ioo_of_parity_free_gap_or_upper_wall`: **eliminates BOTH the `+ ε` margin AND the `∀ r < 2` parity quantifier**: if **either**
     1. `∀ N₀ : ℕ, ∃ s ≥ N₀, ratCircleNorm (17 * bbpPartialSumRat s + bbpCoeffRat (s + 1)) ∈ Set.Icc (15 / 256 : ℚ) (1 / 16)` (cofinal forbidden-gap hits), **or**
     2. `∀ N₀ : ℕ, ∃ s ≥ N₀, (271 / 4096 : ℚ) ≤ ratCircleNorm (17 * bbpPartialSumRat s + bbpCoeffRat (s + 1))` (cofinal upper-wall hits),
     then **both** `Int.fract (16 ^ n * Real.pi)` and `bbpRecurrence (n + 1)` visit `Set.Ioo δ (1 - δ)` cofinally for **every `δ < 271 / 4352`** (in particular, at `δ = thueMorseHexConst` and at supercritical `δ_* = 622701683 / 10 ^ 10 > thueMorseHexConst`).

### 1.2 Unformalized paper analysis: conditional positive-tail disjunction & candidate distinguishing BBP hypotheses

The following paper analysis from Cycle 11 discovery (`Carbon f94ba706...` and `Astra 01a2b189-8ca7-77f3-a2aa-473d4e5815b4`, refined after initial review `01a2b1c5-5e16-77e0-a476-563e76e35354` `D2`/`D6`) is **not** kernel-checked in Lean:

1. **Conditional positive-tail disjunction under finite irrationality measure `μ(π) < ∞`:**
   Suppose for contradiction that `Real.pi` satisfied eventual critical avoidance `A(Real.pi)` (`Int.fract (16 ^ n * Real.pi) ∉ (τ_TM, 1 - τ_TM)` for all `n ≥ N₀`), encoding an aperiodic `SatisfiesTMLexBound` word `u` from `N₀` onward. By the canonical minimal-offset decomposition ([`m4-non-bbp-candidate-bases.md` §7.1](m4-non-bbp-candidate-bases.md#71-gate-0-paper-theorems-omega_mathrmtm-closure-canonical-minimal-offset-decomposition-and-regime-iii-witnesses)), `S_k^min(u) = ∑_{i < k} m_i 2^i`, and whenever `m_i ≥ 2`, `16 ^ (N₀ + S_i^min) * Real.pi` begins after its integer part with `(μ^i(a_i))^{m_i}` (`m_i` repetitions of a hexadecimal `{0, F}` block of period `2^i`), yielding a rational `p_i / q_i` of denominator `q_i = 16 ^ (N₀ + S_i^min) (16 ^ (2^i) - 1) < 16 ^ (N₀ + S_i^min + 2^i)` with `|Real.pi - p_i / q_i| < 16 ^ (-(N₀ + S_i^min + m_i 2^i))`. Under any finite irrationality measure `μ(π) < M < ∞` (e.g. `M = 8`, via Zeilberger–Zudilin 2020 `μ(π) < 7.10321`), `(m_i - M) 2^i ≤ (M - 1)(N₀ + S_i^min)` for all sufficiently large `i`, forcing at-most-exponential growth `S_k^min(u) = O(M^k)`—vastly smaller than `16 ^ (2 ^ (k - 1))`. To guarantee **cofinality** (`n_k → ∞`, avoiding the constant `n_k = N₀` trap on `v_k = t̄`), select a **strictly positive** index `j_k ≥ 1` with `v_k(j_k) = 1` at each depth `k ≥ 1`:
   - if `v_k(0) = 0`, let `r_k ≥ 1` be the length of `v_k`'s initial `0`-run (`v_k(r_k) = 1`, `1 ≤ r_k ≤ m_k + 1` by §7.1(2)) and set `j_k := r_k`;
   - if `v_k(0) = 1`, let `r_k ≥ 1` be the length of `v_k`'s initial `1`-run (`1 ≤ r_k ≤ m_k + 1`, `v_k(r_k) = 0`); since `(r_k - 1, r_k)` is `v_k`'s first `1 → 0` transition, `SatisfiesTMLexBound v_k` forbids `1000` (`no_triple_after_transition`), bounding the subsequent `0`-run starting at `r_k` to length `s_k ∈ {1, 2}` so that `v_k(r_k + s_k) = 1` at `j_k := r_k + s_k` (`2 ≤ j_k ≤ m_k + 3`).
   In both cases `1 ≤ j_k ≤ m_k + 3`, so `n_k := N₀ + S_k^min + j_k 2^k ≥ 2^k → ∞` (cofinal!) while `n_k ≤ N₀ + S_{k+1}^min + 3 · 2^k = O(M^{k+1})`. Because `v_k(j_k) = 1`, `u` begins an aligned `μ^k(1)` block at `n_k - N₀`, giving `1 - τ_TM ≤ Int.fract (16 ^ n_k * Real.pi) ≤ 1 - τ_TM + 1 / 16 ^ (2^k)`. Meanwhile, `A(m) = (4/(8m+1) - 4/(8m+4)) + (1/(8m+4) - 1/(8m+5)) + (1/(8m+4) - 1/(8m+6)) > 12 / (8m+4)^2 = 3 / (4(2m+1)^2)` for every `m ≥ 0`, so `bbpTail n_k > A(n_k + 1) / 16 > 3 / (64(2 n_k + 3)^2) = Ω(M^{-2k})`, strictly exceeding `16 ^ (-2^k)` for all large `k` while `bbpTail n_k < 1 - 2 τ_TM`. Subtracting `bbpTail n_k` in `bbpRecurrence (n_k + 1) = Int.fract (16 ^ n_k * Real.pi) - bbpTail n_k` therefore pushes `bbpRecurrence (n_k + 1)` into `(τ_TM, 1 - τ_TM)` for all sufficiently large `k`—so under `μ(π) < 8`, **at least one** of `Int.fract (16 ^ n * Real.pi)` and `bbpRecurrence (n + 1)` visits `(τ_TM, 1 - τ_TM)` cofinally. *(Crucial limitation: because `H(π) ↔ V` quantifies over **every** open interval `(a, b) ⊆ [0, 1]`, a cofinal disjunction between `t_n(π)` and `y_{n+1}` at the single fixed interval `(τ_TM, 1 - τ_TM)` does **not** refute `A(π)` by itself, because `y_{n+1}` can dip below `1 - τ_TM` by `O(n^{-2})` while `t_n(π)` remains at `1 - τ_TM + O(16^{-2^k})`.)*
2. **Missing input for cofinal depth-one BBP exceedance (`D2` / `D13` / `I5` scope boundary):**
   Discharging the conditional hypothesis of `bbp_supercritical_mem_Ioo_of_parity_free_gap_or_upper_wall` (or `bbp_supercritical_mem_Ioo_of_two_parity_ge_15_div_256`) requires an analytical mechanism forcing `ratCircleNorm (17 * bbpPartialSumRat s + bbpCoeffRat (s + 1))` into `[15 / 256, 1 / 16]` or `[271 / 4096, 1 / 2]` (or `≥ 15 / 256` across both parities) infinitely often. An informal exploration sketch (`Astra 01a2b189 §2.1`) proposing a non-negative completely monotone dyadic perturbation `x* - Real.pi = ∑ b_n 16^{-n}` to a permanently avoiding subshift target `x* = H(w) ∈ (0, 1)` (`w ∈ Ω_TM`) is **retracted** (`x* - Real.pi < 0` contradicts `b_n ≥ 0`; permanently avoiding subshift values `H(Ω_TM)` lie outside `(τ_TM, 1 - τ_TM)` and are bounded away from `{Real.pi} ≈ 0.14159 ∈ (τ_TM, 1 - τ_TM)`—whereas eventual critical avoiders `x_L = (⌊16^L {Real.pi}⌋ + τ_TM) / 16^L` can approximate `{Real.pi}` within `16^{-L}` while avoiding from index `L` onward—and simultaneous prescribed-sum / dyadic / completely monotone realization was not established). Candidate distinguishing features of actual BBP `A(n)`—such as fixed-degree rational-function structure `A(n) ∈ ℚ(n)` and bounded `2`-adic denominator valuation `v_2(den(A(n))) ≤ 1`—remain candidate inputs for Cycle 12 evaluation without claiming a necessity theorem restricting all possible proofs to those two properties.

---

## 2. Exact-arithmetic diagnostics (`cycle11_probe_v2.py`)

All Cycle 11 Core and `#2` Scout `(S3)` finite-prefix calculations are frozen in `/tmp/pi-m4-cycle11-probes-20261226/cycle11_probe_v2.py` (`21,377` bytes, SHA-256 `4bb552c0b2a132da61b0920bb36cb650ccd9d9c8ccac06cf560dd241ca135bf8`, 100% exact `int` / `Fraction` arithmetic with zero floating-point operations, fail-closed under `python3 -O`; superseding the initial-review snapshot `cycle11_probe.py` `cacdb5d0...`) with receipt `/tmp/pi-m4-cycle11-probes-20261226/receipt_v2.txt` (`1,357` bytes, SHA-256 `c2a88d5f9ea1e793ed96d41b3437773b2c3a164b8d25e21ad4127c0b2222e70a`):

1. **Supercritical `271 / 4352` bracket & depth-one BBP parity/gap/upper-wall counts (`13 ≤ s ≤ 259`, `247` certified steps):**
   - Certifies `271 / 4352 = 255 / 4096 + 1 / (17 * 4096)`, the exact alternating-chain parity-switch identity `255 / 4096 + ∑_{r < m} 15 / 16^(5 + 2r) + 255 / 16^(2m + 6) = 271 / 4352 + 239 / (17 * 16^(2m + 6))` across `0 ≤ m ≤ 8`, supercritical audit point `τ_hi < δ_* = 622701683 / 10^10 < 271 / 4352`, and strict ordering
     `0 < M_lo < M_hi < 15 / 256 < 1 / 16 < L_lo < L_hi < U_lo < U_hi < 271 / 4096 < 1 / 2`.
   - Across `13 ≤ s ≤ 259` (`247` steps: `123` even, `124` odd), evaluates `D_s = ratCircleNorm (17 * bbpPartialSumRat s + bbpCoeffRat (s + 1))` alongside a certified `12`-step exact rational lookahead interval for `realCircleNorm (17 * 16^s * Real.pi)` (using `16^s * π = S_{s+12} / 16^12 + bbpTail (s + 12) / 16^12` with the scaled-tail bound `0 < bbpTail n < 1 / 15 < 1`): the minimum distance of `D_s` to any of `{15 / 256, 1 / 16, 271 / 4096}` is certified in exact rational arithmetic to satisfy `390240 / 10^9 ≤ min_thresh_margin < 390241 / 10^9` (`≈ 3.9024 × 10^{-4} >> 16^{-12}`), with strict separation at all three threshold boundaries so `D_s` and `realCircleNorm (17 * 16^s * Real.pi)` have **identical** threshold classifications at every step `13 ≤ s ≤ 259`:

| Observable (`13 ≤ s ≤ 259`, `247` steps; `128` post-offset steps on avoiders) | Even `≥ 15 / 256` | Odd `≥ 15 / 256` | Forbidden gap `[15 / 256, 1 / 16]` | Parity-free upper wall `≥ 271 / 4096` |
| --- | --- | --- | --- | --- |
| **Actual BBP `D_s` & `realCircleNorm(17 · 16^s · π)`** | **`111 / 123` (`90.2%`)** | **`115 / 124` (`92.7%`)** | `0 / 247` (`0.0%`, uniform pred. `0.78%`) | **`222 / 247` (`89.9%`)** |
| `τ_TM` (`0 ≤ s < 128`) | `0 / 64` | `43 / 64` | `0 / 128` | `0 / 128` |
| `16 τ_TM` (`0 ≤ s < 128`) | `43 / 64` | `0 / 64` | `0 / 128` | `0 / 128` |
| `(01)^3 t` (`6 ≤ s < 134`, post-`S_2^min = 6`) | `0 / 64` | `43 / 64` | `0 / 128` | `0 / 128` |
| Self-similar `u_*(2)` (`2 ≤ s < 130`, post-`S_1^min = 2`) | `0 / 64` | `41 / 64` | `0 / 128` | `0 / 128` |

   - Also verifies `bbpPartialSumRat_succ_add_self` and the reduced-denominator valuation `d_{17}(s) := v_{17}(den(17 * S_s^(A) + A(s + 1))) ≥ 0` across the full recurrence range `0 ≤ s ≤ 259` (`s_rat` computed for `0 ≤ n ≤ 272`), distinguishing **record-high running maxima** `[(1, 1), (35, 2)]` (where `s + 1 = 2` introduces `8 * 2 + 1 = 17` and `s + 1 = 36` introduces `8 * 36 + 1 = 289 = 17^2`) from the **`17` consecutive-step increases** `d_{17}(s) > d_{17}(s - 1)` on `1 ≤ s ≤ 259` (`first5 = [(1, 0, 1), (7, 0, 1), (9, 0, 1), (11, 0, 1), (18, 0, 1)]`, e.g. multiplication by `17` clears `d_{17} = 1` after `s = 1` before `A(8)` re-introduces `17` at `s = 7` via `8 * 8 + 4 = 68 = 4 * 17`), and confirms `lacunaryHexZeroFConst` avoids `(1 / 16, 15 / 16)` across all `0 ≤ n ≤ 100` while hitting `(τ_TM, 1 - τ_TM)` at `[0, 3, 8, 15, 24, 35, 48, 63, 80, 99] = [r^2 - 1 : 1 ≤ r ≤ 10]`. *(Scope note: these `247` certified steps validate non-vacuity and negative-control separation on `13 ≤ s ≤ 259`; they do **not** prove cofinality `∀ N₀, ∃ s ≥ N₀`, which remains open.)*
2. **Part B (`#2` Scout `(S3)` finite-prefix checks & prefix-square stammering):**
   - Checks finite prefixes (`word_len = 16,384`) across shifts `0 ≤ k < 512` (separating strict finite-prefix undercut counts `lex512_lt` from exact available-prefix equality `lex512_eq`, where `u_*(1)`, `u_*(2)`, `u_*(1, 2, 2, ...)`, and `u_*(k + 2)` achieve `lex512_lt = 512, lex512_eq = 0` while `thueMorseBit` and `(01)^3 t` have `lex512_lt = 511, lex512_eq = 1` at `k = 0` and `k = 6` respectively) and checks finite-prefix minimal desubstitution offsets `[S_1^min, ..., S_6^min]` (`check_pairs = 64` aligned pairs per level, with explicit finite misaligned-pair witnesses rejecting every `0 ≤ s_prev < s` and validating all remaining complete pairs in the prefix) against the §7.1 paper formulas for `thueMorseBit` (`[0, 0, 0, 0, 0, 0]`), `u_*(1)` (`[1, 3, 7, 15, 31, 63]`), `u_*(2)` (`[2, 6, 14, 30, 62, 126]`), run-bounded `u_*(1, 2, 2, ...)` (`[1, 5, 13, 29, 61, 125]`, verifying `000=False, 111=False` alongside the period-`2` cube `(01)^3` at indices `1..6`), `u_*(k + 2)` (`[2, 8, 24, 64, 160, 384] = [K · 2^K]`), and `(01)^3 t` (`[0, 6, 6, 6, 6, 6]`), plus shortest prefix-square stammering `max |U| / |V| = 2 ≤ 4` across shifts `0 ≤ p < 128` of `thueMorseBit` (attained at `p = 3`, `|U| = 2, |V| = 1`); see [`m4-non-bbp-candidate-bases.md` §7](m4-non-bbp-candidate-bases.md#7-research-cycle-11-s3-thuemorse-subshift-closure-canonical-minimal-offset-decomposition-and-gate-1-parking-2026-12-26-utc) for the unbounded infinite-word paper proofs and `Gate 1` parking decision.

---

## 3. Frozen Cycle 11 probe source (`v2`) and execution receipt

### 3.1 `/tmp/pi-m4-cycle11-probes-20261226/cycle11_probe_v2.py` (`21377` bytes, SHA-256 `4bb552c0b2a132da61b0920bb36cb650ccd9d9c8ccac06cf560dd241ca135bf8`)

```python
#!/usr/bin/env python3
"""Cycle 11 exact-arithmetic verification probe v2 (`cycle11_probe_v2.py`).

Verifies in pure exact integer and rational (`fractions.Fraction`) arithmetic:
1. Part A (Core `PiDisjunctivity/BBP/ThueMorseSubshift.lean` diagnostics):
   - Supercritical rational threshold `271 / 4352 = wordHexVal(0 1 1 (0 1)^inf)`,
     exact alternating-chain parity-switch sum identity for `m = 0..8`, and
     certified rational enclosure of the depth-one (`k = 1`, multiplier `17`)
     forbidden gap `(17*tau_TM - 1, 17*(1 - 16*tau_TM))` containing
     `[15 / 256, 1 / 16]` and upper wall `17 * tau_TM / 16 < 271 / 4096`, plus
     supercritical audit witness `delta_* = 622701683 / 10^10 in (tau_TM, 271 / 4352)`.
   - Exact BBP depth-one observable
     `D_s = ratCircleNorm(17 * S_s^(A) + A(s + 1)) = ratCircleNorm(S_{s+1}^(A) + S_s^(A))`
     across `0 <= s <= 259` (`bbpPartialSumRat_succ_add_self` and `17`-adic
     denominator valuations: both record-high running maxima and all consecutive
     step increases `v_17(s) > v_17(s - 1)`) and across the tail-certified window
     `13 <= s <= 259` (`247` steps: `123` even, `124` odd), including strict
     boundary separation and exact rational lookahead certification that
     `realCircleNorm(17 * 16^s * pi)` has the identical threshold classifications
     on `13 <= s <= 259` with exact rational margin bracket
     `390240 / 10^9 <= min_thresh_margin < 390241 / 10^9`.
   - Negative controls on critical avoiders (`tau_TM`, `16 * tau_TM`, `(01)^3 t`,
     and self-similar `u_*(2)`) and lacunary `{0, F}` separation on
     `lacunaryHexZeroFConst` (`0 <= n <= 100`).
2. Part B (`#2` Scout `(S3)` finite-prefix exact-arithmetic checks):
   - Finite-prefix `SatisfiesTMLexBound` checks (`check_shifts = 512`,
     `word_len = 16384`, distinguishing strict finite-prefix undercut witnesses
     from exact available-prefix equality) and finite-prefix minimal
     desubstitution offsets `[S_1^min, ..., S_6^min]` (`check_pairs = 64` aligned
     pairs per level, with explicit finite misaligned-pair witnesses rejecting
     every earlier offset `< s`) across `thueMorseBit`, `u_*(1)`, `u_*(2)`
     (`u = 00 mu(u)`), run-bounded `u_*(1, 2, 2, ...)` (avoiding `000` and `111`
     while exhibiting the period-`2` cube `(01)^3` at indices `1..6`),
     `u_*(k + 2)` (`S_K^min = K * 2^K`), and `(01)^3 t`.
   - Shortest non-empty prefix-square stammering ratios `|U| / |V| <= 4`
     (`max |U| / |V| = 2`) across sampled `Omega_TM` shifts `0 <= p < 128`.

Fail-closed under `python3 -O` (`require` raises `AssertionError` directly).
"""

from __future__ import annotations

from fractions import Fraction
import sys
from typing import Callable


def require(cond: bool, msg: str) -> None:
    """Fail-closed check active even under `python3 -O`."""
    if not cond:
        raise AssertionError(msg)


def tm_bit(n: int) -> int:
    """Binary popcount parity `t_n in {0, 1}`."""
    return n.bit_count() % 2


def fract_rat(q: Fraction) -> Fraction:
    """Exact rational fractional part `q - floor(q) in [0, 1)`."""
    return q - (q.numerator // q.denominator)


def rat_circle_norm(q: Fraction) -> Fraction:
    """Exact rational circle distance `min(fract(q), 1 - fract(q)) in [0, 1/2]`."""
    f = fract_rat(q)
    return f if f <= Fraction(1, 2) else Fraction(1, 1) - f


def bbp_coeff_rat(k: int) -> Fraction:
    """Exact BBP term `A(k) = 4/(8k+1) - 2/(8k+4) - 1/(8k+5) - 1/(8k+6)`."""
    return (
        Fraction(4, 8 * k + 1)
        - Fraction(2, 8 * k + 4)
        - Fraction(1, 8 * k + 5)
        - Fraction(1, 8 * k + 6)
    )


def v_p_int(n: int, p: int) -> int:
    """Exact `p`-adic valuation of a nonzero integer `n`."""
    require(n != 0 and p >= 2, "v_p_int requires nonzero n and prime p >= 2")
    n_abs = abs(n)
    v = 0
    while n_abs % p == 0:
        n_abs //= p
        v += 1
    return v


def word_hex_enclosure(bits: list[int], depth: int) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure `[lo, hi]` of `H(w)` from `depth` `{0, 1}` symbols."""
    require(len(bits) >= depth, "insufficient word prefix for enclosure")
    acc = Fraction(0, 1)
    pow16 = 1
    for j in range(depth):
        pow16 *= 16
        if bits[j] == 1:
            acc += Fraction(15, pow16)
        else:
            require(bits[j] == 0, f"non-binary symbol at index {j}")
    return acc, acc + Fraction(1, pow16)


def mu_block(k: int, b: int = 0) -> list[int]:
    """Exact `2^k`-symbol Thue-Morse morphism image `mu^k(b)`."""
    w = [b]
    for _ in range(k):
        nxt: list[int] = []
        for x in w:
            nxt.extend((0, 1) if x == 0 else (1, 0))
        w = nxt
    return w


def build_u_star(m_fn: Callable[[int], int], min_len: int) -> list[int]:
    """Prefix of length `min_len` of `u_*(m) = prod_{k >= 0} (mu^k(0))^{m_k}`."""
    w: list[int] = []
    k = 0
    while len(w) < min_len:
        mk = m_fn(k)
        require(mk >= 1, "multiplicity m_k must be >= 1")
        blk = mu_block(k, 0)
        for _ in range(mk):
            w.extend(blk)
        k += 1
    return w[:min_len]


def check_tm_lex_prefix(w: list[int], check_shifts: int) -> tuple[bool, int, int]:
    """Check finite-prefix `SatisfiesTMLexBound` across shifts `0 <= k < check_shifts`
    against the available prefix `rem = len(w) - k` of `thueMorseBit`, returning
    `(ok, strict_lt_count, exact_prefix_eq_count)`.
    """
    require(len(w) >= check_shifts + 32, "word too short for requested check_shifts")
    t = [tm_bit(i) for i in range(len(w))]
    strict_lt = 0
    exact_eq = 0
    for k in range(check_shifts):
        rem = len(w) - k
        cand = w[k:] if w[k] == 0 else [1 - x for x in w[k:]]
        t_pref = t[:rem]
        if cand < t_pref:
            strict_lt += 1
        elif cand == t_pref:
            exact_eq += 1
        else:
            return False, strict_lt, exact_eq
    require(strict_lt + exact_eq == check_shifts, "prefix lex partition mismatch")
    return True, strict_lt, exact_eq


def minimal_desubst_offsets(
    w: list[int], max_k: int = 6, check_pairs: int = 64
) -> list[int]:
    """Compute finite-prefix minimal offsets `[S_1^min, ..., S_{max_k}^min]` on `w`
    by finding at each level `1 <= K <= max_k` the least shift `s >= 0` whose next
    `check_pairs` aligned adjacent pairs all lie in `{01, 10}` (with explicit
    misaligned-pair witnesses rejecting all `0 <= s_prev < s` within `check_pairs`
    pairs and verifying all remaining complete pairs in `cur[s:]`), then applying
    exact 2-block desubstitution (`01 -> 0`, `10 -> 1`).
    """
    out: list[int] = []
    cur = list(w)
    total_s = 0
    scale = 1
    for level in range(1, max_k + 1):
        found_s: int | None = None
        max_start = len(cur) - 2 * check_pairs
        require(max_start >= 0, f"prefix exhausted at level {level}")
        for s in range(max_start + 1):
            ok = True
            for p in range(check_pairs):
                if cur[s + 2 * p] == cur[s + 2 * p + 1]:
                    ok = False
                    break
            if ok:
                found_s = s
                break
        if found_s is None:
            raise AssertionError(f"no desubstitution offset at level {level}")
        for s_prev in range(found_s):
            require(
                any(
                    cur[s_prev + 2 * p] == cur[s_prev + 2 * p + 1]
                    for p in range(check_pairs)
                ),
                f"earlier offset {s_prev} lacked finite rejection witness at level {level}",
            )
        total_s += found_s * scale
        out.append(total_s)
        nxt: list[int] = []
        for idx in range(found_s, len(cur) - 1, 2):
            require(cur[idx] != cur[idx + 1], "misaligned pair in desubstitution")
            nxt.append(cur[idx])
        cur = nxt
        scale *= 2
    return out


def seventeen_norm_interval_from_word(
    w: list[int], s: int, extra_digits: int = 24
) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure `[lo, hi]` of `realCircleNorm(17 * 16^s * H(w))`
    using `s + extra_digits` hexadecimal `{0, F}` digits of `w`.
    """
    require(s + extra_digits <= len(w), "word prefix too short for norm interval")
    lo_y, hi_y = word_hex_enclosure(w[s:], extra_digits)
    lo_17 = 17 * lo_y
    hi_17 = 17 * hi_y
    k_lo = lo_17.numerator // lo_17.denominator
    k_hi = hi_17.numerator // hi_17.denominator
    require(k_lo == k_hi, f"integer boundary straddle at s={s}")
    f_lo = lo_17 - k_lo
    f_hi = hi_17 - k_hi
    if f_hi <= Fraction(1, 2):
        return f_lo, f_hi
    if f_lo >= Fraction(1, 2):
        return Fraction(1, 1) - f_hi, Fraction(1, 1) - f_lo
    raise AssertionError(f"half-integer boundary straddle at s={s}")


def main() -> None:
    # --- Part A1: Supercritical 271/4352 threshold & depth-1 bracket geometry ---
    tau_bits = [tm_bit(i) for i in range(64)]
    tau_lo, tau_hi = word_hex_enclosure(tau_bits, 32)

    sup_thresh = Fraction(255, 4096) + Fraction(1, 17 * 4096)
    require(sup_thresh == Fraction(271, 4352), "271/4352 identity mismatch")
    require(17 * sup_thresh - 1 == Fraction(15, 256), "17*(271/4352)-1 != 15/256")
    require(17 * (1 - 16 * sup_thresh) == Fraction(1, 16), "17*(1-16*(271/4352)) != 1/16")
    require(17 * sup_thresh / 16 == Fraction(271, 4096), "17*(271/4352)/16 != 271/4096")

    for m in range(9):
        lhs = (
            Fraction(255, 4096)
            + sum(Fraction(15, 16 ** (5 + 2 * r)) for r in range(m))
            + Fraction(255, 16 ** (2 * m + 6))
        )
        rhs = Fraction(271, 4352) + Fraction(239, 17 * (16 ** (2 * m + 6)))
        require(lhs == rhs, f"parity-switch sum identity failed at m={m}")

    delta_star = Fraction(622701683, 10**10)
    require(tau_hi < delta_star < sup_thresh, "supercritical delta_* bracket failed")

    m_lo, m_hi = 17 * tau_lo - 1, 17 * tau_hi - 1
    l_lo, l_hi = 17 * (1 - 16 * tau_hi), 17 * (1 - 16 * tau_lo)
    u_lo, u_hi = 17 * tau_lo / 16, 17 * tau_hi / 16

    t_gap_lo = Fraction(15, 256)
    t_gap_hi = Fraction(1, 16)
    t_wall = Fraction(271, 4096)

    require(
        Fraction(0, 1)
        < m_lo
        < m_hi
        < t_gap_lo
        < t_gap_hi
        < l_lo
        < l_hi
        < u_lo
        < u_hi
        < t_wall
        < Fraction(1, 2),
        "depth-1 supercritical bracket order failed",
    )

    # --- Part A2: Exact BBP depth-1 D_s & certified real 17*16^s*pi norm counts ---
    # Compute S_n^(A) up to n = 272 so every s <= 259 has a 12-step lookahead enclosure
    max_s = 259
    lookahead = 12
    s_rat: list[Fraction] = [Fraction(0, 1)] * (max_s + lookahead + 2)
    s_rat[0] = bbp_coeff_rat(0)
    for n in range(max_s + lookahead + 1):
        s_rat[n + 1] = 16 * s_rat[n] + bbp_coeff_rat(n + 1)

    even_ge_15_256 = 0
    odd_ge_15_256 = 0
    even_total = 0
    odd_total = 0
    gap_hits = 0
    wall_hits = 0
    min_thresh_margin = Fraction(1, 1)
    v17_record_highs: list[tuple[int, int]] = []
    v17_step_increases: list[tuple[int, int, int]] = []
    max_v17 = 0
    prev_step_v17 = 0

    for s in range(max_s + 1):
        obs_q = 17 * s_rat[s] + bbp_coeff_rat(s + 1)
        require(
            obs_q == s_rat[s + 1] + s_rat[s],
            f"bbpPartialSumRat_succ_add_self failed at s={s}",
        )
        v17 = v_p_int(obs_q.denominator, 17)
        if v17 > max_v17:
            v17_record_highs.append((s, v17))
            max_v17 = v17
        if s >= 1 and v17 > prev_step_v17:
            v17_step_increases.append((s, prev_step_v17, v17))
        prev_step_v17 = v17

        if s >= 13:
            d_s = rat_circle_norm(obs_q)
            # Scaled tail bound: bbpTail(n) = sum_{j >= 0} A(n + 1 + j) / 16^(j + 1).
            # Since 0 < A(m) < 4 / (8m + 1) < 1 for all m >= 1 and
            # sum_{j >= 0} 16^-(j + 1) = 1 / 15, we have 0 < bbpTail(n) < 1 / 15 < 1
            # for every n >= 0. With L = 12-step lookahead:
            # 16^s * pi = S_{s+L} / 16^L + bbpTail(s+L) / 16^L with 0 < bbpTail(s+L) < 1.
            pi16s_lo = Fraction(s_rat[s + lookahead], 16**lookahead)
            pi16s_hi = pi16s_lo + Fraction(1, 16**lookahead)
            r17_lo = 17 * pi16s_lo
            r17_hi = 17 * pi16s_hi
            k_lo = r17_lo.numerator // r17_lo.denominator
            k_hi = r17_hi.numerator // r17_hi.denominator
            require(k_lo == k_hi, f"BBP real lookahead straddled integer at s={s}")
            rf_lo, rf_hi = r17_lo - k_lo, r17_hi - k_hi
            if rf_hi <= Fraction(1, 2):
                rn_lo, rn_hi = rf_lo, rf_hi
            elif rf_lo >= Fraction(1, 2):
                rn_lo, rn_hi = Fraction(1, 1) - rf_hi, Fraction(1, 1) - rf_lo
            else:
                raise AssertionError(f"BBP real lookahead straddled 1/2 at s={s}")

            for thresh in (t_gap_lo, t_gap_hi, t_wall):
                margin = abs(d_s - thresh)
                if margin < min_thresh_margin:
                    min_thresh_margin = margin
                # Certify strict boundary separation and identical classification
                require(
                    d_s != thresh and (rn_hi < thresh or rn_lo > thresh),
                    f"boundary straddle at threshold {thresh}, s={s}",
                )
                require(
                    (d_s > thresh)
                    == (d_s >= thresh)
                    == (rn_lo > thresh)
                    == (rn_hi >= thresh),
                    f"tail ambiguity near threshold {thresh} at s={s}",
                )

            if s % 2 == 0:
                even_total += 1
                if d_s >= t_gap_lo:
                    even_ge_15_256 += 1
            else:
                odd_total += 1
                if d_s >= t_gap_lo:
                    odd_ge_15_256 += 1

            in_gap_rat = t_gap_lo <= d_s <= t_gap_hi
            in_gap_real = not (rn_hi < t_gap_lo or rn_lo > t_gap_hi)
            require(in_gap_rat == in_gap_real, f"gap classification mismatch at s={s}")
            if in_gap_rat:
                gap_hits += 1
            if d_s >= t_wall:
                wall_hits += 1

    require(even_total == 123 and odd_total == 124, "unexpected parity totals")
    require(even_ge_15_256 == 111 and odd_ge_15_256 == 115, "unexpected >=15/256 counts")
    require(gap_hits == 0, "unexpected BBP hit in [15/256, 1/16]")
    require(wall_hits == 222, "unexpected BBP upper-wall >=271/4096 count")
    require(
        Fraction(390240, 10**9) <= min_thresh_margin < Fraction(390241, 10**9),
        f"unexpected min_thresh_margin: {min_thresh_margin}",
    )
    require(
        v17_record_highs == [(1, 1), (35, 2)],
        f"unexpected v17 record highs: {v17_record_highs}",
    )

    # --- Part A3: Negative controls on critical avoiders & lacunary separation ---
    tm_long = [tm_bit(i) for i in range(400)]
    tm_shift1 = tm_long[1:]
    trans_01_cubed_tm = [0, 1, 0, 1, 0, 1] + tm_long
    u_star_2 = build_u_star(lambda _k: 2, 400)

    avoider_cases = [
        ("tau_TM", tm_long, 0, 128),
        ("16*tau_TM", tm_shift1, 0, 128),
        ("(01)^3_t", trans_01_cubed_tm, 6, 128),
        ("u_*(2)", u_star_2, 2, 128),
    ]
    avoider_summary: list[str] = []
    for label, word, s_start, count in avoider_cases:
        locked_even_hi = 0
        locked_odd_hi = 0
        av_gap = 0
        av_wall = 0
        for s in range(s_start, s_start + count):
            n_lo, n_hi = seventeen_norm_interval_from_word(word, s, 24)
            # Certify strict exclusion from closed [15/256, 1/16] and [271/4096, 1/2]
            require(
                n_hi < t_gap_lo or n_lo > t_gap_hi,
                f"avoider {label} entered [15/256, 1/16] at s={s}",
            )
            require(n_hi < t_wall, f"avoider {label} entered [271/4096, 1/2] at s={s}")
            if n_lo >= t_gap_lo:
                if s % 2 == 0:
                    locked_even_hi += 1
                else:
                    locked_odd_hi += 1
            if n_hi >= t_gap_lo and n_lo <= t_gap_hi:
                av_gap += 1
            if n_hi >= t_wall:
                av_wall += 1
        require(
            min(locked_even_hi, locked_odd_hi) == 0,
            f"avoider {label} violated parity locking",
        )
        avoider_summary.append(
            f"{label}:even_ge={locked_even_hi},odd_ge={locked_odd_hi},"
            f"gap={av_gap},wall={av_wall}"
        )

    # Lacunary {0, F} constant: 15 * sum_{r >= 1} 16^{-r^2} across 0 <= n <= 100
    lac_bits = [0] * 160
    for r in range(1, 13):
        lac_bits[r * r - 1] = 1
    lac_crit_hits: list[int] = []
    for n in range(101):
        f_lo, f_hi = word_hex_enclosure(lac_bits[n:], 32)
        require(
            f_hi <= Fraction(1, 16) or f_lo >= Fraction(15, 16),
            f"lacunary constant entered (1/16, 15/16) at n={n}",
        )
        if f_lo > tau_hi and f_hi < 1 - tau_hi:
            lac_crit_hits.append(n)
    require(
        lac_crit_hits == [r * r - 1 for r in range(1, 11)],
        f"unexpected lacunary critical hits: {lac_crit_hits}",
    )

    # --- Part B: #2 Scout (S3) finite-prefix S_K^min & prefix-square stammering ---
    u_star_122 = build_u_star(lambda k: 1 if k == 0 else 2, 16384)
    # D1 discriminating check: u_*(1, 2, 2, ...) has max constant-run length 2
    # (no 000 or 111), yet contains the period-2 cube (01)^3 at indices 1..6.
    require(
        u_star_122[1:7] == [0, 1, 0, 1, 0, 1],
        "expected period-2 cube (01)^3 at indices 1..6 of u_*(1,2,2,...)",
    )

    scout_families = [
        ("thueMorseBit", [tm_bit(i) for i in range(16384)], [0, 0, 0, 0, 0, 0]),
        ("u_*(1)", build_u_star(lambda _k: 1, 16384), [1, 3, 7, 15, 31, 63]),
        ("u_*(2)", build_u_star(lambda _k: 2, 16384), [2, 6, 14, 30, 62, 126]),
        ("u_*(1,2,2,...)", u_star_122, [1, 5, 13, 29, 61, 125]),
        (
            "u_*(k+2)",
            build_u_star(lambda k: k + 2, 16384),
            [k * (1 << k) for k in range(1, 7)],
        ),
        (
            "(01)^3_t",
            ([0, 1, 0, 1, 0, 1] + [tm_bit(i) for i in range(16378)]),
            [0, 6, 6, 6, 6, 6],
        ),
    ]

    scout_lines: list[str] = []
    for name, word, expected_smin in scout_families:
        lex_ok, strict_lt, exact_eq = check_tm_lex_prefix(word, check_shifts=512)
        require(lex_ok, f"SatisfiesTMLexBound prefix check failed on {name}")
        smins = minimal_desubst_offsets(word, max_k=6, check_pairs=64)
        require(
            smins == expected_smin,
            f"S_K^min mismatch on {name}: got {smins}, expected {expected_smin}",
        )
        has_000 = any(
            word[i] == word[i + 1] == word[i + 2] == 0 for i in range(512)
        )
        has_111 = any(
            word[i] == word[i + 1] == word[i + 2] == 1 for i in range(512)
        )
        scout_lines.append(
            f"{name}:lex512_lt={strict_lt},lex512_eq={exact_eq},"
            f"000={has_000},111={has_111},S_min={smins}"
        )

    # Prefix-square stammering check across shifts 0 <= p < 128 of thueMorseBit:
    tm_stammer = [tm_bit(i) for i in range(512)]
    max_u_over_v = Fraction(0, 1)
    worst_shift_uv = (0, 0, 1)
    for p in range(128):
        w = tm_stammer[p : p + 128]
        best_pair: tuple[int, int] | None = None
        for total_len in range(2, 64):
            for v_len in range(1, total_len // 2 + 1):
                u_len = total_len - 2 * v_len
                if w[u_len : u_len + v_len] == w[u_len + v_len : u_len + 2 * v_len]:
                    best_pair = (u_len, v_len)
                    break
            if best_pair is not None:
                break
        if best_pair is None:
            raise AssertionError(f"no square prefix found at TM shift p={p}")
        u_len, v_len = best_pair
        ratio = Fraction(u_len, v_len)
        require(ratio <= Fraction(4, 1), f"|U|/|V| > 4 at shift p={p}: {best_pair}")
        if ratio > max_u_over_v:
            max_u_over_v = ratio
            worst_shift_uv = (p, u_len, v_len)

    margin_ppb = (min_thresh_margin.numerator * (10**9)) // min_thresh_margin.denominator
    print("CYCLE11_PROBE_V2_STATUS=PASS")
    print(f"SUPERCRITICAL_THRESHOLD={sup_thresh} (> delta_*={delta_star} > tau_hi)")
    print(
        f"DEPTH1_GAP_BRACKET=M_hi<{t_gap_lo}<{t_gap_hi}<L_lo<U_hi<{t_wall}"
    )
    print(
        f"BBP_13_259_COUNTS=total:247,even:{even_ge_15_256}/{even_total},"
        f"odd:{odd_ge_15_256}/{odd_total},gap:{gap_hits}/247,wall:{wall_hits}/247"
    )
    print(f"BBP_13_259_MIN_THRESH_MARGIN_PPB={margin_ppb}")
    print(f"BBP_V17_RECORD_HIGHS={v17_record_highs}")
    print(
        f"BBP_V17_STEP_INCREASES_COUNT={len(v17_step_increases)} "
        f"first5={v17_step_increases[:5]}"
    )
    for line in avoider_summary:
        print(f"AVOIDER_CONTROL={line}")
    print(f"LACUNARY_CRIT_HITS_0_100={lac_crit_hits}")
    print("U_STAR_122_PERIOD2_CUBE_AT_1_6=True")
    for line in scout_lines:
        print(f"SCOUT_S3={line}")
    print(
        f"OMEGA_TM_PREFIX_SQUARE_MAX_U_OVER_V={max_u_over_v} "
        f"(shift={worst_shift_uv[0]},|U|={worst_shift_uv[1]},|V|={worst_shift_uv[2]})"
    )


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:  # pragma: no cover
        print(f"CYCLE11_PROBE_V2_STATUS=FAIL: {exc}", file=sys.stderr)
        sys.exit(1)
```

### 3.2 `/tmp/pi-m4-cycle11-probes-20261226/receipt_v2.txt` (`1357` bytes, SHA-256 `c2a88d5f9ea1e793ed96d41b3437773b2c3a164b8d25e21ad4127c0b2222e70a`)

```text
CYCLE11_PROBE_V2_STATUS=PASS
SUPERCRITICAL_THRESHOLD=271/4352 (> delta_*=622701683/10000000000 > tau_hi)
DEPTH1_GAP_BRACKET=M_hi<15/256<1/16<L_lo<U_hi<271/4096
BBP_13_259_COUNTS=total:247,even:111/123,odd:115/124,gap:0/247,wall:222/247
BBP_13_259_MIN_THRESH_MARGIN_PPB=390240
BBP_V17_RECORD_HIGHS=[(1, 1), (35, 2)]
BBP_V17_STEP_INCREASES_COUNT=17 first5=[(1, 0, 1), (7, 0, 1), (9, 0, 1), (11, 0, 1), (18, 0, 1)]
AVOIDER_CONTROL=tau_TM:even_ge=0,odd_ge=43,gap=0,wall=0
AVOIDER_CONTROL=16*tau_TM:even_ge=43,odd_ge=0,gap=0,wall=0
AVOIDER_CONTROL=(01)^3_t:even_ge=0,odd_ge=43,gap=0,wall=0
AVOIDER_CONTROL=u_*(2):even_ge=0,odd_ge=41,gap=0,wall=0
LACUNARY_CRIT_HITS_0_100=[0, 3, 8, 15, 24, 35, 48, 63, 80, 99]
U_STAR_122_PERIOD2_CUBE_AT_1_6=True
SCOUT_S3=thueMorseBit:lex512_lt=511,lex512_eq=1,000=False,111=False,S_min=[0, 0, 0, 0, 0, 0]
SCOUT_S3=u_*(1):lex512_lt=512,lex512_eq=0,000=False,111=False,S_min=[1, 3, 7, 15, 31, 63]
SCOUT_S3=u_*(2):lex512_lt=512,lex512_eq=0,000=True,111=False,S_min=[2, 6, 14, 30, 62, 126]
SCOUT_S3=u_*(1,2,2,...):lex512_lt=512,lex512_eq=0,000=False,111=False,S_min=[1, 5, 13, 29, 61, 125]
SCOUT_S3=u_*(k+2):lex512_lt=512,lex512_eq=0,000=True,111=False,S_min=[2, 8, 24, 64, 160, 384]
SCOUT_S3=(01)^3_t:lex512_lt=511,lex512_eq=1,000=False,111=False,S_min=[0, 6, 6, 6, 6, 6]
OMEGA_TM_PREFIX_SQUARE_MAX_U_OVER_V=2 (shift=3,|U|=2,|V|=1)
```
