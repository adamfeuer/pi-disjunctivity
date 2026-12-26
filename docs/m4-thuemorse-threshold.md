# Sharp universal irrational Thue–Morse central-interval threshold, critical carry blocks, and `(S2) + (S1-D)` single-return screen

**Research Cycle 10 (`K = 2` Portfolio — 2026-12-26 UTC):**
- **Core (`~80%`, `Traction-Ladder Rung 2` benchmark + `(S3)` symbolic gateway, explicitly distinct from universal visitation `V`):** Kernel-checked in [`PiDisjunctivity/BBP/ThueMorseThreshold.lean`](../PiDisjunctivity/BBP/ThueMorseThreshold.lean) (`1,785` LOC, `4` `@[expose]` definitions + `17` public theorems + `9` private definitions + `56` private lemmas, `0` unused private declarations, `0` `WeylDifferencing` or `Stoneham` modules in its `19`-module transitive project closure, root-exported via [`PiDisjunctivity.lean`](../PiDisjunctivity.lean), and audited with `4` definition type checks + `4` definitional `rfl` checks, `17` full-type theorem signature checks, `5` concrete theorem-instantiating boundary checks, and `17` `#print axioms` guards in [`Test.lean`](../Test.lean)).
- **`#2` Scout (`~20%`, `Gate 0`–`Gate 1` paper & exact arithmetic, `0` Lean spend):** Exhaustive `1 ≤ n ≤ 23` evaluation of the Cycle 9 `(S2) + (S1-D)` single-return Furstenberg period-denominator test ([`m4-non-bbp-candidate-bases.md` §§5.3, 6](m4-non-bbp-candidate-bases.md#6-research-cycle-10-s2--s1-d-single-return-gate-1-refutation-and-cycle-11-s3-subshift-scout-queue-2026-12-26-utc)), parking the tested two-denominator `(S2) + (S1-D)` construction at `Gate 1` on the observed modular `gcd` obstruction.
- **Open-problem boundary:** `V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain **open**. Because `δ < τ_TM` is a `Traction-Ladder Rung 2` benchmark isolating the exact universal ceiling of `Irrational Real.pi` alone, completing it does **not** claim progress on `V` and does **not** reset BBP's direct-`V` `R_same = 2` counter.

---

## 1. Kernel-checked Lean formalization (`PiDisjunctivity/BBP/ThueMorseThreshold.lean`)

Strengthening Cycle 3's rational two-cycle bound `δ < 1 / 17 ≈ 0.0588235` ([`MultiShiftNonCollapse.lean`](../PiDisjunctivity/BBP/MultiShiftNonCollapse.lean)), `ThueMorseThreshold.lean` establishes the **sharp universal central-interval visitation threshold across all irrational real orbits under `× 16 mod 1`** together with the **quantified critical carry-block implication (for irrational inputs) and its contrapositive BBP-prefix criterion at the critical endpoint `δ = τ_TM`**:

*(Literature context: the underlying binary lexicographic extremal property of the Thue–Morse word was discovered in unimodal interval dynamics by J.-P. Allouche and M. Cosnard, "Itérations de fonctions unimodales et suites engendrées par automates", C. R. Acad. Sci. Paris Sér. I Math. **296** (1983), 159–162, and in unique non-integer `β`-expansions by V. Komornik and P. Loreti, "Unique developments in non-integer bases", Amer. Math. Monthly **105** (1998), no. 7, 636–639; the base-`16` central-interval orbit theorems and critical carry-block contrapositives below are proved directly from scratch in Lean 4 without external combinatorics-on-words prerequisites.)*

### 1.1 Public definitions and theorems (`4` `@[expose]` definitions, `17` public theorems)

1. **Thue–Morse binary popcount parity and hexadecimal threshold (`Part 1`–`Part 3`):**
   - `thueMorseBit (n : ℕ) : ℕ := (Nat.digits 2 n).sum % 2` (`t_n ∈ {0, 1}`), with `thueMorseBit_zero` (`t_0 = 0`), `thueMorseBit_le_one` (`t_n ≤ 1`), `thueMorseBit_two_mul` (`t_{2n} = t_n`), and `thueMorseBit_two_mul_add_one` (`t_{2n+1} = 1 - t_n`).
   - `thueMorseHexTerm (j : ℕ) : ℝ := (15 * (thueMorseBit j : ℝ)) / 16 ^ (j + 1)` and `thueMorseHexConst : ℝ := ∑' j, thueMorseHexTerm j` (`τ_TM`), with `hasSum_thueMorseHexTerm : HasSum thueMorseHexTerm thueMorseHexConst`.
   - `thueMorseHexConst_rational_brackets` (via the exact 8-digit hexadecimal prefix `267448335 / 16^8`):
     `1 / 17 < 255 / 4096 ∧ 255 / 4096 < 16 / 257 ∧ 16 / 257 < thueMorseHexConst ∧ thueMorseHexConst < 271 / 4352 ∧ 271 / 4352 < 1 / 16`.
   - `thueMorseHexConst_decimal_enclosure` (via the exact 16-digit hexadecimal prefix `1148681856222171120 / 16^16`):
     `6227016815 / 10 ^ 11 < thueMorseHexConst ∧ thueMorseHexConst < 6227016825 / 10 ^ 11` (certifying `τ_TM ≈ 0.0622701682` to 10 decimal places).
2. **Irrationality and critical-interval avoidance of `τ_TM` (`Part 4` — sharpness among irrationals):**
   - `irrational_thueMorseHexConst : Irrational thueMorseHexConst` — combines `t_{2m} ≠ t_{2m+1}` (no doublet of `t` starts at an even index) with `t_{4n+1} = t_{4n+2} = 1 - t_n` (cofinally many doublets start at odd indices `4n + 1`): if `τ_TM` were rational, its unique non-terminating `{0, F}` base-`16` expansion (`thueMorseBit_exists_zero_after`) would make `t` eventually periodic, and dividing powers of `2` out of the period via `t_{2j} = t_j` would yield an odd eventual period `q ≥ 1`, shifting a late odd-index doublet `(4n + 1, 4n + 2)` into the forbidden even parity class.
   - `thueMorseHexConst_orbit_not_mem_Ioo (n : ℕ) : Int.fract (16 ^ n * thueMorseHexConst) ∉ Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)` — proved by strong induction on `n` (`thueMorseBit_suffix_lexLe`): even shifts reduce by `μ(0) = 01, μ(1) = 10` desubstitution (`wordShift (2 * m) t = wordMu (wordShift m t)`), while odd shifts starting with `0` begin `001` or `010` (both lexicographically `< 011... = t`), and odd shifts starting with `1` complement to `001` or `010`.
3. **Sharp universal irrational `δ < τ_TM` visitation and unconditional BBP transfers (`Part 5`):**
   - `irrational_cofinal_fract_mem_Ioo_thueMorse`: for **every** `β : ℝ` with `Irrational β`, **every** `δ < thueMorseHexConst`, and **every** `N : ℕ`, `∃ n ≥ N, Int.fract (16 ^ n * β) ∈ Set.Ioo δ (1 - δ)`.
     *Kernel-checked proof outline:* Assuming avoidance from `N` onward for `η = max δ 0 < τ_TM < 1 / 16`, every hexadecimal digit of `Int.fract (16 ^ N * β)` lies in `{0, F}`, encoding an aperiodic binary word `u : ℕ → ℕ` (`irrational_word_of_avoid_thueMorse`) satisfying the suffix lexicographic bound `SatisfiesTMLexBound u`. Discarding the finite initial constant run of `u` (which is finite by aperiodicity), every subsequent maximal run has length `≤ 2` (`no_triple_after_transition`, excluding `0111` and `1000`), and every subsequent doublet `11` (resp. `00`) continues as `01100` or `0110100` (resp. `10011` or `1001011`), forcing the next doublet to start at even distance `2` or `4` (`doublet_step_dichotomy`). Hence all doublets after the first doublet lie in one fixed parity class, and pairing consecutive indices from the opposite parity yields `wordShift S₁ u = wordMu v₁` for an aperiodic word `v₁` inheriting `SatisfiesTMLexBound v₁` (`desubst_once_of_aperiodic_tmLex`). Iterating `k` times (`desubst_iter_of_aperiodic_tmLex`) where `1 / 16 ^ (2 ^ k) < τ_TM - η` and selecting a `0` symbol of `v_k` (guaranteed by aperiodicity) produces an aligned length-`2 ^ k` prefix matching `t` (`wordMu_iter_prefix_eq_of_zero`), whose real value lies in `[τ_TM - 1 / 16 ^ (2 ^ k), 1 / 16] ⊂ (η, 1 - η)`, contradiction.
   - `bbpMultiShiftPrefix_cofinal_mem_Ioo_thueMorse` (under `bbpMultiShiftMultiplier d u ≠ 0`), `pi_orbit_cofinal_mem_Ioo_thueMorse`, and `bbpRecurrence_cofinal_mem_Ioo_thueMorse`: transfer `δ < thueMorseHexConst` unconditionally via `irrational_pi` and `tendsto_bbpMultiShiftTail` to every `M_u ≠ 0` multi-shift BBP prefix combination, `Int.fract (16 ^ n * Real.pi)`, and `bbpRecurrence (n + 1)`.
4. **Quantified critical carry-block bound & contrapositive BBP-prefix criterion (`Part 6` — `Irrational x` essential in both real theorems):**
   - `realCircleNorm (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)` and `realCircleNorm_ratCast (q : ℚ) : realCircleNorm (q : ℝ) = (ratCircleNorm q : ℝ)`.
   - `irrational_critical_avoidance_aligned_carry_le`: for **irrational** `x : ℝ` (`Irrational x`), if `∃ N₀, ∀ n ≥ N₀, Int.fract (16 ^ n * x) ∉ Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)` (eventual critical avoidance `A(x)`), then for every `k ≥ 1` (`ℓ = 2 ^ (k - 1)`), there exists a depth-dependent alignment offset `S : ℕ` such that for all `j : ℕ`,
     `realCircleNorm ((16 ^ ℓ + 1) * 16 ^ (S + j * 2 ^ k) * x) ≤ 1 / 16 ^ ℓ`.
     *(Proved via `wordMu_iter_succ_half_complement`: every aligned length-`2ℓ` block `w` satisfies `w (ℓ + i) = 1 - w i` for `i < ℓ`, so its integer value factors as `U = (A₁ + 1) * (16 ^ ℓ - 1)` with `0 ≤ A₁ < 16 ^ ℓ`, making `(B + 1) * y_s - M_int = ((B + 1) * z - (A₁ + 1)) / B ^ 2 ∈ [-1 / B, 1 / B]` for `B = 16 ^ ℓ`.)*
   - `irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_all_classes_carry_gt`: contrapositive criterion proving that for **irrational** `x : ℝ` (`Irrational x`), if at **one** fixed depth `k ≥ 1` (`ℓ = 2 ^ (k - 1)`), **every** residue class `r < 2 ^ k` admits cofinally many `j` with `realCircleNorm ((16 ^ ℓ + 1) * 16 ^ (r + j * 2 ^ k) * x) > 1 / 16 ^ ℓ`, then `x` visits `Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)` cofinally.
     *(Necessity of `Irrational x`: the rational two-cycle `x = 1 / 17 ∈ ℚ` has `Int.fract (16 ^ n / 17) ∈ {1 / 17, 16 / 17}`, permanently avoiding `(τ_TM, 1 - τ_TM)`, yet at `k = 2` (`ℓ = 2`) `realCircleNorm (257 * 16 ^ s / 17) = 2 / 17 > 1 / 256` for **every** `s`, so `Irrational x` cannot be dropped from either direction!)*
   - `pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_all_classes_bbpPrefix_gt`: rational BBP-prefix specialization to `Real.pi` (discharging `Irrational Real.pi` internally via `irrational_pi` together with `pow_mul_pi_eq_bbpPartialSum_add_bbpTail` and `tendsto_bbpTail`): if at **one** fixed depth `k ≥ 1` (`ℓ = 2 ^ (k - 1)`) and margin `ε > 0`, **every** class `r < 2 ^ k` admits cofinally many `j` with
     `1 / 16 ^ ℓ + ε ≤ (ratCircleNorm (bbpPartialSumRat (r + j * 2 ^ k + ℓ) + bbpPartialSumRat (r + j * 2 ^ k)) : ℝ)`,
     then `Real.pi`'s hexadecimal orbit visits `Set.Ioo thueMorseHexConst (1 - thueMorseHexConst)` cofinally.

---

## 2. Exact-arithmetic diagnostics: Core `A(π)` carry-block probe & `#2` Scout `(S2) + (S1-D)` `Gate 1` screen

Both Cycle 10 exact-arithmetic investigations are frozen in one self-contained, assertion-enforced Python checker (`/tmp/pi-m4-cycle10-probes-20261226/cycle10_probe_v4.py`, `27,705` bytes, SHA-256 `eb4587b86a7bb4057f7a5c5f5cf06577c151e9c56880dd014708ce1c9da87d03`, fail-closed on `python3 -O`) with receipt `/tmp/pi-m4-cycle10-probes-20261226/receipt_v4.txt` (`4,068` bytes, SHA-256 `22fc8c28ed64401468abb841fc6ce92fb205c025bfd1f1683d310e2a8b75bcbc`):

### 2.1 Part A — Core `A(π)` critical carry-block alignment probe (finite diagnostics)

Using certified rational enclosures `[pi_lo, pi_hi]` (`pi_hi - pi_lo < 16^{-300}`), `[tm_lo, tm_hi]` (`tm_hi - tm_lo = 16^{-302} < 16^{-300}`), and `[ca_lo, ca_hi]` for Cycle 8's multi-anchor block-steered BBP control `globalCrossAnchorReal` (`ca_hi - ca_lo < 16^{-222} < 16^{-220}`, with all `16` `r = 2` steering parameters `u_vec = [1, 11, 3, 80, 137, 6, 117, 84, 30, 185, 18, 0, 141, 149, 33, 30]` and coefficient deltas verified identically against Lean `#eval`), Part A evaluates `‖(16^ℓ + 1) 16^{r + j 2^k} x‖_{ℝ/ℤ}` against `1 / 16^ℓ` across balanced complete-period shift ranges `0 ≤ s < J · 2^k` (`J = 260 // 2^k`, i.e. `0 ≤ s ≤ 259` for `k = 1, 2` and `0 ≤ s ≤ 255` for `k = 3, 4`, with `0` ambiguous shifts across all tested points):

| Depth `k` (`ℓ = 2^{k-1}`) | Classes `2^k` | Samples `J` per class (`s` range) | Threshold `1 / 16^ℓ` | `π` violations (`min..max / J`) | `τ_TM` in `r = 0` | `16 τ_TM` in `r = 2^k - 1` |
| --- | --- | --- | --- | --- | --- | --- |
| `k = 1` (`ℓ = 1`) | `2` | `130` (`0..259`) | `1 / 16` | `118..119 / 130` (`[118, 119]`) | `0 / 130` (`[0, 86]`) | `0 / 130` (`[86, 0]`) |
| `k = 2` (`ℓ = 2`) | `4` | `65` (`0..259`) | `1 / 256` | `64..65 / 65` (`[65, 65, 64, 65]`) | `0 / 65` (`[0, 44, 44, 44]`) | `0 / 65` (`[44, 44, 44, 0]`) |
| `k = 3` (`ℓ = 4`) | `8` | `32` (`0..255`) | `1 / 65536` | `32..32 / 32` (`100%` all `8` classes) | `0 / 32` | `0 / 32` |
| `k = 4` (`ℓ = 8`) | `16` | `16` (`0..255`) | `1 / 16^8` | `16..16 / 16` (`100%` all `16` classes) | `0 / 16` | `0 / 16` |

- **Paper proof of depth-dependent alignment offsets (`16 τ_TM`) & finite table check:** In the finite table above, `16 τ_TM` has `0` violations in class `r = 2^k - 1` at each `k ∈ {1, 2, 3, 4}` while exhibiting positive violations in class `r = 2^{k-1} - 1` for `k ∈ {2, 3, 4}`. On paper (unformalized), `16 τ_TM` provably admits **no** `k`-independent common offset `S ∈ ℕ`: for any proposed common `S`, set `m = S + 1 ≥ 1` and choose `k ≥ 2` with `ℓ = 2^{k-1} > m` (`ℓ - m ≥ 1`). At `j = 0`, `(16^ℓ + 1) 16^S (16 τ_TM) = 16^{m+ℓ} τ_TM + 16^m τ_TM ≡ Int.fract (16^m τ_TM) + Int.fract (16^{m+ℓ} τ_TM) (mod 1)`. For `0 ≤ i < ℓ - m`, `m + i < ℓ = 2^{k-1}` gives `t_{m+ℓ+i} = 1 - t_{m+i}` (`15 t_{m+i} + 15 t_{m+ℓ+i} = 15`), summing to `1 - 1 / 16^{ℓ-m}`; at `i = ℓ - m`, `t_ℓ = t_{2ℓ} = 1` contributes `30 / 16^{ℓ-m+1}`; and the remaining tail lies in `[0, 2 / 16^{ℓ-m+1}]`. Hence `Int.fract (16^m τ_TM) + Int.fract (16^{m+ℓ} τ_TM) ∈ [1 + 14 / 16^{ℓ-m+1}, 1 + 1 / 16^{ℓ-m}] ⊂ (1, 3 / 2)`, forcing `realCircleNorm ((16^ℓ + 1) 16^S (16 τ_TM)) ≥ 14 / 16^{ℓ-m+1} ≥ 14 / 16^ℓ > 1 / 16^ℓ` already at `j = 0`.
- **Cycle 8 `globalCrossAnchorReal` (`θ'`) finite control diagnostic (`k = 1, ℓ = 1, 0 ≤ s < 160`):** Across its `r = 2` steered avoiding window `78 ≤ s ≤ 92`, `cycle10_probe_v4.py` certifies `realCircleNorm (16^s θ') < 10^{-5}`, and across the `14` interior shifts `78 ≤ s ≤ 91` (where both `s` and `s + 1` lie in `[78, 92]`) `θ'` exhibits `0 / 14` carry violations across both parities, while across the finite surrounding range `0 ≤ s ≤ 159` `θ'` exhibits `[57, 67]` per-parity carry violations. *(Scope note: this is strictly a finite window diagnostic illustrating local constant-digit `00...0` / `FF...F` carry suppression inside `[78, 91]` vs. unsteered pre-/post-window shifts; it makes no claim about whether `θ'` satisfies or fails infinite eventual critical avoidance `A(θ')` across all `r ≥ 3`, and any finite collection of strict `π` carry comparisons can likewise be matched—by continuity of each finite shift—by an irrational number `(⌊16^M π⌋ + τ_TM) / 16^M` whose hexadecimal tail after a sufficiently large cutoff `M` depending on that finite collection equals `t`.)*
- **Rational BBP-prefix contrapositive witnesses (`pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_all_classes_bbpPrefix_gt`):** With explicit margin `ε = 1 / 100` across `13 ≤ s ≤ 259` (where `|bbpTail (s + ℓ) + bbpTail s| < 1 / 100` is certified termwise via `abs_bbpTail_le`), `ratCircleNorm (bbpPartialSumRat (s + ℓ) + bbpPartialSumRat s) ≥ 1 / 16^ℓ + 1 / 100` holds `[108, 109]` times across the `2` classes at `k = 1` (`S_{s+1}^{(A)} + S_s^{(A)} = 17 S_s^{(A)} + A(s + 1)`) and `[57, 62, 60, 61]` times across the `4` classes at `k = 2`. *(These finite witnesses validate non-vacuity and alignment sensitivity of the criterion without proving cofinality `∀ J, ∃ j ≥ J`, which remains open.)*

### 2.2 Part B — `#2` Scout `Gate 1` exhaustive `1 ≤ n ≤ 23` `(S2) + (S1-D)` single-return screen

Computing `25` reduced `(S1-D)` Hata-type `ℚ(i)` contour approximants `u_n / q_n` to `θ = π / 4` (`1 ≤ n ≤ 25`, verifying `u_1 / q_1 = 11 / 14`, `u_2 / q_2 = 2851 / 3630`, and all `24` consecutive Wronskians `W_n ≠ 0` across `1 ≤ n ≤ 24`), Part B tests the Cycle 9 sufficient single-return two-denominator relation `16^t - p = h q_n + k q_{n+1}` (`p ∈ {3, 5}`) with `|h| |e_n| + |k| |e_{n+1}| < ε` (`ε = 1 / 2`, `e_n = q_n θ - u_n ≠ 0`) **exhaustively across all `23` consecutive pairs `1 ≤ n ≤ 23`** and `1 ≤ t ≤ T_max(n, 1/2)` (printing `8` representative display rows `n ∈ {1, 2, 4, 8, 12, 16, 20, 23}` in `receipt_v4.txt`):

1. **A priori finite horizon `T_max(n, ε)` on each tested pair:** Any integer solution `(h, k)` with `|h| |e_n| + |k| |e_{n+1}| < ε` satisfies
   `16^t - p = h q_n + k q_{n+1} ≤ (|h| |e_n| + |k| |e_{n+1}|) max(q_n / |e_n|, q_{n+1} / |e_{n+1}|) < ε max(q_n / e_{n,lo}, q_{n+1} / e_{n+1,lo})`,
   bounding `t ≤ T_max(n, 1/2)` explicitly (increasing from `T_max(1, 1/2) = 4` to `T_max(23, 1/2) = 60` across the evaluated `1 ≤ n ≤ 23` rows for `p ∈ {3, 5}`).
2. **Decisive `Gate 1` modular `gcd` obstruction across all tested rows (`0 / 1,480` solvable `(n, t, p)` triples):**
   - At `n = 1`: `u_1 / q_1 = 11 / 14` and `u_2 / q_2 = 2851 / 3630`, so `g_1 = gcd(14, 3630) = 2` (with reduced Wronskian step `|14 · 2851 - 3630 · 11| / 2 = 8`), whereas `16^t - p` is odd for every odd `p` and every `t ≥ 1`.
   - Across **every** tested row `2 ≤ n ≤ 23`: `5 ∣ g_n = gcd(q_n, q_{n+1})`. Because `16 ≡ 1 (mod 5)`, `16^t - 3 ≡ 3 ≢ 0 (mod 5)` and `16^t - 5 ≡ 1 ≢ 0 (mod 5)` for **every `t ≥ 0`** (blocking every integer `p ≢ 1 (mod 5)` across all `t ≥ 0` on `2 ≤ n ≤ 23`, without claiming an unproved all-`n` asymptotic divisibility theorem beyond `n = 23`).
   - Exact small-prime characterization on `1 ≤ n ≤ 23`: `cycle10_probe_v4.py` verifies `3 ∣ g_n ↔ (n ≥ 4 ∧ n ∉ {16, 17})` (`16 ≡ 1 (mod 15)`) and `17 ∣ g_n ↔ (6 ≤ n ≤ 12 ∨ 15 ≤ n ≤ 23)` (`16^2 ≡ 1 (mod 17)`). Even for auxiliary primes `p ∈ {31, 241, 271}` selected to satisfy `p ≡ 1 (mod 15)`, `0` solvable `(n, t)` pairs exist across `4 ≤ n ≤ 23` and `1 ≤ t ≤ T_max(n, 1/2)`.
3. **Finite homogeneous Wronskian separation diagnostic & `IMP-2` solver validation:**
   When `g_n ∣ (16^t - p)`, shifting the integer parameter `m ↦ m + 1` in `h(m) = h_0 + m (q_{n+1} / g_n), k(m) = k_0 - m (q_n / g_n)` shifts `h(m) e_n + k(m) e_{n+1}` by `(q_{n+1} e_n - q_n e_{n+1}) / g_n = W̃_n / g_n`, where `W̃_n = q_n u_{n+1} - q_{n+1} u_n ∈ ℤ \ {0}` is the reduced consecutive Wronskian; thus adjacent homogeneous lattice solutions are separated in weighted cost by `(q_{n+1} |e_n| + q_n |e_{n+1}|) / g_n ≥ |W̃_n| / g_n`, which is observed across `1 ≤ n ≤ 23` to rise from `8` (`10^{0.90}` at `n = 1`) to `log_{10}(|W̃_{23}| / g_{23}) ≈ 26.03` to 2 d.p. at `n = 23` (`10^{5205} < (|W̃_{23}| / g_{23})^{200} < 10^{5207}`). *(Note: this bounds homogeneous lattice spacing rather than the affine minimum over all `m ∈ ℤ` and is recorded strictly as a finite diagnostic rather than an established negative affine exponent budget.)* On `IMP-2` (continued-fraction convergents of avoiding `τ_TM`, `g_k = 1, |W̃_k| = 1`, evaluated on `3` sampled `(k, t)` pairs `(20, 12), (40, 25), (75, 40)` out of `≥ 80` certified convergents with non-straddling signed residuals verified before taking absolute values), every `(k, t, p)` is solvable, and `thueMorseHexConst_orbit_not_mem_Ioo` keeps `min_{m ∈ ℤ} (|h(m)| |e_k| + |k(m)| |e_{k+1}|) ≥ ‖(16^t - p) τ_TM‖_{ℝ/ℤ} ≥ (p - 1) τ_TM > (p - 1)(16 / 257)` (printed with certified outward 6-d.p. rational decimal enclosures `[0.124540, 0.124541]` & `[0.249080, 0.249081]` at `t ∈ {12, 40}` and `[0.190487, 0.190488]` & `[0.315028, 0.315029]` at `t = 25`). Because the decisive modular `gcd` trigger already rejected `1,480 / 1,480` `(S1-D)` triples (`0` solvable `(S1-D)` candidates to benchmark), `IMP-2` sufficed to validate the `min_two_denom_error` convex solver without an additional `3 + K_w` continued-fraction sweep.
   **Scout decision:** On the **decisive `1 ≤ n ≤ 23` modular `gcd` demotion trigger** ([`m4-non-bbp-candidate-bases.md` §5.3](m4-non-bbp-candidate-bases.md#53-narrowed-s2--s1-d-scout-specification-single-return-furstenberg-criterion)), **park / demote the tested two-denominator `(S2) + (S1-D)` single-return sub-route at `Gate 1`** without escalating to unconstrained multi-denominator searches.

---

## 3. Reproducible frozen Cycle 10 exact-arithmetic checker (v4) and execution receipt

### 3.1 `/tmp/pi-m4-cycle10-probes-20261226/cycle10_probe_v4.py` (`27,705` bytes, SHA-256 `eb4587b86a7bb4057f7a5c5f5cf06577c151e9c56880dd014708ce1c9da87d03`)

*(Note on Part A depth ranges per Focused Recheck 3 `I11`, leaving the frozen `cycle10_probe_v4.py` bytes untouched: `Real.pi`, `τ_TM`, and `16 τ_TM` are evaluated across depths `k ∈ {1, 2, 3, 4}`, `globalCrossAnchorReal` is evaluated at depth `k = 1`, and rational BBP prefixes `bbpPartialSumRat` are evaluated across depths `k ∈ {1, 2}`.)*

```python
#!/usr/bin/env python3
r"""Exact-arithmetic Cycle 10 probe (v4) for:
  Part A (Core Rung 2 / ThueMorseThreshold.lean Part 6):
    Certified critical carry-block alignment test ||(16^ell + 1) * 16^(r + j * 2^k) * x||_{R/Z}
    vs. 1 / 16^ell across depths k in {1, 2, 3, 4} (ell = 2^(k - 1), balanced complete-period
    shifts 0 <= s < J * 2^k where J = 260 // 2^k: 0..259 for k = 1, 2 and 0..255 for k = 3, 4)
    on Real.pi, extremal avoiding controls tau_TM and 16 * tau_TM, Cycle 8's multi-anchor
    block-steered control globalCrossAnchorReal (finite diagnostic on 0 <= s < 160, certifying
    both < 10^-5 integer proximity on 78 <= s <= 92 and 0/14 carry violations on 78 <= s <= 91,
    using a literal replica of Mathlib Nat.xgcdAux verified on equal-input regression cases and
    all 16 r = 2 steering entries against Lean #eval), and rational BBP prefix sums
    ratCircleNorm(bbpPartialSumRat(s + ell) + bbpPartialSumRat(s)) on 13 <= s <= 259.
  Part B (#2 Scout Gate 1 — (S2) + (S1-D) single-return Furstenberg period-denominator test):
    Computes 25 reduced (S1-D) Hata-type Q(i) contour period approximants u_n / q_n to
    theta = pi / 4 (verifying u_1/q_1 = 11/14, u_2/q_2 = 2851/3630, and all 24 consecutive
    Wronskians W_n != 0 across 1 <= n <= 24), then exhaustively tests 16^t - p = h * q_n + k * q_{n+1}
    with |h|*|e_n| + |k|*|e_{n+1}| < eps (eps = 1/2) across 1 <= n <= 23 and 1 <= t <= T_max(n, 1/2)
    for p in {3, 5} (1,480 triples, plus auxiliary mod-15-compatible primes p in {31, 241, 271}
    on 4 <= n <= 23), exact modular gcd(q_n, q_{n+1}) obstruction audit, finite homogeneous
    Wronskian lattice step |W_tilde_n| / g_n, and side-by-side comparison (with certified outward
    6-d.p. rational decimal enclosures safe through 1.000000) against IMP-2 (tau_TM CF convergents).

All mathematical assertions run in 100% exact integer / Fraction arithmetic and fail closed
under python -O. Floating-point is used solely for the display-only log10(|W_tilde_n|/g_n) column.
"""

from fractions import Fraction
import math

if not __debug__:
    raise RuntimeError("Verification requires enabled assertions (do not run with python -O).")


def thue_morse_bit(n: int) -> int:
    assert n >= 0
    return n.bit_count() & 1


def bbp_coeff_rat(j: int) -> Fraction:
    return (
        Fraction(4, 8 * j + 1)
        - Fraction(2, 8 * j + 4)
        - Fraction(1, 8 * j + 5)
        - Fraction(1, 8 * j + 6)
    )


def bbp_partial_sums(max_n: int) -> list[Fraction]:
    """Returns exact rational BBP prefixes S_0, ..., S_{max_n} where
    S_n = sum_{j=0}^n 16^(n - j) * A(j)."""
    sums: list[Fraction] = []
    cur = Fraction(0)
    for j in range(max_n + 1):
        cur = 16 * cur + bbp_coeff_rat(j)
        sums.append(cur)
    return sums


def strip_five_nat(n: int) -> int:
    assert n > 0
    while n % 5 == 0:
        n //= 5
    return n


def lean_nat_xgcd_aux(r: int, s: int, t: int, r1: int, s1: int, t1: int) -> tuple[int, int, int]:
    """Exact literal replica of Mathlib Nat.xgcdAux (Mathlib/Data/Int/GCD.lean):
      xgcdAux 0 s t r' s' t' = (r', s', t')
      xgcdAux r s t r' s' t' = xgcdAux (r' % r) (s' - (r' // r) * s) (t' - (r' // r) * t) r s t
    for all natural inputs r, r' >= 0 (D8)."""
    assert r >= 0 and r1 >= 0
    while r != 0:
        q = r1 // r
        r, s, t, r1, s1, t1 = r1 % r, s1 - q * s, t1 - q * t, r, s, t
    return r1, s1, t1


def lean_gcd_ab(x: int, y: int) -> tuple[int, int]:
    """Exact literal replica of Mathlib (Nat.gcdA x y, Nat.gcdB x y) = (Nat.xgcdAux x 1 0 y 0 1).2."""
    assert x >= 0 and y >= 0
    _, s, t = lean_nat_xgcd_aux(x, 1, 0, y, 0, 1)
    return s, t


def lean_int_emod_tonat(w: int, d: int) -> int:
    """Exact replica of Lean ((w : Int) % (d : Int)).toNat for natural d >= 0:
    when d == 0, Int.emod w 0 = w and Int.toNat w = max(w, 0); when d > 0, Euclidean w % d."""
    assert d >= 0
    if d == 0:
        return w if w >= 0 else 0
    return w % d


def solve_prefix_lcm_lean(d_list: list[int], a_list: list[int], K: int, z: int) -> list[int]:
    """Exact replica of (List.range (K + 1)).map (CrossAnchorObstruction.solvePrefixLcm d a K z)
    for all natural lists d_list, a_list of length >= K + 1 (including d_i == 0) and integer z (D8)."""
    assert K >= 0 and len(d_list) > K and len(a_list) > K
    assert all(di >= 0 for di in d_list[: K + 1]) and all(ai >= 0 for ai in a_list[: K + 1])
    if K == 0:
        a0, d0 = a_list[0], d_list[0]
        ga, _ = lean_gcd_ab(a0, d0)
        rem = lean_int_emod_tonat(z * ga, d0)
        return [d0 + rem]
    B0 = 1
    for i in range(K):
        B0 = math.lcm(B0, d_list[i])
    dk = d_list[K]
    alpha, beta = lean_gcd_ab(B0, dk)
    prev = solve_prefix_lcm_lean(d_list, a_list, K - 1, z * beta)
    ga_k, _ = lean_gcd_ab(a_list[K], dk)
    uk = lean_int_emod_tonat((z * alpha) * ga_k, dk)
    return prev + [uk]


def certified_global_cross_anchor_interval(M: int = 220) -> tuple[Fraction, Fraction]:
    """Exact certified [ca_lo, ca_hi] for Cycle 8's globalCrossAnchorReal = sum_{m>=0} M(m) * 16^-m
    summing 0 <= m <= M + 2 < L_3 = 390 (where only the r = 2 block [15, 30] differs from bbpCoeffRat),
    using 0 < globalCrossAnchorCoeff(m) < 14 => 0 < tail_{M+2} < (14/15) * 16^-(M + 2) < 16^-M."""
    assert 100 <= M and M + 2 < 390
    # Equal-input and non-coprime regression checks against Mathlib Nat.xgcdAux / solvePrefixLcm (D8)
    assert lean_gcd_ab(0, 5) == (0, 1)
    assert lean_gcd_ab(2, 2) == (1, 0)
    assert solve_prefix_lcm_lean([0], [1], 0, 1) == [1]
    assert solve_prefix_lcm_lean([0], [1], 0, -3) == [0]
    assert solve_prefix_lcm_lean([2, 0], [1, 1], 1, 1) == [2, 1]
    assert solve_prefix_lcm_lean([2, 2], [1, 1], 1, 1) == [2, 1]
    assert solve_prefix_lcm_lean([6, 9, 15], [5, 2, 7], 2, -17) == [7, 5, 4]

    N2, L2, k2 = 78, 15, 39
    s_bbp = bbp_partial_sums(N2)
    acc = Fraction(0)
    for j in range(k2 + 1):
        term = math.comb(k2, j) * s_bbp[N2 - j]
        if j & 1:
            acc -= term
        else:
            acc += term
    beta = (Fraction(16, 15) ** k2) * acc
    d_list = [strip_five_nat(8 * (L2 + i) + 5) for i in range(L2 + 1)]
    a_list = [5 * (16 ** (N2 - (L2 + i))) for i in range(L2 + 1)]
    B_lcm = 1
    for di in d_list:
        B_lcm = math.lcm(B_lcm, di)
    scaled = Fraction(B_lcm, 1) * beta + Fraction(1, 2)
    m_near = scaled.numerator // scaled.denominator
    u_vec = solve_prefix_lcm_lean(d_list, a_list, L2, -m_near)
    assert u_vec == [1, 11, 3, 80, 137, 6, 117, 84, 30, 185, 18, 0, 141, 149, 33, 30]
    expected_deltas = [
        Fraction(5, 1),
        Fraction(55, 133),
        Fraction(5, 47),
        Fraction(400, 149),
        Fraction(685, 157),
        Fraction(10, 11),
        Fraction(585, 173),
        Fraction(420, 181),
        Fraction(50, 63),
        Fraction(925, 197),
        Fraction(90, 41),
        Fraction(0, 1),
        Fraction(705, 221),
        Fraction(745, 229),
        Fraction(55, 79),
        Fraction(150, 49),
    ]
    for idx in range(L2 + 1):
        m_idx = L2 + idx
        assert Fraction(5 * u_vec[idx], strip_five_nat(8 * m_idx + 5)) == expected_deltas[idx]

    lo = Fraction(0)
    p16 = 1
    for m in range(M + 3):
        cm = bbp_coeff_rat(m)
        if L2 <= m <= 2 * L2:
            cm += Fraction(5 * u_vec[m - L2], strip_five_nat(8 * m + 5))
        assert Fraction(0) < cm < Fraction(14)
        lo += cm / p16
        p16 *= 16
    err = Fraction(14, 15 * (16 ** (M + 2)))
    hi = lo + err
    assert err < Fraction(1, 16**M)
    assert ((16**M) * lo).numerator // ((16**M) * lo).denominator == (
        ((16**M) * hi).numerator // ((16**M) * hi).denominator
    )
    return lo, hi


def certified_pi_interval(M: int = 300) -> tuple[Fraction, Fraction]:
    """Exact certified [pi_lo, pi_hi] from S_M * 16^-M and
    0 < pi - S_M * 16^-M <= 8 / (15 * (8*M + 9) * 16^M)."""
    s = Fraction(0)
    p16 = 1
    for j in range(M + 1):
        s += bbp_coeff_rat(j) / p16
        p16 *= 16
    err = Fraction(8, 15 * (8 * M + 9) * (16**M))
    hi = s + err
    assert Fraction(0) < err < Fraction(1, 16**M)
    assert ((16**M) * s).numerator // ((16**M) * s).denominator == (
        ((16**M) * hi).numerator // ((16**M) * hi).denominator
    )
    return s, hi


def certified_tm_interval(M: int = 300) -> tuple[Fraction, Fraction]:
    """Exact certified [tm_lo, tm_hi] for tau_TM = 15 * sum_{j>=0} t_j * 16^-(j+1)
    using prefix M + 2 and geometric tail bound (0, 16^-(M + 2)) subset (0, 16^-M)."""
    lo = Fraction(0)
    p16 = 16
    for j in range(M + 2):
        if thue_morse_bit(j) == 1:
            lo += Fraction(15, p16)
        p16 *= 16
    hi = lo + Fraction(1, 16 ** (M + 2))
    assert ((16**M) * lo).numerator // ((16**M) * lo).denominator == (
        ((16**M) * hi).numerator // ((16**M) * hi).denominator
    )
    assert Fraction(6227016815, 10**11) < lo < hi < Fraction(6227016825, 10**11)
    assert (
        Fraction(1, 17)
        < Fraction(255, 4096)
        < Fraction(16, 257)
        < lo
        < hi
        < Fraction(271, 4352)
        < Fraction(1, 16)
    )
    return lo, hi


def exact_fract(q: Fraction) -> Fraction:
    fl = q.numerator // q.denominator
    fr = q - fl
    assert Fraction(0) <= fr < Fraction(1)
    return fr


def rat_circle_norm(q: Fraction) -> Fraction:
    fr = exact_fract(q)
    return fr if fr <= Fraction(1) - fr else Fraction(1) - fr


def certified_circle_norm_interval(y_lo: Fraction, y_hi: Fraction) -> tuple[Fraction, Fraction]:
    """Given exact [y_lo, y_hi] of width < 1/4, returns exact certified [norm_lo, norm_hi]
    such that realCircleNorm(y) in [norm_lo, norm_hi] for every y in [y_lo, y_hi]."""
    assert y_lo <= y_hi
    width = y_hi - y_lo
    assert width < Fraction(1, 4)
    shifted = y_lo + Fraction(1, 2)
    n_near = shifted.numerator // shifted.denominator
    d_lo = y_lo - n_near
    d_hi = y_hi - n_near
    if d_lo >= Fraction(-1, 2) and d_hi <= Fraction(1, 2):
        if d_lo >= 0:
            return d_lo, d_hi
        if d_hi <= 0:
            return -d_hi, -d_lo
        return Fraction(0), max(-d_lo, d_hi)
    assert d_lo > Fraction(0) and d_hi < Fraction(1)
    return min(d_lo, Fraction(1) - d_hi), Fraction(1, 2)


def outward_decimal_6dp(lo: Fraction, hi: Fraction) -> tuple[str, str]:
    """Exact certified outward 6-decimal-place rounding [floor(10^6 * lo)/10^6, ceil(10^6 * hi)/10^6]
    verified in exact Fraction arithmetic and formatted via divmod so upper boundary 1.000000
    (and any non-negative rational interval) formats cleanly (D7, I6)."""
    assert Fraction(0) <= lo <= hi
    scale = 10**6
    lo_int = (lo.numerator * scale) // lo.denominator
    hi_int = -((-hi.numerator * scale) // hi.denominator)
    assert Fraction(lo_int, scale) <= lo <= hi <= Fraction(hi_int, scale)
    lo_w, lo_f = divmod(lo_int, scale)
    hi_w, hi_f = divmod(hi_int, scale)
    return f"{lo_w}.{lo_f:06d}", f"{hi_w}.{hi_f:06d}"


def hata_s1d_approximants(max_n: int = 25) -> list[dict]:
    """Exact simplified Hata-type two-factor symmetric Q(i) contour period integral (S1-D)
    for theta = pi / 4:
      (1 / (2i)) int_{1-i}^{1+i} (z^2 - 2z + 2)^(2n) (z - 1)^(2n) / z^(3n + 1) dz
        = A_n_signed * (pi / 4) - B_n_signed.
    Stores both signed (A_n_signed, B_n_signed) and sign-normalized (A_n > 0, B_n) coefficients
    (e.g., at n = 1, (-28, -22) normalizes to (28, 22)), preserving B_n / A_n = u_n / q_n and
    |W_n| (I7)."""
    rows: list[dict] = []
    for n in range(1, max_n + 1):
        poly = [1]
        base = [-2, 4, -3, 1]  # (z^2 - 2z + 2) * (z - 1) = z^3 - 3z^2 + 4z - 2
        for _ in range(2 * n):
            nxt = [0] * (len(poly) + 3)
            for i, c in enumerate(poly):
                if c:
                    for j, b in enumerate(base):
                        nxt[i + j] += c * b
            poly = nxt
        A_signed = Fraction(poly[3 * n])
        B_signed = Fraction(0)
        for k, coeff in enumerate(poly):
            if coeff == 0 or k == 3 * n:
                continue
            m = k - 3 * n
            if m > 0:
                re, im = 1, 0
                for _ in range(m):
                    re, im = re - im, re + im
                val = Fraction(im, m)
            else:
                absm = -m
                re, im = 1, 0
                for _ in range(absm):
                    re, im = re + im, im - re
                val = Fraction(im, (1 << absm) * m)
            B_signed -= coeff * val
        assert A_signed != 0
        ratio = B_signed / A_signed
        A_norm, B_norm = (-A_signed, -B_signed) if A_signed < 0 else (A_signed, B_signed)
        assert A_norm > 0 and B_norm / A_norm == ratio
        rows.append(
            {
                "n": n,
                "A_n_signed": A_signed,
                "B_n_signed": B_signed,
                "A_n": A_norm,
                "B_n": B_norm,
                "u_n": ratio.numerator,
                "q_n": ratio.denominator,
                "ratio": ratio,
            }
        )
    assert rows[0]["A_n_signed"] == -28 and rows[0]["B_n_signed"] == -22
    assert rows[0]["A_n"] == 28 and rows[0]["B_n"] == 22
    assert rows[0]["u_n"] == 11 and rows[0]["q_n"] == 14
    assert rows[1]["u_n"] == 2851 and rows[1]["q_n"] == 3630
    for idx in range(len(rows) - 1):
        r0, r1 = rows[idx], rows[idx + 1]
        W_raw = r0["A_n"] * r1["B_n"] - r1["A_n"] * r0["B_n"]
        W_red = r0["q_n"] * r1["u_n"] - r1["q_n"] * r0["u_n"]
        assert W_raw != 0 and W_red != 0
    return rows


def certified_cf_convergents(lo: Fraction, hi: Fraction) -> list[tuple[int, int]]:
    """Exact certified continued-fraction convergents (p_k, q_k) shared by [lo, hi]."""
    a_list: list[int] = []
    x0, x1 = lo, hi
    while True:
        f0 = x0.numerator // x0.denominator
        f1 = x1.numerator // x1.denominator
        if f0 != f1:
            break
        a_list.append(f0)
        r0, r1 = x0 - f0, x1 - f1
        if r0 == 0 or r1 == 0:
            break
        x0, x1 = Fraction(1, 1) / r1, Fraction(1, 1) / r0
    convs: list[tuple[int, int]] = []
    p_prev2, p_prev1 = 0, 1
    q_prev2, q_prev1 = 1, 0
    for a in a_list:
        p = a * p_prev1 + p_prev2
        q = a * q_prev1 + q_prev2
        convs.append((p, q))
        p_prev2, p_prev1 = p_prev1, p
        q_prev2, q_prev1 = q_prev1, q
    return convs


def xgcd_int(a: int, b: int) -> tuple[int, int, int]:
    """Extended Euclidean algorithm returning (g, x, y) with a*x + b*y = g >= 0."""
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        return -old_r, -old_s, -old_t
    return old_r, old_s, old_t


def min_two_denom_error(
    target: int, q0: int, q1: int, abs_e0: Fraction, abs_e1: Fraction
) -> tuple[bool, Fraction | None, tuple[int, int] | None]:
    """Exact convex piecewise-linear minimum over all integer solutions (h, k) in Z^2
    to h * q0 + k * q1 = target of |h| * abs_e0 + |k| * abs_e1."""
    g, x0, y0 = xgcd_int(q0, q1)
    if target % g != 0:
        return False, None, None
    scale = target // g
    h0 = x0 * scale
    k0 = y0 * scale
    step_h = q1 // g
    step_k = q0 // g
    cand_m: set[int] = {0}
    for num, den in ((-h0, step_h), (k0, step_k)):
        fl = num // den
        for d in (-2, -1, 0, 1, 2):
            cand_m.add(fl + d)
    best_val: Fraction | None = None
    best_hk: tuple[int, int] | None = None
    for m in sorted(cand_m):
        hm = h0 + m * step_h
        km = k0 - m * step_k
        assert hm * q0 + km * q1 == target
        val = abs(hm) * abs_e0 + abs(km) * abs_e1
        if best_val is None or val < best_val:
            best_val = val
            best_hk = (hm, km)
    assert best_val is not None and best_hk is not None
    for boundary_m in (min(cand_m) - 1, max(cand_m) + 1):
        hm = h0 + boundary_m * step_h
        km = k0 - boundary_m * step_k
        assert abs(hm) * abs_e0 + abs(km) * abs_e1 >= best_val
    return True, best_val, best_hk


def run_part_a(
    pi_lo: Fraction,
    pi_hi: Fraction,
    tm_lo: Fraction,
    tm_hi: Fraction,
    ca_lo: Fraction,
    ca_hi: Fraction,
) -> None:
    print("=== PART A: Core Rung 2 Critical Carry-Block Alignment Probe (v4) ===")
    print(
        "Certified enclosures: pi_hi - pi_lo < 16^-300, tm_hi - tm_lo = 16^-302 < 16^-300, "
        "ca_hi - ca_lo < 16^-222 < 16^-220."
    )
    max_shift = 260
    bbp_sums = bbp_partial_sums(max_shift + 16)

    for k in (1, 2, 3, 4):
        ell = 1 << (k - 1)
        period = 1 << k
        mult_block = (16**ell) + 1
        thresh = Fraction(1, 16**ell)
        j_count = max_shift // period
        s_end = j_count * period - 1

        pi_viol = [0] * period
        tm_viol = [0] * period
        tm16_viol = [0] * period

        for r in range(period):
            for j in range(j_count):
                s = r + j * period
                scale = mult_block * (16**s)
                n_lo, n_hi = certified_circle_norm_interval(scale * pi_lo, scale * pi_hi)
                if n_lo > thresh:
                    pi_viol[r] += 1
                else:
                    assert n_hi <= thresh, f"Ambiguous pi shift at k={k}, s={s}"
                tn_lo, tn_hi = certified_circle_norm_interval(scale * tm_lo, scale * tm_hi)
                if tn_lo > thresh:
                    tm_viol[r] += 1
                else:
                    assert tn_hi <= thresh, f"Ambiguous tau_TM shift at k={k}, s={s}"
                scale16 = scale * 16
                t16_lo, t16_hi = certified_circle_norm_interval(scale16 * tm_lo, scale16 * tm_hi)
                if t16_lo > thresh:
                    tm16_viol[r] += 1
                else:
                    assert t16_hi <= thresh, f"Ambiguous 16*tau_TM shift at k={k}, s={s}"

        assert min(pi_viol) > 0, f"Expected violations in every class for pi at k={k}"
        assert tm_viol[0] == 0, f"tau_TM must have 0 violations in aligned class r=0 at k={k}"
        assert tm16_viol[period - 1] == 0, (
            f"16*tau_TM must have 0 violations in depth-dependent class r={period - 1} at k={k}"
        )
        if k >= 2:
            assert tm16_viol[(1 << (k - 1)) - 1] > 0
        print(
            f"k={k} (ell={ell:2d}, classes={period:2d}, J={j_count:3d}, s in [0,{s_end}], thresh=1/16^{ell}): "
            f"pi_viol_min..max={min(pi_viol)}..{max(pi_viol)}/{j_count} "
            f"(all {period} classes >0); "
            f"tau_TM[r=0]={tm_viol[0]}/{j_count}; "
            f"16*tau_TM[r={period-1}]={tm16_viol[period-1]}/{j_count}"
        )
        if k <= 2:
            print(f"  pi per-class violations (k={k}): {pi_viol}")
            print(f"  tau_TM per-class violations (k={k}): {tm_viol}")
            print(f"  16*tau_TM per-class violations (k={k}): {tm16_viol}")

    ca_window_viol = 0
    ca_parity_viol = [0, 0]
    for s in range(160):
        if 78 <= s <= 92:
            _, raw_hi = certified_circle_norm_interval((16**s) * ca_lo, (16**s) * ca_hi)
            assert raw_hi < Fraction(1, 10**5), f"Expected < 10^-5 integer proximity at s={s}"
        scale = 17 * (16**s)
        c_lo, c_hi = certified_circle_norm_interval(scale * ca_lo, scale * ca_hi)
        if c_lo > Fraction(1, 16):
            ca_parity_viol[s & 1] += 1
            if 78 <= s <= 91:
                ca_window_viol += 1
        else:
            assert c_hi <= Fraction(1, 16), f"Ambiguous globalCrossAnchorReal shift at s={s}"
    assert ca_window_viol == 0
    assert ca_parity_viol == [57, 67]
    print(
        f"globalCrossAnchorReal finite diagnostic (k=1, ell=1, 0 <= s < 160): "
        f"r=2 steered window [78,92] dist_to_Z < 10^-5; [78,91] carry violations=0/14; "
        f"[0,159] per-parity violations={ca_parity_viol}"
    )

    margin = Fraction(1, 100)
    for k in (1, 2):
        ell = 1 << (k - 1)
        period = 1 << k
        thresh_eps = Fraction(1, 16**ell) + margin
        j_count = max_shift // period
        rat_hits = [0] * period
        for r in range(period):
            for j in range(j_count):
                s = r + j * period
                if s < 13:
                    continue
                tail_bound = Fraction(8, 15 * (8 * (s + ell) + 9)) + Fraction(8, 15 * (8 * s + 9))
                assert tail_bound < margin
                q_sum = bbp_sums[s + ell] + bbp_sums[s]
                if rat_circle_norm(q_sum) >= thresh_eps:
                    rat_hits[r] += 1
        assert min(rat_hits) >= 40
        print(
            f"Rational BBP prefix criterion (k={k}, ell={ell}, eps=1/100, s in [13,{max_shift - 1}]): "
            f"per-class hits >= 1/16^{ell} + 1/100 = {rat_hits}"
        )


def run_part_b(pi_lo: Fraction, pi_hi: Fraction, tm_lo: Fraction, tm_hi: Fraction) -> None:
    print("\n=== PART B: #2 Scout Gate 1 — (S2) + (S1-D) Single-Return Period-Denominator Test (v4) ===")
    # Boundary unit check for outward_decimal_6dp rounding up to 1.000000 (I6)
    assert outward_decimal_6dp(Fraction(9999999, 10**7), Fraction(9999999, 10**7)) == (
        "0.999999",
        "1.000000",
    )

    theta_lo = pi_lo / 4
    theta_hi = pi_hi / 4
    rows = hata_s1d_approximants(25)
    assert len(rows) == 25
    wronskian_max_n = len(rows) - 1
    assert wronskian_max_n == 24
    print(f"Verified (S1-D) consecutive Wronskians W_n != 0 across 1 <= n <= {wronskian_max_n} (u_1/q_1=11/14, u_2/q_2=2851/3630).")

    eps = Fraction(1, 2)
    solvable_p3_p5 = 0
    solvable_mod15_primes = 0
    total_pairs_p3_p5 = 0

    for n in range(1, 24):
        r0, r1 = rows[n - 1], rows[n]
        q0, u0 = r0["q_n"], r0["u_n"]
        q1, u1 = r1["q_n"], r1["u_n"]
        g_n = math.gcd(q0, q1)
        W_tilde = abs(q0 * u1 - q1 * u0)
        assert W_tilde > 0 and W_tilde % g_n == 0
        lattice_step = W_tilde // g_n
        if n == 1:
            assert g_n == 2 and lattice_step == 8

        e0_lo_s = q0 * theta_lo - u0
        e0_hi_s = q0 * theta_hi - u0
        e1_lo_s = q1 * theta_lo - u1
        e1_hi_s = q1 * theta_hi - u1
        assert (e0_lo_s > 0 and e0_hi_s > 0) or (e0_lo_s < 0 and e0_hi_s < 0)
        assert (e1_lo_s > 0 and e1_hi_s > 0) or (e1_lo_s < 0 and e1_hi_s < 0)
        abs_e0_lo = min(abs(e0_lo_s), abs(e0_hi_s))
        abs_e1_lo = min(abs(e1_lo_s), abs(e1_hi_s))

        rhs_cap = eps * max(Fraction(q0, 1) / abs_e0_lo, Fraction(q1, 1) / abs_e1_lo)
        t_max = 0
        while Fraction((16 ** (t_max + 1)) - 271, 1) < rhs_cap:
            t_max += 1
        t_max_5 = 0
        while Fraction((16 ** (t_max_5 + 1)) - 5, 1) < rhs_cap:
            t_max_5 += 1

        if n == 1:
            assert g_n == 2
        else:
            assert g_n % 5 == 0, f"Expected 5 | g_{n}, got g_{n}={g_n}"
        assert (g_n % 3 == 0) == (n >= 4 and n not in (16, 17))
        assert (g_n % 17 == 0) == ((6 <= n <= 12) or (15 <= n <= 23))

        for p in (3, 5):
            for t in range(1, t_max_5 + 1):
                total_pairs_p3_p5 += 1
                ok, _, _ = min_two_denom_error((16**t) - p, q0, q1, abs_e0_lo, abs_e1_lo)
                if ok:
                    solvable_p3_p5 += 1

        if n >= 4:
            for p in (31, 241, 271):
                for t in range(1, t_max + 1):
                    ok, _, _ = min_two_denom_error((16**t) - p, q0, q1, abs_e0_lo, abs_e1_lo)
                    if ok:
                        solvable_mod15_primes += 1

        if n in (1, 2, 4, 8, 12, 16, 20, 23):
            small_primes = [pr for pr in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31) if g_n % pr == 0]
            log10_step = math.log10(lattice_step)
            print(
                f"n={n:2d}: T_max(1/2)={t_max_5:2d} gcd_small_primes={str(small_primes):27s} "
                f"log10(|W_tilde_n|/g_n)={log10_step:6.2f} solvable_p3_p5=0"
            )

    assert total_pairs_p3_p5 == 1480
    assert solvable_p3_p5 == 0
    assert solvable_mod15_primes == 0
    r22, r23 = rows[22], rows[23]
    g23 = math.gcd(r22["q_n"], r23["q_n"])
    step23 = abs(r22["q_n"] * r23["u_n"] - r23["q_n"] * r22["u_n"]) // g23
    assert (10**26) < step23 < (10**27)
    assert (10**5205) < (step23**200) < (10**5207)
    assert t_max_5 == 60

    print(
        f"Exhaustive (S1-D) result: 0 / {total_pairs_p3_p5} solvable (n, t, p) triples across "
        f"1 <= n <= 23, 1 <= t <= T_max(n, 1/2), p in {{3, 5}} (g_1 = 2 blocking odd 16^t - p for t >= 1; "
        f"5 | g_n for all 2 <= n <= 23 while 16^t - 3 = 3 mod 5 and 16^t - 5 = 1 mod 5 for all t >= 0; "
        f"also 0 solvable for p in {{31, 241, 271}} across 4 <= n <= 23; finite homogeneous step "
        f"|W_tilde_23|/g_23 in (10^26, 10^27))."
    )

    convs = certified_cf_convergents(tm_lo, tm_hi)
    assert len(convs) >= 80
    print("\nSide-by-side IMP-2 control (tau_TM CF convergents, gcd(q_k, q_{k+1}) = 1, |W_tilde_k| = 1):")
    for k_idx, t_sample in ((20, 12), (40, 25), (75, 40)):
        p0, q0 = convs[k_idx - 1]
        p1, q1 = convs[k_idx]
        assert math.gcd(q0, q1) == 1
        assert abs(q0 * p1 - q1 * p0) == 1
        s0_lo, s0_hi = q0 * tm_lo - p0, q0 * tm_hi - p0
        s1_lo, s1_hi = q1 * tm_lo - p1, q1 * tm_hi - p1
        assert (s0_lo > 0 and s0_hi > 0) or (s0_lo < 0 and s0_hi < 0)
        assert (s1_lo > 0 and s1_hi > 0) or (s1_lo < 0 and s1_hi < 0)
        e0_lo = min(abs(s0_lo), abs(s0_hi))
        e1_lo = min(abs(s1_lo), abs(s1_hi))
        e0_hi = max(abs(s0_lo), abs(s0_hi))
        e1_hi = max(abs(s1_lo), abs(s1_hi))
        ok3, min3_lo, _ = min_two_denom_error((16**t_sample) - 3, q0, q1, e0_lo, e1_lo)
        _, min3_hi, _ = min_two_denom_error((16**t_sample) - 3, q0, q1, e0_hi, e1_hi)
        ok5, min5_lo, _ = min_two_denom_error((16**t_sample) - 5, q0, q1, e0_lo, e1_lo)
        _, min5_hi, _ = min_two_denom_error((16**t_sample) - 5, q0, q1, e0_hi, e1_hi)
        assert ok3 and ok5 and min3_lo is not None and min5_lo is not None
        assert min3_hi is not None and min5_hi is not None
        if thue_morse_bit(t_sample) == 0:
            assert Fraction(32, 257) < min3_lo <= min3_hi < Fraction(13, 100)
            assert Fraction(64, 257) < min5_lo <= min5_hi < Fraction(26, 100)
        else:
            assert Fraction(48, 257) < min3_lo <= min3_hi < Fraction(20, 100)
            assert Fraction(80, 257) < min5_lo <= min5_hi < Fraction(32, 100)
        d3_lo, d3_hi = outward_decimal_6dp(min3_lo, min3_hi)
        d5_lo, d5_hi = outward_decimal_6dp(min5_lo, min5_hi)
        print(
            f"  IMP-2 k={k_idx:2d}, t={t_sample:2d}: solvable=True "
            f"min_err(p=3) in [{d3_lo}, {d3_hi}] (exact min_err >= 2*tau_TM > 32/257), "
            f"min_err(p=5) in [{d5_lo}, {d5_hi}] (exact min_err >= 4*tau_TM > 64/257)"
        )

    print("\nALL CYCLE 10 EXACT-ARITHMETIC PROBE (v4) ASSERTIONS PASSED.")
    print("STRATEGIC SCOUT OUTCOME: DEMOTE / PARK two-denominator (S2) + (S1-D) single-return")
    print("  sub-route at Gate 1 on the decisive modular gcd trigger (2|g_1 blocking odd 16^t - p")
    print("  for t >= 1, and 5|g_n across 2 <= n <= 23 blocking 16^t - p for p in {3, 5} for all")
    print("  t >= 0; finite homogeneous Wronskian lattice step |W_tilde_23|/g_23 in (10^26, 10^27)")
    print("  recorded as diagnostic).")


def main() -> None:
    pi_lo, pi_hi = certified_pi_interval(300)
    tm_lo, tm_hi = certified_tm_interval(300)
    ca_lo, ca_hi = certified_global_cross_anchor_interval(220)
    run_part_a(pi_lo, pi_hi, tm_lo, tm_hi, ca_lo, ca_hi)
    run_part_b(pi_lo, pi_hi, tm_lo, tm_hi)


if __name__ == "__main__":
    main()
```

### 3.2 `/tmp/pi-m4-cycle10-probes-20261226/receipt_v4.txt` (`4,068` bytes, SHA-256 `22fc8c28ed64401468abb841fc6ce92fb205c025bfd1f1683d310e2a8b75bcbc`)

```text
=== PART A: Core Rung 2 Critical Carry-Block Alignment Probe (v4) ===
Certified enclosures: pi_hi - pi_lo < 16^-300, tm_hi - tm_lo = 16^-302 < 16^-300, ca_hi - ca_lo < 16^-222 < 16^-220.
k=1 (ell= 1, classes= 2, J=130, s in [0,259], thresh=1/16^1): pi_viol_min..max=118..119/130 (all 2 classes >0); tau_TM[r=0]=0/130; 16*tau_TM[r=1]=0/130
  pi per-class violations (k=1): [118, 119]
  tau_TM per-class violations (k=1): [0, 86]
  16*tau_TM per-class violations (k=1): [86, 0]
k=2 (ell= 2, classes= 4, J= 65, s in [0,259], thresh=1/16^2): pi_viol_min..max=64..65/65 (all 4 classes >0); tau_TM[r=0]=0/65; 16*tau_TM[r=3]=0/65
  pi per-class violations (k=2): [65, 65, 64, 65]
  tau_TM per-class violations (k=2): [0, 44, 44, 44]
  16*tau_TM per-class violations (k=2): [44, 44, 44, 0]
k=3 (ell= 4, classes= 8, J= 32, s in [0,255], thresh=1/16^4): pi_viol_min..max=32..32/32 (all 8 classes >0); tau_TM[r=0]=0/32; 16*tau_TM[r=7]=0/32
k=4 (ell= 8, classes=16, J= 16, s in [0,255], thresh=1/16^8): pi_viol_min..max=16..16/16 (all 16 classes >0); tau_TM[r=0]=0/16; 16*tau_TM[r=15]=0/16
globalCrossAnchorReal finite diagnostic (k=1, ell=1, 0 <= s < 160): r=2 steered window [78,92] dist_to_Z < 10^-5; [78,91] carry violations=0/14; [0,159] per-parity violations=[57, 67]
Rational BBP prefix criterion (k=1, ell=1, eps=1/100, s in [13,259]): per-class hits >= 1/16^1 + 1/100 = [108, 109]
Rational BBP prefix criterion (k=2, ell=2, eps=1/100, s in [13,259]): per-class hits >= 1/16^2 + 1/100 = [57, 62, 60, 61]

=== PART B: #2 Scout Gate 1 — (S2) + (S1-D) Single-Return Period-Denominator Test (v4) ===
Verified (S1-D) consecutive Wronskians W_n != 0 across 1 <= n <= 24 (u_1/q_1=11/14, u_2/q_2=2851/3630).
n= 1: T_max(1/2)= 4 gcd_small_primes=[2]                         log10(|W_tilde_n|/g_n)=  0.90 solvable_p3_p5=0
n= 2: T_max(1/2)= 8 gcd_small_primes=[5]                         log10(|W_tilde_n|/g_n)=  1.49 solvable_p3_p5=0
n= 4: T_max(1/2)=12 gcd_small_primes=[3, 5, 11]                  log10(|W_tilde_n|/g_n)=  4.47 solvable_p3_p5=0
n= 8: T_max(1/2)=22 gcd_small_primes=[3, 5, 7, 11, 17, 19, 23]   log10(|W_tilde_n|/g_n)=  8.03 solvable_p3_p5=0
n=12: T_max(1/2)=32 gcd_small_primes=[3, 5, 7, 13, 17, 19, 29, 31] log10(|W_tilde_n|/g_n)= 12.66 solvable_p3_p5=0
n=16: T_max(1/2)=42 gcd_small_primes=[5, 7, 11, 13, 17, 19, 23, 29, 31] log10(|W_tilde_n|/g_n)= 16.27 solvable_p3_p5=0
n=20: T_max(1/2)=52 gcd_small_primes=[3, 5, 7, 11, 13, 17, 19, 29, 31] log10(|W_tilde_n|/g_n)= 25.80 solvable_p3_p5=0
n=23: T_max(1/2)=60 gcd_small_primes=[3, 5, 7, 13, 17, 19, 23, 29, 31] log10(|W_tilde_n|/g_n)= 26.03 solvable_p3_p5=0
Exhaustive (S1-D) result: 0 / 1480 solvable (n, t, p) triples across 1 <= n <= 23, 1 <= t <= T_max(n, 1/2), p in {3, 5} (g_1 = 2 blocking odd 16^t - p for t >= 1; 5 | g_n for all 2 <= n <= 23 while 16^t - 3 = 3 mod 5 and 16^t - 5 = 1 mod 5 for all t >= 0; also 0 solvable for p in {31, 241, 271} across 4 <= n <= 23; finite homogeneous step |W_tilde_23|/g_23 in (10^26, 10^27)).

Side-by-side IMP-2 control (tau_TM CF convergents, gcd(q_k, q_{k+1}) = 1, |W_tilde_k| = 1):
  IMP-2 k=20, t=12: solvable=True min_err(p=3) in [0.124540, 0.124541] (exact min_err >= 2*tau_TM > 32/257), min_err(p=5) in [0.249080, 0.249081] (exact min_err >= 4*tau_TM > 64/257)
  IMP-2 k=40, t=25: solvable=True min_err(p=3) in [0.190487, 0.190488] (exact min_err >= 2*tau_TM > 32/257), min_err(p=5) in [0.315028, 0.315029] (exact min_err >= 4*tau_TM > 64/257)
  IMP-2 k=75, t=40: solvable=True min_err(p=3) in [0.124540, 0.124541] (exact min_err >= 2*tau_TM > 32/257), min_err(p=5) in [0.249080, 0.249081] (exact min_err >= 4*tau_TM > 64/257)

ALL CYCLE 10 EXACT-ARITHMETIC PROBE (v4) ASSERTIONS PASSED.
STRATEGIC SCOUT OUTCOME: DEMOTE / PARK two-denominator (S2) + (S1-D) single-return
  sub-route at Gate 1 on the decisive modular gcd trigger (2|g_1 blocking odd 16^t - p
  for t >= 1, and 5|g_n across 2 <= n <= 23 blocking 16^t - p for p in {3, 5} for all
  t >= 0; finite homogeneous Wronskian lattice step |W_tilde_23|/g_23 in (10^26, 10^27)
  recorded as diagnostic).
```
