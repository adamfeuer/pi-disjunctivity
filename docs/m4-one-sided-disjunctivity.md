# Weyl-free one-sided BBP disjunctivity and the intermediate-block transfer test

**Date:** 2026-12-25 (Research cycle 2)
**Status:** Standalone Lean module [OneSidedBBPDisjunctivity.lean](../PiDisjunctivity/OneSidedBBPDisjunctivity.lean) kernel-checked and audited in [Test.lean](../Test.lean) (`12` full-type checks and `12` `#print axioms` guards = `313` repo-wide, strictly `[propext, Classical.choice, Quot.sound]`, zero `WeylDifferencing` modules in its 18-module transitive project import closure); explicit transfer test verified by exact rational arithmetic (`/tmp/pi-m4-cycle2-transfer-20261225/checker_v3.py`, SHA-256 `ecae1e74ec790330084571e0d855bec948032b0c3da6632d14acfdcbeed0c001`, embedded verbatim in §4).
**Impact on `V` / `PiHexadecimalDisjunctivity`:** **`V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain open.** Removing both exponential-sum bounds and equidistribution succeeds unconditionally on positive irrational 17-adic dipole BBP series and upgrades actual BBP rational prefixes to strict quarter-interior cylinder hits. In the finite side-by-side transfer diagnostic at $N = 36$ across $1 \le t < 240$ for digit `12`, the joint `(hcell, hblock)` witness count is `0` on both $A(n)$ (`0/6` frozen quarter-interior hits) and $4 C(n)$ (`0/3`), failing to discriminate the models through that joint criterion in the tested window, while $A(n)$ visits the digit-`12` cylinder `14` times (`0/14` with $\operatorname{dist}(B_{36,t}^{(A)}, \mathbb{Z}) < 1/128$) versus `0` times for $4 C(n)$ under carry-`1` anti-phase-locking.

---

## 1. Objective and dependency removal

Every prior unconditional disjunctivity proof on the repository's simplified BBP and Stoneham track (`SmoothBBPNormal.lean`, `MultiStonehamNormal.lean`, `GrowingSmoothBBPNormal.lean`, `ExplicitGrowingSmoothBBP.lean`, `TwoTierSquarefreeBBPNormal.lean`) routed through two-sided equidistribution (`Stoneham.IsNormalInBase`) via Weyl's criterion and incomplete exponential-sum bounds (`Stoneham.WeylDifferencing`). In accordance with Row 4 of [current M4 priorities](proof-plan.md#current-m4-priorities), Research cycle 2 tests whether **both** dependencies — Weyl sums and equidistribution — can be eliminated simultaneously in favor of a purely arithmetic one-sided word-forcing mechanism, and subjects the resulting sufficient condition to an explicit side-by-side transfer test on `Real.pi` versus the Wall-C countermodels `4 C(n)` (`nullBBPFourRat`) and `F(n)` (`wallCFModelRat`).

---

## 2. Kernel-checked Weyl-free mechanism and non-normal disjunctive BBP constant

All declarations below live in namespace `PiDisjunctivity` inside [OneSidedBBPDisjunctivity.lean](../PiDisjunctivity/OneSidedBBPDisjunctivity.lean) and are exported by [PiDisjunctivity.lean](../PiDisjunctivity.lean).

### 2.1 Strict quarter-interior rational-prefix hits and signed perturbation transfer

1. **Quarter-interior hits from half-cylinder discrepancy (`quarter_interior_occurs_before_of_discrepancy`):**
   If a finite hexadecimal prefix window $0 \le t < P$ ($P > 0$) of $x \in \mathbb{R}$ has `Ico` discrepancy $\epsilon < \frac{1}{2 \cdot 16^w}$, then for every length-$w$ hexadecimal word $s : \mathrm{Fin}\,w \to \mathrm{Fin}\,16$ (retaining leading zeros and $w = 0$), there exists $t < P$ such that
   $$\operatorname{fract}(16^t x) \in \left[\frac{\mathrm{blockValue}(w, s) + 1/4}{16^w},\, \frac{\mathrm{blockValue}(w, s) + 3/4}{16^w}\right).$$
   Because $\frac{1}{17^{w+1}} < \frac{1}{2 \cdot 16^w}$ for every $w \in \mathbb{N}$ (`grid17_mesh_lt_half_cylinder`), 17-adic grid depth $d = w + 1$ already suffices without enlarging the grid depth.
2. **Actual BBP rational-prefix quarter-interior hits (`bbpCover_prefix_quarter_interior_in_period`):**
   For every $w \in \mathbb{N}$, every $r > 1$ with $r \equiv 1 \pmod{\mathrm{bbpCoverLcm}(w + 1)}$, and every word $s : \mathrm{Fin}\,w \to \mathrm{Fin}\,16$, the actual inclusive rational BBP prefix $S_N = \mathrm{bbpPartialSumRat}\,N$ at $N = (17^{r + (w + 1)} - 1)/8$ hits the strict quarter-interior of $s$'s cylinder at some shift $t < P_N = \operatorname{ord}_{\operatorname{den}(S_N)}(16)$.
3. **One-sided signed perturbation transfer (`word_occurs_of_quarter_interior_perturbation` and `pi_word_of_bbpPrefix_block_perturbation`):**
   For any $y \ge 0$, if $\operatorname{fract}(16^t S)$ lies in the quarter-interior of $s$'s cylinder and
   $$16^{N+t} y = 16^t S + z + \delta \qquad \left(z \in \mathbb{Z},\ |\delta| < \frac{1}{4 \cdot 16^w}\right),$$
   then $y$ contains the exact contiguous word $s$ starting at 0-based post-radix hexadecimal index $N + t$ (`∀ i : Fin w, baseDigit 16 y (N + t + i.val) = (s i).val`), without wrapping across integers at $0$ or $1$. Specializing to $y = \pi$ and $S = \mathrm{bbpPartialSumRat}\,N$ for any $N \ge 16^w$ (`pi_word_of_bbpPrefix_block_perturbation`), the tail satisfies $|\mathrm{bbpTail}(N + t)| \le \frac{8}{15(8(N+t)+9)} < \frac{1}{8 \cdot 16^w}$ for all $t \ge 0$, showing that a **joint witness** $(t, z)$ satisfying both the quarter-interior prefix hypothesis (`hcell`) and the intermediate-block smallness hypothesis (`hblock`),
   $$\left|(\mathrm{bbpPartialSum}(N + t) - 16^t\,\mathrm{bbpPartialSum}\,N) - z\right| < \frac{1}{8 \cdot 16^w} \qquad (z \in \mathbb{Z}),$$
   is **sufficient** for $s$ to occur in $\pi$ at index $N + t$. Here $\mathrm{bbpPartialSum}\,m = \sum_{j=0}^m 16^{m-j}\,\mathrm{bbpCoeff}\,j$ corresponds to `bbpRecurrence (m + 1)` and orbit index $m$, so for $t \ge 1$ the intermediate block is $B_{N,t} := \sum_{j=N+1}^{N+t} 16^{N+t-j}\,\mathrm{bbpCoeff}\,j = 16^t\,\mathrm{bbpTail}\,N - \mathrm{bbpTail}(N + t)$ (and $B_{N,0} = 0$). Neither `hcell` nor `hblock` is necessary for $\pi$ to hit $s$'s cylinder.
4. **General irrationality from disjunctivity (`irrational_of_isDisjunctive`):**
   Every $x \ge 0$ satisfying `IsDisjunctive 16 x` is irrational (`Irrational x`): if $x = q \in \mathbb{Q}$ with denominator $D = \operatorname{den}(q) > 0$, then $D \cdot \operatorname{fract}(16^n q) \in \mathbb{Z}$ for all $n \in \mathbb{N}$, which excludes the cylinder $[1/16^{D+1}, 2/16^{D+1}) \subset (0, 1/D)$ corresponding to $\mathrm{blockValue}(D + 1, s) = 1$.

### 2.2 Explicit positive irrational non-normal disjunctive BBP constant (`dipole17BBPConst`)

Define stage spans $\mathrm{dipole17Span}(k) = 4 \cdot 17^{k+1}$ and anchors $a_0 = 1$, $a_{k+1} = 16(a_k + \mathrm{dipole17Span}(k) + 2)$, with positive two-pole BBP stage blocks
$$\mathrm{dipole17Block}(k) := \frac{1}{17^{k+2} \cdot 16^{a_k}} + \frac{17^{k+2} - 1}{17^{k+2} \cdot 16^{a_k + 4 \cdot 17^{k+1}}}, \qquad \mathrm{dipole17BBPConst} := \sum_{k=0}^\infty \mathrm{dipole17Block}(k).$$

- **Exact dipole integer collapse without Weyl sums:** Because $16^2 = 256 = 1 + 15 \cdot 17$, Lifting-the-Exponent in $\mathbb{Z}/17^{k+2}\mathbb{Z}$ gives $16^{2 \cdot 17^{k+1}} \equiv 1 \pmod{17^{k+2}}$, so $\operatorname{ord}_{17^{k+2}}(16) \le 2 \cdot 17^{k+1}$ and $17^{k+2} \mid \bigl(16^{4 \cdot 17^{k+1}} + (17^{k+2} - 1)\bigr)$. Hence for every $n \ge a_i + 4 \cdot 17^{i+1}$, $16^n\,\mathrm{dipole17Block}(i) \in \mathbb{Z}$.
- **Unconditional disjunctivity (`isDisjunctive_dipole17BBPConst`), positivity (`dipole17BBPConst_pos`), and irrationality (`irrational_dipole17BBPConst`):** Given any word $s$ of length $w$, at stage $w$ ($N = a_w$, $q = 17^{w+2}$), `rational_period_grid_contract` gives complete-period discrepancy $< 1/17^{w+1} < 1/(2 \cdot 16^w)$ for $1/q$, yielding $t < \operatorname{ord}_q(16) \le 2 \cdot 17^{w+1}$ in the quarter-interior of $s$'s cylinder. At index $N + t$:
  - all earlier blocks $i < w$ have already collapsed to exact integers ($a_i + 4 \cdot 17^{i+1} < N \le N + t$);
  - the second pole of stage $w$ lies at distance $4 \cdot 17^{w+1} - t > 2 \cdot 17^{w+1} \ge w + 2$ ahead, contributing $\le 16^{-(w+2)}$;
  - all later blocks $j \ge w + 1$ start at $a_{w+1} \ge N + t + w + 2$, contributing $\le \frac{16}{15} \cdot 16^{-(w+2)}$.
  Since $\bigl(1 + \frac{16}{15}\bigr) 16^{-(w+2)} = \frac{31}{3840} \cdot 16^{-w} < \frac{1}{4 \cdot 16^w}$, `word_occurs_of_quarter_interior_perturbation` forces $s$ at position $N + t$.
- **Refutation of equidistribution and base-16 normality (`not_isNormalInBase_dipole17BBPConst`):** In `Stoneham/Normality.lean`, `IsNormalInBase 16 x` requires `Tendsto (fun M => ((range M).filter (fun n => fract (16^n * x) ∈ Ico a b)).card / M) atTop (nhds (b - a))` for all $0 \le a < b \le 1$. Across the $16\times$ desert $n \in [B_k, 16 B_k)$ where $B_k = a_k + 4 \cdot 17^{k+1}$ and $a_{k+1} = 16 B_k + 32$, all blocks $i \le k$ contribute exact integers to $16^n\,\mathrm{dipole17BBPConst}$ while the remaining tail satisfies $0 \le \eta_n \le \frac{16}{15} \cdot 16^{-(a_{k+1} - n)} \le \frac{16}{15 \cdot 256} < \frac{1}{2}$. Thus at least $15 B_k$ of the first $M_k = 16 B_k$ orbit points lie in $[0, 1/2)$, forcing prefix frequency $\ge 15/16 \not\to 1/2$.
- **Verified transitive import closure (18 project modules, zero exponential-sum modules):** Recursive traversal of `public import` and `import` edges from `PiDisjunctivity.OneSidedBBPDisjunctivity` reaches exactly `BBP.Series`, `BBP.Orbit`, `BBP.RationalPrefix`, `BBP.PrimeDenominator`, `BBP.EulerCover`, `PrimeGrid17`, `Definitions`, `RationalHexOrbit`, `ShiftedGrid`, `RationalGridDiscrepancy`, `BlockValue`, `Digits`, `Cylinders`, `FiniteWordDiscrepancy`, `BBP.DenominatorGrid`, `BBP.Tail`, `Stoneham.Normality`, and `OneSidedBBPDisjunctivity` — zero `WeylDifferencing`, `DivisorBound`, `SimultaneousLTE`, `MultiPrimeExpSum`, `SmoothBBPNormal`, `MultiStonehamNormal`, `WeightedStonehamDichotomy`, `GrowingSmoothBBPNormal`, `ExplicitGrowingSmoothBBP`, or `TwoTierSquarefreeBBPNormal` modules.

---

## 3. Explicit Transfer Test: `Real.pi` vs. Gate 1 (`4 C(n)`) and Gate 2 (`F(n)`)

Comparing `pi_word_of_bbpPrefix_block_perturbation` against dense Wall-C forcing $A(n)$, Gate-1 null forcing $4 C(n)$ (`nullBBPFourRat`), and Gate-2 positive completely monotone forcing $F(n)$ (`wallCFModelRat`) isolates **two structural obstructions** to obtaining joint `(hcell, hblock)` witnesses from `bbpCover_prefix_quarter_interior_in_period` alone.

### 3.1 Barrier A — Lack of a short hitting-time guarantee vs. simultaneous cell placement

In `dipole17BBPConst`, the active denominator at anchor $N = a_w$ is a pure 17-power $q = 17^{w+2}$ ($M = 1$), so the full period $P_w = 2 \cdot 17^{w+1}$ fits inside a pole-free gap $(N, N + 4 \cdot 17^{w+1})$ where `hblock` holds uniformly for all $t < P_w$.

On dense Wall-C forcing, small blocks themselves do occur for very short shifts (for instance, at $t = 1$, $0 < B_{N,1}^{(A)} = A(N + 1) = O(N^{-2})$, and already at $N = 36, t = 1$ we have $0 < B_{36,1}^{(A)} = A(37) < \frac{20}{297 \cdot 302} < \frac{1}{128}$), as well as on sparse dyadic shadow windows $N = 2^s, t \in J_s$. However, `bbpCover_prefix_quarter_interior_in_period` guarantees only $t < P_N = \operatorname{ord}_{\operatorname{den}(S_N)}(16)$ and supplies **no short hitting-time upper bound** ($t = O(1)$) placing `hcell` at a shift where `hblock` also holds. As a finite scale diagnostic at the smallest $17^2$ denominator anchor $N = 36 = (17^2 - 1)/8$ ($8 \cdot 36 + 1 = 289 = 17^2$; note that $N = 36$ has $r + (w + 1) = 2$ and therefore lies outside `bbpCover_prefix_quarter_interior_in_period`, where `hr : 1 < r` alone forces $r + (w + 1) \ge 3$ and hence $N \ge (17^3 - 1)/8 = 614$ for every admissible cover anchor), exact factorization in `checker_v3.py` gives $v_{17}(\operatorname{den}(S_{36})) = 2$ and $\gcd(M_{36}, 34) = 1$ with $\log_2 T_0^{(A)} \approx 76.87$ ($P_{36}^{(A)} = T_0^{(A)}$) and $\log_2 T_0^{(4C)} \approx 110.71$ ($P_{36}^{(4C)} = T_0^{(4C)}$; here $P_{36}/T_0 = 1$ means $17 \mid T_0$, so stepping by $T_0$ fixes the entire rational phase at $N = 36$ rather than generating nontrivial pure 17-adic coset shifts).

### 3.2 Barrier B — Piecewise Gate-1 carry law and anti-phase-locking on `4 C(n)` and `F(n)`

1. **Gate 1 (`nullBBPFourRat`, $4 C(n)$):** As proved in [WallCAvoidingModels.lean](../PiDisjunctivity/BBP/WallCAvoidingModels.lean) (`nullBBPFour_hasSum_zero`, `nullBBPFourPartialSum_pos_and_lt`, `nullBBPFourRecurrence_avoids`), $\sum_{j=0}^\infty 16^{-j} (4 C(j)) = 0$ and every inclusive rational prefix satisfies
   $$0 < S_m^{(4C)} < \frac{1}{2(8m + 9)} < 1 \qquad (\forall m \ge 0),$$
   with $0 < S_m^{(4C)} < \frac{1}{40}$ for all $m \ge 1$. Writing $a = \operatorname{fract}(16^t S_N^{(4C)}) \in [0, 1)$ and $u = S_{N+t}^{(4C)} \in (0, 1)$, the identity $16^t S_N^{(4C)} + B_{N,t}^{(4C)} = S_{N+t}^{(4C)}$ implies $a + \operatorname{fract}(B_{N,t}^{(4C)}) \equiv u \pmod 1$ with $a + \operatorname{fract}(B_{N,t}^{(4C)}) \in [0, 2)$, giving the **exact piecewise carry identity**:
   $$\operatorname{fract}\!\bigl(16^t S_N^{(4C)}\bigr) + \operatorname{fract}\!\bigl(B_{N,t}^{(4C)}\bigr) = \begin{cases} S_{N+t}^{(4C)} & \text{if } \operatorname{fract}\!\bigl(16^t S_N^{(4C)}\bigr) \le S_{N+t}^{(4C)}, \\ 1 + S_{N+t}^{(4C)} & \text{if } \operatorname{fract}\!\bigl(16^t S_N^{(4C)}\bigr) > S_{N+t}^{(4C)}. \end{cases}$$
   - *Carry-`0` branch ($a \le u$):* Nonvacuous; at $N = 1, t = 14$, $S_1^{(4C)} = \frac{1072}{45045}$ and $a = \frac{67}{45045} < S_{15}^{(4C)} < \frac{1}{40}$, so $a + \operatorname{fract}(B_{1,14}^{(4C)}) = S_{15}^{(4C)}$.
   - *Carry-`1` anti-phase-locking branch ($a > u$) whenever $a \ge 1/40$ ($N + t \ge 1$):* Whenever $N + t \ge 1$ and $a = \operatorname{fract}(16^t S_N^{(4C)}) \ge \frac{1}{40}$, we have $u = S_{N+t}^{(4C)} < \frac{1}{40} \le a$, forcing $a + \operatorname{fract}(B_{N,t}^{(4C)}) = 1 + S_{N+t}^{(4C)}$ (for example, at $N = 1, t = 1$, $a = \frac{17152}{45045} \in (\frac{1}{40}, \frac{49}{64})$ already lies in the carry-`1` branch). In particular, on the digit-`12` quarter-interior $[\frac{49}{64}, \frac{51}{64})$ and across the entire open interval $(\frac{3}{4}, \frac{7}{8})$ we have $a > \frac{3}{4} > \frac{1}{40} > u$, so $B_{N,t}^{(4C)}$ deterministically cancels every frozen-prefix visit to $(\frac{3}{4}, \frac{7}{8})$ and returns the combined phase to $(0, 1/40)$.
2. **Gate 2 (`wallCFModelRat`, $F(n)$):** Similarly, $F(n) > 0$ is completely monotone with rational sum $C = 32/21$ and $S_m^{(F)} = 16^m \cdot \frac{32}{21} - E_m$ where $0 < E_m \le \frac{1}{(8m + 9)(8m + 13)}$ for all $m \ge 0$, keeping $\operatorname{fract}(S_{N+t}^{(F)}) \in (31/350, 11/21)$ for all $N + t \ge 0$ (`wallCFRecurrence_avoids`). Hence whenever $\operatorname{fract}(16^t S_N^{(F)}) \in [3/4, 7/8)$, adding $B_{N,t}^{(F)} = S_{N+t}^{(F)} - 16^t S_N^{(F)}$ pulls the combined fractional part back into $(31/350, 11/21)$.

### 3.3 Side-by-side empirical transfer diagnostic on `A(n)` vs. `4 C(n)` (`N = 36`, `1 ≤ t < 240`)

Evaluating the exact digit-`12` ($w = 1, m = 12$) quarter-interior $[\frac{49}{64}, \frac{51}{64})$, block tolerance $\operatorname{dist}(B_{36,t}, \mathbb{Z}) < \frac{1}{8 \cdot 16^1} = \frac{1}{128}$, and digit-`12` cylinder $[\frac{12}{16}, \frac{13}{16}) = [\frac{3}{4}, \frac{13}{16})$ side by side across $1 \le t < 240$ at $N = 36$ yields:

| Forcing model | Frozen `[49/64, 51/64)` hits (`frozen_q12`) | Joint `dist(B_{36,t}, ℤ) < 1/128` at `frozen_q12` | Combined `[12/16, 13/16)` at `frozen_q12` | Total `fract(S_{36+t}) ∈ [12/16, 13/16)` (`total_cyl12`) | `dist(B_{36,t}, ℤ) < 1/128` among `total_cyl12` | Wider frozen `[49/64, 55/64)` hits |
| --- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Actual BBP `A(n)`** | `6` | **`0`** | **`0`** | **`14`** | **`0`** | `23` |
| **Null BBP `4 C(n)`** | `3` | **`0`** | **`0`** | **`0`** | **`0`** | `14` (all carry-`1` cancelled) |

**Diagnostic interpretation and research-priority decision:**
- In this tested finite window ($N = 36$, $1 \le t < 240$, digit `12`), small blocks do occur (e.g., at $t = 1$ where $0 < B_{36,1}^{(A)} = A(37) < 1/128$, while $\operatorname{fract}(16 S_{36}^{(A)}) \notin [49/64, 51/64)$), yet **zero** joint `(hcell, hblock)` witnesses occur on either $A(n)$ (`0/6`) or $4 C(n)$ (`0/3`), so the joint criterion does not discriminate the two models in this window. Meanwhile, all `14` actual-prefix visits $\operatorname{fract}(S_{36+t}^{(A)}) \in [12/16, 13/16)$ in $1 \le t < 240$ occur outside `frozen_q12` and with measured $\operatorname{dist}(B_{36,t}^{(A)}, \mathbb{Z}) \ge 1/128$ (`small_block_at_cyl12 = 0`), whereas $4 C(n)$ has `0` cylinder visits.
- This finite fixture does not prove a general absence of joint `(hcell, hblock)` witnesses at other anchors, words, or asymptotic regimes. As a research-priority decision, we suspend unguided searches for joint `(hcell, hblock)` witnesses without a mechanism controlling simultaneous placement, and focus next on arithmetic invariants that exclude rational-sum Wall-C models (`4 C`, `F`) and piecewise/interpolated models (Models I & II) — for example, testing candidate couplings of global rational forcing $c_n \in \mathbb{Q}(n)$ with an irrational period sum, or another independently demonstrated distinguishing invariant.

---

## 4. Reproducible exact arithmetic checker and receipt

Frozen Python 3 script `/tmp/pi-m4-cycle2-transfer-20261225/checker_v3.py` (SHA-256 `ecae1e74ec790330084571e0d855bec948032b0c3da6632d14acfdcbeed0c001`) and output receipt `/tmp/pi-m4-cycle2-transfer-20261225/receipt_v3.txt` (SHA-256 `053e5d20cdee4fb4a819f95fd9b81de311d0b23e5acc2776181f93deafff0330`, exit `0`):

```text
PASS: 3 stage-k (k=0,1,2) collapse & grid checks; 273 quarter-interior cells (w=0,1,2); stage-0 16x desert [69,1104) verified; carry-0 (1,14) & carry-1 (1,1) regressions verified; B_{36,1}^(A)=A(37)<1/128 verified; N=36 orders log2(T0_A)=76.87 (P_A/T0_A=1), log2(T0_4C)=110.71 (P_4C/T0_4C=1); 1<=t<240 digit-12 stats (frozen_q12, small_block_at_q12, combined_cyl12_at_q12, total_cyl12, small_block_at_cyl12, frozen_wide_[49/64,55/64)): A=(6, 0, 0, 14, 0, 23), 4C=(3, 0, 0, 0, 0, 14).
```

For durable reproducibility independent of `/tmp`, the exact source of `checker_v3.py` is preserved below:

```python
#!/usr/bin/env python3
"""Exact rational verification for Research Cycle 2 (v3):
Weyl-free one-sided BBP disjunctivity + side-by-side intermediate-block transfer test on A(n) vs. 4C(n).

All arithmetic uses exact Python integers and fractions.Fraction (zero floating-point predicates).

Checks:
1. Stage-k (k = 0, 1, 2, matching Lean's dipole17Block k with denominator 17^(k+2) and span 4 * 17^(k+1)):
   - Exact integer collapse: 17^(k+2) divides 16^(4 * 17^(k+1)) + (17^(k+2) - 1).
   - Even-step principal-grid bijection: {16^(2u) mod 17^(k+2) : 0 <= u < 17^(k+1)}
     == {1 + 17j : 0 <= j < 17^(k+1)}.
   - Strict quarter-interior coverage [(m + 1/4)/16^w, (m + 3/4)/16^w) within 0 <= t < 2 * 17^(w+1)
     for w = 0 (1 cell), w = 1 (16 cells), and w = 2 (256 cells) -> 273 cells total.
   - Explicit 16x desert verification on stage k = 0 (anchor a_0 = 1, span = 68, B_0 = 69, M_0 = 1104,
     a_1 = 1136): for every n in [69, 1104), 16^n * dipole17Block(0) is an exact integer and the stage-1
     leading bound 16^n * (16 / (15 * 16^a_1)) <= 16 / (15 * 16^33) < 1/2 holds, giving >= 15/16 of
     [0, M_0) in [0, 1/2).
2. Piecewise Gate-1 carry identity & carry-0 / carry-1 regressions on 4C(n) (nullBBPFourRat):
   - Verifies at N = 1, t = 14 that S_1^(4C) = 1072 / 45045, fract(16^14 * S_1^(4C)) = 67 / 45045 <= S_15^(4C),
     and fract(16^14 * S_1^(4C)) + fract(B_{1,14}^(4C)) == S_15^(4C) (carry-0 branch).
   - Verifies at N = 1, t = 1 that fract(16 * S_1^(4C)) = 17152 / 45045 in (1/40, 49/64) and
     fract(16 * S_1^(4C)) + fract(B_{1,1}^(4C)) == 1 + S_2^(4C) (carry-1 branch below 49/64).
3. Side-by-side Transfer Test at non-cover first-17^2 anchor N = 36 = (17^2 - 1)/8 over 1 <= t < 240:
   - Verifies v_17(den(S_36)) == 2, gcd(M_36, 34) == 1, and exact multiplicative orders T_0 = ord_{M_36}(16)
     and P_36 = ord_{den(S_36)}(16) on both A(n) and 4C(n), plus smallness 0 < B_{36,1}^(A) = A(37) < 1/128.
   - Evaluates the exact digit-12 (w = 1, m = 12) quarter-interior [49/64, 51/64) AND cylinder [12/16, 13/16)
     = [3/4, 13/16) side by side on A(n) and 4C(n):
       * frozen_q12: count of t with fract(16^t * S_36) in [49/64, 51/64)
       * small_block_at_q12: count of frozen_q12 shifts with dist(B_{36,t}, Z) < 1 / (8 * 16^1) = 1/128
       * combined_cyl12_at_q12: count of frozen_q12 shifts where fract(S_{36+t}) lands in [3/4, 13/16)
       * total_cyl12: total shifts t in 1 <= t < 240 where fract(S_{36+t}) lands in [3/4, 13/16)
       * small_block_at_cyl12: count of total_cyl12 shifts that satisfy dist(B_{36,t}, Z) < 1/128
       * frozen_wide: count of t with fract(16^t * S_36) in [49/64, 55/64)
   - Verifies the carry-1 anti-phase-locking branch fract(16^t S_36^(4C)) + fract(B_{36,t}^(4C))
     == 1 + S_{36+t}^(4C) at every frozen hit of 4C(n) in (3/4, 7/8) (as well as [49/64, 51/64) and [49/64, 55/64)).
"""

from fractions import Fraction
import math


def bbp_A(j: int) -> Fraction:
    return (
        Fraction(4, 8 * j + 1)
        - Fraction(2, 8 * j + 4)
        - Fraction(1, 8 * j + 5)
        - Fraction(1, 8 * j + 6)
    )


def null_4C(j: int) -> Fraction:
    return (
        Fraction(4, 8 * j + 1)
        - Fraction(4, 8 * j + 2)
        - Fraction(2, 8 * j + 3)
        - Fraction(4, 8 * j + 4)
        - Fraction(1, 8 * j + 5)
        - Fraction(1, 8 * j + 6)
        + Fraction(1, 2 * (8 * j + 7))
    )


def prefix_table(fn, max_n: int) -> list[Fraction]:
    out = []
    acc = Fraction(0, 1)
    for j in range(max_n + 1):
        acc = 16 * acc + fn(j)
        out.append(acc)
    return out


def fract_rat(q: Fraction) -> Fraction:
    return q - math.floor(q)


def dist_int(q: Fraction) -> Fraction:
    f = fract_rat(q)
    return f if f <= Fraction(1, 2) else Fraction(1, 1) - f


def mult_order(a: int, m: int) -> int:
    if m == 1:
        return 1
    rem = m
    lcm_ord = 1
    for p in range(2, 400):
        if rem % p == 0:
            pk = 1
            while rem % p == 0:
                rem //= p
                pk *= p
            phi = (p - 1) * (pk // p)
            ord_pk = phi
            for q in range(2, phi + 1):
                if phi % q == 0:
                    while ord_pk % q == 0 and pow(a, ord_pk // q, pk) == 1:
                        ord_pk //= q
            lcm_ord = math.lcm(lcm_ord, ord_pk)
    assert rem == 1, f"Unfactored remainder {rem}"
    return lcm_ord


def main() -> None:
    # 1. Lean-aligned stage-k checks (k = 0, 1, 2 -> q = 17^(k+2), span = 4 * 17^(k+1))
    for k in (0, 1, 2):
        q17 = 17 ** (k + 2)
        span = 4 * (17 ** (k + 1))
        assert (pow(16, span) + (q17 - 1)) % q17 == 0
        even_residues = {pow(16, 2 * u, q17) for u in range(17 ** (k + 1))}
        expected = {1 + 17 * j for j in range(17 ** (k + 1))}
        assert even_residues == expected

    # Quarter-interior hits [(m + 1/4)/16^w, (m + 3/4)/16^w) for w = 0, 1, 2
    total_cells = 0
    for w in (0, 1, 2):
        q17 = 17 ** (w + 2)
        period_bound = 2 * (17 ** (w + 1))
        orbit_pts = [Fraction(pow(16, t, q17), q17) for t in range(period_bound)]
        for m in range(16 ** w):
            lo = Fraction(4 * m + 1, 4 * (16 ** w))
            hi = Fraction(4 * m + 3, 4 * (16 ** w))
            assert any(lo <= x < hi for x in orbit_pts)
            total_cells += 1
    assert total_cells == 273

    # Stage-0 16x desert check: a_0 = 1, span_0 = 68, B_0 = 69, M_0 = 1104, a_1 = 1136
    a0, span0 = 1, 68
    B0 = a0 + span0
    M0 = 16 * B0
    a1 = 16 * (B0 + 2)
    assert (B0, M0, a1) == (69, 1104, 1136)
    block0 = Fraction(1, (17 ** 2) * (16 ** a0)) + Fraction(
        (17 ** 2) - 1, (17 ** 2) * (16 ** (a0 + span0))
    )
    for n in range(B0, M0):
        scaled0 = (16 ** n) * block0
        assert scaled0.denominator == 1
        tail_upper = Fraction(16, 15 * (16 ** (a1 - n)))
        assert Fraction(0, 1) < tail_upper < Fraction(1, 2)
    assert (M0 - B0) * 16 == 15 * M0

    # 2. Piecewise carry regressions on 4C(n): carry-0 at (N=1, t=14), carry-1 below 49/64 at (N=1, t=1)
    S4C_all = prefix_table(null_4C, 280)
    SA_all = prefix_table(bbp_A, 280)
    assert S4C_all[1] == Fraction(1072, 45045)
    a_c0 = fract_rat((16 ** 14) * S4C_all[1])
    B_c0 = S4C_all[15] - (16 ** 14) * S4C_all[1]
    assert a_c0 == Fraction(67, 45045) and a_c0 < S4C_all[15] < Fraction(1, 40)
    assert a_c0 + fract_rat(B_c0) == S4C_all[15]

    a_c1 = fract_rat(16 * S4C_all[1])
    B_c1 = S4C_all[2] - 16 * S4C_all[1]
    assert a_c1 == Fraction(17152, 45045) and Fraction(1, 40) < a_c1 < Fraction(49, 64)
    assert a_c1 + fract_rat(B_c1) == 1 + S4C_all[2]

    # 3. Side-by-side Transfer Test at N = 36 over 1 <= t < 240
    N = 36
    S_A = SA_all[N]
    S_4C = S4C_all[N]
    assert S_A.denominator % 289 == 0 and S_A.denominator % (289 * 17) != 0
    assert S_4C.denominator % 289 == 0 and S_4C.denominator % (289 * 17) != 0
    M_A = S_A.denominator // 289
    M_4C = S_4C.denominator // 289
    assert math.gcd(M_A, 34) == 1 and math.gcd(M_4C, 34) == 1
    T0_A = mult_order(16, M_A)
    T0_4C = mult_order(16, M_4C)
    P_A = mult_order(16, S_A.denominator)
    P_4C = mult_order(16, S_4C.denominator)
    assert P_A == T0_A and P_4C == T0_4C

    # Note: at t = 1, B_{36, 1}^(A) = A(37) IS small (< 1/128), while fract(16 * S_36^(A)) misses [49/64, 51/64)
    B_A_t1 = SA_all[N + 1] - 16 * S_A
    assert B_A_t1 == bbp_A(37) and Fraction(0, 1) < B_A_t1 < Fraction(1, 128)
    f_A_t1 = fract_rat(16 * S_A)
    assert not (Fraction(49, 64) <= f_A_t1 < Fraction(51, 64))

    q12_lo, q12_hi = Fraction(49, 64), Fraction(51, 64)   # exact digit-12 quarter-interior
    wide_lo, wide_hi = Fraction(49, 64), Fraction(55, 64) # interior sub-interval of (3/4, 7/8)
    open_lo, open_hi = Fraction(3, 4), Fraction(7, 8)
    cyl12_lo, cyl12_hi = Fraction(12, 16), Fraction(13, 16)
    block_tol = Fraction(1, 128)  # 1 / (8 * 16^1)

    stats = {}
    for label, S_tab in [("A", SA_all), ("4C", S4C_all)]:
        S_N = S_tab[N]
        frozen_q12 = 0
        small_block_at_q12 = 0
        combined_cyl12_at_q12 = 0
        total_cyl12 = 0
        small_block_at_cyl12 = 0
        frozen_wide = 0
        for t in range(1, 240):
            f_frozen = fract_rat(pow(16, t, S_N.denominator) * S_N)
            S_later = S_tab[N + t]
            B_Nt = S_later - (16 ** t) * S_N
            f_later = fract_rat(S_later)
            is_small = dist_int(B_Nt) < block_tol
            if label == "4C" and open_lo < f_frozen < open_hi:
                assert Fraction(0, 1) < S_later < Fraction(1, 40)
                assert f_frozen + fract_rat(B_Nt) == 1 + S_later
            if cyl12_lo <= f_later < cyl12_hi:
                total_cyl12 += 1
                if is_small:
                    small_block_at_cyl12 += 1
            if wide_lo <= f_frozen < wide_hi:
                frozen_wide += 1
                if label == "4C":
                    assert f_frozen + fract_rat(B_Nt) == 1 + S_later
            if q12_lo <= f_frozen < q12_hi:
                frozen_q12 += 1
                if is_small:
                    small_block_at_q12 += 1
                if cyl12_lo <= f_later < cyl12_hi:
                    combined_cyl12_at_q12 += 1
                if label == "4C":
                    assert f_frozen + fract_rat(B_Nt) == 1 + S_later
        stats[label] = (
            frozen_q12,
            small_block_at_q12,
            combined_cyl12_at_q12,
            total_cyl12,
            small_block_at_cyl12,
            frozen_wide,
        )

    assert stats["A"] == (6, 0, 0, 14, 0, 23)
    assert stats["4C"] == (3, 0, 0, 0, 0, 14)

    print(
        f"PASS: 3 stage-k (k=0,1,2) collapse & grid checks; 273 quarter-interior cells (w=0,1,2); "
        f"stage-0 16x desert [69,1104) verified; carry-0 (1,14) & carry-1 (1,1) regressions verified; "
        f"B_{{36,1}}^(A)=A(37)<1/128 verified; N=36 orders log2(T0_A)={math.log2(T0_A):.2f} (P_A/T0_A=1), "
        f"log2(T0_4C)={math.log2(T0_4C):.2f} (P_4C/T0_4C=1); "
        f"1<=t<240 digit-12 stats (frozen_q12, small_block_at_q12, combined_cyl12_at_q12, total_cyl12, small_block_at_cyl12, frozen_wide_[49/64,55/64)): "
        f"A={stats['A']}, 4C={stats['4C']}."
    )


if __name__ == "__main__":
    main()
```

*Scope of finite checks:* All universal claims in §2 are kernel-checked in `PiDisjunctivity/OneSidedBBPDisjunctivity.lean`, and the general prefix bounds $0 < S_m^{(4C)} < \frac{1}{2(8m+9)}$ and $\operatorname{fract}(S_m^{(F)}) \in (31/350, 11/21)$ cited in §3.2 are kernel-checked in `PiDisjunctivity/BBP/WallCAvoidingModels.lean`; the finite script checks supply concrete non-cover anchor diagnostics at $N = 36$, verify the carry-`0` and carry-`1` branches of the Gate-1 piecewise identity, and report exact digit-`12` counts over $1 \le t < 240$ without claiming a general failure theorem outside that window or progress on `V`.
