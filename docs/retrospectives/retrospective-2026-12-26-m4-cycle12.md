# M4 Research Cycle 12: fourth strategy review, Level 2.5 basis-point audit, and three-cycle pre-review reconciliation assessment

Research Cycle 12 checkpoint, 2026-12-26 UTC (`m4/bbp-5adic` from baseline `b545b69`).
Following Cycles 10–11 (`ThueMorseThreshold.lean` `1,785` LOC and
`ThueMorseSubshift.lean` `2,657` LOC, bringing the repository to `66` Lean
modules / `47,054` LOC and `448` `#print axioms` guards alongside `Gate 1`
parking of two-denominator `(S2) + (S1-D)` and the tested `(S3)` symbolic and
Diophantine exclusions), Cycle 12 completed the scheduled fourth Strategy
Review, second five-coordinate Level `2.5` Basis-Point Audit, Carbon-executed
exact-arithmetic audit probe (`cycle12_audit_probe_v3.py`), Plain-English Frame
Card refresh, and scheduled three-cycle (`Cycles 10–12`) evaluation of Carbon's
7-point Pre-Review Evidence Reconciliation Pass and `K = 2` portfolio
(independently accepted across 4 `gpt-6.3-astra` passes `01a2b235`, `01a2b245`,
`01a2b24d`, `01a2b253`). **This cycle added no new Lean declarations and did not prove
universal visitation `V`, `H(Real.pi)`, cofinal depth-one supercritical BBP
exceedance, or `PiHexadecimalDisjunctivity`, all of which remain open.** The
[research log](../research-log.md) owns compact cycle receipts; the
[handoff](../m4-handoff.md) owns live budget and publication state;
[m4-non-bbp-candidate-bases.md §8](../m4-non-bbp-candidate-bases.md#8-research-cycle-12-level-25-basis-point-audit-denominator-preserving-bbp-steering-obstructions-and-c_256-restricted-digit-scout-contract-2026-12-26-utc)
owns the full mathematical proofs and frozen `cycle12_audit_probe_v3.py` source
and execution receipt.

## Authorization and usage accounting across Cycles 10–12

All work ran on account `afdb1338-33ae-4d64-b876-e4d7ed91ce1a` (`prolite`)
inside the active rolling `604800`s weekly allowance segment
(`reset_at = 2027-01-02T04:13:57.000000Z`, baseline `100%` remaining at
`2026-12-26T04:29:27.017586Z`, `available_resets = 0`, `0` banked resets
redeemed by the supervisor, and `credit_balance = 31793.4978140000` unchanged
across every reading; Gemini Carbon tracked separately under host limits):

1. **Cycle 9 close (`e240e83`, `2026-12-26T07:04:02.778426Z`):** `96%` remaining
   (`4` percentage points observed across Cycle 8's 3-pass acceptance review and
   Cycle 9's advisory consultation + 4-pass acceptance review).
2. **Cycle 10 (`3821a88`, `2026-12-26T07:35:51.709445Z` – `2026-12-26T08:34:20.046847Z`):**
   `96% → 94%` remaining (`0` advisory Astra calls; `1` account-wide point
   observed between `07:04Z` and `07:35Z` before initial review, and `1` point
   across Cycle 10's 4-pass acceptance review `01a2b157`, `01a2b165`,
   `01a2b16f`, `01a2b179`).
3. **Cycle 11 (`b545b69`, `2026-12-26T08:46:51.096163Z` – `2026-12-26T10:53:25.437952Z`):**
   `94% → 92%` remaining (`0` points across Cycle 11 exploration helper
   `01a2b189` `94% → 94%`; `1` account-wide point between `08:57Z` and `09:37Z`
   during local Lean compilation charged conservatively; `1` point across Cycle
   11's 4-pass acceptance review `01a2b1c5`, `01a2b1de`, `01a2b1ed`, `01a2b1f8`
   `93% → 92%`).
4. **Cycle 12 advisory consultation & 4-pass acceptance review
   (`2026-12-26T11:00:35.916580Z` – `2026-12-26T12:31:14.901931Z`):**
   `92% → 92%` remaining (`0` points drop across unprimed read-only
   `gpt-6.3-astra` consultation `01a2b213-12b4-7303-a3de-5923a18ca4b6` AND
   Cycle 12's 4-pass independent acceptance review `01a2b235`, `01a2b245`,
   `01a2b24d`, `01a2b253`).

Account-wide whole-percentage readings cannot isolate individual worker calls or
exclude concurrent account activity.

## Mathematical and Level 2.5 Basis-Point Audit synthesis

Carbon pre-recorded its provisional ranking and initial exact-arithmetic probe
(`cycle12_carbon_provisional.md`, `13,619` bytes, SHA-256
`1ea7c111ca664d5561747a1f166bcd416f3bd4eda7aab9a099225293d51aba63`;
`cycle12_audit_probe.py`, `21,107` bytes, SHA-256 `ded5a5636188ac82...`) before
consulting an unprimed read-only `gpt-6.3-astra` strategist
(`01a2b213-12b4-7303-a3de-5923a18ca4b6`, `28,804` bytes, SHA-256
`725e9b6dd433890d55a0562049fb068b0f954fd79ff6ad3ac2922eb955ba3bb9`), and
subsequently verified and froze the synthesized three-part probe
`/tmp/pi-m4-cycle12-audit-probe-20261226/cycle12_audit_probe_v3.py` (`29,266`
bytes, SHA-256 `0d8e5d3dca2430fb2a4c2fe4db6661d4f3f3893ad477688a3f89826dd2f918a0`,
receipt `receipt_v3.txt` `800` bytes, SHA-256
`4f6e1af7c5512415c2a7e6bc21d5d0fc3b986481061ef19cb473a3cc690adaa4`, superseding
initial-review snapshot `cycle12_audit_probe_v2.py` `29,104` bytes, SHA-256
`e97ae4c0f902623522f8c5609bcff8a8a8b4f968a5f57c3bd218644c221e6cf1`).

### Three new Cycle 12 mathematical audit findings

1. **Quotient-lattice refinement and slab lower bound on `(S2) + (S1)`
   multi-denominator combinations (`cycle12_audit_probe_v3.py` Part A):**
   For any $m \ge 2$ rational approximations $(u_0/q_0, \dots, u_{m-1}/q_{m-1})$
   to $\theta = \pi / 4$ with **at least two distinct fractions**
   ($u_i / q_i \neq u_j / q_j$, so $\operatorname{rank}\binom{q^\top}{u^\top} = 2$),
   errors $e_j = q_j \theta - u_j$, $g := \gcd_j q_j > 0$, and
   $G := \gcd_{0 \le i < j < m} \lvert q_i u_j - q_j u_i\rvert > 0$, one has
   $e \cdot v = -u \cdot v \in \mathbb{Z}$ for all $v \in \ker_{\mathbb{Z}}(q)$,
   with exact image $u(\ker_{\mathbb{Z}}(q)) = (G / g)\mathbb{Z}$: **every
   $v \in \ker_{\mathbb{Z}}(q)$ with $u \cdot v \neq 0$** has weighted cost
   $L_e(v) := \sum_j \lvert v_j\rvert \lvert e_j\rvert \ge \lvert u \cdot v\rvert \ge G / g \ge 1$
   (whereas for $m \ge 3$ the simultaneous kernel
   $K_0 := \ker_{\mathbb{Z}}(q) \cap \ker_{\mathbb{Z}}(u)$ has rank $m - 2 \ge 1$,
   witnessed at $m = 3$ whenever the three fractions are not all equal by
   $q \times u \in K_0 \setminus \{0\}$, and a nonzero $v \in K_0$ can indeed
   satisfy $L_e(v) < 1$, e.g. $q = (4, 5, 9), u = (3, 4, 7), v = (1, 1, -1) \in K_0$
   with $L_e(v) = 2(\pi - 3) < 0.2832 < 1$), and every inhomogeneous solution
   $q \cdot c = M$ satisfies
   $L_e(c) \ge \lvert M \theta - u \cdot c\rvert \ge \lVert M \theta\rVert_{\mathbb{R}/\mathbb{Z}}$.
   Thus homogeneous kernel reduction on $\ker_{\mathbb{Z}}(q)$ alone cannot
   force $L_e(c) \to 0$ without $M = 16^t - p$ already making
   $\lVert (16^t - p)\theta\rVert_{\mathbb{R}/\mathbb{Z}}$ small (while for
   unconstrained consecutive continued-fraction convergents there exists a
   solution $c \in \mathbb{Z}^2$ of $q_n c_0 + q_{n+1} c_1 = M$ with
   $L_e(c) \le \lVert M \theta\rVert_{\mathbb{R}/\mathbb{Z}} + 2\lvert M e_n e_{n+1}\rvert$,
   reproducing the original single-return distance rather than retiring the
   general `(S2)` return question). Across `(S1-B)` ($1 \le n \le 20$),
   `(S1-C)` ($1 \le n \le 18$), and `(S1-D)` ($1 \le n \le 24$, where
   $5 \mid q_n$ holds across the computed range $2 \le n \le 24$ while $p = 11$
   gives $22$ tested modularly solvable $(m, \mathrm{start}, t)$ window–exponent
   instances across $t \in \{4, 8, 12\}$), all $300$ primitive pair checks, $30$
   $m = 3$ cross-product joint-kernel checks, and $316$ inhomogeneous checks
   agree.
2. **Smooth $\mathbb{Z}[1/3]$ prime-valuation-preserving BBP perturbation
   overturning Carbon's provisional denominator-growth hypothesis
   (`cycle12_audit_probe_v3.py` Parts B & C + paper all-order Hausdorff collapse):**
   Carbon's initial `15 × CancellingDipole` replica (Part B: mathematical
   replica of $K = 1$ `15 * dipoleForcingRat` summing to
   $48 + \tau_{\mathrm{TM}} / 16^{11663}$, achieving `0 / 128` gap and `0 / 128`
   upper-wall hits on $11663 \le s \le 11790$ with strictly odd polynomial
   denominators, and avoiding both $[15/256, 1/16]$ and $[271/4096, 1/2]$ for
   all sufficiently large $s$ via uniform three-boundary separation
   $\min(15/256 - (17\tau_{\mathrm{TM}} - 1),\; 17(1 - 16\tau_{\mathrm{TM}}) - 1/16,\; 271/4096 - 17\tau_{\mathrm{TM}}/16) = 271/4096 - 17\tau_{\mathrm{TM}}/16 > 5.56 \times 10^{-8}$)
   retired bounded $2$-adic valuation + positivity + finite-$K$ monotonicity +
   odd polynomial denominators, and Carbon provisionally proposed formalizing
   BBP's exponential non-telescoping denominator growth as a Cycle 13 separator.
   **Astra (`01a2b213` §3.1) refuted the sufficiency of exponential denominator
   growth before any Lean expenditure**: because actual BBP $A(n)$ has strictly
   odd reduced denominator for **every** $n \ge 0$ (since
   $-2/(8n+4) - 1/(8n+6) = -(3n+2)/((2n+1)(4n+3))$ cancels $2^2$), fixing any
   finite smoothness order $K \ge 1$, any eventual critical avoider
   $X = (\lfloor 16^L \pi \rfloor + \tau_{\mathrm{TM}}) / 16^L$
   ($\delta := X - \pi$), and powers of three
   $B_n = 3^{\lceil \log_3(C(n+1)^d) \rceil}$ ($d \ge K + 3$) with $R_0 = 0$ and
   $R_n \in B_n^{-1}\mathbb{Z}$, $\lvert R_n - 16^n \delta\rvert \le B_n^{-1}$,
   the perturbed series $M_3(0) := A(0) = 47/15$,
   $M_3(n) := A(n) + R_n - 16 R_{n-1}$ ($n \ge 1$, where $16^n \delta$ cancels
   for $n \ge 2$ so $\lvert M_3(n) - A(n)\rvert \le B_n^{-1} + 16 B_{n-1}^{-1}$)
   simultaneously preserves:
   - exact BBP initialization $M_3(0) = 47/15$,
   - strictly odd polynomially bounded coefficient denominators,
   - strict positivity and all alternating difference inequalities through
     finite order $K$ (for $C, L$ sufficiently large), and
   - **exact reduced-denominator $p$-adic valuations
     $v_p(\operatorname{den}(\cdot))_{M_3} = v_p(\operatorname{den}(\cdot))_A$
     at every prime $p \neq 3$** for $M_3(n)$, $S_n^{(M_3)} = S_n^{(A)} + R_n$,
     and $17 S_s^{(M_3)} + M_3(s + 1) = 17 S_s^{(A)} + A(s + 1) + R_s + R_{s+1}$
     (hence $\lvert\log\operatorname{den}(17 S_s^{(M_3)} + M_3(s+1)) - \log\operatorname{den}(17 S_s^{(A)} + A(s+1))\rvert \le \log B_{s+1} = O(\log s)$
     elementarily; moreover, for all $s \ge 3$, every prime
     $p \in (4s + 7, 8s + 5]$ with $p \equiv 1 \pmod 4$ divides a unique
     $\operatorname{den}(A(m))$ on $0 \le m \le s$ with $p > 19 > 17$, giving
     $\liminf_{s \to \infty} s^{-1}\log\operatorname{den}(17 S_s^{(A)} + A(s+1)) = \liminf_{s \to \infty} s^{-1}\log\operatorname{den}(17 S_s^{(M_3)} + M_3(s+1)) \ge 2 > 0$
     by PNT in arithmetic progressions mod $4$),
   while summing to the critical avoider $X$ (`Part C` verifies a $K = 2, L = 16$
   instance across $0 \le n \le 880$: exact non-$3$ denominator identity on
   $0 \le s \le 879$ reaching `8,610` non-$3$ milli-bits/step at $s = 879$, and
   `0 / 128` gap + `0 / 128` upper-wall hits across $750 \le s \le 877$).
   Conversely (**paper all-order finite-prime-support rigidity**, §3.2), if $M$
   and $A$ are **all-order** completely monotone on $n \ge 0$ with
   $\lim_{n \to \infty} M(n) = 0$ and $M(n) - A(n) \in \mathbb{Z}[S^{-1}]$ for a
   finite prime set $S$ with $\operatorname{den}(M(n) - A(n)) \le C'(n+1)^D$
   ($D \in \mathbb{N}$), choosing $k = \lvert S\rvert D + 1 \in \mathbb{N}_{\ge 1}$
   gives
   $\lvert\Delta^k(M - A)(n)\rvert \le \lVert\nu\rVert_{\mathrm{TV}} k^k (n+k)^{-k} = O_k(n^{-k})$
   against $\operatorname{den}(\Delta^k(M - A)(n)) \le (C')^{\lvert S\rvert}(n+k+1)^{\lvert S\rvert D}$,
   forcing $\Delta^k(M - A)(n) = 0$ for all $n \ge N_*$, hence $(M - A)(n) = 0$
   for all $n \ge N_*$ (a polynomial tending to $0$), and by Weierstrass
   approximation on the signed Hausdorff measure $u^{N_*} d\nu(u)$ on $[0, 1]$
   forcing $\nu\rvert_{(0, 1]} \equiv 0$ and thus $M(n) = A(n)$ for **all**
   $n \ge 1$ ($X - \pi = M(0) - A(0) \in \mathbb{Q}$).
3. **New cross-coordinate `#2` Scout paper join — parity-aligned base-$256$
   `{15, 240}` Cantor proximity against period denominators (Astra `01a2b213` §3.3):**
   Under `Irrational Real.pi` and eventual avoidance of $(\tau', 1 - \tau')$ for
   any $\tau' < 271/4352$ (note that for $\tau_{\mathrm{TM}} < \tau' < 271/4352$,
   $(\tau', 1 - \tau') \subset (\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$, so
   eventual supercritical avoidance is a **weaker** hypothesis than critical
   avoidance $A(\pi)$ and its refutation is stronger), `supercritical_avoid_word_and_no_triple`
   in `ThueMorseSubshift.lean` excludes `000` and `111` triples from some late
   offset onward (so any same-side pair forces
   $\lVert 17 \cdot 16^s \pi\rVert_{\mathbb{R}/\mathbb{Z}} \ge 17(1 - 16\tau') > 1/16$),
   while `irrational_avoid_supercritical_locked_parity` locks one entire parity
   progression to $\lVert 17 \cdot 16^{r + 2j}\pi\rVert_{\mathbb{R}/\mathbb{Z}} \le 17\tau' - 1 < 15/256 < 1/16$
   (forcing opposite sides on that parity; at $\tau' = \tau_{\mathrm{TM}}$ also
   given directly by public theorem `irrational_critical_avoidance_pair_alternation_and_occupancy`).
   Hence there exists an aligned index $M_1 \in \mathbb{N}$ such that every
   aligned hex-digit pair from $M_1$ onward is `0F` ($15$) or `F0` ($240$),
   placing $\{16^N \pi\}$ for every $N \ge M_1$ with $N \equiv M_1 \pmod 2$
   inside the fixed two-digit base-$256$ Cantor set
   $C_{256} := \{\sum_{j \ge 1} c_j 256^{-j} : c_j \in \{15, 240\}\}$ of
   Hausdorff dimension $\mathbf{1/8 = 0.125}$ (vs. $\log 15 / \log 16 > 0.9767$
   for avoiding one hex digit or $\log(8 + \sqrt{63})/\log 16 > 0.9985$ for
   avoiding an overlapping two-digit word such as `01`). For any reduced
   approximation $u_n / q_n$ to $\theta = \pi / 4$ ($q_n = 2^{a_n} Q_n$ with
   $Q_n$ odd, $e_n = q_n \theta - u_n$), choosing the least $N \ge M_1$ with
   $N \equiv M_1 \pmod 2$ and $4N + 2 \ge a_n$
   ($0 \le r_n := 4N + 2 - a_n \le \max(4 M_1 + 2, 7)$) yields an integer
   $P_n = 2^{r_n} u_n - Q_n \lfloor 16^N \pi \rfloor$ **coprime to $Q_n$** with
   $\lvert Q_n \{16^N \pi\} - P_n\rvert = 2^{r_n}\lvert e_n\rvert$, forcing
   $$d_{C_{256}}(Q_n) := \min_{\substack{P \in \mathbb{Z} \\ \gcd(P, Q_n) = 1}} \min_{x \in C_{256}} \lvert Q_n x - P\rvert \le \max(4 \cdot 16^{M_1}, 128)\,\lvert e_n\rvert.$$
   By Farey $1/(4 T^2)$ separation across $2^k \asymp T^{(1+\sigma)/8}$ depth-$k$
   cylinders of $C_{256}$, at most
   $O(T^{(1+\sigma)/8}(1 + T^{1-\sigma})) = O(T^{(9 - 7\sigma)/8})$ reduced
   fractions $P / Q$ with $T \le Q < 2T, \gcd(P, Q) = 1$ satisfy
   $\min_{x \in C_{256}} \lvert Q x - P\rvert \le T^{-\sigma}$ (and hence at most
   $O(T^{(9 - 7\sigma)/8})$ **distinct exceptional denominators** $T \le Q < 2T$
   satisfy $d_{C_{256}}(Q) \le T^{-\sigma}$, $0 < \sigma \le 1$)—**sublinear
   $o(T)$ whenever $\sigma > 1/7 \approx 0.1429$** ($O(T^{1/4})$ at $\sigma = 1$
   for convergents, and sublinear on `(S1-D)` where empirical
   $\sigma \approx 0.247 > 1/7$).

### Five-coordinate Level 2.5 Basis-Point Audit summary (Cycle 12)

| Coordinate | Assessment through Cycle 12 | Symmetric trigger & Cycle 13+ disposition |
| --- | --- | --- |
| **(i) Radix series** ($\sum A(j) 16^{-j}$) | Direct-`V` local-invariant relaxations remain sealed (`CrossAnchorObstruction.lean`); on Cycle 11's supercritical `271 / 4352` consumer, `M_3` (`Part C`) seals exact initialization + odd polynomial denominators + finite-$K$ monotonicity + exact non-$3$ reduced-denominator valuations, leaving **all-order Hausdorff complete monotonicity / global fixed-degree $A(n) \in \mathbb{Q}(n)$** as the surviving unsealed layer. | Preserve $R_{\mathrm{same}} = 2$ on direct-`V` phase selection; **active Cycle 13 Core (`Gate 0`–`Gate 1` paper/Python first, no unscreened Lean)** testing whether all-order Hausdorff / fixed-degree $\mathbb{Q}(n)$ yields quantitative phase leverage beyond uniqueness. |
| **(ii) Exponential kernel** ($e^{i\pi} + 1 = 0$, `(S3)`) | Cycle 11 (`m4-non-bbp-candidate-bases.md` §7) seals standalone and joint `2`-automaticity, $\mathcal{M}_2$, stammering, $\mu(\pi) < 7.10321$, and $S_k^{\min} < 2^k$ exclusions via $2^{\aleph_0}$ avoiders with $\mu \le 6$ in $\Omega_{\mathrm{TM}}$ and $\mu \le 5$ in run-bounded regime *(iii)*. | **Keep tested `(S3)` exclusions parked at `Gate 1`**; reopen only upon a quantitative mixed period-carry identity. |
| **(iii) Period integrals & Padé families** (`(S1)`) | Standalone common-window dispersion remains sealed (`< 2\eta` + `IMP-2`); Part A determines the exact quotient step $(G/g)\mathbb{Z}$ and slab lower bound $L_e(c) \ge \lVert M \theta\rVert_{\mathbb{R}/\mathbb{Z}}$, while `(S1-B/C/D)` odd denominators $Q_n$ enter the new $C_{256}$ ($\dim_H = 1/8$) proximity join above. | **Active Cycle 13 `#2` Scout ingredient (`Gate 0`–`Gate 1` paper/Python)** testing $d_{C_{256}}(Q_n) / \lvert e_n\rvert$ on `(S1-B/C/D)` and $\pi/4$ convergents vs. avoiding controls. |
| **(iv) Gaussian/cyclotomic & multi-radix coupling** (`(S2)`) | Marginal non-power-of-$2$ normality remains sealed; sampled `(S1-D)` $p \in \{3, 5\}$ modular obstruction holds across $2 \le n \le 24$, and homogeneous kernel moves alone cannot force small returns without $\lVert (16^t - p)\theta\rVert$ already small. | **Hold inhomogeneous `(S2) + (S1)` lattice reduction** (retaining saturated 2-row $(g, G)$ audit only as backup Rank 3 if the $C_{256}$ Scout finishes early). |
| **(v) Modular, theta, AGM & continued fractions** | Generic continued-fraction dispersion remains sealed by `IMP-2`; continued-fraction convergents ($\sigma = 1 \gg 1/7$, $O(T^{1/4})$ exceptional count) serve alongside `(S1-D)` in the $C_{256}$ denominator-separation Scout, while modular/AGM forms still lack a carry bridge. | Use $\pi/4$ vs. `IMP-2` / dipole continued fractions inside the Cycle 13 `#2` Scout; keep modular/AGM parked pending a carry observable. |

## Three-cycle Pre-Review Evidence Reconciliation & `K = 2` portfolio evaluation

### Carbon's 7-Point Pre-Review Evidence Reconciliation Pass (`Cycles 10–12`)

| Cycle | Checklist wall time | Pre-review catches | Total review passes | Focused rechecks | Lean contract/proof defects | Doc/checker/disposition defects |
| --- | --- | --- | --- | --- | --- | --- |
| *Cycles 7–8 baseline (mean)* | *Unmeasured* | *Unmeasured* | *4.5* | *3.5* | *0* | *12.5* |
| **Cycle 10** (`3821a88`) | `~2.5` min | `3` | `4` | `3` | `0` (`17` public thms) | `12` |
| **Cycle 11** (`b545b69`) | `~2.8` min | `4` | `4` | `3` | `0` (`18` public thms) | `21` (incl. `5` disposition-drift items; rechecks also supplied `I6`, `I9`, `D20`) |
| **Cycle 12** (this cycle) | `~3.4` min initial (+ `~3.5` min across `3` delta rechecks) | `5` | `4` | `3` | `0` (`0` Lean files) | `14` (`D1–D14` fixed; `I1–I6` implemented; `Q1–Q3` resolved) |
| *Cycles 10–12 observed mean* | *`2.90` min initial* | *`4.0` (`12` total)* | *`4.0`* | *`3.0`* | *`0`* | *`15.7`* |

- **Evaluation against the Cycle 9 rollback rule (`Q3` factual closeout):** Across
  all three post-adoption cycles (`Cycles 10–12`), observed mean total passes
  were **`4.0`** (**`3.0`** focused rechecks, with $r_{10} = r_{11} = r_{12} = 3$
  and $\bar{r} = (6 + 3)/3 = 3.0 < 3.5$) vs. `4.5` (`3.5` focused rechecks)
  across Cycles 7–8, while initial 7-point checklist wall time averaged
  $(2.5 + 2.8 + 3.4)/3 = 2.90$ min (`< 5` min ceiling) with `12` recorded
  pre-review catches (`3 + 4 + 5`), and Cycle 12's three delta-recheck passes
  totaled `1.4 + 1.2 + 0.9 = 3.5` min. Neither rollback condition ($> 5$ min
  average without reducing focused rechecks below `3.5`, or duplication without
  catches) is triggered. Small sample size and heterogeneous mathematical scope
  preclude any causal speedup or defect-reduction claim.
- **Decision (retain & sharpen through Cycle 18 Process Review):** Retain the
  `< 5`-minute 7-point pass and **one bounded-cost delta-recheck rule**
  (`< 2` min per focused recheck, tracked separately from the initial `< 5`-min
  pass) verifying that caller dispositions copy literal Lean signatures,
  literal `receipt.txt` `KEY=VALUE` fields, and exact per-file owner-vs.-summary
  attributions verbatim rather than paraphrasing, while distinguishing mechanical
  discrepancies from mathematically generative review findings (such as Cycle
  11's `I6`, `I9`, `D20`).

### `K = 2` Core + Scout portfolio accounting (`Cycles 9–12`)

| Criterion (`Cycle 9 I3` commitment) | Observed record (`Cycles 9–12`) |
| --- | --- |
| **(a) Protected Scout share executed** | Substantive `Gate 0`–`Gate 1` Scout work executed in Cycles 9 (`(S1)`), 10 (`(S2) + (S1-D)`), 11 (`(S3)`), and 12 (Part A quotient/slab + §3.3 $C_{256}$ design), with **`0` Scout Lean spend** throughout; exact wall-time percentage vs. Core was not metered separately and will be timed explicitly in Cycles 13–18. |
| **(b) Roadmap decisions changed** | Parked standalone `(S1)` common-window dispersion (Cycle 9), sampled two-denominator `(S2) + (S1-D)` (Cycle 10), tested standalone and joint `(S3)` exclusions (Cycle 11), and overturned Carbon's provisional Cycle 13 denominator-growth Lean formalization via `M_3` while opening the $C_{256}$ restricted-digit approximation Scout (Cycle 12). |
| **(c) Surviving $\pi$-specific analytic obligation** | No Scout has yet cleared `Gate 2` for `V`; Cycle 12 produces the concrete `Gate 0`–`Gate 1` candidate $\limsup_{n \to \infty} d_{C_{256}}(Q_n) / \lvert e_n\rvert = \infty$ targeting critical/supercritical avoidance on $\pi$. |

- **Portfolio decision for Cycles 13–15:** Retain **`K = 2` (`~80% Core / ~20% #2 Scout`)**, keeping **both** Cycle 13 tracks at `Gate 0`–`Gate 1` paper/exact-arithmetic initially (spending `0` Lean lines until a quantitative inequality or clean non-duplicative separator earns `Gate 3`, and recording approximate Core vs. Scout wall-clock minutes per cycle through Cycle 18):
  1. **Cycle 13 Core (`~80%`, `Gate 0`–`Gate 1` paper & exact Python first):**
     Test whether **all-order Hausdorff complete monotonicity** or **global
     fixed-degree rational-function structure $A(n) \in \mathbb{Q}(n)$** (beyond
     finite-prime-support $M_3$ uniqueness) imposes a quantitative non-collapse
     inequality on $D_s = \operatorname{ratCircleNorm}(17 S_s^{(A)} + A(s + 1))$
     (or whether an all-order completely monotone moving-odd-denominator series
     **with irrational weighted sum $X \notin \mathbb{Q}$**, matching BBP leading
     decay $15/(64 n^2)$ or $M(0) = 47/15$ and odd polynomial denominators—unlike
     the trivial rational-sum base $15 \cdot \operatorname{dipoleBaseFRat}(n)$
     summing to $48$, `I2`—can also avoid $(\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$).
  2. **Cycle 13 `#2` Scout (`~20%`, `Gate 0`–`Gate 1` exact interval-tree
     Python probe, `0` Lean spend):** Build a terminating exact branch-and-bound
     rational interval-tree solver for $d_{C_{256}}(Q)$ on the base-$256$
     `{15, 240}` Cantor set ($\dim_H = 1/8$, including periodic rational
     $C_{256}$-membership detection for exact $d_{C_{256}}(Q) = 0$ cases such as
     $Q = 17$, certified $[d_{\mathrm{lo}}, d_{\mathrm{hi}}]$ bounds, and an
     explicit `INCONCLUSIVE` status at resource limits, `I4`) and evaluate
     $d_{C_{256}}(Q_n) / \lvert e_n\rvert$ across `(S1-B/C/D)` rows and $\pi/4$
     continued-fraction convergents against matching avoiding controls (`IMP-2`
     $\tau_{\mathrm{TM}}$ convergents and $K = 1$ `15 * dipoleLimit` / $M_3$
     approximants, explicitly including the delayed dipole trivial approximation
     $12/1$ to $X^*(1, t)/4$ where $d_{C_{256}}(1) / \lvert e_0\rvert > 16^{11662}$
     tests large-finite-ratio vs. unbounded-limsup discrimination, `I1`).
