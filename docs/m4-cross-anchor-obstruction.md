# Cross-anchor shift/order tautology, homogeneous kernel reconstruction, and single-series global multi-anchor block-steering obstruction

**Status:** Research Cycle 8 (`2026-12-26 UTC`, branch `m4/bbp-5adic` from baseline `1c39dc2`;
kernel-checked and independently reviewed across three `gpt-6.3-astra` passes: `01a2b09d`, `01a2b0b4`, `01a2b0cd`). The fourteen `@[expose]`
definitions (thirteen computable plus `noncomputable` `globalCrossAnchorReal`) and eighteen public
theorems (with five private definitions and seventy-three private lemmas; zero unused private
helpers) in [`CrossAnchorObstruction.lean`](../PiDisjunctivity/BBP/CrossAnchorObstruction.lean)
(`3,363` LOC) are kernel-checked (`0` `sorry`, `0` custom axioms, zero `WeylDifferencing` modules
in its `16`-module transitive project import closure, exported through
[`PiDisjunctivity.lean`](../PiDisjunctivity.lean) and audited in [`Test.lean`](../Test.lean)
across `413` repo-wide `#print axioms` checks). Recursive traversal over `import` /
`public import` of `PiDisjunctivity.*` rooted at `PiDisjunctivity.BBP.CrossAnchorObstruction`
yields the exact `16`-module project closure `{AcceleratedFiveAdicShadow,
CollisionVisitationBridge, CrossAnchorObstruction, ExceptionalDirectionLift,
FiveAdicNonCancellation, Orbit, RationalPrefix, Series, Tail, TwoOrderHeightRigidity,
WallCAvoidingModels}` under `PiDisjunctivity.BBP` plus `{Definitions, Digits, RationalHexOrbit,
ShiftedGrid, Stoneham.Normality}` under `PiDisjunctivity` (`0` `WeylDifferencing` modules).
All bounded finite diagnostics—the shift/order difference tautology across $0 \le N \le 25$,
$0 \le k \le N + 2$, the $1\mathrm{D}$ homogeneous kernel and order-$\lfloor N/2 \rfloor$ telescoping checks across $1 \le N \le 20$,
exact `Nat.xgcdAux` / `solvePrefixLcm` correspondence (including non-coprime moduli `[6, 9, 15]`)
and weak-inequality $\le 1/H$ collision regression (`R = 1/240, H = 16`), the
arithmetic-progression partial-fraction identity, PNT-free block modulus bounds $2 B_L > 16^L$
($0 \le L \le 40$) and $B_L > \max(145, 8 L) \cdot 16^L$ ($15 \le L \le 40$ and $L_3 = 390$),
Fourier majorant $7(16^L - 1)/(30 L B_L) < 7 / (4350 L)$, and the joint evaluation of the single
global positive rational coefficient sequence `globalCrossAnchorCoeff` across $r = 2$
($N_2 = 78, L_2 = 15$, full $48$-step Pochhammer sweep `0..47`, full $79$-order congruence sweep
`0..78`, and full $40$-order `2k <= 79` denominator sweep `0..39`) and $r = 3$
($N_3 = 1953, L_3 = 390$, full $0 \le n < 1953$ prefix recurrence up to $S'_{1953}$,
$B_{L_r} \mid U_{2 L_r} \mid U_{N_r}$, sampled extended-range steps
$[0, 1, 850, 875, 975, 976, 1172]$, sampled congruence orders
$[0, 1, 850, 875, 976, 1500, 1953]$, sampled `2k <= 1954` denominator orders
$[0, 1, 850, 875, 976]$, `no5(den(S'_n)) | U_n` across $0 \le n \le 100$ and
$n \in \{78, 1953\}$, and certified infinite-series error $< 10^{-6}$ at $r = 2$ and
$< 10^{-92}$ at $r = 3$)—are verified in $100\%$ exact rational arithmetic by
`/tmp/pi-m4-cycle8-crossanchor-20261226/checker_v3.py` (SHA-256 `c09214c468c6ffd07b58207c405091b929eae04e180192b10b0f985d9f6235c2`, receipt
`/tmp/pi-m4-cycle8-crossanchor-20261226/receipt_v3.txt` SHA-256 `3e4986f9e5e88971beb49deab7955ae93873238be973583df7da744d5c14c246`; review record in
[m4-continuation-review.md](agy-reports/m4-continuation-review.md#research-cycle-8--2026-12-26-utc)).

**Scope boundary (`V` and M4 remain open):** Proving Outcomes `(c)` (literal anchor-prefix
telescoping at order $k_r$, Pascal shift/order tautology, $1\mathrm{D}$ homogeneous kernel
reconstruction, and fixed-degree rational-function rigidity) and `(b)` (refuting the coherent
single-series global relaxation $S'_0 = S_0^{(A)} = 47/15$, $S'_{n+1} = 16 S'_n + M(n + 1)$,
$X_0 = S'_{N_r}$ across all anchors $r \ge 2$ while preserving $0 < M(m) < 14$, step-$0$
positivity, extended-range Pochhammer steps $0 \le k < N_r - 2 L_r$ covering all admissible
$2 k \le N_r + 1$, all-order $\bmod\,5^{2r+1}$ measurement-difference congruences, cutoff
primary directions `bbpPrimaryDir r`, and $D' \mid 3^k U_{N_r}$ yet avoiding $(1/16, 15/16)$
across $0 \le i < L_r$ at every $r \ge 2$) **suspends Priority 3** under its Cycle 7 investment
gate without claiming impossibility of proving `V` or refuting actual BBP visitation. `V`, `Hπ`,
M4, and `PiHexadecimalDisjunctivity` remain open.

---

## 1. Question Tested in Cycle 8: Literal Anchor Pinning vs. Coherent Single-Series Relaxation

Cycle 7 ([`m4-two-order-height-rigidity.md`](m4-two-order-height-rigidity.md) §3.1) retired
aggregate prime-to-$5$ denominator bounds $D_{N_r, k}^{(A)} \mid 3^k U_{N_r}$ (`I1`) and
unpinned single-anchor Pochhammer-difference criteria (`I5`/`D12`) by exhibiting the bounded
nonzero common rational translation
$$X_k = R_{N_r, k}^{(A)} + \frac{5 t_r}{U_{N_r}} \qquad (U_{N_r} \le t_r < 2 U_{N_r},\; 5 \le \delta_r < 10),$$
which preserves every single-anchor order step $X_{k+1} - X_k = R_{N_r, k+1}^{(A)} - R_{N_r, k}^{(A)}$,
all-order $\bmod\,5^{2r+1}$ normalized congruences, exact $5$-exponent $2r + k$, and
$D_X \mid 3^k U_{N_r}$ while placing $X_{k_r}$ within $1 / (2 U_{N_r})$ of $\mathbb{Z}$
and violating two structural features of actual BBP:

1. **Initial-prefix pinning:** either the **literal anchor-prefix pin** $X_0 = S_{N_r}^{(A)}$
   (retaining the actual BBP forcing recurrence $S_{n+1}^{(A)} = 16 S_n^{(A)} + A(n + 1)$), or the
   **global initialization pin** $S'_0 = S_0^{(A)} = 47/15$ paired with self-consistent anchor
   initialization $X_0 = S'_{N_r}$; and
2. **Cross-anchor shift coupling:** linking all anchors $N_r = (5^{2r} - 1)/8$
   ($N_{r+1} = 25 N_r + 3$) through **one single global positive rational series**
   $S'_{n+1} = 16 S'_n + M(n + 1)$, $\theta' = \sum_{m=0}^\infty M(m) 16^{-m}$.

Cycle 8 tested these couplings against the three pre-declared outcomes (`I8`):
- **(a)** a quantitative fractional-phase or Fourier non-coherence bound on
  $\operatorname{fract}(16^i R_{N_r, k_r}^{(A)})$;
- **(b)** a single-series global multi-anchor countermodel to a **precisely specified relaxation**
  retaining global initialization $S'_0 = S_0^{(A)} = 47/15$, coherent single-series anchor
  initialization $X_0 = S'_{N_r}$ ($S'_{n+1} = 16 S'_n + M(n + 1)$ with $0 < M(m) < 14$ and
  $S'_{N_r} - S_{N_r}^{(A)} \ge 5 \cdot 16^{N_r - L_r} > 0$, so $S'_{N_r} \neq S_{N_r}^{(A)}$),
  exact BBP Pochhammer steps across $0 \le k < N_r - 2 L_r$ (covering every order $2 k \le N_r + 1$
  admissible for the accelerated-shadow estimate, including the window-accurate orders
  $k_-(r), k_+(r), k_r$), all-order $\bmod\,5^{2r+1}$ measurement-difference congruences, cutoff
  directions `bbpPrimaryDir r`, and $D' \mid 3^k U_{N_r}$ across all $r \ge 2$; or
- **(c)** exact algebraic reconstruction of $R_{N_r, k_r}^{(A)}$, $S_n^{(A)}$, or $A(m)$ without
  supplying any quantitative lower bound on $\operatorname{dist}(16^i R_{N_r, k_r}^{(A)}, \mathbb{Z})$.

Both **(c)** (under literal anchor-prefix pinning $X_0 = S_{N_r}^{(A)}$ with Pochhammer steps up to
$k_r - 1$, under global initialization $S'_0 = 47/15$ with all $N$ steps $0 \le k < N$, or under
fixed-degree $M \in \mathbb{Q}(m)$) and **(b)** (for the coherent single-series relaxation across
all anchors $r \ge 2$ simultaneously) hold, with all eighteen theorems kernel-checked in
[`CrossAnchorObstruction.lean`](../PiDisjunctivity/BBP/CrossAnchorObstruction.lean).

---

## 2. Outcome `(c)`: Literal Anchor Telescoping, Shift-to-Order Tautology, $1\mathrm{D}$ Homogeneous Kernel, and Fixed-Degree Rational Rigidity

### 2.1 Direct telescoping under the literal anchor pin $X_0 = S_{N_r}^{(A)}$

If a candidate shadow sequence $(X_k)_{k \ge 0}$ at anchor $N_r$ literally pins
$X_0 = S_{N_r}^{(A)} = R_{N_r, 0}^{(A)}$ and matches actual BBP's Pochhammer steps
$X_{k+1} - X_k = R_{N_r, k+1}^{(A)} - R_{N_r, k}^{(A)}$ merely for $0 \le k < k_r$ (without even
requiring full-order $0 \le k < N_r$ inversion), telescoping immediately forces
$$X_{k_r} = X_0 + \sum_{k=0}^{k_r - 1} (X_{k+1} - X_k) = S_{N_r}^{(A)} + \sum_{k=0}^{k_r - 1} \bigl(R_{N_r, k+1}^{(A)} - R_{N_r, k}^{(A)}\bigr) = R_{N_r, k_r}^{(A)}$$
(and likewise enforcing the literal BBP recurrence $S'_{n+1} = 16 S'_n + A(n + 1)$ with
$S'_0 = S_0^{(A)}$ forces $S'_n = S_n^{(A)}$ for all $n$). This collapses identically to actual BBP
(**Outcome `(c)`**) with zero quantitative lower bound on
$\operatorname{dist}(16^i R_{N_r, k_r}^{(A)}, \mathbb{Z})$.

### 2.2 Combinatorial shift-to-order difference tautology

For any rational coefficient sequence $M : \mathbb{N} \to \mathbb{Q}$ and any rational prefix
sequence $S : \mathbb{N} \to \mathbb{Q}$, define (`seqPrefixFromCoeff`, `seqAccelShadowRat`):
$$S_n^{(M)} := \sum_{j=0}^n 16^{n - j} M(j), \qquad R_S(N, k) := \left(\frac{16}{15}\right)^k \sum_{j=0}^k (-1)^j \binom{k}{j} S(N - j).$$
Then $S_{n+1}^{(M)} = 16 S_n^{(M)} + M(n + 1)$ (`seqPrefixFromCoeff_succ`), and for $N \ge 1$,
$R_{S^{(M)}}(N, 1) - R_{S^{(M)}}(N, 0) = M(N) / 15$ (`seqAccelShadowRat_step_zero_eq`).

More fundamentally, Pascal's identity $\binom{k+1}{j+1} = \binom{k}{j+1} + \binom{k}{j}$
makes cross-index shift differences and order-step differences **identically proportional** on
*every* sequence $S : \mathbb{N} \to \mathbb{Q}$ and for all $N, k \in \mathbb{N}$
(including `Nat.sub` saturation $k > N$, `seqAccelShadowRat_succ_sub_sixteen_mul`):
$$R_S(N + 1, k) - 16\, R_S(N, k) = 15\,\bigl(R_S(N + 1, k + 1) - R_S(N + 1, k)\bigr).$$

**Consequence:** Cross-index shift coupling $N \mapsto N + 1$ across accelerated shadows supplies
**zero** linear equations independent of the single-anchor order-step differences
$R_S(N', k + 1) - R_S(N', k)$.

### 2.3 Exact $1\mathrm{D}$ homogeneous kernel and algebraic reconstruction

At any fixed anchor $N \in \mathbb{N}$, binomial inversion of $\nabla^k D_N$ proves
(`seqAccelShadowRat_steps_eq_iff_hom_shift`) that two prefix sequences $S_1, S_2$ have identical
order-step differences across all $0 \le k < N$ if and only if their difference on $0 \le n \le N$
lies in the $1$-dimensional homogeneous shift kernel $\operatorname{span}_{\mathbb{Q}}\{16^n\}$:
$$\bigl(\forall k < N,\; R_{S_1}(N, k + 1) - R_{S_1}(N, k) = R_{S_2}(N, k + 1) - R_{S_2}(N, k)\bigr) \iff \bigl(\forall n \le N,\; S_1(n) - S_2(n) = 16^n (S_1(0) - S_2(0))\bigr).$$

Three corollaries follow:
1. **Unpinned $1\mathrm{D}$ global degree of freedom ($c_0 \in \mathbb{Q}$):** Leaving $S(0)$
   unpinned while enforcing all $N$ BBP Pochhammer steps across all $N \ge 1$ restricts $S_n$ to
   $S_n^{(A)} + 16^n c_0$ ($c_0 = S(0) - 47/15 \in \mathbb{Q}$), corresponding to the
   rational-translate real orbit $\pi + c_0$, whose late open-interval visitation is
   unconditionally equivalent (`↔`) to `V` by
   [`AffineOrbit.lean`](../PiDisjunctivity/AffineOrbit.lean) without simplifying phase selection.
2. **Exact reconstruction under global initial pinning (`seqPrefix_eq_bbp_of_all_steps_and_init`):**
   Pinning $S(0) = S_0^{(A)} = 47/15$ together with all $N$ BBP Pochhammer steps $0 \le k < N$
   forces $S(n) = S_n^{(A)}$ identically for all $0 \le n \le N$—collapsing any candidate back to
   actual BBP by pure triangular linear algebra with zero quantitative estimate on
   $\operatorname{dist}(16^i R_{N_r, k_r}^{(A)}, \mathbb{Z})$.
3. **Fixed-degree rational-function rigidity (`ratFunc_eq_bbpCoeffRat_of_cofinal_step_zero`):**
   If $M(m) = P(m) / Q(m)$ for fixed polynomials $P, Q \in \mathbb{Q}[X]$ ($Q(m) \neq 0$ for
   all $m \in \mathbb{N}$) matches BBP even at step $0$ across cofinally many positive indices
   $N \ge 1$, then $(P \cdot \mathrm{den}_A - Q \cdot \mathrm{num}_A)(N) = 0$ at
   arbitrarily large $N$, forcing $M(m) = A(m)$ for all $m \in \mathbb{N}$ by polynomial root
   count—again recovering actual BBP identically with zero fractional-phase estimate.

---

## 3. Outcome `(b)`: PNT-Free Block Modulus Bounds and Single-Series Global Multi-Anchor Block-Steering Obstruction

To test the coherent single-series relaxation—where $X_0 = S'_{N_r}$ comes from **one** global
positive sequence $S'_0 = A(0) = 47/15$, $S'_{n+1} = 16 S'_n + M(n + 1)$, and Pochhammer step
agreement is enforced across $0 \le k < N_r - 2 L_r$ (covering every order $2 k \le N_r + 1$
admissible for the accelerated-shadow estimate, including the window-accurate orders
$k_-(r), k_+(r), k_r$, as well as $k = 0$) alongside all-order $\bmod\,5^{2r+1}$
measurement-difference congruences, cutoff directions `bbpPrimaryDir r`, and $D' \mid 3^k U_{N_r}$
across **all anchors $r \ge 2$ simultaneously**—we construct a single global series perturbed on
disjoint pre-horizon blocks $I_r = [L_r, 2 L_r]$.

### 3.1 Disjoint block geometry and PNT-free partial-fraction LCM lower bound

For $r \ge 1$, $q_r = 5^{2r}$, $N_r = (q_r - 1) / 8$, $L_r = \lfloor N_r / 5 \rfloor$, and
$k_r = \lfloor N_r / 2 \rfloor$ satisfy $N_r = 5 L_r + 3$ and $L_{r+1} = 5 N_r$. Consequently,
for every $r \ge 2$ ($N_2 = 78, L_2 = 15, k_2 = 39$):
$$15 \le L_r < 2 L_r < N_r - k_r = \left\lceil \frac{5 L_r + 3}{2} \right\rceil < N_r < 5 N_r = L_{r+1}.$$
Thus:
- the blocks $I_r = [L_r, 2 L_r]$ ($r \ge 2$) are **pairwise disjoint** with gaps
  $(2 L_r, 5 N_r)$ containing both $N_r$ and the entire observation window $[N_r, N_r + L_r)$; and
- for every order $0 \le k \le N_r - 2 L_r = 3 L_r + 3$, the backward-difference stencil at anchor
  $N_r$ probes only indices $N_r - j \in [2 L_r, N_r]$, where any perturbation supported on
  $m \le 2 L_r$ propagates purely homogeneously as $16^{n - 2 L_r} \Delta S_{2 L_r}$, so the
  shadow translation $R_{S'}(N_r, k) - R_{N_r, k}^{(A)} = S'_{N_r} - S_{N_r}^{(A)}$ is constant across
  $0 \le k \le N_r - 2 L_r$. Taking differences between $k + 1$ and $k$ therefore annihilates that
  constant across the strict range $0 \le k < N_r - 2 L_r$ (covering every order $2 k \le N_r + 1$
  admissible for `abs_shifted_pi_sub_bbpAccelShadow_le`, including $0, k_-(r), k_+(r), k_r$; at the
  boundary $k = N_r - 2 L_r$, order $k + 1$ reaches $2 L_r - 1$ inside $I_r$ and need not cancel).

Define (`stripFiveNat`, `bbpCommonPrimeToFiveLcm`, `bbpBlockFiveFiveLcm`):
$$U_N := \operatorname{lcm}_{0 \le m \le N}\bigl(\operatorname{no5}(8m + 1),\, \operatorname{no5}(8m + 5),\, \operatorname{no5}(2m + 1),\, \operatorname{no5}(4m + 3)\bigr), \qquad B_L := \operatorname{lcm}_{L \le m \le 2 L} \operatorname{no5}(8m + 5).$$
[`CrossAnchorObstruction.lean`](../PiDisjunctivity/BBP/CrossAnchorObstruction.lean) kernel-checks:
1. **Actual-BBP common odd-cofactor envelope (`bbpAccelShadowRat_oddCofactor_dvd_commonLcm`):**
   for all $0 \le k \le N$, $\operatorname{no5}(\operatorname{den}(R_{N, k}^{(A)})) \mid 3^k U_N$;
2. **Block divisibility (`bbpBlockFiveFiveLcm_dvd_commonLcm`):** whenever $2 L \le N$,
   $B_L \mid U_N$;
3. **PNT-free partial-fraction block modulus bounds (`sixteen_pow_lt_two_mul_bbpBlockFiveFiveLcm`,
   `bbpBlockFiveFiveLcm_gt_window_scale`):** using the exact arithmetic-progression partial-fraction
   identity
   $$\sum_{j=0}^L \frac{(-1)^j \binom{L}{j}}{8 L + 5 + 8 j} = \frac{8^L L!}{\prod_{j=0}^L (8 L + 5 + 8 j)},$$
   clearing denominators by $T_L = \operatorname{lcm}_{0 \le j \le L}(8 L + 5 + 8 j)$ and
   using $\gcd(\prod(8 L + 5 + 8 j), 8^L) = 1$ gives
   $\prod_{j=0}^L (8 L + 5 + 8 j) \le T_L \cdot L!$, hence
   $T_L > (8 L + 5) \cdot 8^L \binom{2 L}{L} \ge (8 L + 5) \cdot 16 \cdot 24^{L - 1}$
   for $L \ge 1$. Stripping the highest $5$-power $5^E \le 16 L + 5$ dividing any single factor in
   $[8 L + 5, 16 L + 5]$ yields $(16 L + 5) B_L \ge T_L$, proving **with zero Prime Number Theorem
   inputs**:
   $$2 B_L > 16^L \quad (\forall L \in \mathbb{N}), \qquad B_L > 145 \cdot 16^L \;\land\; B_L > 8 L \cdot 16^L \quad (\forall L \ge 15).$$

### 3.2 Recursive disjoint-block steering and kernel-checked properties of `globalCrossAnchorCoeff`

At each stage $t \in \mathbb{N}$ (anchor $r = t + 2 \ge 2$, block $[L_r, 2 L_r]$), let
$M_{\mathrm{prev}}(m) := A(m) + \mathrm{stagePerturb}(t, m)$ (where $M_{\mathrm{prev}}$ is positive
everywhere, while the cumulative earlier perturbation $\mathrm{stagePerturb}(t, \cdot)$ is
identically zero for $t = 0$ and supported in the inclusive union
$\bigcup_{s=2}^{r-1} [L_s, 2 L_s] \subseteq [0, 2 L_{r-1}]$, hence strictly below $L_r$, for
$t \ge 1$). Let $\beta_r := R_{S^{(M_{\mathrm{prev}})}}(N_r, k_r)$ and
$m_{\mathrm{near}} := \lfloor B_{L_r} \beta_r + 1/2 \rfloor$. Because
$d_i := \operatorname{no5}(8(L_r + i) + 5) > 0$ is odd and coprime to $5$, it is coprime to
$a_i := 5 \cdot 16^{N_r - (L_r + i)}$. Under these positive-modulus and coprimality hypotheses, the
computable Bézout solver `solvePrefixLcm` (using Mathlib's `Nat.gcdA` / `Nat.gcdB` from
`Nat.xgcdAux`, replicated identically by `lean_nat_xgcd` in `checker_v3.py`) constructs natural
integers $u_0 \in [d_0, 2 d_0)$ and $u_i \in [0, d_i)$ ($1 \le i \le L_r$) such that
$$\sum_{i=0}^{L_r} \frac{a_i u_i}{d_i} \equiv -\frac{m_{\mathrm{near}}}{B_{L_r}} \pmod{\mathbb{Z}}.$$
Setting $\eta_r(L_r + i) := \frac{5 u_i}{d_i}$ on $0 \le i \le L_r$ (and $0$ outside
$[L_r, 2 L_r]$, `blockStepPerturb`) satisfies $5 \le \eta_r(L_r) < 10$, $0 \le \eta_r(m) < 5$ for
$L_r < m \le 2 L_r$, $\eta_r(m) \in 5 \mathbb{Z}_{(5)}$, and
$\operatorname{no5}(\operatorname{den}(\eta_r(m))) \mid d_{m - L_r} \mid U_m$.
Because $t < L_{t + 2}$ for all $t \in \mathbb{N}$, the cumulative perturbation stabilizes by
stage $m$, defining **one single global computable coefficient sequence** and its convergent real
series (`globalCrossAnchorCoeff`, `globalCrossAnchorReal`):
$$M(m) := A(m) + \mathrm{stagePerturb}(m, m), \qquad \theta' := \sum_{m=0}^\infty \frac{M(m)}{16^m}.$$

Quantifying `globalCrossAnchorCoeff` and `globalCrossAnchorReal` **outside** $\forall r \ge 2$,
[`CrossAnchorObstruction.lean`](../PiDisjunctivity/BBP/CrossAnchorObstruction.lean) kernel-checks:

1. **Global initial pinning, uniform positivity/boundedness, step-$0$ positivity, and infinite
   separation (`globalCrossAnchorCoeff_bounds_and_ne_bbp`):**
   - $M(0) = A(0) = 47/15$ (so $S'_0 = S_0^{(A)}$ and $S'_{n+1} = 16 S'_n + M(n + 1)$ for all
     $n \in \mathbb{N}$);
   - $0 < M(m) < 14$ for all $m \in \mathbb{N}$;
   - $R_{S'}(N, 1) - R_{S'}(N, 0) = M(N) / 15 > 0$ for all $N \ge 1$; and
   - $M(L_r) \ge A(L_r) + 5 > A(L_r)$ for every $r \ge 2$ ($M \neq A$ at infinitely many indices,
     and $S'_{N_r} - S_{N_r}^{(A)} \ge 5 \cdot 16^{N_r - L_r} > 0$).
2. **Exact multi-anchor BBP Pochhammer step agreement (`globalCrossAnchor_pochhammer_steps_eq`):**
   for every $r \ge 2$ and every $0 \le k < N_r - 2 L_r$ ($= 3 L_r + 3$, covering every order
   $2 k \le N_r + 1$ admissible for the accelerated-shadow estimate, including $0$ and the
   window-accurate orders $k_-(r), k_+(r), k_r$),
   $$R_{S'}(N_r, k + 1) - R_{S'}(N_r, k) = R_{N_r, k + 1}^{(A)} - R_{N_r, k}^{(A)}.$$
3. **All-order $\bmod\,5^{2r+1}$ measurement-difference congruence and primary-direction
   preservation (`globalCrossAnchor_shadowMeas_congruence_and_primaryDir`):** for **every**
   $r, k \in \mathbb{N}$, the **difference**
   `fiveAdicShadowMeas S' r k - fiveAdicShadowMeas bbpPartialSumRat r k` is $5$-integral with
   reduced numerator divisible by $5^{2r+1}$ (at $r = k = 0$ each individual term is $47/15$ and
   their difference is $0$), and `seqPrimaryDir globalCrossAnchorCoeff r = bbpPrimaryDir r`.
4. **Exact $5^{2r+k}$ denominator decomposition and $3^k U_{N_r}$ odd-cofactor envelope
   (`globalCrossAnchor_den_decomposition5`):** for every $r \ge 1$ and $0 \le k \le N_r$,
   $$\operatorname{den}\bigl(R_{S'}(N_r, k)\bigr) = 5^{2r + k} D'_{N_r, k}, \qquad \gcd(D'_{N_r, k}, 10) = 1, \qquad D'_{N_r, k} \mid 3^k U_{N_r}.$$
5. **Simultaneous multi-anchor rational shadow avoidance, maximal collisions, exceptional-list
   membership, and Fourier coherence (`globalCrossAnchor_shadow_window_avoidance_and_collisions`,
   `globalCrossAnchor_windowExpSum_sub_one_le`):** at **every** anchor $r \ge 2$, there exists
   $J_r \in \mathbb{Z}$ with $|R_{S'}(N_r, k_r) - J_r| \le 1 / (2 B_{L_r})$, forcing
   $|16^i R_{S'}(N_r, k_r) - 16^i J_r| < 1 / 4640$ across $0 \le i < L_r$, and hence:
   - $\operatorname{fract}(16^i R_{S'}(N_r, k_r)) \notin (1/16, 15/16)$ for all $0 \le i < L_r$;
   - $\mathrm{ratHexNearCollisionCount}(R_{S'}(N_r, k_r), L_r, 16^{\lfloor \log_{16} L_r \rfloor}) = L_r (L_r - 1) / 2$
     (tested in [`Test.lean`](../Test.lean) both at $r = 2$, $H_2 = 1$, $105$ pairs and at the
     discriminating $r = 3$, $L_3 = 390, H_3 = 256$, $75{,}855$ pairs);
   - `bbpPrimaryDir r` belongs to the $(1/4, 3/4)$-exceptional direction list of
     $Y'_r = R_{S'}(N_r, k_r) - a_r / 5^{2r}$; and
   - $\bigl\|\mathrm{fiveAdicWindowExpSum}(r, L_r, h, Y'_r, a_r) - 1\bigr\| \le \frac{7 |h|}{4350 L_r}$
     for all $h \in \mathbb{Z}$ ($\to 0$ as $r \to \infty$ for every fixed $h$).
6. **Simultaneous multi-anchor real-orbit window avoidance (`hasSum_globalCrossAnchorCoeff`,
   `globalCrossAnchorReal_window_not_mem_Ioo`):** the positive series $\sum_{m=0}^\infty M(m) 16^{-m}$
   converges to `globalCrossAnchorReal` ($\theta'$), and because $\eta(m) = 0$ on the entire
   post-block gap $(2 L_r, 5 N_r)$ while future blocks $r' \ge r + 1$ start at $L_{r+1} = 5 N_r$
   (contributing at most $(32/3) \cdot 16^{N_r + i - 5 N_r} \le 1 / 384$ at shift $N_r + i$),
   $$\bigl|16^{N_r + i} \theta' - 16^i J_r\bigr| < \frac{1}{4640} + \frac{1}{128} + \frac{1}{384} < \frac{1}{16} \qquad (\forall r \ge 2,\; \forall 0 \le i < L_r),$$
   proving $\operatorname{fract}(16^{N_r + i} \theta') \notin (1/16, 15/16)$ across the full
   window $0 \le i < L_r$ at **every** $r \ge 2$.

---

## 4. Strategic Consequence: Suspending Priority 3 Ahead of Cycle 9 Strategy Review

Together, Outcomes `(c)` and `(b)` close the Cycle 8 test on Priority 3:
- **Coherent single-series admissible-order relaxation refuted (`Outcome (b)`):** Retaining global
  initial pinning $S'_0 = 47/15$, coherent single-series recurrence
  $S'_{n+1} = 16 S'_n + M(n + 1)$ ($X_0 = S'_{N_r}$), uniform positivity $0 < M(m) < 14$, step-$0$
  positivity, exact four-term BBP Pochhammer steps across $0 \le k < N_r - 2 L_r$ (covering all
  orders $2 k \le N_r + 1$ admissible for the accelerated-shadow estimate), all-order
  $\bmod\,5^{2r+1}$ measurement-difference congruences, cutoff directions `bbpPrimaryDir r`, exact
  $5$-exponent $2r + k$, and $D' \mid 3^k U_{N_r}$ across **all** $r \ge 2$ still admits a single
  global positive rational series whose rational shadow and convergent real sum simultaneously avoid
  $(1/16, 15/16)$ across every $[N_r, N_r + L_r)$ window ($r \ge 2$), because the pre-horizon block
  modulus $B_{L_r} > 145 \cdot 16^{L_r}$ already exceeds the window scale $16^{L_r}$ without
  violating any Pochhammer equation in $0 \le k < N_r - 2 L_r$.
- **Literal anchor pinning, full-order steps, or fixed-degree rationality tautological
  (`Outcome (c)`):** Enforcing literal anchor-prefix equality $X_0 = S_{N_r}^{(A)}$ with steps up
  to $k_r - 1$, extending Pochhammer step equality with $S'_0 = 47/15$ to all $0 \le k < N_r$, or
  enforcing fixed-degree $M \in \mathbb{Q}(m)$ across anchors collapses identically to
  $R_{N_r, k_r}^{(A)}$, $S_n^{(A)}$, or $A(m)$ by telescoping, triangular linear algebra, or
  polynomial root count, yielding zero quantitative lower bound on
  $\operatorname{dist}(16^i R_{N_r, k_r}^{(A)}, \mathbb{Z})$.

Per the pre-declared Cycle 7/8 investment gate ([`proof-plan.md`](proof-plan.md#current-m4-priorities)),
**Priority 3 is suspended** (`R_same = 2` relative to Cycle 6; reopenable only upon a genuinely
quantitative numerator/Archimedean phase mechanism that exploits the rigid global degree-$4$
rational law $A(m) \in \mathbb{Q}(m)$ across $L_r$ in the presence of the common prime-to-$5$
envelope $\log U_{N_r} = 6 N_r + o(N_r)$ and divisibility
$D_{N_r, k_r}^{(A)} \mid 3^{k_r} U_{N_r}$, i.e.,
$\log D_{N_r, k_r}^{(A)} \le (6 + \frac{1}{2}\log 3) N_r + o(N_r)$), advancing directly to
**Research Cycle 9** (scheduled Strategy Review, Level `2.5` Basis-Point Audit & `(S1)`
Padé/Beukers/Wronskian `Gate 0`–`Gate 1` clean-room scout in
[`m4-non-bbp-candidate-bases.md`](m4-non-bbp-candidate-bases.md), and 9-Cycle Process Review).

---

## 5. Reproducible Bounded Exact Rational Checker and Execution Receipt

### 5.1 Frozen checker source (`/tmp/pi-m4-cycle8-crossanchor-20261226/checker_v3.py`, SHA-256 `c09214c468c6ffd07b58207c405091b929eae04e180192b10b0f985d9f6235c2`)

```python
#!/usr/bin/env python3
"""Exact rational checker v3 for Research Cycle 8 (Cross-Anchor Shift/Order Tautology, Homogeneous
Kernel Reconstruction, and Single-Series Global Multi-Anchor Block-Steering Obstruction).

Verifies in 100% exact rational/integer arithmetic (zero floating-point or Decimal approximations,
fail-closed assertion guard on python -O):
1. Combinatorial shift-to-order difference tautology:
     R_S(N + 1, k) - 16 * R_S(N, k) == 15 * (R_S(N + 1, k + 1) - R_S(N + 1, k))
   across all 0 <= N <= 25 and 0 <= k <= N + 2 (including Nat.sub saturation) on both actual BBP
   prefixes S^(A) and a non-BBP rational test sequence, plus exact 1D homogeneous kernel equivalence:
     (forall 0 <= k < N, R_S(N, k + 1) - R_S(N, k) == R_{S^(A)}(N, k + 1) - R_{S^(A)}(N, k))
       <=> (forall 0 <= n <= N, S_n - S_n^(A) == 16^n * (S_0 - S_0^(A))),
   and order-(N // 2) telescoping under literal anchor-prefix pinning X_0 == S_N^(A) across 1 <= N <= 20.
2. Elementary PNT-free block modulus bound on I_r = [L_r, 2 L_r]:
     B_L = lcm_{L <= m <= 2 L} no5(8 m + 5)
   verifying the arithmetic-progression partial-fraction identity
     sum_{j=0}^L (-1)^j C(L, j) / (8 L + 5 + 8 j) == (8^L * L!) / prod_{j=0}^L (8 L + 5 + 8 j)
   for 0 <= L <= 40, 2 * B_L > 16^L for all 0 <= L <= 40, B_L > 145 * 16^L and B_L > 8 * L * 16^L
   for 15 <= L <= 40 and at L_3 = 390 (where B_15 has 95 bits > 60 bits and B_390 has 2,637 bits >
   1,560 bits, with gcd(B_L, 10) == 1 and B_{L_r} | U_{2 L_r} | U_{N_r}), and the Lean Fourier
   majorant 7 * (16^L - 1) / (30 * L * B_L) < 7 / (4350 * L).
3. Single global positive rational series M(m) = A(m) + eta(m) constructed recursively on disjoint
   blocks [L_r, 2 L_r] (2 * L_r < N_r - k_r < N_r < 5 * N_r = L_{r+1}) using an exact replica of
   Mathlib's Nat.xgcdAux / Nat.gcdA / Nat.gcdB (coefficient-by-coefficient identical to Lean's
   solvePrefixLcm), evaluated jointly across anchors r = 2 (N_2 = 78, L_2 = 15, I_2 = [15, 30])
   and r = 3 (N_3 = 1953, L_3 = 390, I_3 = [390, 780]):
   - global prefix recurrence S'_0 = M(0) = A(0) = 47/15 and S'_{n+1} = 16 * S'_n + M(n + 1) across
     all 0 <= n < 1953 (ending at S'_{1953}), with 0 < M(m) < 14 for all 0 <= m <= 1953,
     M(L_r) >= A(L_r) + 5 > A(L_r), and S'_{N_r} - S_{N_r}^(A) >= 5 * 16^(N_r - L_r) > 0;
   - step-0 Pochhammer positivity R'_{N, 1} - R'_{N, 0} = M(N) / 15 > 0 across 1 <= N <= 100 and at
     N = N_2, N_3;
   - exact four-term BBP Pochhammer step agreement R'_{N_r, k+1} - R'_{N_r, k} ==
     R_{N_r, k+1}^(A) - R_{N_r, k}^(A) == bbp_pochhammer_step(N_r, k) across ALL 48 steps
     0 <= k < N_2 - 2 L_2 = 48 at r = 2 (covering all 2k <= 79 admissible orders including
     k_-(2) = 34, k_+(2) = 35, k_2 = 39) and sampled steps k in [0, 1, 850, 875, 975, 976, 1172]
     in the extended step-agreement range 0 <= k < N_3 - 2 L_3 = 1173 at r = 3;
   - prime-to-5 prefix denominator divisibility no5(den(S'_n)) | U_n across 0 <= n <= 100 and at
     n = N_2, N_3, B_{L_r} | U_{2 L_r} | U_{N_r}, normalized congruences F_k(S'; r) == F_k(S^(A); r)
     (mod 5^(2r+1)) across ALL 79 orders 0..78 at r = 2 and sampled orders
     [0, 1, 850, 875, 976, 1500, 1953] at r = 3, exact 5-exponent 2r + k and D'_{N_r, k},
     D_{N_r, k}^(A) | 3^k U_{N_r} across all 40 orders 0..39 (2k <= 79) at r = 2 and the sampled
     2k <= 1954 orders [0, 1, 850, 875, 976] at r = 3, and identical cutoff primary directions
     a_1 = 9, a_2 = 409, a_3 = 14159;
   - simultaneous multi-anchor window collapse: at BOTH r = 2 (0 <= i < 15) and r = 3 (0 <= i < 390)
     for the SAME global sequence M(m), |16^i (R'_{N_r, k_r} - J_r)| < 1 / 4640 < 1 / (2 H_r),
     certified infinite-series bracket |16^(N_r + i) theta' - 16^i J_r| < 10^-6 (r = 2) and < 10^-92
     (r = 3) (both < 1 / 64 < 1 / 16, avoiding (1/16, 15/16) and (1/4, 3/4) across the full window),
     exact rational Lipschitz Fourier-coherence majorant 7 * |h| * (16^L - 1) / (30 * L * B_L) <=
     7 * |h| / (4350 * L) (strict for h != 0), maximal weak-inequality near-collision count
     ratHexNearCollisionCount (<= 1 / H, matching Lean) == L_r * (L_r - 1) / 2 (plus an explicit
     equality-threshold regression test at R = 1/240, H = 16), and exceptional-direction membership
     of bbpPrimaryDir r.
"""

from fractions import Fraction
import math

if not __debug__:
    raise RuntimeError("Verification requires enabled assertions (do not run with python -O).")


def strip_5(n: int) -> int:
    assert n > 0
    while n % 5 == 0:
        n //= 5
    return n


def mod_5adic_frac(x: Fraction, mod_q: int) -> int:
    assert x.denominator % 5 != 0
    return (x.numerator * pow(x.denominator, -1, mod_q)) % mod_q


def bbp_coeff(j: int) -> Fraction:
    return (
        Fraction(4, 8 * j + 1)
        - Fraction(2, 8 * j + 4)
        - Fraction(1, 8 * j + 5)
        - Fraction(1, 8 * j + 6)
    )


def partial_sums_from_list(coeffs: list[Fraction]) -> list[Fraction]:
    s = Fraction(0)
    out = []
    for c in coeffs:
        s = 16 * s + c
        out.append(s)
    return out


def accel_shadow(prefixes: list[Fraction], N: int, k: int) -> Fraction:
    acc = Fraction(0)
    comb = 1
    for j in range(k + 1):
        idx = N - j if N >= j else 0
        term = comb * prefixes[idx]
        acc = acc - term if (j & 1) else acc + term
        comb = comb * (k - j) // (j + 1)
    return (Fraction(16, 15) ** k) * acc


def five_adic_meas(prefixes: list[Fraction], r: int, k: int) -> Fraction:
    q = 5 ** (2 * r)
    N = (q - 1) // 8
    acc = Fraction(0)
    comb = 1
    for j in range(k + 1):
        idx = N - j if N >= j else 0
        term = comb * prefixes[idx]
        acc = acc - term if (j & 1) else acc + term
        comb = comb * (k - j) // (j + 1)
    return q * acc


def pochhammer_den(N: int, k: int, ell: int) -> int:
    prod = 1
    base = 8 * (N - k) + ell
    for j in range(k + 1):
        prod *= base + 8 * j
    return prod


def bbp_pochhammer_step(N: int, k: int) -> Fraction:
    assert 0 <= k < N
    sign = -1 if (k & 1) else 1
    pref = Fraction(sign * (16**k) * (8**k) * math.factorial(k), 15 ** (k + 1))
    body = (
        Fraction(4, pochhammer_den(N, k, 1))
        - Fraction(2, pochhammer_den(N, k, 4))
        - Fraction(1, pochhammer_den(N, k, 5))
        - Fraction(1, pochhammer_den(N, k, 6))
    )
    return pref * body


def common_prime_to_5_lcm(N: int) -> int:
    u = 1
    for m in range(N + 1):
        for f in (8 * m + 1, 8 * m + 5, 2 * m + 1, 4 * m + 3):
            u = math.lcm(u, strip_5(f))
    assert math.gcd(u, 10) == 1
    return u


def block_five_five_lcm(L: int) -> int:
    b = 1
    for m in range(L, 2 * L + 1):
        b = math.lcm(b, strip_5(8 * m + 5))
    assert math.gcd(b, 10) == 1
    return b


def lean_nat_xgcd(x: int, y: int) -> tuple[int, int, int]:
    """Exact replica of Mathlib's Nat.xgcdAux x 1 0 y 0 1 (Mathlib/Data/Int/GCD.lean),
    returning (Nat.gcd x y, Nat.gcdA x y, Nat.gcdB x y)."""
    assert x >= 0 and y >= 0
    r, s, t = x, 1, 0
    r_p, s_p, t_p = y, 0, 1
    while r > 0:
        q = r_p // r
        r, s, t, r_p, s_p, t_p = r_p % r, s_p - q * s, t_p - q * t, r, s, t
    assert r_p == math.gcd(x, y) and x * s_p + y * t_p == r_p
    return r_p, s_p, t_p


def solve_lcm_grid_residues(
    moduli: list[int], mults: list[int], target_z: int
) -> list[int]:
    """Exact replica of CrossAnchorObstruction.solvePrefixLcm using lean_nat_xgcd (Nat.gcdA /
    Nat.gcdB). Given positive moduli d_0..d_{k-1} and multipliers a_i with gcd(a_i, d_i) = 1,
    returns integers u_0..u_{k-1} with d_0 <= u_0 < 2*d_0 and 0 <= u_i < d_i (for i >= 1) such
    that sum_i (a_i * u_i) / d_i - target_z / lcm(moduli) is an exact integer."""
    assert len(moduli) == len(mults) and len(moduli) >= 1
    for d, a in zip(moduli, mults):
        assert d >= 1 and math.gcd(a, d) == 1

    def rec(idx: int, z: int) -> tuple[int, list[int]]:
        d = moduli[idx]
        a = mults[idx]
        g_ad, gcd_a_ad, _ = lean_nat_xgcd(a, d)
        assert g_ad == 1
        if idx == 0:
            u0 = d + ((z * gcd_a_ad) % d)
            assert d <= u0 < 2 * d
            return d, [u0]
        B_prev = 1
        for m_d in moduli[:idx]:
            B_prev = math.lcm(B_prev, m_d)
        g, alpha, beta = lean_nat_xgcd(B_prev, d)
        B_chk, prev_u = rec(idx - 1, z * beta)
        assert B_chk == B_prev
        uk = ((z * alpha) * gcd_a_ad) % d
        assert 0 <= uk < d
        return (B_prev * d) // g, prev_u + [uk]

    B_tot, u_list = rec(len(moduli) - 1, target_z)
    total_frac = sum(
        Fraction(a * u, d) for a, u, d in zip(mults, u_list, moduli)
    ) - Fraction(target_z, B_tot)
    assert total_frac.denominator == 1
    return u_list


def rat_circle_norm(q: Fraction) -> Fraction:
    fl = q.numerator // q.denominator
    fr = q - fl
    assert Fraction(0) <= fr < Fraction(1)
    return fr if fr <= Fraction(1) - fr else Fraction(1) - fr


def rat_hex_near_collision_count(R: Fraction, L: int, H: int) -> int:
    """Matches Lean's ratHexNearCollisionCount (weak inequality <= 1 / H)."""
    thresh = Fraction(1, H)
    pts = [(16**i) * R for i in range(L)]
    cnt = 0
    for i in range(L):
        for j in range(i + 1, L):
            if rat_circle_norm(pts[j] - pts[i]) <= thresh:
                cnt += 1
    return cnt


def int_log16(n: int) -> int:
    assert n >= 1
    c = 0
    while n >= 16:
        n //= 16
        c += 1
    return c


def main() -> None:
    print(
        "=== Cycle 8 Exact Rational Checker v3: Shift/Order Tautology & Global Block-Steering Model ==="
    )

    # Pass 0: Regression checks for Lean Nat.xgcdAux / solvePrefixLcm correspondence & <= 1/H collisions
    assert lean_nat_xgcd(0, 0) == (0, 0, 1)
    assert lean_nat_xgcd(0, 5) == (5, 0, 1)
    assert lean_nat_xgcd(5, 0) == (5, 1, 0)
    assert lean_nat_xgcd(5, 5) == (5, 1, 0)
    assert lean_nat_xgcd(8, 12) == (4, -1, 1)
    assert solve_lcm_grid_residues([5, 7, 9], [3, 4, 2], -17) == [7, 5, 4]
    assert solve_lcm_grid_residues([6, 9, 15], [5, 2, 7], -17) == [7, 5, 4]
    # Equality-threshold collision regression: |(16 - 1) * (1/240)| = 1/16 == 1/H
    assert rat_circle_norm(Fraction(16, 240) - Fraction(1, 240)) == Fraction(1, 16)
    assert rat_hex_near_collision_count(Fraction(1, 240), 2, 16) == 1

    # Pass 1: Shift-to-order difference tautology & 1D homogeneous kernel reconstruction
    SA_30 = partial_sums_from_list([bbp_coeff(j) for j in range(31)])
    Stest_30 = [Fraction(3 * (n * n + 2), 2 * n + 3) for n in range(31)]
    for seq in (SA_30, Stest_30):
        for N in range(26):
            for k in range(N + 3):
                lhs = accel_shadow(seq, N + 1, k) - 16 * accel_shadow(seq, N, k)
                rhs = 15 * (accel_shadow(seq, N + 1, k + 1) - accel_shadow(seq, N + 1, k))
                assert lhs == rhs
    c0 = Fraction(-7, 13)
    Shom_30 = [SA_30[n] + (16**n) * c0 for n in range(31)]
    for N in range(1, 21):
        for k in range(N):
            step_hom = accel_shadow(Shom_30, N, k + 1) - accel_shadow(Shom_30, N, k)
            step_bbp = accel_shadow(SA_30, N, k + 1) - accel_shadow(SA_30, N, k)
            assert step_hom == step_bbp == bbp_pochhammer_step(N, k)
        # Order-(N//2) telescoping under literal anchor pin X_0 == S_N^(A):
        kh = N // 2
        assert SA_30[N] + sum(bbp_pochhammer_step(N, k) for k in range(kh)) == accel_shadow(
            SA_30, N, kh
        )
        for m_bad in range(1, N + 1):
            Sbad = list(Shom_30)
            Sbad[m_bad] += Fraction(1, 11)
            assert any(
                accel_shadow(Sbad, N, k + 1) - accel_shadow(Sbad, N, k)
                != bbp_pochhammer_step(N, k)
                for k in range(N)
            )
    print(
        "[PASS 1] Shift/order tautology R_S(N+1,k) - 16 R_S(N,k) == 15*(R_S(N+1,k+1) - R_S(N+1,k)) "
        "(0<=N<=25, 0<=k<=N+2), 1D kernel & order-(N//2) telescoping (1<=N<=20), "
        "solvePrefixLcm=[7,5,4] & <=1/H regression verified."
    )

    # Pass 2: Elementary PNT-free block modulus bound B_L = lcm_{L <= m <= 2L} no5(8m + 5)
    for L in range(41):
        x = 8 * L + 5
        lhs_pf = sum(
            ((-1) ** j) * Fraction(math.comb(L, j), x + 8 * j) for j in range(L + 1)
        )
        prod_den = 1
        for j in range(L + 1):
            prod_den *= x + 8 * j
        rhs_pf = Fraction((8**L) * math.factorial(L), prod_den)
        assert lhs_pf == rhs_pf
        BL = block_five_five_lcm(L)
        assert 2 * BL > 16**L
        if L >= 15:
            assert BL > 145 * (16**L) and BL > 8 * L * (16**L)
            # Lean Fourier majorant (2*pi < 7, |R' - J| <= 1/(2*B_L)):
            # 7 * (16^L - 1) / (30 * L * B_L) < 7 / (4350 * L)
            assert Fraction(7 * (16**L - 1), 30 * L * BL) < Fraction(7, 4350 * L)
    B15 = block_five_five_lcm(15)
    B390 = block_five_five_lcm(390)
    assert B15.bit_length() == 95 and B390.bit_length() == 2637
    assert B15 > 145 * (16**15) and B15 > 8 * 15 * (16**15)
    assert B390 > 145 * (16**390) and B390 > 8 * 390 * (16**390)
    assert Fraction(7 * (16**390 - 1), 30 * 390 * B390) < Fraction(7, 4350 * 390)
    print(
        "[PASS 2] Partial-fraction AP identity (0<=L<=40), PNT-free bound 2*B_L > 16^L (0<=L<=40) & "
        "B_L > max(145, 8*L)*16^L, and Fourier majorant < 7/(4350*L) verified: B_15=95b, B_390=2637b."
    )

    # Pass 3: Construct ONE single global coefficient sequence M(0..1953) across r = 2 and r = 3!
    N_max = (5**6 - 1) // 8
    assert N_max == 1953
    M_coeffs = [bbp_coeff(m) for m in range(N_max + 1)]
    J_targets = {}
    B_blocks = {}

    for r in (2, 3):
        qr = 5 ** (2 * r)
        Nr = (qr - 1) // 8
        Lr = Nr // 5
        kr = Nr // 2
        assert 2 * Lr < Nr - kr
        S_pre = partial_sums_from_list(M_coeffs[: Nr + 1])
        beta_r = accel_shadow(S_pre, Nr, kr)
        BL = block_five_five_lcm(Lr)
        B_blocks[r] = BL
        scaled_half = BL * beta_r + Fraction(1, 2)
        m_near = scaled_half.numerator // scaled_half.denominator
        assert abs(beta_r - Fraction(m_near, BL)) <= Fraction(1, 2 * BL)

        moduli = [strip_5(8 * m + 5) for m in range(Lr, 2 * Lr + 1)]
        mults = [5 * (16 ** (Nr - m)) for m in range(Lr, 2 * Lr + 1)]
        u_vec = solve_lcm_grid_residues(moduli, mults, -m_near)
        for offset, u_val in enumerate(u_vec):
            m_idx = Lr + offset
            d_m = moduli[offset]
            eta_m = Fraction(5 * u_val, d_m)
            if offset == 0:
                assert Fraction(5) <= eta_m < Fraction(10)
            else:
                assert Fraction(0) <= eta_m < Fraction(5)
            M_coeffs[m_idx] += eta_m

        S_post = partial_sums_from_list(M_coeffs[: Nr + 1])
        R_post_kr = accel_shadow(S_post, Nr, kr)
        diff_int = R_post_kr - (beta_r - Fraction(m_near, BL))
        assert diff_int.denominator == 1
        J_targets[r] = diff_int.numerator

    SA_all = partial_sums_from_list([bbp_coeff(m) for m in range(N_max + 1)])
    SM_all = partial_sums_from_list(M_coeffs)

    assert SM_all[0] == M_coeffs[0] == bbp_coeff(0) == Fraction(47, 15)
    for n in range(N_max):
        assert SM_all[n + 1] == 16 * SM_all[n] + M_coeffs[n + 1]
    for m in range(N_max + 1):
        assert Fraction(0) < M_coeffs[m] < Fraction(14)
    assert M_coeffs[15] >= bbp_coeff(15) + 5 and M_coeffs[390] >= bbp_coeff(390) + 5

    for N_chk in list(range(1, 101)) + [78, 1953]:
        st0 = accel_shadow(SM_all, N_chk, 1) - accel_shadow(SM_all, N_chk, 0)
        assert st0 == M_coeffs[N_chk] / 15 and st0 > 0

    u_run = 1
    for n_chk in range(101):
        for f in (8 * n_chk + 1, 8 * n_chk + 5, 2 * n_chk + 1, 4 * n_chk + 3):
            u_run = math.lcm(u_run, strip_5(f))
        assert u_run % strip_5(SM_all[n_chk].denominator) == 0

    T1_A = 16 * SA_all[2] + Fraction(4, 25)
    T1_M = 16 * SM_all[2] + Fraction(4, 25)
    assert T1_M == T1_A and mod_5adic_frac(25 * T1_M, 25) == 9

    for r in (2, 3):
        qr = 5 ** (2 * r)
        Nr = (qr - 1) // 8
        Lr = Nr // 5
        kr = Nr // 2
        Hr = 16 ** int_log16(Lr)
        assert Hr == (1 if r == 2 else 256)
        vr = 5 ** (2 * r - 4)
        k_lo, k_hi = 34 * vr, 35 * vr
        U_2Lr = common_prime_to_5_lcm(2 * Lr)
        U_Nr = common_prime_to_5_lcm(Nr)
        assert U_2Lr % B_blocks[r] == 0 and U_Nr % U_2Lr == 0
        assert U_Nr % strip_5(SM_all[Nr].denominator) == 0
        assert SM_all[Nr] - SA_all[Nr] >= 5 * (16 ** (Nr - Lr))

        assert M_coeffs[Nr] == bbp_coeff(Nr)
        Tr_A = 16 * SA_all[Nr - 1] + Fraction(4, qr)
        Tr_M = 16 * SM_all[Nr - 1] + Fraction(4, qr)
        a_dir = mod_5adic_frac(qr * Tr_A, qr)
        assert mod_5adic_frac(qr * Tr_M, qr) == a_dir
        assert a_dir == (409 if r == 2 else 14159)

        step_orders = (
            list(range(Nr - 2 * Lr))
            if r == 2
            else [0, 1, k_lo, k_hi, kr - 1, kr, Nr - 2 * Lr - 1]
        )
        for k_s in step_orders:
            assert k_s < Nr - 2 * Lr
            step_M = accel_shadow(SM_all, Nr, k_s + 1) - accel_shadow(SM_all, Nr, k_s)
            step_A = accel_shadow(SA_all, Nr, k_s + 1) - accel_shadow(SA_all, Nr, k_s)
            assert step_M == step_A == bbp_pochhammer_step(Nr, k_s)

        cong_orders = (
            list(range(Nr + 1))
            if r == 2
            else [0, 1, k_lo, k_hi, kr, 1500, Nr]
        )
        den_checked = []
        for k_c in cong_orders:
            FM = five_adic_meas(SM_all, r, k_c)
            FA = five_adic_meas(SA_all, r, k_c)
            assert mod_5adic_frac(FM - FA, 5 ** (2 * r + 1)) == 0
            if 2 * k_c <= Nr + 1:
                den_checked.append(k_c)
                RM = accel_shadow(SM_all, Nr, k_c)
                RA = accel_shadow(SA_all, Nr, k_c)
                assert RM.denominator % (5 ** (2 * r + k_c)) == 0
                assert RA.denominator % (5 ** (2 * r + k_c)) == 0
                D_M = RM.denominator // (5 ** (2 * r + k_c))
                D_A = RA.denominator // (5 ** (2 * r + k_c))
                assert math.gcd(D_M, 10) == 1 and ((3**k_c) * U_Nr) % D_M == 0
                assert math.gcd(D_A, 10) == 1 and ((3**k_c) * U_Nr) % D_A == 0

        RM_kr = accel_shadow(SM_all, Nr, kr)
        Jr = J_targets[r]
        assert abs(RM_kr - Jr) <= Fraction(1, 2 * B_blocks[r])
        max_shadow_disp = (16 ** (Lr - 1)) * abs(RM_kr - Jr)
        assert max_shadow_disp < Fraction(1, 4640) and max_shadow_disp < Fraction(1, 2 * Hr)
        tail_pi_bound = (16 ** (Lr - 1)) * (Fraction(4, 15) ** (kr + 1))
        future_eta_bound = (16 ** (Lr - 1)) * Fraction(32, 3 * (16 ** (4 * Nr)))
        tot_real_disp = max_shadow_disp + tail_pi_bound + future_eta_bound
        exp_thresh = Fraction(1, 10**6) if r == 2 else Fraction(1, 10**92)
        assert tot_real_disp < exp_thresh < Fraction(1, 64) < Fraction(1, 16)

        for i in range(Lr):
            sh_val = (16**i) * RM_kr
            sh_fr = sh_val - (sh_val.numerator // sh_val.denominator)
            assert not (Fraction(1, 16) < sh_fr < Fraction(15, 16))
        coll = rat_hex_near_collision_count(RM_kr, Lr, Hr)
        assert coll == Lr * (Lr - 1) // 2
        Yr_prime = RM_kr - Fraction(a_dir, qr)
        for i in range(Lr):
            val = (16**i) * (Yr_prime + Fraction(a_dir, qr))
            fr = val - (val.numerator // val.denominator)
            assert not (Fraction(1, 4) < fr < Fraction(3, 4))
        stp_desc = "all 48 steps 0..47" if r == 2 else f"sampled steps {step_orders}"
        cng_desc = "all 79 orders 0..78" if r == 2 else f"sampled orders {cong_orders}"
        den_desc = "all 40 orders 0..39" if r == 2 else f"sampled orders {den_checked}"
        thr_desc = "10^-6" if r == 2 else "10^-92"
        print(
            f"[PASS 3] r={r} (N={Nr}, L={Lr}, H={Hr}, block=[{Lr},{2*Lr}]): single global M satisfies "
            f"a_{r}={a_dir}, B_{Lr}|U_{2*Lr}|U_{Nr}, exact Pochhammer on {stp_desc}, F_k mod 5^{2*r+1} "
            f"on {cng_desc}, D'|3^k U_{Nr} on {den_desc}, max_{{i<{Lr}}} |16^(N+i)theta'-16^i J| < "
            f"{thr_desc} < 1/16, near_collisions={coll}=C({Lr},2)."
        )

    print("ALL CYCLE 8 EXACT RATIONAL CHECKS (v3) PASSED.")


if __name__ == "__main__":
    main()
```

### 5.2 Frozen execution receipt (`/tmp/pi-m4-cycle8-crossanchor-20261226/receipt_v3.txt`, SHA-256 `3e4986f9e5e88971beb49deab7955ae93873238be973583df7da744d5c14c246`)

```text
=== Cycle 8 Exact Rational Checker v3: Shift/Order Tautology & Global Block-Steering Model ===
[PASS 1] Shift/order tautology R_S(N+1,k) - 16 R_S(N,k) == 15*(R_S(N+1,k+1) - R_S(N+1,k)) (0<=N<=25, 0<=k<=N+2), 1D kernel & order-(N//2) telescoping (1<=N<=20), solvePrefixLcm=[7,5,4] & <=1/H regression verified.
[PASS 2] Partial-fraction AP identity (0<=L<=40), PNT-free bound 2*B_L > 16^L (0<=L<=40) & B_L > max(145, 8*L)*16^L, and Fourier majorant < 7/(4350*L) verified: B_15=95b, B_390=2637b.
[PASS 3] r=2 (N=78, L=15, H=1, block=[15,30]): single global M satisfies a_2=409, B_15|U_30|U_78, exact Pochhammer on all 48 steps 0..47, F_k mod 5^5 on all 79 orders 0..78, D'|3^k U_78 on all 40 orders 0..39, max_{i<15} |16^(N+i)theta'-16^i J| < 10^-6 < 1/16, near_collisions=105=C(15,2).
[PASS 3] r=3 (N=1953, L=390, H=256, block=[390,780]): single global M satisfies a_3=14159, B_390|U_780|U_1953, exact Pochhammer on sampled steps [0, 1, 850, 875, 975, 976, 1172], F_k mod 5^7 on sampled orders [0, 1, 850, 875, 976, 1500, 1953], D'|3^k U_1953 on sampled orders [0, 1, 850, 875, 976], max_{i<390} |16^(N+i)theta'-16^i J| < 10^-92 < 1/16, near_collisions=75855=C(390,2).
ALL CYCLE 8 EXACT RATIONAL CHECKS (v3) PASSED.
```
