# Weighted $5^{2s}$-decimation closed forms, two-order $5$-adic height rigidity on $\operatorname{span}\{4C, A - 4C\}$, and linear-precision growing-height obstructions

**Status:** Research Cycle 7 (`2026-12-25` / `2026-12-26 UTC`, branch `m4/bbp-5adic` from baseline
`ce37b5a`). The four `@[expose]` definitions and seventeen public theorems (with one private
definition and forty-one private lemmas) in
[`TwoOrderHeightRigidity.lean`](../PiDisjunctivity/BBP/TwoOrderHeightRigidity.lean) (`2,820` LOC)
are kernel-checked (`0` `sorry`, `0` custom axioms, zero `WeylDifferencing` modules in its
`15`-module transitive project import closure, exported through
[`PiDisjunctivity.lean`](../PiDisjunctivity.lean) and audited in [`Test.lean`](../Test.lean)
across `395` repo-wide `#print axioms` checks, alongside discharging Cycle 6 deferred audit item
`I8` at its exact rounded integer bound `≤ 1982`). Recursive traversal over `import` /
`public import` of `PiDisjunctivity.*` rooted at `PiDisjunctivity.BBP.TwoOrderHeightRigidity`
yields the exact `15`-module project closure `{AcceleratedFiveAdicShadow,
CollisionVisitationBridge, ExceptionalDirectionLift, FiveAdicNonCancellation, Orbit,
RationalPrefix, Series, Tail, TwoOrderHeightRigidity, WallCAvoidingModels}` under
`PiDisjunctivity.BBP` plus `{Definitions, Digits, RationalHexOrbit, ShiftedGrid,
Stoneham.Normality}` under `PiDisjunctivity` (`0` `WeylDifferencing` modules).
Eighth-root-of-unity Fourier weights in $\mathbb{Q}(i, \sqrt{2})$, $s = 1$ rational
alternating-series bracket overlaps on both $A$ and $4C$, two-endpoint finite-boundary tightness
ratios and complementary scale brackets across $1 \le s \le r \le 3$, column-scaled modulo-$5$
measurement matrices, $H \le 12$ exhaustive uniqueness (`23,409` pairs) plus the $H = 13$
sharpness witness $(1, -12/13)$ at $r = 2, 3$, $A_*$ modulo-$5$ rejection, and $r = 2, 3$
growing-twist numerical bounds, common prime-to-$5$ prefix denominator envelopes $U_{N_r}$,
and bounded nonzero difference-preserving rational translations $R_{N_r, k}^{(A)} + 5 t_r / U_{N_r}$
($5 \le 5 t_r / U_{N_r} < 10$) are verified in exact rational arithmetic (full order/step sweep at
$r = 2$, full prefix sweep + sampled orders/steps at $r = 3$) by
`/tmp/pi-m4-cycle7-rigidity-20261225/checker_v5.py` (SHA-256 `8cb3e1ed58686346ed54232c0efe92f376e9f7be4e801b0df3a255f07faab948`, receipt
`/tmp/pi-m4-cycle7-rigidity-20261225/receipt_v5.txt` SHA-256 `f0d1682dc6bcc4d9d6bb858d33e9724dbbc7c576f5a7d4cd0bae4174eadfdf33`; independently reviewed in [m4-continuation-review.md](agy-reports/m4-continuation-review.md#independent-astra-changed-file-acceptance-review--cycle-7)).

**Scope boundary (`V` and M4 remain open):** Completing and suspending the Priority 2 weighted
$(A, 4C)$ $5^{2s}$-decimation pilot and establishing Priority 3's two-order $5$-adic determinant
and conditional bounded-height coefficient uniqueness on
$\operatorname{span}_{\mathbb{Q}}\{4C, A - 4C\}$ do **not** exclude persistent cofinal
membership of `bbpPrimaryDir r` in the $O_I(1)$ exceptional list of
$Y_r = R_{N_r, k_r} - a_r / 5^{2r}$ or control the integer/fractional parts of the real shadow
$R_{N_r, k_r}$. `V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain open.

---

## 1. Priority 2 Pilot: Weighted $(A, 4C)$ $5^{2s}$-Decimation Integrals, Actual-BBP Finite-Cutoff Bounds, and Suspension Gate

### 1.1 Exact eighth-root-of-unity Fourier weights and kernel-checked two-kernel integral split

Cycle 6 ([`m4-exceptional-direction-lifts.md`](m4-exceptional-direction-lifts.md) §4.2) showed that
under $d \mapsto 25 d$ decimation at $t = 2^{-1/2}$ and $\omega = e^{i\pi/4}$, the decimated
logarithmic factor $1 - \omega t^{25} = \frac{8191 - i}{8192}$ has cleared-numerator
$\mathbb{Q}(i)/\mathbb{Q}$ norm $8191^2 + 1 = 2 \cdot 101 \cdot 332,141$ divisible by
$\mathfrak{p}_{101} = (101, i - 10)$ whereas all eight undecimated cleared numerators
$2 - \omega^j \sqrt{2}$ have $\mathbb{Q}(i, \sqrt{2})/\mathbb{Q}$ norms in $\{4, 36, 100\}$
(supported on $\{2, 3, 5\}$), yet at $j = 1$ ($\rho_1 = (\omega t)^{-1} = 1 - i$) both $A$ and
$4C$ have $\mathfrak{p}_{101}$-unit weights.

Evaluating the full eighth-root-of-unity Fourier weights
$W_j(M) := \sum_{\ell=1}^7 c_\ell^{(M)} (\sqrt{2}\,\omega^{-j})^\ell \in \mathbb{Q}(i, \sqrt{2})$
across all $j \in \{0, \dots, 7\}$ on actual BBP $A$, Gate-1 Null BBP $4C$, and Mirror BBP
$A - 4C$ (`checker_v5.py` Pass 1) yields $W_2 = W_3 = W_5 = W_6 = 0$ identically on all three
models and:

| Channel $j$ | $\rho_j = \sqrt{2}\,\omega^{-j}$ | $W_j(A)$ | $W_j(4C)$ | $W_j(A - 4C)$ |
| ---: | --- | ---: | ---: | ---: |
| `0` | $\sqrt{2}$ | `-16` | `-32` | `16` |
| `1` | `1 - i` | `16 - 16i` | `32` | `-16 - 16i` |
| `2, 3, 5, 6` | $\mp i\sqrt{2}, -1 \mp i$ | `0` | `0` | `0` |
| `4` | $-\sqrt{2}$ | `-16` | `-32` | `16` |
| `7` | `1 + i` | `16 + 16i` | `32` | `-16 + 16i` |

In real variables $y = \sqrt{2}\,z \in [0, 1]$ (avoiding complex logarithm branch choices),
[`TwoOrderHeightRigidity.lean`](../PiDisjunctivity/BBP/TwoOrderHeightRigidity.lean) proves the
two-kernel integral decomposition for every $y \in [0, 1]$:

1. **Null-BBP pure rational logarithm (`integral_sixteen_mul_nullBBPKernel_Icc`):**
   $$\int_0^y 16\,\mathrm{nullBBPKernel}(z)\,dz = 4\log\frac{2 - y^2}{y^2 - 2y + 2},$$
   which carries **zero** `arctan` component and vanishes identically at $y = 1$
   ($\frac{2 - 1}{1 - 2 + 2} = 1$).
2. **Actual-BBP logarithmic + arctangent decomposition
   (`integral_bbpKernel_eq_half_nullBBPKernel_add_arctan`):**
   $$\int_0^y \frac{4 - 2z^3 - z^4 - z^5}{1 - z^8 / 16}\,dz = \frac{1}{2}\int_0^y 16\,\mathrm{nullBBPKernel}(z)\,dz + 4\arctan\frac{y}{2 - y} = 2\log\frac{2 - y^2}{y^2 - 2y + 2} + 4\arctan\frac{y}{2 - y}.$$

At the $5^{2s}$-decimated evaluation point $y_s = \sqrt{2}\,t^{5^{2s}} = 16^{-N_s}$ where
$q_s = 5^{2s} = 8 N_s + 1$ ($s \ge 1$), we have $\frac{y_s}{2 - y_s} = \frac{1}{2 \cdot 16^{N_s} - 1}$.
For $s = 1$ ($q_1 = 25, N_1 = 3, y_1 = 1 / 4096$), this separates $4C$'s pure rational logarithm
$\frac{4}{25}\log\frac{33,554,431}{33,546,241}$ ($33,546,241 = 101 \cdot 332,141$) from
actual BBP's $\frac{2}{25}\log\frac{33,554,431}{33,546,241} + \frac{4}{25}\arctan\frac{1}{8191}$
(`checker_v5.py` Pass 1 verifies exact rational alternating-series bracket overlap to width
$< 10^{-60}$ on **both** $A$ and $4C$).

### 1.2 Kernel-checked actual-BBP finite-cutoff upper bounds and paper two-sided complementary scale

To connect the infinite decimated integrals to Cycle 6's actual-BBP denominator-cutoff prefix
$T_r = \mathrm{bbpCutoffPrefixRat}(r)$ ($d \le q_r = 5^{2r}, N_r = (q_r - 1)/8$), define
`bbpDecimatedCutoffRat r s` ($T_{r, s}$) as the sub-sum of actual BBP's four-subterm cutoff $T_r$
over denominators $d \le 5^{2r}$ divisible by $5^{2s}$ (no separate finite-$4C$ cutoff
declaration is formalized in Lean; $4C$'s finite decimated cutoff at $s = 1$ is checked in
`checker_v5.py` Pass 1). Using the exact anchor composition (`bbpAnchor5_comp`, $0 \le s \le r$)
$$N_r = 5^{2s} N_{r - s} + N_s,$$
[`TwoOrderHeightRigidity.lean`](../PiDisjunctivity/BBP/TwoOrderHeightRigidity.lean) kernel-checks
upper bounds for actual BBP ($A$):
- `bbpDecimatedCutoffRat_zero`: $T_{r, 0} = T_r$ for all $r \in \mathbb{N}$;
- `bbpDecimatedCutoffRat_self`: $T_{r, r} = 4 / 5^{2r}$ for all $r \in \mathbb{N}$;
- `abs_bbpDecimatedCutoff_sub_integral_le` (**inherited $5^{2s} \mid d$ cutoff upper bound on
  $A$**): for all $1 \le s \le r$,
  $$\left|T_{r, s} - \frac{16^{N_r}}{5^{2s}}\int_0^{16^{-N_s}} \frac{4 - 2z^3 - z^4 - z^5}{1 - z^8 / 16}\,dz\right| \le \frac{8}{5^{2r}} \cdot 16^{-3 N_s};$$
- `abs_bbpComplementaryCutoff_sub_pi_sub_integral_le` (**complementary $5^{2s} \nmid d$ cutoff
  upper bound on $A$**): combining `pow_mul_pi_eq_bbpPartialSum_add_bbpTail`, `abs_bbpTail_le`, and
  `bbpPartialSumRat_sub_bbpCutoffPrefixRat` with `abs_bbpDecimatedCutoff_sub_integral_le`, for all
  $1 \le s \le r$,
  $$\left|(T_r - T_{r, s}) - \left(16^{N_r}\pi - \frac{16^{N_r}}{5^{2s}}\int_0^{16^{-N_s}} \frac{4 - 2z^3 - z^4 - z^5}{1 - z^8 / 16}\,dz\right)\right| \le \frac{68 / 15}{5^{2r}} + \frac{8}{5^{2r}} \cdot 16^{-3 N_s}.$$

**Paper lower-bound complement ($\Theta(5^{-2r})$ complementary boundary scale):** For every
$1 \le s \le r$ (so $5^{2r} \ge 25$ and $N_s \ge 3$), writing
$E_{\mathrm{comp}}(r, s) := (T_r - T_{r, s}) - 16^{N_r}\bigl(\pi - 5^{-2s}\int_0^{16^{-N_s}} K_A\bigr) = (T_r - 16^{N_r}\pi) - \bigl(T_{r, s} - \frac{16^{N_r}}{5^{2s}}\int_0^{16^{-N_s}} K_A\bigr)$,
the checked identity `bbpPartialSumRat_sub_bbpCutoffPrefixRat` gives
$-(S_{N_r} - T_r) = \frac{2}{5^{2r} + 3} + \frac{1}{5^{2r} + 4} + \frac{1}{5^{2r} + 5} \ge \frac{4}{5^{2r} + 5} \ge \frac{10 / 3}{5^{2r}}$
(since $5^{2r} + 5 \le \frac{6}{5} 5^{2r}$ for $r \ge 1$), while `abs_bbpTail_le` gives
$|\mathrm{bbpTail}(N_r)| \le \frac{8 / 15}{5^{2r}}$ and
`abs_bbpDecimatedCutoff_sub_integral_le` gives
$\bigl|T_{r, s} - \frac{16^{N_r}}{5^{2s}}\int_0^{16^{-N_s}} K_A\bigr| \le \frac{8}{4096 \cdot 5^{2r}}$.
Thus, on paper, $E_{\mathrm{comp}}(r, s)$ has genuine two-sided scale $\Theta(5^{-2r})$:
$$\frac{2.79}{5^{2r}} < \left(\frac{10}{3} - \frac{8}{15} - \frac{8}{4096}\right)\frac{1}{5^{2r}} \le E_{\mathrm{comp}}(r, s) \le \left(\frac{68}{15} + \frac{8}{4096}\right)\frac{1}{5^{2r}} < \frac{4.54}{5^{2r}}.$$
`checker_v5.py` Pass 2 certifies across all $1 \le s \le r \le 3$ both this complementary bracket
and **both endpoints** of the negative inherited error $B_{r, s} := \frac{16^{N_r}}{5^{2s}}\int_0^{16^{-N_s}} K_A - T_{r, s} < 0$:
$\frac{1}{20} < \frac{|B_{r, s}|_{\min}}{(8 / 5^{2r}) 16^{-3 N_s}} \le \frac{|B_{r, s}|_{\max}}{(8 / 5^{2r}) 16^{-3 N_s}} < \frac{1}{3}$.

### 1.3 Priority 2 suspension verdict (Carbon + independent Astra convergence)

Both Carbon's pre-recorded provisional assessment (`cycle7_carbon_provisional.md`, SHA-256
`66733c1b6603a8a0004b285172c2e74748eaaccc73c2700b929601196e4eb4a7`) and Astra's independent
exploration (`01a2ae8d-e06b-7ac1-95fc-d59c7dca2639`, `/tmp/pi-m4-cycle7-explore-20261225/explore_response.md`)
converged on **suspending the 5-model logarithmic valuation matrix and transcendence formalization**
under the Cycle 6 Strategy Review investment gate ([`proof-plan.md#current-m4-priorities`](proof-plan.md#current-m4-priorities)):

1. **Exact logarithmic cancellation upon recombination (paper consequence of the two-kernel split):**
   Subtracting $\frac{1}{2}$ of $4C$'s decimation identity removes the
   $\log\frac{2 - y_s^2}{y_s^2 - 2y_s + 2}$ term identically, leaving
   $\pi = \frac{4}{5^{2s}}\arctan\frac{1}{2 \cdot 16^{N_s} - 1} + \left(\pi - \frac{4}{5^{2s}}\arctan\frac{1}{2 \cdot 16^{N_s} - 1}\right)$,
   where the complementary value already contains the unknown real phase of $16^{N_r}\pi$.
2. **Complementary boundary uncertainty vs. window shift $16^{L_r}$:** Even though the inherited
   cutoff error decays **exponentially in $N_s$** (and **super-exponentially in $s$**, since
   $N_s = (5^{2s} - 1)/8$), the complementary boundary correction $E_{\mathrm{comp}}(r, s)$ has
   two-sided scale $\Theta(5^{-2r})$ (§1.2), and propagating a $5^{-2r}$-scale boundary shift
   across $L_r = \lfloor N_r / 5 \rfloor$ hexadecimal steps scales as
   $16^{L_r} / 5^{2r} \to \infty$.
3. **Non-separation against $\widetilde{R}_B$ and informal Baker–Matveev feasibility gap:**
   Although the chiral weight difference $W_1 - W_7$ vanishes on $4C$ ($32 - 32 = 0$) and equals
   $-32 i \neq 0$ on $A$, the $7$-pole power-of-three twist $\widetilde{R}_B = 4C + 3^{-B}(A - 4C)$
   has $W_1(\widetilde{R}_B) - W_7(\widetilde{R}_B) = -32 \cdot 3^{-B} i \neq 0$ (also a
   $\mathfrak{p}_{101}$-unit, with the identical $\mathbb{Q}$-span of logarithmic/arctangent
   periods) while missing $(1/4, 1/2)$ across the $r = 3$ window at $B = 200,000$. As an informal
   order-of-magnitude feasibility comparison (not invoked by any checked theorem and not needed for
   the suspension verdict above, which already follows from (1)–(2)), applying effective linear-form
   bounds such as Matveev (2000) to $n \ge 3$ algebraic logarithms in $\mathbb{Q}(i)$ at rational
   coefficient height $\asymp 16^{N_r}$ multiplies $\log H_{\mathrm{coeff}} \asymp N_r \log 16$
   by an effective constant $C(n, [\mathbb{Q}(i):\mathbb{Q}]) \gg 1$, yielding lower bounds far
   smaller than the window resolution $16^{-L_r} = \exp(-\frac{\log 16}{5} N_r + O(1))$.

---

## 2. Two-Order $5$-Adic Accelerated-Shadow Determinant and Conditional Bounded-Height Rigidity on $\operatorname{span}\{4C, A - 4C\}$

### 2.1 Window-accurate acceleration-order pair $(k_-(r), k_+(r))$

Write $C_0 := 4C$ (`nullBBPFourRat`) and $D := A - 4C$ (`mirrorBBPRat`), so $A = C_0 + D$ with
$(c_1, \dots, c_7)_D = (0, 4, 2, 2, 0, 0, -1/2)$. For $r \ge 2$, set $v := 5^{2r - 4}$
($q_r = 5^{2r} = 625 v$, $d_1 = 5^{2r - 1} = 125 v$) and define (`bbpTwoOrderLow`,
`bbpTwoOrderHigh`):
$$k_-(r) := 34 \cdot 5^{2r - 4}, \qquad k_+(r) := 35 \cdot 5^{2r - 4}.$$
At $r = 2$ ($N_2 = 78, L_2 = 15$), $(k_-, k_+) = (34, 35)$; at $r = 3$ ($N_3 = 1953, L_3 = 390$),
$(k_-, k_+) = (850, 875)$.

Because $16^{16} (4/15)^{34} < 3/5$, `bbpTwoOrder_window_bounds` proves for every $r \ge 2$:
- $2 k_-(r) \le 2 k_+(r) = 70 v \le 78 v \le N_r + 1$ (both orders lie inside Cycle 4's checked
  Borel–Laplace shadow regime `abs_shifted_pi_sub_bbpAccelShadow_le`); and
- across the full linear shift window $L_r = N_r / 5 \le 16 v$, both orders achieve exponentially
  decaying propagated shadow error:
  $$16^{L_r}\left(\frac{4}{15}\right)^{k_\pm(r) + 1} \le \frac{4}{15}\left(\frac{3}{5}\right)^{5^{2r - 4}}.$$

### 2.2 Exact determinant valuation $v_5(\Delta_r) = 1$ via column-scaled Lucas compression

For any rational prefix sequence $S : \mathbb{N} \to \mathbb{Q}$, define the normalized
$5$-adic backward-difference measurement (`fiveAdicShadowMeas`):
$$F_k(S; r) := 5^{2r} \sum_{j=0}^k (-1)^j \binom{k}{j} S(N_r - j) \in \mathbb{Q},$$
satisfying `fiveAdicShadowMeas_bbp_eq`
($F_k(S^{(A)}; r) = 5^{2r} (15/16)^k R_{N_r, k}^{(A)}$) and additive linearity
`fiveAdicShadowMeas_bbp_eq_add` ($F_k(S^{(A)}; r) = F_k(S^{(4C)}; r) + F_k(S^{(D)}; r)$).

1. **Top-valuation column $F_k(S^{(4C)}; r) \equiv 4 \pmod 5$ (unscaled matrix mod $5$ is
   $\begin{pmatrix} 4 & 0 \\ 4 & 0 \end{pmatrix}$):** For $r \ge 1$ and $k \le N_r$, the
   unique subterm denominator up to $m = N_r$ divisible by $5^{2r}$ is $8 N_r + 1 = 5^{2r}$,
   occurring only at $j = 0, m = N_r$ with coefficient $4$ in $4C$ and coefficient $0$ in $D$.
   Hence $F_k(S^{(4C)}; r) \in \mathbb{Z}_{(5)}$ with $F_k(S^{(4C)}; r) \equiv 4 \pmod 5$,
   whereas $F_k(S^{(D)}; r) \in 5\mathbb{Z}_{(5)}$ (so the **unscaled** two-order matrix
   reduces modulo $5$ to $\begin{pmatrix} 4 & 0 \\ 4 & 0 \end{pmatrix}$).
2. **Column-scaled second column $(F_k(S^{(D)}; r) / 5) \bmod 5$:** Dividing the second column
   by $5$ (equivalently scaling $D(m)$ by $d_1 = 5^{2r - 1}$ for $r \ge 2$, $d_1 \equiv 5 \pmod 8$),
   the only subterms with $m \le N_r$ whose cleared denominator is divisible by $d_1$ are:
   - $8 m_2 + 2 = 2 d_1$ (residue $2 \in \mathbb{Z}/5\mathbb{Z}$), with backward horizon
     $N_r - m_2 \ge 35 v \ge k_\pm(r)$, so its complete alternating binomial sum
     $\sum_{j=0}^{k_\pm} (-1)^j \binom{k_\pm}{j} = 0$ vanishes identically;
   - $2(8 m_3 + 7) = 6 d_1$ (residue $-6^{-1} \equiv 4 \pmod 5$), with backward horizon
     $J_3 = N_r - m_3 = (2 d_1 + 6)/8$; and
   - $8 m_4 + 4 = 4 d_1$ (residue $2^{-1} \equiv 3 \pmod 5$), with backward horizon
     $J_4 = N_r - m_4 = (d_1 + 3)/8$.
   Since $16 \equiv 1 \pmod 5$ and $k = c v$ ($c \in \{34, 35\}, v = 5^{2r - 4}$), Lucas's
   theorem (`Choose.choose_modEq_choose_mul_prod_range_choose`) compresses
   $\sum_{j=0}^J (-1)^j \binom{c v}{j} \equiv \sum_{t=0}^{\lfloor J / v \rfloor} (-1)^t \binom{c}{t} = (-1)^{\lfloor J / v \rfloor} \binom{c - 1}{\lfloor J / v \rfloor} \pmod 5$.
   Evaluating $(\lfloor J_3 / v \rfloor, \lfloor J_4 / v \rfloor) = (32, 16)$ at $r = 2$ and
   $(31, 15)$ for **every** $r \ge 3$ gives the exact **column-scaled** modulo-$5$ rows
   $\bigl(F_k(S^{(4C)}; r) \bmod 5,\; (F_k(S^{(D)}; r)/5) \bmod 5\bigr)$:
   - $r = 2$: $[(4, 2),\; (4, 4)]$, so $\Delta_2 / 5 \equiv 4 \cdot 4 - 4 \cdot 2 = 8 \equiv 3 \not\equiv 0 \pmod 5$;
   - $r \ge 3$: $[(4, 3),\; (4, 4)]$, so $\Delta_r / 5 \equiv 4 \cdot 4 - 4 \cdot 3 = 4 \not\equiv 0 \pmod 5$.

   Thus $\Delta_r / 5 \in \mathbb{Z}_{(5)}^\times$ is a **$5$-adic unit** (while $\Delta_r$
   itself has exact valuation $v_5(\Delta_r) = 1$: invertible over $\mathbb{Q}_5$, not a unit in
   $\mathbb{Z}_{(5)}$, accounting for the 1-digit precision loss on $w - 1$). By contrast, on
   telescoping $A_*(m) = 16/(8m + 1) - 1/(8m + 9)$, `checker_v5.py` Pass 3 verifies
   $F_{k_+(r)}(S^*; r) \equiv 0 \not\equiv 4 \pmod 5$ at $r = 2, 3$, rejecting $A_*$ already
   modulo $5$.

[`TwoOrderHeightRigidity.lean`](../PiDisjunctivity/BBP/TwoOrderHeightRigidity.lean) kernel-checks:
- `not_five_dvd_twoOrderDet_div_five`: for every $r \ge 2$, the unscaled two-order determinant
  $$\Delta_r := F_{k_-(r)}(S^{(4C)}; r)\,F_{k_+(r)}(S^{(D)}; r) - F_{k_+(r)}(S^{(4C)}; r)\,F_{k_-(r)}(S^{(D)}; r)$$
  satisfies $5 \nmid \operatorname{den}(\Delta_r)$, $5 \mid \operatorname{num}(\Delta_r)$,
  and $25 \nmid \operatorname{num}(\Delta_r)$ (exact valuation $v_5(\Delta_r) = 1$).
- `twoOrder_coeff_congruence_of_meas_congruence`: for every $r \ge 2$, $s \ge 1$, and $5$-integral
  $u, w \in \mathbb{Q}$ ($5 \nmid \operatorname{den}(u)$, $5 \nmid \operatorname{den}(w)$),
  if $u S^{(4C)} + w S^{(D)}$ matches the normalized measurements $F_k(S^{(A)}; r)$ modulo
  $5^s$ at **both** $k = k_-(r)$ and $k = k_+(r)$, then $5^s \mid \operatorname{num}(u - 1)$ and
  $5^{s - 1} \mid \operatorname{num}(w - 1)$.
- `twoOrder_eq_bbp_of_height_lt`: under **all three conditions** — (i) $5$-integrality
  $5 \nmid \operatorname{den}(u), \operatorname{den}(w)$, (ii) matching $F_k(S^{(A)}; r)$
  modulo $5^s$ at both $k_-(r)$ and $k_+(r)$ ($r \ge 2, s \ge 1$), and (iii) reduced numerator and
  denominator heights $|\operatorname{num}(u)|, \operatorname{den}(u), |\operatorname{num}(w)|, \operatorname{den}(w) \le H$
  with strict threshold $2 H < 5^{s - 1}$ — **$u = 1$ and $w = 1$ identically**.
  `checker_v5.py` Pass 3 exhaustively confirms across all $153^2 = 23,409$ reduced $5$-integral
  rational pairs of height $H \le 12$ at precision $s = 3$ ($r = 2, 3$) that $(1, 1)$ is the
  unique match, and certifies **sharpness at adjacent height $H = 13$** ($2 H = 26 > 25 = 5^{s - 1}$)
  via $(u, w) = (1, -12/13)$ ($w - 1 = -25/13$, matching both $F_{k_-}(A)$ and $F_{k_+}(A)$
  modulo $125$). Similarly, at precision $s = 2r + 1$ ($2 H < 5^{2r}$), the pair
  $u = 1, w = \frac{1 - 5^{2r}}{1 + 5^{2r}}$ has reduced height $\frac{5^{2r} + 1}{2} = 4 N_r + 1$
  (linear in $N_r$, exponential in $r$, right above $2 H < 5^{2r}$) and satisfies
  $v_5(w - 1) = 2r$, matching $F_k(S^{(A)}; r)$ modulo $5^{2r + 1}$ at every order $k$.

---

## 3. Linear-Precision Growing-Height Twist Obstruction and Archimedean Pochhammer Step-$0$ Sign Separation

To test whether two-order (or arbitrary multi-order) **normalized** $5$-adic shadow congruences at
precision growing linearly with $r$ ($s = 2r + 1$) can force window visitation without controlling
non-$5$-adic coefficient height or Archimedean signs, set $B_r := 4 \cdot 5^{2r - 1}$ ($r \ge 1$)
and consider the scale-$r$ twist $\widetilde{R}_{B_r} = 4C + 3^{-B_r}(A - 4C)$:

1. **All-order modulo-$5^{2r + 1}$ normalized-measurement indistinguishability
   (`growingTwist_shadowMeas_congruence`):**
   By $5$-adic lifting-the-exponent, $5^{2r} \mid (3^{4 \cdot 5^{2r - 1}} - 1)$, and because
   $5 \mid \operatorname{num}(F_k(S^{(D)}; r))$ for every $k \in \mathbb{N}$, the
   **normalized measurement** difference
   $$F_k\bigl(S^{(4C)} + 3^{-B_r} S^{(D)}; r\bigr) - F_k\bigl(S^{(A)}; r\bigr) = (3^{-B_r} - 1)\,F_k(S^{(D)}; r)$$
   is $5$-integral with numerator divisible by $5^{2r + 1}$ for **every** $r \ge 1$ and **every**
   order $k \in \mathbb{N}$ (simultaneously covering $k = 0$, $k_-(r)$, $k_+(r)$, and
   $k_r = N_r / 2$; note that unnormalizing from $F_k = 5^{2r}(15/16)^k R_{N_r, k}$ to the
   unscaled rational shadow $R_{N_r, k}$ divides by $5^{2r}$ and multiplies by $(16/15)^k$,
   shifting $5$-adic precision by $2r + k$ digits).
   *Separate paper derivation of cutoff primary-direction agreement:* Because $F_0$ uses $S_{N_r}$
   whereas `bbpPrimaryDir r` uses the $d \le 5^{2r}$ cutoff $T_r$ (with $v_5(S_{N_r} - T_r) = -1$),
   cutoff direction agreement is checked separately from `growingTwist_shadowMeas_congruence`:
   in $T_r^{(\mathrm{mir})} := \sum_{m < N_r} 16^{N_r - m} D(m)$, every subterm denominator
   is of the form $8m + \ell < 5^{2r}$ (or $2(8m + 7)$ with $8m + 7 < 5^{2r}$), so
   $5^{2r} T_r^{(\mathrm{mir})} \in \mathbb{Z}_{(5)}$, and $5^{2r} \mid (3^{B_r} - 1)$
   implies $5^{2r}(T_r^{(\widetilde{R}_{B_r})} - T_r^{(A)}) = (3^{-B_r} - 1) \cdot 5^{2r} T_r^{(\mathrm{mir})} \in 5^{2r}\mathbb{Z}_{(5)}$,
   giving $a_r^{(\widetilde{R}_{B_r})} = a_r^{(A)}$ for all $r \ge 1$ (confirmed at
   $r = 2, 3$ in `checker_v5.py` Pass 4a).
2. **Simultaneous Archimedean window collapse (`growingTwist_accelShadow_window_lt_quarter` and
   `growingTwist_window_not_mem_Ioo_quarter_threeQuarters`):**
   Despite matching actual BBP's normalized measurements $F_k$ modulo $5^{2r + 1}$ at every order
   $k$, for every $r \ge 2$ and every shift $0 \le i < L_r = \lfloor N_r / 5 \rfloor$, the
   half-order accelerated shadow $R_{N_r, k_r}^{(\widetilde{R}_{B_r})}$ satisfies
   $$\left|16^i R_{N_r, k_r}^{(\widetilde{R}_{B_r})}\right| < \frac{1}{8} + \frac{1}{8} = \frac{1}{4}, \qquad \operatorname{fract}\!\left(16^i R_{N_r, k_r}^{(\widetilde{R}_{B_r})}\right) \notin \left(\frac{1}{4}, \frac{3}{4}\right)$$
   (using $16^{N_r + i} / 3^{B_r} \le (16 / 81)^{125 \cdot 5^{2r - 4}} \le (16 / 81)^3$).
   Note the exact quantifier scope: $\widetilde{R}_{B_r}$ varies with $r$ (growing $3$-adic
   coefficient denominator $3^{4 \cdot 5^{2r - 1}}$), refuting **single-anchor** normalized
   $5$-adic congruence criteria up to precision $5^{2r + 1}$ that omit height/cofactor or
   Archimedean positivity hypotheses. By contrast, any fixed nontrivial twist with **fixed $B > 0$**
   ($B = 0$ is actual BBP $A$ itself) has fixed coefficient height $3^B$ and is eventually separated
   from $A$ by `twoOrder_eq_bbp_of_height_lt` once $2 \cdot 3^B < 5^{2r}$ ($s = 2r + 1$).
3. **Archimedean Pochhammer step-$0$ sign separation for $N \ge 1$
   (`nullBBPAccelShadowRat_step_zero_neg`):**
   For every **$N \ge 1$** (the domain $k = 0 < N$ of `bbpAccelShadowRat_succ_sub_eq_pochhammer`;
   at $N = 0$, Lean natural subtraction saturates $0 - 1 = 0$, giving $R_{0, 1}^{(A)} = 0$ and
   $R_{0, 1}^{(A)} - R_{0, 0}^{(A)} = -47/15 < 0$), actual BBP satisfies
   $R_{N, 1}^{(A)} - R_{N, 0}^{(A)} = A(N)/15 > 0$ (`bbpCoeffRat_pos`), whereas Gate-1 Null
   BBP satisfies
   $$R_{N, 1}^{(4C)} - R_{N, 0}^{(4C)} = \frac{4C(N)}{15} < 0 \qquad (\forall N \ge 1)$$
   (verified across $1 \le N \le 50$ for $A$ vs. $4C$ in `checker_v5.py` Pass 4b, alongside
   $R_{N_r, 1}^{(\widetilde{R}_{B_r})} - R_{N_r, 0}^{(\widetilde{R}_{B_r})} < 0$
   at $N_2 = 78, N_3 = 1953$ in Pass 4a).

### 3.1 Paper common-denominator odd-cofactor bound (`U_N`), separating constructions (`I1` & `I5`), and Cycle 8 test

1. **Paper common-denominator odd-cofactor bound $D_{N_r, k}^{(A)} \mid 3^k U_{N_r}$ (including the
   $3^k$ acceleration factor):**
   In [`AcceleratedFiveAdicShadow.lean`](../PiDisjunctivity/BBP/AcceleratedFiveAdicShadow.lean)
   (`bbpAccelShadowRat_den_decomposition5`), $\operatorname{den}(R_{N_r, k}^{(A)}) = 5^{2r + k} D_{N_r, k}^{(A)}$
   with $\gcd(D_{N_r, k}^{(A)}, 10) = 1$. To bound the common prime-to-$5$ denominator across all
   prefixes $S_0^{(A)}, \dots, S_N^{(A)}$ simultaneously (since a pointwise bound on
   $\log\operatorname{den}(S_n^{(A)})$ does not by itself bound $\operatorname{lcm}_{n \le N}\operatorname{den}(S_n^{(A)})$),
   combine the two even-denominator subterms of $A(m)$ via
   $$-\frac{2}{8m + 4} - \frac{1}{8m + 6} = -\frac{3m + 2}{(2m + 1)(4m + 3)}.$$
   Define $U_N$ to be the prime-to-$5$ part of
   $$\operatorname{lcm}_{0 \le m \le N}\bigl(8m + 1,\; 8m + 5,\; 2m + 1,\; 4m + 3\bigr).$$
   Every factor is odd, so $\gcd(U_N, 10) = 1$, and every prefix $S_n^{(A)}$ ($0 \le n \le N$)—and
   hence every integer backward difference $\nabla^k S_N^{(A)}$ ($0 \le k \le N$)—has prime-to-$5$
   reduced denominator dividing $U_N$. Multiplying by $(16 / 15)^k = \frac{16^k}{3^k \cdot 5^k}$
   yields
   $$D_{N, k}^{(A)} \;\mid\; 3^k U_N \qquad (0 \le k \le N)$$
   (`checker_v5.py` Pass 4c verifies prefix divisibility across all $79$ prefixes at $r = 2$ and all
   $1,954$ prefixes at $r = 3$, and checks $D_{N_r, k}^{(A)} \mid 3^k U_{N_r}$ across all $79$
   orders $0 \le k \le 78$ at $r = 2$ and sampled orders $k \in \{0, 850, 875, 976\}$ at $r = 3$,
   where $U_{78}$ has $663$ bits and $U_{1953}$ has $16,867$ bits). Moreover, every prime power
   $p^e \mid U_N$ satisfies $p^e \le 8N + 5$ (so $e \ge 2$ contributes at most
   $\sqrt{8N + 5}\,\log(8N + 5) = O(\sqrt{N}\log N)$), and any prime $p \equiv 3 \pmod 4$ dividing
   $U_N$ either divides some $2m + 1 \le 2N + 1$ or $4m + 3 \le 4N + 3$, or divides
   $8m + \ell \equiv 1 \pmod 4$ ($\ell \in \{1, 5\}$), in which case the complementary factor
   $(8m + \ell)/p \equiv 3 \pmod 4$ is at least $3$ and forces $p \le (8N + 5)/3 < 4N + 3$.
   Conversely (`I7`), every prime $p \le 8N + 5$ with $p \equiv 1 \pmod 4$ ($p \ne 5$) equals
   $8m + 1$ or $8m + 5$ for some $0 \le m \le N$ and every prime $p \le 4N + 3$ with
   $p \equiv 3 \pmod 4$ equals $4m + 3$ for some $0 \le m \le N$, so both divide $U_N$. By the
   prime number theorem in arithmetic progressions modulo $4$,
   $$\vartheta(8N + 5; 4, 1) + \vartheta(4N + 3; 4, 3) - \log 5 \le \log U_N \le \vartheta(8N + 5; 4, 1) + \vartheta(4N + 3; 4, 3) + O(\sqrt{N}\log N),$$
   establishing $\log U_N = 6N + o(N)$, and therefore, uniformly for $2k \le N_r + 1$,
   $$\log D_{N_r, k}^{(A)} \le k\log 3 + \log U_{N_r} \le \left(6 + \frac{\log 3}{2}\right) N_r + o(N_r) < 6.55 N_r + o(N_r).$$
   (On the growing twist $\widetilde{R}_{B_r}$, `checker_v5.py` Pass 4a certifies
   $v_3(\operatorname{den}(R_{N_r, k_r}^{(\widetilde{R}_{B_r})})) = B_r + v_3(\operatorname{den}(R_{N_r, k_r}^{(A)})) \in \{543, 13479\}$
   at $r = 2, 3$; general-$r$ non-cancellation of $3^{B_r}$ against
   $\operatorname{num}(R_{N_r, k_r}^{(\mathrm{mir})})$ is not claimed unconditionally.)
2. **Paper separating constructions retiring aggregate constraints (`I1`) and single-anchor
   order-difference-only Pochhammer constraints (`I5`):**
   - *Aggregate cofactor-height + cross-order smallness + alternating step signs (`I1`):*
     Fix $D := 3^{3 N_r}$, choose any positive integer $J \equiv 0 \pmod 5$, and for each
     $0 \le k \le N_r$ pick $p_k \in (-5^{2r + 1}, 5^{2r + 1})$ of sign $(-1)^{k + 1}$ with
     $p_k \equiv D (16 / 3)^k F_k(S^{(A)}; r) \pmod{5^{2r + 1}}$. Then
     $X_k := J + \frac{p_k}{5^{2r + k} D}$ satisfies $|X_k - J| < 5 / 3^{3 N_r}$, exact $5$-exponent
     $2r + k$, odd cofactor dividing $3^{3 N_r}$ ($\log D < 3.3 N_r$), all-order `mod 5^{2r+1}`
     normalized congruence, exponentially small step differences, and alternating step signs
     (including positive step $0$), yet misses $(1/4, 3/4)$ across $0 \le i < L_r$.
   - *Pochhammer-step-preserving bounded nonzero rational translation (`I5` / `D12`):*
     Even stronger, fix $r \ge 2$ ($N = N_r, L = L_r$) and let
     $m_r := \lfloor U_N R_{N, k_r}^{(A)} + 1/2 \rfloor$, so
     $|R_{N, k_r}^{(A)} - m_r / U_N| \le 1 / (2 U_N)$. Since $\gcd(5, U_N) = 1$, choose the
     **unique** integer representative $t_r$ in
     $$U_N \le t_r < 2 U_N, \qquad 5 t_r \equiv -m_r \pmod{U_N}$$
     (writing $5 t_r + m_r = J_r U_N$ with $J_r \in \mathbb{Z}$), so that
     $$5 \le \delta_r := \frac{5 t_r}{U_N} < 10, \qquad X_k := R_{N, k}^{(A)} + \delta_r \quad (0 \le k \le N).$$
     Because $\delta_r$ is independent of $k$, on paper $X_k$ preserves **every** order difference
     $X_{k+1} - X_k = R_{N, k+1}^{(A)} - R_{N, k}^{(A)}$ ($0 \le k < N$, and hence upstream
     `bbpAccelShadowRat_succ_sub_eq_pochhammer`), every normalized congruence
     $5^{2r}(15/16)^k X_k \equiv F_k(S^{(A)}; r) \pmod{5^{2r + 1}}$, exact $5$-exponent $2r + k$,
     and exact cofactor divisibility $D'_{N, k} \mid 3^k U_N$, while $|X_{k_r} - J_r| \le 1 / (2 U_N)$.
     Whenever $U_N > 2 \cdot 16^{L_r - 1}$ (verified at $r = 2, 3$ in `checker_v5.py` Pass 4c—covering
     all $79$ orders and all $78$ translated-step equalities at $r = 2$, and sampled orders
     $\{0, 850, 875, 976\}$ and steps $\{0, 975\}$ at $r = 3$—and holding for all sufficiently
     large $r$ since $\log U_N = 6 N_r + o(N_r)$ vs.
     $\log(2 \cdot 16^{L_r - 1}) \le \frac{4\log 2}{5} N_r < 0.56 N_r$),
     $|16^i (X_{k_r} - J_r)| < 1/4$ forces $\operatorname{fract}(16^i X_{k_r}) \notin [1/4, 3/4]$
     across $0 \le i < L_r$. Moreover, $5 \le \delta_r < 10$ **unconditionally violates** both the
     initial unaccelerated prefix ($X_0 = S_{N_r}^{(A)} + \delta_r \ne S_{N_r}^{(A)}$) and any
     common cross-anchor BBP recurrence $S'_{n+1} = 16 S'_n + A(n+1)$ across successive anchors
     (which would force $\delta_{r+1} = 16^{N_{r+1} - N_r} \delta_r \ge 16^3 \cdot 5 = 20,480 > 10$).
3. **Narrowed Cycle 8 paper test and three distinguished outcomes (`I8`):**
   Priority 2 is now suspended, and `I1` + `I5` show that single-anchor aggregate bounds and
   unpinned single-anchor Pochhammer order differences cannot force window visitation. Conversely,
   pinning $X_0 = S_N^{(A)}$ together with all exact Pochhammer steps $X_{k+1} - X_k$ already forces
   $X_k = R_{N, k}^{(A)}$ uniquely by induction (and $S_0 = A(0)$ with $S_{n+1} = 16 S_n + A(n+1)$
   determines all prefixes uniquely), so no altered sequence can vary $X_{k_r}$ while retaining all
   exact initial and step data. **Research Cycle 8** will therefore run a bounded paper-first test
   on initial-prefix pinning + cross-anchor shift coupling ($N_{r+1} = 25 N_r + 3$), distinguishing
   three possible outcomes:
   - **(a)** a quantitative fractional-phase or exponential-sum estimate on
     $\operatorname{fract}(16^i R_{N_r, k_r}^{(A)})$ / $A_h(a_r)$ usable by the Cycle 6
     exceptional-direction bridge;
   - **(b)** a CRT carry-freedom counterexample to a **precisely specified relaxation or modular/local
     projection** of initial-prefix + cross-anchor coupling that loses real-phase information; or
   - **(c)** an exact-reconstruction saturation result in which the investigated couplings collapse
     only to algebraic recovery of $R_{N_r, k}^{(A)}$ / $A(m)$ without bounding
     $\operatorname{dist}(16^i R_{N_r, k_r}^{(A)}, \mathbb{Z})$ — justifying **suspending Priority 3
     under the strategy gate** as a limitation of the investigated approach (without claiming a
     general impossibility theorem) ahead of the scheduled **Cycle 9 Strategy Review, Level 2.5
     Basis-Point Audit & `(S1)` Padé/Beukers Wronskian clean-room `Gate 0`–`Gate 1` scout, and
     9-Cycle Process Review**.

---

## 4. Reproducible Exact Rational Checker and Execution Receipt

### 4.1 Frozen checker (`/tmp/pi-m4-cycle7-rigidity-20261225/checker_v5.py`)

SHA-256: `8cb3e1ed58686346ed54232c0efe92f376e9f7be4e801b0df3a255f07faab948`

```python
#!/usr/bin/env python3
"""Exact rational checker v5 for Research Cycle 7 (5^(2s)-Decimation Pilot & Two-Order Height Rigidity).

Verifies in 100% exact rational/integer arithmetic (zero floating-point or Decimal approximations,
fail-closed assertion guard on python -O):
1. Exact 8th-root-of-unity Fourier weights W_0..W_7 in Q(i, sqrt(2)) on A, 4C, and mirror (A - 4C),
   confirming W_2 = W_3 = W_5 = W_6 = 0 and W_1(A) = 16 - 16i vs. W_1(4C) = 32, plus exact rational
   alternating-series brackets (< 10^-60 width) at s = 1 (y_1 = 1/4096) confirming BOTH:
     - (1/25) int_0^(y_1) 16 * nullBBPKernel(z) dz = (4/25) log(33554431 / 33546241), and
     - (1/25) int_0^(y_1) K_A(z) dz = (2/25) log(33554431 / 33546241) + (4/25) arctan(1 / 8191).
2. Exact anchor composition N_r = 5^(2s) N_{r-s} + N_s (0 <= s <= r <= 4), exact two-endpoint
   tightness bounds 1/20 < |B_{r, s}| / ((8 / 5^(2r)) * 16^(-3 N_s)) < 1/3 on the negative inherited
   cutoff error B_{r, s} across all 1 <= s <= r <= 3, and two-sided complementary boundary scale
   2.79 / 5^(2r) < E_comp(r, s) < 4.54 / 5^(2r) across 1 <= s <= r <= 3.
3. Window-accurate two-order accelerated measurements (k_-(r), k_+(r)) = (34*5^(2r-4), 35*5^(2r-4))
   at r = 2 (N = 78, L = 15, ks = (34, 35)) and r = 3 (N = 1953, L = 390, ks = (850, 875)):
   - propagated error 16^L * (4/15)^(k + 1) <= (4/15) * (3/5)^(5^(2r-4));
   - column-scaled modulo-5 rows (F_k(4C) mod 5, (F_k(mirror)/5) mod 5) = [(4, 2), (4, 4)] at r = 2
     and [(4, 3), (4, 4)] at r = 3, with exact determinant valuation v_5(Delta_r) = 1;
   - mod-5 rejection of A_* at k_+(r) (F_{k_+}(A_*) == 0 != 4 mod 5);
   - exhaustive bounded-height uniqueness of (u, w) = (1, 1) as the sole pair matching both
     F_{k_-}(A) and F_{k_+}(A) mod 125 among all 153^2 = 23,409 5-integral reduced rational pairs
     of height H <= 12 (2 H < 5^(s - 1) at precision s = 3), paired with the
     sharpness witness (u, w) = (1, -12/13) at adjacent height H = 13 (2 H = 26 > 25 = 5^(s - 1))
     matching both F_{k_-}(A) and F_{k_+}(A) mod 125.
4. Growing-height linear-precision twist R~_{B_r} = 4C + 3^(-B_r) (A - 4C) with B_r = 4 * 5^(2r-1),
   step-0 sign separation, common-denominator envelope U_{N_r}, and nonzero bounded rational translation:
   - Pass 4a (r = 2, B_2 = 500; r = 3, B_3 = 12500): v_5(3^(B_r) - 1) = 2r, normalized measurement
     congruence F_k(R~_{B_r}) == F_k(A) (mod 5^(2r + 1)) at k in {0, k_-, k_+, k_r}, separate cutoff
     primary direction agreement a_r(R~_{B_r}) == a_r(A), exact 3-adic reduced shadow denominator
     valuation v_3(den(R_{N_r, k_r}^(R~_{B_r}))) == B_r + v_3(den(R_{N_r, k_r}^(A))) at r = 2, 3,
     window collapse max_{0 <= i < L_r} |16^i R_{N_r, k_r}^(R~_{B_r})| < 1/4, and negative step-0
     sign at N = N_2, N_3;
   - Pass 4b (1 <= N <= 50): Pochhammer step-0 identity R_{N, 1} - R_{N, 0} = M(N) / 15 strictly
     positive on A vs. strictly negative on 4C (contrasted with N = 0 Nat.sub saturation R_{0,1} = 0);
   - Pass 4c (r = 2, 3): Common prime-to-5 prefix denominator envelope U_{N_r} = no5(lcm_{m <= N_r}
     (8m + 1, 8m + 5, 2m + 1, 4m + 3)) satisfies gcd(U_{N_r}, 10) = 1, and every prefix's prime-to-5
     reduced denominator no5(den(S_n^(A))) divides U_{N_r} across all 0 <= n <= N_r (79 prefixes at
     r = 2; 1,954 prefixes at r = 3). Choosing U_{N_r} <= t_r < 2 U_{N_r} so
     5 <= delta_r = 5 t_r / U_{N_r} < 10 (guaranteeing X_0 != S_{N_r}^(A) and cross-anchor
     incompatibility delta_3 != 16^(N_3 - N_2) delta_2), X_k = R_{N_r, k}^(A) + delta_r satisfies:
       * at r = 2: exact 5-exponent 4 + k, D_{78, k}^(A) | 3^k U_78, D'_{78, k} | 3^k U_78, and
         5^4 (15/16)^k X_k == F_k(S^(A); 2) (mod 5^5) across ALL 79 orders 0 <= k <= 78, plus
         translated step equality X_{k+1} - X_k == R_{78, k+1}^(A) - R_{78, k}^(A) across ALL 78
         steps 0 <= k < 78;
       * at r = 3: exact 5-exponent 6 + k, D_{1953, k}^(A) | 3^k U_1953, D'_{1953, k} | 3^k U_1953,
         and 5^6 (15/16)^k X_k == F_k(S^(A); 3) (mod 5^7) at sampled orders k in {0, 850, 875, 976}, plus translated
         step equality X_{k+1} - X_k == R_{1953, k+1}^(A) - R_{1953, k}^(A) at sampled steps
         k in {0, 975};
       * at both r = 2 and r = 3: max_{0 <= i < L_r} |16^i (X_{k_r} - J_r)| <= 16^(L_r - 1)/(2 U_{N_r})
         < 1/4, avoiding [1/4, 3/4] across the full window 0 <= i < L_r.
"""

from fractions import Fraction
import math

if not __debug__:
    raise RuntimeError("Verification requires enabled assertions (do not run with python -O).")


def vp_int(n: int, p: int) -> int:
    assert n != 0
    n = abs(n)
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def v5_int(n: int) -> int:
    return vp_int(n, 5)


def strip_5(n: int) -> int:
    assert n > 0
    while n % 5 == 0:
        n //= 5
    return n


def common_prime_to_5_lcm(N: int) -> int:
    u = 1
    for m in range(N + 1):
        for f in (8 * m + 1, 8 * m + 5, 2 * m + 1, 4 * m + 3):
            u = math.lcm(u, strip_5(f))
    assert math.gcd(u, 10) == 1
    return u


def v5_frac(x: Fraction) -> int:
    assert x != 0
    return v5_int(x.numerator) - v5_int(x.denominator)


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


def null4c_coeff(j: int) -> Fraction:
    return (
        Fraction(4, 8 * j + 1)
        - Fraction(4, 8 * j + 2)
        - Fraction(2, 8 * j + 3)
        - Fraction(4, 8 * j + 4)
        - Fraction(1, 8 * j + 5)
        - Fraction(1, 8 * j + 6)
        + Fraction(1, 2 * (8 * j + 7))
    )


def mirror_coeff(j: int) -> Fraction:
    return (
        Fraction(4, 8 * j + 2)
        + Fraction(2, 8 * j + 3)
        + Fraction(2, 8 * j + 4)
        - Fraction(1, 2 * (8 * j + 7))
    )


def astar_coeff(j: int) -> Fraction:
    return Fraction(16, 8 * j + 1) - Fraction(1, 8 * j + 9)


def partial_sums_list(coeff_fn, N: int) -> list[Fraction]:
    s = Fraction(0)
    out = []
    for j in range(N + 1):
        s = 16 * s + coeff_fn(j)
        out.append(s)
    return out


def model_subterms_A() -> list[tuple[int, Fraction]]:
    return [(1, Fraction(4)), (4, Fraction(-2)), (5, Fraction(-1)), (6, Fraction(-1))]


def model_subterms_4C() -> list[tuple[int, Fraction]]:
    return [
        (1, Fraction(4)),
        (2, Fraction(-4)),
        (3, Fraction(-2)),
        (4, Fraction(-4)),
        (5, Fraction(-1)),
        (6, Fraction(-1)),
        (7, Fraction(1, 2)),
    ]


def decimated_cutoff(r: int, s: int, subterms: list[tuple[int, Fraction]]) -> Fraction:
    assert 0 <= s <= r
    qr = 5 ** (2 * r)
    qs = 5 ** (2 * s)
    Nr = (qr - 1) // 8
    total = Fraction(0)
    for m in range(Nr + 1):
        w16 = 16 ** (Nr - m)
        for ell, c in subterms:
            d = 8 * m + ell
            if d <= qr and d % qs == 0:
                total += (w16 * c) / d
    return total


def bbp_decimated_cutoff(r: int, s: int) -> Fraction:
    return decimated_cutoff(r, s, model_subterms_A())


def exact_decimated_tail_bracket(
    r: int, s: int, subterms: list[tuple[int, Fraction]], extra_blocks: int = 3
) -> tuple[Fraction, Fraction]:
    """Exact rational [lo, hi] bracket on
      B_{r, s}^(M) = (16^(N_r) / 5^(2s)) * int_0^(16^(-N_s)) K_M(z) dz - decimated_cutoff(r, s, M)
    using finite geometric expansion through m_0 = N_{r-s} + extra_blocks and
    |P_M(z) / (1 - z^8/16)| <= (sum |c_ell|) / (15/16) on [0, 16^(-N_s)]."""
    assert 1 <= s <= r
    qr = 5 ** (2 * r)
    qs = 5 ** (2 * s)
    q_rs = 5 ** (2 * (r - s))
    Nr = (qr - 1) // 8
    Ns = (qs - 1) // 8
    N_rs = (q_rs - 1) // 8

    prefix_match = Fraction(0)
    omitted_head = Fraction(0)
    M_top = N_rs + extra_blocks
    for m0 in range(M_top + 1):
        for ell, c in subterms:
            d0 = 8 * m0 + ell
            exp16 = Nr - (qs * m0 + Ns * ell)
            if d0 <= q_rs:
                assert exp16 >= 0
                prefix_match += ((16**exp16) * c) / (qs * d0)
            else:
                assert exp16 < 0
                omitted_head += c / (qs * d0 * (16 ** (-exp16)))
    assert prefix_match == decimated_cutoff(r, s, subterms)

    c_sum = sum(abs(c) for _, c in subterms)
    rem_exp16_neg = (qs * (M_top + 1) + Ns) - Nr
    assert rem_exp16_neg > 0
    rem_bound = (16 * c_sum) / (15 * qs * (8 * (M_top + 1) + 1) * (16**rem_exp16_neg))
    return omitted_head - rem_bound, omitted_head + rem_bound


def exact_bbp_tail_bracket(N: int, extra_terms: int = 8) -> tuple[Fraction, Fraction]:
    head = sum(bbp_coeff(N + 1 + j) / (16 ** (j + 1)) for j in range(extra_terms))
    rem_hi = Fraction(8, 15 * (8 * (N + 1 + extra_terms) + 1) * (16**extra_terms))
    return head, head + rem_hi


def log1p_rational_bracket(u: Fraction, pairs: int = 12) -> tuple[Fraction, Fraction]:
    assert Fraction(0) < u < Fraction(1)
    even_sum = Fraction(0)
    pw = u
    for m in range(1, 2 * pairs + 1):
        term = pw / m
        even_sum = even_sum + term if (m & 1) else even_sum - term
        pw *= u
    odd_next = even_sum + pw / (2 * pairs + 1)
    return even_sum, odd_next


def arctan_rational_bracket(u: Fraction, pairs: int = 12) -> tuple[Fraction, Fraction]:
    assert Fraction(0) < u < Fraction(1)
    even_sum = Fraction(0)
    pw = u
    u2 = u * u
    for k in range(2 * pairs):
        term = pw / (2 * k + 1)
        even_sum = even_sum - term if (k & 1) else even_sum + term
        pw *= u2
    odd_next = even_sum + pw / (4 * pairs + 1)
    return even_sum, odd_next


def five_adic_meas(prefixes: list[Fraction], r: int, k: int) -> Fraction:
    q = 5 ** (2 * r)
    N = (q - 1) // 8
    assert len(prefixes) == N + 1 and 0 <= k <= N
    acc = Fraction(0)
    comb = 1
    for j in range(k + 1):
        term = comb * prefixes[N - j]
        acc = acc - term if (j & 1) else acc + term
        comb = comb * (k - j) // (j + 1)
    return q * acc


def main() -> None:
    print("=== Cycle 7 Exact Rational Checker v5: 5^(2s)-Decimation & Two-Order Height Rigidity ===")

    # 1. Exact algebraic 8th-root-of-unity Fourier weights in Q(i, sqrt(2))
    def qis2_mul(u, v):
        a0, a1, a2, a3 = u
        b0, b1, b2, b3 = v
        return (
            a0 * b0 + 2 * a1 * b1 - a2 * b2 - 2 * a3 * b3,
            a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2,
            a0 * b2 + 2 * a1 * b3 + a2 * b0 + 2 * a3 * b1,
            a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0,
        )

    def qis2_pow(u, e: int):
        res = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
        for _ in range(e):
            res = qis2_mul(res, u)
        return res

    z8_inv = (Fraction(0), Fraction(1, 2), Fraction(0), Fraction(-1, 2))
    s2 = (Fraction(0), Fraction(1), Fraction(0), Fraction(0))
    model_weights = {
        "A": dict(model_subterms_A()),
        "4C": dict(model_subterms_4C()),
        "mirror": {2: Fraction(4), 3: Fraction(2), 4: Fraction(2), 7: Fraction(-1, 2)},
    }
    expected_W = {
        "A": {
            0: (Fraction(-16), Fraction(0), Fraction(0), Fraction(0)),
            1: (Fraction(16), Fraction(0), Fraction(-16), Fraction(0)),
            4: (Fraction(-16), Fraction(0), Fraction(0), Fraction(0)),
            7: (Fraction(16), Fraction(0), Fraction(16), Fraction(0)),
        },
        "4C": {
            0: (Fraction(-32), Fraction(0), Fraction(0), Fraction(0)),
            1: (Fraction(32), Fraction(0), Fraction(0), Fraction(0)),
            4: (Fraction(-32), Fraction(0), Fraction(0), Fraction(0)),
            7: (Fraction(32), Fraction(0), Fraction(0), Fraction(0)),
        },
        "mirror": {
            0: (Fraction(16), Fraction(0), Fraction(0), Fraction(0)),
            1: (Fraction(-16), Fraction(0), Fraction(-16), Fraction(0)),
            4: (Fraction(16), Fraction(0), Fraction(0), Fraction(0)),
            7: (Fraction(-16), Fraction(0), Fraction(16), Fraction(0)),
        },
    }
    for name, cw in model_weights.items():
        for j in range(8):
            rho_j = qis2_mul(s2, qis2_pow(z8_inv, j))
            acc = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
            for ell, coeff in cw.items():
                p = qis2_pow(rho_j, ell)
                acc = tuple(acc[idx] + coeff * p[idx] for idx in range(4))
            exp_val = expected_W[name].get(
                j, (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
            )
            assert acc == exp_val, f"{name} j={j}: got {acc}, expected {exp_val}"

    u_log = Fraction(33554431, 33546241) - Fraction(1)
    assert u_log == Fraction(8190, 33546241) and 33546241 == 101 * 332141
    lg_lo, lg_hi = log1p_rational_bracket(u_log, pairs=8)
    at_lo, at_hi = arctan_rational_bracket(Fraction(1, 8191), pairs=8)

    closedA_lo, closedA_hi = (2 * lg_lo + 4 * at_lo) / 25, (2 * lg_hi + 4 * at_hi) / 25
    b11A_lo, b11A_hi = exact_decimated_tail_bracket(1, 1, model_subterms_A(), extra_blocks=3)
    intA_lo = (bbp_decimated_cutoff(1, 1) + b11A_lo) / (16**3)
    intA_hi = (bbp_decimated_cutoff(1, 1) + b11A_hi) / (16**3)
    assert max(closedA_lo, intA_lo) < min(closedA_hi, intA_hi)
    assert closedA_hi - closedA_lo < Fraction(1, 10**60)
    assert intA_hi - intA_lo < Fraction(1, 10**60)

    closedC_lo, closedC_hi = (4 * lg_lo) / 25, (4 * lg_hi) / 25
    b11C_lo, b11C_hi = exact_decimated_tail_bracket(1, 1, model_subterms_4C(), extra_blocks=3)
    intC_lo = (decimated_cutoff(1, 1, model_subterms_4C()) + b11C_lo) / (16**3)
    intC_hi = (decimated_cutoff(1, 1, model_subterms_4C()) + b11C_hi) / (16**3)
    assert max(closedC_lo, intC_lo) < min(closedC_hi, intC_hi)
    assert closedC_hi - closedC_lo < Fraction(1, 10**60)
    assert intC_hi - intC_lo < Fraction(1, 10**60)
    print(
        "[PASS 1] Exact Q(i, sqrt(2)) Fourier weights (j=0..7) on A, 4C, mirror and s=1 rational "
        "log/arctan bracket overlap (< 10^-60 width) verified on BOTH A and 4C."
    )

    # 2. Anchor composition N_r = 5^(2s) * N_{r-s} + N_s and two-endpoint finite-boundary brackets
    for r in range(5):
        Nr = (5 ** (2 * r) - 1) // 8
        for s in range(r + 1):
            Ns = (5 ** (2 * s) - 1) // 8
            Nrs = (5 ** (2 * (r - s)) - 1) // 8
            assert Nr == (5 ** (2 * s)) * Nrs + Ns

    for r in (1, 2, 3):
        qr = 5 ** (2 * r)
        Nr = (qr - 1) // 8
        assert bbp_decimated_cutoff(r, r) == Fraction(4, qr)
        tail_lo, tail_hi = exact_bbp_tail_bracket(Nr, extra_terms=8)
        omitted_top3 = (
            Fraction(2, 8 * Nr + 4) + Fraction(1, 8 * Nr + 5) + Fraction(1, 8 * Nr + 6)
        )
        cut_err_lo = omitted_top3 - tail_hi
        cut_err_hi = omitted_top3 - tail_lo
        for s in range(1, r + 1):
            Ns = (5 ** (2 * s) - 1) // 8
            err_lo, err_hi = exact_decimated_tail_bracket(r, s, model_subterms_A(), extra_blocks=3)
            thm_bound = Fraction(8, qr * (16 ** (3 * Ns)))
            assert -thm_bound <= err_lo <= err_hi < 0
            ratio_min = abs(err_hi) / thm_bound
            ratio_max = abs(err_lo) / thm_bound
            assert Fraction(1, 20) < ratio_min <= ratio_max < Fraction(1, 3)
            comp_lo = cut_err_lo + err_lo
            comp_hi = cut_err_hi + err_hi
            assert Fraction(279, 100 * qr) < comp_lo <= comp_hi < Fraction(454, 100 * qr)
    print(
        "[PASS 2] Both bracket endpoints verify 1/20 < |B_{r,s}| / ((8/5^(2r))*16^(-3 N_s)) < 1/3 "
        "and complementary scale 2.79/5^(2r) < E_comp(r,s) < 4.54/5^(2r) for all 1 <= s <= r <= 3."
    )

    # 3. Two-order 5-adic accelerated-shadow determinant, bounded-height uniqueness & H=13 sharpness
    assert Fraction(16**16 * (4**34), 15**34) < Fraction(3, 5)
    for r in (2, 3):
        qr = 5 ** (2 * r)
        Nr = (qr - 1) // 8
        Lr = Nr // 5
        vr = 5 ** (2 * r - 4)
        k_lo = 34 * vr
        k_hi = 35 * vr
        assert 2 * k_lo <= 2 * k_hi <= Nr + 1
        for k in (k_lo, k_hi):
            lhs_err = Fraction((16**Lr) * (4 ** (k + 1)), 15 ** (k + 1))
            rhs_err = Fraction(4, 15) * (Fraction(3, 5) ** vr)
            assert lhs_err <= rhs_err and rhs_err < Fraction(1, 2)

        SA = partial_sums_list(bbp_coeff, Nr)
        SC = partial_sums_list(null4c_coeff, Nr)
        SD = partial_sums_list(mirror_coeff, Nr)
        Sstar = partial_sums_list(astar_coeff, Nr)

        FA_lo, FA_hi = five_adic_meas(SA, r, k_lo), five_adic_meas(SA, r, k_hi)
        FC_lo, FC_hi = five_adic_meas(SC, r, k_lo), five_adic_meas(SC, r, k_hi)
        FD_lo, FD_hi = five_adic_meas(SD, r, k_lo), five_adic_meas(SD, r, k_hi)
        Fstar_hi = five_adic_meas(Sstar, r, k_hi)

        assert FA_lo == FC_lo + FD_lo and FA_hi == FC_hi + FD_hi
        assert v5_frac(FD_lo) == 1 and v5_frac(FD_hi) == 1
        row_lo = (mod_5adic_frac(FC_lo, 5), mod_5adic_frac(FD_lo / 5, 5))
        row_hi = (mod_5adic_frac(FC_hi, 5), mod_5adic_frac(FD_hi / 5, 5))
        exp_rows = [(4, 2 if r == 2 else 3), (4, 4)]
        assert [row_lo, row_hi] == exp_rows

        det = FC_lo * FD_hi - FC_hi * FD_lo
        assert det.denominator % 5 != 0
        assert v5_frac(det) == 1
        assert mod_5adic_frac(Fstar_hi, 5) == 0 and mod_5adic_frac(FA_hi, 5) == 4

        s_prec = 3
        mod_s = 5**s_prec
        H_max = 12
        assert 2 * H_max < 5 ** (s_prec - 1)
        candidates = [
            Fraction(p, qd)
            for qd in range(1, H_max + 1)
            if qd % 5 != 0
            for p in range(-H_max, H_max + 1)
            if math.gcd(abs(p), qd) == 1
        ]
        matches = []
        for u in candidates:
            for w in candidates:
                m_lo = u * FC_lo + w * FD_lo
                m_hi = u * FC_hi + w * FD_hi
                if (
                    mod_5adic_frac(m_lo - FA_lo, mod_s) == 0
                    and mod_5adic_frac(m_hi - FA_hi, mod_s) == 0
                ):
                    matches.append((u, w))
        assert matches == [(Fraction(1, 1), Fraction(1, 1))]

        u_sharp, w_sharp = Fraction(1, 1), Fraction(-12, 13)
        assert v5_frac(w_sharp - 1) == 2
        assert mod_5adic_frac((u_sharp * FC_lo + w_sharp * FD_lo) - FA_lo, mod_s) == 0
        assert mod_5adic_frac((u_sharp * FC_hi + w_sharp * FD_hi) - FA_hi, mod_s) == 0
        print(
            f"[PASS 3] r={r} (N={Nr}, L={Lr}, ks=({k_lo},{k_hi})): scaled_rows={[row_lo, row_hi]}, "
            f"v_5(det)=1, A_* mod 5 = 0 != 4, unique H<=12 match in {len(candidates)**2} pairs = (1, 1), "
            f"sharp H=13 witness (1, -12/13) matches mod 125."
        )

    # 4a. Linear-precision growing-height twist R~_{B_r} (B_r = 4 * 5^(2r-1)) at r = 2, 3
    for r in (2, 3):
        qr = 5 ** (2 * r)
        Nr = (qr - 1) // 8
        Lr = Nr // 5
        kr = Nr // 2
        vr = 5 ** (2 * r - 4)
        k_lo, k_hi = 34 * vr, 35 * vr
        Br = 4 * (5 ** (2 * r - 1))
        mod_check = 5 ** (2 * r + 2)
        rem = (pow(3, Br, mod_check) - 1) % mod_check
        assert rem != 0 and v5_int(rem) == 2 * r
        w_mod = pow(pow(3, Br, 5 ** (2 * r + 1)), -1, 5 ** (2 * r + 1))
        SA = partial_sums_list(bbp_coeff, Nr)
        SC = partial_sums_list(null4c_coeff, Nr)
        SD = partial_sums_list(mirror_coeff, Nr)
        for k_test in (0, k_lo, k_hi, kr):
            FA = five_adic_meas(SA, r, k_test)
            FC = five_adic_meas(SC, r, k_test)
            FD = five_adic_meas(SD, r, k_test)
            F_tw_mod = (
                mod_5adic_frac(FC, 5 ** (2 * r + 1))
                + w_mod * mod_5adic_frac(FD, 5 ** (2 * r + 1))
            ) % (5 ** (2 * r + 1))
            assert F_tw_mod == mod_5adic_frac(FA, 5 ** (2 * r + 1))
        T_C = 16 * SC[Nr - 1] + Fraction(4, qr)
        T_D = 16 * SD[Nr - 1]
        T_A = 16 * SA[Nr - 1] + Fraction(4, qr)
        assert (qr * T_D).denominator % 5 != 0
        dir_tw = (
            mod_5adic_frac(qr * T_C, qr)
            + pow(pow(3, Br, qr), -1, qr) * mod_5adic_frac(qr * T_D, qr)
        ) % qr
        assert dir_tw == mod_5adic_frac(qr * T_A, qr)
        R_A_kr = (Fraction(16, 15) ** kr) * (five_adic_meas(SA, r, kr) / qr)
        R_C_kr = (Fraction(16, 15) ** kr) * (five_adic_meas(SC, r, kr) / qr)
        R_tw_kr = R_C_kr + (R_A_kr - R_C_kr) / (3**Br)
        v3_A = vp_int(R_A_kr.denominator, 3)
        v3_tw = vp_int(R_tw_kr.denominator, 3)
        assert v3_tw == Br + v3_A and v3_tw >= Br
        diff_kr = abs(R_A_kr - R_C_kr)
        assert diff_kr < Fraction(6 * (16**Nr), 1)
        max_win_upper = (16 ** (Lr - 1)) * (abs(R_C_kr) + Fraction(6 * (16**Nr), 3**Br))
        thresh = Fraction(1, 10**5) if r == 2 else Fraction(1, 10**90)
        assert max_win_upper < thresh < Fraction(1, 4)
        assert null4c_coeff(Nr) * (3**Br) + mirror_coeff(Nr) < 0
        print(
            f"[PASS 4a] r={r} growing twist B_r={Br}: v_5(3^B_r - 1)={2*r}, F_k matches mod 5^{2*r+1} "
            f"at k in (0, {k_lo}, {k_hi}, {kr}), separate cutoff a_r={dir_tw}, "
            f"v_3(den)={v3_tw}=B_r+v_3(den_A) ({Br}+{v3_A}), "
            f"max_{{i<{Lr}}} |16^i R| < 10^-{5 if r==2 else 90} < 1/4, step0(N_{r}) < 0."
        )

    # 4b. Pochhammer step-0 identity across 1 <= N <= 50 (contrasted with N = 0 saturation)
    SA0 = partial_sums_list(bbp_coeff, 0)
    assert Fraction(16, 15) * (SA0[0] - SA0[0]) - SA0[0] == -Fraction(47, 15)
    for N_chk in range(1, 51):
        SA = partial_sums_list(bbp_coeff, N_chk)
        SC = partial_sums_list(null4c_coeff, N_chk)
        step0_A = Fraction(16, 15) * (SA[N_chk] - SA[N_chk - 1]) - SA[N_chk]
        step0_C = Fraction(16, 15) * (SC[N_chk] - SC[N_chk - 1]) - SC[N_chk]
        assert step0_A == bbp_coeff(N_chk) / 15 and step0_A > 0
        assert step0_C == null4c_coeff(N_chk) / 15 and step0_C < 0
    print(
        "[PASS 4b] Pochhammer step-0 identity R_{N,1} - R_{N,0} = M(N)/15 verified across 1 <= N <= 50 "
        "(strictly positive on A vs. strictly negative on 4C; N = 0 Nat.sub saturates to -47/15)."
    )

    # 4c. Common prime-to-5 denominator U_{N_r} (D7) and bounded nonzero rational translation (I5/D11/D12)
    for m_chk in range(100):
        assert -Fraction(2, 8 * m_chk + 4) - Fraction(1, 8 * m_chk + 6) == -Fraction(
            3 * m_chk + 2, (2 * m_chk + 1) * (4 * m_chk + 3)
        )
    deltas_by_r = {}
    for r in (2, 3):
        qr = 5 ** (2 * r)
        Nr = (qr - 1) // 8
        Lr = Nr // 5
        kr = Nr // 2
        vr = 5 ** (2 * r - 4)
        k_lo, k_hi = 34 * vr, 35 * vr
        U_Nr = common_prime_to_5_lcm(Nr)
        assert U_Nr > 2 * (16 ** (Lr - 1))
        SA = partial_sums_list(bbp_coeff, Nr)
        for n_idx in range(Nr + 1):
            assert U_Nr % strip_5(SA[n_idx].denominator) == 0
        R_A_kr = (Fraction(16, 15) ** kr) * (five_adic_meas(SA, r, kr) / qr)
        scaled_half = U_Nr * R_A_kr + Fraction(1, 2)
        m_near = scaled_half.numerator // scaled_half.denominator
        assert abs(R_A_kr - Fraction(m_near, U_Nr)) <= Fraction(1, 2 * U_Nr)
        inv5_U = pow(5, -1, U_Nr)
        # Choose unique representative in [U_{N_r}, 2 U_{N_r}) so 5 <= delta_r < 10 (D12):
        t_shift = U_Nr + ((-m_near * inv5_U) % U_Nr)
        assert U_Nr <= t_shift < 2 * U_Nr
        delta_shift = Fraction(5 * t_shift, U_Nr)
        assert Fraction(5) <= delta_shift < Fraction(10)
        deltas_by_r[r] = delta_shift
        X_kr = R_A_kr + delta_shift
        J_int = (5 * t_shift + m_near) // U_Nr
        assert 5 * t_shift + m_near == J_int * U_Nr
        assert abs(X_kr - J_int) <= Fraction(1, 2 * U_Nr)
        assert (16 ** (Lr - 1)) * abs(X_kr - J_int) < Fraction(1, 4)

        test_orders = list(range(Nr + 1)) if r == 2 else [0, 1, k_lo, k_hi, kr - 1, kr]
        R_map = {
            k_t: (Fraction(16, 15) ** k_t) * (five_adic_meas(SA, r, k_t) / qr)
            for k_t in test_orders
        }
        X_map = {k_t: R_map[k_t] + delta_shift for k_t in test_orders}
        assert X_map[0] != SA[Nr]
        checked_orders = list(range(Nr + 1)) if r == 2 else [0, k_lo, k_hi, kr]
        for k_t in checked_orders:
            assert R_map[k_t].denominator % (5 ** (2 * r + k_t)) == 0
            D_A = R_map[k_t].denominator // (5 ** (2 * r + k_t))
            assert math.gcd(D_A, 10) == 1 and ((3**k_t) * U_Nr) % D_A == 0
            assert X_map[k_t].denominator % (5 ** (2 * r + k_t)) == 0
            D_X = X_map[k_t].denominator // (5 ** (2 * r + k_t))
            assert math.gcd(D_X, 10) == 1 and ((3**k_t) * U_Nr) % D_X == 0
            F_X = qr * ((Fraction(15, 16) ** k_t) * X_map[k_t])
            F_A = five_adic_meas(SA, r, k_t)
            assert mod_5adic_frac(F_X - F_A, 5 ** (2 * r + 1)) == 0
        step_checks = list(range(Nr)) if r == 2 else [0, kr - 1]
        for k_s in step_checks:
            assert X_map[k_s + 1] - X_map[k_s] == R_map[k_s + 1] - R_map[k_s]
        ord_desc = f"all {Nr + 1} orders 0..{Nr}" if r == 2 else f"sampled orders {checked_orders}"
        stp_desc = f"all {Nr} steps 0..{Nr - 1}" if r == 2 else f"sampled steps {step_checks}"
        print(
            f"[PASS 4c] r={r} U_{Nr} ({U_Nr.bit_length()} bits, no5(den(S_n^(A))) | U_{Nr} for all {Nr + 1} prefixes): "
            f"5 <= delta_r < 10 (X_0 != S_{Nr}^(A)); D_A, D_X | 3^k U_{Nr} & 5^{2*r}(15/16)^k X_k == F_k(A) mod 5^{2*r+1} on {ord_desc}; "
            f"translated step equality on {stp_desc}; max_{{i<{Lr}}} |16^i(X_{{k_r}} - J)| < 1/4."
        )
    assert deltas_by_r[3] != (16 ** (1953 - 78)) * deltas_by_r[2]
    print("ALL CYCLE 7 EXACT RATIONAL CHECKS (V5) PASSED.")


if __name__ == "__main__":
    main()
```

### 4.2 Frozen execution receipt (`/tmp/pi-m4-cycle7-rigidity-20261225/receipt_v5.txt`)

SHA-256: `f0d1682dc6bcc4d9d6bb858d33e9724dbbc7c576f5a7d4cd0bae4174eadfdf33`

```text
=== Cycle 7 Exact Rational Checker v5: 5^(2s)-Decimation & Two-Order Height Rigidity ===
[PASS 1] Exact Q(i, sqrt(2)) Fourier weights (j=0..7) on A, 4C, mirror and s=1 rational log/arctan bracket overlap (< 10^-60 width) verified on BOTH A and 4C.
[PASS 2] Both bracket endpoints verify 1/20 < |B_{r,s}| / ((8/5^(2r))*16^(-3 N_s)) < 1/3 and complementary scale 2.79/5^(2r) < E_comp(r,s) < 4.54/5^(2r) for all 1 <= s <= r <= 3.
[PASS 3] r=2 (N=78, L=15, ks=(34,35)): scaled_rows=[(4, 2), (4, 4)], v_5(det)=1, A_* mod 5 = 0 != 4, unique H<=12 match in 23409 pairs = (1, 1), sharp H=13 witness (1, -12/13) matches mod 125.
[PASS 3] r=3 (N=1953, L=390, ks=(850,875)): scaled_rows=[(4, 3), (4, 4)], v_5(det)=1, A_* mod 5 = 0 != 4, unique H<=12 match in 23409 pairs = (1, 1), sharp H=13 witness (1, -12/13) matches mod 125.
[PASS 4a] r=2 growing twist B_r=500: v_5(3^B_r - 1)=4, F_k matches mod 5^5 at k in (0, 34, 35, 39), separate cutoff a_r=409, v_3(den)=543=B_r+v_3(den_A) (500+43), max_{i<15} |16^i R| < 10^-5 < 1/4, step0(N_2) < 0.
[PASS 4a] r=3 growing twist B_r=12500: v_5(3^B_r - 1)=6, F_k matches mod 5^7 at k in (0, 850, 875, 976), separate cutoff a_r=14159, v_3(den)=13479=B_r+v_3(den_A) (12500+979), max_{i<390} |16^i R| < 10^-90 < 1/4, step0(N_3) < 0.
[PASS 4b] Pochhammer step-0 identity R_{N,1} - R_{N,0} = M(N)/15 verified across 1 <= N <= 50 (strictly positive on A vs. strictly negative on 4C; N = 0 Nat.sub saturates to -47/15).
[PASS 4c] r=2 U_78 (663 bits, no5(den(S_n^(A))) | U_78 for all 79 prefixes): 5 <= delta_r < 10 (X_0 != S_78^(A)); D_A, D_X | 3^k U_78 & 5^4(15/16)^k X_k == F_k(A) mod 5^5 on all 79 orders 0..78; translated step equality on all 78 steps 0..77; max_{i<15} |16^i(X_{k_r} - J)| < 1/4.
[PASS 4c] r=3 U_1953 (16867 bits, no5(den(S_n^(A))) | U_1953 for all 1954 prefixes): 5 <= delta_r < 10 (X_0 != S_1953^(A)); D_A, D_X | 3^k U_1953 & 5^6(15/16)^k X_k == F_k(A) mod 5^7 on sampled orders [0, 850, 875, 976]; translated step equality on sampled steps [0, 975]; max_{i<390} |16^i(X_{k_r} - J)| < 1/4.
ALL CYCLE 7 EXACT RATIONAL CHECKS (V5) PASSED.
```
