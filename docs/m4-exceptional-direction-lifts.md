# Uniform $O_I(1)$ Fourier exceptional-direction lists, projective $5$-adic arithmetic lifts, and Cycle 6 strategy synthesis

**Status:** Research Cycle 6 and Scheduled Cycle 6 Strategy Review (`2026-12-25`, branch
`feature/attempt-11` from baseline `1cdb294`). The four `@[expose]` definitions and fifteen public
theorems in [`ExceptionalDirectionLift.lean`](../PiDisjunctivity/BBP/ExceptionalDirectionLift.lean)
are kernel-checked (`0` `sorry`, `0` custom axioms, zero `WeylDifferencing` modules in its
`14`-module transitive project import closure, exported through
[`PiDisjunctivity.lean`](../PiDisjunctivity.lean) and audited in [`Test.lean`](../Test.lean)
across `378` repo-wide `#print axioms` checks). Recursive traversal over `import` / `public import`
of `PiDisjunctivity.*` rooted at `PiDisjunctivity.BBP.ExceptionalDirectionLift` yields the exact
`14`-module project closure `{AcceleratedFiveAdicShadow, CollisionVisitationBridge,
ExceptionalDirectionLift, FiveAdicNonCancellation, Orbit, RationalPrefix, Series, Tail,
WallCAvoidingModels}` under `PiDisjunctivity.BBP` plus `{Definitions, Digits, RationalHexOrbit,
ShiftedGrid, Stoneham.Normality}` under `PiDisjunctivity` (`0` `WeylDifferencing` modules). The
Scheduled Cycle 6 Strategy Review synthesis, $r = 1 \dots 4$ / $r = 2, 3$ exact rational
diagnostics, power-of-three finite-precision twist $\widetilde{R}_B$, and $25$-decimation
$101$-adic logarithmic prime-ideal separation below are paper and exact-rational-checker results
verified by `/tmp/pi-m4-cycle6-exceptional-20261225/checker_v3.py` (SHA-256
`0488ada2ee09819bf857c08a58461a0a127e07c0b91b4b76edbe0256cf8aeb4d`, receipt
`/tmp/pi-m4-cycle6-exceptional-20261225/receipt_v3.txt` SHA-256
`e00085fcef6315f1d480cf597ee8b5cff9922882d230aab2d51796136cfb6f66`).

**Scope boundary (`V` and M4 remain open):** Neither the uniform $O_I(1)$ exceptional-direction
bound, nor projective $5$-adic compatibility $a_{r+1} \equiv a_r \pmod{5^{2r}}$, nor the finite
$r = 3$ emptiness of BBP's exceptional lists across $(1/4, 1/2)$, $(3/4, 7/8)$, and all $16$
margin-shrunk single-hex-digit intervals excludes persistent cofinal membership of $a_r$ in
$\mathcal{E}_r(I)$ as $r \to \infty$. `V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain open.

---

## 1. Why Collision-Entropy Variance Is Stronger Than Visitation Needs, and Uniform $O_I(1)$ Fourier Exceptional Lists

### 1.1 Strength mismatch of global near-collision bounds

Cycle 5 ([`CollisionVisitationBridge.lean`](../PiDisjunctivity/BBP/CollisionVisitationBridge.lean),
[m4-collision-visitation-bridge.md](m4-collision-visitation-bridge.md)) proved that the universal-exponent
cofinal subquadratic near-collision hypothesis
$$\forall \varepsilon > 0,\ \forall r_0 \in \mathbb{N},\ \exists r \ge r_0,\ \mathrm{ratHexNearCollisionCount}(R_{N_r, k_r}, L_r, H_r) \le L_r^{1+\varepsilon}$$
along the half-order $5$-adic accelerated BBP shadows ($q_r = 5^{2r}$, $N_r = (q_r - 1)/8$,
$k_r = \lfloor N_r / 2 \rfloor$, $L_r = \lfloor N_r / 5 \rfloor$,
$H_r = 16^{\lfloor \log_{16} L_r \rfloor}$) implies `V`, and proved the unconditional auxiliary
slope-summed first-moment bound $\sum_{c \in \mathrm{ZMod}(5^{2r-1})} C(c) \le (2r - 1) L_r^2$.

The Scheduled Cycle 6 Strategy Review identified a sharp strength mismatch in asking for
subquadratic collision counts across the entire window: fix any $0 < \varepsilon < 1/2$, start from
any base-$16$ normal real number, and at each sparse anchor $N_r$ ($r \ge 2$) overwrite the first
$M_r := \lfloor L_r^{3/4} \rfloor$ hexadecimal digits inside $[N_r, N_r + L_r)$ with zeros. Because
$\sum_{r \le R} M_r / N_R = o(1)$, this modifies a density-zero index set (preserving base-$16$
normality and universal late visitation). Retaining the $M_r - s_r + 1$ window offsets
$0 \le i \le M_r - s_r$ that still have at least $s_r := \lceil \log_{16} H_r \rceil + 1 = O(\log L_r)$
consecutive zero digits remaining inside the run guarantees $\operatorname{fract}(16^{N_r + i} x) < 16^{1 - s_r} \le 1 / H_r$,
producing at least
$$\binom{M_r - s_r + 1}{2} = \Theta(L_r^{3/2}) > L_r^{1+\varepsilon}$$
near-collisions at resolution $H_r \le L_r$ for all sufficiently large $r$. (This exhibits a
strength mismatch for general normal numbers, not a counterexample to the BBP-specific collision
hypothesis.)

### 1.2 Kernel-checked character-orthogonality and Fejér exceptional-direction bounds

When the target is visiting a fixed open interval $I = (a, b) \subseteq [0, 1]$ ($0 \le a < b \le 1$)
rather than bounding all-pairs collision entropy, only finitely many nonzero Fourier frequencies are
needed. For $r \ge 1$, $L \ge 1$, integer frequency $h \in \mathbb{Z}$, **any** real residual
$Y \in \mathbb{R}$ (not required to be rational or $5$-integral), and direction
$c \in \{0, \dots, 5^{2r} - 1\}$, define (`fiveAdicWindowExpSum`):

$$A_h(c) := \frac{1}{L} \sum_{i=0}^{L-1} \operatorname{eCircle}\!\left(h \cdot 16^i \left(Y + \frac{c}{5^{2r}}\right)\right), \qquad \operatorname{eCircle}(t) = e^{2\pi i t}.$$

1. **Modulo-$5^{2r}$ character orthogonality (`sum_norm_sq_fiveAdicWindowExpSum_le`):**
   Summing $\|A_h(c)\|^2$ over $c \in \mathrm{Finset.range}(5^{2r})$ eliminates the unknown real
   residual phase $\operatorname{eCircle}(h(16^i - 16^j)Y)$ by unit-modulus bounding on the
   congruence support $5^{2r} \mid h(16^i - 16^j)$. By $5$-adic lifting-the-exponent
   ($v_5(16^d - 1) = 1 + v_5(d)$ for $d \ge 1$), putting
   $e = \min(v_5(|h|), 2r - 1)$ and $T = 5^{2r - 1 - e}$ forces $i \equiv j \pmod T$. Partitioning
   $\{0, \dots, L - 1\}$ into $T$ residue fibers of sizes $n_u \le L/T + 1$ gives
   $\sum_{u < T} n_u^2 \le L^2/T + L$, proving for every $r \ge 1$, $L \ge 1$, $h \neq 0$, and
   $Y \in \mathbb{R}$:
   $$\sum_{c=0}^{5^{2r}-1} \|A_h(c)\|^2 \le \frac{5^{2r}}{L} + 5 \cdot \gcd(|h|, 5^{2r-1}).$$

2. **Fixed-hole Fejér witness (`card_fiveAdicExceptionalDirections_le` and
   `exists_uniform_bound_fiveAdicExceptionalDirections`):**
   Put $x_0 = \frac{a + b}{2}$. Whenever $\operatorname{fract}(t) \notin (a, b)$,
   $\delta := \operatorname{fract}(t - x_0) \in [\frac{b - a}{2}, 1 - \frac{b - a}{2}]$, so
   Jordan's inequality (`Real.mul_le_sin`) yields
   $\|\operatorname{eCircle}(t - x_0) - 1\| = 2\sin(\pi \delta) \ge 2(b - a)$ and bounds the
   length-$m$ Dirichlet sum $D_m(t - x_0) = \sum_{u=0}^{m-1} \operatorname{eCircle}(u(t - x_0))$
   by $\frac{1}{m}\|D_m(t - x_0)\|^2 \le \frac{1}{m(b - a)^2}$. For every natural
   $m > \frac{2}{(b - a)^2}$ (automatically $m \ge 3$), expanding $\frac{1}{m}\|D_m(t_i - x_0)\|^2$
   into its diagonal $1$ plus $m(m - 1)$ off-diagonal frequencies $h = u - v \neq 0$
   ($1 \le |h| \le m - 1$) and applying Cauchy–Schwarz over those $m(m - 1)$ pairs proves:
   $$\#\left\{0 \le c < 5^{2r} : \forall i < L,\ \operatorname{fract}\!\left(16^i\left(Y + \frac{c}{5^{2r}}\right)\right) \notin (a, b)\right\} \le 4(m - 1)^2\left(\frac{5^{2r}}{L} + 5(m - 1)\right).$$
   Along the accelerated anchors $r \ge 2$ with $L_r = \lfloor ((5^{2r} - 1)/8) / 5 \rfloor$,
   $5^{2r} / L_r \le 625 / 15 < 43$, supplying the explicit $(r, Y)$-independent constant
   $C_{\mathrm{exc}}(a, b) = 4(m - 1)^2(43 + 5(m - 1))$ with
   $m = \lfloor 2 / (b - a)^2 \rfloor + 1$.

---

## 2. Projective $5$-Adic Cutoff Prefix Tower and Exceptional-Avoidance Sufficiency for `V`

### 2.1 Why the denominator cutoff $d \le 5^{2r}$ is required

At $q_r = 5^{2r}$ and $N_r = (q_r - 1)/8$ ($8 N_r + 1 = 5^{2r}$), the ordinary BBP prefix
$S_{N_r}$ includes four subterms at $m = N_r$: $d = 8 N_r + 1 = 5^{2r}$ and
$d \in \{8 N_r + 4, 8 N_r + 5, 8 N_r + 6\} = \{5^{2r} + 3, 5^{2r} + 4, 5^{2r} + 5\}$. Crucially,
$$8 N_r + 6 = 5^{2r} + 5 = 5(5^{2r - 1} + 1)$$
has $5$-adic valuation $+1$ for every $r \ge 1$, so retaining it inside the primary prefix would
contribute $-5^{2r}/(5^{2r} + 5) \equiv -5^{2r - 1} \pmod{5^{2r}}$ and break modulo-$5^{2r}$
projective compatibility at the top quinary digit.

Truncating strictly at denominator $d \le 5^{2r}$ (`bbpCutoffPrefixRat`) defines, for every
$r \ge 0$:
$$T_r := \left(\sum_{m=0}^{N_r - 1} 16^{N_r - m}\,\mathrm{bbpCoeffRat}(m)\right) + \frac{4}{5^{2r}} \in \mathbb{Q},$$
so $T_0 = 4$ and (`bbpPartialSumRat_sub_bbpCutoffPrefixRat`):
$$S_{N_r} - T_r = -\frac{2}{8 N_r + 4} - \frac{1}{8 N_r + 5} - \frac{1}{8 N_r + 6}$$
(whence $v_5(S_{N_r} - T_r) = -1$ for every $r \ge 1$ by the denominator argument above, since
$8 N_r + 4 = 5^{2r} + 3$ and $8 N_r + 5 = 5^{2r} + 4$ are $5$-adic units while
$8 N_r + 6 = 5(5^{2r-1} + 1)$ has exact valuation $1$; independently confirmed by `checker_v3.py`
at $r = 1, 2, 3$).

### 2.2 Kernel-checked $25$-decimation step valuation and compatible primary directions

Rewriting $T_r = \sum_{d=1}^{q_r} w(d)\,16^{N_r - \lfloor d/8 \rfloor} / d$ where
$w(d) \in \{4, -2, -1, -1, 0\}$ depends only on $d \bmod 8$, passing from $r$ to $r + 1$
($q_{r+1} = 25 q_r$, $N_{r+1} = 25 N_r + 3$) splits $1 \le d' \le 25 q_r$ into two parts:

1. **Complementary denominators $25 \nmid d'$:** Here $v_5(d') \le 1$, so
   $v_5(5^{2r + 2} / d') \ge 2r + 1$.
2. **Decimated denominators $d' = 25 d$ ($1 \le d \le q_r$):** Because $25 \equiv 1 \pmod 8$,
   $w(25 d) = w(d)$, and for $d \not\equiv 0 \pmod 8$ ($d = 8m + \ell$, $1 \le \ell \le 7$),
   $25 d = 8(25 m + 3\ell) + \ell$ gives $\lfloor 25 d / 8 \rfloor = 25 m + 3\ell$ and exact
   exponent shift
   $$(N_{r+1} - \lfloor 25 d / 8 \rfloor) - (N_r - \lfloor d / 8 \rfloor) = 3(q_r - d).$$
   Cancelling $25$ in $25 q_r / (25 d) = q_r / d$, the paired difference at $d = q_r$ vanishes
   identically ($16^0 - 1 = 0$), while for $1 \le d < q_r$ with $e = v_5(d) \le 2r$ we have
   $5^e \mid (q_r - d)$ and hence $v_5(16^{3(q_r - d)} - 1) \ge e + 1$ by $5$-adic LTE, giving
   $v_5\!\left(\frac{q_r}{d}(16^{3(q_r - d)} - 1)\right) \ge 2r + 1$.

[`ExceptionalDirectionLift.lean`](../PiDisjunctivity/BBP/ExceptionalDirectionLift.lean) proves for
every $r \in \mathbb{N}$:
- `not_five_dvd_mul_bbpCutoffPrefixRat_den`: $5 \nmid \operatorname{den}(5^{2r} T_r)$;
- `five_pow_dvd_bbpCutoffPrefixRat_step_num`:
  $5^{2r + 1} \mid \operatorname{num}(5^{2(r+1)} T_{r+1} - 5^{2r} T_r)$;
- Defining `bbpPrimaryDir r` ($a_r \in \{0, \dots, 5^{2r} - 1\}$) as the $\mathrm{ZMod}(5^{2r})$
  reduction of $5^{2r} T_r$:
  - `bbpPrimaryDir_zero` ($a_0 = 0$), `bbpPrimaryDir_one` ($a_1 = 9$),
    `bbpPrimaryDir_lt` ($a_r < 5^{2r}$);
  - `not_five_dvd_sub_bbpPrimaryDir_den`:
    $5 \nmid \operatorname{den}(T_r - a_r / 5^{2r})$ ($a_r / 5^{2r}$ is the exact $5$-adic
    principal part of $T_r$);
  - `bbpPrimaryDir_succ_mod`: $a_{r+1} \bmod 5^{2r} = a_r$;
  - `bbpPrimaryDir_mod_five`: $a_r \bmod 5 = 4$ for all $r \ge 1$.

### 2.3 Exceptional-avoidance sufficiency for `V` and closed-form Pochhammer Euler–Beta steps

Decomposing the half-order accelerated shadow as $R_{N_r, k_r} = Y_r + \frac{a_r}{5^{2r}}$ (so
$Y_r + \frac{c}{5^{2r}}$ evaluates at $c = a_r$ to the actual accelerated shadow $R_{N_r, k_r}$),
`bbpRecurrence_visit_of_bbpPrimaryDir_nonExceptional` and
`bbpRecurrence_hitsOpenIntervals_late_of_cofinal_nonExceptional` prove that if for every open
subinterval $(a', b') \subseteq [0, 1]$ and every $r_0 \in \mathbb{N}$ there exists $r \ge r_0$
such that `bbpPrimaryDir r` is outside the $O_{(a', b')}(1)$-bounded exceptional list of $Y_r$, then
the exact M4 universal late open-interval visitation contract `V` follows under that stated cofinal
non-membership hypothesis (using $(16)^2 (4/15)^5 = 262144 / 759375 < 1/2$ to discharge the
interior-margin decay automatically).

**Translation invariance and the remaining selection burden:** For **any** chosen direction
$d_r < 5^{2r}$, putting $Y'_r := R_{N_r, k_r} - d_r / 5^{2r}$ gives the tautological equivalence
$$d_r \notin \mathcal{E}_r(Y'_r, I') \iff \exists i < L_r,\ \operatorname{fract}\!\left(16^i R_{N_r, k_r}\right) \in I'.$$
Accordingly, the transfer proof uses only the range bound `bbpPrimaryDir_lt r` ($a_r < 5^{2r}$) and
does not consume the projective arithmetic of $a_r$. This explains directly why uniform list
cardinality $\mathrm{card}(\mathcal{E}_r(Y_r, I')) = O_{I'}(1)$ together with projective
compatibility $a_{r+1} \equiv a_r \pmod{5^{2r}}$ cannot by themselves select the initialized orbit:
for a fixed shrunk interval $I' = (a', b')$, the negation of cofinal non-membership is **eventual**
exceptional membership ($\exists r_0,\ \forall r \ge r_0,\ a_r \in \mathcal{E}_r(Y_r, I')$,
stronger than merely cofinal membership), and ruling out eventual membership requires an
independent arithmetic or Archimedean property of the complementary sum $Y_r$.

In addition, `bbpAccelShadowRat_succ_sub_eq_pochhammer` closes Cycle 5's paper Pochhammer formula
in `ℚ`: for every $0 \le k < N$, defining
$\mathrm{bbpPochhammerDen}(N, k, \ell) = \prod_{j=0}^k (8(N - k + j) + \ell)$,
$$R_{N, k+1} - R_{N, k} = (-1)^k \frac{16^k \cdot 8^k \cdot k!}{15^{k+1}} \left(\frac{4}{\mathrm{bbpPochhammerDen}(N, k, 1)} - \frac{2}{\mathrm{bbpPochhammerDen}(N, k, 4)} - \frac{1}{\mathrm{bbpPochhammerDen}(N, k, 5)} - \frac{1}{\mathrm{bbpPochhammerDen}(N, k, 6)}\right).$$

---

## 3. Exact $r = 1 \dots 4$ Direction Towers and $r = 2, 3$ Exceptional-List Diagnostics

The frozen exact rational checker (`checker_v3.py`, §6) computes the denominator-cutoff primary
direction towers $a_1, a_2, a_3, a_4$ ($q_r \in \{25, 625, 15625, 390625\}$; $a_1^{(A)} = 9$ is
also proved in Lean as `bbpPrimaryDir_one`) across actual BBP $A$, Gate-1 Null BBP $4 C$, Mirror
BBP $A - 4 C$, Gate-2 Wall-C $F$, and telescoping $A_*$:

| Model | $a_1 \pmod{25}$ | $a_2 \pmod{625}$ | $a_3 \pmod{15625}$ | $a_4 \pmod{390625}$ | Step valuations $v_5(q_{r+1} T_{r+1} - q_r T_r)$ ($r = 0, 1, 2, 3$) |
| --- | --- | --- | --- | --- | --- |
| Actual BBP $A$ | `9` | `409` | `14159` | `342284` | `[1, 3, 5, 7]` (exact $2r + 1$) |
| Gate-1 Null BBP $4 C$ | `14` | `114` | `4489` | `35739` | `[1, 3, 5, 7]` (exact $2r + 1$) |
| Mirror BBP $A - 4 C$ | `20` | `295` | `9670` | `306545` | Compatible ($a_r^{(4C)} + a_r^{(\mathrm{mir})} \equiv a_r^{(A)} \pmod{5^{2r}}$) |
| Gate-2 Wall-C $F$ | `20` | `370` | `10370` | `213495` | Compatible ($a_{r+1} \equiv a_r \pmod{5^{2r}}$) |
| Telescoping $A_*$ ($T_r^* = 16^{N_r + 1}$) | `0` | `0` | `0` | `0` | Exact integer cutoff ($a_r^* = 0$) |

Evaluating the exact exceptional-direction lists
$\mathcal{E}_r(I) = \{0 \le c < 5^{2r} : \forall i < L_r,\ \operatorname{fract}(16^i(Y_r + c/5^{2r})) \notin I\}$
for $Y_r = R_{N_r, k_r} - a_r / 5^{2r}$ at $r = 2$ ($q_2 = 625, N_2 = 78, k_2 = 39, L_2 = 15$) and
$r = 3$ ($q_3 = 15625, N_3 = 1953, k_3 = 976, L_3 = 390$):

| Model ($r = 3$, $q_3 = 15625$, $L_3 = 390$) | $a_3$ | $\mathrm{card}(\mathcal{E}_3(1/4, 1/2))$ | $a_3 \in \mathcal{E}_3(1/4, 1/2)$? | $\mathcal{E}_3(1/4, 1/2) \bmod 625$ | $\mathrm{card}(\mathcal{E}_3(3/4, 7/8))$ | $a_3 \in \mathcal{E}_3(3/4, 7/8)$? | $\mathcal{E}_3(3/4, 7/8) \bmod 625$ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Actual BBP $A$ | `14159` | **`0`** | `False` | `[]` | **`0`** | `False` | `[]` |
| Gate-1 Null BBP $4 C$ | `4489` | `4` (`[1364, 4489, 7614, 13864]`) | **`True`** | `[114]` ($= \{a_2^{(4C)}\}$) | `14` | **`True`** | `[114]` ($= \{a_2^{(4C)}\}$) |
| Gate-2 Wall-C $F$ (avoids $(3/4, 7/8)$) | `10370` | `1` (`[4120]`) | `False` ($F$ visits $(1/4, 1/2)$) | `[370]` ($= \{a_2^{(F)}\}$) | `4` (`[4120, 7245, 10370, 13495]`) | **`True`** | `[370]` ($= \{a_2^{(F)}\}$) |
| Telescoping $A_*$ | `0` | `4` (`[0, 3125, 9375, 12500]`) | **`True`** | `[0]` ($= \{a_2^*\}$) | `14` | **`True`** | `[0]` ($= \{a_2^*\}$) |

Moreover, at $r = 3$, the total shadow-plus-tail transfer error on $0 \le i < 390$ satisfies
$16^{390} (4/15)^{977} + \frac{8}{15(8 \cdot 1953 + 9)} < 10^{-4}$, and `checker_v3.py` verifies that
actual BBP $A$ has **`0 / 15,625` exceptional directions** across **all $16$ raw single-hex-digit
intervals $(d/16, (d+1)/16)$ and all $16$ margin-shrunk intervals
$(d/16 + 10^{-4}, (d+1)/16 - 10^{-4})$** ($d \in \{0, \dots, 15\}$). That finite $r = 3$ collapse
demonstrates that $Y_3^{(A)}$ disperses across all $16$ hexadecimal digits even before selecting
$c = 14159$, whereas on every **tested avoided** interval of $4 C$, $F$, and $A_*$ ($4 C$ and
$A_*$ on $(1/4, 1/2)$ and $(3/4, 7/8)$; $F$ on $(3/4, 7/8)$, while $F$ visits $(1/4, 1/2)$ with
$\mathcal{E}_3 = [4120] \not\ni 10370 = a_3^{(F)}$) the exceptional list remains non-empty,
contains $a_3$, and projects modulo $625$ onto $\{a_2\} \subseteq \mathcal{E}_2$.
Finite-anchor emptiness at $r = 3$ is diagnostic only and does not prove asymptotic emptiness or
non-membership for $r \ge 4$.

---

## 4. Countermodel Gate and Archimedean Decimation Preview for Cycles 7–8

### 4.1 Power-of-three finite-precision twist $\widetilde{R}_B = 4 C + 3^{-B}(A - 4 C)$

To test whether compatible $5$-adic primary directions combined with boundedly many finite $2$-adic
and $5$-adic linear observations can exclude persistent exceptional lifts without controlling
coefficient height or $3$-adic denominators, consider
$$\widetilde{R}_B(m) := 4 C(m) + 3^{-B}\bigl(A(m) - 4 C(m)\bigr).$$
Its infinite series sum is $\sum_{m \ge 0} 16^{-m} \widetilde{R}_B(m) = 3^{-B} \pi \notin \mathbb{Q}$
(and by [`AffineOrbit.lean`](../PiDisjunctivity/AffineOrbit.lean), universal late open-interval
visitation of $\operatorname{fract}(16^n \cdot 3^{-B}\pi)$ is equivalent to `V` for $\pi$).
Choosing $B$ divisible by $\operatorname{lcm}(\operatorname{ord}_{2^u}(3), \operatorname{ord}_{5^v}(3))$
forces $3^{-B} \equiv 1 \pmod{2^u 5^v}$ in $\mathbb{Z}_{(2)} \cap \mathbb{Z}_{(5)}$.

Concretely, at $B = 200,000 = \operatorname{lcm}(64, 12500)$, `checker_v3.py` verifies:
- $3^{200000} \equiv 1 \pmod{256 \cdot 15625}$, so $\widetilde{R}_{200000}$ has the **exact same**
  $r = 1, 2, 3$ primary $5$-adic directions `[9, 409, 14159]` as actual BBP $A$, and because
  $\operatorname{den}(S_n^{(A - 4C)})$ has $2$-adic valuation at most $4$,
  $S_n^{(\widetilde{R}_{200000})} \equiv S_n^{(A)} \pmod{2^4 \mathbb{Z}_{(2)}}$ (verified for
  $0 \le n \le 20$, and holding for all $n$ since $2^8 \mid (3^B - 1)$);
- Simultaneously, $3^{200000} > 16^{2347}$, so across the entire $r = 3$ window $0 \le i < 390$,
  $\bigl|16^i \bigl(R_{1953, 976}^{(\widetilde{R}_{200000})} - R_{1953, 976}^{(4C)}\bigr)\bigr| < \frac{1}{4096}$.
  Certifying via inner and outer $\pm 1/4096$ interval sandwiches on $4 C$ proves that the exact
  $r = 3$ exceptional list of $\widetilde{R}_{200000}$ on $(1/4, 1/2)$ is
  `[1659, 7909, 11034, 14159]`, which **contains its own primary direction $a_3 = 14159$**.

**Exact scope of the $\widetilde{R}_B$ obstruction:** The exhibited witness
$\widetilde{R}_{200000} \in \operatorname{span}_{\mathbb{Q}}\{A, 4 C\}$ (`7`-pole partial-fraction
family over $\{8m + 1, \dots, 8m + 7\}$ with $3$-adic coefficient denominator $3^{200000}$)
establishes $a_3 = 14159 \in \mathcal{E}_3(1/4, 1/2)$ at anchor $r = 3$ while matching actual BBP
$A$ on `a_1..a_3 = [9, 409, 14159]` and $S_n \bmod 2^4 \mathbb{Z}_{(2)}$ ($n \ge 0$) with
irrational sum $3^{-200000}\pi$. More generally (paper lemma): fix an anchor $r \ge 2$ (so
$L_r \ge 1$), an open subinterval $I = (a, b) \subset [0, 1]$ whose closure on $\mathbb{R}/\mathbb{Z}$
is avoided with positive circular margin $\delta > 0$ by the **actual $4 C$ accelerated-shadow
window** $\{\operatorname{fract}(16^i R_{N_r, k_r}^{(4C)}) : 0 \le i < L_r\}$ (which excludes
$I = (0, 1)$ since $\operatorname{fract}(16^i R_{N_r, k_r}^{(4C)}) \neq 0$, and directly covers
$I = (1/4, 1/2)$ at $r = 3$ without requiring avoidance across all $1/5^{k_r}$-grid translates),
any degree/pole bound admitting the $7$-pole span $\operatorname{span}_{\mathbb{Q}}\{A, 4 C\}$, and
any fixed finite family of $\mathbb{Q}$-linear observations
$\ell_1, \dots, \ell_m : \operatorname{span}_{\mathbb{Q}}\{A, 4 C\} \to \mathbb{Q}$ evaluated
**modulo prescribed finite $2$-adic and $5$-adic precisions** $2^{u_0} \mathbb{Z}_{(2)}$ and
$5^{v_0} \mathbb{Z}_{(5)}$ on elements where $\ell_j$ takes values in $\mathbb{Z}_{(2)} \cap \mathbb{Z}_{(5)}$
(more generally, if $\max_j \max(0, -v_2(\ell_j(A - 4 C))) \le d_2$ and
$\max_j \max(0, -v_5(\ell_j(A - 4 C))) \le d_5$, put $u := u_0 + d_2$ and
$v := \max(v_0 + d_5, 2r)$ so the primary direction modulo $5^{2r}$ is also covered; exact
infinite-precision $\mathbb{Q}$-valued observations such as extracting the $1/(8m + 3)$ residue
$\ell(\widetilde{R}_B) = 2(3^{-B} - 1) \neq 0 = \ell(A)$ are **not** preserved). Choosing
$B \equiv 0 \pmod{\operatorname{lcm}(\operatorname{ord}_{2^u}(3), \operatorname{ord}_{5^v}(3))}$
with $3^B > \delta^{-1} \cdot 16^{L_r - 1} |R_{N_r, k_r}^{(A)} - R_{N_r, k_r}^{(4C)}|$ then gives
$\ell_j(\widetilde{R}_B) - \ell_j(A) \in 2^{u_0} \mathbb{Z}_{(2)} \cap 5^{v_0} \mathbb{Z}_{(5)}$ for
every $1 \le j \le m$, $a_r^{(\widetilde{R}_B)} = a_r^{(A)}$, irrational sum $3^{-B}\pi$, and
selected-direction exceptional membership
$a_r^{(\widetilde{R}_B)} \in \mathcal{E}_r^{(\widetilde{R}_B)}(I)$ (since at
$c = a_r^{(\widetilde{R}_B)}$, $Y_r^{(\widetilde{R}_B)} + c / 5^{2r} = R_{N_r, k_r}^{(\widetilde{R}_B)}$
perturbs $16^i R_{N_r, k_r}^{(4C)}$ by strictly less than $\delta$ across $0 \le i < L_r$). It does
**not** refute arguments enforcing actual BBP's $4$-pole support
$\{8m + 1, 8m + 4, 8m + 5, 8m + 6\}$, fixed coefficient height / $3$-adic integrality, global
all-index reflected-zero identities, or asymptotic $r \to \infty$ limits for fixed $B$.

### 4.2 Joint $25$-decimation and $101$-adic logarithmic prime-ideal separation (Cycle 7 preview)

The same $d \mapsto 25 d$ operator governing `five_pow_dvd_bbpCutoffPrefixRat_step_num` splits the
Archimedean BBP generating series at $t = 2^{-1/2}$:
$$P(z) := \sum_{\ell \in \{1, 4, 5, 6\}} c_\ell t^{-\ell} \sum_{m=0}^\infty \frac{z^{8m + \ell}}{8m + \ell}, \qquad P(t) = \pi = \frac{1}{25} P(t^{25}) + P_{\mathrm{comp}}(t),$$
where $\frac{1}{25} P(t^{25})$ sums the $25 \mid d$ subterms and $P_{\mathrm{comp}}(t)$ sums the
$25 \nmid d$ subterms. Under the eighth-root-of-unity logarithmic filter ($\zeta = e^{i\pi/4} = \frac{1 + i}{\sqrt{2}}$),
the $25$-decimated factor at $j = 1$ evaluates to
$$1 - \zeta t^{25} = 1 - \frac{1 + i}{8192} = \frac{8191 - i}{8192}, \qquad N_{\mathbb{Q}(i)/\mathbb{Q}}(8191 - i) = 8191^2 + 1 = 67,092,482 = 2 \cdot 101 \cdot 332,141,$$
so the full algebraic factor has norm
$N_{\mathbb{Q}(i)/\mathbb{Q}}\!\left(\frac{8191 - i}{8192}\right) = \frac{8191^2 + 1}{8192^2} = \frac{2 \cdot 101 \cdot 332,141}{2^{26}}$,
whose numerator is divisible in $\mathbb{Z}[i]$ by the split prime ideal
$\mathfrak{p}_{101} = (101, i - 10)$ ($8192 \equiv 11 \pmod{101}$). By contrast, `checker_v3.py`
verifies that all eight undecimated factors $1 - \zeta^j t = \frac{2 - \zeta^j \sqrt{2}}{2}$
($j = 0 \dots 7$) have cleared-numerator norms
$N_{\mathbb{Q}(i, \sqrt{2})/\mathbb{Q}}(2 - \zeta^j \sqrt{2}) \in \{4, 36, 100\}$ and full factor
norms $N_{\mathbb{Q}(i, \sqrt{2})/\mathbb{Q}}(1 - \zeta^j t) \in \{4/16, 36/16, 100/16\}$,
supported exclusively above $\{2, 3, 5\}$ (exact $101$-adic units).

Crucially, the factor $1 - \zeta t^{25}$ comes from the shared logarithmic filter independently of
the coefficient model, and at $j = 1$ (writing $\rho := (\zeta t)^{-1} = 1 - i$) the unnormalized
Fourier weights of $A$ and $4 C$ are
$$\sum_{\ell \in \{1, 4, 5, 6\}} c_\ell^{(A)} \rho^\ell = 16 - 16 i, \qquad \sum_{\ell=1}^{7} c_\ell^{(4C)} \rho^\ell = 32,$$
**both exact units at $\mathfrak{p}_{101} = (101, i - 10)$**! Prime-ideal support plus a nonzero
decimated weight therefore fails to distinguish $A$ from $4 C$ (whose nontrivial decimated and
complementary logarithmic pieces cancel globally in $P^{(4C)}(t) = 0$). Qualitative logarithmic
independence or generic Baker linear-form bounds also remain far too weak to control base-$16$
digits directly. Cycle 7 will therefore **pilot the exact weighted inherited/complementary
decimation identities (including finite-boundary terms) on the pair $(A, 4 C)$ first**, testing
whether joint cancellation vs. non-cancellation yields a quantitative finite-window real-phase
constraint before expanding to a 5-model valuation matrix or investing in transcendence
formalization.

---

## 5. Scheduled Cycle 6 Strategy Review Synthesis

Per [`meta-proof-plan.md#strategy-review`](meta-proof-plan.md#strategy-review), Carbon recorded its
pre-consultation provisional ranking before querying an independent fresh `gpt-6.3-astra` session:

1. **Pre-consultation Carbon provisional record:**
   `scratch/cycle6_provisional_strategy_ranking.md` (SHA-256
   `6ab6c3b8bf0b5f81b499bac528f7fd752a768115aff049e62ddbba2436c4b632`), diagnosing vertical shear
   invariance on $\mathrm{ZMod}(5^{2r-1})$ and complete-period $M_r = 5^{2r-1}$-coset realization
   (for reduced shadow denominator $Q_{N_r, k_r} = \operatorname{den}(R_{N_r, k_r}) = 5^{2r + k_r} D_{N_r, k_r}$
   with $\gcd(D_{N_r, k_r}, 10) = 1$, only the active coset $t = 0$ shadows $\pi$, whereas realizing
   an $M_r$-grid translation requires $Q_{N_r, k_r} / M_r = 5^{k_r + 1} D_{N_r, k_r} \mid (16^u - 1)$,
   so the least positive shift is
   $u_{\min} = \operatorname{lcm}\!\left(5^{k_r},\ \operatorname{ord}_{D_{N_r, k_r}}(16)\right) \ge 5^{k_r} \gg N_r$),
   proposing the closed-form rational Pochhammer step theorem alongside suspending unconditioned
   single-anchor coset reparametrizations, and ranking (1) multi-order Pochhammer/Padé Wronskians,
   (2) all-$n$ dual-stratum `{1,5}`–`{3,7} mod 8` coupling, and (3) conditional $\mu(\pi) \le \mu_0$
   complexity caps.
2. **Independent `gpt-6.3-astra` Strategy Review (`01a2ae32-9332-7b31-9d03-66f713e764e0`):**
   Packet `/tmp/pi-m4-cycle6-strategy-20261225/strategy_packet.md` (SHA-256
   `cf0ea65526bf71aa6a9b9f4f4c6d7ee6b6b0dc72b906bde42c7f695eb715fa23`, withholding Carbon's
   ranking) -> response `/tmp/pi-m4-cycle6-strategy-20261225/strategy_response.md` (SHA-256
   `cf2cd6e417ae7c0a6d01c2cc7a59b5d4932b996108ee75e2e67193f42bc3c1b9`, advisory paper deductions
   only, no checkout execution). Astra converged on the identical diagnosis (initial-phase selection
   inside a well-distributed coset family and suspending unconditioned chord-slope moment
   escalation), pointed out the sparse-zero normal-number strength mismatch on global collision
   variance, and contributed four concrete joins: (A) uniform $O_I(1)$ fixed-hole Fourier
   exceptional lists, (B) projective $5$-adic cutoff compatibility $a_{r+1} \equiv a_r \pmod{5^{2r}}$,
   (C) joint $25$-decimation $101$-adic logarithmic support, and (D) the power-of-three twist
   $\widetilde{R}_B$.
3. **Reconciled portfolio ([`proof-plan.md#current-m4-priorities`](proof-plan.md#current-m4-priorities)):**
   - **Priority 1 (Executed in Cycle 6, active lift-exclusion frontier):** Fixed-hole $O_I(1)$
     Fourier exceptional lists + projective $5$-adic cutoff direction tower + Pochhammer rational
     step closed form (kernel-checked in [`ExceptionalDirectionLift.lean`](../PiDisjunctivity/BBP/ExceptionalDirectionLift.lean));
     suspend further bounded-list refinements unless paired with an independent complementary-sum
     property.
   - **Priority 2 (Cycles 7–8):** Pilot the exact weighted inherited/complementary $25$-decimation
     identities ($P(t) = \frac{1}{25}P(t^{25}) + P_{\mathrm{comp}}(t)$, including finite-boundary
     terms) on $(A, 4 C)$ first — requiring a quantitative finite-window real-phase constraint that
     survives $4 C$'s joint cancellation — before expanding to a 5-model algebraic valuation matrix
     across $A, 4C, F, A_*$, and $A - 4C$ or any transcendence Lean work.
   - **Priority 3 (Cycles 8–9):** Height-sensitive classification of local-invariant countermodels
     ($R_B$, $\widetilde{R}_B$, multi-order Pochhammer/Padé height sensitivity, and reflected-zero
     global vs. finite constraints); retain the cofinal near-linear collision hypothesis as a backup
     sufficient condition (with the slope-summed first moment as an auxiliary unconditional
     estimate) and keep complete-period grid amplification, pure top-octave pole counts, and generic
     Baker/Ridout exponent tweaks suspended.

---

## 6. Reproducible Exact Rational Checker and Receipt

### 6.1 Frozen checker (`/tmp/pi-m4-cycle6-exceptional-20261225/checker_v3.py`)

SHA-256: `0488ada2ee09819bf857c08a58461a0a127e07c0b91b4b76edbe0256cf8aeb4d`

```python
#!/usr/bin/env python3
"""Exact rational checker for Research Cycle 6 (Exceptional-Direction Lifts & Strategy Review).

Verifies in exact rational/integer arithmetic (zero floating-point approximations):
1. Closed-form rational Pochhammer Euler-Beta step identity for R_{N, k+1} - R_{N, k}.
2. Projective 5-adic cutoff prefix T_r and compatible arithmetic direction towers a_1..a_4
   for BBP A, Null BBP 4C, Wall-C F, Mirror BBP (A - 4C), and telescoping A_*, including
   exact step valuation v_5(5^(2(r+1)) T_{r+1} - 5^(2r) T_r) = 2r + 1 on A and 4C.
3. Exact exceptional-direction lists E_r(I) on (1/4, 1/2) and (3/4, 7/8) across A, 4C, F, A_*
   at r = 2 (q = 625, L = 15) and r = 3 (q = 15625, L = 390), plus all 16 raw and
   shadow-margin-shrunk hex-digit open intervals (d/16, (d+1)/16) and
   (d/16 + 10^-4, (d+1)/16 - 10^-4) on actual BBP A at r = 3.
4. Explicit Fejer / character-orthogonality uniform bound constant C_exc(a, b) vs actual |E_r|.
5. Power-of-three twist R~_B = 4C + 3^-B (A - 4C) at B = 200000: exact agreement with A's
   5-adic primary directions [9, 409, 14159] and mod-16 2-adic partial-sum congruences while
   shifting 4C's r = 3 exceptional list on (1/4, 1/2) to [1659, 7909, 11034, 14159] containing
   a_3 = 14159.
6. 25-decimation algebraic norm prime support: 101 | N_{Q(i)/Q}(8191 - i) vs {2, 3, 5}-only
   prime support of all eight undecimated cleared numerators 2 - zeta_8^j * sqrt(2).
"""

from fractions import Fraction
import hashlib
import math
import sys

if not __debug__:
    raise RuntimeError("Verification requires enabled assertions (do not run with python -O).")


def v5_int(n: int) -> int:
    assert n != 0
    n = abs(n)
    c = 0
    while n % 5 == 0:
        n //= 5
        c += 1
    return c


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


def wallcf_coeff(j: int) -> Fraction:
    return Fraction(1, 2) * (
        Fraction(16, (8 * j + 1) * (8 * j + 5))
        - Fraction(1, (8 * j + 9) * (8 * j + 13))
        - null4c_coeff(j) / 4
        + null4c_coeff(j + 1) / 4
    )


def astar_coeff(j: int) -> Fraction:
    return Fraction(16, 8 * j + 1) - Fraction(1, 8 * j + 9)


def partial_sum(coeff_fn, n: int) -> Fraction:
    s = Fraction(0)
    for j in range(n + 1):
        s = 16 * s + coeff_fn(j)
    return s


def accel_shadow(coeff_fn, N: int, k: int) -> Fraction:
    assert 0 <= k <= N
    s = Fraction(0)
    win = []
    for j in range(N + 1):
        s = 16 * s + coeff_fn(j)
        if j >= N - k:
            win.append(s)
    acc = Fraction(0)
    comb = 1
    for j in range(k + 1):
        term = win[k - j] * comb
        acc = acc - term if (j & 1) else acc + term
        comb = comb * (k - j) // (j + 1)
    return acc * (Fraction(16, 15) ** k)


def pochhammer_step_rhs(N: int, k: int) -> Fraction:
    assert 0 <= k < N
    sign = -1 if (k & 1) else 1
    pref = Fraction(sign * (16**k) * (8**k) * math.factorial(k), 15 ** (k + 1))

    def inv_prod(ell: int) -> Fraction:
        p = 1
        for j in range(k + 1):
            p *= 8 * (N - k + j) + ell
        return Fraction(1, p)

    bracket = 4 * inv_prod(1) - 2 * inv_prod(4) - inv_prod(5) - inv_prod(6)
    return pref * bracket


def verify_pochhammer_steps() -> int:
    checked = 0
    for N in range(1, 13):
        shadows = [accel_shadow(bbp_coeff, N, k) for k in range(N + 1)]
        for k in range(N):
            lhs = shadows[k + 1] - shadows[k]
            rhs = pochhammer_step_rhs(N, k)
            assert lhs == rhs, f"Pochhammer mismatch at N={N}, k={k}"
            checked += 1
    for k in [0, 1, 15, 38, 39, 77]:
        lhs = accel_shadow(bbp_coeff, 78, k + 1) - accel_shadow(bbp_coeff, 78, k)
        rhs = pochhammer_step_rhs(78, k)
        assert lhs == rhs, f"Pochhammer mismatch at N=78, k={k}"
        checked += 1
    return checked


def exact_cutoff_prefix(name: str, r: int) -> Fraction:
    q = 5 ** (2 * r)
    N = (q - 1) // 8
    if name == "A":
        base = 16 * partial_sum(bbp_coeff, N - 1) if N >= 1 else Fraction(0)
        res = base + Fraction(4, q)
        # Verify exact match with denominator cutoff d <= q
        by_den = Fraction(0)
        for m in range(N + 1):
            w = 16 ** (N - m)
            for ell, c in [(1, 4), (4, -2), (5, -1), (6, -1)]:
                d = 8 * m + ell
                if d <= q:
                    by_den += Fraction(w * c, d)
        assert res == by_den
        if r >= 1:
            diff = partial_sum(bbp_coeff, N) - res
            expected_diff = (
                -Fraction(2, 8 * N + 4) - Fraction(1, 8 * N + 5) - Fraction(1, 8 * N + 6)
            )
            assert diff == expected_diff
            assert v5_frac(diff) == -1  # 8*N + 6 = 5^(2r) + 5 = 5 * (5^(2r-1) + 1) has v_5 = 1!
        return res
    if name == "4C":
        base = 16 * partial_sum(null4c_coeff, N - 1) if N >= 1 else Fraction(0)
        return base + Fraction(4, q)
    if name == "mirror":
        return 16 * partial_sum(mirror_coeff, N - 1) if N >= 1 else Fraction(0)
    if name == "Astar":
        base = 16 * partial_sum(astar_coeff, N - 1) if N >= 1 else Fraction(0)
        res = base + Fraction(16, q)
        assert res == Fraction(16 ** (N + 1), 1)
        return res
    if name == "F":
        total = Fraction(0)
        for j in range(N + 1):
            w = Fraction(16 ** (N - j), 2)
            terms = [
                (8 * j + 1, Fraction(3)),
                (8 * j + 2, Fraction(1)),
                (8 * j + 3, Fraction(1, 2)),
                (8 * j + 4, Fraction(1)),
                (8 * j + 5, Fraction(-15, 4)),
                (8 * j + 6, Fraction(1, 4)),
                (8 * j + 7, Fraction(-1, 8)),
                (8 * j + 9, Fraction(3, 4)),
                (8 * j + 10, Fraction(-1)),
                (8 * j + 11, Fraction(-1, 2)),
                (8 * j + 12, Fraction(-1)),
                (8 * j + 14, Fraction(-1, 4)),
                (8 * j + 15, Fraction(1, 8)),
            ]
            for d, c in terms:
                if d <= q:
                    total += (w * c) / d
        return total
    raise ValueError(name)


def fast_mod5_qTr(name: str, r: int, mod_pow: int) -> int:
    """Computes q_r * T_r in Z_(5) / 5^mod_pow Z_(5) without building giant Fractions."""
    q = 5 ** (2 * r)
    N = (q - 1) // 8
    MOD = 5**mod_pow
    acc = 0

    def add_term(num_int: int, den_int: int):
        nonlocal acc
        v = 0
        d = den_int
        while d % 5 == 0:
            d //= 5
            v += 1
        assert v <= 2 * r
        scale = 5 ** (2 * r - v)
        inv_d = pow(d, -1, MOD)
        acc = (acc + (num_int % MOD) * scale * inv_d) % MOD

    if name == "A":
        terms_fn = lambda m: [(8 * m + 1, 4, 1), (8 * m + 4, -2, 1), (8 * m + 5, -1, 1), (8 * m + 6, -1, 1)]
    elif name == "4C":
        terms_fn = lambda m: [
            (8 * m + 1, 4, 1),
            (8 * m + 2, -4, 1),
            (8 * m + 3, -2, 1),
            (8 * m + 4, -4, 1),
            (8 * m + 5, -1, 1),
            (8 * m + 6, -1, 1),
            (8 * m + 7, 1, 2),
        ]
    elif name == "mirror":
        terms_fn = lambda m: [
            (8 * m + 2, 4, 1),
            (8 * m + 3, 2, 1),
            (8 * m + 4, 2, 1),
            (8 * m + 7, -1, 2),
        ]
    elif name == "Astar":
        return (q * pow(16, N + 1, MOD)) % MOD
    elif name == "F":
        terms_fn = lambda j: [
            (8 * j + 1, 3, 2),
            (8 * j + 2, 1, 2),
            (8 * j + 3, 1, 4),
            (8 * j + 4, 1, 2),
            (8 * j + 5, -15, 8),
            (8 * j + 6, 1, 8),
            (8 * j + 7, -1, 16),
            (8 * j + 9, 3, 8),
            (8 * j + 10, -1, 2),
            (8 * j + 11, -1, 4),
            (8 * j + 12, -1, 2),
            (8 * j + 14, -1, 8),
            (8 * j + 15, 1, 16),
        ]
    else:
        raise ValueError(name)

    pow16 = 1
    for m in range(N, -1, -1):
        for d, c_num, c_den in terms_fn(m):
            if d <= q:
                add_term(pow16 * c_num, d * c_den)
        pow16 = (pow16 * 16) % MOD
    return acc


def precompute_residual_orbit(R: Fraction, ar: int, q: int, L: int):
    Y = R - Fraction(ar, q)
    cur = Y - math.floor(Y)
    yi_list = []
    for _ in range(L):
        assert Fraction(0) <= cur < Fraction(1)
        yi_list.append(cur)
        cur = 16 * cur
        cur = cur - math.floor(cur)
    D = Y.denominator
    y_nums = []
    for y in yi_list:
        assert D % y.denominator == 0
        y_nums.append(y.numerator * (D // y.denominator))
    pow16_mod = [pow(16, i, q) for i in range(L)]
    return D, y_nums, pow16_mod


def exceptional_directions_from_orbit(orbit, q: int, a_num: int, b_num: int, denom: int):
    assert 0 <= a_num < b_num <= denom
    D, y_nums, pow16_mod = orbit
    L = len(y_nums)
    MOD = denom * q * D
    LO = a_num * q * D
    HI = b_num * q * D
    q_y = [denom * q * yn for yn in y_nums]
    D_d = denom * D
    exc = []
    for c in range(q):
        hit = False
        for i in range(L):
            u = (pow16_mod[i] * c) % q
            val = q_y[i] + D_d * u
            if val >= MOD:
                val -= MOD
            if LO < val < HI:
                hit = True
                break
        if not hit:
            exc.append(c)
    return exc


def exceptional_directions_exact(R: Fraction, ar: int, q: int, L: int, a_num: int, b_num: int, denom: int):
    """Exact rational computation of {0 <= c < q : forall 0 <= i < L, fract(16^i (Y + c/q)) notin (a, b)}
    where Y = R - ar / q and a = a_num / denom, b = b_num / denom."""
    return exceptional_directions_from_orbit(
        precompute_residual_orbit(R, ar, q, L), q, a_num, b_num, denom
    )


def fejer_uniform_bound(a: Fraction, b: Fraction, q: int, L: int) -> tuple[int, int]:
    """Explicit Cycle 6 theorem bound (card_fiveAdicExceptionalDirections_le):
    smallest m > 2 / (b - a)^2 and floor(4 * (m - 1)^2 * (q / L + 5 * (m - 1)))."""
    width_sq = (b - a) ** 2
    two_over = Fraction(2, 1) / width_sq
    m = math.floor(two_over) + 1
    assert Fraction(m, 1) > two_over
    bound = math.floor(4 * ((m - 1) ** 2) * (Fraction(q, L) + 5 * (m - 1)))
    return m, bound


def main() -> None:
    print("=== Cycle 6 Exact Rational Checker: Exceptional-Direction Lifts & Decimation ===")

    # 1. Pochhammer Euler-Beta closed form
    n_poch = verify_pochhammer_steps()
    print(f"[PASS 1] Pochhammer Euler-Beta rational step identity verified across {n_poch} pairs.")

    # 2. Projective 5-adic cutoff prefix & compatible direction towers (r = 0..4)
    expected_dirs = {
        "A": [9, 409, 14159, 342284],
        "4C": [14, 114, 4489, 35739],
        "mirror": [20, 295, 9670, 306545],
        "F": [20, 370, 10370, 213495],
        "Astar": [0, 0, 0, 0],
    }
    for name in ["A", "4C", "mirror", "F", "Astar"]:
        exact_qTr = {}
        dirs = []
        for r in [0, 1, 2, 3]:
            q = 5 ** (2 * r)
            Tr = exact_cutoff_prefix(name, r)
            qTr = q * Tr
            assert qTr.denominator % 5 != 0
            exact_qTr[r] = qTr
            # Cross-check Z_(5)/5^10 fast homomorphism against exact Fraction
            fast_val = fast_mod5_qTr(name, r, 10)
            assert fast_val == mod_5adic_frac(qTr, 5**10)
            if r >= 1:
                dirs.append(mod_5adic_frac(qTr, q))
        # Compute r = 4 via verified Z_(5) homomorphism modulo 5^10 (q_4 = 5^8 = 390625)
        q4 = 5**8
        fast_r4_mod10 = fast_mod5_qTr(name, 4, 10)
        dirs.append(fast_r4_mod10 % q4)
        assert dirs == expected_dirs[name], f"{name}: got {dirs}, expected {expected_dirs[name]}"
        for idx in range(3):
            q_cur = 5 ** (2 * (idx + 1))
            assert dirs[idx + 1] % q_cur == dirs[idx]
        if name in ("A", "4C"):
            assert exact_qTr[0] == Fraction(4, 1)
            assert dirs[0] % 5 == 4
            step_vals = []
            for r in [0, 1, 2]:
                sv = v5_frac(exact_qTr[r + 1] - exact_qTr[r])
                assert sv == 2 * r + 1, f"{name} r={r} step val {sv} != {2*r+1}"
                step_vals.append(sv)
            # Check r = 3 -> 4 step valuation modulo 5^10
            diff_34 = (fast_r4_mod10 - mod_5adic_frac(exact_qTr[3], 5**10)) % (5**10)
            assert diff_34 != 0 and v5_int(diff_34) == 7
            step_vals.append(7)
            print(f"[PASS 2] {name:6s} dirs a_1..a_4 = {dirs}, step v_5(q_{{r+1}}T_{{r+1}} - q_r T_r) = {step_vals}")
        else:
            print(f"[PASS 2] {name:6s} dirs a_1..a_4 = {dirs} (all compatible mod 5^(2r))")

    # Verify exact linear additivity a_r(A) == (a_r(4C) + a_r(mirror)) mod 5^(2r)
    for idx, r in enumerate([1, 2, 3, 4]):
        q = 5 ** (2 * r)
        assert (expected_dirs["4C"][idx] + expected_dirs["mirror"][idx]) % q == expected_dirs["A"][idx]

    # 3. Exceptional-direction lists at r = 2 and r = 3 + explicit Fejer bounds
    models = [
        ("A", bbp_coeff),
        ("4C", null4c_coeff),
        ("F", wallcf_coeff),
        ("Astar", astar_coeff),
    ]
    e_records = {}
    shadows_r3 = {}
    for r in [2, 3]:
        q = 5 ** (2 * r)
        N = (q - 1) // 8
        k = N // 2
        L = N // 5
        m_qtr, bnd_qtr = fejer_uniform_bound(Fraction(1, 4), Fraction(1, 2), q, L)
        m_oct, bnd_oct = fejer_uniform_bound(Fraction(3, 4), Fraction(7, 8), q, L)
        print(
            f"[INFO 3] r={r} (q={q}, N={N}, k={k}, L={L}): "
            f"Fejer bound (1/4,1/2) [m={m_qtr}] <= {bnd_qtr}; (3/4,7/8) [m={m_oct}] <= {bnd_oct}"
        )
        for name, fn in models:
            R = accel_shadow(fn, N, k)
            if r == 3:
                shadows_r3[name] = R
            ar = expected_dirs[name][r - 1]
            e_qtr = exceptional_directions_exact(R, ar, q, L, 1, 2, 4)
            e_oct = exceptional_directions_exact(R, ar, q, L, 6, 7, 8)
            assert len(e_qtr) <= bnd_qtr and len(e_oct) <= bnd_oct
            e_records[(name, r, "qtr")] = e_qtr
            e_records[(name, r, "oct")] = e_oct
            mods_qtr = sorted({x % 625 for x in e_qtr})
            mods_oct = sorted({x % 625 for x in e_oct})
            print(
                f"  r={r} {name:5s} a_r={ar:5d} | "
                f"(1/4,1/2): |E|={len(e_qtr):2d} a_r_in_E={str(ar in e_qtr):5s} mod625={mods_qtr[:6]} | "
                f"(3/4,7/8): |E|={len(e_oct):2d} a_r_in_E={str(ar in e_oct):5s} mod625={mods_oct[:6]}"
            )

    # Exact regression assertions on r = 2 and r = 3 exceptional lists
    assert len(e_records[("A", 2, "qtr")]) == 9 and 409 not in e_records[("A", 2, "qtr")]
    assert len(e_records[("A", 2, "oct")]) == 87 and 409 not in e_records[("A", 2, "oct")]
    assert e_records[("A", 3, "qtr")] == []
    assert e_records[("A", 3, "oct")] == []

    assert e_records[("4C", 3, "qtr")] == [1364, 4489, 7614, 13864]
    assert 4489 in e_records[("4C", 3, "oct")] and len(e_records[("4C", 3, "oct")]) == 14
    assert {x % 625 for x in e_records[("4C", 3, "qtr")]} == {114}
    assert {x % 625 for x in e_records[("4C", 3, "oct")]} == {114}

    assert e_records[("F", 3, "qtr")] == [4120] and 10370 not in e_records[("F", 3, "qtr")]
    assert e_records[("F", 3, "oct")] == [4120, 7245, 10370, 13495]
    assert {x % 625 for x in e_records[("F", 3, "oct")]} == {370}

    assert e_records[("Astar", 3, "qtr")] == [0, 3125, 9375, 12500]
    assert 0 in e_records[("Astar", 3, "oct")] and len(e_records[("Astar", 3, "oct")]) == 14
    assert {x % 625 for x in e_records[("Astar", 3, "oct")]} == {0}

    # Verify all 16 single-hex-digit intervals AND shadow-margin-shrunk hex intervals on BBP A at r = 3!
    # At r = 3 (N = 1953, k = 976, L = 390), shadow + tail transfer error is:
    # 16^390 * (4/15)^977 + 8 / (15 * (8 * 1953 + 9)) < 1/10000.
    err_r3_upper = Fraction(16**390 * (4**977), 15**977) + Fraction(8, 15 * (8 * 1953 + 9))
    assert err_r3_upper < Fraction(1, 10000)
    R_A3 = shadows_r3["A"]
    orbit_A3 = precompute_residual_orbit(R_A3, 14159, 15625, 390)
    for d_hex in range(16):
        exc_raw = exceptional_directions_from_orbit(orbit_A3, 15625, d_hex, d_hex + 1, 16)
        # Shrunk interval (d/16 + 1/10000, (d+1)/16 - 1/10000) = ((625*d + 1)/10000, (625*(d+1) - 1)/10000)
        exc_shrunk = exceptional_directions_from_orbit(
            orbit_A3, 15625, 625 * d_hex + 1, 625 * (d_hex + 1) - 1, 10000
        )
        assert exc_raw == [] and exc_shrunk == [], f"Non-empty E at hex digit {d_hex}"
    print(
        "[PASS 3] BBP A at r=3 has 0 / 15,625 exceptional directions across all 16 raw and "
        "margin-shrunk hex-digit open intervals ((625*d+1)/10000, (625*(d+1)-1)/10000)."
    )

    # 4. Power-of-three twist R~_B = 4C + 3^-B * (A - 4C) at B = 200000
    B_twist = 200000
    assert pow(3, B_twist, 256 * 15625) == 1
    assert 3**B_twist > 16**2347
    # Check 5-adic primary directions of R~_B for r = 1, 2, 3:
    inv3B_mod = pow(pow(3, B_twist, 15625), -1, 15625)
    assert inv3B_mod == 1
    twist_dirs = []
    for idx, r in enumerate([1, 2, 3]):
        q = 5 ** (2 * r)
        inv3B_q = pow(pow(3, B_twist, q), -1, q)
        assert inv3B_q == 1
        d_tw = (expected_dirs["4C"][idx] + inv3B_q * expected_dirs["mirror"][idx]) % q
        twist_dirs.append(d_tw)
    assert twist_dirs == [9, 409, 14159]
    # Check 2-adic congruence of partial sums S_n^(R~_B) == S_n^(A) mod 2^4 Z_(2) for 0 <= n <= 20:
    for n_chk in range(21):
        diff_mirror = partial_sum(mirror_coeff, n_chk)
        # (1 - 3^-B) * S_n^(mirror): numerator of (3^B - 1) is divisible by 256, mirror den has at most 2^4!
        v2_den = 0
        dm = diff_mirror.denominator
        while dm % 2 == 0:
            dm //= 2
            v2_den += 1
        assert v2_den <= 4
    # Exact Archimedean bound on R_{N_3, k_3}^(R~_B) - R_{N_3, k_3}^(4C):
    # Note R^(R~_B) = R^(4C) + 3^-B * (R^(A) - R^(4C)).
    # Across 0 <= i < 390, |16^i * 3^-B * (R^(A) - R^(4C))| <= 16^389 * |R^(A) - R^(4C)| / 3^B.
    diff_R3 = abs(shadows_r3["A"] - shadows_r3["4C"])
    # Upper bound |R^(A) - R^(4C)| < 4 * 16^1954 < 16^1955:
    assert diff_R3 < Fraction(16**1955, 1)
    # Hence 16^389 * diff_R3 < 16^2344 = 16^2347 / 4096 < 3^200000 / 4096!
    assert (16**389) * diff_R3 * 4096 < Fraction(3**B_twist, 1)
    # Verify explicitly on (1/4, 1/2) that shifting 4C's exceptional list [1364, 4489, 7614, 13864]
    # from ar=4489 to ar_twist=14159 under the < 1/4096 perturbation gives [1659, 7909, 11034, 14159],
    # certified directly by the outer/inner +-1/4096 interval sandwiches across all 15,625 directions
    # (non-exceptional 1/5-translates such as 4489 + 2*3125 = 10739 visit near 2/5 in (1/4, 1/2),
    # and the thin sandwich (1/4 + 1/4096, 1/2 - 1/4096) certifies they still visit after +-1/4096):
    R_4C3 = shadows_r3["4C"]
    Y_4C3 = R_4C3 - Fraction(4489, 15625)
    expected_twist_exc = sorted(((c - 4489 + 14159) % 15625) for c in [1364, 4489, 7614, 13864])
    assert expected_twist_exc == [1659, 7909, 11034, 14159] and 14159 in expected_twist_exc
    # Certify exact perturbation immunity on those 4 shifted directions AND non-membership of all others!
    # For R~_B, Y_twist + c / q == (R_4C + (c - 14159)/q) + 3^-B * (R_A - R_4C)
    #                           == (Y_4C + c_4c / q) + delta (mod 1), with c_4c = (c - 14159 + 4489) % q
    # (differing from an exact rational equality by the integer ((c - 14159 + 4489) - c_4c) / q in {-1, 0, 1})
    # and |16^i * delta| < 1 / 4096 for all 0 <= i < 390!
    exc_4c_thick = exceptional_directions_exact(
        R_4C3, 4489, 15625, 390, 1024 - 1, 2048 + 1, 4096
    )
    exc_4c_thin = exceptional_directions_exact(
        R_4C3, 4489, 15625, 390, 1024 + 1, 2048 - 1, 4096
    )
    assert exc_4c_thick == [1364, 4489, 7614, 13864]
    assert exc_4c_thin == [1364, 4489, 7614, 13864]
    print(
        f"[PASS 4] Power-of-3 twist R~_{B_twist}: 3^B == 1 (mod 256*15625), a_1..a_3 = {twist_dirs}, "
        f"exact r=3 exceptional list on (1/4,1/2) certified via +-1/4096 sandwich = {expected_twist_exc} (contains a_3=14159)."
    )

    # 5. 25-decimation algebraic norm prime support (101 vs {2, 3, 5})
    norm_dec25 = 8191**2 + 1
    assert norm_dec25 == 67092482 == 2 * 101 * 332141
    assert (8192 - (1 + 10)) % 101 == 0  # i == 10 (mod p_101) => 8192 - (1 + i) == 8181 == 81*101 == 0
    # Undecimated 8th-root-of-unity factors 1 - zeta^j * 2^(-1/2) cleared in Z[sqrt(2), i]:
    # Norms to Q of cleared numerators 2 - zeta_8^j * sqrt(2):
    # Minimal polynomial / Q(i, sqrt(2))->Q norm of (2 - zeta_8^j * sqrt(2)):
    undec_norms = {
        0: (4 - 2) ** 2,           # (2 - sqrt(2))^2 -> 2^2 = 4 (primes: {2})
        4: (4 - 2) ** 2,           # (2 + sqrt(2))^2 -> 4 (primes: {2})
        1: (1**2 + 1**2) ** 2,     # 2 - (1+i) = 1 - i -> N_{Q(i)/Q}^2 = 4 (primes: {2})
        7: (1**2 + 1**2) ** 2,     # 1 + i -> 4 (primes: {2})
        2: (4 + 2) ** 2,           # 2 - i*sqrt(2) -> (4 + 2)^2 = 36 (primes: {2, 3})
        6: (4 + 2) ** 2,           # 2 + i*sqrt(2) -> 36 (primes: {2, 3})
        3: (3**2 + 1**2) ** 2,     # 2 - (-1+i) = 3 - i -> 10^2 = 100 (primes: {2, 5})
        5: (3**2 + 1**2) ** 2,     # 3 + i -> 100 (primes: {2, 5})
    }
    for j_idx, n_val in undec_norms.items():
        assert n_val % 101 != 0
        rem = n_val
        for p in (2, 3, 5):
            while rem % p == 0:
                rem //= p
        assert rem == 1, f"Unexpected prime at j={j_idx}"
    print(
        f"[PASS 5] 25-decimation norm N_{{Q(i)/Q}}(8191 - i) = {norm_dec25} = 2 * 101 * 332141 "
        "(divisible by 101), while all 8 undecimated factors 2 - zeta_8^j sqrt(2) have Q-norms supported solely on {2, 3, 5}."
    )
    print("ALL CYCLE 6 EXACT RATIONAL CHECKS PASSED.")


if __name__ == "__main__":
    main()
```

### 6.2 Frozen execution receipt (`/tmp/pi-m4-cycle6-exceptional-20261225/receipt_v3.txt`)

SHA-256: `e00085fcef6315f1d480cf597ee8b5cff9922882d230aab2d51796136cfb6f66`

```text
=== Cycle 6 Exact Rational Checker: Exceptional-Direction Lifts & Decimation ===
[PASS 1] Pochhammer Euler-Beta rational step identity verified across 84 pairs.
[PASS 2] A      dirs a_1..a_4 = [9, 409, 14159, 342284], step v_5(q_{r+1}T_{r+1} - q_r T_r) = [1, 3, 5, 7]
[PASS 2] 4C     dirs a_1..a_4 = [14, 114, 4489, 35739], step v_5(q_{r+1}T_{r+1} - q_r T_r) = [1, 3, 5, 7]
[PASS 2] mirror dirs a_1..a_4 = [20, 295, 9670, 306545] (all compatible mod 5^(2r))
[PASS 2] F      dirs a_1..a_4 = [20, 370, 10370, 213495] (all compatible mod 5^(2r))
[PASS 2] Astar  dirs a_1..a_4 = [0, 0, 0, 0] (all compatible mod 5^(2r))
[INFO 3] r=2 (q=625, N=78, k=39, L=15): Fejer bound (1/4,1/2) [m=33] <= 826026; (3/4,7/8) [m=129] <= 44673706
  r=2 A     a_r=  409 | (1/4,1/2): |E|= 9 a_r_in_E=False mod625=[111, 126, 188, 234, 467, 489] | (3/4,7/8): |E|=87 a_r_in_E=False mod625=[40, 42, 47, 52, 58, 61]
  r=2 4C    a_r=  114 | (1/4,1/2): |E|=11 a_r_in_E=True  mod625=[114, 173, 191, 218, 236, 239] | (3/4,7/8): |E|=66 a_r_in_E=True  mod625=[39, 40, 46, 53, 56, 58]
  r=2 F     a_r=  370 | (1/4,1/2): |E|= 5 a_r_in_E=False mod625=[76, 120, 149, 494, 579] | (3/4,7/8): |E|=64 a_r_in_E=True  mod625=[5, 10, 39, 41, 42, 56]
  r=2 Astar a_r=    0 | (1/4,1/2): |E|=11 a_r_in_E=True  mod625=[0, 59, 77, 104, 122, 125] | (3/4,7/8): |E|=66 a_r_in_E=True  mod625=[0, 3, 9, 21, 39, 48]
[INFO 3] r=3 (q=15625, N=1953, k=976, L=390): Fejer bound (1/4,1/2) [m=33] <= 819462; (3/4,7/8) [m=129] <= 44568681
  r=3 A     a_r=14159 | (1/4,1/2): |E|= 0 a_r_in_E=False mod625=[] | (3/4,7/8): |E|= 0 a_r_in_E=False mod625=[]
  r=3 4C    a_r= 4489 | (1/4,1/2): |E|= 4 a_r_in_E=True  mod625=[114] | (3/4,7/8): |E|=14 a_r_in_E=True  mod625=[114]
  r=3 F     a_r=10370 | (1/4,1/2): |E|= 1 a_r_in_E=False mod625=[370] | (3/4,7/8): |E|= 4 a_r_in_E=True  mod625=[370]
  r=3 Astar a_r=    0 | (1/4,1/2): |E|= 4 a_r_in_E=True  mod625=[0] | (3/4,7/8): |E|=14 a_r_in_E=True  mod625=[0]
[PASS 3] BBP A at r=3 has 0 / 15,625 exceptional directions across all 16 raw and margin-shrunk hex-digit open intervals ((625*d+1)/10000, (625*(d+1)-1)/10000).
[PASS 4] Power-of-3 twist R~_200000: 3^B == 1 (mod 256*15625), a_1..a_3 = [9, 409, 14159], exact r=3 exceptional list on (1/4,1/2) certified via +-1/4096 sandwich = [1659, 7909, 11034, 14159] (contains a_3=14159).
[PASS 5] 25-decimation norm N_{Q(i)/Q}(8191 - i) = 67092482 = 2 * 101 * 332141 (divisible by 101), while all 8 undecimated factors 2 - zeta_8^j sqrt(2) have Q-norms supported solely on {2, 3, 5}.
ALL CYCLE 6 EXACT RATIONAL CHECKS PASSED.
```
