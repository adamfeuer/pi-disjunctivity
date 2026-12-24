# M4 Wave-1 Tier-1 Results: Toy A1 (First $e_p = 1$ Squarefree-Prime Normal BBP) and Toys B1 & B2

*Date: 2026-12-24.*
*Follow-up to:* [m4-cross-field-discovery-results.md](m4-cross-field-discovery-results.md)
(Track IV Minimal Bridge Lemma Taxonomy: Toys A1, B1, and B2).

**Status:** `V` (`PiHexadecimalDisjunctivity`), `IsDisjunctive 2 (Real.log 2)`,
and full non-$2$-automaticity of $\pi$, $\log 2$, and $e$ remain **open (`0%`)**.
Alongside this Tier-1 investigation, **Target B Path I** was formalized and
kernel-checked in
[ExplicitGrowingSmoothBBP.lean](../PiDisjunctivity/Stoneham/ExplicitGrowingSmoothBBP.lean)
(1,517 LOC, 100% computable threshold
$y(m) = \max(\mathrm{minFac}(b+1), \lfloor \log_2\log_2\log_2 m \rfloor)$).

---

## Executive Summary

1. **Toy A1 — Unconditional Elementary Breakthrough (Crossing the $e_p = 1$ Squarefree-Prime Cliff):**
   Adding infinitely many **squarefree ($e_p = 1$) rough primes** (even **all
   consecutive primes**) onto $\theta_{\mathrm{smooth}}(b; S)$ or
   $\theta_{\mathrm{grow}}(b; y)$,
   $$\theta = \theta_{\mathrm{sm}} + \sum_{j = 1}^\infty \frac{1}{p_j \, b^{n_j}},$$
   is **unconditionally base-$b$ normal and disjunctive** via arithmetic-progression
   splitting mod $T_j = \operatorname{ord}_{Q_j}(b)$ + **adaptive Weyl degree
   $d \in \{2, \dots, \lceil 3s/2 \rceil\}$**, giving the **$s$-independent
   universal exponent $n_j \ge Q_j^{3 + \varepsilon}$** ($Q_j = \prod_{i=1}^j p_i$)—and
   even **sub-polynomial $n_j = Q_j^{o(1)}$** for consecutive primes via
   Carmichael's $\lambda(Q_j) = Q_j^{o(1)}$. Uses **zero** BGK or Baker–Harman
   machinery (~550–700 LOC Lean-ready on top of `SimultaneousLTE` / `MultiPrimeExpSum`).
2. **Toy B1 (Hybrid $\exp$–Mahler Kempner $e^{\sum c_k 2^{-2^k}} \notin \mathbb{Q}_{>0}$):**
   Completely proved for **Case 0** ($c_k = 0$ ev., all $r \in \mathbb{Q}_{>0}$),
   **Case 1** ($c_k = 0, 1$ i.o.) for all $r = 1 + 1/m$ ($m \ge 1$, including
   $r = 2$, $\log 2$, via $\mu(\alpha(c)) \ge 2^{R(c)+1} \ge 4$ and Rukhadze's
   1-variable $(5,5,4)$ integral $\mu(\log 2) \le 3.9423 < 4$), and **all
   $R(c) = \infty$** for all $r \in \mathbb{Q}_{>0}$. Full Toy B1 reduces sharply
   to the single 1-parameter open barrier **$\kappa - \log 2 \notin \mathbb{Z}[1/2]$**
   ($\kappa = \sum_{k \ge 0} 2^{-2^k}$).
3. **Toy B2 (Non-Automaticity of $e$ via Hurwitz's CF):**
   Full non-$b$-automaticity of $e$ remains **open**. Hurwitz's CF / Davis
   (1978) gives $\mu(e) = 2$, non-Sturmianity, $\liminf(p(n,e,b)-n) = \infty$,
   and the sharp digit-run bound $m \le n + \log_b n - \log_b\log n + O_b(1)$,
   but **every** Hurwitz-CF-only argument is sealed by Kempner $\kappa$
   (bounded partial quotients $\le 6$, beating Davis everywhere) and
   Thue–Morse $\xi_{\mathrm{TM}}$ ($\mu = 2$, unbounded partial quotients).

---

## 1. Toy A1: First $e_p = 1$ Squarefree-Prime Normal BBP

### 1.1 Exact AP-Splitting mod $T = \operatorname{ord}_Q(b)$ & LTE Shift Control

On a kick-free trimmed plateau $[n_0, n_1 - \Delta)$ (length $L$), write
$h q(n_0) = h q_{\mathrm{sm}}(n_0) + h q_{\mathrm{rg}}(n_0)$ **additively**
(preserving `smallest_prime_no_cancellation` and `growSmooth_no_cancellation`
verbatim, even when growing $y(n_0)$ overtakes earlier $p_j$). With
$Q = \prod_{n_i \le n_0} p_i$ and $T = \operatorname{ord}_Q(b)$, splitting
$k = T m + r$ ($0 \le r < T$, $0 \le m < L_r \approx L/T$) freezes the rough
phase $b^{Tm+r} h q_{\mathrm{rg}}(n_0) \equiv b^r h q_{\mathrm{rg}}(n_0) \pmod 1$,
reducing to a smooth exponential sum in base $b' = b^T$:
1. **Period monotonicity:** `basePeriod (b^T) S ∣ basePeriod b S` ($t_0' \le t_0$).
2. **Exact LTE valuation bound (all $p \in S$, including $p = 2$):** By one call
   to `lte_base_step`, $v_p((b^T)^{t_0'} - 1) \le v_p(b^{t_0 T} - 1) = v_p(b^{t_0} - 1) + v_p(T)$,
   giving across all $p \in S$:
   $$D_{\mathrm{fac}}(b^T, S, d) \le D_{\mathrm{fac}}(b, S, d) \cdot T_S \le D_{\mathrm{fac}}(b, S, d) \cdot T, \qquad T_S := \prod_{p \in S} p^{v_p(T)} \mid T.$$
   (Sharp: $D_{\mathrm{new}} = D_{\mathrm{orig}} \cdot T$ verified at $b=10, S=\{3\}, d=2, q=37, T=3$.)
3. **Uniform-$T$ bound:** Because $D_{\mathrm{fac}}'$ enters only Term 1 of
   `MultiPrimeExpSum.lean`,
   $$|E(L)| \le C(b, S, d, \varepsilon)\, L^{1+\varepsilon} \left(\frac{T_S}{M_{\mathrm{sm}}^{\frac{1}{d+1}}} + \frac{2 T M_{\mathrm{sm}}^{\frac{1}{d+1}}}{L} + \frac{(2T)^d M_{\mathrm{sm}}}{L^d}\right)^{2^{1-d}}.$$

### 1.2 Adaptive-$d$ Universal Exponent $1/3$ & Quantitative Thresholds

For $M_{\mathrm{sm}} = N^\mu$ ($\mu \in [1 - o(1), s]$), instead of fixed
$d = s + 1$ (which degrades to $1/(s+2)$), choosing an integer
$d(\mu) \in [\frac{3}{2}\mu, 3\mu - 1] \cap [2, \lceil 3s/2 \rceil]$ achieves the
**$s$-independent optimum**:
$$\inf_{\mu \in [1, s]} \max_{d \ge 2} \min\!\left(\frac{\mu}{d+1},\; 1 - \frac{\mu}{d}\right) = \frac{1}{3}.$$

| Regime | Growth Condition | Mechanism / Remark |
| --- | --- | --- |
| **Fixed $S$ (any $s \ge 1$), arbitrary $p_j \notin S$** | $n_j \gg Q_j^{3+\varepsilon}$ (or $T_j \ll N^{1/3-\varepsilon}$, $K_{\mathrm{rg}}(N) = o(N^\delta)$) | Universal exponent $3+\varepsilon$, independent of $|S|$. |
| **Fixed $S$, arbitrary $p_j$, no $K_{\mathrm{rg}}$ hypothesis** | $n_j \gg T_j^{4+\varepsilon}$ | $j! < b^{T_j} \implies K_{\mathrm{rg}}(N) \ll N^{1/C}/\log N$, giving $\min(\frac{\mu}{d+1}, \frac{1}{2}(1-\frac{\mu}{d})) \ge \frac{1}{4}$. |
| **Fixed $S$, consecutive primes $p_j$** | $n_j \ge \max(T_j^{3+\varepsilon}, e^{j^\eta}) = Q_j^{o(1)}$ | Carmichael $\lambda(Q_j) = Q_j^{o(1)}$ makes $n_j$ **sub-polynomial** in $Q_j$! |
| **Fixed $S$ with $T_S = 1$ (e.g. $p_j \equiv -1 \pmod{\prod S}$)** | $T(N) \ll N^{1-\varepsilon}$ ($n_j \gg Q_j^{1+\varepsilon}$) | Positive-density primes; $D_{\mathrm{fac}}'$ does not grow. |
| **Growing $y(m) \to \infty$ + $p_j > y(n_j)$** | $n_j = \lceil Q_j^{3+\varepsilon} \rceil$ | Stage-independent exponent; works with `GrowingSmoothBBPNormal.lean`. |

- **Inversion vs. pure rough $\sum \frac{1}{p_j b^{n_j}}$:** For pure rough
  consecutive primes, small $T_j \le \lambda(Q_j) = Q_j^{o(1)} \ll Q_j^{1/2}$
  **kills** both elementary Korobov and Bourgain–Chang (BGK), even for
  arbitrarily sparse $n_j$. In our two-tier sum $\theta_{\mathrm{sm}} + \theta_{\mathrm{rg}}$,
  small $T_j$ becomes an **asset**, yielding a 100% elementary proof for all
  consecutive primes.
- **Hard wall of AP-splitting:** $T_j \asymp L$ (including true BBP $n_j = p_j$
  where $\operatorname{ord}_{p_j}(b) \asymp p_j$), and adversarial resonance
  $\operatorname{ord}_{M_{\mathrm{sm}}}(b) \mid T_j$ (`b=2, M=81, Q=163` gives
  `AP-tri/L = 1.00000`).
- **Python verification:** `/tmp/verify_toy_a1.py` (171 configs, `max ratio = 1.000000`,
  adaptive-$d$ minima `0.3333333333` and `0.2500000000`) and
  `/tmp/verify_toy_a1_pure_rough.py` (exit 0).
- **Lean 4 readiness:** ~550–700 LOC total (`SimultaneousLTE` +50,
  `MultiPrimeExpSum` +200, new `TwoTierSquarefreeBBPNormal.lean` ~350–450).

---

## 2. Toy B1: Hybrid $\exp$–Mahler Kempner Toy

For non-constant $c : \mathbb{N} \to \{0,1\}$, $\alpha(c) := \sum_{k=0}^\infty c_k 2^{-2^k} \in (0, \kappa]$ ($\kappa = \sum_{k \ge 0} 2^{-2^k}$):
1. **Case 0 ($c_k = 0$ ev., $c \not\equiv 0$):** $\alpha(c) \in \mathbb{Q}_{>0} \implies e^{\alpha(c)} \notin \mathbb{Q}_{>0}$ (Hermite–Lindemann; elementary ~80 LOC).
2. **Case 1 ($c_k = 0$ i.o. and $c_k = 1$ i.o.):** With maximal zero-run length
   $R(c) \in \mathbb{Z}_{\ge 1} \cup \{\infty\}$, elementary truncation gives
   **$\mu(\alpha(c)) \ge 2^{R(c)+1} \ge 4$** (sharp at $c_k = k \bmod 2$: exact $\mu = 4.000000$).
   - **Proved $e^{\alpha(c)} \neq 2$:** Immediate from $\mu(\log 2) \le 3.57455391 < 4$ (Marcovecchio 2009), or self-contained Rukhadze–Hata 1-variable $(5,5,4)$ integral $\mu(\log 2) \le 3.942292 < 4$.
   - **Proved $e^{\alpha(c)} \neq 1 + 1/m$ ($\forall m \ge 2$):** Elementary shifted-Legendre gives $\mu(\log(1+1/m)) \le 3.547471 < 4$ (zero prime-elimination, ~200 LOC Lean-ready).
   - **Proved $e^{\alpha(c)} \notin \mathbb{Q}_{>0}$ whenever $R(c) = \infty$:** Liouville $\mu = \infty$ vs. Baker/Feldman finite $\mu(\log(a/b))$.
3. **Case 2 ($c_k = 1$ eventually) — OPEN (sharpest 1-parameter barrier):**
   Reduces to **$\kappa - \log 2 \notin \mathbb{Z}[1/2]$** (equivalently, $\log 2$
   has infinitely many `1`-bits off $\{2^k\}$). Sealed by four independent walls:
   (i) $\kappa$ has bounded CF partial quotients $\in \{1,2,4,6\}$ (Shallit 1979,
   so $\mu(\kappa - r) = 2$); (ii) Padé–Legendre cross-determinants have odd
   Delannoy denominators (`v2(Q_n) = 0`, zero $2$-adic saving); (iii) $\mu(\log 2)$
   only gives $N_1(\log 2, N) \ge 0.544\log_2 N < \log_2 N = N_1(\kappa, N)$;
   (iv) $\theta \circ \sigma_2 = 2\sigma_2 \circ \theta$ blocks combining
   Lindemann–Weierstrass with Mahler's method.

---

## 3. Toy B2: Non-Automaticity of $e$ via Hurwitz's CF

- **Proved from Hurwitz's CF / Davis (1978):** $\mu(e) = 2$, non-Sturmianity and
  $\liminf(p(n,e,b)-n) = \infty$ (Bugeaud–Kim), exclusion of all $\mu > 2$
  automatic/Mahler subclasses, sharp digit-run bound
  $m \le n + \log_b n - \log_b\log n + O_b(1)$, and certified $|\ker_2(e)| \ge 255$
  over the first $2500$ bits.
- **Why full non-$2$-automaticity of $e$ remains OPEN:**
  Diagonal $[n/n]$ Padé approximants to $e^z$ coincide identically with Hurwitz
  convergents $p_{3n-2}/q_{3n-2}$ (`v2(q_{3n-2}) = 0`), and cross-multiplying
  against stammering $D_k = 2^{r_k}(2^{s_k}-1)$ with $\delta < 1$ diverges as
  $D_k^{(1-\delta)/2}\sqrt{\log\log D_k / \log D_k} \to +\infty$. Decisively,
  **Kempner $\kappa$** ($3$-state $2$-automatic, partial quotients $\le 6$) beats
  Davis's lower bound everywhere, and **Thue–Morse $\xi_{\mathrm{TM}}$** ($2$-state
  $2$-automatic, $\mu = 2$) has unbounded partial quotients (`max a_n = 867374`
  in first 255 terms), sealing every Hurwitz-CF-only proof. Proving Toy B2
  requires an **$E$-function $S$-unit Subspace bound** ($\|(2^{r+s}-2^r)e\| \ge 2^{-\varepsilon s}$;
  even 1-unit Ridout $\|2^n e\| \ge 2^{-\varepsilon n}$ is open).
