# M4 Line 1 Audit: Pushing Toy A1 Past the $T_j \asymp L$ Wall

*Date: 2026-12-24.*
*Predecessors:* [m4-toys-a1-b1-b2.md](m4-toys-a1-b1-b2.md) (§1),
[m4-cross-field-discovery-results.md](m4-cross-field-discovery-results.md),
[m4-cross-field-discovery-program.md](m4-cross-field-discovery-program.md).

**Status:** `V` (`PiHexadecimalDisjunctivity`), `IsDisjunctive 2 (Real.log 2)`,
and full non-$2$-automaticity of $\pi$, $\log 2$, and $e$ remain **open (`0%`)**.
This audit investigates the minimal smooth–rough exponential-sum testbed
$$E(L) := \sum_{k=0}^{L-1} e\!\left(\frac{a_{\mathrm{sm}} b^k}{M_{\mathrm{sm}}} + \frac{a_{\mathrm{rg}} b^k}{p}\right) = \sum_{k=0}^{L-1} e\!\left(\frac{a \, b^k}{M_{\mathrm{sm}} p}\right)$$
where $S = \{q_1, \dots, q_s\}$ is a fixed finite set of primes coprime to $b \ge 2$,
$M_{\mathrm{sm}}$ is $S$-smooth with $L \ge M_{\mathrm{sm}}^\delta$ and $\gcd(a_{\mathrm{sm}}, M_{\mathrm{sm}}) = 1$,
and $p \notin S$ is a **single large squarefree prime ($e_p = 1$, $p \nmid b a_{\mathrm{rg}}$)
with $t := \operatorname{ord}_p(b) \gg L$** (strictly past Toy A1's AP-splitting wall
$T_j \asymp L$, where $\lfloor L/t \rfloor = 0$).

---

## Executive Verdict

1. **The $T \asymp L$ wall IS broken 100% elementarily for a single large prime $p$ up to $p \ll L^{2-\varepsilon}$ (even when $M_{\mathrm{sm}} \gg L$!):**
   While direct van der Corput / Weyl differencing ($k \mapsto k+h$) and naive Korobov
   completion on $e(a_{\mathrm{rg}} b^k/p)$ **provably fail** (via an exact Reverse-Hölder
   anti-decoupling lower bound), combining `SimultaneousLTE` degree-$d$ polynomialization on
   $M_{\mathrm{sm}}$ with a **$(d-1)$-fold Weyl degree-reduction lemma** and **prime-modulus
   twisted Korobov completion** yields an unconditional, 100% elementary power saving on
   $E(L)$ for **every** $L \ge M_{\mathrm{sm}}^\delta$ and **every** $p \le L^{2-\varepsilon}$
   with $t = \operatorname{ord}_p(b) \ge L$—with **automatic zero resonance** ($t' \ge t/q \ge L_w/2$).
   Verified numerically in `/tmp/verify_line1_t_wall.py` strictly past both walls simultaneously
   ($M_{\mathrm{sm}} = 3^{21} > L = 10^{10} < p = 10{,}500{,}000{,}059$, proved $d=2$ bound $= 0.5963\,L < L$).
2. **Upgrading the prime-modulus base case (Bourgain 2005) & Composite Bourgain–Chang (2006) break $T \asymp L$ for all polynomial $p \le L^C$:**
   Replacing Korobov at $d = 0$ by **prime-modulus** Bourgain–Garaev (2009) / Kerr (2013)
   pushes the single-prime wall to $p \ll L^{3-\varepsilon}$ (or $L^{4-\varepsilon}$);
   **prime-modulus** Bourgain (2005, GAFA 15) pushes it to **any polynomial $p \le L^C$**
   (without invoking composite-modulus sum-product!). Direct **composite-modulus
   Bourgain–Chang (2006, GAFA 16)** on $M = M_{\mathrm{sm}} \cdot Q$ handles up to
   $r = O(1)$ simultaneous large primes $Q = p_1 \cdots p_r$ whenever $L \ge M^\varepsilon$,
   because LTE enforces $|\pi_{q_1}(A)| \ge c(b, S) q_1^{\min(\varepsilon, 1/s)}$ on all large
   divisors $q_1 \mid M$.
3. **Two-Tier BBP Corollary (Allowing True-BBP-Scale $p_j \ge n_j$ at Entry):**
   Freezing prior rough primes $Q_{j-1}$ mod $T_{j-1}$ and running a two-branch dichotomy on the
   newest prime $p_j$ proves normality of $\theta_{\mathrm{sm}} + \sum_{j \ge 1} \frac{1}{p_j b^{n_j}}$
   even when **$p_j \gg n_j$** (up to $(n_j/T_{j-1})^{2-\varepsilon}$ elementarily for large-order
   primes, or $(n_j/T_{j-1})^C$ for *arbitrary* $p_j$ via prime-modulus Bourgain 2005 with zero
   order assumption)—provided subsequent kicks wait for $p_j$ to enter $Q_j$ ($n_{j+1} \gg T_j^{1/\kappa}$).
4. **Tightening Toy A1's Elementary Exponent ($w$-Averaged Weyl $\implies$ Toy A1+):**
   Averaging Weyl differencing over the $t_0' P$ LTE progressions $w$ eliminates Term 3
   ($\frac{(2T)^d M_{\mathrm{sm}}}{L^d}$) completely, tightening Toy A1's universal elementary
   exponent from **$n_j \ge Q_j^{3+\varepsilon}$ ($1/3$)** to:
   - **$n_j \ge Q_j^{2+\varepsilon}$ ($1/2$)** for $s = 1$ (pure $d = 1$ geometric series, zero Weyl),
   - **$n_j \ge Q_j^{5/2+\varepsilon}$ ($2/5$)** universally for all $s \ge 2$ (attained at $\mu = 6/5$),
   - **$n_j \ge T_j^{10/3+\varepsilon}$ ($3/10$)** without any $K_{\mathrm{rg}}$ hypothesis (improving $4+\varepsilon$).
5. **Adversarial Gate-1 Cliff ($\log 2$ Gap):**
   At $\log 2 = \sum \frac{1}{n 2^n}$, every plateau/single-prime/few-prime method suffers a
   **Triple Simultaneous Collapse**: (i) exponential length cliff ($L \le N = \Theta(\log M_N) \ll M_N^\varepsilon$,
   actual kick-free $L = 1$), (ii) **Double Squeeze** on multiplicative order
   $L \le N \ll T_N \le \lambda(Q_N) = e^{\Theta(N/\log N)} = Q_N^{o(1)} \ll Q_N^\varepsilon$
   (simultaneously killing AP-splitting and Korobov/BGK), and (iii) **Gate-1 sealing** by
   $4C(n)$ and $F(n)$ via Track I's all-or-nothing top-octave anti-phase-locking cliff.

---

## 1. Single Large Prime $p$ with $\operatorname{ord}_p(b) \gg L$

### 1.1 Negative Audits: Direct Weyl Differencing & Naive Korobov Decoupling

#### (a) Direct van der Corput / Weyl Differencing ($k \mapsto k + h$) — Dead
Applying van der Corput's $A$-process with shift $1 \le H \le L < t = \operatorname{ord}_p(b)$ gives
$$|E(L)|^2 \le \frac{L+H-1}{H}\left(L + 2\sum_{h=1}^{H-1}\left(1 - \frac{h}{H}\right)\left|\sum_{k=0}^{L-1-h} e\!\left(\frac{a_{\mathrm{sm}}(b^h - 1)b^k}{M_{\mathrm{sm}}} + \frac{a_{\mathrm{rg}}(b^h - 1)b^k}{p}\right)\right|\right).$$
Because $1 \le h < H \le L < t = \operatorname{ord}_p(b)$, we have $p \nmid (b^h - 1)$, so
$a_{\mathrm{rg}}(b^h - 1) \not\equiv 0 \pmod p$ for **every** $h \ne 0$. Iterating $d$ times multiplies
$a_{\mathrm{rg}}$ by $\prod_{i=1}^d (b^{h_i} - 1) \not\equiv 0 \pmod p$. Unlike prime powers $q^e$
(where LTE yields a linear valuation ladder $v_q(b^{t_0 P} - 1) = v_q(b^{t_0} - 1) + v_q(P)$),
a squarefree prime $e_p = 1$ has a **binary valuation** $v_p(b^h - 1) \in \{0, \ge 1\}$ with no
intermediate step between $h = 1$ and $h = t > L$. Thus direct shifting gives **zero** reduction.

#### (b) Direct Korobov Completion on $g(k) = e(a_{\mathrm{rg}} b^k / p)$ — Reverse-Hölder No-Go Theorem
Write $f(k) := e(a_{\mathrm{sm}} b^k / M_{\mathrm{sm}})$ and $g(k) := e(a_{\mathrm{rg}} b^k / p)$
(periodic of period $t = \operatorname{ord}_p(b) \ge L$). Discrete Fourier inversion on $\mathbb{Z}/t\mathbb{Z}$ gives the exact identity
$$E(L) = \frac{1}{t}\sum_{r=0}^{t-1} \widehat{g}(r) F(r), \qquad \widehat{g}(r) := \sum_{j=0}^{t-1} e\!\left(\frac{a_{\mathrm{rg}} b^j}{p} - \frac{rj}{t}\right), \qquad F(r) := \sum_{k=0}^{L-1} f(k) e\!\left(\frac{rk}{t}\right).$$

**Lemma 1.1 (Exact Squarefree Composite Gauss-Sum Bound).** *For any squarefree integer
$Q = p_1 \cdots p_r$ with $\gcd(b a_{\mathrm{rg}}, Q) = 1$, $T = \operatorname{ord}_Q(b)$, and all
$u \in \mathbb{Z}/T\mathbb{Z}$,*
$$|\widehat{g}(u)| = \left|\sum_{j=0}^{T-1} e\!\left(\frac{a_{\mathrm{rg}} b^j}{Q} - \frac{uj}{T}\right)\right| \le \sqrt{Q}.$$
*Proof.* Let $H = \langle b \rangle \le \mathbb{Z}_Q^*$ ($|H| = T$, index $m = \varphi(Q)/T$) and
$\chi_u(b^j) := e(-uj/T) \in \widehat{H}$. By character orthogonality on $\mathbb{Z}_Q^*/H$,
$\widehat{g}(u) = \frac{1}{m}\sum_{\psi \in \widehat{\mathbb{Z}_Q^*},\, \psi|_H = \chi_u} \sum_{x \in \mathbb{Z}_Q^*} \psi(x) e(a_{\mathrm{rg}} x/Q)$.
By CRT, each $\psi = \prod_{i=1}^r \psi_i$ ($\psi_i \in \widehat{\mathbb{F}_{p_i}^*}$) factors the inner sum into
$\prod_{i=1}^r \overline{\psi_i}(a_i)\tau(\psi_i)$ where $|\tau(\psi_i)| = \sqrt{p_i}$ ($\psi_i \ne \psi_0$)
or $|-1| = 1 < \sqrt{p_i}$ ($\psi_i = \psi_0$). Thus every term has modulus $\le \sqrt{Q}$, and averaging
over $m$ terms gives $|\widehat{g}(u)| \le \sqrt{Q}$. $\square$

**Proposition 1.2 (Reverse-Hölder Anti-Decoupling Obstruction).** *Let $L \le t$ and
$I_1(f; L, t) := \frac{1}{t}\sum_{r=0}^{t-1} |F(r)|$. Then:*
1. *By Parseval and Cauchy–Schwarz, $I_1(f; L, t) \le \sqrt{L}$, yielding only the trivial bound
   $|E(L)| \le \sqrt{pL} \ge L$ whenever $p \ge L$.*
2. *In the opposite direction,*
   $$I_1(f; L, t) \ge \frac{\frac{1}{t}\sum_{r=0}^{t-1} |F(r)|^2}{\max_{0 \le r < t} |F(r)|} = \frac{L}{\max_r |F(r)|}.$$
   *Hence dropping the phases of $\widehat{g}(r)$ **cannot** save over $L$ whenever $f$ is
   pseudorandom against linear phases: for $f(k) = e(a_{\mathrm{sm}} b^k / M_{\mathrm{sm}})$ with
   $T_{\mathrm{sm}} = \operatorname{ord}_{M_{\mathrm{sm}}}(b) \gg L$, adding $rk/t$ does not alter
   the degree-$d$ ($d \ge 2$) leading term of `polyTrunc`, so $\max_r |F(r)| \le L^{1-\sigma}$ forces
   $\sqrt{p}\, I_1(f; L, t) \ge \sqrt{p}\, L^\sigma$ (empirically $I_1 \approx 0.90\sqrt{L}$, making
   $\sqrt{p}\, I_1 / L > 1$ for all $p > 1.3 L$).*

*Python receipt (`/tmp/verify_line1_t_wall.py`, Test 1):* At $b=2, p=1009, t=504$,
$\max_r |\widehat{g}(r)| = 31.764759 \le \sqrt{1009} = 31.764760$; Fourier identity error $< 10^{-9}$;
across $M_{\mathrm{sm}} \in \{3^7, 3^5 5^3\}$ and $L \in \{100, 250, 300, 450\}$,
$I_1/\sqrt{L} \in [0.8915, 0.9010]$ and $\sqrt{p}\, I_1 / L \in [1.349, 2.847]$ (strictly trivial).

---

### 1.2 Elementary Breakthrough A: Dual AP-Splitting (Freezing $M_{\mathrm{sm}}$ mod $T_{\mathrm{sm}}$)

When $T_{\mathrm{sm}} := \operatorname{ord}_{M_{\mathrm{sm}}}(b) \ll L / (\sqrt{p} \log p)$,
$f(k)$ has $T_{\mathrm{sm}}$-sparse Fourier support and we freeze $M_{\mathrm{sm}}$ instead of $p$:
splitting $k = T_{\mathrm{sm}} m + w$ ($0 \le w < T_{\mathrm{sm}}$, $0 \le m < L_w$) yields
$$E(L) = \sum_{w=0}^{T_{\mathrm{sm}}-1} e\!\left(\frac{a_{\mathrm{sm}} b^w}{M_{\mathrm{sm}}}\right) \sum_{m=0}^{L_w-1} e\!\left(\frac{a_{\mathrm{rg}} b^w (b^{T_{\mathrm{sm}}})^m}{p}\right).$$
With $t' := \operatorname{ord}_p(b^{T_{\mathrm{sm}}}) = t / \gcd(t, T_{\mathrm{sm}})$, classical Korobov
completion on each inner sum gives
$$|E(L)| \le \frac{L\sqrt{p}}{t'} + T_{\mathrm{sm}} \sqrt{p}(1 + \log t').$$
Notice **automatic zero resonance**: when $t \ge L$ and $T_{\mathrm{sm}} \le L p^{-1/2-\eta}$,
$t' \ge t / T_{\mathrm{sm}} \ge p^{1/2+\eta}$ holds automatically. Thus Dual AP-splitting crosses
$t \asymp L$ elementarily up to $p \ll (L/T_{\mathrm{sm}})^{2-\varepsilon}$, **provided
$M_{\mathrm{sm}} \ll L^{1/2-\delta}$**. However, it fails completely whenever $T_{\mathrm{sm}} \ge L / \sqrt{p}$
(in particular for all standard smooth BBP plateaus where $M_{\mathrm{sm}} \ge L$).

---

### 1.3 Elementary Breakthrough B: LTE-Polynomialization + Weyl Degree-Reduction + Twisted Korobov

This is the main elementary discovery of Line 1: we **do not** freeze $M_{\mathrm{sm}}$ mod $T_{\mathrm{sm}}$;
instead we **polynomialize** $M_{\mathrm{sm}}$ to degree $d$ mod $q = t_0 P \le t_0 M_{\mathrm{sm}}^{1/(d+1)}$
(using `SimultaneousLTE.lean` verbatim), then **strip off the polynomial phase one degree at a time**
by shifted Cauchy–Schwarz until only a linear (or constant) twist remains, which decouples cleanly
from $e(\lambda (b')^m / p)$!

#### Lemma 1.3 (Exact Shifted Dirichlet Kernel $L^1$ Bound)
*For all integers $t' \ge 2$, $L_w \ge 1$, and all $\alpha \in \mathbb{R}$,*
$$\frac{1}{t'}\sum_{r=0}^{t'-1} \left|\sum_{m=0}^{L_w-1} e\!\left(\left(\alpha + \frac{r}{t'}\right)m\right)\right| \le \frac{L_w}{t'} + 1 + \log t'.$$
*Proof.* Let $r^*$ minimize $\|\alpha + r/t'\|$, with $\delta := t'\|\alpha + r^*/t'\| \in [0, 1/2]$.
Term $r^*$ contributes $\le L_w / t'$. The remaining $t'-1$ fractional distances on the two sides of $0$
are $\frac{1-\delta + j}{t'}$ ($j \ge 0$) and $\frac{\delta + j}{t'}$ ($j \ge 1$). Bounding
$|\sum_{m < L_w} e(\theta m)| \le \frac{1}{2\|\theta\|}$: the $j = 0$ term on the right gives
$\frac{1}{t'} \cdot \frac{t'}{2(1-\delta)} \le 1$; each pair $j \in \{1, \dots, \lfloor(t'-1)/2\rfloor\}$
gives $\frac{1}{2}\big(\frac{1}{j+\delta} + \frac{1}{j+1-\delta}\big) \le \frac{1}{2}\big(\frac{1}{j} + \frac{1}{j+1}\big)$
by convexity of $x \mapsto 1/x$. Summing gives $H_m - \frac{1}{2} + \frac{1}{2(m+1)} \le \log t'$. $\square$

*(Verified across all $(t', L_w, \alpha)$ in Test 2 of `/tmp/verify_line1_t_wall.py`:
$\max(I_{1,\mathrm{shifted}} - L_w/t' - \log t') = -1.066860 \le 1$.)*

#### Corollary 1.4 (Base Case $d = 1$: Twisted Korobov for Arbitrary Squarefree $Q$)
*For any squarefree $Q \ge 2$ with $\gcd(b' \lambda, Q) = 1$, $T' := \operatorname{ord}_Q(b') \ge 2$,
any $L_w \ge 1$, and any linear phase $\alpha m + \beta \in \mathbb{R}[m]$:*
$$\left|T_1(L_w; \alpha m + \beta, \lambda)\right| := \left|\sum_{m=0}^{L_w-1} e(\alpha m + \beta)\, e\!\left(\frac{\lambda (b')^m}{Q}\right)\right| \le \frac{L_w \sqrt{Q}}{T'} + \sqrt{Q}(1 + \log T').$$
*Proof.* Expand $e(\lambda (b')^m / Q) = \frac{1}{T'}\sum_{r=0}^{T'-1} \widehat{g}(r) e(rm/T')$, apply Lemma 1.1
($|\widehat{g}(r)| \le \sqrt{Q}$) and Lemma 1.3. $\square$

#### Lemma 1.5 (Weyl Degree-Reduction Lemma for Polynomial-Twisted Prime Geometric Sums)
*Let $p$ be prime, $p \nmid b' \lambda$, $t' := \operatorname{ord}_p(b')$, and $P \in \mathbb{R}[m]$ have
$\deg P \le d$ ($d \ge 1$). Define $T_d(L_w; P, \lambda) := \sum_{m=0}^{L_w-1} e(P(m)) e(\lambda (b')^m / p)$.
Then for every integer $1 \le H \le \min(L_w, t')$,*
$$|T_d(L_w; P, \lambda)| \le (H - 1) + \sqrt{\frac{L_w^2}{H} + \frac{L_w}{H^2} \sum_{\substack{0 \le h_1, h_2 < H \\ h_1 \ne h_2}} \left|T_{d-1}\!\big(L_w;\; P(\cdot + h_1) - P(\cdot + h_2),\; \lambda((b')^{h_1} - (b')^{h_2})\big)\right|},$$
*where $\deg(P(\cdot + h_1) - P(\cdot + h_2)) \le d - 1$ and $p \nmid \lambda((b')^{h_1} - (b')^{h_2})$ for all $h_1 \ne h_2$.*

*Proof.* Shift $m \mapsto m + h$ averaged over $0 \le h < H$: the boundary error is
$\le \frac{1}{H}\sum_{h=0}^{H-1} 2h = H - 1$. Write $P(m + h) = P(m) + Q_h(m)$ with $\deg Q_h \le d - 1$.
Factor out $e(P(m))$ and apply Cauchy–Schwarz over $m \in \{0, \dots, L_w - 1\}$:
$$|T_d - R_H|^2 \le \frac{L_w}{H^2}\sum_{m=0}^{L_w-1}\left|\sum_{h=0}^{H-1} e(Q_h(m)) e\!\left(\frac{\lambda (b')^h (b')^m}{p}\right)\right|^2 = \frac{L_w}{H^2}\sum_{h_1, h_2 < H} T_{d-1}\!\big(L_w;\; Q_{h_1} - Q_{h_2},\; \lambda((b')^{h_1} - (b')^{h_2})\big).$$
The diagonal $h_1 = h_2$ contributes $L_w^2 / H$. For $0 \le h_1 \ne h_2 < H \le t'$, $p \nmid ((b')^{h_1} - (b')^{h_2})$
since $p$ is prime and $0 < |h_1 - h_2| < t'$, while $Q_{h_1}(m) - Q_{h_2}(m) = P(m + h_1) - P(m + h_2)$ cancels the
$m^d$ term. $\square$

#### Theorem 1.6 (Elementary $T \asymp L$ Wall-Crossing Theorem via LTE + Degree-Reduction + Korobov)
*Let $S$ be a finite set of primes coprime to $b \ge 2$, $M_{\mathrm{sm}} \ge 1$ be $S$-smooth,
and $p \notin S$ be a prime with $p \nmid b a_{\mathrm{rg}}$ and $t := \operatorname{ord}_p(b)$.
Fix any integer $d \ge 1$, set $t_0 := \operatorname{basePeriod}(b, S)$,
$P := \operatorname{simultaneousStep}(b, S, d, M_{\mathrm{sm}}) \le M_{\mathrm{sm}}^{1/(d+1)}$,
$q := t_0 P$, and $t' := \operatorname{ord}_p(b^q) = t / \gcd(t, q)$. Assume $L \ge 2q$ and $t' \ge (2L/q)^{2/3}$.*

1. **Case $d = 1$ (valid for ANY squarefree $Q \ge 2$ with $\gcd(b a_{\mathrm{rg}}, Q) = 1$, $T' = \operatorname{ord}_Q(b^q)$):**
   $$|E(L)| \le \frac{L\sqrt{Q}}{T'} + t_0 M_{\mathrm{sm}}^{1/2} \sqrt{Q}(1 + \log T').$$
   *Gives power saving whenever $M_{\mathrm{sm}} Q \ll L^{2-\varepsilon}$ and $T' \gg Q^{1/2+\varepsilon}$.*
2. **Case $d \ge 2$ (prime $p$, $(d-1)$ applications of Lemma 1.5 stopping at Corollary 1.4 with $H = \lfloor L_w^{2/3}\rfloor$):**
   $$|E(L)| \le L \cdot \left(6\left(\frac{2 t_0 M_{\mathrm{sm}}^{\frac{1}{d+1}}}{L}\right)^{\frac{1}{3 \cdot 2^{d-2}}} + \left(\frac{\sqrt{p}}{t'} + \frac{2 t_0 M_{\mathrm{sm}}^{\frac{1}{d+1}}\sqrt{p}(1 + \log p)}{L}\right)^{2^{1-d}}\right).$$
   *In particular, whenever $L \ge M_{\mathrm{sm}}^\delta$ (any fixed $\delta > 0$) and $t \ge L$,
   choosing $d = \lceil 2/(\delta\varepsilon) \rceil$ gives $t' \ge t/q \ge L/q \ge L_w/2 \gg L_w^{2/3}$
   automatically (zero resonance!) and yields an **unconditional, 100% elementary power saving**
   $|E(L)| \ll_{b,S,\delta,\varepsilon} L \cdot L^{-\sigma}$ for **every prime $p \le L^{2 - 2\varepsilon}$**—even
   when $M_{\mathrm{sm}} = L^{1/\delta} \gg L$ and $t \asymp p \gg L$ simultaneously!*

*Note:* The theorem does not even require $\gcd(a_{\mathrm{sm}}, M_{\mathrm{sm}}) = 1$ (cancellation is driven
entirely by $p$), and extends to growing smooth sets $S(N) = \{q \le y(N)\}$ whenever
$t_0(y) = e^{O(y)} = L^{o(1)}$ (as in `ExplicitGrowingSmoothBBP.lean`, where $y(N) = \lfloor\log_2\log_2\log_2 N\rfloor$).

*Python receipts (`/tmp/verify_line1_t_wall.py`, Test 4, exit 0):*
- **$d = 1$ strictly past $T \asymp L$ (Dual AP dead):** $b=2, S=\{3\}, M_{\mathrm{sm}} = 3^6 = 729$,
  $L = 150{,}000 < p = 160{,}019$, $t = 160{,}018 > L$:
  Toy A1 AP-split gives $L/t = 0$; Dual AP-split gives $2.52 \times 10^6 \gg L$;
  Theorem 1.6 ($d=1$) certifies $|E(L)| = 81.51 \le \mathbf{89{,}242.45 = 0.5949\,L < L}$.
- **$d = 2$ strictly past BOTH $T \asymp L$ AND $M_{\mathrm{sm}} > L$ ($d=1$ also dead):**
  $b=2, S=\{3\}, M_{\mathrm{sm}} = 3^{21} = 10{,}460{,}353{,}203 > L = 10^{10}$, $p = 10{,}500{,}000{,}059 > L$,
  $t = 10{,}500{,}000{,}058 > L$, $q_2 = 1458$, $t' = 5{,}250{,}000{,}029$:
  Toy A1 AP-split $= 0$, Dual AP-split $= 0$, $d = 1$ bound $= 2.91 \times 10^{11} > L$;
  Theorem 1.6 ($d=2$) certifies **$\text{bound}_{d=2} = 5.963 \times 10^9 = 0.5963\,L < L$**.
- Exact class-by-class check of Lemma 1.5 across all $q_2 = 18$ classes at $M_{\mathrm{sm}} = 3^9, p = 1301, L = 1200$: 18/18 PASS.

---

### 1.4 Non-Elementary Upgrades: Prime Bourgain (2005) & Composite Bourgain–Chang (2006)

#### (a) Upgrading Theorem 1.6 to $d$-fold Reduction + Prime-Modulus Bounds (No Composite BGK Needed!)
Applying Lemma 1.5 **$d$ times** (instead of $d - 1$) eliminates the polynomial phase $P_w(m)$
completely, reducing $E(L)$ to **untwisted prime-modulus incomplete geometric sums**
$$B(L_w, p) := \max_{p \nmid \lambda} \left|\sum_{m=0}^{L_w-1} e\!\left(\frac{\lambda (b')^m}{p}\right)\right|$$
of length $L_w \asymp L / (t_0 M_{\mathrm{sm}}^{1/(d+1)})$ and order $t' \ge t / (t_0 M_{\mathrm{sm}}^{1/(d+1)})$.
Plugging published **prime-modulus** bounds into $\frac{|E(L)|}{L} \le 6 L_w^{-1/(3 \cdot 2^{d-1})} + (B(L_w, p)/L_w)^{2^{-d}}$:

1. **Bourgain–Garaev (2009) / Kerr (2013, arXiv:1302.4170):** Nontrivial power saving for
   $L_w, t' \ge p^{1/3+\varepsilon}$ (and $p^{1/4+\varepsilon}$ via Shkredov–Kerr additive-energy bounds)
   $\implies$ crosses $T \asymp L$ for **$p \ll L^{3-\varepsilon}$** (resp. $L^{4-\varepsilon}$) for any $L \ge M_{\mathrm{sm}}^\delta$.
2. **Bourgain (2005, GAFA 15, *Diffie–Hellman distributions*):** For every $\eta > 0$ there exists
   $\gamma(\eta) > 0$ such that $B(L_w, p) \le L_w p^{-\gamma(\eta)}$ whenever $L_w, t' \ge p^\eta$.
   Choosing $d = \lceil 2/(\delta \eta) \rceil$ gives power saving on $E(L)$ for **every $L \ge M_{\mathrm{sm}}^\delta$
   and every polynomial prime $p \le L^{1/\eta}$** with $t \ge L$—**using only prime-modulus Bourgain (2005),
   never composite-modulus sum-product!**

#### (b) Exact Hypothesis Audit of Composite Bourgain–Chang (2006, GAFA 16) on $M = M_{\mathrm{sm}} \cdot Q$
Can **Bourgain–Chang (2006)** (*Exponential sum estimates over subgroups and almost subgroups of
$\mathbb{Z}_Q^*$, where $Q$ is composite with few prime factors*, GAFA 16, 327–366) be applied
**directly** to $E(L) = \sum_{x \in A} e(ax/M)$ for $M = M_{\mathrm{sm}} \cdot Q$ where
$Q = p_1 \cdots p_r$ has $r = O(1)$ large primes ($L \le \operatorname{ord}_M(b)$)?

**Verdict: YES for $r = O(1)$ fixed primes and fixed $S$; NO as $\omega(Q) \to \infty$.**
Verify every hypothesis on $A := \{b^k \bmod M : 0 \le k < L\} \subset \mathbb{Z}_M^*$:
1. **Bounded $\omega(M)$:** $\omega(M) \le |S| + r = s + r = O(1)$ ("few prime factors").
2. **Almost-subgroup structure:** Since $L \le \operatorname{ord}_M(b)$ (guaranteed if $\operatorname{ord}_{p_1}(b) \ge L$),
   $|A| = L \ge M^\varepsilon$ and $|A \cdot A| = |\{b^k : 0 \le k < 2L-1\}| \le 2|A|$ (doubling $K \le 2$).
3. **Non-concentration modulo every large divisor $q_1 \mid M$:**
   Write $q_1 = d_{\mathrm{sm}} \cdot d_{\mathrm{rg}}$ ($d_{\mathrm{sm}} \mid M_{\mathrm{sm}}$, $d_{\mathrm{rg}} \mid Q$).
   The projection size is $|\pi_{q_1}(A)| = \min(L, \operatorname{ord}_{q_1}(b))$, and fiber sizes satisfy
   $\max_\xi |A \cap (\xi + q_1 \mathbb{Z}_M)| \le 1 + L/\operatorname{ord}_{q_1}(b)$.
   - For $d_{\mathrm{rg}} = 1$ ($q_1 = d_{\mathrm{sm}} \mid M_{\mathrm{sm}}$): LTE on the fixed set $S$ gives
     $\operatorname{ord}_{d_{\mathrm{sm}}}(b) \ge c(b, S) d_{\mathrm{sm}}^{1/s}$, hence
     $|\pi_{d_{\mathrm{sm}}}(A)| \ge c(b, S) d_{\mathrm{sm}}^{\min(\varepsilon, 1/s)}$.
     (Any bounded factor $M_0 \mid \prod_{q \in S} q^{v_q(b^{t_0}-1)} = O_{b,S}(1)$ lies below the large-divisor
     threshold $M^{\kappa_0}$ and can also be split out via $k = t_0 m + w$ at constant $O_{b,S}(1)$ cost.)
   - For $d_{\mathrm{rg}} > 1$: if every prime $p_i \mid Q$ satisfies $\operatorname{ord}_{p_i}(b) \ge p_i^\eta$,
     then $\operatorname{ord}_{q_1}(b) \ge \max(c(b, S) d_{\mathrm{sm}}^{1/s}, \max_{p_i \mid d_{\mathrm{rg}}} p_i^\eta) \ge c' q_1^{\min(1/(2s), \eta/(2r))}$,
     so $|\pi_{q_1}(A)| \ge c' q_1^{\min(\varepsilon, 1/(2s), \eta/(2r))}$.
4. **Where composite Bourgain–Chang / Bourgain (2005, J. Anal. Math. 97) breaks:**
   - In Bourgain–Chang (2006), the saving $\gamma(\varepsilon, R)$ degrades with $R = \omega(M) \to \infty$ (breaks for growing $S$ or unboundedly many unfrozen rough primes).
   - Bourgain (2005, J. Anal. Math. 97, *"$q$ arbitrary"*) removes the bound on $\omega(q)$ for **complete** multiplicative subgroups $H \le \mathbb{Z}_q^*$, but requires $|H \bmod q_1| > q_1^\varepsilon$ for large $q_1 \mid q$, which **fails** for consecutive primorials $Q_N$ because $|H| \le \lambda(Q_N) = Q_N^{o(1)}$ (and fails for incomplete sums of length $L \ll Q_N^\varepsilon$).

---

### 1.5 Corollary for Two-Tier Squarefree BBP: Breaking $p_j \ll n_j^{1/3}$ to $p_j \gg n_j$ at Entry

For $\theta = \theta_{\mathrm{sm}}(b; S) + \sum_{j=1}^\infty \frac{1}{p_j b^{n_j}}$, on the plateau $[n_j, n_{j+1})$
with active rough denominator $Q_j = Q_{j-1} p_j$, freeze all **prior** primes $Q_{j-1}$ mod
$T_{j-1} := \operatorname{ord}_{Q_{j-1}}(b)$ (length $L' \asymp N / T_{j-1}$), and split by the
residual order $t_j' := \operatorname{ord}_{p_j}(b^{T_{j-1}})$:
- **Branch A ($t_j' \le (L')^{2/5-\varepsilon}$, or $(L')^{1/2-\varepsilon}$ for $s=1$):**
  Elementary **Toy A1+** (§2 below) handles $Q_j = Q_{j-1} p_j$ directly.
- **Branch B ($t_j' > (L')^{2/5-\varepsilon}$):**
  Apply Theorem 1.6 (elementary) or §1.4(a) (prime Bourgain 2005) to $M_{\mathrm{sm}} \cdot p_j$ with base $b^{T_{j-1}}$!

| Method in Branch B | Order Assumption on $p_j$ | Allowed Size of New Prime $p_j$ at Entry $n_j$ | Next Kick Requirement $n_{j+1}$ |
| --- | --- | --- | --- |
| **Elementary (Theorem 1.6 + Toy A1+)** | **None** ($s = 1$) | $p_j \ll (n_j / T_{j-1})^{1 - 2\varepsilon}$ (zero Branch A/B gap!) | $n_{j+1} \gg T_j^{2+\varepsilon}$ |
| **Elementary (Theorem 1.6 + Toy A1+)** | **None** ($s \ge 2$) | $p_j \ll (n_j / T_{j-1})^{4/5 - 2\varepsilon}$ (zero Branch A/B gap!) | $n_{j+1} \gg T_j^{5/2+\varepsilon}$ |
| **Elementary (Theorem 1.6)** | $\operatorname{ord}_{p_j}(b) \ge p_j^{1/2+\varepsilon}$ ($100\%$ of primes) | **$p_j \ll (n_j / T_{j-1})^{2 - \varepsilon}$** (allows **$p_j \gg n_j$, incl. $p_j = n_j$!**) | $n_{j+1} \gg T_j^{5/2+\varepsilon}$ |
| **Prime Bourgain (2005) (§1.4a + Toy A1+)** | **None** (any $s \ge 1$) | **Any polynomial $p_j \le (n_j / T_{j-1})^C$** (pick $\eta = \frac{1}{10C}$: zero gap!) | $n_{j+1} \gg T_j^{5/2+\varepsilon}$ |

Thus the **$T_j \asymp L$ wall at a prime's own entry $n_j$ is completely shattered** (even $p_j = n_j$ or $p_j = n_j^{1.9}$ elementarily!). The obstruction shifts strictly to **accumulation**: once $p_j$ enters $Q_j$, subsequent kicks $n_{j+1}$ must still freeze $Q_j$.

---

## 2. Tightening Toy A1's Elementary Exponent: $w$-Averaged Weyl (Toy A1+)

In `m4-toys-a1-b1-b2.md` §1, pointwise Weyl differencing on each of the $q = t_0' P$ progressions
$m = q z + w$ yielded Term 3 $= \frac{(2T)^d M_{\mathrm{sm}}}{L^d}$, which forced the universal
exponent $\inf_{\mu \ge 1} \max_{d \ge 2} \min(\frac{\mu}{d+1}, 1 - \frac{\mu}{d}) = \frac{1}{3}$
($n_j \ge Q_j^{3+\varepsilon}$). **Averaging over $w$ before applying the divisor/reciprocal sum
eliminates Term 3 completely.**

### 2.1 Exact Multiplicity Bound & $w$-Averaged Weyl Theorem

Let $b' = b^T$, $t_0' = \operatorname{basePeriod}(b', S)$, $v_q' := v_q((b')^{t_0'} - 1) = v_q(b^{t_0} - 1) + v_q(T)$,
$P = \operatorname{simultaneousStep}(b', S, d, M_{\mathrm{sm}})$, $q = t_0' P$, and $D_d$ be the reduced
denominator of $d! \cdot \operatorname{coeff}_d(\operatorname{polyTrunc}(b', S, d, M_{\mathrm{sm}}, a_{\mathrm{sm}} b^r, w))$
(independent of $w$).

**Lemma 2.1 (Uniform LTE Multiplicity Bound).** *For every $p \in S$, every $e_p \ge 0$, every $d \ge 1$,
and every $v_p' \ge 1$,*
$$v_p(P) - v_p(\operatorname{ord}_{D_d}(b')) \le d.$$
*Consequently, as $w$ runs over $\{0, \dots, q - 1\}$, each residue of $(b')^w \bmod D_d$ occurs with
multiplicity $M_{\mathrm{mult}} \le t_0' \prod_{p \in S} p^d \le t_0 \prod_{p \in S} p^d = O_{b,S,d}(1)$
(unconditionally, even when $D_d = 1$).*

*Proof.* Write $e_p = (d+1)k + r$ ($0 \le r \le d$). If $v_p' > \lceil e_p/(d+1) \rceil$, then $v_p(P) = 0$.
Otherwise $v_p(P) = \lceil e_p/(d+1) \rceil - v_p'$ and
$v_p(D_d) = \max(0, e_p - d\lceil e_p/(d+1) \rceil) \ge \lceil e_p/(d+1) \rceil - d$, while
$v_p(\operatorname{ord}_{D_d}(b')) = \max(0, v_p(D_d) - v_p')$. Hence
$v_p(P) - v_p(\operatorname{ord}_{D_d}(b')) \le (\lceil e_p/(d+1) \rceil - v_p') - (\lceil e_p/(d+1) \rceil - d - v_p') = d$
(and if $v_p(D_d) < v_p'$, then $v_p(P) \le v_p(D_d) + d - v_p' < d$). $\square$

**Theorem 2.2 (Toy A1+ $w$-Averaged Weyl Bound).** *Under the hypotheses of Toy A1 ($M_{\mathrm{sm}}$ $S$-smooth,
$T = \operatorname{ord}_Q(b)$, $T_S = \prod_{p \in S} p^{v_p(T)}$):*
1. **Degree $d = 1$ (pure geometric series, whenever $D_1 \ge 2$, i.e. $M_{\mathrm{sm}} \nmid (b^{T t_0'} - 1)$):**
   $$|E(L)| \le \left(t_0 \prod_{p \in S} p\right) \cdot T \cdot M_{\mathrm{sm}}^{1/2} (1 + \log M_{\mathrm{sm}}).$$
2. **Degree $d \ge 2$ (for all $L \ge 2 T q$):**
   $$|E(L)| \le C(b, S, d) \cdot L \cdot (\log(2 M_{\mathrm{sm}}))^{\frac{s(d-1) + 1}{2^{d-1}}} \left(\frac{T_S}{M_{\mathrm{sm}}^{\frac{1}{d+1}}} + \frac{T M_{\mathrm{sm}}^{\frac{1}{d+1}}}{L}\right)^{2^{1-d}}.$$

*Proof sketch.* For $d = 1$, $S_r = \sum_{w < q} \sum_{z < Z_w} e(\beta_w + u_w z / D_1)$ has
$|S_r| \le \sum_{w < q} \frac{1}{2\|u_w/D_1\|} \le M_{\mathrm{mult}} D_1(1 + \log D_1)$ by Lemma 2.1,
and $D_1 \le M_{\mathrm{sm}}^{1/2}$. For $d \ge 2$, Hölder's inequality gives
$|S_r|^{2^{d-1}} \le q^{2^{d-1}-1} \sum_{w < q} |S_{r,w}|^{2^{d-1}}$. Applying $(d-1)$-fold Weyl
differencing to each $S_{r,w}$ (length $Z_w \le Z_{\max} = \lceil L_r / q \rceil \le 2 L_r / q$), summing over
$w < q$ using Lemma 2.1 gives for each $H = h_1 \cdots h_{d-1}$:
$$\sum_{w=0}^{q-1} \min\!\left(Z_{\max}, \frac{1}{2\|u_w H / D_d\|}\right) \le M_{\mathrm{mult}}\big(\gcd(H, D_d) Z_{\max} + D_d(1 + \log D_d)\big).$$
Summing over $1 \le h_1, \dots, h_{d-1} < Z_{\max}$ via the exact identity
$$\sum_{1 \le h_1, \dots, h_{d-1} < Z_{\max}} \gcd(h_1 \cdots h_{d-1}, D_d) \le \sum_{\delta \mid D_d} \delta \cdot \tau_{d-1}(\delta)\frac{Z_{\max}^{d-1}}{\delta} = Z_{\max}^{d-1} \tau_d(D_d)$$
and noting $\tau_d(D_d) \le (\log_2(2 M_{\mathrm{sm}}))^{s(d-1)}$ for $S$-smooth $D_d$, dividing by
$L_r^{2^{d-1}}$ yields
$$\frac{|S_r|^{2^{d-1}}}{L_r^{2^{d-1}}} \ll_{b,S,d} \frac{1}{Z_{\max}} + \frac{\tau_d(D_d)}{q} + \frac{D_d(1+\log D_d)}{q Z_{\max}}.$$
Unconditionally $P \ge \frac{M_{\mathrm{sm}}^{1/(d+1)}}{(\prod_{p \in S} p^{v_0}) T_S}$ and
$D_d \le M_{\mathrm{sm}}^{1/(d+1)}$, so $1/Z_{\max} \le \frac{T M_{\mathrm{sm}}^{1/(d+1)}}{T_S L} \le \frac{T M_{\mathrm{sm}}^{1/(d+1)}}{L}$,
giving the two-term bound. $\square$

### 2.2 Sharp Adaptive-$d$ Exponent Table (Toy A1 vs. Toy A1+)

Setting $M_{\mathrm{sm}} = N^\mu$ ($\mu \in [1, s]$), $L = N$, and $T = N^\tau$, Theorem 2.2 replaces
$\min(\frac{\mu}{d+1}, 1 - \frac{\mu}{d})$ with $\min(\frac{\mu}{d+1}, 1 - \frac{\mu}{d+1})$ for all $d \ge 1$
(exact infimum $\frac{2}{5}$ attained at $\mu = \frac{6}{5}$, where $d = 1$ and $d = 2$ cross!).

| Regime | Toy A1 (Pointwise Weyl) | **Toy A1+ ($w$-Averaged Weyl)** | Exact Mechanism / Attained At |
| --- | --- | --- | --- |
| **$s = 1$ (any $p_j \notin S$)** | $n_j \ge Q_j^{3+\varepsilon}$ ($\tau < 1/3$) | **$n_j \ge Q_j^{2+\varepsilon}$ ($\tau < 1/2$)** | Pure $d = 1$ geometric series ($\mu = 1$, zero Weyl!). |
| **General $s \ge 2$, arbitrary $p_j$ ($K_{\mathrm{rg}} = o(N^\delta)$)** | $n_j \ge Q_j^{3+\varepsilon}$ ($\tau < 1/3$) | **$n_j \ge Q_j^{5/2+\varepsilon}$ ($\tau < 2/5$)** | Adaptive $d \in \{1, \dots, \lceil 2s \rceil\}$; worst $\mu = 6/5$. |
| **General $s \ge 2$, no $K_{\mathrm{rg}}$ hyp.** | $n_j \ge T_j^{4+\varepsilon}$ ($\tau < 1/4$) | **$n_j \ge T_j^{10/3+\varepsilon}$ ($\tau < 3/10$)** | $\inf_{\mu \ge 1}\max_{d \ge 1}\min(\frac{\mu}{d+1}, \frac{1}{2}(1-\frac{\mu}{d+1})) = \frac{3}{10}$ at $\mu = 6/5$ ($1/3$ for $s = 1$). |
| **Fixed $S$ with $T_S = 1$** (e.g. $p_j \equiv -1 \pmod{\prod S}$) | $n_j \ge Q_j^{1+\varepsilon}$ ($\tau < 1$) | $n_j \ge Q_j^{1+\varepsilon}$ ($\tau < 1$) | $T_S = 1$ lets $d \to \infty$ (unchanged; sharp for AP-splitting). |
| **Fixed $S$, consecutive primes $p_j$** | $n_j = Q_j^{o(1)}$ | $n_j = Q_j^{o(1)}$ (tighter: $T_j^{5/2+\varepsilon}$) | Carmichael $\lambda(Q_j) = Q_j^{o(1)}$. |

*Python receipts:* `/tmp/verify_line1_t_wall.py` (Test 5: exhaustive check of Lemma 2.1 over
$d \in [1, 6], e \in [1, 34], v' \in [1, 19]$ gives $\max = 0$; adaptive-$d$ infima `0.4000000000`
and `0.3000000000` at $\mu = 1.20000$) and `/tmp/verify_line1_w_avg_exact.py` (9/9 direct
exponential-sum checks for $d = 1, 2$ across $S = \{3\}, \{3, 5\}$ PASS).

---

## 3. Adversarial Gate-1 Audit: The Exact Next Cliff to $\log 2$

Even though Theorem 1.6 and §1.4 completely cross the $T \asymp L$ wall for one (or $O(1)$)
large primes $p$ on a kick-free plateau, moving to dense-prime Wall-C constants such as
$\log 2 = \sum_{n=1}^\infty \frac{1}{n 2^n}$ ($M_N = \operatorname{lcm}(1, \dots, N) = e^{(1+o(1))N}$,
$Q_N = \prod_{2 < p \le N} p = e^{(1+o(1))N}$) hits a **Triple Simultaneous Collapse**:

### Cliff 1: Exponential-to-Polynomial Length Cliff ($L \ll \log M_N$ vs. $M_N^\varepsilon$)
Every exponential-sum method—elementary Korobov ($L \gg M^{1/2}$), Kerr / Bourgain–Garaev
($L \gg M^{1/3}$), and Bourgain (2005) / Bourgain–Chang (2006) ($L \ge M^\varepsilon$)—requires
**polynomial** plateau length $\log L \ge \varepsilon \log M$. At $\log 2$:
- Actual kick-free plateau length between consecutive integers: **$L = 1$** ($\log L / \log M_N = 0$).
- Prime-gap length between consecutive primes $p_j, p_{j+1}$: **$L = O(\log N) = O(\log\log M_N)$**.
- Even a hypothetical full-octave freeze $[N, 2N)$: **$L = N = \Theta(\log M_N) \ll M_N^\varepsilon$**!

### Cliff 2: The Double Squeeze on $\operatorname{ord}_{Q_N}(2)$
For the primorial $Q_N = \prod_{2 < p \le N} p$, $\log Q_N \sim N$, whereas Carmichael's
$\lambda(Q_N) = \operatorname{lcm}_{p \le N}(p - 1)$ satisfies $\log \lambda(Q_N) = \Theta(N / \log N)$:
$$\underbrace{L \le N}_{\text{Logarithmic in } Q_N} \;\ll\; \underbrace{T_N = \operatorname{ord}_{Q_N}(2) \le \lambda(Q_N) = e^{\Theta(N/\log N)} = Q_N^{o(1)}}_{\text{Super-polynomial in } N,\text{ yet sub-polynomial in } Q_N} \;\ll\; \underbrace{Q_N^\varepsilon = e^{\varepsilon N}}_{\text{Korobov / BGK threshold}}.$$
This **double squeeze** simultaneously kills **both** directions:
- AP-splitting (Toy A1 / A1+) fails because $T_N \approx e^{c N / \log N}$ is **exponentially larger** than $L \le N$;
- Korobov / Bourgain (2005) / Bourgain–Chang (2006) fail because $T_N = Q_N^{o(1)} \ll Q_N^\varepsilon$, $L \ll Q_N^\varepsilon$, and $\omega(Q_N) \sim N/\log N \to \infty$ (there are $\Theta(N/\log N)$ simultaneous unfrozen top-octave primes, not $O(1)$).

*Python receipt (`/tmp/verify_line1_t_wall.py`, Test 6):*

| $N$ | $\log Q_N$ | $\log \lambda(Q_N)$ | $\frac{\log \lambda(Q_N)}{\log Q_N}$ | Exact $\log \operatorname{ord}_{Q_N}(2)$ | $\operatorname{ord}_{Q_N}(2) / N$ | $\frac{\log(L=N)}{\log Q_N}$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $100$ | $83.04$ | $24.40$ | $0.29382$ | $23.70$ | $e^{19.1}$ | $0.055460$ |
| $500$ | $473.86$ | $125.92$ | $0.26574$ | $122.23$ | $e^{116.0}$ | $0.013115$ |
| $2{,}000$ | $1{,}939.15$ | $424.30$ | $0.21881$ | $422.51$ | $e^{414.9}$ | $0.003920$ |
| $10{,}000$ | $9{,}895.30$ | $1{,}865.77$ | $0.18855$ | — | — | $0.000931$ |
| $50{,}000$ | $49{,}731.33$ | $8{,}575.21$ | $0.17243$ | — | — | $0.000218$ |

### Cliff 3: Gate-1 Sealing by $4C(n)$ and $F(n)$
Any exponential-sum bound on $E(L) = \sum_{k < L} e(a b^k / M)$ that depends only on $(M_{\mathrm{sm}}, Q, L, \operatorname{ord})$—and
does not incorporate the global numerator constraint separating $\log 2$ and $\pi$ from Wall-C avoiding
orbits—**must fail Gate 1**: $4C(n)$ and $F(n)$ share the exact same exponential denominator growth
($\log M_N \asymp N$) and top-octave $1 \bmod 4$ squarefree prime structure (for $4C$ vs. $\pi$), yet
enforce $>97.5\%$ avoidance via collective anti-phase-locking across all $\Theta(N/\log N)$ active
top-octave primes (Track I's all-or-nothing cliff: omitting even $K = 48$ wrapping primes erases $100\%$
of coherence). Bridging from Line 1 to $\log 2$ therefore cannot come from strengthening plateau
exponential-sum exponents; it requires **Minimal Bridge Lemma A1** (irrationality-triggered
smooth–rough orthogonality across dense continuous kicks).

---

## 4. Tier-2 Lean 4 Formalization Readiness (Advisory Only)

| Result | Elementary? | Estimated Lean 4 Effort (on top of `SimultaneousLTE` / `MultiPrimeExpSum`) |
| --- | --- | --- |
| **Toy A1+ ($w$-averaged Weyl, Theorem 2.2)** | 100% | ~150–200 LOC (`MultiPrimeExpSum` + `SimultaneousLTE` already supply `polyTrunc`, `leadingDen`, `lte_base_step`; needs Lemma 2.1 + $\sum \gcd(H, D) \le Z^{d-1}\tau_d(D)$). |
| **Theorem 1.6 (Elementary $T \asymp L$ crossing up to $p \ll L^{2-\varepsilon}$)** | 100% | ~350–450 LOC (needs Mathlib `GaussSum` for $|\tau(\psi)| = \sqrt{p}$, Lemma 1.3, Lemma 1.5, and `simultaneous_poly_truncation`). |
| **Prime Bourgain (2005) / Composite Bourgain–Chang (2006)** | No | Not Lean-ready (requires finite-field / ring sum-product + BSG + flattening machinery). |
