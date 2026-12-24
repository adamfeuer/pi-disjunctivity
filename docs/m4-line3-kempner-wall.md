# M4 Tier-1 Line 3: Structural Audit of the 1-Parameter Kempner Wall ($\kappa - \log 2 \notin \mathbb{Z}[1/2]$)

*Date: 2026-12-24.*
*Follow-up to:* [m4-toys-a1-b1-b2.md](m4-toys-a1-b1-b2.md) (§2, Toy B1 Case 2),
[m4-mahler-separation.md](m4-mahler-separation.md), and
[m4-adelic-wall-c.md](m4-adelic-wall-c.md).

**Status:** The 1-parameter Kempner wall
$$\kappa - \log 2 \notin \mathbb{Z}[1/2], \qquad \kappa := \sum_{k=0}^\infty \frac{1}{2^{2^k}} \approx 0.8164215090218931\dots$$
(equivalently: $\log 2$ has infinitely many `1`-bits at non-power-of-$2$ positions,
or $e^{\kappa} \neq 2 e^{M/2^L}$ for all $M, L \in \mathbb{Z}$) remains **open (`0%`)**,
and thereby seals Toy B1 Case 2 ($c_k = 1$ eventually), `IsDisjunctive 2 (Real.log 2)`,
and `PiHexadecimalDisjunctivity` (`V`). No Lean files are modified here.

This audit tests **four previously unprobed angles** tailored specifically to the
single fixed constant $\kappa$ and establishes four exact structural results alongside
the exact first unsupported implication sealing every route:

1. **Exact Altered-Seed BBP Carry & Wrap-Around Theorem (Theorem 1.1):**
   Contrary to the naive expectation that $k_n^* = 1$ everywhere off powers of $2$,
   the altered-seed $\log 2$ orbit ($y_0^* = \kappa - \log 2$) undergoes an **exact**
   wrap-around exit at $n_*(k) = 2^{k+1} - k$ for **every** $k \ge 1$ (proved in five
   elementary lines via Jensen's inequality $\frac{1}{n+2} < R_n < \frac{1}{n+1}$),
   producing a deterministic three-regime carry block (`1`s, a single carry `2` at
   $2^{k+1}-k$, and $k$ consecutive `0`s ending at $2^{k+1}$). Under
   $\log 2 = \kappa - M/2^L$, its shifted-exponent non-$2$-Mahler piece
   $\frac{1-2z}{1-z}\sum z^{2^{k+1}-k}$ carries the exact factor $(1 - 2z)$ and
   cancels cleanly into $(1 - 2z)(Y(z) - E(z)) = H(z) - D(z)$.
2. **All-Primes $p$-Adic Non-Obstruction & Universal Linear-Form Sealing (Propositions 1.2–1.4):**
   (a) For every prime $p$ (including $p = 2$, where $H(2) = -\log_2(-1) = 0$ and
   $v_2(y_n) \ge -\lfloor \log_2 n \rfloor$), $Y(p) \in p\mathbb{Z}_p$ converges and
   $1 - 2 z_0 \in \mathbb{Z}_p^\times$ is a unit on all of $|z_0|_p < 1$, imposing
   **zero** $p$-adic obstruction on any $D(z) \in \mathbb{Z}[[z]]$.
   (b) The zero-initialized $\log 2$ orbit satisfies $\log v_n = n + o(n)$ unconditionally
   (positive prime compression). Single-point approximation $|(1-y_n) - R_n| = \delta_n$
   peaks at $n = 2^k$ with exponent $\log 2 \approx 0.69315 < 1$ (sealed by
   $\rho_{\mathrm{BBP}}(\log 2) = 1/\log 2 > 1$); an apparent super-Liouville trap
   at $n = 2^{k-1}$ (formal exponent $\frac{3\log 2}{1+\log 2} \approx 1.228 > 1$)
   cancels $S_n$ identically and collapses back to $\mu(\kappa) = 2$.
   (c) Because $v_2(\operatorname{lcm}(1,\dots,N)) = \lfloor \log_2 N \rfloor = o(N)$,
   **no** integral linear form $\int_0^1 \frac{P_N(t)}{2-t}\,dt$ (even with arbitrary
   Rukhadze/Hata/Marcovecchio prime elimination) can gain a linear $2$-adic saving
   against $2^M$; crossing it against $\kappa$'s dyadic truncations always demands
   $D_N^2 |P_N(2)| |I_N| < 1/4$, which is equivalent to the impossible bound
   $\mu(\log 2) < 2$.
3. **Exact Odd-$u$ Kempner Collapse in Euler's Binary Product (Theorem 2.1 & Prop. 2.2):**
   Iterating $H(z) - H(z^2) = \log(1+z)$ gives Euler's identity
   $\log 2 = \sum_{k=0}^\infty \log(1 + 2^{-2^k})$ and a one-parameter partial-peeling
   family for $\log 2 - 2^{-A}\kappa$ (for $A=1$: $\log 2 - \frac{1}{2}\kappa$, not
   $\frac{3}{2}\kappa - \log 2$). Grouping all $m = 2^a u$ ($a \ge 0$, $u$ odd) reveals
   an **exact total cancellation** of every odd-$u$ Kempner function $f(z^u)$ with
   coefficient $\frac{1}{u}(1 - \sum_{a \ge 1} 2^{-a}) = 0$, reassembling identically
   back to $H(z) = -\log(1-z)$. Truncating at $N = 2^K$ produces the simultaneous
   approximation $|\log(\frac{2^N-1}{2^{N-1}}) - P_K/2^{N/2}| \sim \frac{1}{2} 2^{-2N}$,
   which strictly shifts $2^{-N}$ into $\log(1 - 2^{-N})$ without creating extra
   Diophantine leverage beyond $\mu(\kappa) = 2$.
4. **Literature & Operator Closure (Section 3):**
   Quantitatively audits Baker / Waldschmidt / Laurent–Mignotte–Nesterenko (1995),
   Mahler (1932) / Baker (1965) Padé bounds for $e^{p/q}$, Bennett, Mahler–Nishioka /
   Adamczewski–Faverjon (2017, 2026), and $p$-adic $\log_p$ (Brumer 1967, Fuchs–Pham
   2015); gives a 3-line branch-point proof that $H(z) = -\log(1-z)$ is
   $\sigma_2$-algebraically independent over $\mathbb{C}(z)$; and contrasts
   **$\kappa - e \notin \mathbb{Q}$** (an immediate 1-line theorem from Shallit 1979 +
   Hurwitz 1891) with **$\kappa - \log 2 \notin \mathbb{Z}[1/2]$** (sealed by the
   open boundedness of partial quotients of $\log 2$).

Self-contained zero-dependency Python verification packet (exact `fractions.Fraction`
and 320-digit `decimal.Decimal`, exit `0`):
`/tmp/verify_m4_line3_kempner_wall.py`
(SHA-256 `0d7071046cdc6cefaf12c1a5a7b0711533b0eb25eca0d4b6cde3bc4784a03238`).

---

## 1. Angle 1: Exact BBP Carry Sequence, $p$-Adic Evaluation, and Archimedean Denominator Structure

### 1.1 Exact BBP Recurrence and Altered-Seed Carry Theorem

For $\log 2 = \sum_{n=1}^\infty \frac{1}{n 2^n}$, define the $1$-indexed BBP recurrence
($n \ge 1$) with initial seed $y_0 \in [0, 1)$:
$$2 y_{n-1} + \frac{1}{n} = k_n + y_n, \qquad k_n := \left\lfloor 2 y_{n-1} + \frac{1}{n} \right\rfloor \in \{0, 1, 2\}, \qquad y_n \in [0, 1).$$
Setting $Y(z) := \sum_{n=0}^\infty y_n z^n$, $H(z) := -\log(1-z) = \sum_{n=1}^\infty \frac{z^n}{n}$,
and $K(z) := \sum_{n=1}^\infty k_n z^n$, multiplying $y_n - 2 y_{n-1} = \frac{1}{n} - k_n$
by $z^n$ and summing $n \ge 1$ gives the exact generating-function identity
$$(1 - 2z) Y(z) = y_0 + H(z) - K(z).$$
Let $S_n := \sum_{j=1}^n \frac{2^{n-j}}{j}$ and $R_n := \sum_{j=1}^\infty \frac{1}{(n+j) 2^j} = \int_0^1 \frac{t^n}{2-t}\,dt$,
which satisfy $2^n \log 2 = S_n + R_n$ and the exact tail recurrence
$2 R_{n-1} - \frac{1}{n} = R_n$. For any seed $y_0$,
$$y_n = \{2^n(\log 2 + y_0) - R_n\} = \{2^n(\log 2 + y_0)\} - R_n + e_n, \qquad e_n := \mathbf{1}\bigl[\{2^n(\log 2 + y_0)\} < R_n\bigr] \in \{0, 1\},$$
and writing $d_n \in \{0, 1\}$ for the $n$-th fractional binary digit of $\log 2 + y_0$
($D(z) := \sum_{n=1}^\infty d_n z^n$, $E(z) := \sum_{n=0}^\infty e_n z^n$ with $e_0 := 0$ when
$\log 2 + y_0 < 1$), the carry–digit identity holds identically:
$$k_n - d_n = 2 e_{n-1} - e_n \quad (n \ge 1), \qquad K(z) - D(z) = (2z - 1) E(z).$$

Specializing to the **altered-seed Kempner orbit** $y_0^* := \kappa - \log 2 \approx 0.12327432846\dots$
(so $\log 2 + y_0^* = \kappa$, $d_n = \mathbf{1}[n \in \{2^k\}]$, and
$\delta_n := \{2^n \kappa\} = \sum_{2^j > n} 2^{n - 2^j}$):

**Theorem 1.1 (Exact Wrap-Around Crossover and Carry Sequence for Limit $\kappa$; paper proof + verified $n \le 256$, $k \le 30$ in `[1]`):**
*For the altered-seed $\log 2$ orbit with $y_0^* = \kappa - \log 2$, the wrap-around
indicator $e_n^* = \mathbf{1}[\delta_n < R_n]$ satisfies $e_0^* = e_1^* = 0$ and, for
**every** integer $k \ge 1$,*
$$e_n^* = \begin{cases} 1 & \text{if } 2^k \le n \le 2^{k+1} - k - 1, \\ 0 & \text{if } 2^{k+1} - k \le n \le 2^{k+1} - 1. \end{cases}$$
*Consequently, $k_1^* = 1$, $k_2^* = 0$, and for every $k \ge 1$ the carry sequence
$k_n^*$ has the exact three-regime block structure on $(2^k, 2^{k+1}]$:*
$$k_n^* = \begin{cases} 1 & \text{if } 2^k + 1 \le n \le 2^{k+1} - k - 1 \quad (\text{length } 2^k - k - 1), \\ 2 & \text{if } n = 2^{k+1} - k \quad (\text{single wrap-around exit}), \\ 0 & \text{if } 2^{k+1} - k + 1 \le n \le 2^{k+1} \quad (\text{length } k \text{ zero-run}). \end{cases}$$

*Proof.* On each dyadic interval $[2^k, 2^{k+1}-1]$, $\delta_n = \sum_{j \ge k+1} 2^{n - 2^j}$
is strictly increasing in $n$ while $R_n = \sum_{j=1}^\infty \frac{1}{(n+j)2^j}$ is
strictly decreasing in $n$; hence $\delta_n - R_n$ crosses $0$ at most once. Because
$\sum_{j=1}^\infty 2^{-j} = 1$ and $\sum_{j=1}^\infty j 2^{-j} = 2$, strict convexity
of $x \mapsto \frac{1}{n+x}$ gives by Jensen's inequality (plus monotonicity) the
universal two-sided bound
$$\frac{1}{n + 2} < R_n < \frac{1}{n + 1} \qquad (\forall n \ge 1).$$
1. At $n_2 := 2^{k+1} - k$ ($k \ge 1$): $n_2 + 1 = 2^{k+1} - k + 1 > 2^k$, so
   $R_{n_2} < \frac{1}{n_2 + 1} < 2^{-k} < \delta_{n_2}$, proving $e_{n_2}^* = 0$.
2. At $n_1 := 2^{k+1} - k - 1$: for $k = 1$ ($n_1 = 2$), direct evaluation gives
   $\delta_2 < 0.2657 < 0.2725 < R_2$. For all $k \ge 2$, $n_1 + 2 = 2^{k+1} - k + 1 < 2^{k+1}$, so
   $$R_{n_1} - 2^{-(k+1)} > \frac{1}{2^{k+1} - k + 1} - \frac{1}{2^{k+1}} = \frac{k - 1}{2^{k+1}(2^{k+1} - k + 1)} > \frac{k - 1}{2^{2k+2}},$$
   whereas
   $$\delta_{n_1} - 2^{-(k+1)} = \sum_{j \ge k+2} 2^{n_1 - 2^j} < 2 \cdot 2^{n_1 - 2^{k+2}} = 2^{-2^{k+1} - k} < \frac{1}{2^{2k+2}} \le \frac{k-1}{2^{2k+2}}$$
   (since $2^{k+1} + k > 2k + 2 \iff 2^{k+1} > k + 2$, true for all $k \ge 2$). Hence
   $\delta_{n_1} < R_{n_1}$, proving $e_{n_1}^* = 1$.

Finally, $e_1^* = 0$ (since $\delta_1 > 0.63 > R_1 \approx 0.386$), and substituting $e_n^*$
and $d_n = \mathbf{1}[n = 2^k]$ into $k_n^* = d_n + 2 e_{n-1}^* - e_n^*$ yields the
exact block formula for all $n \ge 1$. $\square$

**Generating-function collapse under $\log 2 = \kappa - M/2^L$:**
If the zero-initialized $\log 2$ orbit ($y_0 = 0$) satisfies $\log 2 = \kappa - M/2^L$,
then $\{2^n \log 2\} = \delta_n$ and $y_n = y_n^*$ for all $n \ge L$, whence $k_n = k_n^*$
for all $n \ge L + 1$. Choosing $K_0$ with $2^{K_0} > L$, the exact tail generating
function of $K(z) = \sum_{n=1}^\infty k_n z^n$ is (verified at $z = 1/3$ to error
$1.10 \times 10^{-323}$ in `[1]`):
$$K(z) = P_K(z) + \frac{z}{1 - z}\sum_{k \ge K_0} z^{2^k} + \frac{1 - 2z}{1 - z}\sum_{k \ge K_0} z^{2^{k+1} - k},$$
where $P_K \in \mathbb{Z}[z]$ has degree $\le 2^{K_0}$. Notice that the shifted-exponent
lacunary series $\sum_{k \ge K_0} z^{2^{k+1} - k}$ is **not** $2$-Mahler
($(z^2)^{2^{k+1}-k} = z^{2^{k+2}-2k} \neq z^{2^{k+2}-(k+1)}$), so $K(z)$ itself is not
$2$-Mahler; however, its non-$2$-Mahler piece carries the **exact factor $(1 - 2z)$**
and cancels identically when inserted into $(1 - 2z) Y(z) = H(z) - K(z)$, reducing to
$$(1 - 2z)\bigl(Y(z) - E(z)\bigr) = H(z) - D(z).$$
At the Archimedean pole $z = 1/2$, the residue condition is merely $H(1/2) = D(1/2)$,
i.e. $\log 2 = \kappa - M/2^L$ itself (tautological).

### 1.2 All-Primes $p$-Adic Evaluation and Universal Unit Non-Obstruction

Unlike $\pi$'s base-16 BBP orbit (where $v_2(y_n) \ge 0$), $\log 2$'s base-2 forcing
$1/n$ introduces $2$-adic denominators $v_2(1/n) = -v_2(n)$ (e.g., $y_2 = 1/2$,
$y_4 = 11/12$). Nevertheless, the exact valuation bound $v_p(y_n) \ge -\lfloor \log_p n \rfloor$
holds for **every** prime $p$ and every $n \ge 1$ (since $y_n \equiv \sum_{j=1}^n \frac{2^{n-j}}{j} \pmod 1$).
Because $n - \lfloor \log_p n \rfloor \ge 1$ for all $p \ge 2$ and $n \ge 1$, the series
$Y(p) = \sum_{n=1}^\infty y_n p^n$ converges in $p\mathbb{Z}_p$ for every prime $p$.

**Proposition 1.2 (Universal All-Primes $p$-Adic Non-Obstruction; verified mod $2^{60}, 3^{35}, 5^{35}, 7^{35}$ in `[2]`):**
1. *For the actual zero-initialized $\log 2$ orbit, $(1 - 2p) Y(p) = H(p) - K(p)$ holds
   in $p\mathbb{Z}_p$ for every prime $p$. At $p = 2$, $H(2) = -\log_2(-1) = 0$, giving
   $3 Y(2) = K(2)$ and $3(Y(2) - E(2)) = D(2)$. Under $\log 2 = \kappa - M/2^L$,
   $D(2) = P_D(2) + \sum_{k \ge K_0} 2^{2^k} \in 2\mathbb{Z}_2$ is a transcendental $2$-adic
   Kempner value and $K(2) = P_K(2) - 2\sum_{k \ge K_0} 2^{2^k} + 3\sum_{k \ge K_0} 2^{2^{k+1}-k} \in 2\mathbb{Z}_2$.*
2. *For **every** prime $p$ and **every** $z_0 \in \mathbb{C}_p$ with $|z_0|_p < 1$,
   $1 - 2 z_0 \in \mathcal{O}_{\mathbb{C}_p}^\times$ is a $p$-adic unit (specifically
   $1 - 4 = -3 \in \mathbb{Z}_2^\times$ at $p = 2$, and $1 - 2p \equiv 1 \pmod p$ for odd $p$).
   Consequently, for **every** sequence $D(z) \in \mathbb{Z}[[z]]$ (including $D \equiv 0$
   and $D(z) = f(z)$), the formal solution $W^*(z) = \frac{H(z) - D(z)}{1 - 2z} \in \mathbb{Q}[[z]]$
   satisfies $v_p(w_n^*) \ge -\lfloor \log_p n \rfloor$ and converges on all of $|z|_p < 1$
   with $(1 - 2 z_0) W^*(z_0) = H(z_0) - D(z_0)$.*
3. *Meanwhile $z = 1/2$ lies outside the open unit disk $|z|_p < 1$ for every prime $p$
   ($|1/2|_2 = 2 > 1$, $|1/2|_p = 1$ for odd $p$). Thus no $p$-adic evaluation of
   $(1 - 2z) Y(z) = H(z) - K(z)$ imposes any obstruction on $D(z)$ or $K(z)$.*

### 1.3 Denominator Growth, Archimedean Approximation, and Universal Sealing of Linear Forms

Write the zero-initialized $\log 2$ orbit as $y_n = u_n / v_n$ in lowest terms ($v_n \ge 1$).

**Proposition 1.3 (Unconditional Denominator Growth $\log v_n = n + o(n)$ and Odd-Prime Sylow Invariance; verified $n \le 120$ in `[3]`):**
1. *For every fixed $H \ge 1$ and every odd prime $p \in (n/(H+1), n/H]$ with $p^2 > n$,
   Fermat's Little Theorem ($2^p \equiv 2 \pmod p$) gives the exact prime-compression
   congruence*
   $$p y_n \equiv 2^n \sum_{r=1}^H \frac{1}{r 2^r} \pmod p.$$
   *Because every partial sum $C_H := \sum_{r=1}^H \frac{1}{r 2^r} > 0$ is strictly positive,
   all primes $p > \max(\operatorname{num}(C_H), H)$ in $(n/(H+1), n/H]$ divide $v_n$
   (in particular $858/858$ top-octave odd primes $p \in (n/2, n]$ divide $v_n$ for
   $n \le 120$). Letting $H \to \infty$ alongside $v_n \mid \operatorname{lcm}(1, \dots, n)$
   yields $\log v_n = \psi(n) - o(n) = n + o(n)$ unconditionally.*
2. *Because $1 - y_n = (v_n - u_n)/v_n$ shares the exact reduced denominator $v_n$ with
   $y_n$ (so $v_p(1 - y_n) = v_p(y_n) = -v_p(v_n)$ for all $p \mid v_n$), and because
   $y_n = \{S_n\}$ is defined purely from $1/j$ independent of $\kappa$, neither $v_p(y_n)$
   nor $v_p(1 - y_n)$ can detect whether $\log 2 = \kappa - M/2^L$.*

Now assume $\log 2 = \kappa - M/2^L$ and test whether approximating the transcendental
tail $R_n = \int_0^1 \frac{t^n}{2-t}\,dt$ by $1 - y_n$, or by **any** finite linear
combination / differencing of $y_n$, yields a contradiction:

1. **Single-point approximation $1 - y_n \approx R_n$:**
   On the wrapped interval $n \in [2^k, 2^{k+1} - k - 1]$ ($2^k \ge L$),
   $|(1 - y_n) - R_n| = \delta_n = 2^{n - 2^{k+1}} + O(2^{n - 2^{k+2}})$. Against
   $v_n = e^{n + o(n)}$, the approximation exponent is
   $$\alpha(n) := \frac{-\log \delta_n}{\log v_n} = \left(\frac{2^{k+1}}{n} - 1\right)\log 2 + o(1),$$
   strictly decreasing across $[2^k, 2^{k+1})$ with maximum at the left endpoint $n = 2^k$:
   $$\alpha_{\max} = \alpha(2^k) = \log 2 \approx 0.693147 < 1$$
   (verified: `0.68031` at $n = 32$, `0.73050` at $n = 64$, approaching $\log 2$). This is
   strictly sub-Liouville, sealed directly by $\rho_{\mathrm{BBP}}(\log 2) = 1/\log 2 \approx 1.4427 > 1$.
2. **Resolution of the $n = 2^{k-1}$ subtraction trap:**
   At $n = 2^k - m$ ($1 \le m \le 2^{k-1}$), subtracting $2^{-m}$ from $\delta_n = 2^{-m} + 2^{-(2^k + m)} + \dots$
   gives $|(2^{-m} + e_n - y_n) - R_n| = 2^{-(2^k + m)} + \dots$ with denominator
   $\le 2^m v_n = (2/e)^m e^{2^k + o(2^k)}$. At the extreme $m = n = 2^{k-1}$, the formal
   ratio $\frac{-\log(2^{-3n})}{\log((2e)^n)} = \frac{3\log 2}{1 + \log 2} \approx 1.22815$
   exceeds $1$! **However, this is an algebraic tautology:** substituting
   $R_n = 2^n \log 2 - S_n$ and $y_n = S_n - I_n$ ($I_n = \lfloor S_n \rfloor$) cancels
   $S_n$ identically, collapsing the error to
   $$\left|\frac{I_n + 1 + 2^{-n}}{2^n} - \log 2\right| = 2^{-4n} + 2^{-8n} + \cdots = (2^{2n})^{-2},$$
   which is merely $\kappa$'s own $\mu = 2$ quadratic truncation at denominator $2^{2n}$
   (not an approximation to an independent constant).
3. **Differencing and arbitrary polynomial / Padé–Legendre–Marcovecchio linear forms:**
   Because $2^j y_n - y_{n+j} \equiv -\sum_{i=1}^j \frac{2^{j-i}}{n+i} \pmod 1$ cancels
   $2^n \log 2$ completely (reducing to a seed-independent identity on $R_n$), any
   nontrivial linear combination $\sum_{j=0}^N a_j y_j$ ($P_N(t) = \sum_{j=0}^N a_j t^j \in \mathbb{Z}[t]$,
   $P_N(2) \neq 0$) maps via $R_j = \int_0^1 \frac{t^j}{2-t}\,dt$ directly to an integral
   linear form in $\log 2$:
   $$P_N(2) \log 2 - Q_N = I_N := \int_0^1 \frac{P_N(t)}{2 - t}\,dt, \qquad D_N Q_N \in \mathbb{Z}, \quad D_N \mid \operatorname{lcm}(1, \dots, N).$$

**Proposition 1.4 (Universal Sealing of All Integral Linear Forms Against $\kappa$):**
*No sequence of integral linear forms $P_N(2)\log 2 - Q_N = I_N$ with $D_N Q_N \in \mathbb{Z}$
and $D_N \mid \operatorname{lcm}(1, \dots, N)$—even with arbitrary Rukhadze, Hata, or
Marcovecchio prime elimination—can contradict $\log 2 = \kappa - M/2^L$ by cross-multiplying
against $\kappa$'s dyadic truncations $2^M \log 2 - A = O(2^{-M})$ ($M = 2^K$).*

*Proof.* Eliminating $\log 2$ between $P_N(2)\log 2 - Q_N = I_N$ and
$2^M \log 2 - A = \varepsilon_M$ ($|\varepsilon_M| \asymp 2^{-M}$) gives the rational
cross-determinant $\Delta := 2^M Q_N - A P_N(2) = P_N(2) \varepsilon_M - 2^M I_N$ with
denominator dividing $D_N^{\mathrm{odd}} \cdot \max(1, 2^{v_2(D_N) - M})$, where
$D_N^{\mathrm{odd}}$ is the odd part of $D_N$. Since $D_N \mid \operatorname{lcm}(1, \dots, N)$,
$$v_2(D_N) \le v_2(\operatorname{lcm}(1, \dots, N)) = \lfloor \log_2 N \rfloor = o(N),$$
so **no** prime-elimination scheme can produce a linear $2$-adic saving $v_2(D_N) \asymp N$;
hence $D_N^{\mathrm{odd}} = D_N \cdot 2^{-o(N)}$. Forgetting the $2^{o(N)}$ factor, forcing
$|D_N^{\mathrm{odd}} \Delta| < 1$ requires both $D_N |P_N(2)| 2^{-M} < 1/2$ and
$D_N 2^M |I_N| < 1/2$. Multiplying these two inequalities eliminates $M$ and forces
$$D_N^2 |P_N(2)| |I_N| < \frac{1}{4} \cdot 2^{o(N)}.$$
Writing $|P_N(2)| \sim e^{\alpha N}$, $D_N \sim e^{\gamma N}$, $|I_N| \sim e^{-\beta N}$,
this inequality is $2\gamma + \alpha - \beta < 0 \iff \frac{\alpha + \gamma}{\beta - \gamma} < 1$,
which would prove $\mu(\log 2) \le 1 + \frac{\alpha + \gamma}{\beta - \gamma} < 2$,
contradicting Dirichlet's theorem ($\mu(\xi) \ge 2$ for every irrational $\xi$). $\square$

---

## 2. Angle 2: Exact $\sigma_2$-Coupling, Euler's Binary Product, and Odd-$u$ Kempner Collapse

Both $f(z) := \sum_{k=0}^\infty z^{2^k}$ and $H(z) := -\log(1-z)$ satisfy exact
$\sigma_2$-identities on $|z| < 1$:
$$f(z) - f(z^2) = z, \qquad H(z) - H(z^2) = -\log(1-z) + \log(1-z^2) = \log(1+z).$$
Iterating the second identity yields the logarithm of Euler's binary product
$\prod_{k=0}^\infty (1 + z^{2^k}) = \frac{1}{1-z}$:
$$H(z) = \sum_{k=0}^\infty \log(1 + z^{2^k}) \qquad (|z| < 1), \qquad \log 2 = \sum_{k=0}^\infty \log(1 + 2^{-2^k}).$$

### 2.1 Partial-Peeling Family and Exact Odd-$u$ Kempner Collapse

Expanding $\log(1 + z^{2^k}) = \sum_{m=1}^\infty \frac{(-1)^{m-1}}{m} z^{m 2^k}$ and
peeling off the first $A + 1$ power-of-$2$ indices $m = 1, 2, 4, \dots, 2^A$ using
$\sum_{k=0}^\infty z^{2^a \cdot 2^k} = f(z) - \sum_{j=0}^{a-1} z^{2^j}$ yields the exact
one-parameter family (verified for $A = 0, \dots, 4$ at $z = 1/2$ to error
$\le 3.74 \times 10^{-318}$ in `[4]`):
$$H(z) - \frac{1}{2^A} f(z) = \sum_{j=0}^{A-1}\left(\frac{1}{2^j} - \frac{1}{2^A}\right) z^{2^j} + \sum_{k=0}^\infty \left(\log(1 + z^{2^k}) - z^{2^k} + \sum_{a=1}^A \frac{z^{2^a \cdot 2^k}}{2^a}\right).$$
In particular, at $z = 1/2$:
- **$A = 0$:** $\log 2 - \kappa = \sum_{k=0}^\infty \bigl(\log(1 + 2^{-2^k}) - 2^{-2^k}\bigr)$.
- **$A = 1$:** $\log 2 - \frac{1}{2}\kappa = \frac{1}{4} + \sum_{k=0}^\infty \bigl(\log(1 + 2^{-2^k}) - 2^{-2^k} + \frac{1}{2} 2^{-2^{k+1}}\bigr)$
  *(note the exact coefficient $-\frac{1}{2}\kappa$ rather than $\frac{3}{2}\kappa - \log 2$:
  since $\log 2 - \kappa = -\frac{1}{2}(\kappa - \frac{1}{2}) + \dots$, moving
  $-\frac{1}{2}\kappa$ to the left leaves $\log 2 - \frac{1}{2}\kappa$)*.

Now write every integer $m \ge 1$ uniquely as $m = 2^a u$ ($a \ge 0$, $u \ge 1$ odd) and
define the odd-$u$ Kempner function $f_u(z) := f(z^u) = \sum_{k=0}^\infty z^{u \cdot 2^k}$
($\kappa_u := f_u(1/2) = \sum_{k=0}^\infty 2^{-u 2^k}$).

**Theorem 2.1 (Exact Odd-$u$ Kempner Collapse; paper proof + verified at $z = 1/2, 1/3$ for $u \in \{1,3,5,7\}$ to $3 \times 10^{-320}$ in `[4]`):**
*For every odd integer $u \ge 1$ and $|z| < 1$, the total contribution of all indices
$m = 2^a u$ ($a \ge 0$) to $H(z) = \sum_{k=0}^\infty \log(1 + z^{2^k})$ eliminates
$f(z^u)$ identically:*
$$C_u(z) := \sum_{a=0}^\infty \frac{(-1)^{2^a u - 1}}{2^a u} \sum_{k=0}^\infty z^{2^a u \cdot 2^k} = \frac{1}{u}\underbrace{\left(1 - \sum_{a=1}^\infty \frac{1}{2^a}\right)}_{=\,0} f(z^u) + \frac{1}{u}\sum_{j=0}^\infty \frac{z^{u \cdot 2^j}}{2^j} = \frac{1}{u}\sum_{j=0}^\infty \frac{z^{u \cdot 2^j}}{2^j},$$
*and summing over all odd $u \ge 1$ recovers $\sum_{u \text{ odd}} C_u(z) = \sum_{n=1}^\infty \frac{z^n}{n} = H(z)$.*

*Proof.* Since $(-1)^{2^a u - 1}$ equals $+1$ for $a = 0$ and $-1$ for all $a \ge 1$,
substituting $\sum_{k=0}^\infty z^{2^a u \cdot 2^k} = f(z^u) - \sum_{j=0}^{a-1} z^{u \cdot 2^j}$
(absolutely convergent on $|z| < 1$) gives
$$C_u(z) = \frac{1}{u} f(z^u) - \frac{1}{u}\sum_{a=1}^\infty \frac{1}{2^a} f(z^u) + \frac{1}{u}\sum_{a=1}^\infty \frac{1}{2^a}\sum_{j=0}^{a-1} z^{u \cdot 2^j} = \frac{1}{u}\sum_{j=0}^\infty z^{u \cdot 2^j}\sum_{a=j+1}^\infty \frac{1}{2^a} = \frac{1}{u}\sum_{j=0}^\infty \frac{z^{u \cdot 2^j}}{2^j}. \qquad \square$$

**Why the series-peeling route is sealed (three independent obstructions):**
1. *No $\mu \ge 3$ leverage even from isolated $\kappa_u$:* For every odd $u \ge 1$,
   $\kappa_u = \sum_{k=0}^\infty (2^u)^{-2^k}$ is a Fredholm–Kempner number in base
   $B = 2^u \ge 2$; by Shallit (*J. Number Theory* 11 (1979), 209–217), every $\kappa_u$
   has bounded partial quotients, hence exact irrationality measure $\mu(\kappa_u) = 2$
   (because $2^{k+1}/2^k = 2$ regardless of $u$).
2. *Destruction of lacunarity at finite $A$:* In the finite-$A$ remainder
   $\sum_{k=0}^\infty g_A(2^{-2^k})$, each summand contains the transcendental term
   $\log(1 + 2^{-2^k})$, and expanding even the $k = 0$ term ($\log(3/2)$) populates
   every integer power $2^{-m}$ with denominator $m \cdot 2^m$.
3. *Total cancellation as $A \to \infty$:* Peeling all powers of $2$ drives the
   coefficient $2^{-A}$ of $\kappa$ to $0$, collapsing identically back to the tautology
   $\log 2 = \sum_{n=1}^\infty \frac{1}{n 2^n}$.

### 2.2 Truncated Euler Product: Simultaneous Approximation and Why It Collapses Back to $\mu(\kappa) = 2$

Truncating $\prod_{k=0}^\infty (1 + 2^{-2^k}) = 2$ at $K$ ($\prod_{k=0}^{K-1} (1 + 2^{-2^k}) = 2(1 - 2^{-N})$
with $N := 2^K$) gives the exact identity (verified for $K = 2 \dots 7$ to $10^{-290}$ in `[4]`):
$$(\kappa - \log 2) - \left(\sum_{k=0}^{K-1} \frac{1}{2^{2^k}} - \log\bigl(2(1 - 2^{-N})\bigr)\right) = f(2^{-N}) + \log(1 - 2^{-N}) = \frac{1}{2} 2^{-2N} - \frac{1}{3} 2^{-3N} + \frac{3}{4} 2^{-4N} - \cdots$$

**Proposition 2.2 (Quadratic-to-Quartic Amplification & Exact Height Trade-Off):**
*If $\kappa - \log 2 = r = M/2^L \in \mathbb{Z}[1/2]$, then for every $K$ with
$2^{K-1} \ge L$ (setting $N = 2^K$ and $P_K := 2^{N/2}(\sum_{k=0}^{K-1} 2^{-2^k} - r) \in \mathbb{Z}$),
the rational numbers $\alpha_K := \frac{2^N - 1}{2^{N-1}}$ ($H(\alpha_K) = 2^N$) and
$\beta_K := \frac{P_K}{2^{N/2}}$ ($H(\beta_K) \asymp 2^{N/2}$) satisfy*
$$\left|\log\alpha_K - \beta_K\right| = \frac{1}{2} 2^{-2N} + O(2^{-3N}) \asymp H(\alpha_K)^{-2} \asymp H(\beta_K)^{-4}, \qquad \left|e^{\beta_K} - \alpha_K\right| = 2^{-2N} + O(2^{-3N}).$$
*However, this yields **no** genuine Diophantine gain over $|\log 2 - \beta_K| \asymp H(\beta_K)^{-2}$:*
writing $\log \alpha_K - \beta_K = (\log 2 - \beta_K - 2^{-N}) + (\log(1 - 2^{-N}) + 2^{-N})$
shows that both bracketed terms are individually $O(2^{-2N})$; the $-2^{-N}$ term of
$\log(1 - 2^{-N})$ simply absorbs $\kappa$'s $2^{-N}$ term at the cost of inflating
$H(\alpha_K)$ from $2$ to $2^N$. Similarly, cancelling to $O(2^{-3N})$ via
$\alpha_{K,3} = 4(1 - 2^{-N})^2(1 - 2^{-2N})$ inflates $H(\alpha_{K,3}) = 2^{4N}$,
degrading the height exponent from $2$ to $3/4$.

---

## 3. Angle 3: Quantitative Audit of Published Transcendence & Diophantine Engines

We test whether any published theorem touches either $\kappa - \log 2 \notin \mathbb{Z}[1/2]$
directly or its truncated consequence $|\log \alpha_K - \beta_K| \sim \frac{1}{2} 2^{-2N}$
($H(\alpha_K) = 2^N$, $H(\beta_K) \asymp 2^{N/2}$):

| Method / Published Result | Quantitative Bound on Target | Exact Reason Sealed |
| --- | --- | --- |
| **Padé to $e^x$ at $x = p/q$** (Mahler 1932; Baker 1965) | $\|e^{p/q} - a/b\| > \exp(-C q \log q) = \exp(-C' N 2^{N/2})$ | Clearing $q^m$ in $q^m R_m(p/q) \sim (e x^2 q / (4m))^m$ forces $m \gtrsim q = 2^{N/2}$; doubly exponential in $N$ vs. $2^{-2N}$. (No $2$-adic saving in $B_m(p/q)$ since $p$ is odd.) |
| **Linear forms in logs** (Baker–Wüstholz 1993; Laurent–Mignotte–Nesterenko 1995; Waldschmidt 2000) | $\log\|\log\alpha_K - \beta_K\| > -C h(\alpha_K)\log H(\beta_K) \approx -C' N^2$ | Quadratic in $N$ vs. linear $-(2\log 2) N$. Even conjectural Lang–Waldschmidt allows $(H(\alpha_K)^2 H(\beta_K)^2)^{-1} \approx 2^{-3N} \ll 2^{-2N}$. |
| **Irrationality measure $\mu(\log 2)$** (Rukhadze 1987; Hata 1990; Marcovecchio 2009: $\mu \le 3.57455$) | $N_1(\log 2, N) \ge \frac{\log_2 N}{\log_2 \mu(\log 2)} \approx 0.544 \log_2 N$ | Strictly below $N_1(\kappa, N) = \lfloor\log_2 N\rfloor + 1$; beating $1.000 \log_2 N$ via $\mu(\log 2)$ alone requires $\mu(\log 2) < 2$ (impossible). |
| **Bennett (2001/2003) / Shifted Legendre on $\log(1 - 2^{-N})$** | Sharp $\mu(\log(1 - 2^{-N})) \to 2$, but $\log(2(1-2^{-N})) = \log(1 + \frac{2^N-2}{2^{N-1}})$ has argument $\approx 1$ | Clearing $\frac{2^N-2}{2^{N-1}}$ multiplies denominators by $2^{(N-1)m}$, degrading $\mu \sim C N$; splitting off $\log(1-2^{-N}) \approx -2^{-N}$ reverts to $\mu(\kappa) = 2$. |
| **Mahler–Nishioka (1996); Philippon (2015); Adamczewski–Faverjon (2017, *Ann. Math.* 2026)** | Proves algebraic/linear independence ONLY within Mahler function classes | $H(z) = -\log(1-z)$ is **$\sigma_2$-algebraically independent** over $\mathbb{C}(z)$ (Prop. 3.1 below); $\theta \circ \sigma_2 = 2\sigma_2 \circ \theta$ blocks combining $G$-functions with Mahler's method. |
| **$p$-adic $\log_p$** (Brumer 1967; Fuchs–Pham 2015/2016) & **$p$-adic Mahler** | Transcendence of $\log_p(\alpha)$ and $\sum p^{2^k}$ in $\mathbb{Q}_p$ | No ring transfer $\mathbb{R} \to \mathbb{Q}_p$ for $\sum 2^{-2^k}$ (diverges in every $\mathbb{Q}_p$: $|2^{-2^k}|_2 = 2^{2^k} \to \infty$, $|2^{-2^k}|_p = 1$); generating-function check at $z = p$ is vacuous (Prop. 1.2). |
| **Direct binary prefix certification** (`[5]`) | $512$ ones in first $1000$ bits of $\log 2$; non-power-of-$2$ `1`-bit at $n = 1000$ | Rules out $\kappa - \log 2 = M/2^L$ for all $L < 1000$ (and all $M \in \mathbb{Z}$), but no finite prefix rules out arbitrarily large $L$. |

**Proposition 3.1 (3-Line Branch-Point Proof of $\sigma_2$-Algebraic Independence of $H(z) = -\log(1-z)$):**
*The functions $\{H(z^{2^k}) : k \ge 0\}$ are algebraically independent over $\mathbb{C}(z)$.*

*Proof.* Suppose $P(z, H(z), H(z^2), \dots, H(z^{2^r})) = 0$ is a nontrivial polynomial
relation over $\mathbb{C}(z)$ of minimal index $r \ge 0$ (so $\deg_{X_r} P \ge 1$). Let
$\zeta_{2^r} := e^{2\pi i / 2^r}$ be a primitive $2^r$-th root of unity. For every
$0 \le j < r$, $\zeta_{2^r}^{2^j} \neq 1$, so $H(z^{2^j}) = -\log(1 - z^{2^j})$ is
holomorphic in a neighborhood of $z = \zeta_{2^r}$, whereas $H(z^{2^r}) = -\log(1 - z^{2^r})$
has a logarithmic branch point at $z = \zeta_{2^r}$ (whose monodromy around $\zeta_{2^r}$
shifts $H(z^{2^r}) \mapsto H(z^{2^r}) - 2\pi i$ while fixing $z$ and all $H(z^{2^j})$,
$j < r$). Iterating monodromy gives infinitely many distinct roots of the nonzero
polynomial $X \mapsto P(z, H(z), \dots, H(z^{2^{r-1}}), X)$ over the field of germs
meromorphic at $\zeta_{2^r}$, a contradiction. $\square$

### Sharp Contrast: $\kappa - e \notin \mathbb{Q}$ Is Immediately Proved, While $\kappa - \log 2 \notin \mathbb{Z}[1/2]$ Is Sealed by Partial-Quotient Boundedness

By Shallit (1979; verified through 120 terms in `[5]`), $\kappa$ has bounded partial
quotients $\in \{1, 2, 4, 6\}$, and any rational Möbius transformation preserves
boundedness of partial quotients (explicitly, if $a_n(\kappa) \le 6$, then every
partial quotient of $\kappa - M/2^L$ satisfies $a_n(\kappa - M/2^L) \le 8 \cdot 4^L$).
- **Immediate 1-line theorem ($\kappa - e \notin \mathbb{Q}$):** Because Hurwitz's
  continued fraction for $e = [2; 1, 2, 1, 1, 4, 1, \dots]$ has unbounded partial
  quotients ($a_{3k-1}(e) = 2k \to \infty$), $e$ is not badly approximable, so
  $e \neq \frac{a\kappa + b}{c\kappa + d}$ for all $a,b,c,d \in \mathbb{Z}$ with
  $ad - bc \neq 0$ (in particular $\kappa - e \notin \mathbb{Q}$).
- **Why $\kappa - \log 2 \notin \mathbb{Z}[1/2]$ fails this test:** Showing
  $\limsup_{n \to \infty} a_n(\log 2) = \infty$ would immediately prove
  $\kappa - \log 2 \notin \mathbb{Q}$ (closing Toy B1 Case 2 completely), but whether
  $\log 2$ has unbounded partial quotients is a classical open problem. (In the first
  120 partial quotients of $\log 2$, $\max a_n = 52$, which only rules out $L \le 1$.)

---

## 4. Exact Verdict and First Unsupported Implication

**Verdict:** The 1-parameter Kempner wall $\kappa - \log 2 \notin \mathbb{Z}[1/2]$ is
**genuinely sealed** against every BBP carry/wrap-around, $p$-adic generating-function,
Archimedean denominator/Sylow, Padé–Legendre–Marcovecchio linear-form, Euler binary
product / $\sigma_2$-peeling, Baker–Waldschmidt–LMN, and pure Mahler–Nishioka attack.

**Exact First Unsupported Implication (shared across all four angles):**
Proving $\kappa - \log 2 \notin \mathbb{Z}[1/2]$ requires **at least one** of three
currently unproved breakthroughs in Diophantine approximation / transcendence theory:
1. *Cross-class transcendence:* separating a value of a $G$-function ($H(1/2) = \log 2$,
   closed under $\theta = z\frac{d}{dz}$) from a value of a $2$-Mahler function
   ($f(1/2) = \kappa$, closed under $\sigma_2: z \mapsto z^2$) despite
   $\theta \circ \sigma_2 = 2\sigma_2 \circ \theta$ and Proposition 3.1;
2. *Continued-fraction unboundedness of $\log 2$:* proving $\limsup_n a_n(\log 2) = \infty$
   (beating Shallit's badly approximable barrier for $\kappa - r$); or
3. *Sub-Liouville / $2$-adic-restricted approximation to $\log 2$:* proving an
   effective Ridout-type / $S$-unit bound $\|2^n \log 2\| \gg 2^{-(1-\delta) n}$ (or
   equivalently $N_1(\log 2, N) > (1 + \varepsilon)\log_2 N$, beating $\mu(\log 2) \ge 2$).

Until one of (1)–(3) is breached, Toy B1 Case 2 remains cleanly and sharply blocked at
this single 1-parameter wall.
