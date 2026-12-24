# M4 Cycle 7: Rational-Orbit Non-Autonomous Rigidity and Cancelling-Dipole Countermodels (Priority 3 audit)

Research record for [M4-P1 cycle 7](research-log.md#2026-12-23--m4-p1-cycle-7)
(Priority 3 of [m4-non-shadow-obstructions.md §6.3](m4-non-shadow-obstructions.md#63-dark-horse-non-bbp-domain-audit--prioritized-directions-for-cycles-5)).

**Status:** `V` and `PiHexadecimalDisjunctivity` remain **open (0% of a proof)**.
No Lean files are modified here. Cycle 7 closes **Priority 3** with two
definitive results and establishes the **Wave-2 prioritized research roadmap**
for Cycles 8+:
1. **Track 3A (Knockout countermodel theorem — exact cancelling dipoles):**
   Constructs an explicit elementary family of strictly positive forcing
   sequences $c_n \in \mathbb{Q}_{>0}$ with **$y_0 = 0$** ($y_n \in \mathbb{Q}$
   for all $n$), **strictly odd polynomial denominators** for *both* $c_n$ and
   $y_n$, **exact BBP decay** $c_n = \frac{15}{64 n^2} + O(n^{-3})$, **arbitrary
   finite-order monotonicity** $(-1)^j \Delta^j c_n > 0$ ($0 \le j \le K$),
   **transcendental Roth-type weighted sum** $\theta = \sum_{n \ge 0} c_n 16^{-n}$
   with exact irrationality exponent $\mu(\theta) = 2$, optional **asymptotic
   $2$-adic agreement** $v_2(c_n - f_n) \to \infty$ with a rational BBP-like
   forcing, and **permanent strict interval avoidance**
   $y_{n+1} \in [\frac{112}{585}, \frac{4}{15})$ (avoiding $>92.4\%$ of $[0,1)$).
2. **Track 3B (Priority 3 literature audit & Wave-2 roadmap):** Confirms that
   no published theorem (1995–2026) derives orbit density or rules out proper
   limit sets from rationality of the initialized orbit $y_n \in \mathbb{Q}$
   for dense polynomial forcing $c_n = P(n)/Q(n)$; documents why topological
   asymptotic autonomy, limit shadowing, sequential/quenched transfer operators,
   and multiplicative rigidity all fail for $y_0 = 0$; and prioritizes **Wave-2**
   directions targeting the exact two walls left standing by Track 3A
   ($K = \infty$ complete monotonicity / global $2$-adic continuity under
   polynomial odd denominators, followed by global adelic/height probes on
   $c_n \in \mathbb{Q}(n)$ and standalone Lean 4 formalizations).

Frozen exact rational verification packet (zero floating-point drift, all orbit
computations in `fractions.Fraction`):
`/tmp/pi-m4-p1-cycle7-20261223/checker.py`
(SHA-256 `416c6cea689654609397144b77485e957cb222654cc8b028d63c98f140ef689e`) and
`/tmp/pi-m4-p1-cycle7-20261223/receipt.txt`
(SHA-256 `f69f49ecf5137d18287b6fca7d2fb6a8a37423599e2b0382a81a5be3fcea0d6e`,
exit 0).

---

## 1. Track 3A: Positive Odd-Denominator Cancelling Dipoles and Main Theorem

### 1.1 Core mechanism: finite-memory odd-denominator dipoles

Cycle 4 Proposition 6.1(3) constructed an avoiding rational-orbit countermodel
$Y_n^{\mathrm{fake}}$ with $y_0 = 0$ and $D_n \mid L_n$, leaving open whether
combining **strict positivity**, **slow BBP-rate decay** $c_n \asymp 1/n^2$,
**monotonicity/convexity**, and **odd polynomial denominators**
$\operatorname{den}(c_n) = O(n^D)$ forces density (or rules out $\mu(\theta) = 2$).
The mechanism below resolves that question sharply in the negative.

For any integer $r \ge 1$, the denominator $q_r := 16^r + 1$ is **odd**.
Placing the positive fraction $\frac{1}{16^r + 1}$ at two indices $m - r$ and
$m$ (a *cancelling dipole* of span $r$ targeting hex digit $m$) satisfies two
exact identities:
1. **Weighted-sum identity (single hex digit $16^{-m}$):**
   $$\frac{1}{16^r + 1} \cdot 16^{-(m - r)} + \frac{1}{16^r + 1} \cdot 16^{-m} = 16^{-m} \cdot \frac{16^r + 1}{16^r + 1} = 16^{-m}.$$
2. **Exact finite-memory orbit contribution to $y_{n+1} = \{\sum_{j=0}^n c_j 16^{n-j}\}$:**
   - For $n < m - r$: contribution is $0$.
   - For $m - r \le n < m$ (setting $d := m - n \in \{1, \dots, r\}$): only the
     first term has arrived, contributing
     $$\frac{16^{n - (m - r)}}{16^r + 1} = \frac{16^{r - d}}{16^r + 1} \in (0, 16^{-d}).$$
   - For $n \ge m$: both terms have arrived, contributing
     $$\frac{16^{n - (m - r)} + 16^{n - m}}{16^r + 1} = 16^{n - m} \in \mathbb{Z} \equiv 0 \pmod 1.$$

Unlike a single odd-denominator impulse $\frac{1}{16^r - 1}$ (which persists
modulo $1$ forever and forces doubly exponential spacing, yielding a Liouville
$\theta$ with $\mu(\theta) = \infty$; see §1.4), a positive $(16^r + 1)$-dipole
**annihilates identically modulo $1$** as soon as $n \ge m$.

### 1.2 Main Countermodel Theorem ($y_0 = 0$, odd polynomial denominators, $K$-monotonicity, $\mu(\theta) = 2$)

**Base forcing.** Set
$$t_n := \frac{1}{(8n+1)(8n+5)}, \qquad f_n := 16 t_n - t_{n+1} \qquad (n \ge 0).$$
Then $t_0 = \frac{1}{5}$, $t_1 = \frac{1}{117}$,
$\operatorname{den}(f_n) \mid (8n+1)(8n+5)(8n+9)(8n+13)$ is odd and $O(n^4)$,
and
$$f_n = \int_0^1 z^{8n} G(z)\,dz, \qquad G(z) := \frac{(16 - z^8)(1 - z^4)}{4} > 0 \quad (z \in (0, 1)),$$
so $f_n$ is completely monotone with exact BBP leading asymptotic
$f_n = \frac{15}{64 n^2} + O(n^{-3})$, weighted sum
$\sum_{n=0}^\infty f_n 16^{-n} = 16 t_0 = \frac{16}{5}$, and exact prefix sum
$$\sum_{j=0}^n f_j 16^{n-j} = 16^{n+1} t_0 - t_{n+1} \equiv \frac{1}{5} - t_{n+1} \pmod 1 \qquad (\forall n \ge 0).$$

**Dipole perturbation.** Fix any integer $K \ge 1$ and any target binary
sequence $(b_m)_{m \ge 0} \in \{0, 1\}^{\mathbb{N}}$; for our concrete showcase
take the Thue–Morse sequence $b_m = t_m^{\mathrm{TM}} := s_2(m) \bmod 2$. Set
$$R_K := \left\lceil \frac{K}{2} \right\rceil + 1, \qquad r_K(m) := \left\lceil \frac{K+2}{4} \log_2 m \right\rceil + R_K,$$
and choose $m_0 = m_0(K)$ large enough that for all $m \ge m_0$:
1. $m - r_K(m) \ge 2K + 2$ (in particular $m_0 - r_K(m_0) \ge 2K + 2$),
2. $\frac{K+2}{4} \log_2\!\left(1 + \frac{2}{m_0}\right) < 1$ (so $r_K(m+2) - r_K(m) \le 1$, and in particular $r_K(m+1) - r_K(m) \le 1$, for all $m \ge m_0$), and
3. $\frac{K+2}{4} \log_2\!\left(\frac{1}{1 - U_K(m_0)}\right) < 1$, where
   $U_K(m) := \frac{\frac{K+2}{4}\log_2 m + R_K + 1}{m} > \frac{r_K(m)}{m}$ is
   a smooth upper envelope strictly decreasing on $[3, \infty)$ (since
   $\frac{d}{dm}\frac{a\ln m + b}{m} < 0$ for $\ln m > 1 - b/a$ with
   $b = R_K + 1 > 0$). Hence for *all* $m \ge m_0$,
   $\frac{K+2}{4}\log_2\!\bigl(\frac{m}{m - r_K(m)}\bigr) < \frac{K+2}{4}\log_2\!\bigl(\frac{1}{1 - U_K(m_0)}\bigr) < 1$,
   forcing $r_K(m) \le r_K(m - r_K(m)) + 1$ for all $m \ge m_0$
   (verified: $0.405, 0.337, 0.379 < 1$ for our three concrete instances).

Explicitly verified instances (`checker.py` Models 1, 2A, 2B):
$(K=1, R_1=2, m_0=20)$, $(K=2, R_2=2, m_0=40)$, $(K=3, R_3=3, m_0=60)$.
Define for all $n \ge 0$:
$$s_n := \sum_{\substack{m \ge m_0 \\ m - r_K(m) = n}} \frac{b_m}{16^{r_K(m)} + 1} + \mathbf{1}_{n \ge m_0} \frac{b_n}{16^{r_K(n)} + 1}, \qquad c_n := f_n + s_n.$$

**Theorem 1.1 (Polynomial-odd-denominator $K$-monotone avoiding countermodel with $\mu(\theta) = 2$; paper proof + exact `Fraction` check in `checker.py`):**
For every integer $K \ge 1$, the forcing $(c_n)_{n \ge 0}$ and initialized orbit
$y_0 = 0$, $y_{n+1} = \{16 y_n + c_n\}$ satisfy simultaneously:
1. **Strict positivity and $K$-monotonicity:**
   $(-1)^j \Delta^j c_n = \sum_{i=0}^j (-1)^i \binom{j}{i} c_{n+i} > 0$ for all
   $n \ge 0$ and all $0 \le j \le K$.
2. **Exact BBP leading decay:** $c_n = \frac{15}{64 n^2} + O(n^{-3})$ (since
   $0 \le s_n = O(n^{-(K+2)})$).
3. **Strictly odd polynomial denominators for both $c_n$ and $y_n$:** At
   $n = 0$, $s_0 = \sigma_0 = 0$ gives $c_0 = f_0 = \frac{1867}{585}$, $y_0 = 0$,
   and $y_1 = \frac{112}{585}$ (all odd). For every $n \ge 1$,
   $$\operatorname{den}(c_n) \mid \operatorname{den}(f_n)\bigl(16^{r_K(n)}+1\bigr)\bigl(16^{r_K(n)+1}+1\bigr) = O(n^{2K+8}),$$
   $$\operatorname{den}(y_{n+1}) \mid 5(8n+9)(8n+13)\bigl(16^{r_K(n)}+1\bigr)\bigl(16^{r_K(n)+1}+1\bigr) = O(n^{2K+6}),$$
   all odd (in particular $O(n^{10})$ and $O(n^8)$ for $K = 1$).
4. **Exact weighted sum, transcendence, and $\mu(\theta) = 2$:**
   $$\theta := \sum_{n=0}^{\infty} c_n 16^{-n} = \frac{16}{5} + \sum_{m=m_0}^{\infty} b_m 16^{-m} = 3 + \sum_{m=1}^{m_0-1} 3 \cdot 16^{-m} + \sum_{m=m_0}^{\infty} (3 + b_m) 16^{-m}.$$
   Every post-radix hex digit of $\theta$ lies in $\{3, 4\}$, so
   $\theta \in 3 + K_{16, \{3,4\}}$ avoids $14$ of $16$ hex digits. For
   $b_m = t_m^{\mathrm{TM}}$: $\theta$ is irrational (overlap-freeness of
   Thue–Morse + unique $\{3,4\}$ expansion), transcendental (Mahler 1929 /
   Dekking 1977; $\theta - \tau_{16} \in \mathbb{Q}$), and has exact
   irrationality exponent $\mu(\theta) = 2$ (Bugeaud, *Ann. Inst. Fourier*
   61(5) (2011), 2065–2076, Theorem, invariant under rational translation).
5. **Permanent strict interval avoidance:** For every $n \ge 0$,
   $$y_{n+1} = \frac{1}{5} - t_{n+1} + \sigma_n \in \left[\frac{112}{585}, \; \frac{4}{15}\right) \subset (0.19145, \, 0.26667),$$
   where $\sigma_n = \sum_{d \ge 1,\, n+d \ge m_0,\, d \le r_K(n+d)} b_{n+d} \frac{16^{r_K(n+d)-d}}{16^{r_K(n+d)} + 1} \in [0, \frac{1}{15})$.
   Thus the orbit permanently avoids $[0, \frac{112}{585}) \cup [\frac{4}{15}, 1)$
   ($>92.4\%$ of the circle).

*Proof.*
- *Multiplicity and denominators:* Condition 2 gives
  $(m+2) - r_K(m+2) \ge (m - r_K(m)) + 1 > m - r_K(m)$ for all $m \ge m_0$, so
  at most two values of $m \ge m_0$ satisfy $m - r_K(m) = n$, and $s_n$ is a
  sum of at most $3$ fractions. For every term $\frac{b_m}{16^{r_K(m)}+1}$ in
  $s_n$, either $m = n$ or $m - r_K(m) = n$, so monotonicity of $r_K$ and
  Condition 3 yield $r_K(n) \le r_K(m) \le r_K(n) + 1$. Since
  $16^{r_K(n)} < 16^{R_K + 1} n^{K+2}$, clearing denominators gives the exact
  odd divisibility bounds for $\operatorname{den}(c_n)$ ($O(n^{2K+8})$) and,
  since every active dipole in $\sigma_n$ satisfies $n < m$ and
  $m - r_K(m) \le n$ (hence $r_K(m - r_K(m)) \le r_K(n) \le r_K(m) \le r_K(m-r_K(m))+1 \le r_K(n)+1$),
  the exact odd divisibility bound for $\operatorname{den}(y_{n+1})$ ($O(n^{2K+6})$).
- *Weighted sum and orbit:* Non-negativity allows grouping
  $\sum_{n \ge 0} s_n 16^{-n}$ by $m \ge m_0$, giving
  $\sum_{m \ge m_0} b_m 16^{-m}$ by Dipole Identity 1. Grouping
  $\sum_{j=0}^n s_j 16^{n-j}$ by $m \ge m_0$ and applying Dipole Identity 2
  yields $\sum_{j=0}^n s_j 16^{n-j} \equiv \sigma_n \pmod 1$ with
  $0 \le \sigma_n < \sum_{d=1}^\infty 16^{-d} = \frac{1}{15}$. Since
  $\frac{1}{5} - t_{n+1} \in [\frac{112}{585}, \frac{1}{5})$ for all $n \ge 0$,
  $\frac{1}{5} - t_{n+1} + \sigma_n \in [\frac{112}{585}, \frac{4}{15}) \subset (0, 1)$,
  so zero wrap-around occurs and $y_{n+1} = \frac{1}{5} - t_{n+1} + \sigma_n$.
- *$K$-monotonicity:* For $j = 0$, $c_n = f_n + s_n \ge f_n > 0$. For
  $1 \le j \le K$, on $[0, 1]$ we have
  $G(z) = \frac{(16-z^8)(1-z^8)}{4(1+z^4)} \ge \frac{15}{8}(1 - z^8)$.
  Substituting $u = z^8$ ($dz = \frac{1}{8} u^{-7/8}\,du \ge \frac{1}{8}\,du$)
  gives the exact beta-integral lower bound
  $$(-1)^j \Delta^j f_n = \int_0^1 z^{8n}(1 - z^8)^j G(z)\,dz \ge \frac{15}{64} \int_0^1 u^n (1 - u)^{j+1}\,du = \frac{15}{64}\frac{n!\,(j+1)!}{(n+j+2)!} \ge \frac{15}{32 (n+j+2)^{j+2}}.$$
  Because $s_n \ge 0$, only odd $i$ contribute negatively to
  $(-1)^j \Delta^j s_n$:
  $$(-1)^j \Delta^j s_n \ge -\sum_{\substack{1 \le i \le j \\ i \text{ odd}}} \binom{j}{i} s_{n+i} \ge -2^{j-1} \max_{1 \le i \le j} s_{n+i}.$$
  If every $s_{n+i} = 0$ ($1 \le i \le j$), then $(-1)^j \Delta^j c_n \ge (-1)^j \Delta^j f_n > 0$.
  Otherwise, since Condition 2 gives $r_K(m+1) - r_K(m) \le 1$, the map
  $m \mapsto m - r_K(m)$ is non-decreasing for $m \ge m_0$, so any index
  $x = n + i$ with $s_x > 0$ satisfies $x \ge m_0 - r_K(m_0) \ge 2K + 2$, whence
  $n + j + 2 = x + (j - i + 2) \le x + (K + 1) < 2x$. Every term in $s_x$ has
  $m \ge x$, hence $r_K(m) \ge r_K(x)$ and
  $16^{r_K(m)} + 1 > 16^{R_K} x^{K+2}$; with at most $3$ terms,
  $$s_x < \frac{3}{16^{R_K} x^{K+2}} \le \frac{3}{16^{R_K} x^{j+2}} < \frac{3 \cdot 2^{j+2}}{16^{R_K} (n+j+2)^{j+2}} \le \frac{3 \cdot 2^{K+2}}{16^{R_K} (n+j+2)^{j+2}}.$$
  Therefore
  $$2^{j-1} \max_{1 \le i \le j} s_{n+i} < \frac{3 \cdot 2^{2K+1}}{16^{R_K} (n+j+2)^{j+2}} < \frac{15}{32 (n+j+2)^{j+2}} \le (-1)^j \Delta^j f_n,$$
  since $R_K = \lceil K/2 \rceil + 1$ implies
  $16^{R_K} \ge 2^{2K+4} = 16 \cdot 2^{2K} > \frac{64}{5} \cdot 2^{2K} = \frac{32}{5} \cdot 2^{2K+1}$. $\square$

### 1.3 Sharpening variants (lower degree & asymptotic $2$-adic agreement)

1. **Variant A — Lower-degree odd denominators ($O(n^6)/O(n^7)$ for $c_n$, $O(n^5)$ for $y_n$; `checker.py` Models 3A & 3B):**
   For $K = 1, R_1 = 2, m_0 = 20$, zeroing $b_m$ on the short jump buffers
   $\{m \ge m_0 : r_1(m - r_1(m)) \ne r_1(m)\}$ (of length $O(\log m_k)$ around
   each step $m_k = \lfloor 16^{k/3} \rfloor + 1$ of $r_1$) ensures that for
   every $n \ge m_0$, all active dipoles touching $n$ share the *single*
   denominator $16^{r_1(n)} + 1 = O(n^3)$.
   - With cubic base $t_n = \frac{3}{5(2n+1)(2n+3)}$ ($f_n \sim \frac{9}{4n^2}$,
     $\operatorname{den}(f_n) = O(n^3)$, and $K = 1$ strict decrease holds a
     fortiori since $f_n - f_{n+1} = \frac{3}{10}\int_0^1 z^{2n}(16-z^2)(1-z^2)^2\,dz$
     is $\approx 9.6\times$ larger than the BBP base): $\operatorname{den}(c_n) = O(n^6)$,
     $\operatorname{den}(y_n) = O(n^5)$ (all odd, single-denominator divisibility
     asserted in `checker.py`), $y_{n+1} \in [\frac{4}{25}, \frac{4}{15})$.
   - With BBP base $t_n = \frac{1}{(8n+1)(8n+5)}$ ($f_n \sim \frac{15}{64 n^2}$):
     $\operatorname{den}(c_n) = O(n^7)$, $\operatorname{den}(y_n) = O(n^5)$ (all odd,
     single-denominator divisibility asserted in `checker.py`),
     $y_{n+1} \in [\frac{112}{585}, \frac{4}{15})$.
   - *Irrationality:* Between consecutive buffers lie unmodified Thue–Morse
     blocks of length $\sim (16^{1/3} - 1) 16^{k/3} \to \infty$. Because
     Thue–Morse is overlap-free, no unmodified block of length $\ge 2P + 1$ can
     be periodic of period $P$, so $\theta_{\mathrm{buf}} \in 3 + K_{16,\{3,4\}}$
     is irrational.
2. **Variant B — Asymptotic $2$-adic agreement $v_2(c_n - f_n) \to \infty$ with $\mu(\theta) = 2$ (`checker.py` Model 4):**
   Using the shifted dipole identity
   $$\frac{16^v}{16^r + 1} \cdot 16^{-(m+v-r)} + \frac{16^v}{16^r + 1} \cdot 16^{-(m+v)} = 16^{-m}$$
   with $v(m) := \lfloor \frac{1}{4}\log_2 m \rfloor$,
   $r(m) := \lceil \log_2 m \rceil + 2$, and $m_0 = 30$:
   - $r(m) - v(m) \ge \frac{3}{4}\log_2 m + 2$, so each dipole term is
     $< \frac{1}{256 m^3}$. At index $n$, the `end` term ($m = n - v(m) \ge 30$)
     has $(n/m)^3 \le (31/30)^3 < 1.11$, while if two `start` terms coincide at
     $n$ the second has $r(m_2) = r(m_1) + 1$ (contributing
     $< \frac{1}{16 \cdot 256 n^3}$), giving
     $s_n < (1.11 + 1 + \frac{1}{16})\frac{1}{256 n^3} < \frac{3}{256 n^3}$,
     which preserves strict positivity, strict decrease ($K=1$), and exact BBP
     decay $\frac{15}{64 n^2}$;
   - $v_2(c_n - f_n) = v_2(s_n) \ge 4 v(n - v(n)) \to \infty$ as $n \to \infty$
     (verified $\min_{500 \le n \le 1000} v_2(s_n) = 8$). Every dipole $m \ge 30$
     contributing to $s_n$ or active in $\sigma_n$ satisfies
     $m \in [n - v(n),\, n + r(m) - v(m)]$, where $m_{\max} < 2 m_{\min}$ for
     all $n \ge 30$, so $r(m_{\max}) - r(m_{\min}) \le 1$; hence $\operatorname{den}(s_n)$
     and $\operatorname{den}(\sigma_n)$ divide the product of at most two
     consecutive odd factors $(16^r + 1)$ ($r \in \{r(n)-1, r(n), r(n)+1\}$),
     which is $O((n^4)^2) = O(n^8)$, yielding $\operatorname{den}(c_n) = O(n^{12})$
     and $\operatorname{den}(y_{n+1}) = O(n^{10})$ (exact two-factor
     divisibility asserted in `checker.py`), with exact Thue–Morse sum $\theta$
     ($\mu(\theta) = 2$);
   - active dipoles split into $n < m$ (positive sum $< \frac{1}{15}$) and
     $m \le n < m + v(m)$ (negative modulo-$1$ remainder
     $-\sum_{0 \le u < v(n-u),\, n-u \ge m_0} b_{n-u} \frac{16^u}{16^{r(n-u)}+1}$,
     exactness at the jump $n = 4096 = 16^3$ asserted in `checker.py`; since
     $v(n-u) \le v(n)$ and $v(n) - v(n - v(n)) \le 1$ for $n \ge 30$, its
     magnitude is bounded by
     $\sum_{u=0}^{v(n)-1} \frac{16^u}{16^{r(n-v(n))}+1} < \frac{16^{v(n)}}{15 \cdot 16^{r(n-v(n))}} \le \frac{1}{240 (n - v(n))^3} < 10^{-5}$),
     preserving $y_{n+1} \in [0.191, \frac{4}{15})$.
   *(Note on $2$-adic topology: any nonzero $s: \mathbb{N} \to \mathbb{Q}$ with
   $v_2(s_n) \to \infty$ as $n \to \infty$ cannot extend continuously to
   $\mathbb{Z}_2$, since $n + 2^k \to n$ in $\mathbb{Z}_2$ while
   $s_{n + 2^k} \to 0$ in $\mathbb{Q}_2$. Thus Variant B achieves asymptotic
   $2$-adic agreement as $n \to \infty$ while breaking global $\mathbb{Z}_2$-continuity.)*

### 1.4 Contrast benchmark: why cancellation is essential for $\mu(\theta) = 2$

Without cancellation, pairwise-disjoint $2$-adic shells
$m_k = 2^k$, $n_k = 2^{2^k} + 2^{k-1}$ ($v_2(n_k) = k-1$),
$q_k := 16^{2^k} - 1 < n_k^4$, $s_{n_k} = 1/q_k \sim n_k^{-4}$
($s_{n_k} \le \frac{625}{255} n_k^{-4}$; `checker.py` Model 5) still
give strictly positive decreasing odd-polynomial-denominator forcing
($\operatorname{den}(c_n) = O(n^8)$), permanent avoidance
$y_{n+1} \in [\frac{112}{585}, \frac{4}{15})$ (since the disjoint partition
$\{d \ge 1 : v_2(d+n) = k-1\}$ of $\mathbb{Z}_{\ge 1}$ yields
$\sum_{k=1}^K \frac{16^{(n - n_k)\bmod 2^k}}{16^{2^k}-1} = \sum_{d \ge 1,\, v_2(d+n) < K} 16^{-d} < \frac{1}{15}$),
and irrational $\theta$. Moreover, because $2^k \mid 2^K$, the LCM collapses
identically to $\operatorname{lcm}_{k \le K}(16^{2^k} - 1) = 16^{2^K} - 1 < n_K^4 \le n^4$,
so even Model 5 has polynomial orbit denominators $\operatorname{den}(y_{n+1}) = O(n^6)$
(whereas non-divisible periods without cancellation would blow up the LCM).
**However**, $q_k \le n_k^D$ forces doubly exponential spacing
$n_k \ge 16^{2^k/D}$, making $\theta$ **Liouville ($\mu(\theta) = \infty$)**
(and capping monotonicity at $K = 1$ at this spacing). Cancelling dipoles
decisively eliminate the Liouville obstruction, upgrading $\mu(\theta)$ from
$\infty$ to $2$ while simultaneously achieving arbitrary finite $K$-monotonicity.

### 1.5 Frozen exact rational verification summary (`checker.py`)

All 7 models plus the Variant B $n = 4096$ jump-boundary check were verified in
exact `fractions.Fraction` arithmetic with zero floating-point drift
(`receipt.txt` SHA-256 `f69f49ec...`, exit 0):

| Model | $N$ | $K$-monotone | $\operatorname{den}(c_n)$ (odd) | $\operatorname{den}(y_n)$ (odd) | Verified $y_{n+1}$ range | $\theta$ status |
| --- | ---: | --- | --- | --- | --- | --- |
| **1 (Primary)** | 1500 | $K=1$ | $O(n^{10})$ | $O(n^8)$ | $[0.191453, 0.266422]$ | Transcendental, $\mu=2$ |
| **2A** | 800 | $K=2$ | $O(n^{12})$ | $O(n^{10})$ | $[0.191453, 0.266421]$ | Transcendental, $\mu=2$ |
| **2B** | 600 | $K=3$ | $O(n^{14})$ | $O(n^{12})$ | $[0.191453, 0.266421]$ | Transcendental, $\mu=2$ |
| **3A (Buffer, cubic $f$)** | 1000 | $K=1$ | $O(n^6)$ | $O(n^5)$ | $[0.160000, 0.266421]$ | Irrational ($K_{16,\{3,4\}}$) |
| **3B (Buffer, BBP $f$)** | 1000 | $K=1$ | $O(n^7)$ | $O(n^5)$ | $[0.191453, 0.266421]$ | Irrational ($K_{16,\{3,4\}}$) |
| **4 ($v_2(c_n-f_n)\to\infty$)** | 1000 | $K=1$ | $O(n^{12})$ | $O(n^{10})$ | $[0.191453, 0.266421]$ | Transcendental, $\mu=2$ |
| **5 (Contrast: $2$-adic shells)** | 400 | $K=1$ | $O(n^8)$ | $O(n^6)$ | $[0.191453, 0.266667]$ | Irrational, Liouville ($\mu=\infty$) |

---

## 2. Track 3B: Priority 3 Literature Audit (Why No Existing Dynamical Rigidity Theorem Applies)

A dedicated literature survey (1995–2026) confirms that **no published theorem**
uses rationality of the initialized orbit $y_n \in \mathbb{Q}$ (from $y_0 = 0$)
to rule out proper limit sets for dense rational forcing $c_n = P(n)/Q(n)$:

1. **Bailey–Crandall (2001, *Exp. Math.* 10(2), 175–190) & Lagarias (2001,
   *Exp. Math.* 10(3), 355–368):** Lagarias Theorem 3.1 proves that for any
   $c_n \to 0$, $(y_n)$ and $(\{b^n \theta\})$ share the exact same limit points
   and equidistribution status; Theorem 3.3 characterizes rationality / eventual
   periodicity for perturbed $b$-expansions (with the ensuing discussion noting
   that general $c_n \to 0$ produce irrational non-normal constants);
   Hypothesis A (rational vs. equidistributed dichotomy for $c_n = P(n)/Q(n)$)
   remains completely open (cf. Bugeaud, *Distribution Modulo One and
   Diophantine Approximation*, Cambridge Univ. Press, 2012).
2. **Asymptotically autonomous dynamics & limit shadowing:**
   Mischaikow–Smith–Thieme (*Trans. AMS* 347(5) (1995), 1669–1685) show every
   $\omega$-limit set of $x_{n+1} = T_b(x_n) + c_n$ ($c_n \to 0$) is chain
   recurrent for $T_b$, and Eirola–Nevanlinna–Pilyugin (*Numer. Funct. Anal.
   Optim.* 18(1–2) (1997), 75–92) prove limit shadowing for expanding maps.
   Both are blind to Cantor avoidance: every closed $T_b$-invariant subshift
   $X_w$ is topologically mixing (hence chain recurrent), and limit shadowing
   constructs avoiding orbits just as easily as dense ones (Cycle 3 Theorem 4.2).
3. **Sequential / quenched expanding maps:** Conze–Raugi (*Contemp. Math.* 430
   (2007), 89–121), Aimino–Nicol–Vaienti (*Probab. Theory Related Fields*
   162(1–2) (2015), 233–274), and Haydn–Nicol–Török–Vaienti (*Trans. AMS*
   369(8) (2017), 5293–5316) establish sequential/quenched ergodic, CLT, and
   almost-sure invariance theorems via transfer operators for **Lebesgue-a.e.
   seed $x_0$**. They cannot distinguish whether the single deterministic seed
   $x_0 = 0$ lies outside the measure-zero avoiding set of Hausdorff dimension
   $\log_{16}(15) \approx 0.9767$.
4. **Multiplicative rigidity & sparse-kick rational orbits:** Rank-2
   multiplicative rigidity (Furstenberg 1967/1970;
   Bourgain–Lindenstrauss–Michel–Venkatesh 2009; Shmerkin 2019; Wu 2019;
   Austin 2022; Algom–Baker–Shmerkin 2022) requires commuting $\times a, \times b$
   actions or self-similar measures, unavailable for single-base additive
   forcing. The only known rational-orbit theorems (Stoneham 1973;
   Bailey–Crandall 2002; Bourgain–Chang 2006; Bailey–Borwein 2013; our Cycle 5
   Theorems A & B) require kick-free plateaus $\ge D_n^\delta$.

---

## 3. Exact Remaining Boundary and Wave-2 Prioritized Roadmap (Cycles 8+)

### 3.1 What Cycles 1–7 have closed vs. what remains standing

Combining Cycles 1–7, **none** of the following hypotheses—even taken
simultaneously—force visitation/equidistribution of $y_{n+1} = \{16 y_n + c_n\}$:
- rational initialized orbit ($y_0 = 0$, $y_n \in \mathbb{Q}$),
- strictly positive exact BBP-decay forcing $c_n = \frac{15}{64 n^2} + O(n^{-3})$,
- arbitrary finite $K$-monotonicity $(-1)^j \Delta^j c_n > 0$ ($0 \le j \le K$),
- strictly odd polynomial denominators for *both* $c_n$ and $y_n$,
- asymptotic $2$-adic agreement $v_2(c_n - f_n) \to \infty$ as $n \to \infty$,
- transcendental Roth-type weighted sum $\theta$ ($\mu(\theta) = 2$),
- single-prime shadows, multi-base Furstenberg/Shmerkin/Wu, $z = 16$ / $z \to 1^-$
  $G$-function vs. $2$-Mahler separation.

Every valid proof of `V` must therefore cross one of the **exact three global
analytic/algebraic walls** broken by Theorem 1.1:
1. **Wall A (Complete monotonicity $K = \infty$ + polynomial odd denominators):**
   $c_n = \int_0^1 x^n\,d\mu(x)$ for a positive Borel Hausdorff-moment measure
   $\mu \ge 0$ on $[0,1]$ *jointly with* $\operatorname{den}(c_n) = O(n^D)$ odd.
2. **Wall B (Global $2$-adic continuity/analyticity on $\mathbb{Z}_2$ + polynomial odd denominators):**
   $n \mapsto c_n$ extends continuously (or locally analytically) to
   $\mathbb{Z}_2$ *jointly with* $\operatorname{den}(c_n) = O(n^D)$ odd and
   real BBP decay $c_n \asymp 1/n^2$ (`m4-two-adic-models.md` kept $\mathbb{Z}_2$-analyticity
   only with exponential odd denominators $3^{4n+12}$).
3. **Wall C (Global rational-function forcing $c_n = R(n) \in \mathbb{Q}(n)$):**
   actual BBP forcing $A(n)$ — Bailey–Crandall Hypothesis A in full strength.

### 3.2 Wave-2 Prioritized Research Directions (Cycles 8+)

1. **Wave-2 Priority 1 (Cycle 8 — ACTIVE NEXT): Testing Walls A & B ($K = \infty$ Hausdorff-moment rigidity & Global $\mathbb{Z}_2$-continuity under polynomial odd denominators).**
   - *Track 8A (Wall B):* Determine whether any non-rational sequence
     $c_n \in \mathbb{Z}_{(2)}$ can simultaneously be globally continuous (or
     locally analytic) on $\mathbb{Z}_2$, have polynomial odd denominators
     $\operatorname{den}(c_n) = O(n^D)$, and decay in $\mathbb{R}$ like
     $c_n \asymp 1/n^2$ (probing real+$2$-adic Pólya–Carlson / Mahler-basis
     rigidity: either prove such a sequence must be rational, collapsing Wall B
     directly onto Wall C, or construct a $\mathbb{Z}_2$-continuous polynomial-denominator
     avoiding countermodel!).
   - *Track 8B (Wall A):* Determine whether a non-rational Hausdorff moment
     sequence $c_n = \int_0^1 x^n\,d\mu(x)$ ($\mu \ge 0$ on $[0,1]$) can have
     polynomial odd denominators $\operatorname{den}(c_n) = O(n^D)$ and produce
     an irrational avoiding $\theta$ (testing Stieltjes/Hankel/Bernstein
     positivity constraints vs. explicit non-rational completely monotone
     rational-moment constructions).
2. **Wave-2 Priority 2 (Cycle 9): Global Adelic / Height-Product-Formula & Multi-Prime Coherence on actual rational-function forcing $c_n = A(n)$ (Wall C).**
   - Probe whether linking *all* primes simultaneously via the adelic product
     formula $\prod_v |y_n|_v = 1$ (exact numerator height vs. $L_n$-denominator
     cancellation and cross-prime residue coupling across all odd primes $p$
     simultaneously, rather than a single fixed prime $p = 17$) yields any
     nontrivial invariant or hits an exact adelic obstruction.
3. **Wave-2 Priority 3 (Standalone Lean 4 + Mathlib Formalization — Priority 4 carryover):**
   - Formalize the genuinely new, 100% elementary, zero-external-axiom
     standalone theorems produced in Cycles 1–7 (strictly separated from `V`,
     which remains open):
     - **Rank #1 (Flagship):** Cycle 5 **Theorems A & B** (unconditional
       $b$-normality for all finite pairwise-multiplicatively-independent
       Stoneham sums and all $S$-smooth BBP constants);
     - **Rank #2 (Fast win):** Cycle 3 Theorem 4.2 + Cycle 4 Prop. 6.1(3) +
       Cycle 5 Prop. 1.1 + Cycle 7 Theorem 1.1 directly on `PiDisjunctivity/BBP/`;
     - **Rank #3:** Cycle 6 Prop. 1.1 exact $2$-adic closed form for $H(16)$
       and $H_\infty(1/16) = 0$.

**Wave-2 stop/pivot rule:** Even if Cycle 8 collapses Wall A or Wall B onto
Wall C, `V` remains at `0%` (open Bailey–Crandall Hypothesis A). If Cycles 8–9
do not uncover a concrete mechanism bypassing Hypothesis A for $c_n = A(n)$,
pivot immediately to **Wave-2 Priority 3** (standalone Lean 4 + Mathlib
formalization of Cycle 5 Theorems A & B and Cycle 7 Theorem 1.1) rather than
running indefinite obstruction-mapping cycles.

**Decision:** Close Priority 3 formally and advance immediately to **Wave-2
Priority 1 (Cycle 8: Walls A & B — $K = \infty$ complete monotonicity &
global $\mathbb{Z}_2$-continuity under polynomial odd denominators)**.
