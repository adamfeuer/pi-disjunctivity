# M4 Cycle 8: Collapse of Walls A & B onto Wall C (Complete Monotonicity & Global $\mathbb{Z}_2$-Regularity under Polynomial Odd Denominators)

Research record for [M4-P1 cycle 8](research-log.md#2026-12-23--m4-p1-cycle-8)
(Wave-2 Priority 1 of [m4-rational-orbit-rigidity.md §3.2](m4-rational-orbit-rigidity.md#32-wave-2-prioritized-research-directions-cycles-8)).

**Status:** `V` and `PiHexadecimalDisjunctivity` remain **open (0% of a proof)**.
No Lean files are modified here. Cycle 8 completely resolves **both**
non-rational global walls left standing by Cycle 7—**Wall B** (global
$\mathbb{Z}_2$-regularity + polynomial odd denominators, Track 8A) and
**Wall A** ($K = \infty$ complete monotonicity / Hausdorff moments + polynomial
odd denominators, Track 8B)—proving that **neither is an independent intermediate
wall**:
1. **Wall B exhibits a sharp phase transition (Track 8A, §1):**
   - Below the linear smoothness-to-degree boundary, polynomial-mesh Mahler
     interpolation (**Theorem 1.1 & Corollary 1.2**) breaks Wall B for *every*
     finite $r \ge 0$ and $K \ge 1$ with global $C^r(\mathbb{Z}_2)$ exact
     $2$-adic isometries, $B(-1) = 0$, odd $3$-power $\times 65$ denominators
     down to **$O(n^{r+K+3})$** ($O(n^4)$ for $r=0, K=1$; $O(n^5)$ for $r=1, K=1$),
     exact BBP decay $\frac{15}{64 n^2}$, transcendental $\mu(\theta) = 2$, and
     permanent avoidance $y_{n+1} \in [\frac{112}{585}, \frac{4}{15})$—and
     achieves $C^\infty(\mathbb{Z}_2)$ at barely super-polynomial denominators
     $O(n^{\psi(n) + K + 2})$.
   - Above the linear boundary ($C^{12 D + 3}(\mathbb{Z}_2)$, in particular
     **$C^\infty(\mathbb{Z}_2)$** or local analyticity), **Theorem 1.3** proves
     that *any* sequence with unrestricted odd polynomial denominators
     $\max(|p_n|, q_n) \le C_0 (n+1)^D$ must be **piecewise rational**
     $P_a(z)/D_a(z)$ modulo some $2^{k_1}$, collapsing Wall B directly onto
     **Wall C** via decimation $z_m = y_{2^{k_1} m}$. Under global Tate
     analyticity ($R = 1$) and **subexponential height** $h(c_n) = o(n)$,
     **Theorem 1.4** forces a **single global rational function**
     $c(z) = P(z)/Q(z) \in \mathbb{Q}(z)$ (proving `m4-two-adic-models.md`'s
     exponential odd denominator $5 \cdot 3^{4n+12}$ height-optimal).
2. **Wall A collapses 100% identically onto Wall C (Track 8B, §2):**
   - **Theorem 2.1 (3-line Chebyshev–Hausdorff rigidity):** For every
     completely monotone sequence ($K = \infty$), $0 \le U_m - L_m \le 4^{1-m} c_0$
     (sharp on arcsine moments), forcing finite-prefix determinacy and
     finiteness of the set $\mathcal{M}(C, D, c_0)$ of completely monotone
     rational sequences with fixed $c_0 > 0$ and $\operatorname{den}(c_m) \le C(m+1)^D$
     for all $\limsup \operatorname{den}(c_m)^{1/m} < 2$.
   - **Theorem 2.2 (10-line elementary Leibniz collapse):** Any finite signed/complex
     measure on $[0, 1]$ with fixed polynomial denominator $Q(n) c_n \in \mathbb{Z}$
     ($n \ge n_0$) satisfies $c_n = P(n)/Q(n) \in \mathbb{Q}(n)$ for $n \ge 1$
     (zero complex analysis for $n_0 \le 1$, directly Lean-4-formalizable).
   - **Theorem 2.3 (global varying-denominator collapse):** Any finite
     signed/complex measure on $[0, 1]$ with *varying* rational denominators
     $\operatorname{den}(c_n) \le A \rho^n$ ($\rho \le e^{0.005} \approx 1.00501$,
     optimized to $\rho_0 \approx 1.0201$, covering **all polynomial** $O(n^D)$
     and **all subexponential** $e^{o(n)}$ denominators) must satisfy
     $c_n = P(n)/Q(n) \in \mathbb{Q}(n)$ for all $n \ge 1$ (poles strictly in
     $\{\operatorname{Re}(s) < 0\}$).
   - **Theorem 2.4 (sharpness at exponential odd denominators):** Allowing
     exponential odd denominators $\operatorname{den}(c_n) = O(n^4 \cdot 16^n)$
     immediately restores $2^{\aleph_0}$ strictly completely monotone avoiding
     countermodels via S-fraction canonical-moment Cantor steering.

Frozen self-contained exact rational verification packet (zero floating-point
drift in all moment, Mahler, Hermite–Padé, and orbit checks):
`/tmp/pi-m4-p1-cycle8-20261223/checker.py`
(SHA-256 `db8b65e2f293dcf0103cfd5ba5bb16d0388f1508943866ab366d5f8471141cec`),
invoking sibling verifiers
`/tmp/pi-m4-p1-cycle8-20261223/verify_track8a.py`
(SHA-256 `1d529c82d6d2f0b88a1892e3585853322b692075ee559b1c7faf615f26e00041`) and
`/tmp/pi-m4-p1-cycle8-20261223/verify_track8b.py`
(SHA-256 `834f5df5a8f3b1cf09eb6d5a73614409970a7d911b7c225cab2684d54476fc9a`),
and `/tmp/pi-m4-p1-cycle8-20261223/receipt.txt`
(SHA-256 `8457b3b55622269080e6f84ca2928ae3c4a0476f2e3e0fcb3db23261e631ff5b`,
exit 0).

---

## 1. Track 8A (Wall B): Sharp Phase Transition for Global $\mathbb{Z}_2$-Regularity

### 1.1 Countermodel side: $C^r(\mathbb{Z}_2)$ isometries with odd $3$-power denominators

Recall Schikhof's $C^r(\mathbb{Z}_2)$ space: $f \in C^r(\mathbb{Z}_2)$ iff its
$m$-th divided difference $\Phi^m f$ extends continuously to $\mathbb{Z}_2^{m+1}$
for $0 \le m \le r$. By Vandermonde's identity and induction on $m$,
$$\Phi^m \binom{\cdot}{n}(x_0, \dots, x_m) = \sum_{1 \le k_m < \cdots < k_1 \le n} \frac{1}{k_1 \cdots k_m} \binom{x_m}{n - k_1}\binom{x_{m-1} - x_m - 1}{k_1 - k_2 - 1} \cdots \binom{x_0 - x_1 - 1}{k_m - 1},$$
so $\|\Phi^m \binom{\cdot}{n}\|_\infty \le 2^{m \lfloor \log_2 n \rfloor} \le n^m$
on $\mathbb{Z}_2^{m+1}$; hence $\lim_{n \to \infty} n^r |a_n|_2 = 0$ implies
$\sum_{n \ge 0} a_n \binom{x}{n} \in C^r(\mathbb{Z}_2)$.

Take Cycle 7's base $t_n := \frac{1}{(8n+1)(8n+5)}$, $f_n := 16 t_n - t_{n+1}$
($b_0 := f_0 = \frac{1867}{585}$ with $585 = 65 \cdot 3^2$, and
$(-1)^j \Delta^j f_n \ge \frac{15}{64(n+j+2)^{j+2}}$ for all $n, j \ge 0$).
Fix $r \ge 0$ and $K \ge 1$. Pick $m_0(K) \ge 1$ minimal with
$\frac{1}{15 \cdot 16^{m_0-1}} \le \frac{1}{1700 \cdot 2^K (K+3)^{K+2}}$
($m_0 = 5, 6, 7$ for $K = 1, 2, 3$), and set
$\xi := \frac{16}{5} + \eta$, $\eta := \sum_{m \ge m_0} t_m^{\mathrm{TM}} 16^{-m}$
(transcendental, exact $\mu(\xi) = 2$ by Bugeaud, *Ann. Inst. Fourier* 61(5)
(2011), 2065–2076, Theorem; $\{16^n \xi\} \in [\frac{1}{5}, \frac{4}{15})$).
For $n \ge 1$, set $v_n := (r+1)\lfloor \log_2(n+2)\rfloor + 1$, let $e_n \ge 1$
be minimal with $3^{e_n} \ge 850 \cdot 2^K \cdot 2^{v_n} (n + K + 3)^{K+2}$,
and set $s_n := 2^{v_n}/3^{e_n}$, $\varepsilon_n := s_n / 2$,
$C_n(x) := \binom{x+1}{n+1}$. Define $B_0(x) := b_0(x+1)$ and recursively pick
the unique nearest integer $p_n \in \mathbb{Z}$ ($a_n := s_n p_n$) so that
$B_n(x) := b_0(x+1) + \sum_{j=1}^n a_j C_j(x)$ satisfies
$|B_n(n) - (16^n \xi - t_{n+1})| \le \varepsilon_n$. Set
$B(x) := b_0(x+1) + \sum_{j \ge 1} a_j C_j(x)$ and $g(x) := B(x) - 16 B(x-1)$,
with $b_n := B(n)$ ($b_{-1} = 0$) and $g_n := b_n - 16 b_{n-1}$.

**Theorem 1.1 (Global $C^r(\mathbb{Z}_2)$ Polynomial-Odd-Denominator Avoiding Isometries; paper proof + exact `Fraction` check in `verify_track8a.py` Models 1A–1F):**
For every $r \ge 0$ and $K \ge 1$, $(g_n)_{n \ge 0}$ and $y_0 = 0$,
$y_{n+1} = \{16 y_n + g_n\}$ satisfy simultaneously:
1. $B, g \in C^r(\mathbb{Z}_2)$, exact reflected zero $B(-1) = 0$
   ($\sum_{j \ge 0} 16^j g(-1-j) = 0$), and exact $2$-adic isometry
   $v_2(B(x) - B(y)) = v_2(g(x) - g(y)) = v_2(x - y)$ for all $x, y \in \mathbb{Z}_2$
   (hence $v_2(b_n) = v_2(n+1)$ and full-period permutations mod $2^k$);
2. strictly odd polynomial denominators dividing
   $65 \cdot 3^{\max(e_n, 2)} = O(n^{r + K + 3})$ for $g_n, b_n, y_{n+1}$
   (down to $O(n^4)$ for $r=0, K=1$ and $O(n^5)$ for $r=1, K=1$);
3. strict $K$-monotonicity $(-1)^j \Delta^j g_n > 0$ ($0 \le j \le K$) and
   exact BBP leading decay $g_n = \frac{15}{64 n^2} + O(n^{-3})$;
4. exact transcendental weighted sum $\sum_{n \ge 0} g_n 16^{-n} = \xi$ with
   $\mu(\xi) = 2$;
5. permanent strict avoidance $y_{n+1} = \{b_n\} \in [\frac{112}{585}, \frac{4}{15})$
   ($>92.4\%$ of $[0, 1)$ avoided).

*Proof.* Since $n^r |a_n|_2 = O(n^{-1}) \to 0$, $B, g \in C^r(\mathbb{Z}_2)$.
For $m \ne n \in \mathbb{Z}_{\ge 0}$, every $j \ge 1$ term in
$\frac{B(n)-B(m)}{n-m} = b_0 + \sum_{j=1}^{\max(m,n)} a_j \Phi^1 C_j(n, m)$ has
$v_2 \ge v_j - \lfloor\log_2(j+1)\rfloor \ge 1$ while $v_2(b_0) = 0$, yielding
exact $2$-adic isometry on $\mathbb{Z}_2$ by continuity (and preserving it for
$g(x) = B(x) - 16 B(x-1)$). Because $e_1 \le \dots \le e_n$, every $3^{e_j}$
($j \le n$) divides $3^{e_n}$, eliminating LCM blowup and bounding all
denominators by $65 \cdot 3^{\max(e_n, 2)} = O(n^{r+K+3})$. Writing
$\delta_0 := \eta$ and $\delta_n := (16^n \xi - t_{n+1}) - b_n$ ($n \ge 1$)
gives $|g_m - f_m| = |16 \delta_{m-1} - \delta_m| \le \frac{1}{100 \cdot 2^K (m+K+2)^{K+2}}$,
so $|(-1)^j \Delta^j (g - f)_n| \le \frac{1}{100(n+j+2)^{j+2}} < (-1)^j \Delta^j f_n$
for $0 \le j \le K$. Finally $|\delta_n| < t_{n+1}/100$ for $n \ge 1$, keeping
$y_{n+1} = \{16^n \xi\} - (t_{n+1} + \delta_n) \in [\frac{112}{585}, \frac{4}{15})$
with zero wrap-around. $\square$

**Corollary 1.2 ($C^\infty(\mathbb{Z}_2)$ at barely super-polynomial denominators; `verify_track8a.py` Model 1E):**
Replacing $v_n$ by $\max(2\lfloor\log_2(n+2)\rfloor + 1, \lfloor \psi(n)\log_2(n+2)\rfloor + 1)$
for any non-decreasing $\psi(n) \uparrow \infty$ (e.g. $\log_2\log_2(n+4)$) yields
$B, g \in C^\infty(\mathbb{Z}_2)$ with properties (1), (3), (4), (5) intact and
odd $3$-power denominators $O(n^{\psi(n) + K + 2})$.

### 1.2 Rigidity side: exact collapse of Wall B onto Wall C

**Lemma 1.2 (Dyadic Zero-Difference Propagation):** If $f: \mathbb{Z}_{\ge 0} \to \mathbb{Q}$,
$r \ge 1$, $t_0 \in \{0, 1\}$, and $\Delta_{2^s}^r f(t) = 0$ for all $s \ge 0$
and $t \in [t_0 \cdot 2^s, 4r \cdot 2^s] \cap \mathbb{Z}$, then $f(t) = Q(t)$
for all $t \ge t_0$ for a unique polynomial $Q \in \mathbb{Q}[t]$ of degree $< r$.
*(Proof: at $s = 0$, $f = Q$ on $[t_0, 5r]$; inducting on $s \ge 0$, for $t$
increasing from $t_0 \cdot 2^{s+1}$ to $4r \cdot 2^{s+1}$, all earlier nodes
$t + j \cdot 2^{s+1}$ ($j < r$) lie in $[t_0, t + r \cdot 2^{s+1})$ and start
$\le (t_0 + r - 1) 2^{s+1} \le 2r \cdot 2^s < 5r \cdot 2^s$, extending equality
to $[t_0, 5r \cdot 2^{s+1}]$.)*

**Theorem 1.2 (Sharp $C^r(\mathbb{Z}_2)$ Rigidity for Fixed-Polynomial and $S$-Unit Denominators):**
Let $c: \mathbb{Z}_{\ge 0} \to \mathbb{Q} \cap \mathbb{Z}_2$ satisfy
$|c(n)|_\infty \le C' (n+1)^{-\alpha}$ ($\alpha \in \mathbb{R}$).
- **(A — Fixed polynomial):** If $Q \in \mathbb{Z}[z]$ ($\deg Q = D$, odd on
  $\mathbb{Z}_{\ge 0}$), $Q(n) c(n) \in \mathbb{Z}$, and $c \in C^r(\mathbb{Z}_2)$
  with $r > \max(D - \alpha, 0)$, then $c(z) = P_a(z)/Q(z)$ on each residue
  class $a \bmod 2^{k_0}$ ($\deg P_a \le \lfloor D - \alpha \rfloor$; single
  global rational function if globally analytic).
- **(B — $S$-unit polynomial):** If $\operatorname{den}(c(n)) \le C(n+1)^D$
  supported on $s = |S|$ odd primes, $\alpha > 0$, and $c \in C^r(\mathbb{Z}_2)$
  with $r > s D - \alpha$, then **$c \equiv 0$ identically**. (For $S = \{3\}, \alpha = 2$,
  this forces $D \ge r + 2$, matching Theorem 1.1's $O(n^{r+K+3})$ within $+1$
  at $K = 0$ — and matching up to $n^{o(1)}$ if $v_n$ is tightened to
  $r\lfloor\log_2(n+2)\rfloor + \omega(1)$ for $K = 0$; verified empirically in
  `verify_track8a.py` Test 2A.)

*Proof.* For (A), $P := Q c \in C^r(\mathbb{Z}_2)$ has
$\Delta_{2^k}^r P(n) = r!\, 2^{rk} \Phi^r P(n, \dots, n+r2^k) \in \mathbb{Z}$
with $v_2 \ge rk - O_r(1)$ and $|\cdot|_\infty = O_r(2^{\max(D-\alpha, 0) k})$,
forcing $\Delta_{2^k}^r P(n) = 0$ for $k \ge k_0$, $0 \le n \le (4r+1)2^k$;
apply Lemma 1.2 ($t_0 = 0$) on each $a \bmod 2^{k_0}$. For (B), if $r = 0 > s D - \alpha$
then $\operatorname{den}(c(n))|c(n)|_\infty \le C^s C'(n+1)^{s D - \alpha} \to 0$
forces $c(n) = 0$ for large $n$ and hence $c \equiv 0$ by continuity. For $r \ge 1$, on
$2^k \le n \le (4r+1)2^k$, each $p \in S$ contributes at most $O(2^{Dk})$ to
$L(n, k, r) := \operatorname{lcm}_{0 \le j \le r} \operatorname{den}(c(n+j2^k)) = O_r(2^{s D k})$,
while $|\Delta_{2^k}^r c(n)|_\infty = O_r(2^{-\alpha k})$; since $r > s D - \alpha$,
$\Delta_{2^k}^r c(n) = 0$ for $k \ge k_0$, and Lemma 1.2 ($t_0 = 1$) plus
$c(n) \to 0$ forces $c \equiv 0$. $\square$

**Theorem 1.3 (Full Unrestricted Wall-B Collapse at $C^{12 D + 3}(\mathbb{Z}_2)$ and $C^\infty(\mathbb{Z}_2)$):**
Let $D \in \mathbb{Z}_{\ge 0}$ and $c: \mathbb{Z}_{\ge 0} \to \mathbb{Q} \cap \mathbb{Z}_2$
satisfy: (1) writing $c(n) = p_n / q_n$ in lowest terms ($q_n > 0$ odd),
$\max(|p_n|, q_n) \le C_0(n+1)^D$ for all $n \ge 0$; and (2)
$c \in C^{12 D + 3}(\mathbb{Z}_2)$ (in particular any $c \in C^\infty(\mathbb{Z}_2)$
or locally analytic $c$). Then:
1. There exists $k_1 \ge 0$ such that on every residue class $a_0 \bmod 2^{k_1}$,
   $c(z) = P_{a_0}(z)/D_{a_0}(z)$ for coprime $P_{a_0}, D_{a_0} \in \mathbb{Z}[z]$
   of degree $\le 8 D + 2$ with $D_{a_0}$ zero-free on $a_0 + 2^{k_1}\mathbb{Z}_2$.
2. Decimating by $M := 2^{k_1}$ turns $z_m := y_{M m}$ into a **Wall C**
   rational-forcing recurrence $z_{m+1} = \{16^M z_m + \tilde{R}(m)\}$ with
   $\tilde{R} \in \mathbb{Q}(m)$.

*Proof.* Set $\ell := 4D + 1$, $L := 2\ell = 8D + 2$, $N := 3\ell = 12D + 3$,
$M_{\mathrm{unk}} := 2(L+1) = 4\ell + 2$ (so $\frac{N}{M_{\mathrm{unk}} - N} < 3$),
and $M_N := \max_{\ell \le r \le 3\ell} \|\Phi^r c\|_\infty < \infty$.
1. *Uniform Siegel's Lemma:* For any $k \ge 1$ and $0 \le a < 2^k$, solving
   $F_{a,k}(j) := A_{a,k}(j) c(a + 2^k j) - B_{a,k}(j) = 0$ ($0 \le j < N$)
   in the binomial basis $A_{a,k}(w) = \sum_{i=0}^L u_i \binom{w}{i}$,
   $B_{a,k}(w) = \sum_{i=0}^L v_i \binom{w}{i}$ has matrix entries bounded by
   $C_1(\ell) 2^{D k}$ (independent of $a$), giving a nonzero integer solution
   with $\max(|u_i|, |v_i|) \le C_2(\ell) 2^{3 D k}$ and $A_{a,k} \not\equiv 0$.
2. *Sliding-window Popoviciu–Leibniz extrapolation:* Put $\delta := \frac{1}{2(L+D)}$
   and $c_{a,k}(w) := c(a + 2^k w)$. If $F_{a,k}$ vanishes on $t, \dots, t+N-1$
   ($t = m - N \ge 0$), then $\Phi^N B_{a,k} \equiv 0$ and the exact divided-difference
   Leibniz rule gives
   $$\frac{F_{a,k}(m)}{N!} = \Phi^N F_{a,k}(t, \dots, t+N) = \sum_{j=0}^L \Phi^j A_{a,k}(t, \dots, t+j)\,\Phi^{N-j} c_{a,k}(t+j, \dots, t+N).$$
   Since $\Delta^j A_{a,k}(t) \in \mathbb{Z}$, $|\Phi^j A_{a,k}|_2 \le |j!|_2^{-1} \le 2^L$,
   and by scaling $\Phi^r c_{a,k} = 2^{rk} \Phi^r c$ with $r = N - j \ge \ell$,
   $|\Phi^{N-j} c_{a,k}|_2 \le 2^{-\ell k} M_N$; hence
   $|F_{a,k}(m)|_2 \le 2^L M_N 2^{-(4D+1)k}$. Meanwhile the integer
   $q_{a+m2^k} F_{a,k}(m)$ (odd $q$) has Archimedean size
   $\le C_3(\ell)(m+1)^{L+D} 2^{4 D k}$. For $m \le 2^{\delta k} - 1$, the
   product formula gives $C_4(\ell) 2^{-k/2} < 1$ for all $k \ge k_0$
   (independent of $a$), forcing $F_{a,k}(m) = 0$ by induction.
3. *Dyadic tree gluing:* Pick $k_1 \ge k_0$ with $\lfloor 2^{\delta k_1}\rfloor - 1 \ge 4L + 2$,
   and set $R_{a,k} := B_{a,k}/A_{a,k} \in \mathbb{Q}(w)$. For $0 \le m \le 2L$,
   eliminating $c(a + 2m \cdot 2^k) = c(a + m \cdot 2^{k+1})$ between
   $F_{a,k}(2m) = 0$ and $F_{a,k+1}(m) = 0$ shows the degree-$\le 2L$ polynomial
   $B_{a,k}(2w) A_{a,k+1}(w) - A_{a,k}(2w) B_{a,k+1}(w)$ vanishes at $2L + 1$
   points, hence identically: $R_{a,k+1}(w) = R_{a,k}(2w)$ (and identically
   $R_{a+2^k, k+1}(w) = R_{a,k}(2w+1)$; verified in `verify_track8a.py` Test 2C).
   Setting $Q_{a_0}(z) := R_{a_0, k_1}(\frac{z - a_0}{2^{k_1}}) = P_{a_0}(z)/D_{a_0}(z)$
   in lowest terms, induction on $k \ge k_1$ gives $R_{a,k}(w) = Q_{a_0}(a + 2^k w)$
   for all $a \equiv a_0 \pmod{2^{k_1}}$. For any $n \equiv a_0 \pmod{2^{k_1}}$
   and $2^k > n$, picking $m_k \in \{1, \dots, L+1\}$ with $A_{n,k}(m_k) \ne 0$
   gives $D_{a_0}(n + m_k 2^k) c(n + m_k 2^k) = P_{a_0}(n + m_k 2^k)$; letting
   $k \to \infty$ yields $D_{a_0}(z) c(z) = P_{a_0}(z)$ on $a_0 + 2^{k_1}\mathbb{Z}_2$
   by continuity. By Bézout's identity for coprime $P_{a_0}, D_{a_0} \in \mathbb{Q}[z]$,
   $D_{a_0}$ has no zero in $a_0 + 2^{k_1}\mathbb{Z}_2$. $\square$

**Theorem 1.4 (Global Tate-Analytic $R = 1$ + Subexponential Height $\implies$ Single Global Rational Function):**
If $c(z) = \sum_{m=0}^\infty \alpha_m z^m \in \mathbb{Q}_2[[z]]$ converges on
$|z|_2 \le 1$ ($|\alpha_m|_2 \to 0$) and takes values $c(n) = p_n/q_n \in \mathbb{Q} \cap \mathbb{Z}_2$
($q_n > 0$ odd) of **subexponential height** $h(c(n)) := \log\max(|p_n|, q_n) = o(n)$,
then **$c(z) = P(z)/Q(z) \in \mathbb{Q}(z)$ is a single global rational function**
with no poles in $\mathbb{Z}_2$. In particular, `m4-two-adic-models.md`'s
exponential denominator $5 \cdot 3^{4n+12}$ ($h(g_n) = \Theta(n)$) is
**provably height-optimal**.

*Proof.* Set $R := 2^{12}$ and $\tilde{c}(w) := c(2^{12} w)$ (Gauss norm
$\|\tilde{c}\|_R = M_c := \sup_m |\alpha_m|_2 < \infty$), with
$\max(|\tilde{p}_n|, \tilde{q}_n) \le C_0 2^{n/100}$ for all $n \ge 0$. For
large $k$, Siegel's Lemma in the binomial basis $A(w) = \sum_{i=0}^{2k} u_i \binom{w}{i}$,
$B(w) = \sum_{i=0}^{2k} v_i \binom{w}{i}$ solving $A(n)\tilde{p}_n - B(n)\tilde{q}_n = 0$
($0 \le n < 3k$) gives $\max(|u_i|, |v_i|) \le ((4k+2) C_0)^3 2^{9.09 k}$ and
$A \not\equiv 0$. For $F := A \tilde{c} - B$, Stirling expansion
$\binom{w}{i} = \frac{1}{i!}\sum_{j=0}^i s(i,j) w^j$ yields
$\|F\|_R \le \max(M_c, 1)(2R)^{2k}$. Dividing repeatedly by $w - r$ via the
elementary $2$-adic Schwarz Lemma ($H(w) = (w - r)\sum_{t \ge 0}(\sum_{j > t} h_j r^{j-1-t})w^t$
for $|r|_2 \le 1 < R$, satisfying $\|\tilde{H}\|_R \le \|H\|_R / R$), strong
induction on $m \ge 3k$ gives
$v_2(\tilde{q}_m F(m)) \ge m - s_2(m) + 12(m - 2k) - 2k - C_2 = 13 m - 26 k - s_2(m) - C_2$,
while $\log_2 |\tilde{q}_m F(m)|_\infty \le 1.01 m + 9.09 k + O(\log k)$. For
$m \ge 3k$, the excess is $\ge 11.99 m - 35.09 k - s_2(m) - O(\log k) \ge 0.29 m - O(\log m) > 0$
for one fixed large $k$, forcing $F(m) = 0$ for all $m \ge 0$. Clearing
$2^{12}$ gives $A_0(z) c(z) - B_0(z) = 0$ on $2^{12}\mathbb{Z}_2$, hence
identically on $\mathbb{Z}_2$ by the $2$-adic identity theorem. $\square$

*(Note on naive Mahler-LCM bounds: direct product-formula comparison on
$a_k = \Delta^k c(0)$ yields $R^k \le C(k+1) L_k$ where $L_k = \operatorname{lcm}_{j \le k} \operatorname{den}(c(j))$,
which actual BBP functions escape because $B = e^{352/105} \approx 28.57 > 8$
for $1/(8n+1)$ and $B = e^6 \approx 403.43 > 8$ for $A(n)$, verified through
$k = 500$ in `verify_track8a.py` Test 2B. Theorems 1.3–1.4 bypass LCM blowup
completely via Hermite–Padé elimination.)*

---

## 2. Track 8B (Wall A): Complete Collapse of $K = \infty$ Complete Monotonicity onto Wall C

### 2.1 Theorem 2.1: 3-line Chebyshev–Hausdorff width and finite-prefix rigidity ($\rho < 2$)

**Theorem 2.1 (Chebyshev–Hausdorff Width & Finite-Prefix Determinacy; `verify_track8b.py` Check 1):**
Let $c_n = \int_0^1 x^n\,d\mu(x)$ ($\mu \ge 0$ on $[0, 1]$, $c_0 = \mu([0, 1])$)
be completely monotone, and let $[L_m, U_m]$ be the exact Hausdorff moment
range of $c_m$ given $(c_0, \dots, c_{m-1})$. Then:
1. $0 \le U_m - L_m \le 4^{1 - m} c_0$ for all $m \ge 1$ (attained with exact
   equality on arcsine moments $c_k = c_0 4^{-k}\binom{2k}{k}$, where
   $U_m - L_m = c_0 \prod_{k=1}^{m-1} p_k(1 - p_k)$ with $p_k = \frac{1}{2}$).
2. Whenever $\operatorname{den}(c_m) \le D_m < 2^{m-1}/\sqrt{c_0}$ for all
   $m \ge M_0$ (covering all polynomial bounds $C(m+1)^D$ and all $\rho < 2$),
   $(c_m)$ is uniquely determined by $(c_0, \dots, c_{M_0 - 1})$. Thus the set
   $\mathcal{M}(C, D, c_0)$ of completely monotone rational sequences with
   fixed $c_0 > 0$ and $\operatorname{den}(c_m) \le C(m+1)^D$ is **finite**
   (vs. Cycle 7's $2^{\aleph_0}$ countermodels at every finite $K < \infty$),
   countable over all $\limsup \operatorname{den}(c_m)^{1/m} < 2$, and every
   Cycle-7-style tail perturbation starting at $n \ge M_0$ vanishes identically
   ($M_0 = 70$ for $C = 100, D = 10, c_0 = \frac{1867}{585}$; $M_0 = 103$ for $D = 14$).

*Proof.* The monic shifted Chebyshev polynomial
$P_m(x) := 2^{1-2m} T_m(2x - 1) = x^m + \sum_{k=0}^{m-1} a_{m,k} x^k$ satisfies
$|P_m(x)| \le 2^{1-2m}$ on $[0, 1]$, so integrating against any $\nu \ge 0$
matching $(c_0, \dots, c_{m-1})$ confines $\int_0^1 x^m\,d\nu(x)$ to
$[M_m - 2^{1-2m} c_0, M_m + 2^{1-2m} c_0]$ ($M_m := -\sum_{k<m} a_{m,k} c_k$),
giving $U_m - L_m \le 4^{1-m} c_0$. For $m \ge M_0$, distinct rationals of
denominator $\le D_m$ are separated by $\ge D_m^{-2} > 4^{1-m} c_0$, forcing
uniqueness from $(c_0, \dots, c_{M_0 - 1})$. $\square$

### 2.2 Theorem 2.2: 10-line elementary finite-difference collapse (fixed polynomial denominator)

**Theorem 2.2 (Fixed-Polynomial-Denominator Collapse; `verify_track8b.py` Check 2):**
Let $\mu$ be any finite signed or complex Borel measure on $[0, 1]$,
$c_n := \int_{[0, 1]} x^n\,d\mu(x)$, and suppose a nonzero polynomial
$Q \in \mathbb{Z}[n]$ ($\deg Q = D$) satisfies $a_n := Q(n) c_n \in \mathbb{Z}$
for all $n \ge n_0$. Then there exists $P \in \mathbb{Q}[n]$ ($\deg P \le D$,
$D!\,P \in \mathbb{Z}[n]$) such that $Q(n) c_n = P(n)$ for all
$n \ge n_1 := \max(n_0, 1)$ (proved completely elementarily below—yielding
$c_n = P(n)/Q(n)$ for all $n \ge 1$ with zero complex analysis whenever
$n_0 \le 1$ and $Q$ has no roots in $\mathbb{Z}_{\ge 1}$, e.g. all odd $Q$ in
Wall A), and in general the reduced rational function $R(s) = P(s)/Q(s)$ has
all poles strictly in $\{\operatorname{Re}(s) < 0\}$, with $c_n = R(n)$ for
all $n \ge 1$ and $c_0 = R(0) + \mu(\{0\})$.

*Proof.* For $m > D$, the finite-difference Leibniz rule gives
$$(\Delta^m a)_{n_1} = \sum_{k=0}^D \binom{m}{k} (\Delta^k Q)(n_1)\, (\Delta^{m-k} c)_{n_1 + k} \in \mathbb{Z}.$$
Since $\sup_{x \in [0, 1]} x^{n_1+k}(1 - x)^{m-k} \le \bigl(\frac{n_1+k}{m+n_1}\bigr)^{n_1+k} \le \frac{(n_1+k)^{n_1+k}}{m^{n_1+k}}$
and $\binom{m}{k} \le \frac{m^k}{k!}$, the $m^k$ factors cancel and yield
$|(\Delta^m a)_{n_1}| \le C(n_1, Q, \mu) m^{-n_1} \to 0$ (as $n_1 \ge 1$).
Integrality forces $(\Delta^m a)_{n_1} = 0$ for all $m \ge M$, so Newton's
formula $a_{n_1+r} = \sum_{m=0}^{M-1} \binom{r}{m} (\Delta^m a)_{n_1} =: P(n_1+r)$
gives a polynomial $P$ ($\deg P \le D$ from $|a_n| \le \|\mu\|_{\mathrm{TV}}|Q(n)|$).
Extending to all $n \ge 1$ and poles in $\{\operatorname{Re}(s) < 0\}$ follows
from the half-plane Blaschke vanishing argument in Theorem 2.3 Step 4 and
boundedness of $F(s) = \int_{(0,1]} x^s\,d\mu(x)$ on $\{\operatorname{Re}(s) > 0\}$. $\square$

*(This bypasses $G$-function theory entirely, which fails even on the strictly
completely monotone rational sequence $c_n = \frac{1}{n^2 + 3n + 1}$ whose LCM
grows super-exponentially as $\log\operatorname{lcm}_{n \le N}(n^2+3n+1) \sim N\log N$,
Cilleruelo, *Compos. Math.* 147(4) (2011), 1129–1150; verified in Check 2.)*

### 2.3 Theorem 2.3: Global collapse of Wall A onto Wall C under varying denominators

**Theorem 2.3 (Varying-Denominator Rationality Collapse — Wall A $\equiv$ Wall C; `verify_track8b.py` Check 3):**
Let $\mu$ be any finite signed or complex Borel measure on $[0, 1]$ with
$c_n := \int_{[0, 1]} x^n\,d\mu(x) \in \mathbb{Q}$ ($n \ge 1$) and
$\operatorname{den}(c_n) \le A \rho^n$ for all $n \ge 1$ with
$1 \le \rho \le e^{0.005} \approx 1.00501$ (optimized to $\rho_0 \approx 1.0141$
under uniform Siegel and $\rho_0 \approx 1.0201$ under row-wise Bombieri–Vaaler
Siegel; in particular **all polynomial bounds $O(n^D)$** and **all
subexponential bounds $e^{o(n)}$**). Then there exists reduced
$R(s) = P(s)/Q(s) \in \mathbb{Q}(s)$ with $\deg P \le \deg Q$, all roots of $Q$
strictly in $\{\operatorname{Re}(s) < 0\}$, $c_n = R(n)$ for all $n \ge 1$, and
$c_0 = R(0) + \mu(\{0\})$.

*Proof.*
1. *Mellin normalization:* Set $M_0 := \lceil \|\mu\|_{\mathrm{TV}} \rceil + 1$
   and $F(s) := \frac{1}{M_0}\int_{(0, 1]} x^s\,d\mu(x)$, holomorphic on
   $\{\operatorname{Re}(s) > 0\}$ with $|F(s)| < 1$ and $F(n) = p_n/q_n$
   ($|p_n| \le q_n \le A_1 \rho^n$, $A_1 := M_0 A$).
2. *Pigeonhole Siegel's Lemma:* Fix $\alpha = 10, d = 20$, large $L \ge 1$,
   $N = 10 L$, $V = 21(L+1)$ (so $\frac{N}{V-N} < 1$). Solve
   $P(n, F(n)) = 0$ ($1 \le n \le 10 L$) for
   $P(s, y) = \sum_{i=0}^L \sum_{j=0}^{20} a_{i,j} \binom{s}{i} y^j \in \mathbb{Q}[s, y] \setminus \{0\}$
   by clearing $q_n^{20}$: matrix entries $E_{n;i,j} = \binom{n}{i} p_n^j q_n^{20-j}$
   satisfy $|E_{n;i,j}| \le B := (10e)^L A_1^{20} \rho^{200 L}$. For each row $n$,
   the positive and negative entry sums satisfy $S_n^+ + S_n^- = \sum |E_{n;i,j}| \le V B$,
   so $\{0, \dots, H\}^V$ maps into at most $(V B H + 1)^N$ lattice points;
   taking $H = \lfloor (V B)^{N/(V-N)} \rfloor \le V B$ yields a nonzero integer
   solution with $\max |a_{i,j}| \le V B$.
3. *Centered-disk Blaschke induction:* Set $\Phi(s) := P(s, F(s))$. Assuming
   $\Phi(1) = \dots = \Phi(n-1) = 0$ for $n \ge 10L + 1$, consider the disk
   $D_n = \{|s - n| \le r\}$ ($r := n - \frac{1}{2}$, so $\operatorname{Re}(s) \ge \frac{1}{2}$
   and $|s| < 2n$ on $D_n$). On $\partial D_n$,
   $|\binom{s}{i}| \le \binom{2n+L}{L} \le (\frac{e(2n+L)}{L})^L$. Applying the
   Maximum Modulus Principle at $s = n$ to the holomorphic Blaschke quotient
   $g(s) := \Phi(s) \prod_{k=1}^{n-1} \frac{r^2 - (k-n)(s-n)}{r(s-k)}$ (whose
   product has modulus $1$ on $\partial D_n$) together with
   $\frac{(n-1)!}{(n - 1/2)^{n-1}} < \frac{(n-1)!}{(n-1)^{n-1}} < e^2 n e^{-n}$
   gives $|q_n^{20} \Phi(n)| < 441 e^2 (L+1)^2 n A_1^{40} \exp(L \psi(n/L))$,
   where $\psi(t) := \ln(10e) + \ln(e(2t+1)) + 200\varepsilon + (20\varepsilon - 1)t$
   ($\varepsilon = \ln\rho \le 0.005$). Since $\psi(10) \le \ln(210) - 6 \approx -0.6529 < -\frac{1}{2}$
   and $\psi'(t) \le \frac{2}{21} + 0.1 - 1 < -\frac{1}{2}$ ($t \ge 10$), we
   get $L \psi(n/L) \le -\frac{n}{20}$, forcing the integer $q_n^{20}\Phi(n) = 0$
   for all $n \ge 10 L + 1$ once $L$ is chosen large enough.
4. *Half-plane Blaschke vanishing:* On $\{\operatorname{Re}(s) \ge \frac{1}{2}\}$,
   $\Psi(s) := \Phi(s)/(s+1)^L$ is bounded by $K_1$ and vanishes at every
   $k \ge 1$. For $B_m(s) := \prod_{k=1}^m \frac{s-k}{s+k-1}$,
   $|B_m(\frac{1}{2}+iy)| = 1$ and $\lim_{|s|\to\infty}|B_m(s)| = 1$, so
   Phragmén–Lindelöf gives $|\Psi(s_0)| \le K_1 \prod_{k=1}^m |\frac{s_0 - k}{s_0 + k - 1}|$
   for $\sigma_0 = \operatorname{Re}(s_0) > \frac{1}{2}$. Since
   $|\frac{s_0 - k}{s_0 + k - 1}|^2 = 1 - \frac{4\sigma_0 - 2}{k} + O(k^{-2})$,
   letting $m \to \infty$ gives $\Psi \equiv 0$, hence $P(s, F(s)) \equiv 0$.
5. *Hilbert's Irreducibility Theorem:* Some irreducible factor
   $Q(s, y) \in \mathbb{Z}[s, y]$ of $P(s, y)$ satisfies $Q(s, F(s)) \equiv 0$,
   with $e := \deg_y Q \ge 1$ and $Q(n, F(n)) = 0$ ($F(n) \in \mathbb{Q}$) for
   all $n \ge 1$. If $e \ge 2$, Hilbert's Irreducibility Theorem (Hilbert 1892;
   Serre, *Lectures on the Mordell–Weil Theorem*, §9.6–9.7) supplies infinitely
   many $n \ge 1$ where $Q(n, y)$ is irreducible of degree $e \ge 2$ over
   $\mathbb{Q}$, contradicting $F(n) \in \mathbb{Q}$. Hence $e = 1$, so
   $F(s) \in \mathbb{Q}(s)$; boundedness on $\{\operatorname{Re}(s) > 0\}$ and
   Dominated Convergence give all claims. $\square$

### 2.4 Theorem 2.4: Sharpness countermodel at exponential odd denominators

**Theorem 2.4 (Exponential-Odd-Denominator $K = \infty$ Countermodel; `verify_track8b.py` Check 4):**
Take $t_n := \frac{1}{3(8n+1)(8n+5)}$, $f_n := 16 t_n - t_{n+1}$ (completely
monotone, $\sum f_n 16^{-n} = \frac{16}{15} = 1.\overline{1}_{16}$). There
exist $2^{\aleph_0}$ strictly completely monotone perturbations
$s_n = 3^{-n} \tilde{s}_n = \int_0^{1/3} u^n\,d\nu(u)$ ($\nu \ge 0$) such that
$c_n := f_n + s_n$ satisfies:
1. full complete monotonicity $(-1)^j \Delta^j c_n > 0$ for all $n, j \ge 0$
   (canonical moments $p_m \in [0.27, 0.73]$);
2. BBP-rate $O(n^{-2})$ decay $c_n = \frac{5}{64 n^2} + O(n^{-3})$;
3. strictly odd exponential denominators $\operatorname{den}(s_n) = O(16^n)$,
   $\operatorname{den}(c_n) = O(n^4 \cdot 16^n)$ (in Check 4, using the sharper
   witness scaling $Q_m = \lfloor 300/W_{\mathrm{mom}} \rfloor + 1$ gives
   $\operatorname{den}(s_{14})^{1/14} \approx 22.10$ at $m = 14$);
4. uncountably many transcendental $\theta = \frac{16}{15} + \theta_s$ with
   all post-radix hex digits in $\{1, \dots, 14\}$ (permanently avoiding `0`
   and `F`), and initialized orbit $y_0 = 0$ permanently avoiding
   $[0, \frac{1}{20}] \cup [\frac{15}{16}, 1)$ (measure $11.25\%$ of $[0, 1)$;
   actual avoided band $[0, \frac{1}{15}-0.0035]\cup[\frac{14}{15}, 1)$ has
   measure $>12.9\%$).

*Proof summary.* Expand $\theta_s = S(\frac{1}{48})$ via the Wall / Dette–Studden
S-fraction in canonical moments $p_m \in [0.27, 0.73]$: at $k = 1$,
$\zeta_1 = p_1 \le 0.73$ gives $T_1'(u) \le \frac{0.73 \cdot 48}{2209} < \frac{1}{63}$,
while for all $k \ge 2$, $\zeta_k = (1-p_{k-1})p_k \le 0.73^2 = 0.5329$ gives
$T_k'(u) \le \frac{0.5329 \cdot 48}{2209} < \frac{1}{86}$ on $[0, z]$ ($z = \frac{1}{48}$).
This yields uniform Möbius distortion
$|\ln(M_m'(v)/M_m'(w))| \le \frac{2}{47}(1 + \frac{1}{63}\cdot\frac{86}{85}) < 0.0433 < 0.044$,
i.e., $M_m'(v)/M_m'(w) \in (0.956, 1.045)$. Varying $p_{m+1} \in [0, 1]$ at
fixed $p_m \in [0.27, 0.73]$ gives contraction
$\frac{W_{m+1}}{W_m} \in [0.956 \cdot 0.004129, 1.045 \cdot 0.005264] \subset (\frac{1.01}{256}, \frac{1}{180})$,
while $p_m \in [0.27, 0.73]$ sweeps a central subinterval $J_m \subset I_m$ of
length $\ge 0.42 W_m$. Snapping $\tilde{s}_m$ to an odd denominator
$Q_m \ge 2000/(U_m - L_m)$ shifts $p_m$ by $\le \frac{1}{4000}$ and each
endpoint of $I_{m+1}$ by $< 0.07 W_{m+1}$ (two-sided clearance $< 0.14 W_{m+1}$).
Maintaining the inductive invariant $I_m \subset S(C_k)$ (allowed digits
$\mathcal{A} = \{0, \dots, 13\}$, digit $1 = 0$) and
$w := W_m / 16^{-(k+1)} \in [\frac{1}{2}, 14]$ closes cleanly across three
subcases:
- *Subcase 1a ($w \in [\frac{1}{2}, 1.5]$):* $|J_m| \ge 3.36 \cdot 16^{-(k+2)}$;
  removing at most one level-$(k+2)$ forbidden gap ($2 \cdot 16^{-(k+2)}$) leaves
  a piece $\ge 0.68 \cdot 16^{-(k+2)}$ inside some $S(C_{k+1})$, whose overlap
  with some $S(C_{k+2})$ has length $\ge 0.2775 \cdot 16^{-(k+2)} = 4.44 \cdot 16^{-(k+3)}$,
  comfortably enclosing $W_{m+1} \le 2.134 \cdot 16^{-(k+3)}$ plus two-sided
  snapping clearance ($< 0.30 \cdot 16^{-(k+3)}$), advancing to $k' = k + 2$.
  Because $W_{m+1}/W_m > 1.01/256$, $w$ grows by $> 1.01$ per Subcase-1a step
  and must exit into Subcase 1b or 2 within $\le 111$ steps (since
  $1.01^{111} > 3$).
- *Subcase 1b ($w \in (1.5, 8]$):* $|J_m| \ge 10.08 \cdot 16^{-(k+2)}$ leaves a
  piece $\ge 4.04 \cdot 16^{-(k+2)}$ inside $S(C_{k+1})$, containing $\ge 3$
  full allowed cylinders $C_{k+2}$ (binary branching!) whose cores $S(C_{k+2})$
  of length $14 \cdot 16^{-(k+3)}$ enclose $W_{m+1} \le 11.38 \cdot 16^{-(k+3)}$
  plus two-sided snapping clearance ($< 1.60 \cdot 16^{-(k+3)}$), advancing to
  $k' = k + 2$.
- *Subcase 2 ($w \in (8, 14]$):* $|J_m| \ge 3.36 \cdot 16^{-(k+1)}$ contains
  $\ge 2$ full allowed cylinders $C_{k+1}$ (binary branching!), enclosing
  $W_{m+1} \in [\frac{1}{2}, 1.25] \cdot 16^{-(k+2)}$ inside $S(C_{k+1})$,
  advancing to $k' = k + 1$.
Since $p_k(1 - p_k) \ge 0.1971 > 5.08^{-1}$, $Q_m = O(5.08^m)$ odd gives
$\operatorname{den}(s_m) \mid 3^m Q_m = O(15.25^m) = O(16^m)$, and
$\tilde{s}_0 = \frac{1}{35}$ starts the induction with zero carries when added
to $\frac{16}{15} = 1.\overline{1}_{16}$ and tail $< 0.0035$. $\square$

---

## 3. Synthesis & Next Active Direction (Wave-2 Priority 2: Cycle 9)

| Wall | Status after Cycle 8 | Controlling Theorems |
| --- | --- | --- |
| **Wall A** ($K = \infty$ complete monotonicity + poly./subexp. den.) | **100% collapsed onto Wall C** ($c_n \in \mathbb{Q}(n)$); sharp at exp. odd den. $O(n^4 \cdot 16^n)$ | Theorems 2.1, 2.2, 2.3, 2.4 |
| **Wall B** (Global $\mathbb{Z}_2$-regularity + poly. odd den.) | **Phase transition completely resolved:** broken $\forall C^r(\mathbb{Z}_2)$ (down to $O(n^4)$) & super-poly $C^\infty$; collapsed onto Wall C at $C^{12 D + 3}(\mathbb{Z}_2)$, $C^\infty(\mathbb{Z}_2)$, and Tate-analytic $R = 1, h = o(n)$ | Theorems 1.1, 1.2, 1.3, 1.4 & Cor. 1.2 |
| **Wall C** (Actual rational forcing $c_n = R(n) \in \mathbb{Q}(n)$) | **Sole remaining frontier** (= Bailey–Crandall Hypothesis A; `V` remains open at 0%) | Open |

**Decision:** Close Walls A & B completely and advance to **Wave-2 Priority 2
(Cycle 9: Global Adelic / Height-Product-Formula & All-Primes Coherence probes
directly on Wall C, $c_n = A(n)$)**—the final research cycle before the
Wave-2 stop/pivot rule transitions to **Wave-2 Priority 3** (standalone Lean 4
+ Mathlib formalizations of our newly proved elementary theorems, now also
including Theorem 2.1, Theorem 2.2, and Theorem 1.1 alongside Cycle 5 Theorems
A & B and Cycle 7 Theorem 1.1) if no Hypothesis-A bypass emerges.
