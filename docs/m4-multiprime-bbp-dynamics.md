# M4 Cycle 5: Multi-prime BBP shell coupling, elementary multi-prime Stoneham/smooth-BBP normality, and the phase-transition cliff

Research record for [M4-P1 cycle 5](research-log.md#2026-12-23--m4-p1-cycle-5)
(Priority 1 of [m4-non-shadow-obstructions.md §6.3](m4-non-shadow-obstructions.md#63-dark-horse-non-bbp-domain-audit--prioritized-directions-for-cycles-5)).

**Status:** `V` and `PiHexadecimalDisjunctivity` remain **open (0% of a proof)**.
No Lean files are modified here. However, Cycle 5 establishes two genuine,
self-contained mathematical results *new to this project*:
1. **Tracks 1A & 1B (Direct multi-prime BBP shell coupling on $\pi$):** An
   exact Fermat-collapse recurrence isolating the top-octave $1 \bmod 4$ shell
   $S_{>4n+3}(n) \equiv 16^n \alpha_{\mathrm{top}} - R_{\mathrm{top}}(n) \pmod 1$,
   a decisive backward-branch anti-phase-locking obstruction (`|C(-1,-1)| = 1.0000`)
   showing single-shell equidistribution cannot imply real visitation, exact
   quadratic Gauss-sum QR bias in additive top-octave sums, and refutation of
   odd-prime analogues of the $2$-adic reflected zero $B(-1) = 0$.
2. **Track 1C (Multi-prime Stoneham & $S$-smooth BBP normality + exact cliff):**
   Two completely elementary, unconditional $b$-normality theorems (**Theorems A
   and B**, needing no Bourgain–Chang sum-product machinery) proving $b$-normality
   for every finite additive sum of Stoneham constants
   $\sum_{r=1}^s \alpha_{b, c_r}$ with **pairwise multiplicatively independent**
   integers $c_1, \dots, c_s \ge 2$ coprime to $b$ (resolving the open question
   of Bailey–Borwein 2012 §§4 & 6 for arbitrary $s \ge 2$ and pairwise coprime
   $c_r$; note an unrefereed Lean 4 GitHub repository
   `eldernos/MathematicsResearch` has also targeted $s=2$) and for every
   $s$-prime smooth BBP constant $\theta_{\mathrm{smooth}}(b; S) = \sum_{m \in \mathcal{S}(S)} \frac{1}{m b^m}$,
   pinning down the exact multi-tier phase-transition cliff to dense BBP ($\log 2, \pi$).

Frozen verification packet:
`/tmp/pi-m4-p1-cycle5-20261223/checker.py`
(SHA-256 `c8863d216391663f8d1434bc371724e75c7fff982b561518a335e2ed0c0770cc`) and
`/tmp/pi-m4-p1-cycle5-20261223/receipt.txt`
(SHA-256 `671c7315c3d71514f05621433ac8b0013cd9ac1955aa27da484351865cc35534`,
exit 0).

---

## 1. Track 1A: Exact multi-prime shell coupling on BBP $\pi$

Decompose the exact rational BBP orbit $y_{n+1} = \{Y_n\} = \bigl\{\sum_{k=0}^n 16^{n-k} A(k)\bigr\}$
via $\mathbb{Q}/\mathbb{Z} \cong \bigoplus_p \mathbb{Q}_p / \mathbb{Z}_p$ into
its exact odd-prime-power fractional parts (since
$-\frac{2}{8k+4}-\frac{1}{8k+6} = -\frac{3k+2}{(2k+1)(4k+3)}$ gives
$A(k) \in \mathbb{Z}_{(2)}$ and hence $f_2(n) = 0$):
$$y_{n+1} \equiv \sum_{3 \le p \le 8n+5} f_p(n) \pmod 1, \qquad f_p(n) \in \mathbb{Z}[1/p] \cap [0, 1).$$
(`checker.py` `[1A-1]` verifies 41/41 exact `Fraction` matches for $n = 0 \dots 40$.)

### 1.1 Exact Fermat-collapse recurrence for the top-octave shell $S_{>4n+3}(n)$

Define the $1 \bmod 4$ top-octave shell sum
$$S_{>4n+3}(n) := \sum_{\substack{p > 4n+3 \\ p \text{ eligible at } n}} f_p(n) \pmod 1,$$
where by [m4-prime-compression.md](m4-prime-compression.md) a prime $p > 4n+3$
is eligible at $n$ iff either $p \equiv 1 \pmod 8$ and $p \le 8n+1$, or
$p \equiv 5 \pmod 8$ and $p \le 8n+5$.

**Proposition 1.1 (Exact Fermat-collapse recurrence, paper proof + exact check):**
1. For every $n \ge 0$ and every eligible prime $p > 4n+3$, $p$ hits a unique
   pole in $\{0, \dots, n\}$ and satisfies
   $$f_p(n) = \left\{\frac{4 \cdot 16^n}{p}\right\}.$$
   *Proof:* If $p = 8k+1 \equiv 1 \pmod 8$ ($0 \le k \le n$), $16^k = 2^{(p-1)/2} \equiv (2/p) = +1 \pmod p$, so $4 \cdot 16^{n-k} \equiv 4 \cdot 16^n \pmod p$. If $p = 8k+5 \equiv 5 \pmod 8$ ($0 \le k \le n$), $4 \cdot 16^k = 2^{(p-1)/2} \equiv (2/p) = -1 \pmod p$, so $-16^{n-k} \equiv +4 \cdot 16^n \pmod p$. $\square$
2. For every $n \ge 0$, $S_{>4n+3}(n)$ satisfies the exact prime-indicator BBP
   recurrence with **zero $O(1)$ boundary jumps**:
   $$S_{>4n+3}(n+1) \equiv 16\,S_{>4n+3}(n) + \frac{4\,\mathbf{1}_P(8n+9)}{8n+9} - \frac{\mathbf{1}_P(8n+13)}{8n+13} - \frac{4\,\mathbf{1}_P(4n+5)}{4n+5} \pmod 1,$$
   where $\mathbf{1}_P$ is the prime indicator.
   *Proof:* Passing from $n$ to $n+1$ adds at most two newly eligible primes
   $p = 8n+9$ (contributing $+4/p$) and $p = 8n+13$ (contributing $-1/p$), and
   drops at most one prime congruent to $1 \pmod 4$ in $(4n+3, 4n+7]$, namely
   $p = 4n+5$ (which is always eligible at $n$: for even $n \ge 0$,
   $4n+5 \equiv 5 \pmod 8$ and $4n+5 \le 8n+5$; for odd $n \ge 1$,
   $4n+5 \equiv 1 \pmod 8$ and $4n+5 \le 8n+1$). By **Fermat's Little Theorem**, the dropped
   term in $16\,S_{>4n+3}(n)$ collapses to
   $$16 f_p(n) \equiv \frac{4 \cdot 16^{n+1}}{p} = \frac{4 \cdot 2^{p-1}}{p} \equiv \frac{4}{4n+5} \pmod 1.$$
   Subtracting it yields the stated recurrence. $\square$
3. Defining
   $$\alpha_{\mathrm{top}} := \frac{4}{5} + \sum_{k=0}^\infty \frac{1}{16^{k+1}} \left(\frac{4\,\mathbf{1}_P(8k+9)}{8k+9} - \frac{\mathbf{1}_P(8k+13)}{8k+13} - \frac{4\,\mathbf{1}_P(4k+5)}{4k+5}\right) \approx 0.7460239751,$$
   induction gives $S_{>4n+3}(n) \equiv 16^n \alpha_{\mathrm{top}} - R_{\mathrm{top}}(n) \pmod 1$
   with $|R_{\mathrm{top}}(n)| \le \frac{9}{15(4n+5)} = O(1/n)$ (`checker.py`
   `[1A-2]` verifies the exact recurrence across $n = 0 \dots 400$ to
   `max_err = 8.88e-16`), and the complementary shell satisfies
   $S_{\le 4n+3}(n) \equiv 16^n (\pi - \alpha_{\mathrm{top}}) + R_{\mathrm{top}}(n) - R(n) \pmod 1$.

**Consequence:** While Proposition 1.1 cleanly decouples the top octave without
boundary jumps, it merely splits $\pi = \alpha_{\mathrm{top}} + (\pi - \alpha_{\mathrm{top}})$
into two equally open base-16 orbits. By contrast, all deeper quotient shells
($p > (8n+5)/3$ or $h = 0$ i.e. $p > n$) suffer genuine $O(1)$ step defects
$\Delta(n) = (S_{\mathrm{shell}}(n+1) - 16 S_{\mathrm{shell}}(n)) \bmod 1$
from composite partial-fraction splitting of $-1/(2p)$ at $p = 4n+7$ (injecting
$\approx 1/2$) and from non-unit denominators at lower-boundary exits
($p = 2n+1 \equiv 3 \pmod 4$, $p = n+1$).

### 1.2 Backward-control anti-phase-locking obstruction & QR Gauss-sum bias

1. **Backward-control obstruction (`checker.py` `[1A-3]`):** On the reflected
   backward branch $X_m = -16^{-m} R_m = -16^{-m} \sum_{t=0}^{m-1} 16^t A(-t-1)$
   from [m4-prime-compression.md](m4-prime-compression.md), the $h = 0$ shell
   ($p > m$) alone looks completely uniform over $m = 100 \dots 400$
   (`|W_1(h0_bwd)| = 0.0151`), yet `h0_bwd` and its complement `comp0_bwd` are
   **100% anti-phase-locked** (`|C(-1,-1)| = 1.000000`), collapsing their sum
   $X_m$ to $O(1/m^2)$ near $0 \pmod 1$. Hence proving single-shell uniformity
   can *never* imply real-line visitation of $y_{n+1}$ without an independent
   cross-shell decoupling proof.
2. **Additive QR Gauss-sum bias (`checker.py` `[1A-4]`):** Because
   $4 \cdot 16^n = (2 \cdot 4^n)^2$ is always a quadratic residue modulo every
   $p \equiv 1 \pmod 4$ (specifically lying in the quartic coset
   $-\mathrm{QR}_p^{(4)} \subsetneq \mathrm{QR}_p$ for $p \equiv 5 \pmod 8$)
   and $\tau(\chi_2) = +\sqrt{p}$, the expected **real-part ($\cos$)** full-$\mathrm{QR}_p$
   bias (inherited by $-\mathrm{QR}_p^{(4)}$ by evenness of $\cos$) is
   $\frac{(m/p)\sqrt{p} - 1}{p - 1}$, including the Legendre sign flip
   $(2/p) = -1$ at $m = 2$ (verified on $21{,}797$ post-wrap large-order pairs in
   `checker.py`: `m=1 obs=+0.01456`, `pred=+0.02203`; `m=2 obs=-0.02928`,
   `pred=-0.02314`, and to 4 decimals on $126{,}634$ pairs up to $N=1500$ in
   non-frozen scratch diagnostics). This additive over-$p$ bias does not transfer
   to the multiplicative product $e(m S_{\mathrm{top}}(n)) = \prod_p e(m f_p(n))$
   governing real visitation.

---

## 2. Track 1B: Refutation of odd-prime backward zero identities

While the $2$-adic backward branch obeys the exact reflected-zero valuation law
$v_2(R_m) = 4m + v_2(m)$ (`checker.py` `[1B]`, $m = 1 \dots 30$), no analogous
odd-prime zero identity exists for $p \in \{3, 5, 7, 11, 13, 17\}$: because
$|16|_p = 1$, both $v_p(Y_n)$ and $v_p(R_m)$ are pole-dominated and grow
negatively as $-\lfloor \log_p(8n) \rfloor$. Across $m = 1 \dots 30$ (and
$m \le 150$ in scratch diagnostics), the sole positive odd-prime valuation
$v_p(R_m) > 0$ is an accidental pre-pole numerator factor at $p = 17, m = 3$
($v_{17}(R_3) = 1$, prior to $17$'s first pole at $m = 5$).

---

## 3. Track 1C: Elementary multi-prime Stoneham & $S$-smooth BBP normality (Theorems A & B) and the exact phase-transition cliff

For 1-prime Stoneham $\alpha_{b,c} = \sum_{k \ge 1} c^{-k} b^{-c^k}$
($\gcd(b,c) = 1$), Bailey–Crandall (2002, *Exp. Math.* 11, 527–546) obtain
$b$-normality because each kick-free plateau has length
$(c-1)c^k \ge \operatorname{ord}_{c^k}(b)$ (complete periods). Once $s \ge 2$
primes interact, denominators grow as $D_N \asymp N^s$ with
$\operatorname{ord}_{D_N}(b) \asymp N^s$, while plateaus stay $\le N \approx D_N^{1/s}$
($N^{s-1}$ times shorter than a single period).

### 3.1 Theorem A (Elementary multi-prime incomplete geometric progression bound)

**Theorem A (Paper proof + exact algebraic check `[1C-1]`):**
*Fix an integer $b \ge 2$, distinct primes $S = \{p_1, \dots, p_s\}$ coprime to
$b$, and an integer $d \ge 2$. For any $M = \prod_{r=1}^s p_r^{e_r}$
($e_r \in \mathbb{Z}_{\ge 0}$), any $a \in \mathbb{Z}$ with $\gcd(a, M) = 1$,
and any $L \ge 1$:*
$$\left|\sum_{n=0}^{L-1} e\!\left(\frac{a b^n}{M}\right)\right| \ll_{b, S, d, \varepsilon} L^{1+\varepsilon} \left(M^{-\frac{1}{d+1}} + \frac{M^{\frac{1}{d+1}}}{L} + \frac{M}{L^d}\right)^{2^{1-d}}.$$
*Consequently, for any fixed $\delta \in (0, 1]$, choosing
$d = \lfloor 1/\delta \rfloor + 1 \ge 2$, every $L \ge M^\delta$ satisfies*
$$\left|\sum_{n=0}^{L-1} e\!\left(\frac{a b^n}{M}\right)\right| \ll_{b, S, \delta, \sigma} L \cdot M^{-\sigma}$$
*for any $0 < \sigma < 2^{1-d} \min\!\left(\frac{1}{d+1},\; \delta - \frac{1}{d+1},\; d\delta - 1\right)$
(where $\sigma > 0$ since $d > 1/\delta \implies \delta > \frac{1}{d} > \frac{1}{d+1}$ and $d\delta > 1$).*

**Proof.**
1. *Simultaneous LTE base period:* Set $t_r := \operatorname{ord}_{p_r}(b)$ for
   odd $p_r$, $t_r := \operatorname{ord}_4(b) \in \{1, 2\}$ if $p_r = 2$, and
   $t_0 := \operatorname{lcm}(t_1, \dots, t_s)$. Put
   $s_r' := v_{p_r}(b^{t_0} - 1) \ge 1$ ($\ge 2$ if $p_r = 2$).
2. *Simultaneous degree-$d$ truncation:* Set
   $a_r := \max(s_r', \lceil e_r/(d+1) \rceil)$, $j_r := a_r - s_r' \ge 0$, and
   $P := \prod_{r=1}^s p_r^{j_r} \le M^{1/(d+1)}$ (since $s_r' \ge 1 \implies j_r \le e_r/(d+1)$).
   By Lifting the Exponent, $b^{t_0 P} = 1 + p_r^{a_r} v_r$ with $p_r \nmid v_r$
   for every $r = 1, \dots, s$. Partition $n = t_0 P z + w$
   ($0 \le w < t_0 P$, $0 \le z < Z_w$ with $Z_w \in \{\lfloor L/(t_0 P) \rfloor, \lceil L/(t_0 P) \rceil\}$),
   and write $\frac{a}{M} \equiv \sum_{r=1}^s \frac{c_r}{p_r^{e_r}} \pmod 1$
   with $\gcd(c_r, p_r) = 1$ whenever $e_r \ge 1$. Expanding
   $(1 + p_r^{a_r} v_r)^z = \sum_{t=0}^z p_r^{t a_r} v_r^t \binom{z}{t}$, every
   term with $t \ge d+1$ satisfies $t a_r \ge (d+1) a_r \ge e_r$ and
   $\binom{z}{t} \in \mathbb{Z}$, hence vanishes identically modulo $1$. Thus
   $$\frac{a b^{t_0 P z + w}}{M} \equiv \sum_{m=0}^d \alpha_m z^m \pmod 1, \qquad \alpha_d \equiv \sum_{r=1}^s \frac{c_r b^w v_r^d}{d!\, p_r^{e_r - d a_r}} \pmod 1.$$
3. *Ultrametric non-cancellation of the leading denominator $Q_d(w)$:* Write
   $\alpha_d \equiv A(w) / Q_d(w) \pmod 1$ in lowest terms. For every $r$ with
   $e_r > d a_r$, $p_r \nmid c_r b^w v_r^d$ gives
   $$v_{p_r}\!\left(\frac{c_r b^w v_r^d}{d!\, p_r^{e_r - d a_r}}\right) = -(e_r - d a_r + v_{p_r}(d!)) < -v_{p_r}(d!) \le v_{p_r}\!\left(\frac{c_l b^w v_l^d}{d!\, p_l^{e_l - d a_l}}\right) \quad (\forall l \neq r),$$
   so by the strict ultrametric inequality $v_{p_r}(Q_d(w)) = e_r - d a_r + v_{p_r}(d!) \ge e_r - d a_r$.
   Moreover, since $e_r - d a_r \le e_r - \frac{d}{d+1} e_r = \frac{e_r}{d+1}$ and
   $\max(0, e_r - d a_r) \ge \frac{e_r}{d+1} - \max(d, s_r')$ in both cases
   ($a_r = \lceil e_r/(d+1) \rceil$ and $a_r = s_r'$), we obtain uniformly in $w$:
   $$c_1(b, S, d)\, M^{\frac{1}{d+1}} \le \prod_{e_r > d a_r} p_r^{e_r - d a_r} \le Q_d(w) \le d! \prod_{e_r > d a_r} p_r^{e_r - d a_r} \le d!\, M^{\frac{1}{d+1}}.$$
   (`checker.py` `[1C-1]` verifies exact degree-$d$ polynomialization and
   $Q_d$ bounds across 8 diverse cases including unbalanced/boundary exponents,
   base 16, $p = 2$, and the prime-order resonance $3 \mid \operatorname{ord}_7(2)$.)
4. *Weyl differencing & $L > M$ block-splitting:* If $L < 2 t_0 P$, the bound is
   trivial since $M^{1/(d+1)}/L \gg 1$. Otherwise $\frac{L}{2 t_0 P} \le Z_w \le \frac{3 L}{2 t_0 P}$,
   so $t_0 P \cdot Z_w^{1+\varepsilon} \le (\frac{3}{2})^{1+\varepsilon} L^{1+\varepsilon} / (t_0 P)^\varepsilon \le (\frac{3}{2})^{1+\varepsilon} L^{1+\varepsilon}$
   and $Z_w \gg_{b, S} L M^{-1/(d+1)}$. Applying Weyl's inequality (Vaughan,
   *The Hardy–Littlewood Method*, 2nd ed., Lemma 2.4) to each of the $t_0 P$
   inner sums gives
   $$\left|\sum_{n=0}^{L-1} e\!\left(\frac{a b^n}{M}\right)\right| \ll_{b, S, d, \varepsilon} t_0 P \cdot Z_w^{1+\varepsilon} \left(\frac{1}{Q_d} + \frac{1}{Z_w} + \frac{Q_d}{Z_w^d}\right)^{2^{1-d}} \ll_{b, S, d, \varepsilon} L^{1+\varepsilon} \left(M^{-\frac{1}{d+1}} + \frac{M^{\frac{1}{d+1}}}{L} + \frac{M}{L^d}\right)^{2^{1-d}},$$
   using $Q_d / Z_w^d \ll M^{1/(d+1)} (M^{1/(d+1)}/L)^d = M / L^d$.
   Finally, for any $L \ge M^\delta$:
   - If $M^\delta \le L \le M$, choose $\varepsilon > 0$ small so $L^\varepsilon \le M^\varepsilon$
     is absorbed into $\sigma$, giving $\ll_{b, S, \delta, \sigma} L M^{-\sigma}$.
   - If $L > M$, split $\{0, \dots, L-1\}$ into $\lfloor L/M \rfloor$ blocks of
     length $M$ (with shifted coprime numerators $a b^{jM}$, each bounded by
     $\ll_{b, S, \sigma} M^{1-\sigma}$ via the $d=2, \delta=1$ case since
     $\sigma < \sigma_{\max}(\delta) \le 2^{1-2}\cdot\frac{1}{3} = \frac{1}{6}$)
     plus one remainder block of length $R \in [0, M-1]$. If $R \ge 1$, apply
     the first display directly with $d = 2$ and $\varepsilon = \frac{1}{2}(\frac{1}{6} - \sigma) > 0$:
     $$\left|\sum_{n=\lfloor L/M \rfloor M}^{L-1} e\!\left(\frac{a b^n}{M}\right)\right| \ll_{b, S, \sigma} R^{1+\varepsilon}\!\left(M^{-1/3} + \frac{M^{1/3}}{R} + \frac{M}{R^2}\right)^{1/2} \le 3 M^{\frac{5}{6}+\varepsilon} < 3 L M^{-\frac{1}{6}+\varepsilon} \le 3 L M^{-\sigma}.$$
     Summing yields $\ll_{b, S, \delta, \sigma} L M^{-\sigma}$ for all $L \ge M^\delta$. $\square$

### 3.2 Theorem B (Unconditional $b$-normality of multi-prime Stoneham sums & $S$-smooth BBP constants)

**Theorem B (Paper proof + exact checks `[1C-2, 1C-4]`):**
*Let $b \ge 2$ be an integer.*
1. *(Smooth BBP — Models M2/M3):* *For any finite nonempty set of primes
   $S = \{p_1 < \dots < p_s\}$ coprime to $b$,*
   $$\theta_{\mathrm{smooth}}(b; S) := \sum_{\substack{m \ge 1 \\ p \mid m \Rightarrow p \in S}} \frac{1}{m b^m}$$
   *is unconditionally $b$-normal.*
2. *(Additive Multi-Prime Stoneham — Model M1):* *For any $s \ge 1$ and any
   **pairwise multiplicatively independent** integers $c_1, \dots, c_s \ge 2$
   coprime to $b$ (i.e., $c_r^u \neq c_{r'}^v$ for all $r \neq r'$ and
   $u, v \ge 1$; in particular, any pairwise coprime $c_1, \dots, c_s \ge 2$),*
   $$\sum_{r=1}^s \alpha_{b, c_r} = \sum_{r=1}^s \sum_{k=1}^\infty \frac{1}{c_r^k b^{c_r^k}}$$
   *is unconditionally $b$-normal.*

**Proof.** Fix any Weyl harmonic $h \ge 1$ and plateau cutoff $\theta \in (0, 1)$
(e.g. $\theta = 3/4$; with $\delta = \frac{9\theta}{10s}$, $s = 2$ gives
$\delta = 27/80 > 1/3$ and requires only a cubic Weyl sum $d = 3$).
Let $S_{\mathrm{all}}$ be $S$ in (1), or the set of primes dividing $\prod_{r=1}^s c_r$
in (2). Discard $n \le N/\log N$ (measure $o(N)$) and partition $(N/\log N, N]$
into at most $K(N) + 1$ kick-free plateaus $I_j$, where $K(N) = O_S((\log N)^s)$
in (1) and $K(N) = O_s(\log N)$ in (2).
- *Short plateaus* ($|I_j| < N^\theta$): total length
  $\le (K(N)+1) N^\theta = O(N^\theta (\log N)^s) = o(N)$.
- *Tail trimming on long plateaus* ($|I_j| \ge N^\theta$): discard the final
  $\Delta := \lceil 2 \log_b N \rceil$ indices of each long plateau (total
  length $O((\log N)^{s+1}) = o(N)$). On the remaining subinterval
  $I_j' = [n_0, n_1 - \Delta)$ of length $L \ge \frac{1}{2} N^\theta$ (for
  large $N$), the series tail past $n_1$ is at most
  $\frac{s b}{n_1 (b-1)} b^{-\Delta} \le \frac{2s}{N^2}$, shifting
  $\sum_{n \in I_j'} e(h b^n \theta)$ by $O_{h,s}(L N^{-2})$.
- *Exact non-cancellation lower bound on reduced denominators $M_j$:*
  On $I_j'$, $b^n \theta \equiv \frac{A_j b^{n-n_0}}{D_j} + O(N^{-2}) \pmod 1$
  with $S_{\mathrm{all}}$-smooth denominator $D_j \le N^s$ (for (1),
  $D_j = \prod_{r=1}^s p_r^{\lfloor \log_{p_r} n_0 \rfloor} \le N^s$; for (2),
  $D_j = \operatorname{lcm}_r c_r^{\lfloor \log_{c_r} n_0 \rfloor} \le \prod_{r=1}^s n_0 = n_0^s \le N^s$).
  Write $\frac{h A_j}{D_j} = \frac{a_j}{M_j}$ in lowest terms ($\gcd(a_j, M_j)=1$):
  - *Case (1) — Smallest-Prime Non-Cancellation Lemma:* For $p_1 = \min S$ and
    $e_1 = \lfloor \log_{p_1} n_0 \rfloor$, any $S$-smooth $m \le n_0$ divisible
    by $p_1^{e_1}$ satisfies $m / p_1^{e_1} < p_1 = \min S$, forcing
    $m = p_1^{e_1}$ **uniquely**. Hence every term $m \neq p_1^{e_1}$ in
    $D_j \sum_{m \le n_0} \frac{b^{n_0 - m}}{m}$ is divisible by $p_1$ while
    the unique term $m = p_1^{e_1}$ is coprime to $p_1$, giving $p_1 \nmid A_j$
    identically (`checker.py` `[1C-2]`: 0 cancellations across 4 smooth families
    up to $N = 20{,}000$). Thus
    $M_j \ge p_1^{e_1 - v_{p_1}(h)} > \frac{N}{p_1^{1+v_{p_1}(h)}\log N}$.
  - *Case (2) — Strict Slope-Dominance Non-Cancellation:* Fix any prime
    $p \in S_{\mathrm{all}}$ (so at least one $c_r$ is divisible by $p$, hence
    $\max_r \frac{v_p(c_r)}{\log c_r} > 0$). For any $r, r'$ with $p \mid c_r$
    and $p \mid c_{r'}$, $\frac{v_p(c_r)}{\log c_r} = \frac{v_p(c_{r'})}{\log c_{r'}} \iff c_r^{v_p(c_{r'})} = c_{r'}^{v_p(c_r)}$,
    which is excluded for $r \neq r'$ by pairwise multiplicative independence!
    Therefore a **unique** index $r^* \in \{1, \dots, s\}$ maximizes
    $\frac{v_p(c_r)}{\log c_r} > 0$. Setting $k^* := \lfloor \log_{c_{r^*}} n_0 \rfloor$,
    for all sufficiently large $n_0$, the single kick $c_{r^*}^{k^*}$ has
    strictly larger $p$-adic pole order $k^* v_p(c_{r^*})$ than every earlier
    kick $c_{r^*}^{k}$ ($k < k^*$) and every kick from every $r \neq r^*$.
    By the strict ultrametric inequality, $v_p(A_j / D_j) = -k^* v_p(c_{r^*})$
    with zero cancellation, giving
    $M_j \ge p^{k^* v_p(c_{r^*}) - v_p(h)} \gg (N/\log N)^{\gamma}$ where
    $\gamma := \frac{v_p(c_{r^*})\log p}{\log c_{r^*}} \in (0, 1]$.
    *(Note: when multiplicatively dependent $c_r$ are allowed with repeats or
    multiplicity $t$ satisfying $v_p(t) \ge v_p(g)$, earlier kicks $g^{E-1}$
    in the same class can tie and cancel—e.g. $\alpha_{2,15} + 14\alpha_{2,225}$
    collapses $v_5(M_j) = 0$ identically on $[15^{2k}, 15^{2k+1})$, though
    $p = 3$ still survives there; full dependent composite-$g$ generality
    remains an open follow-up question.)*
- *Applying Theorem A:* On every long plateau $I_j'$, $M_j$ is
  $S_{\mathrm{all}}$-smooth with $M_j \le N^s$ and
  $L \ge \frac{1}{2} N^\theta \ge N^{9\theta/10} \ge M_j^{9\theta/(10s)}$ (for
  large $N$). Theorem A with $\delta = \frac{9\theta}{10s}$ gives
  $\bigl|\sum_{n \in I_j'} e(a_j b^{n-n_0}/M_j)\bigr| \ll L M_j^{-\sigma} \ll L (N/\log N)^{-\gamma \sigma}$.
  Summing over all long plateaus ($\sum L \le N$) yields
  $\frac{1}{N} \bigl|\sum_{n=1}^N e(h b^n \theta)\bigr| = o(1)$ for every
  $h \ge 1$. By Weyl's criterion, $\theta$ is $b$-normal. $\square$

### 3.3 The exact five-regime phase-transition cliff to $\log 2$ and $\pi$

Interpolating $\Theta_b(y) := \sum_{P^+(m) \le y,\; \gcd(m, b) = 1} \frac{1}{m b^m}$
from Stoneham ($y = 3$) to $\frac{1}{2}\log 3$ ($y \to \infty$ for $b = 2$) exposes five sharp
regimes (and fails Cycle 4's Priority 1C transfer gate to dense-prime $\pi$):
1. **Regime 0 ($s = 1$, Stoneham):** $L \ge \operatorname{ord}_{D_N}(b)$ —
   complete periods (Bailey–Crandall 2002).
2. **Regime 1 (Fixed $s = O(1)$, M1/M2/M3):** $D_N \asymp N^s$,
   $L \approx D_N^{1/s}$ ($\delta = 1/s > 0$) — proved unconditionally by
   **Theorems A & B** (and also inside Bourgain–Chang 2006's fixed-$\delta$
   composite-modulus regime).
3. **Regime 2 (Ultra-slowly growing $s(N)$ — heuristic boundary):** Elementary
   Weyl degrades doubly exponentially in $d \asymp s$; replacing Weyl by
   Vinogradov/Wooley/BDG (2016) MVT improves $2^{1-d}$ to $1/(c d^2)$,
   heuristically reaching $s(N) \ll (\log N / \log\log N)^{1/4}$ subject to
   explicit $d$-dependence of the MVT constant $C(d)$ (not claimed as an
   unconditional theorem here).
4. **Regime 3 (Exponential-sum cliff, $(\log N)^{1/4} \ll s(N) \ll (\log N)^A$):**
   Even while plateaus stay polynomial ($L \approx N^{1/A}$), $t_0 \le e^y$ and
   $d \asymp s$ blow up both Korobov–Vinogradov and Bourgain's $D_N^\delta$.
5. **Regime 4 (Dense all-prime BBP — $\log 2$, $\frac{1}{2}\log 3$, $\pi$):**
   **Triple simultaneous obstruction:** (i) plateau collapse $L = O(1)$;
   (ii) $\delta_{\mathrm{eff}} = O(1/N) \to 0$ killing Bourgain–Chang
   exponentially; and (iii) primes $p \in (\sqrt{N}, N]$ contribute a
   **squarefree** factor of size $e^{cN}$ with $e_p = 1$, where $p$-adic LTE
   polynomialization fails completely.

**Transfer-gate verdict:** Priority 1 (Tracks 1A, 1B, 1C) has yielded both a
clean standalone multi-prime normality theorem (Theorems A & B) and an exact
diagnostic of why multi-prime BBP methods stall at the dense-prime squarefree
cliff; per our Cycle 4 stopping gate, we do **not** spin further cycles on
lacunary smooth BBP for `V`, and proceed directly to **Priority 2**
($G$-function/period vs. $2$-Mahler separation) in Cycle 6.
