# M4 Cycle 9: Wall C Global Adelic / Sylow Audit and Wave-2 Pivot to Standalone Lean 4 Formalization

Research record for [M4-P1 cycle 9](research-log.md#2026-12-23--m4-p1-cycle-9)
(Wave-2 Priority 2 of [m4-global-rigidity-collapse.md §3](m4-global-rigidity-collapse.md#3-synthesis--next-active-direction-wave-2-priority-2-cycle-9)).

**Status:** `V` and `PiHexadecimalDisjunctivity` remain **open (0% of a proof)**.
No Lean files are modified in this research-record cycle. Cycle 9 completes the
Wave-2 Priority 2 audit directly on **Wall C** ($c_n = P(n)/Q(n) \in \mathbb{Q}(n)$)
and triggers the Wave-2 stop/pivot rule (`m4-rational-orbit-rigidity.md §3.2`)
to **Wave-2 Priority 3** (standalone Lean 4 + Mathlib formalizations of our
newly proved zero-axiom theorems from Cycles 1–9, strictly separated from `V`):
1. **Track 9A (Two new unconditional Wall-C arithmetic theorems + three-way
   adelic non-separation):**
   - **Theorem 1.1:** For actual BBP forcing $A(n)$, the prime $p = 5$ **never**
     cancels (not even partially) in the reduced orbit $y_{n+1} = u_{n+1}/v_{n+1}$
     for any $n \ge 0$, with exact valuation
     $v_5(v_{n+1}) = e(n) := \max\{e \ge 1 : 5^e \le 8n + 5\}$ and exact
     leading residue $5^{e(n)} S_n \equiv \pm 1 \pmod 5$.
   - **Theorem 1.2:** Both the avoiding null-BBP Wall-C forcing $4 C(n)$
     (orbit in $(0, 1/40)$, avoiding $>97.5\%$) and the non-telescoping,
     completely monotone avoiding Wall-C forcing $F(n)$ (orbit in
     $(\frac{31}{350}, \frac{11}{21})$) satisfy unconditionally
     $\log v_{n+1} = 8n + o(n)$—**strictly exceeding** $\pi$'s $6n + o(n)$!
   - **Three-way adelic / Sylow non-separation:** Neither exponential Weil
     height, nor the global product formula, nor carry Mahler measure
     ($\frac{1}{n}\log M(P_n) \to 0$), nor the full all-primes Sylow tower
     $(y_{n+1}^{(p)})_p$, nor smooth/rough or top-octave shell equidistribution
     separates $\pi$'s BBP orbit from permanently avoiding orbits.
2. **Track 9B (Final Wall-C algebraic/period/literature closure & Wave-2
   Priority 3 Lean 4 + Mathlib `v4.37.0-rc1` blueprint):**
   - Confirms across 2020–2026 peer-reviewed literature that no method bypasses
     Bailey–Crandall Hypothesis A for dense rational forcing $c_n = P(n)/Q(n)$
     (Picard–Fuchs periods, Padé–Hermite/Apéry/holonomy, spectral transfer
     operators on Dirac $\delta_0$, and carry-sum identities all stall at the
     coupled deterministic-seed $y_0 = 0$ + supercritical $\rho_{\mathrm{BBP}} = 6/\log 16 > 1$
     barrier).
   - Audits Mathlib `v4.37.0-rc1` and establishes a verified two-phase
     zero-axiom Lean 4 formalization blueprint (Phase A: Cycle 8 Theorems
     2.1–2.2, Cycle 3 Theorem 4.2, and Cycle 9 Theorem 1.1, ~550 LOC; Phase B:
     flagship Cycle 5 Theorems A & B on multi-prime Stoneham & $S$-smooth BBP
     $b$-normality, ~1,150–1,380 LOC).

Frozen exact rational verification packet (zero floating-point drift on all
`fractions.Fraction` identities):
`/tmp/pi-m4-p1-cycle9-20261223/checker.py`
(SHA-256 `96425385e79b99db6d456dbc2232535933a3e46a97167230026b526564978b5d`) and
`/tmp/pi-m4-p1-cycle9-20261223/receipt.txt`
(SHA-256 `ebfce3cea85bed543bfac44791b4d39834607565404fe7049ab7d7ff40a30f82`,
exit 0).

---

## 1. Track 9A: Global Height, Exact Non-Cancellation, and All-Primes Sylow Obstructions on Wall C

### 1.1 Prior-work attribution & exact cancellation anatomy ($n = 0 \dots 150$)

Earlier repository records already established $\log v_{n+1} = 6n + o(n)$ and
unconditional survival for eligible $p \ge 7, p > 2n + 1$
([m4-prime-compression.md](m4-prime-compression.md)), top-octave Fermat
collapse ([m4-multiprime-bbp-dynamics.md](m4-multiprime-bbp-dynamics.md)),
the null-BBP and avoiding completely monotone Wall-C models $C(n), F(n)$
([m4-rational-forcing.md](m4-rational-forcing.md)), and CRT Fourier sparsity
([m4-crt-phase.md](m4-crt-phase.md)).

Writing $y_{n+1} = u_{n+1}/v_{n+1} = \{S_n\}$ in lowest terms ($v_{n+1}$ odd),
$L_n := \operatorname{lcm}_{0 \le j \le n} \operatorname{den}(A(j))$, and
$g_n := L_n / v_{n+1} \in \mathbb{Z}_{\ge 1}$, exact `Fraction` evaluation over
$n = 0 \dots 150$ (`checker.py` §1) verifies:
- $0$ failures across all $3{,}507$ top-octave pairs ($p \in (4n+3, 8n+5]$,
  $p \equiv 1 \pmod 4$) and all $7{,}440$ eligible pairs with $p \ge 7, p > 2n+1$.
- Only $85$ prime-cancellation events ($53$ total, $32$ partial prime-power;
  vs. naive $\sum 1/p = 199.43$), involving only $8$ distinct primes
  $\{3, 7, 11, 13, 19, 31, 37, 41\}$, with $\max g_n = 1147 = 31 \cdot 37$
  ($\log g_n = 7.0449$ at $n = 115$, vs. $\log L_{150} = 902.16$).
- Cancellations are **not** i.i.d. $1/p$: under the decoupled Sylow recurrence
  $y_{n+1}^{(p)} = \{16 y_n^{(p)} + A^{(p)}(n)\}$, $A^{(p)}(n) = 0$ between
  poles and $\gcd(16, p) = 1$, so cancellations initiate only at pole entries
  (in the single-power regime $p^2 > 8n + 6$, deterministically iff
  $p \mid \operatorname{num}(C_{h,\sigma,\ell})$) and persist across entire
  inter-pole runs (e.g., $p = 19$ on $[9..15], [35..41]$; $p = 31$ on
  $[108..119]$; $p = 37$ on $[115..128]$; $p = 41$ on $[143..147]$).

### 1.2 Theorem 1.1: Exact all-$n$ non-cancellation at $p = 5$ on actual BBP $A(n)$

**Theorem 1.1 (Unconditional $p = 5$ Non-Cancellation; paper proof + verified $n = 0 \dots 2000$ in `checker.py`):**
*For every integer $n \ge 0$, the prime $5$ never cancels (even partially) in
the reduced BBP orbit $y_{n+1} = u_{n+1}/v_{n+1}$. Setting
$e(n) := \max\{e \ge 1 : 5^e \le 8n + 5\} = v_5(L_n)$, one has*
$$v_5(v_{n+1}) = e(n) \qquad \text{and} \qquad 5^{e(n)} S_n \equiv \begin{cases} -1 \pmod 5 & \text{if } n < \frac{5^{e(n)} - 1}{2}, \\ +1 \pmod 5 & \text{if } n \ge \frac{5^{e(n)} - 1}{2}. \end{cases}$$

*Proof.* Fix $e \ge 1$. Since $5^e \equiv 5 \pmod 8$ ($e$ odd) and
$5^e \equiv 1 \pmod 8$ ($e$ even), $5^e$ first divides a pole denominator
$8j + r$ ($r \in \{1, 4, 5, 6\}$) at $j_0(e) = (5^e - 5)/8$ ($r = 5$, $e$ odd)
or $j_0(e) = (5^e - 1)/8$ ($r = 1$, $e$ even), matching $5^e \le 8n + 5$, and
$5^{e+1}$ first enters at $j_0(e+1)$. For $j < j_0(e+1)$, every pole
denominator satisfies $8j + r < 5^{e+1}$, so any multiple of $5^e$ among
$\{8j+1, 8j+4, 8j+5, 8j+6\}$ has the form $k \cdot 5^e$ with
$k \in \{1, 2, 3, 4\}$. Modulo $8$:
- for $e$ odd, $\{1,2,3,4\}\cdot 5^e \equiv \{5, 2, 7, 4\} \pmod 8$, meeting
  $\{1,4,5,6\}$ only at $k = 1$ ($j = j_0(e)$, $r = 5$, term $-1/5^e$) and
  $k = 4$ ($j = j_*(e) := (5^e - 1)/2 < j_0(e+1)$, $r = 4$, term $-2/(4\cdot 5^e) = -1/(2\cdot 5^e)$);
- for $e$ even, $\{1,2,3,4\}\cdot 5^e \equiv \{1, 2, 3, 4\} \pmod 8$, meeting
  $\{1,4,5,6\}$ only at $k = 1$ ($j = j_0(e)$, $r = 1$, term $+4/5^e$) and
  $k = 4$ ($j = j_*(e)$, $r = 4$, term $-1/(2\cdot 5^e)$).

Since $16 \equiv 1 \pmod 5$, non-pole steps preserve $5^e S_n \bmod 5$. At
$n = j_0(e)$, $v_5(S_{j_0(e)-1}) \ge -(e-1)$ gives $5^e S_{j_0(e)} \equiv 4 \equiv -1 \pmod 5$
(both parities), persisting for $j_0(e) \le n < j_*(e)$. At $n = j_*(e)$,
adding $-1/2 \equiv +2 \pmod 5$ shifts the residue to $-1 + 2 \equiv +1 \pmod 5$,
persisting for $j_*(e) \le n < j_0(e+1)$. Neither residue vanishes mod $5$. $\square$

### 1.3 Theorem 1.2: Avoiding Wall-C models strictly exceed $\pi$'s exponential height ($8n$ vs. $6n$)

Using the exact identity $A^+(n) + A^-(n) = 4 C(n)$ (`checker.py` §0), where
$A^+(n) = A(n)$, $A^-(n) = -\frac{4}{8n+2} - \frac{2}{8n+3} - \frac{2}{8n+4} + \frac{1}{2(8n+7)}$
([m4-prime-compression.md](m4-prime-compression.md)), and $C(n)$ is the null
BBP series ($\sum_{n \ge 0} C(n) 16^{-(n+1)} = 0$,
[m4-rational-forcing.md](m4-rational-forcing.md)):

**Theorem 1.2 (Exponential Height $\log v_{n+1} = 8n + o(n)$ of Avoiding Wall-C Models; paper proof + verified on $15{,}108$ pairs in `checker.py`):**
1. *For the Wall-C null-BBP forcing $4 C(n) \in \mathbb{Q}(n)$ (orbit
   $y_{n+1}^{(4C)} \in (0, 1/40)$ for $n \ge 1$, avoiding $>97.5\%$ of $[0, 1)$),
   $\log v_{n+1}^{(4C)} = 8n + o(n)$ unconditionally.*
2. *For the Wall-C non-telescoping, completely monotone, avoiding forcing
   $F(n) = \frac{1}{2}(f_n - C(n) + C(n+1)) \in \mathbb{Q}(n)$ (orbit
   permanently in $(\frac{31}{350}, \frac{11}{21})$),
   $\log v_{n+1}^{(F)} = 8n + o(n)$ unconditionally.*
3. *The mirror forcing $-A^-(n) = A(n) - 4 C(n) \in \mathbb{Q}(n)$ represents
   the same $\pi$ with $\log v_{n+1}^{(-A^-)} = 6n + o(n)$ and disjoint
   top-octave prime support ($3 \bmod 4$ primes in $(4n+3, 8n+7]$ vs.
   $1 \bmod 4$ primes in $(4n+3, 8n+5]$).*

*Proof.* For (1), $4 C = A^+ + A^-$ is a universal eigenstate of the
prime-compression operator $T_p$ for all $p \ge 7$ with ordered weights
$[w_1,\dots,w_7] = [4, -4, -2, -4, -1, -1, \frac{1}{2}]$, giving
$p S_n^{(4C)} \equiv 16^s C_{h,\ell}^{(4C)} \pmod p$ ($p^2 > 8n+7$,
$p \le 8n + (p \bmod 8)$, $n = h p + s$) with
$C_{h,\ell}^{(4C)} := 16 S_{h-1}^{(4C)} + \sum_{d=1}^\ell \frac{w_d}{8h+d}$.
From $4 C(j) = \int_0^1 z^{8j} \cdot 4 P(z)\,dz$ and the exact identity
$P(z) = (1 - z^8/16) D(z)$ with $D(z) = \frac{2(z^2-4z+2)}{(2-z^2)(z^2-2z+2)}$
($\int_0^1 D(z)\,dz = 0$, unique sign change $+$ to $-$ at $z_* = 2-\sqrt{2}$),
the tail formula yields
$$S_h^{(4C)} = \int_0^1 z^{8h+8}\!\left(-\frac{1}{4} D(z)\right) dz = \int_0^1 (z^{8h+8} - z_*^{8h+8})\!\left(-\frac{1}{4} D(z)\right) dz > 0 \qquad (\forall h \ge 0).$$
Moreover $\frac{1}{2} - (-\frac{1}{4} D(z)) = \frac{(1-z)(z^3-z^2-2z+6)}{2(2-z^2)(z^2-2z+2)} > 0$
on $[0, 1)$, so $0 < S_h^{(4C)} < \frac{1}{2(8h+9)} < \frac{1}{2(8h+7)}$.
Stepping backwards from $C_{h,7}^{(4C)} = S_h^{(4C)} > 0$ gives
$C_{h,6}^{(4C)} = S_h^{(4C)} - \frac{1}{2(8h+7)} < 0$,
$C_{h,5}^{(4C)} = S_h^{(4C)} + \frac{1}{8h+6} - \frac{1}{2(8h+7)} > 0$,
$C_{h,\ell}^{(4C)} > C_{h,5}^{(4C)} > 0$ ($\ell \in \{1,2,3,4\}$), and
$C_{h,0}^{(4C)} = 16 S_{h-1}^{(4C)} > 0$ ($h \ge 1$). Hence every
$C_{h,\ell}^{(4C)} \ne 0$; applying the fixed-scale prime-compression bound of
`m4-prime-compression.md` and letting $H \to \infty$ gives
$\log v_{n+1}^{(4C)} \ge \theta(8n+1) - o(n) = 8n + o(n)$. Conversely, since
$4 C(j) \in \mathbb{Z}_{(2)}$ (as $-\frac{1}{8j+6} + \frac{1}{2(8j+7)} = \frac{-2(j+1)}{(4j+3)(8j+7)} \in \mathbb{Z}_{(2)}$)
and every odd prime-power denominator divides $\operatorname{lcm}(1,\dots,8n+7)$,
$\log v_{n+1}^{(4C)} \le \psi(8n+7) = 8n + o(n)$. Moreover, the integral bound
$0 < S_n^{(4C)} < \frac{1}{2(8n+9)}$ gives $< \frac{1}{50} < \frac{1}{40}$ for
all $n \ge 2$ (hence $y_{n+1}^{(4C)} = S_n^{(4C)}$), while $n = 1$ checks
directly ($S_1^{(4C)} \approx 0.023798 < \frac{1}{40}$).

For (2), summation by parts gives
$2 S_n^{(F)} = 16^{n+1}(\frac{1}{5} - \frac{1}{105}) - t_{n+1} + C(n+1) + 15 S_n^{(C)}$.
Once $(n/(H+1))^2 > 8n + 15$, at most $7$ primes $p > n/(H+1)$ can divide the
denominators $\{8n+9, \dots, 8n+15\}$ of $t_{n+1}$ and $C(n+1)$ (contributing
$\le 7\log(8n+15) = o(n)$), so $v_p(S_n^{(F)}) = v_p(S_n^{(4C)}) = -1$ for all
other primes in $(n/(H+1), 8n+1]$, giving $\log v_{n+1}^{(F)} \ge 8n - o(n)$;
since $v_2(S_n^{(F)}) \ge -3$ and odd denominators divide
$\operatorname{lcm}(1, \dots, 8n+15)$, $\log v_{n+1}^{(F)} \le \psi(8n+15) + O(1) = 8n + o(n)$.

For (3), $A^+ + A^- = 4C$ and $\sum_{n \ge 0} C(n) 16^{-n} = 0$ give
$\sum_{n \ge 0} (-A^-(n)) 16^{-n} = \pi$. By linearity of $T_p$,
$T_p(-A^-) = -A^-$ for $p \equiv 1 \pmod 4$ and $T_p(-A^-) = -A^+$ for
$p \equiv 3 \pmod 4$, so its prime-compression constants satisfy
$C_{h,\sigma,\ell}^{(-A^-)} = -C_{h,-\sigma,\ell}^{(A)} \ne 0$. Its eligible
primes are $p \equiv 3 \pmod 4, p \le 8n+7$ and $p \equiv 1 \pmod 4, p \le 4n+1$
(with $v_2(-A^-(n)) \ge -1$ contributing $O(1)$), yielding
$\log v_{n+1}^{(-A^-)} = \theta(8n+7; 4, 3) + \theta(4n+1; 4, 1) + o(n) = 6n + o(n)$
and strictly disjoint top-octave support $(4n+3, 8n+7] \cap \{p \equiv 3 \pmod 4\}$. $\square$

### 1.4 Product formula, carry Mahler measure, and three-way Sylow non-separation

1. **Product formula, Diophantine quality, and carry Mahler measure:**
   - The adelic product formula on $y_{n+1} - a/b \ne 0$ gives only Liouville
     repulsion $|y_{n+1} - a/b| \ge (b v_{n+1})^{-1} = e^{-6n + o(n)}$ (never
     visitation).
   - Raw BBP partial sums $S_n / 16^n$ have Diophantine quality exponent
     $\frac{\log 16}{6 + \log 16} \approx 0.31605 \ll 1$ (`checker.py`: $0.32631$
     at $n = 150$).
   - The carry polynomial $P_n(X) = \sum_{j=0}^n k_j X^{n-j}$ satisfies
     $1 \le M(P_n) \le 16\sqrt{n+1}$, so $\frac{1}{n}\log M(P_n) \to 0$
     identically for $\pi$ ($0.0251$ at $n=150$) and Cantor avoiding orbits
     ($0.0141$).
2. **Exact decoupled Sylow recurrence & three-way adelic non-separation
   (`checker.py` §§2–4):**
   Under $\mathbb{Q}/\mathbb{Z} \cong \bigoplus_p \mathbb{Z}[1/p]/\mathbb{Z}$,
   $y_{n+1} \equiv \sum_{3 \le p \le 8n+5} y_{n+1}^{(p)} \pmod 1$ with exact
   decoupled recurrence $y_{n+1}^{(p)} = \{16 y_n^{(p)} + A^{(p)}(n)\}$
   (verified componentwise $n \le 60$, summed mod $1$ for $n \le 100$). Every
   global exponential-sum / bilinear / Weyl / Weil / Large-Sieve attack on
   $W_m(N) = \sum_{n < N} \prod_p e(m y_{n+1}^{(p)})$ faces three exact
   obstructions:
   - *Irrational avoiding shifts* $\alpha = \{(\xi - \pi)/16\}$ ($\xi \in 3 + K_{16,\{1,3\}}$)
     share the exact same **forcing Sylow tower** $(A^{(p)}(n))_p$ and
     **zero-initialized rational Sylow partial-sum tower** $(y_{n+1}^{(p)})_p$,
     differing only by the Archimedean seed twist
     $y_{n+1}^{(\alpha)} = \{16^{n+1}\alpha + \sum_p y_{n+1}^{(p)}\}$ (note
     $y_{n+1}^{(\alpha)} \notin \mathbb{Q}/\mathbb{Z}$ itself has no torsion
     Sylow decomposition), yet remain in $[0.06665, 0.19951]$ (avoiding
     $[0.25, 1)$) and survive Weyl differencing
     ($|W_1(\Delta_h y^{(\alpha)})| = 0.8148, 0.8118, 0.9022$ for $h = 1, 2, 3$).
   - *Rational altered seeds* $\alpha = r/s$ ($s = 3, 5, 15$; testing
     invariance of the adelic/Sylow diagnostics rather than providing avoiding
     countermodels, since $\pi + 16 r/s$ remains irrational and conjecturally
     disjunctive) preserve the global product formula, preserve
     $\log v_{n+1}$ up to $\le \log s$, and match $(y_{n+1}^{(p)})$ at all
     $p \nmid s$.
   - *Wall-C avoiding models:* $4 C(n)$ shares the **exact same** top-octave
     $1 \bmod 4$ Sylow components $y_{n+1}^{(4C, p)} = y_{n+1}^{(A, p)} = \{4\cdot 16^n/p\}$
     with $A(n)$ ($3{,}507/3{,}507$ pairs verified), exhibits identical
     Rayleigh-independent pairwise small-prime correlations over $45$ pairs at
     $N = 2000$ ($4 C$: RMS $= 0.0237$ vs. $A$: RMS $= 0.0225$, Rayleigh
     $1/\sqrt{N} = 0.0224$), and uniform smooth/rough shells—yet is **100%
     anti-phase-locked** ($|C(1,1)| = 1.0000$). Separately, the non-telescoping
     completely monotone avoiding model $F(n)$ has top-octave $1 \bmod 4$
     components given by the fixed rational rescaling
     $y_{n+1}^{(F, p)} = \{15 \cdot 2^{-1} \cdot 16^n / p\}$ (for
     $p \in (4n+7, 8n+5], p > 7$, since $S_n^{(F)} = 16^{n+1}\frac{2}{21} - \frac{1}{2}t_{n+1} + \frac{1}{2}C(n+1) + \frac{15}{8}S_n^{(4C)}$),
     with uniform smooth/rough shells strongly phase-locked onto the $3$-cycle
     $\{\frac{11}{21}, \frac{8}{21}, \frac{2}{21}\}$ ($|C(1,1)| \to \sqrt{2}/3 \approx 0.4714$).
   - The **sole** remaining structural difference separating $A(n)$ from the
     exponential-height Wall-C avoiding models $4 C(n)$ and $F(n)$ is
     irrationality of $\sum c_n 16^{-n}$ ($\pi$ vs. $0$ and $32/21$), i.e.,
     Bailey–Crandall Hypothesis A itself.

---

## 2. Track 9B: Final Wall-C Sweep and Wave-2 Priority 3 Lean 4 Blueprint

### 2.1 Final Wall-C literature & structural closure (2020–2026)

A 2020–2026 literature sweep across Bailey–Crandall / BBP generalizations
(Zudilin 2024), Mahler / fractal Fourier decay (Adamczewski–Faverjon, *Ann. of
Math.* 204 (2026), 455–533; Baker–Banaji, *Math. Ann.* 392 (2025), 209–261),
Padé–Hermite / holonomy (Zeilberger–Zudilin 2020; Calegari–Dimitrov–Tang
2024–2026), and sequential/quenched transfer operators (Conze–Raugi 2007;
Aimino–Nicol–Vaienti 2015; Haydn–Nicol–Török–Vaienti 2017) confirms **zero
published traction on Bailey–Crandall Hypothesis A** for any dense rational
forcing $c_n = P(n)/Q(n)$. Every remaining algebraic/analytic paradigm on
$c_n = A(n)$—Picard–Fuchs/period integrals, Padé–Hermite/Apéry/holonomy,
spectral transfer operators $\mathcal{L}_n$ on the Dirac point mass $\delta_0$
(invisible to $L^1$/BV/Sobolev spectral gaps while avoiding seeds $y_0^{(\alpha)}$
are dense near $0$), and carry-sum identities—stalls at the exact coupled
barrier of the **single deterministic seed $y_0 = 0$** plus **supercritical
denominator growth $\rho_{\mathrm{BBP}} = 6/\log 16 \approx 2.164 > 1$**.

### 2.2 Wave-2 Pivot Triggered: Ranked Lean 4 + Mathlib (`v4.37.0-rc1`) Formalization Blueprint

Per the Wave-2 stop/pivot rule (`m4-rational-orbit-rigidity.md §3.2`), Cycle 9
cleanly triggers the pivot to **Wave-2 Priority 3**: standalone Lean 4 +
Mathlib (`v4.37.0-rc1`) formalization of our newly proved, 100% elementary,
zero-external-axiom theorems from Cycles 1–9, strictly separated from
`PiDisjunctivity.Conjectures` (keeping `PiHexadecimalDisjunctivity` honestly
open at `0%`).

Read-only inspection of `.lake/packages/mathlib` confirms that the core
prerequisites are **already present in Mathlib `v4.37.0-rc1`**:
- `Nat.multiplicity_pow_sub_pow` & `Nat.multiplicity_pow_two_sub_one` (Lifting
  the Exponent),
- `span_fourier_closure_eq_top` (density of Fourier monomials on $\mathrm{AddCircle}\,1$,
  yielding Weyl's criterion directly without Erdős–Turán),
- `Nat.card_divisors` & `card_divisors_mul`, `padicValRat`,
- `Polynomial.Chebyshev.T` & `abs_eval_T_real_le_one`,
- `fwdDiff`, `fwdDiff_iter_eq_sum_shift`, `shift_eq_sum_fwdDiff_iter`, and
  `Polynomial.fwdDiff_iter_eq_zero_of_degree_lt`.

**Two-Phase Formalization Execution Plan (Zero External Axioms, Zero `sorry`, Adam Feuer MIT module headers):**
1. **Phase A (Immediate Fast Win, ~550 LOC across 4 files):**
   - `PiDisjunctivity/Moments/HausdorffChebyshev.lean` (~115 LOC — Cycle 8
     **Theorem 2.1**: Chebyshev–Hausdorff width $U_m - L_m \le 4^{1-m} c_0$,
     $\rho < 2$ finite-prefix determinacy, and finiteness of $\mathcal{M}(C,D,c_0)$);
   - `PiDisjunctivity/Moments/HausdorffLeibnizCollapse.lean` (~140 LOC — Cycle 8
     **Theorem 2.2**: 10-line elementary discrete Leibniz collapse
     $Q(n) c_n \in \mathbb{Z} \implies Q(n) c_n = P(n)$ for Hausdorff moments);
   - `PiDisjunctivity/BBP/AlteredSeedCountermodel.lean` (~200 LOC — Cycle 3
     **Theorem 4.2**: exact-forcing altered-seed avoiding countermodel
     $y_{n+1}^{(\alpha)} \in (1/18, 14/15)$ directly against `PiDisjunctivity.bbpCoeff`);
   - `PiDisjunctivity/BBP/FiveAdicNonCancellation.lean` (~95 LOC — Cycle 9
     **Theorem 1.1**: unconditional all-$n$ $p=5$ non-cancellation and
     $\pm 1 \pmod 5$ leading residue directly on `PiDisjunctivity.bbpPartialSumRat`).
2. **Phase B (Flagship Publishable Formalization, ~1,150–1,380 LOC across 7 files under `PiDisjunctivity/Stoneham/`):**
   - Piloted first via `Normality.lean` (validating the Weyl-criterion bridge
     from `span_fourier_closure_eq_top` to `IsDisjunctive` and its elaboration
     cost before committing to all 7 files), followed by `DivisorBound.lean`,
     `WeylDifferencing.lean` (exact-rational Vaughan Lemma 2.4),
     `SimultaneousLTE.lean`, `MultiPrimeExpSum.lean` (Cycle 5 **Theorem A**),
     `SmoothBBPNormal.lean` (Cycle 5 **Theorem B(1)**), and
     `MultiStonehamNormal.lean` (Cycle 5 **Theorem B(2)**).
3. *(Deferred behind Phase A+B:* Cycle 7 Theorem 1.1 cancelling-dipole
   countermodel and Cycle 8 Theorem 1.1 $C^r(\mathbb{Z}_2)$ isometry
   countermodel—whose $\mu(\theta) = 2$ and transcendence claims depend on
   Mahler 1929 / Bugeaud 2011 outside Mathlib—and Cycle 6 Prop. 1.1 $H(16)$
   identity, blocked by absent `padicLog`/`padicArctan` and the $p$-adic
   Analytic Subgroup Theorem in Mathlib `v4.37.0-rc1`.)

**Decision:** Close Wave-2 Priority 2 (Wall C obstruction & literature audit)
and execute **Wave-2 Priority 3 (Phase A followed by Phase B)** in Lean 4 +
Mathlib while keeping `V` and `PiHexadecimalDisjunctivity` honestly open.
