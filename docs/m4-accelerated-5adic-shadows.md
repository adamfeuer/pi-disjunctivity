# Accelerated 5-adic BBP shadows, unconditional `1 / 5^k` grids, and `r = 3` 4-Gate collision diagnostics

**Date:** 2026-12-25 (Research cycle 4 — Priority 1 execution & Priority 2 discriminating pilot)
**Status:** Standalone Lean module [AcceleratedFiveAdicShadow.lean](../PiDisjunctivity/BBP/AcceleratedFiveAdicShadow.lean) kernel-checked (`7` `@[expose]` definitions and `20` unconditional public theorems) and audited in [Test.lean](../Test.lean) (`20` full-type checks, direct concrete theorem applications across `k = 0, 2`, `r = 1`, `L = 0, 4`, and wrapped `circleThickenedIco` grid counts, plus `20` `#print axioms` guards = `343` repo-wide, all within `[propext, Classical.choice, Quot.sound]`); exact rational arithmetic checks verified in `/tmp/pi-m4-cycle4-5adic-20261225/checker_v2.py` (SHA-256 `2508bbc25f8b017e29145a1d27b976b84b798a5cc29fdfe4d7830942336468c3`, embedded verbatim in §6).
**Impact on `V` / `PiHexadecimalDisjunctivity`:** **`V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain open.** Cycle 4 discharges the first three outcomes of the Cycle 3 Strategy Review Priority 1 contract in Lean 4 and exact rational arithmetic — contiguous linear-window exponential initialized shadowing, unconditional $1 / 5^k$ complete-period prime-power grids at $N = (5^{2r} - 1)/8$ (with **no** Euler-cover congruence on $r$), boundary-thickened circle-arc grid bounds paired with the telescoping negative control $A_*(n) = \frac{16}{8n+1} - \frac{1}{8n+9}$, and the Cauchy–Schwarz occupied-cell lower bound — while isolating the fourth outcome (excluding the actual initialized BBP numerator $P_N$ from persistent near-quadratic modular collisions $E_N(H)$) as the sharpest surviving mathematical obligation, validated across all four countermodel gates at the first discriminating anchor $r = 3$ ($N = 1953, k = 976, L = 390, H = 256$).

---

## 1. Contiguous linear-window exponential initialized shadowing (Lean Part 2)

All declarations below live in namespace `PiDisjunctivity` inside [AcceleratedFiveAdicShadow.lean](../PiDisjunctivity/BBP/AcceleratedFiveAdicShadow.lean) and are exported by [PiDisjunctivity.lean](../PiDisjunctivity.lean).

For $N, k \in \mathbb{N}$, define the exact rational order-$k$ backward difference (`bbpBackwardDiffRat`) and normalized backward-difference BBP shadow (`bbpAccelShadowRat`):
$$\nabla^k S_N := \sum_{j=0}^k (-1)^j \binom{k}{j}\,\mathrm{bbpPartialSumRat}(N - j) \in \mathbb{Q}, \qquad R_{N,k} := \left(\frac{16}{15}\right)^k \nabla^k S_N \in \mathbb{Q}.$$

1. **Exact Borel–Laplace tail integral (`bbpTail_eq_integral`) and signed shadow remainder (`bbpAccelShadow_error_eq_integral`):**
   For every $m \in \mathbb{N}$,
   $$\mathrm{bbpTail}\,m = \int_0^1 \frac{x^{8m+8}(4 - 2x^3 - x^4 - x^5)}{16 - x^8}\,dx.$$
   Using $\sum_{j=0}^k (-1)^j \binom{k}{j} 16^{N-j} = 16^{N-k} \cdot 15^k$ and $\sum_{j=0}^k (-1)^j \binom{k}{j} x^{8(N-j)+8} = (-1)^k x^{8(N-k)+8}(1 - x^8)^k$, for every $k \le N$:
   $$16^N \pi - R_{N,k} = \left(\frac{16}{15}\right)^k (-1)^k \int_0^1 \frac{x^{8(N-k)+8}(1 - x^8)^k (4 - 2x^3 - x^4 - x^5)}{16 - x^8}\,dx.$$
2. **Exponential shadow bounds (`abs_pow_mul_pi_sub_bbpAccelShadow_le`, `abs_shifted_pi_sub_bbpAccelShadow_le`) and positivity (`bbpAccelShadowRat_pos`):**
   Whenever $2 k \le N + 1$ (which holds for $k = \lfloor N/2 \rfloor$ at every $N \in \mathbb{N}$), $(x^8)^{N-k+1}(1 - x^8)^k \le (x^8(1 - x^8))^k \le 4^{-k}$ and $0 \le \frac{4 - 2x^3 - x^4 - x^5}{16 - x^8} \le \frac{4}{15}$ on $[0, 1]$ yield:
   $$\left|16^N \pi - R_{N,k}\right| \le b_{N,k} := \left(\frac{4}{15}\right)^{k+1}, \qquad \left|16^{N+t} \pi - 16^t R_{N,k}\right| \le 16^t \left(\frac{4}{15}\right)^{k+1} \quad (\forall t \in \mathbb{N}),$$
   and $R_{N,k} > 0$. Along the contiguous linear window $0 \le t \le L := \lfloor N/5 \rfloor$ at $k = \lfloor N/2 \rfloor$, $16^t b_{N,k} \le 16^L (4/15)^{k+1} = O\bigl((262144/759375)^{N/10}\bigr) = e^{-\Omega(N)}$, eliminating any separate intermediate-block error $B_{N,t} \pmod 1$.

---

## 2. Unconditional `5^(2r + k)` denominator factorization and `1 / 5^k` complete-period grid (Lean Parts 1 & 3)

1. **Generic 5-adic complete-period grid (`PrimeGrid5.rationalGrid5`, `PrimeGrid5.rational_period_grid5_discrepancy`):**
   Because $16 - 1 = 15$ already has $v_5(16 - 1) = 1$ (unlike $p = 17$, which required even exponents via $16^2 - 1 = 255$), Lifting-the-Exponent gives $v_5(16^T - 1) = 1 + v_5(T)$ for every $T \ge 1$. For any $M$ with $\gcd(M, 10) = 1$, $r_{\mathrm{grid}} \ge 1$, $d \ge 0$, and $(p - 1).\mathrm{factorization}\,5 \le r_{\mathrm{grid}} - 1$ for every prime $p \mid M$, every numerator $a$ coprime to $q = 5^{d + r_{\mathrm{grid}}} M$ reaches every $1/5^d$ circle translate $\operatorname{fract}(a/q + j/5^d)$ along its base-$16$ orbit and satisfies normalized half-open interval discrepancy $< 1/5^d$ over one complete period $\operatorname{ord}_q(16)$.
2. **Exact 5-adic BBP shadow valuation and Euler-cover-free `1 / 5^k` grid (`bbpAnchor5_eq`, `bbpAccelShadowRat_den_dvd`, `bbpAccelShadowRat_den_odd`, `bbpAccelShadowRat_val5`, `bbpAccelShadowRat_den_decomposition5`, `bbpAccelShadow_grid_in_period`, `bbpAccelShadow_period_discrepancy`):**
   - At $N = (5^{2r} - 1)/8$ ($r \ge 1$), `bbpAnchor5_eq` gives $8N + 1 = 5^{2r}$, so `fiveExp N = 2r` while `fiveExp m < 2r` for all $m < N$. Reusing `bbpPartialSumRat_padicValRat_five` ([FiveAdicNonCancellation.lean](../PiDisjunctivity/BBP/FiveAdicNonCancellation.lean)), $\nabla^k S_N$ has unique minimal 5-adic valuation $-2r$ at its $j = 0$ term $S_N$, and multiplying by $(16/15)^k$ yields $\mathrm{padicValRat}\,5\,(R_{N,k}) = -(2r + k)$ for every $0 \le k \le N$.
   - Because every $(S_m).\mathrm{den}$ is odd (`bbpPartialSumRat_den_odd`) and $15^k$ is odd, $\operatorname{den}(R_{N,k})$ is odd (`bbpAccelShadowRat_den_odd`) and factors as
     $$Q_{N,k} := \operatorname{den}(R_{N,k}) = 5^{2r + k} D_{N,k}, \qquad \gcd(D_{N,k}, 10) = 1.$$
   - Every prime $p \mid D_{N,k}$ satisfies $p \le 8N + 5 = 5^{2r} + 4$ and $p \neq 2$; thus $5^{2r} \nmid (p - 1)$ (as $2 \mid (p - 1)$ would force $p - 1 \ge 2 \cdot 5^{2r} > 5^{2r} + 4$), proving $(p - 1).\mathrm{factorization}\,5 \le 2r - 1$ for **every** $r \ge 1$ with **zero Euler-cover congruence hypothesis on $r$**.
   - Instantiating `PrimeGrid5` with $(M, r_{\mathrm{grid}}, d) = (D_{N,k}, 2r, k)$ proves unconditionally for every $r \ge 1$ and $2k \le N + 1$ that every translate $\operatorname{fract}(R_{N,k} + j / 5^k)$ occurs at some $t < \operatorname{ord}_{Q_{N,k}}(16)$ (`bbpAccelShadow_grid_in_period`) and that complete-period `Ico` discrepancy is strictly $< 1 / 5^k$ (`bbpAccelShadow_period_discrepancy`). (At paper level, the full conditional 5-adic subgroup inside $\langle 16 \rangle \bmod Q_{N,k}$ has exact cardinality $G_{N,k} = 5^{\max(0, 2r + k - 1 - v_5(\operatorname{ord}_{D_{N,k}}(16)))} \ge 5^k$, verified separately for both BBP $A$ and control $A_*$ at $r = 1 \implies G_{3,1} = G_{3,1}^* = 5^1$ and $r = 2 \implies G_{78,39} = G_{78,39}^* = 5^{40} \ge 5^{39}$ in `checker_v2.py`.)

---

## 3. Telescoping negative control `A_*(n)` and boundary-thickened circle-arc counts (Lean Parts 4 & 6)

1. **Telescoping rational control (`teleStarPartialSumRat_eq`, `teleStarShadowRat_val5`, `teleStarShadow_lt_pow_of_even`) and shared complete-period `1 / 5^k` grid:**
   - For $A_*(j) = \frac{16}{8j+1} - \frac{1}{8j+9}$, `teleStarPartialSumRat_eq` proves $S_n^* = 16^{n+1} - \frac{1}{8n+9}$. At $N = (5^{2r} - 1)/8$ ($r \ge 1$), $5^{2r} \bmod 80 \in \{25, 65\}$ forces $k = \lfloor N/2 \rfloor \equiv 1 \text{ or } 4 \pmod 5$ ($\neg(5 \mid k)$) and $k \ge 1$, so the $j = 1$ term $-k S_{N-1}^*$ of $\nabla^k S_N^*$ contributes the unique pole $8(N - 1) + 9 = 5^{2r}$ without 5-adic cancellation, giving
     $$\mathrm{padicValRat}\,5\,(R_{N, \lfloor N/2 \rfloor}^*) = -(2r + \lfloor N/2 \rfloor)$$
     (`teleStarShadowRat_val5`) — identical to actual BBP $R_{N, \lfloor N/2 \rfloor}$ despite $S_n^*$ shadowing an integer orbit.
   - *Shared unconditional $G_{N,k}^* \ge 5^k$ grid (paper argument):* Writing $\operatorname{den}(R_{N,k}^*) = 5^{2r + k} D_{N,k}^*$ ($k = \lfloor N/2 \rfloor$), every prime $p \mid D_{N,k}^*$ divides either $15$ ($p = 3$) or $8(N - j) + 9 \le 8N + 9 = 5^{2r} + 8$ (odd, $p \neq 5$). Because $(2 \cdot 5^{2r} + 1) - (5^{2r} + 8) = 5^{2r} - 7 \ge 18 > 0$ for every $r \ge 1$, parity of $p - 1$ again excludes $5^{2r} \mid (p - 1)$, giving $v_5(\operatorname{ord}_{D_{N,k}^*}(16)) \le 2r - 1$ and unconditional complete-period 5-adic grid cardinality $G_{N,k}^* \ge 5^k$ on $A_*(n)$ as well (`G_{3,1}^* = 5^1, G_{78,39}^* = 5^{40}` verified separately in `checker_v2.py`). Thus complete-period $1 / 5^k$ grid size alone cannot separate $A(n)$ from $A_*(n)$, directly substantiating the suspension of further grid-size amplification.
   - *Even-order strict inequality vs. leading hexadecimal digit `F`:* For every even $k \le N$, `teleStarShadow_lt_pow_of_even` kernel-checks $R_{N,k}^* < 16^{N+1}$. That strict upper bound alone does not force leading hexadecimal digit `F` at $k = 0$ (indeed at $N = k = 0$, $R_{0,0}^* = 16 - 1/9$ has $\lfloor 16 \operatorname{fract}(R_{0,0}^*) \rfloor = 14$, digit `E`, verified in `checker_v2.py`). At paper level, however, the integral identity $16^{N+1} - R_{N,k}^* = (16/15)^k \int_0^1 x^{8(N-k)+8}(1 - x^8)^k\,dx$ for even $k \le N$ implies that whenever $2k \le N$ (which holds for $k = \lfloor N/2 \rfloor$ at every $N$) and $k \ge 1$ is even ($k \ge 2$), $x^{8(N - 2k + 1)} \bigl(x^8(1 - x^8)\bigr)^k \le x^8 \cdot 4^{-k}$ on $[0, 1]$ yields
     $$0 < 16^{N+1} - R_{N,k}^* \le \frac{1}{9}\left(\frac{4}{15}\right)^k < \frac{1}{16},$$
     forcing $\operatorname{fract}(R_{N,k}^*) \in (15/16, 1)$ (leading hex digit `F = 15`, verified directly at the actual $r = 3$ anchor $N = 1953, k = 976$ in `checker_v2.py`) whereas the shadowed integer orbit has leading digit `0`.
2. **Kernel-checked `b`-thickened circle-arc transfer and grid bound (`fract_mem_circleThickenedIco_of_abs_sub_le`, `shiftedGrid_circleThickenedIco_count_lt`) & paper-level exceptional-set corollary:**
   - Defining `circleThickenedIco u v b y := ∃ k : ℤ, u - b ≤ y + k ∧ y + k < v + b`, `fract_mem_circleThickenedIco_of_abs_sub_le` proves that $\operatorname{fract} x \in [u, v)$ and $|x - y| \le b$ imply `circleThickenedIco u v b (fract y)` (witnessed by $k = \lfloor y \rfloor - \lfloor x \rfloor$).
   - When $u \le v$, $b \ge 0$, and $(v - u) + 2b \le 1$, circle-translation invariance identifies the `m`-point shifted grid count in `circleThickenedIco u v b` (including wrap-around across $0/1$) with `shiftedGridIcoCount m (x - (u - b)) 0 ((v - u) + 2b)`, so `shiftedGrid_circleThickenedIco_count_lt` proves it is strictly less than $m((v - u) + 2b) + 1$.
   - *Paper-level word-avoidance proportion corollary:* Summing this $< G_N (16^{-L} + 2 b_N) + 1$ bound over the at most $16^L (1 - 16^{-w})^{\lfloor L/w \rfloor}$ length-$L$ cylinders ($L = \lfloor N/5 \rfloor$, $b_N = (4/15)^{k+1}$, $k = \lfloor N/2 \rfloor$, $G_N \ge 5^k$) avoiding a fixed word of length $w \ge 1$ bounds the proportion of $G_N$-grid starts compatible with real-orbit avoidance by
     $$\left(1 + 2 \cdot 16^L b_N + \frac{16^L}{G_N}\right)(1 - 16^{-w})^{\lfloor L/w \rfloor} \le e^{-c_w N}$$
     for some $c_w > 0$ and all sufficiently large $r$ (at $r = 3, w = 1$, `checker_v2.py` verifies this upper bound is $< 2 \times 10^{-11}$).

---

## 4. Cauchy–Schwarz collision interface (Lean Part 5) & discriminating `r = 3` 4-Gate diagnostic

1. **Kernel-checked Cauchy–Schwarz cell-occupation bridge (`sq_le_card_image_mul_add_two_mul_strictCollisionCount`):**
   For any map $f : \mathrm{Fin}\,L \to \alpha$ (`[DecidableEq α]`) with `strictCollisionCount L f = #{(i, j) : i < j ∧ f i = f j}`, fiber decomposition $\sum_{c \in \mathrm{image}\,f} m_c = L$ and $\sum_{c \in \mathrm{image}\,f} m_c^2 = L + 2 \cdot \mathrm{strictCollisionCount}\,L\,f$ combined with `sq_sum_le_card_mul_sum_sq` prove:
   $$L^2 \le (\mathrm{Finset.univ.image}\,f).\mathrm{card} \cdot \bigl(L + 2 \cdot \mathrm{strictCollisionCount}\,L\,f\bigr).$$
   Since two points in the same $1/H$-cell $[m/H, (m+1)/H)$ satisfy $\|x_j - x_i\| \le 1/H$, every $H$-cell collision is counted inside the near-collision functional
   $$E_N(H) := \sum_{h=1}^{L-1} \#\left\{0 \le i < L - h : \left\|\frac{16^i(16^h - 1) P_N}{Q_N}\right\| \le \frac{1}{H}\right\} \qquad \left(\frac{P_N}{Q_N} = R_{N, \lfloor N/2 \rfloor}\right).$$
2. **Exact `r = 3` (`N = 1953, k = 976, L = 390, H = 256`) 4-Gate discriminating diagnostic (`checker_v2.py`):**
   At $r = 3$, there are $\binom{390}{2} = 75{,}855$ ordered pairs $0 \le i < j < 390$, with uniform random near-collision expectation $\frac{2}{256}\binom{390}{2} = \frac{75855}{128} \approx 592.62$. In `checker_v2.py`, two separate exact rational margin checks run on $R_{1953,976}^{(A)}$ with $\varepsilon_{\max} := 16^{390} (4/15)^{977} < 16^{-75}$: (a) $\operatorname{dist}(256 \cdot 16^t R_{1953,976}^{(A)}, \mathbb{Z}) > 256\,\varepsilon_{\max}$ across all $0 \le t < 390$ (certifying all $390/390$ two-hex-digit cells of $\pi$ on $[1953, 2343)$), and (b) $\bigl|\|16^j R_{1953,976}^{(A)} - 16^i R_{1953,976}^{(A)}\| - \frac{1}{256}\bigr| > 2\,\varepsilon_{\max}$ across all $75{,}855$ pairs $0 \le i < j < 390$ (independently certifying that the true $\pi$ orbit on $[1953, 2343)$ also has exact near-collision count $E_\pi(256) = E_{1953}(256) = 608$):

   | Series / Gate | $v_5(Q_{1953})$ | Shadow / orbit basis on $[1953, 2343)$ | $E(256)$ (vs. `592.6` uniform) | Occupied $256$-cells | Max single-lag collisions |
   | --- | --- | --- | --- | --- | --- |
   | **Actual BBP $A(n)$ ($\pi$)** | `982` | $R_{1953,976}^{(A)}$ (`390/390` $\pi$ cells & `75,855`-pair $E_\pi(256) = 608$ certified) | **`608`** (`1.026×` uniform) | **`190 / 256`** (CS lower bound `94.7`) | `8` (`h = 33`) |
   | **Telescoping control $A_*(n)$** | `982` | $R_{1953,976}^*$ (digit-`F` boundary shadow of integer orbit) | `75,855` (`100%` of pairs) | `1 / 256` | `389` (`h = 1`) |
   | **Gate 1: Null BBP `4 C(n)`** | `982` | $R_{1953,976}^{(4C)}$ (rational sum `0`) | `75,855` (`100%` of pairs) | `1 / 256` | `389` (`h = 1`) |
   | **Gate 2: Wall-C `F(n)`** | `982` | $R_{1953,976}^{(F)}$ (period-`3` rational sum `32/21`; collides iff `3 ∣ h`) | `25,155` (`100%` of `3 ∣ h` pairs) | `3 / 256` | `387` (`h = 3`) |
   | **Gate 3: Thue–Morse $\tau_{\mathrm{TM}}$** | n/a | Exact 30-hex-digit sliding enclosure on $[1953, 2343)$ (error $\le 16^{-30}$) | `20,930` | `4 / 256` (`{0, 15, 240, 255}`) | `231` (`h = 24`) |
   | **Gate 4: Decaying dipole $D(n)$** | n/a | True orbit on $[1953, 2343)$ (error $< 2 \cdot 16^{-897}$); naive $R_{1953,976}^{(D)}$ fails at $t = 21$ (certified true error $> 1/9 > 1/17$) | `75,060` | `3 / 256` (`{51, 52, 67}`) | `385` (`h = 1`) |

   *(Note on Gate 3 on $[1953, 2343)$:* Writing $C(n) = n - C(\lfloor n/2 \rfloor)$ for adjacent Thue–Morse bit transitions among the first $n$ pairs gives $C(2343) - C(1953) = 1562 - 1302 = 260$, yielding cell multiplicities $(65, 130, 130, 65)$ across `{0x00, 0x0F, 0xF0, 0xFF}` and exact total $2\binom{65}{2} + 2\binom{130}{2} = 20{,}930$ because `000` and `FFF` are absent; while all dyadic lags together contribute only $O(L \log L)$ pairs, total collisions across all lags are quadratic.)

---

## 5. Exact downstream mathematical obligation for Cycles 5+

With Priority 1's simultaneous exponential-shadow, unconditional $1/5^k$ complete-period grid, boundary-thickened circle-arc bound, telescoping negative control $A_*(n)$ (sharing $G_{N,k}^* \ge 5^k$), and Cauchy–Schwarz collision interface established and kernel-checked, the central open step toward `V` is Priority 2's initialized numerator dispersion problem:

- **Target sufficiency criterion (`V` — paper reduction):** Prove arbitrarily-small-exponent cofinal collision control along a sequence of accelerated anchors $R_{N_r, k_r} = P_{N_r} / Q_{N_r}$ ($k_r = \lfloor N_r / 2 \rfloor$, $L_r = \lfloor N_r / 5 \rfloor$, $m_r = \lfloor \log_{16} L_r \rfloor$, $H_r = 16^{m_r}$):
  $$\forall \varepsilon > 0,\ \forall r_0 \in \mathbb{N},\ \exists r \ge r_0,\qquad E_{N_r}(H_r) \le L_r^{1 + \varepsilon}.$$
  *Why the $\forall \varepsilon > 0$ quantifier is required:* If `V` failed, some nonempty open interval $(a, b) \subset [0, 1]$ would be avoided for all $n \ge N_0$; choosing a fixed length-$w$ hexadecimal cylinder $[c/16^w, (c+1)/16^w)$ strictly inside $(a + \eta, b - \eta)$ ($\eta > 0$), exponential shadow accuracy $16^{L_r + m_r} b_{N_r} < \eta$ (for large $r$) forces every occupied $H_r$-cell among $0 \le t < L_r$ to avoid that length-$w$ word at every internal offset $0 \le s \le m_r - w$. The number of occupied $H_r$-cells is then at most $16^{m_r \bmod w}(16^w - 1)^{\lfloor m_r / w \rfloor} = O_w(H_r^{1 - \delta_w})$ with $\delta_w = -\frac{1}{w}\log_{16}(1 - 16^{-w}) > 0$, contradicting the Cauchy–Schwarz lower bound $\frac{L_r^2}{L_r + 2 E_{N_r}(H_r)} \gg H_r^{1 - \varepsilon}$ once $\varepsilon < \delta_w$. (By contrast, a fixed power saving $E_{N_r}(H_r) \le L_r^{2 - \kappa}$ for a single $\kappa \in (0, 1)$ does not by itself establish `V`, because $\delta_w \to 0$ as $w \to \infty$, though it remains a valuable intermediate milestone eliminating $O(1)$-cell countermodels.)
- **First intermediate milestone & top-octave pole-survival obligation (Cycle 5 target):** In the explicit linear-form representation
  $$\nabla^k S_N = \sum_{m=0}^N F_{N - m} A(m), \qquad F_t := \sum_{j=0}^{\min(k, t)} (-1)^j \binom{k}{j} 16^{t - j} = [x^t]\frac{(1 - x)^k}{1 - 16x},$$
  every top-octave prime $p \in (4N + 3, 8N + 5]$ with $p \equiv 1, 5 \pmod 8$ ($p \ge 17$ for $r \ge 1$, so $p \nmid 30$) satisfies $2p \ge 8N + 10 > 8N + 5$ and cannot divide the even denominators $8m + 4 = 4(2m + 1)$ ($2m + 1 < p$) or $8m + 6 = 2(4m + 3)$ ($4m + 3 < p$), so $p = 8 m_p + r_p$ ($r_p \in \{1, 5\}$, $m_p = \lfloor p/8 \rfloor$) occurs at the unique summand $A(m_p)$ with numerator $\in \{4, -1\}$ coprime to $p$. Consequently,
  $$p \mid \operatorname{den}(R_{N,k}) \iff p \nmid F_{N - m_p}$$
  (note that $p \nmid \binom{k}{N - m_p}$ does **not** suffice: at $N = 78, k = 16, p = 617 = 8 \cdot 77 + 1$, $F_1 = 16 - k = 0$ cancels $617$ completely despite $617 \nmid \binom{16}{1}$). At the half-order 5-adic anchors $k = \lfloor N/2 \rfloor$, `checker_v2.py` verifies `24/24` (`100%`) eligible top-octave primes survive at $r = 2$ ($N = 78, k = 39$) and `414/414` (`100%`) survive at $r = 3$ ($N = 1953, k = 976$). Proving cofinal positive-density survival $p \nmid F_{N - m_p}$ and determining whether surviving top-octave poles force multi-lag non-collapse / lower bounds on $\|16^i(16^h - 1) P_N / Q_N\|$ (tested immediately against $A_*(n)$ and $(D, D - 4C)$) are open Cycle 5 subproblems.

---

## 6. Reproducible exact arithmetic checker and receipt

Frozen Python 3 script `/tmp/pi-m4-cycle4-5adic-20261225/checker_v2.py` (SHA-256 `2508bbc25f8b017e29145a1d27b976b84b798a5cc29fdfe4d7830942336468c3`) and output receipt `/tmp/pi-m4-cycle4-5adic-20261225/receipt_v2.txt` (SHA-256 `6b5f97924e909b8ebf73b853ada7059d96bbb71ea0748d17a9f45347fbef5ed3`, exit `0`):

```text
PASS: r=1,2,3 5-adic shadows v_5 in (3,43,982), G_A={1: 1, 2: 40}, G_star={1: 1, 2: 40}; r=2 (t=0..15) & r=3 (t=0,390, 490-term BBP tail) bounds, 390/390 pi 256-cell & 75855-pair E_pi=608 match; N=k=0 digit-E=14 vs r=3 even-k=976 digit-F=15 & w=1 bound < 2e-11; r=3 (L=390,H=256) 4-Gate (E,cells,max_lag): A=(608,190,(8, 33)), A_*=(75855,1,(389, 1)), 4C=(75855,1,(389, 1)), F=(25155,3,(387, 3), iff 3|h), TM=(20930,4,(231, 24)), D_true=(75060,3,(385, 1)) (naive R_D t=21 true err > 1/9); top-octave F_{N-m_p}!=0 mod p survival r=2,3: {2: (24, 24), 3: (414, 414)}.
```

For durable reproducibility independent of `/tmp`, the exact source of `checker_v2.py` is preserved below:

```python
#!/usr/bin/env python3
"""Exact rational verification for Research Cycle 4 (v2 — incorporating review items D1/Q2, D3, D4, D6, I3, I4):
Accelerated 5-adic backward-difference BBP shadow R_{N,k} = (16/15)^k nabla^k S_N at
N = (5^(2r) - 1) / 8, k = floor(N / 2) across r in {1, 2, 3}.

All arithmetic uses exact Python integers and fractions.Fraction (zero floating-point assertions).

Verifies the Cycle 4 Priority 1 outcomes, the discriminating r = 3 4-Gate collision pilot,
and the Q2 modular top-octave F_{N - m_p} survival check at r in {2, 3}:
1. Exponential initialized linear-window shadowing:
   - Exact rational tail enclosures verify |16^(N+t) * pi - 16^t * R_{N,k}| <= 16^t * (4/15)^(k+1)
     across 0 <= t <= 15 at r = 2 (N = 78, k = 39) and at t in {0, 390} at r = 3 (N = 1953, k = 976,
     using 490 exact BBP tail terms via binary splitting, error < 16^-490).
   - At r = 3 (L = 390, H = 256), verifies dist(256 * 16^t * R_{1953,976}, Z) > 256 * 16^390 * (4/15)^977
     for ALL 0 <= t < 390 (certifying all 390 2-hex-digit cells of Real.pi on [1953, 2343)) AND
     verifies |dist_circle(16^(i+h)*R, 16^i*R) - 1/256| > 2 * 16^390 * (4/15)^977 across all 75,855
     pairs 0 <= i < i + h < 390 (separately certifying that the true Real.pi orbit on [1953, 2343)
     also has exact near-collision count E(256) = 608).
2. Exact 5^(2r + k) * D_N denominator factorization and unconditional G_N >= 5^k grids on A and A_*:
   - Verifies v_5(den(R_{N,k})) == 2r + k (3, 43, 982) and gcd(D_N, 10) == 1 for r in {1, 2, 3}
     on both BBP A(n) and telescoping control A_*(n).
   - Factors D_N and D^*_N completely for r = 1 (N = 3, k = 1) and r = 2 (N = 78, k = 39),
     computing exact complete-period 5-adic grid exponents separately for BBP A and control A_*.
3. Boundary-thickened exceptional grid-start proportion & telescoping negative control A_*(n):
   - Verifies R^*_{0,0} = 16 - 1/9 has leading hex digit E (14), whereas at r = 3 (N = 1953,
     k = 976, even k >= 2 with 2k <= N) 0 < 16^1954 - R^*_{1953,976} <= (1/9)*(4/15)^976 < 1/16
     so fract(R^*_{1953,976}) has leading hex digit F (15) while shadowing an integer orbit (digit 0).
   - Verifies (1 + 2 * 16^L * b_N + 16^L / 5^k) * (15/16)^L < 2 / 10^11 for w = 1 at r = 3.
4. Discriminating r = 3 (N = 1953, k = 976, L = 390, H = 256) 4-Gate lag-collision & cell diagnostic:
   - BBP A(n):      v_5 = 982, E_1953(256) =   608, occupied = 190/256, max_lag = (8, h=33)
   - Tele A_*(n):   v_5 = 982, E_1953(256) = 75855, occupied =   1/256, max_lag = (389, h=1)
   - Gate-1 4C(n):  v_5 = 982, E_1953(256) = 75855, occupied =   1/256, max_lag = (389, h=1)
   - Gate-2 F(n):   v_5 = 982, E_1953(256) = 25155, occupied =   3/256, max_lag = (387, h=3),
                    with pair (i, i+h) colliding iff 3 | h
   - Gate-3 tau_TM: exact 30-digit window enclosure on [1953, 2343), E(256) = 20930,
                    occupied = 4/256 ([0, 15, 240, 255]), exact max single-lag collisions recorded
   - Gate-4 Dipole D(n): true orbit on [1953, 2343) has E(256) = 75060, occupied = 3/256 ([51, 52, 67]),
                    while naive R_{1953,976}^(D) diverges from the true orbit at t = 21 (n = 1974)
                    by > 1/9 + tail_D_err (certifying true-orbit distance > 1/9 > 1/17).
5. Q2 diagnostic — top-octave prime pole survival F_{N - m_p} mod p:
   - At N = 78, k = 16, p = 617 = 8*77 + 1 (t = 1), verifies F_1 = 16 - k = 0 while 617 does not
     divide comb(16, 1) (confirming F_{N - m_p} mod p != 0 is the exact survival criterion).
   - At actual half-order 5-adic anchors r = 2 (N = 78, k = 39) and r = 3 (N = 1953, k = 976),
     evaluates F_{N - m_p} mod p across ALL primes p in (4N + 3, 8N + 5] with p in {1, 5} mod 8
     and cross-checks p | den(R_{N,k}) iff F_{N - m_p} % p != 0.
"""

from fractions import Fraction
import math


def bbp_A(m: int) -> Fraction:
    return (
        Fraction(4, 8 * m + 1)
        - Fraction(2, 8 * m + 4)
        - Fraction(1, 8 * m + 5)
        - Fraction(1, 8 * m + 6)
    )


def tele_star(m: int) -> Fraction:
    return Fraction(16, 8 * m + 1) - Fraction(1, 8 * m + 9)


def null_4C(m: int) -> Fraction:
    return (
        Fraction(4, 8 * m + 1)
        - Fraction(4, 8 * m + 2)
        - Fraction(2, 8 * m + 3)
        - Fraction(4, 8 * m + 4)
        - Fraction(1, 8 * m + 5)
        - Fraction(1, 8 * m + 6)
        + Fraction(1, 2 * (8 * m + 7))
    )


def wall_F(m: int) -> Fraction:
    tc = Fraction(16, (8 * m + 1) * (8 * m + 5))
    tn = Fraction(1, (8 * m + 9) * (8 * m + 13))
    return Fraction(1, 2) * (tc - tn - null_4C(m) / 4 + null_4C(m + 1) / 4)


def dipole_D(j: int) -> Fraction:
    if j == 0:
        return Fraction(1, 5)
    k = int(math.isqrt(j // 10))
    for kk in (k - 1, k, k + 1):
        if kk >= 1:
            ak = 10 * kk * kk
            rk = kk + 1
            if j == ak or j == ak + rk:
                return Fraction(1, (16 ** rk) + 1)
    return Fraction(0, 1)


def val_p(m: int, p: int) -> int:
    v = 0
    while m % p == 0:
        m //= p
        v += 1
    return v


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def fract_rat(q: Fraction) -> Fraction:
    return q - math.floor(q)


def fast_ord_16_prime_power(p: int, cnt: int, factor_bound: int = 700) -> int:
    mod = p ** cnt
    order = (p - 1) * (p ** (cnt - 1))
    tmp = order
    primes = []
    for q in range(2, factor_bound):
        if tmp % q == 0:
            primes.append(q)
            while tmp % q == 0:
                tmp //= q
    assert tmp == 1
    for q in primes:
        while order % q == 0 and pow(16, order // q, mod) == 1:
            order //= q
    return order


def compute_F_coeffs(N: int, k: int) -> list[int]:
    comb_k = [((-1) ** j) * math.comb(k, j) for j in range(k + 1)]
    F = [0] * (N + 1)
    acc = 0
    for t in range(N + 1):
        acc = 16 * acc + (comb_k[t] if t <= k else 0)
        F[t] = acc
    return F


def compute_accel_shadow(fn, N: int, k: int) -> Fraction:
    """Compute R_{N,k} = (16/15)^k * nabla^k S_N via exact binary splitting."""
    F = compute_F_coeffs(N, k)

    def bsum(lo: int, hi: int) -> tuple[int, int]:
        if hi - lo == 1:
            q = fn(lo)
            return (F[N - lo] * q.numerator, q.denominator)
        mid = (lo + hi) // 2
        n1, d1 = bsum(lo, mid)
        n2, d2 = bsum(mid, hi)
        g = math.gcd(d1, d2)
        num = n1 * (d2 // g) + n2 * (d1 // g)
        den = (d1 // g) * d2
        g2 = math.gcd(abs(num), den)
        return (num // g2, den // g2)

    num0, den0 = bsum(0, N + 1)
    return Fraction(num0, den0) * (Fraction(16, 15) ** k)


def compute_prefix_and_tail(fn, idx: int, tail_terms: int) -> tuple[Fraction, Fraction]:
    """Compute S_idx and sum_{r=1}^{tail_terms} fn(idx + r) / 16^r via exact binary splitting."""
    def bsum_pref(lo: int, hi: int) -> tuple[int, int]:
        if hi - lo == 1:
            q = fn(lo)
            return ((16 ** (idx - lo)) * q.numerator, q.denominator)
        mid = (lo + hi) // 2
        n1, d1 = bsum_pref(lo, mid)
        n2, d2 = bsum_pref(mid, hi)
        g = math.gcd(d1, d2)
        num = n1 * (d2 // g) + n2 * (d1 // g)
        den = (d1 // g) * d2
        g2 = math.gcd(abs(num), den)
        return (num // g2, den // g2)

    def bsum_tail(lo: int, hi: int) -> tuple[int, int]:
        if hi - lo == 1:
            q = fn(idx + lo)
            return (q.numerator, (16 ** lo) * q.denominator)
        mid = (lo + hi) // 2
        n1, d1 = bsum_tail(lo, mid)
        n2, d2 = bsum_tail(mid, hi)
        g = math.gcd(d1, d2)
        num = n1 * (d2 // g) + n2 * (d1 // g)
        den = (d1 // g) * d2
        g2 = math.gcd(abs(num), den)
        return (num // g2, den // g2)

    np, dp = bsum_pref(0, idx + 1)
    nt, dt = bsum_tail(1, tail_terms + 1)
    return Fraction(np, dp), Fraction(nt, dt)


def exact_5adic_grid_exponent(den: int, N: int, r: int, k: int) -> int:
    a = 2 * r + k
    assert val_p(den, 5) == a
    D = den // (5 ** a)
    rem = D
    ord_D = 1
    for p in range(3, 8 * N + 10, 2):
        if rem % p == 0:
            cnt = 0
            while rem % p == 0:
                rem //= p
                cnt += 1
            ord_D = math.lcm(ord_D, fast_ord_16_prime_power(p, cnt))
    assert rem == 1
    e5 = val_p(ord_D, 5)
    assert e5 <= 2 * r - 1
    g_exp = max(0, a - 1 - e5)
    assert g_exp >= k
    return g_exp


def rational_collision_count(
    R: Fraction, L: int, H: int, check_mod3: bool = False
) -> tuple[int, int, tuple[int, int]]:
    P, Q = R.numerator, R.denominator
    assert Q % 2 == 1
    residues = []
    cur = P % Q
    for _ in range(L):
        residues.append(cur)
        cur = (cur * 16) % Q
    thresh = Q // H
    E_total = 0
    max_lag = (0, 0)
    for h in range(1, L):
        cnt_h = 0
        for i in range(L - h):
            diff = abs(residues[i + h] - residues[i])
            collides = diff <= thresh or (Q - diff) <= thresh
            if check_mod3:
                assert collides == (h % 3 == 0)
            if collides:
                cnt_h += 1
        E_total += cnt_h
        if cnt_h > max_lag[0]:
            max_lag = (cnt_h, h)
    occupied = len(set((r * H) // Q for r in residues))
    return E_total, occupied, max_lag


def main() -> None:
    # 1. Exact 5^(2r + k) * D_N factorization across r = 1, 2, 3 on BBP A and Tele A_*
    shadows_A = {}
    shadows_star = {}
    for r in (1, 2, 3):
        N = (5 ** (2 * r) - 1) // 8
        k = N // 2
        RA = compute_accel_shadow(bbp_A, N, k)
        RS = compute_accel_shadow(tele_star, N, k)
        shadows_A[r] = RA
        shadows_star[r] = RS
        expected_a = 2 * r + k
        assert RA > 0
        assert val_p(RA.denominator, 5) == expected_a
        assert val_p(RS.denominator, 5) == expected_a
        DA = RA.denominator // (5 ** expected_a)
        DS = RS.denominator // (5 ** expected_a)
        assert math.gcd(DA, 10) == 1 and math.gcd(DS, 10) == 1

    # D6 & I1: Exact complete-period 5-adic grid exponents computed separately for A and A_* at r=1,2
    grid_exps_A = {}
    grid_exps_star = {}
    for r in (1, 2):
        N = (5 ** (2 * r) - 1) // 8
        k = N // 2
        grid_exps_A[r] = exact_5adic_grid_exponent(shadows_A[r].denominator, N, r, k)
        grid_exps_star[r] = exact_5adic_grid_exponent(shadows_star[r].denominator, N, r, k)
    assert grid_exps_A == {1: 1, 2: 40}
    assert grid_exps_star[1] >= 1 and grid_exps_star[2] >= 39

    # 2. Rigorous rational tail enclosures for |16^(N+t)*pi - 16^t*R_{N,k}| <= 16^t * (4/15)^(k+1)
    RA_2 = shadows_A[2]
    for t in range(16):
        S_idx, tail_30 = compute_prefix_and_tail(bbp_A, 78 + t, 30)
        rem_err = Fraction(8, 15 * (16 ** 30))
        err_upper = abs((S_idx + tail_30) - (16 ** t) * RA_2) + rem_err
        assert err_upper <= (16 ** t) * (Fraction(4, 15) ** 40) < Fraction(1, 50000)

    RA_3 = shadows_A[3]
    b_1953 = Fraction(4, 15) ** 977
    for t in (0, 390):
        S_idx, tail_490 = compute_prefix_and_tail(bbp_A, 1953 + t, 490)
        rem_err = Fraction(8, 15 * (16 ** 490))
        err_upper = abs((S_idx + tail_490) - (16 ** t) * RA_3) + rem_err
        assert err_upper <= (16 ** t) * b_1953

    # I4: Separate certification of (a) 390/390 1/256-cell walls and (b) all 75,855 pair distances
    # against 1/256 by > 2 * max_window_err, certifying E_pi(256) == E_shadow(256) == 608 on [1953, 2343).
    max_window_err = (16 ** 390) * b_1953
    assert max_window_err < Fraction(1, 16 ** 75)
    P3, Q3 = RA_3.numerator, RA_3.denominator
    res_A3 = []
    cur_res = P3 % Q3
    for _ in range(390):
        res_A3.append(cur_res)
        scaled = (256 * cur_res) % Q3
        wall_num = min(scaled, Q3 - scaled)
        assert Fraction(wall_num, 256 * Q3) > max_window_err
        cur_res = (cur_res * 16) % Q3

    for i in range(390):
        for j in range(i + 1, 390):
            diff = abs(res_A3[j] - res_A3[i])
            circ_num = min(diff, Q3 - diff)
            # |circ_num / Q3 - 1 / 256| = |256 * circ_num - Q3| / (256 * Q3)
            assert Fraction(abs(256 * circ_num - Q3), 256 * Q3) > 2 * max_window_err

    # 3. D2: Even-k N=k=0 counterexample (digit E=14) vs. r=3 (N=1953, k=976) integral bound & digit F
    RS_00 = compute_accel_shadow(tele_star, 0, 0)
    assert RS_00 == 16 - Fraction(1, 9) and int(16 * fract_rat(RS_00)) == 14
    RS_3 = shadows_star[3]
    assert 0 < (16 ** 1954) - RS_3 <= Fraction(1, 9) * (Fraction(4, 15) ** 976) < Fraction(1, 16)
    assert int(16 * fract_rat(RS_3)) == 15
    exc_w1_r3 = (1 + 2 * (16 ** 390) * b_1953 + Fraction(16 ** 390, 5 ** 976)) * (
        Fraction(15, 16) ** 390
    )
    assert exc_w1_r3 < Fraction(2, 10 ** 11)

    # 4. Discriminating r = 3 (N = 1953, k = 976, L = 390, H = 256) 4-Gate lag-collision diagnostic
    L3, H3 = 390, 256
    R4C_3 = compute_accel_shadow(null_4C, 1953, 976)
    RF_3 = compute_accel_shadow(wall_F, 1953, 976)
    assert val_p(R4C_3.denominator, 5) == 982 and val_p(RF_3.denominator, 5) == 982

    EA, occA, lagA = rational_collision_count(RA_3, L3, H3)
    ES, occS, lagS = rational_collision_count(RS_3, L3, H3)
    E4C, occ4C, lag4C = rational_collision_count(R4C_3, L3, H3)
    EF, occF, lagF = rational_collision_count(RF_3, L3, H3, check_mod3=True)
    assert (EA, occA, lagA) == (608, 190, (8, 33))
    assert Fraction(L3 * L3, L3 + 2 * EA) == Fraction(152100, 1606) > 94
    assert (ES, occS, lagS) == (75855, 1, (389, 1))
    assert (E4C, occ4C, lag4C) == (75855, 1, (389, 1))
    assert (EF, occF, lagF) == (25155, 3, (387, 3))

    # D3: Gate 3 Thue-Morse tau_TM exact 30-digit sliding rational enclosure ON [1953, 2343)
    def tm_bit(m: int) -> int:
        return bin(m).count("1") % 2

    tm_pts = [
        sum(Fraction(15 * tm_bit(1953 + t + m), 16 ** (m + 1)) for m in range(30))
        for t in range(L3)
    ]
    E_tm = 0
    lag_tm = (0, 0)
    for h in range(1, L3):
        cnt_h = 0
        for i in range(L3 - h):
            d = abs(tm_pts[i + h] - tm_pts[i])
            dc = min(d, 1 - d)
            assert abs(dc - Fraction(1, H3)) > Fraction(1, 16 ** 25)
            if dc <= Fraction(1, H3):
                cnt_h += 1
        E_tm += cnt_h
        if cnt_h > lag_tm[0]:
            lag_tm = (cnt_h, h)
    occ_tm = sorted(set(int(H3 * x) for x in tm_pts))
    assert E_tm == 20930 and occ_tm == [0, 15, 240, 255]

    # D4: Gate 4 Decaying dipole D(n) true orbit on [1953, 2343) vs. naive R_{1953,976}^(D)
    thD = Fraction(1, 5) + sum(
        Fraction(1, (16 ** (kk + 1)) + 1) / (16 ** (10 * kk * kk))
        + Fraction(1, (16 ** (kk + 1)) + 1) / (16 ** (10 * kk * kk + kk + 1))
        for kk in range(1, 18)
    )
    tail_D_err = Fraction(2, 16 ** 897)
    D_pts = [fract_rat((16 ** (1953 + t)) * thD) for t in range(L3)]
    E_D = 0
    lag_D = (0, 0)
    for h in range(1, L3):
        cnt_h = 0
        for i in range(L3 - h):
            d = abs(D_pts[i + h] - D_pts[i])
            dc = min(d, 1 - d)
            assert abs(dc - Fraction(1, H3)) > 4 * tail_D_err
            if dc <= Fraction(1, H3):
                cnt_h += 1
        E_D += cnt_h
        if cnt_h > lag_D[0]:
            lag_D = (cnt_h, h)
    for x in D_pts:
        hx = H3 * x
        assert min(hx - math.floor(hx), 1 - (hx - math.floor(hx))) / H3 > 2 * tail_D_err
    occ_D = sorted(set(int(H3 * x) for x in D_pts))
    assert E_D == 75060 and occ_D == [51, 52, 67]

    RD_3 = compute_accel_shadow(dipole_D, 1953, 976)
    sh_21 = fract_rat((16 ** 21) * RD_3)
    err_D_21 = min(abs(D_pts[21] - sh_21), 1 - abs(D_pts[21] - sh_21))
    assert err_D_21 > Fraction(1, 9) + tail_D_err

    # 5. D1 & Q2: Top-octave prime pole survival F_{N - m_p} mod p
    F_78_16 = compute_F_coeffs(78, 16)
    assert F_78_16[1] == 0 and math.comb(16, 1) % 617 != 0
    R_78_16 = compute_accel_shadow(bbp_A, 78, 16)
    assert R_78_16.denominator % 617 != 0

    top_octave_survival = {}
    for r in (2, 3):
        N = (5 ** (2 * r) - 1) // 8
        k = N // 2
        F_rk = compute_F_coeffs(N, k)
        den_rk = shadows_A[r].denominator
        eligible = 0
        survived = 0
        for p in range(4 * N + 4, 8 * N + 6):
            if is_prime(p) and (p % 8 in (1, 5)):
                eligible += 1
                mp = p // 8
                surv = (F_rk[N - mp] % p) != 0
                assert (den_rk % p == 0) == surv
                if surv:
                    survived += 1
        top_octave_survival[r] = (survived, eligible)

    print(
        f"PASS: r=1,2,3 5-adic shadows v_5 in (3,43,982), G_A={grid_exps_A}, G_star={grid_exps_star}; "
        f"r=2 (t=0..15) & r=3 (t=0,390, 490-term BBP tail) bounds, 390/390 pi 256-cell & 75855-pair E_pi=608 match; "
        f"N=k=0 digit-E=14 vs r=3 even-k=976 digit-F=15 & w=1 bound < 2e-11; "
        f"r=3 (L=390,H=256) 4-Gate (E,cells,max_lag): A=({EA},{occA},{lagA}), A_*=({ES},{occS},{lagS}), "
        f"4C=({E4C},{occ4C},{lag4C}), F=({EF},{occF},{lagF}, iff 3|h), TM=({E_tm},{len(occ_tm)},{lag_tm}), "
        f"D_true=({E_D},{len(occ_D)},{lag_D}) (naive R_D t=21 true err > 1/9); "
        f"top-octave F_{{N-m_p}}!=0 mod p survival r=2,3: {top_octave_survival}."
    )


if __name__ == "__main__":
    main()
```

*Scope of kernel certificates vs. paper corollaries and finite checks:* Lean kernel certification applies specifically to the seven `@[expose]` definitions and twenty public theorems in `PiDisjunctivity/BBP/AcceleratedFiveAdicShadow.lean` (`PrimeGrid5.rationalGrid5`, `PrimeGrid5.rational_period_grid5_discrepancy`, `bbpTail_eq_integral`, `bbpAccelShadow_error_eq_integral`, `abs_pow_mul_pi_sub_bbpAccelShadow_le`, `abs_shifted_pi_sub_bbpAccelShadow_le`, `bbpAccelShadowRat_pos`, `bbpAnchor5_eq`, `bbpAccelShadowRat_den_dvd`, `bbpAccelShadowRat_den_odd`, `bbpAccelShadowRat_val5`, `bbpAccelShadowRat_den_decomposition5`, `bbpAccelShadow_grid_in_period`, `bbpAccelShadow_period_discrepancy`, `teleStarPartialSumRat_eq`, `teleStarShadowRat_val5`, `teleStarShadow_lt_pow_of_even`, `sq_le_card_image_mul_add_two_mul_strictCollisionCount`, `fract_mem_circleThickenedIco_of_abs_sub_le`, and `shiftedGrid_circleThickenedIco_count_lt`). The exact subgroup-cardinality formula $G_{N,k} = 5^{\max(0, 2r + k - 1 - v_5(\operatorname{ord}_{D_{N,k}}(16)))} \ge 5^k$ in §2.2, the shared control-grid lower bound $G_{N,k}^* \ge 5^k$ and the even-$k \ge 2$ ($2k \le N$) digit-`F` integral bound $0 < 16^{N+1} - R_{N,k}^* \le \frac{1}{9}(4/15)^k < \frac{1}{16}$ in §3.1, the summed multi-cylinder $e^{-c_w N}$ word-avoidance proportion corollary in §3.2, the $\forall \varepsilon > 0$ collision-to-`V` sufficiency reduction and $p \nmid F_{N - m_p}$ top-octave pole-survival criterion in §5, and the $r \in \{1, 2, 3\}$ rational evaluations and 4-Gate collision table in §4.2 are paper-level results and exact finite rational checks (`checker_v2.py`), and make no claim of proving `V`.
