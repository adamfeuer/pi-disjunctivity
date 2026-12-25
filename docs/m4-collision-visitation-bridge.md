# Collision-to-visitation bridge, top-octave `4 C` non-separation, Euler–Beta steps, and `5^(2r-1)` chord-slope incidence

**Date:** 2026-12-25 (Research cycle 5 — Priority 2 execution & `5^(2r-1)` chord-slope reduction)
**Status:** Standalone Lean module [CollisionVisitationBridge.lean](../PiDisjunctivity/BBP/CollisionVisitationBridge.lean) kernel-checked (`7` `@[expose]` definitions and `20` public theorems) and audited in [Test.lean](../Test.lean) (`20` full-type checks, direct concrete boundary instantiations including circular wrap-around threshold checks, and `20` `#print axioms` guards = `363` repo-wide, all within `[propext, Classical.choice, Quot.sound]`); exact rational arithmetic checks verified in `/tmp/pi-m4-cycle5-dispersion-20261225/checker_v3.py` (SHA-256 `ee84ddb57dee4c7aa4256af25afa7ee624b88531801213ef1b6a72e01ef0ed08`, embedded verbatim in §6 with `receipt_v3.txt` SHA-256 `665d147c277923de584a20ccdd9a035fb08d7d4be7df4dfa8b4dd5695f8ae690`).
**Impact on `V` / `PiHexadecimalDisjunctivity`:** **`V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain open.** Cycle 5 (1) converts Cycle 4's paper collision-complexity sufficiency criterion (`I6` + `D5`) into an unconditional kernel-checked Lean reduction `bbpRecurrence_hitsOpenIntervals_late_of_subquadratic_collisions` to the exact M4 contract `V`, (2) kernel-checks the linear-form top-octave `{1, 5} mod 8` pole-survival equivalence `p ∣ den(R_{N,k}) ↔ ¬ p ∣ F_k(N - p / 8)`, the sporadic half-order cancellation witness `(N, k, p) = (33, 16, 257)` (`F_{16}(1) = 0`), and the Gate-1 (`4 C`) top-octave $1 \pmod 4$ local isomorphism + `100%` collision collapse (`I5`), retiring `{1, 5} mod 8` pole survival alone and pairing it with the finite-scale irrational-sum twist $R_B(m)$, (3) establishes the pole-cancelling Euler–Beta adjacent-order step identity and strict alternating $\pi$ brackets, and (4) introduces the `5^(2r-1)` chord-slope incidence graph on $(\mathbb{Z}/5^{2r-1}\mathbb{Z})^2$, proving an **unconditional** near-linear slope-averaged first-moment bound $\overline{C} \le (2r - 1) L^2 / 5^{2r-1} = O(L \log L)$ and isolating active-direction (`c = 4`) collision concentration (and its stronger sufficient upper bound, total chord-slope variance $\mathcal{V}_{N_r} \le L_r^{2+o(1)}$; observed ratio `0.5595 L^2` on actual BBP vs. `820.63 L^2`–`44,827.17 L^2` across all six tested series at $r = 3$) as the Cycle 6 focus.

---

## 1. Kernel-checked collision-complexity sufficiency for `V` (`I6` + `D5`, Lean Part 1)

All declarations below live in namespace `PiDisjunctivity` inside [CollisionVisitationBridge.lean](../PiDisjunctivity/BBP/CollisionVisitationBridge.lean) and are exported by [PiDisjunctivity.lean](../PiDisjunctivity.lean).

1. **Base-$B$ digit and remainder-padded hexadecimal sub-block avoidance (`card_filter_baseDigit_ne`, `card_filter_hexSubblock_ne_le`):**
   - For any $B, q, c \in \mathbb{N}$ with $c < B$, bijection under $u \mapsto (u / B, u \bmod B)$ proves that the exact count of $u < B^q$ satisfying $(u / B^s) \bmod B \neq c$ for all $0 \le s < q$ is $(B - 1)^q$.
   - Specializing to $B = 16^w$ ($c < 16^w$) and injecting $u < 16^m$ into $(u / 16^{m \bmod w}, u \bmod 16^{m \bmod w})$ proves that at most $(16^w - 1)^{\lfloor m / w \rfloor} 16^{m \bmod w}$ cells $u < 16^m$ avoid $c$ across all $\lfloor m / w \rfloor$ aligned sub-blocks.
2. **Computable rational near-collision functional (`ratCircleNorm`, `ratHexNearCollisionCount`, `strictCollisionCount_cell_le_ratHexNearCollisionCount`):**
   Define on $\mathbb{Q}$:
   $$\mathrm{ratCircleNorm}(q) := \min\bigl(\operatorname{fract} q,\; 1 - \operatorname{fract} q\bigr),$$
   $$\mathrm{ratHexNearCollisionCount}(R, L, H) := \#\left\{(i, j) \in \mathrm{Fin}\,L \times \mathrm{Fin}\,L : i < j \;\wedge\; \mathrm{ratCircleNorm}(16^j R - 16^i R) \le \frac{1}{H}\right\}.$$
   Whenever $H > 0$, two orbit points $0 \le i < j < L$ falling into the same $1/H$-cell $\lfloor H \operatorname{fract}(16^i R)\rfloor_+ = \lfloor H \operatorname{fract}(16^j R)\rfloor_+$ satisfy $|\operatorname{fract}(16^j R) - \operatorname{fract}(16^i R)| < 1/H$, hence `strictCollisionCount L cell ≤ ratHexNearCollisionCount R L H`.
3. **Explicit recurrence-to-shadow transfer (`bbpRecurrence_visit_of_ratHexNearCollisionCount_lt`) and asymptotic `∀ ε > 0` sufficiency (`bbpRecurrence_hitsOpenIntervals_late_of_subquadratic_collisions`):**
   - For $2k \le N + 1$, $c < 16^w$, $0 \le a$, $b \le 1$, $a + \eta \le c / 16^w$, and $(c + 1) / 16^w \le b - \eta$, if
     $$16^{L + m}\left(\frac{4}{15}\right)^{k+1} + \frac{8}{15(8N + 9)} < \eta$$
     and
     $$\bigl((16^w - 1)^{\lfloor m / w \rfloor} 16^{m \bmod w}\bigr)\bigl(L + 2 \cdot \mathrm{ratHexNearCollisionCount}(R_{N,k}, L, 16^m)\bigr) < L^2,$$
     Cauchy–Schwarz (`sq_le_card_image_mul_add_two_mul_strictCollisionCount`) forces an occupied $16^m$-cell at some $0 \le t < L$ whose $r$-th aligned length-$w$ sub-block ($0 \le r < \lfloor m / w \rfloor$) equals $c$, placing $\operatorname{fract}(16^d R_{N,k}) \in [c / 16^w, (c + 1) / 16^w)$ at $d = t + r w < L + m$. Combining `abs_shifted_pi_sub_bbpAccelShadow_le`, `pow_mul_pi_eq_bbpPartialSum_add_bbpTail`, and `abs_bbpTail_le` bounds the real displacement $\delta = S_{N+d} - 16^d R_{N,k}$ by $|\delta| \le |\mathrm{bbpTail}(N + d)| + 16^{L+m}(4/15)^{k+1} < \eta$, so `bbpRecurrence_succ_eq_fract_bbpPartialSum` places `bbpRecurrence (n + 1) ∈ Set.Ioo a b` at $n = N + d \in [N, N + L + m)$ (discharging Cycle 4 `I6`).
   - Choosing an interior cylinder $[c / 16^w, (c + 1) / 16^w) \subset [a + \eta, b - \eta]$ ($\eta = (b - a)/8$, $16^w > w > 4/(b - a)$) and $\varepsilon = \frac{\log(16^w / (16^w - 1))}{2 \log(16^w)} > 0$ ($\gamma = (16^w)^\varepsilon > 1$, $\frac{16^w - 1}{16^w} \gamma = \frac{1}{\gamma}$) proves unconditionally that
     $$\Bigl(\forall \varepsilon > 0,\ \forall r_0 \in \mathbb{N},\ \exists r \ge r_0,\quad \mathrm{ratHexNearCollisionCount}(R_{N_r, k_r}, L_r, H_r) \le L_r^{1 + \varepsilon}\Bigr) \implies V$$
     ($N_r = (5^{2r} - 1)/8$, $k_r = \lfloor N_r / 2 \rfloor$, $L_r = \lfloor N_r / 5 \rfloor$, $H_r = 16^{\lfloor \log_{16} L_r \rfloor}$).

---

## 2. Top-octave pole survival, half-order sporadic vanishing, Gate-1 (`4 C`) local isomorphism (`I5`), and finite-scale irrational `R_B`

1. **Kernel-checked linear-form pole criterion and half-order `(33, 16, 257)` cancellation (`bbpBackwardDiffRat_eq_linearForm`, `topOctave_prime_dvd_bbpAccelShadowRat_den_iff`, `bbpAccelShadowRat_halfOrder_vanishing_witness` — Lean Part 2):**
   - Defining `bbpBackwardLinearCoeff k t` as $F_k(t) := \sum_{j=0}^{\min(k, t)} (-1)^j \binom{k}{j} 16^{t - j} \in \mathbb{Z}$, sum interchange gives $\nabla^k S_N = \sum_{m=0}^N F_k(N - m) A(m)$ for all $k \le N$.
   - For $N \ge 1$, $k \le N$, and any prime $p \in (4N + 3, 8N + 5]$ with $p \bmod 8 \in \{1, 5\}$, $p \ge 13$ is coprime to $2, 3, 5$, divides no even denominator $8m + 4 = 4(2m + 1)$ or $8m + 6 = 2(4m + 3)$ ($m \le N$), and divides $8m + 1$ or $8m + 5$ ($m \le N$) solely at $m_p = \lfloor p / 8 \rfloor$ (`8 m_p + (p % 8) = p`), yielding the exact equivalence:
     $$p \mid \operatorname{den}(R_{N,k}) \iff \neg\bigl(p \mid F_k(N - \lfloor p / 8 \rfloor)\bigr).$$
   - *Sporadic half-order vanishing exists:* While Cycle 4 noted non-half-order vanishing at $(N, k, p) = (78, 16, 617)$, `checker_v3.py` scans all $21{,}625$ top-octave `{1, 5} mod 8` prime pairs across $3 \le N \le 400$ at **exact half-order** $k = \lfloor N / 2 \rfloor$ and asserts exact equality against the complete ordered `20`-element list `EXPECTED_VANISH_EVENTS` (`p ∣ F_k(N - ⌊p/8⌋)`), including $(25, 12, 113, 11)$ and the minimal $t = 1$ witness $(N, k, p, t) = (33, 16, 257, 1)$ ($257 = 8 \cdot 32 + 1 \in (135, 269]$, where $F_{16}(1) = 16 - 16 = 0$ identically over $\mathbb{Z}$ and $257 \nmid \operatorname{den}(R_{33, 16})$), certified in Lean as `bbpAccelShadowRat_halfOrder_vanishing_witness`.
2. **Kernel-checked Gate-1 (`4 C`) top-octave local isomorphism and `100%` collision collapse (`not_prime_dvd_bbp_sub_nullBBP_accelShadow_den`, `prime_dvd_bbpAccelShadowRat_den_iff_nullBBP`, `abs_nullBBPAccelShadow_le`, `ratHexNearCollisionCount_eq_choose_two_of_abs_le`, `nullBBPAccelShadow_all_pairs_collide` — Lean Part 3, resolving `I5`):**
   - Defining `nullBBPAccelShadowRat N k` as $R_{N,k}^{(4C)} := (16/15)^k \sum_{j=0}^k (-1)^j \binom{k}{j} S_{N-j}^{(4C)}$ and reusing `bbpCoeffRat_sub_nullBBPFourRat` and `not_prime_dvd_mirrorBBPPartialSumRat_den_of_top_octave_one_mod_four` ([WallCAvoidingModels.lean](../PiDisjunctivity/BBP/WallCAvoidingModels.lean)), $R_{N,k}^{(A)} - R_{N,k}^{(4C)}$ has reduced denominator prime to $p$ for **every** prime $p > 4N + 3$ with $p \equiv 1 \pmod 4$ (`{1, 5} mod 8`) whenever $1 \le N$ and $k \le N$. Thus
     $$p \mid \operatorname{den}(R_{N,k}^{(A)}) \iff p \mid \operatorname{den}(R_{N,k}^{(4C)})$$
     holds identically across the entire top octave.
   - Reusing `nullBBPFourPartialSum_eq_integral` ($S_m^{(4C)} = \int_0^1 z^{8m+8}(-\mathrm{nullBBPKernel}\,z)\,dz$, reflecting $\sum_{m=0}^\infty 16^{-m} \cdot 4C(m) = 0$) and the algebraic bound $|-\mathrm{nullBBPKernel}\,z| = \frac{|z^2 - 4z + 2|}{2(2 - z^2)(z^2 - 2z + 2)} \le \frac{1}{2}$ on $[0, 1]$ (via $(2 - z^2)(z^2 - 2z + 2) + (z^2 - 4z + 2) = (1 - z)(6 - 2z - z^2 + z^3) \ge 0$ and $(2 - z^2)(z^2 - 2z + 2) - (z^2 - 4z + 2) = (2 - z^2) + z^3(2 - z) \ge 0$) gives
     $$\left|R_{N,k}^{(4C)}\right| \le \frac{1}{2}\left(\frac{4}{15}\right)^k \qquad (2k \le N + 1),$$
     tightening Cycle 4 `I5`'s $\frac{11}{10}(4/15)^k$ paper constant to $\frac{1}{2}(4/15)^k$.
   - Whenever $16^L |R| \le \frac{1}{2H}$ ($H > 0$), every pair $0 \le i < j < L$ satisfies $|16^j R - 16^i R| \le \frac{1}{H}$, giving `ratHexNearCollisionCount R L H = L * (L - 1) / 2`. Consequently, `nullBBPAccelShadow_all_pairs_collide` proves `ratHexNearCollisionCount (nullBBPAccelShadowRat N k) L H = L * (L - 1) / 2` whenever $2k \le N + 1$, $H > 0$, and $16^L (4/15)^k \le 1/H$ (even though at $r = 3$, `checker_v3.py` verifies `389 / 389` lags $1 \le h < 390$ satisfy $(16^h - 1) R_{1953, 976}^{(4C)} \notin \mathbb{Z}$). Top-octave `{1, 5} mod 8` pole survival alone is therefore retired as a collision discriminator.
3. **Paper-level finite-scale irrational-sum rational-forcing obstruction $R_B(m)$ (`checker_v3.py` §2):**
   At any fixed integer scale $B \ge 1$, write $\lambda := 16^{-B}$ and define the global bounded-degree rational function
   $$R_B(m) := 4C(m) + \lambda\bigl(A(m) - 4C(m)\bigr) = (1 - \lambda)\,4C(m) + \lambda A(m) \in \mathbb{Q}(m).$$
   It has irrational BBP sum $\sum_{m=0}^\infty 16^{-m} R_B(m) = 16^{-B} \pi \notin \mathbb{Q}$ and accelerated shadow $R_{N,k}^{(R_B)} = (1 - \lambda) R_{N,k}^{(4C)} + \lambda R_{N,k}^{(A)}$. Because $16^B$ is a $2$-power, $R_{N,k}^{(R_B)}$ has the exact same odd top-octave `{1, 5} mod 8` prime poles as $A(m)$ and $4C(m)$ (at $r = 3$, `checker_v3.py` verifies exact list equality between all `414` eligible `{1, 5} mod 8` primes in $(7815, 15629]$ and the surviving denominator primes of $R_{1953,976}^{(A)}$, $R_{1953,976}^{(4C)}$, and $R_{1953,976}^{(R_B)}$). Choosing $B = N + L + \lceil \log_{16} H \rceil + 2$ ($B = 1953 + 390 + 2 + 2 = 2347$ at $r = 3, H = 256$), the two shadow estimates `abs_nullBBPAccelShadow_le` and `abs_pow_mul_pi_sub_bbpAccelShadow_le` bound every window point $0 \le i < L$ by
   $$|16^i R_{N,k}^{(R_B)}| \le \pi \cdot 16^{N + L - 1 - B} + 16^{L-1}\!\left[\frac{1 - \lambda}{2}\left(\frac{4}{15}\right)^k + \lambda\left(\frac{4}{15}\right)^{k+1}\right] \le \frac{\pi}{4096 H} + o\!\left(\frac{1}{H}\right) \le \frac{1}{2 H}$$
   along sufficiently large chosen anchors (giving complete collapse `ratHexNearCollisionCount = L(L - 1)/2`; at $r = 3$, `checker_v3.py` certifies `ratHexNearCollisionCount(R_{1953,976}^{(R_B)}, 390, 256) = 75,855`, `1 / 256` occupied cell).
   *Scope and strategic consequence:* For a fixed $B$, once $N \ge B$ the sum orbit satisfies the shifted-orbit identity $\operatorname{fract}(16^N \cdot 16^{-B}\pi) = \operatorname{fract}(16^{N - B}\pi)$; universal late open-interval visitation of this orbit is therefore equivalent to the open M4 visitation problem for $\pi$ (shifted by $B$), whereas cofinal collision-dispersion bounds remain open as **stronger sufficient conditions** (not necessary for universal late visitation on general hexadecimal orbits). What $R_B(m)$ rules out is a **uniform nontrivial single-anchor collision saving over the unrestricted-height family $4C + 16^{-B}(A - 4C)$ using only shared `{1, 5} mod 8` top-octave pole survival, bounded rational-function degree, and sum irrationality**.

---

## 3. Pole-cancelling Euler–Beta adjacent-order step identity and strict alternating $\pi$ brackets (Lean Part 2 + paper closed form)

1. **Kernel-checked integral step cancellation (`bbpAccelShadow_succ_sub_eq_integral`) and strict alternating brackets (`bbpAccelShadow_lt_pow_mul_pi_of_even`, `pow_mul_pi_lt_bbpAccelShadow_of_odd`):**
   - Subtracting `bbpAccelShadow_error_eq_integral` at orders $k$ and $k + 1$ ($0 \le k < N$) combines the numerators via
     $$15 x^{8(N-k)+8}(1 - x^8)^k + 16 x^{8(N-k)}(1 - x^8)^{k+1} = x^{8(N-k)}(1 - x^8)^k \bigl(15 x^8 + 16(1 - x^8)\bigr) = x^{8(N-k)}(1 - x^8)^k (16 - x^8),$$
     cancelling the pole $\frac{1}{16 - x^8}$ identically on $[0, 1]$:
     $$R_{N, k+1} - R_{N, k} = (-1)^k \frac{16^k}{15^{k+1}} \int_0^1 x^{8(N-k)}(1 - x^8)^k (4 - 2x^3 - x^4 - x^5)\,dx.$$
   - Because $x^{8(N-k)+8}(1 - x^8)^k (4 - 2x^3 - x^4 - x^5)/(16 - x^8)$ is continuous, nonnegative on $[0, 1]$, and strictly positive at $x = 1/2$, its integral over $[0, 1]$ is strictly positive for all $N, k \in \mathbb{N}$. Thus $R_{N, k} < 16^N \pi$ for every even $k \le N$ and $16^N \pi < R_{N, k}$ for every odd $k \le N$ (so the paired two-sided bracket $R_{N, 2j} < 16^N \pi < R_{N, 2j+1}$ holds whenever $2j + 1 \le N$).
2. **Paper-level Pochhammer / Euler–Beta closed form (`checker_v3.py` §3):**
   Substituting $u = x^8$ ($dx = \frac{1}{8} u^{-7/8}\,du$) in $\int_0^1 x^{8(N-k)+s}(1 - x^8)^k\,dx$ ($s \in \{0, 3, 4, 5\}$) evaluates each monomial via the Beta identity $B(\alpha, k + 1) = k! / \prod_{j=0}^k (\alpha + j)$ at $\alpha = N - k + \frac{s+1}{8}$:
   $$\frac{1}{8} B\!\left(N - k + \frac{s+1}{8},\; k + 1\right) = \frac{8^k k!}{\prod_{m=N-k}^N (8m + s + 1)},$$
   giving the exact closed-form rational step identity ($0 \le k < N$, verified across all $0 \le k < N$ alongside alternating brackets across all $0 \le k \le N$ for $N \in \{5, 12, 33\}$ in `checker_v3.py`):
   $$R_{N, k+1} - R_{N, k} = \frac{(-1)^k 128^k k!}{15^{k+1}} \sum_{(r, c_r) \in \{(1, 4), (4, -2), (5, -1), (6, -1)\}} \frac{c_r}{\prod_{m=N-k}^N (8m + r)}.$$
   Unlike the prefix definition $S_N = \sum_{m=0}^N 16^{N-m} A(m)$ (which sums over all indices $0 \le m \le N$, though prime powers can still cancel locally in $\operatorname{den}(S_N)$, e.g. $9 \nmid \operatorname{den}(S_5)$), each adjacent step $R_{N, k+1} - R_{N, k}$ removes all lower-index **summands** $m < N - k$ from its representation (primes dividing $8m + r$ for $m < N - k$ can appear only if they also divide $15$ or some $8 m' + r'$ with $N - k \le m' \le N$).

---

## 4. `5^(2r-1)` chord-slope incidence graph, two-sided collision bridge, and unconditional first-moment gain (Lean Part 4 + paper reduction)

1. **Kernel-checked discrete `ZMod M` neighbor-shift bound and unconditional `5^s` chord-slope first moment (`two_mul_modNearCollisionCount_le`, `fiveAdicChordX_mod_injective`, `sum_chordSlopeCollisionCount_le`, `sq_sub_mean_le_sum_sq_sub_mean` — Lean Part 4):**
   - For any `NeZero M`, $L, K \in \mathbb{N}$, and $v : \mathrm{Fin}\,L \to \mathrm{ZMod}\,M$, define `modNearCollisionCount M L K v` as $\#\{(i, j) : i < j \;\wedge\; \exists d \in [-K, K] \cap \mathbb{Z},\; v(j) - v(i) = (d : \mathrm{ZMod}\,M)\}$. Using the shared reflexive-symmetric pair partition `card_refl_symm_eq_add_two_mul_lt`, $\sum_{u \in \mathrm{ZMod}\,M} m_u^2 = L + 2 \cdot \mathrm{strictCollisionCount}\,L\,v$ ($m_u = \#\{i : v(i) = u\}$) and $2 \sum_u m_u m_{u + d} \le \sum_u m_u^2 + \sum_u m_{u+d}^2 = 2 \sum_u m_u^2$ summed over $d \in [-K, K]$ (`2K + 1` shifts) prove:
     $$2 \cdot \mathrm{modNearCollisionCount}(M, L, K, v) \le (2K + 1)\bigl(L + 2 \cdot \mathrm{strictCollisionCount}(L, v)\bigr).$$
   - Define `fiveAdicChordX i := (16 ^ i - 1) / 5` ($x_i \in \mathbb{N}$, since $5 \mid 16^i - 1$) and, for $b : \mathrm{Fin}\,L \to \mathrm{ZMod}(5^s)$ and direction $c \in \mathrm{ZMod}(5^s)$,
     $$\mathrm{chordSlopeCollisionCount}(s, L, b, c) := \mathrm{strictCollisionCount}\bigl(L,\; i \mapsto b(i) + c \cdot x_i\bigr).$$
     For $0 \le i < j$, $5(x_j - x_i) = 16^i(16^{j-i} - 1)$ and 5-adic Lifting-the-Exponent (`Nat.multiplicity_pow_sub_pow`) give $\mathrm{multiplicity}\,5\,(x_j - x_i) = \mathrm{multiplicity}\,5\,(j - i)$. Thus:
     - **Pairwise injectivity (`fiveAdicChordX_mod_injective`):** For all $i, j < 5^s$, $(x_i : \mathrm{ZMod}(5^s)) = (x_j : \mathrm{ZMod}(5^s)) \implies i = j$.
     - **Unconditional first-moment bound (`sum_chordSlopeCollisionCount_le`):** Whenever $L \le 5^s$, for each pair $0 \le i < j < L$ of lag $h = j - i < L \le 5^s$ with $e = v_5(h) < s$, the linear congruence $(c - c_0)(x_j - x_i) \equiv 0 \pmod{5^s}$ has either $0$ or at most $5^e$ solutions $c \in \mathrm{ZMod}(5^s)$ (spaced by $5^{s - e}$). Summing over pairs and $5$-adic valuation strata $0 \le e < s$ (each having $\le \lfloor L / 5^e \rfloor$ lags) proves **for every ordinate map $b : \mathrm{Fin}\,L \to \mathrm{ZMod}(5^s)$**:
       $$\sum_{c \in \mathrm{ZMod}(5^s)} \mathrm{chordSlopeCollisionCount}(s, L, b, c) \le \sum_{h=1}^{L-1} (L - h) 5^{v_5(h)} \le s L^2.$$
     - **Pointwise variance bound (`sq_sub_mean_le_sum_sq_sub_mean`):** For any finite nonempty index type $\iota$, $f : \iota \to \mathbb{R}$, and $c_0 \in \iota$, $(f(c_0) - \overline{f})^2 \le \sum_{c \in \iota} (f(c) - \overline{f})^2$.
2. **Paper-level two-sided bridge from direction-$4$ chord-slope collisions $C(4)$ to $E_N^{(\pi)}(H)$ and `ratHexNearCollisionCount`:**
   Fix $r \ge 2$, $N = (5^{2r} - 1)/8$, $k = \lfloor N / 2 \rfloor$, $L = \lfloor N / 5 \rfloor$ ($N = 5L + 3$, $M = 8L + 5$), $s = 2r - 1$, $M = 5^s = 5^{2r - 1}$, $q = 8N + 1 = 5 M = 5^{2r}$, $H = 16^{\lfloor \log_{16} L \rfloor}$, and $T = L + \lceil \log_{16} M \rceil + 1$.
   - Define the mathematical-floor truncated rational shadow (matching `Z_from_fn(bbp_A)` in `checker_v3.py`):
     $$Z_N := S_N + \frac{1}{16^T}\left\lfloor 16^T \sum_{m=1}^T \frac{A(N + m)}{16^m} \right\rfloor = Y_N + \frac{4}{5 M}.$$
     After removing $\frac{4}{8N + 1} = \frac{4}{5^{2r}}$, every earlier denominator $8m + r_0 < 5^{2r}$ ($m < N$) satisfies $v_5(8m + r_0) \le 2r - 1$, while at $m = N$ the remaining three denominators $8N + 4 = 5^{2r} + 3$, $8N + 5 = 5^{2r} + 4$, and $8N + 6 = 5^{2r} + 5 = 5(5^{2r-1} + 1)$ have exact $5$-adic valuations $0, 0, 1 \le 2r - 1$ respectively, and $16^T$ is dyadic; hence $v_5(\operatorname{den}(Y_N)) \le 2r - 1$ and $\gcd(\operatorname{den}(M Y_N), 5) = 1$. Moreover, for all $0 \le i < L$ ($16^{T - L + 1} \ge 256 M$),
     $$|16^{N+i}\pi - 16^i Z_N| \le 16^{i - T}\left(1 + \frac{8}{15(8(N+T)+9)}\right) < \frac{1}{128 M}.$$
     For the accelerated shadow error, $r = 2$ ($M = 125, L = 15, k = 39$) satisfies $125 \cdot 16^{14}(4/15)^{40} < 10^{-4}$, and for $r \ge 3$ ($L \ge 390$, $k + 1 \ge \frac{5}{2} L + 2$) one has $M \cdot 16^{L-1}(4/15)^{k+1} \le \frac{8L + 5}{16}\bigl(16(4/15)^{5/2}\bigr)^L < \frac{8L + 5}{16}(3/5)^L < 10^{-4}$, giving $|16^i R_{N,k} - 16^i Z_N| < \frac{1}{100 M}$ for every $r \ge 2$.
   - Multiplying $Z_N = Y_N + \frac{4}{5M}$ by $M \cdot 16^i$ gives the exact decomposition
     $$M \cdot 16^i Z_N = \lfloor M \cdot 16^i Y_N \rfloor + 4 x_i + \theta_i, \qquad \theta_i := \operatorname{fract}(M \cdot 16^i Y_N) + \frac{4}{5} \in \left[\frac{4}{5}, \frac{9}{5}\right).$$
     Set $b_i := \lfloor M \cdot 16^i Y_N \rfloor \bmod M \in \mathrm{ZMod}\,M$ and $u_i := b_i + 4 x_i \in \mathrm{ZMod}\,M$ (noting the equivalent direct identity $u_i \equiv \lfloor M \cdot 16^i Z_N - 4/5 \rfloor \pmod M$), so $C(4) := \mathrm{chordSlopeCollisionCount}(2r - 1, L, b, 4) = \mathrm{strictCollisionCount}(L, u)$, and observe that the constant $\frac{4}{5}$ **cancels** in every pair difference: $\theta_j - \theta_i \in (-1, 1)$.
   - *Lower bound ($C(4) \le E$):* Whenever $u_j = u_i$ in $\mathrm{ZMod}\,M$ ($0 \le i < j < L$), $M(16^j Z_N - 16^i Z_N) \in M\mathbb{Z} + (\theta_j - \theta_i)$ implies $\|16^j Z_N - 16^i Z_N\| \le \frac{|\theta_j - \theta_i|}{M} < \frac{1}{M}$. Because $H \le L = \lfloor (5M - 1)/40 \rfloor < M/8$, both $\|16^{N+j}\pi - 16^{N+i}\pi\|$ and $\mathrm{ratCircleNorm}(16^j R_{N,k} - 16^i R_{N,k})$ are strictly less than $\frac{1}{M} + \frac{2}{100 M} < \frac{51}{400 H} < \frac{1}{H}$.
   - *Upper bound ($2 E \le (2K + 1)(L + 2 C(4))$):* Conversely, if either $\|16^{N+j}\pi - 16^{N+i}\pi\| \le \frac{1}{H}$ or $\mathrm{ratCircleNorm}(16^j R_{N,k} - 16^i R_{N,k}) \le \frac{1}{H}$, then $|(16^j Z_N - 16^i Z_N) - z| < \frac{1}{H} + \frac{1}{50 M}$ for some $z \in \mathbb{Z}$. Multiplying by $M$ and subtracting $\theta_j - \theta_i \in (-1, 1)$ bounds the integer $d_{i,j} = (\lfloor M 16^j Y_N \rfloor + 4 x_j) - (\lfloor M 16^i Y_N \rfloor + 4 x_i) - M z \in \mathbb{Z}$ by $|d_{i,j}| < \frac{M}{H} + \frac{51}{50} < \lceil M/H \rceil + 2$, hence $|d_{i,j}| \le K := \lceil M/H \rceil + 1$ ($K = 126$ at $r = 2$, $K = 14$ at $r = 3$, and $K \le 130$ for all $r \ge 2$ since $M/H < 16 M / L = 128 + 80/L < 128.3$ for $r \ge 3$). Applying `two_mul_modNearCollisionCount_le M L K u` gives for **both** $E = E_N^{(\pi)}(H)$ and $E = \mathrm{ratHexNearCollisionCount}(R_{N,k}, L, H)$:
     $$C(4) \le E \le \frac{2K + 1}{2}\bigl(L + 2 C(4)\bigr) = (2K + 1)\left(C(4) + \frac{L}{2}\right).$$
   - *Cofinal exponent composition (`I2`) and active-direction vs. total-variance distinction (`I1`):*
     1. Combining `sum_chordSlopeCollisionCount_le` ($\overline{C} = \frac{1}{M}\sum_{c \in \mathrm{ZMod}\,M} C(c) \le \frac{(2r - 1) L^2}{M} = O(L \log L)$) with `sq_sub_mean_le_sum_sq_sub_mean` at $c_0 = 4$ gives $C(4) \le \overline{C} + \sqrt{\mathcal{V}_N}$ where $\mathcal{V}_N := \sum_{c \in \mathrm{ZMod}\,M} (C(c) - \overline{C})^2$. Given a cofinal bound $C(4)_{N_r} \le L_r^{1 + \varepsilon'}$ for every $\varepsilon' > 0$ (which follows in particular from $\mathcal{V}_{N_r} \le L_r^{2 + 2\varepsilon'}$), applying that hypothesis at $\varepsilon' = \varepsilon / 2$ for a requested $\varepsilon > 0$ gives
        $$\mathrm{ratHexNearCollisionCount}(R_{N_r, k_r}, L_r, H_r) \le (2K_r + 1)\!\left(C(4)_{N_r} + \frac{L_r}{2}\right) \le 261\!\left(L_r^{1 + \varepsilon/2} + \frac{L_r}{2}\right) \le L_r^{1 + \varepsilon}$$
        for all sufficiently large cofinal $r$ (absorbing the bounded factor $2K_r + 1 \le 261$ and any $O(L_r \log L_r)$ mean contribution into $L_r^{\varepsilon/2}$), unconditionally discharging `V` via `bbpRecurrence_hitsOpenIntervals_late_of_subquadratic_collisions`.
     2. Total variance $\mathcal{V}_N \le L^{2 + o(1)}$ is **strictly stronger** than active-direction control $C(4) \le L^{1 + o(1)}$: for a synthetic ordinate sequence $b_i = -c_* x_i \pmod M$ with $\gcd(4 - c_*, 5) = 1$, injectivity of $x_i$ gives $C(4) = 0$ while $C(c_*) = \binom{L}{2}$ forces $\mathcal{V}_N = \Theta(L^4)$. Moreover, because $u_i \equiv \lfloor M \cdot 16^i Z_N - 4/5 \rfloor \pmod M$ does not yet exploit $\gcd(\operatorname{den}(M Y_N), 5) = 1$, any arithmetic leverage from $5$-coprimality of $\operatorname{den}(M Y_N)$ must enter when bounding compatible chords or active-direction collisions in Cycle 6.

---

## 5. Exact floor-rounded 6-model `r = 3` (`N = 1953, L = 390, M = 3125, T = 394`) chord-slope diagnostic

At $r = 3$, $N_3 = 1953$, $k_3 = 976$, $L_3 = 390$, $M_3 = 5^5 = 3125$, $q_3 = 5^6 = 15625$, $H_3 = 256$, $K_3 = \lceil 3125 / 256 \rceil + 1 = 14$, $M_3 L_3^2 = 475{,}312{,}500$, and the universal lag-sum upper bound is $\sum_{h=1}^{389} (390 - h) 5^{v_5(h)} = 234{,}915 \le 5 \cdot 390^2 = 760{,}500$, giving exact uniform mean bound $\overline{C} \le 234{,}915 / 3125 = 75.1728$ (versus $\binom{390}{2} = 75{,}855$ total pairs).

- **Mathematical floor rounding and baseline definitions (`D5`, `I5`, `Q2`):**
  1. For series models $A, A_*, 4C, F$, `checker_v3.py` constructs $Z_{N_3} = S_{N_3} + 16^{-T_3}\lfloor 16^{T_3} \sum_{m=1}^{T_3} 16^{-m} f(N_3 + m) \rfloor$ using mathematical `math.floor` (handling negative truncated tails on $4C$ accurately). Both $A$ and $4C$ retain $v_5(\operatorname{den}(Z_{N_3})) = 6$ with $c_{\mathrm{act}} = 4$. For telescoping $A_*(m) = \frac{16}{8m+1} - \frac{1}{8m+9}$, the explicit identity $S_{N_3}^* = 16^{N_3+1} - \frac{1}{8N_3 + 9}$ has terminal denominator $8N_3 + 9 = 5^6 + 8$ coprime to $5$, giving $v_5(\operatorname{den}(Z_{N_3}^*)) = 0$ and $c_{\mathrm{act}} = 0$. Separately, for Gate-2 $F(m)$, summation by parts multiplies the null-model contributions by $\frac{16 - 1}{8} = \frac{15}{8}$, cancelling one power of $5$ from the terminal $5^6$ denominator to give $v_5(\operatorname{den}(Z_{N_3}^{(F)})) = 5$ and $c_{\mathrm{act}} = 0$ (whereas Cycle 4's accelerated shadow $R_{1953,976}^{(F)}$ retained $v_5 = -982$ through its $j = 1$ term $-976 S_{1952}^{(F)}$).
  2. For Gate-3 Thue–Morse, the baseline constant ([m4-multishift-noncollapse.md](m4-multishift-noncollapse.md)) is $\tau_{\mathrm{TM}} := \sum_{m=0}^\infty \frac{15\,\mathrm{tm}(m)}{16^{m+1}}$ ($\mathrm{tm}(m) = \mathrm{popcount}(m) \bmod 2$), so $\operatorname{fract}(16^{N_3}\tau_{\mathrm{TM}}) = \sum_{m=0}^\infty \frac{15\,\mathrm{tm}(N_3 + m)}{16^{m+1}}$; because $\mathrm{tm}$ contains no infinite trailing `1`s, omitting $m \ge T_3$ drops strictly less than $16^{-T_3}$ with no carry into $m < T_3$, making $Z_{\mathrm{TM}} := \sum_{m=0}^{T_3-1} \frac{15\,\mathrm{tm}(N_3 + m)}{16^{m+1}}$ the exact $T_3$-hex-digit floor ($v_5(\operatorname{den}(Z_{\mathrm{TM}})) = 0$, $c_{\mathrm{act}} = 0$).
  3. For Gate-4 Decaying Dipole, the infinite baseline series ([m4-multishift-noncollapse.md](m4-multishift-noncollapse.md) §3.2) is $D(0) = \frac{1}{5}$ and $D(10k^2) = D(10k^2 + k + 1) = \frac{1}{16^{k+1} + 1} \to 0$ for all $k \ge 1$ ($D(j) = 0$ elsewhere), with infinite irrational sum $\theta_D := \sum_{m=0}^\infty \frac{D(m)}{16^m} = \frac{1}{5} + \sum_{k=1}^\infty 16^{-(10k^2 + k + 1)}$ (Cycle 3's `checker_v4.py` truncated to `range(1, 12)` solely because its prefix test ran over $0 \le n \le 114 < 10 \cdot 11^2$, whereas Cycle 4's $r = 3$ `[1953, 2343)` baseline in [m4-accelerated-5adic-shadows.md](m4-accelerated-5adic-shadows.md) §6 used `range(1, 18)`). Because omitted terms $k \ge 18$ begin at hex index $10 \cdot 18^2 + 19 = 3259 > N_3 + T_3 = 2347$ (and even $k \ge 16$ has total magnitude $< 16^{-229}/15$ after scaling by $16^{2347}$, where $\operatorname{fract}(16^{2347}/5) = 1/5$ leaves ample carry margin), $Z_D := 16^{-T_3}\lfloor 16^{N_3 + T_3}\theta_D^{(k \le 17)} \rfloor$ equals the exact $T_3$-hex-digit floor of $16^{N_3}\theta_D$ ($v_5(\operatorname{den}(Z_D)) = 0$, $c_{\mathrm{act}} = 0$).
- **Certified $r = 3$ collision counts (`D3`):** `checker_v3.py` freshly computes `ratHexNearCollisionCount(R_{1953,976}^{(A)}, 390, 256) = 608` (`190` occupied $256$-cells) and independently certifies all $75{,}855$ $\pi$-pair comparisons against $1/256$ under uniform error $\Delta = 2 \cdot 16^{389}(4/15)^{977}$ with **`0` undecided pairs** (`E_\pi(256) = 608`), confirming $27 \le 608 \le 29 \cdot (27 + 195) = 6438$.

| Series / Gate | $v_5(\operatorname{den}(Z))$ / $c_{\mathrm{act}}$ | $C(c_{\mathrm{act}})$ | $\max_{c \bmod 3125} C(c)$ | $\sum_{c \bmod 3125} C(c)$ ($\le 234{,}915$) | Occupied $\mathrm{ZMod}\,3125$ cells | Exact $M_3 \mathcal{V}_{1953}$ (and $\mathcal{V}_{1953} / L_3^2$) |
| --- | --- | --- | --- | --- | --- | --- |
| **Actual BBP $A(n)$ ($\pi$)** | `6` / `4` | **`27`** ($27 \le 608 \le 6438$) | **`45`** (`c = 228`) | `76,070` ($\overline{C} = 24.3424$) | **`363 / 390`** | **`265,948,850`** ($\approx 0.5595$) |
| **Telescoping control $A_*(n)$** | `0` / `0` | `75,855` (`100%`) | `75,855` (`c = 0`) | `234,915` ($\overline{C} = 75.1728$) | `1 / 390` | `21,306,914,708,400` ($\approx 44,827.17$) |
| **Gate 1: Null BBP `4 C(n)`** | `6` / `4` | `75,855` (`100%`) | `75,855` (`c = 4`) | `234,915` ($\overline{C} = 75.1728$) | `1 / 390` | `21,306,914,708,400` ($\approx 44,827.17$) |
| **Gate 2: Wall-C `F(n)`** | `5` / `0` | `25,155` (`33.2%`) | `25,155` (`c = 0`) | `103,215` ($\overline{C} = 33.0288$) | `3 / 390` | `2,308,619,060,650` ($\approx 4,857.06$) |
| **Gate 3: Thue–Morse $\tau_{\mathrm{TM}}$** | `0` / `0` | `10,368` | `10,368` (`c = 0`) | `84,515` ($\overline{C} = 27.0448$) | `8 / 390` | `390,057,617,900` ($\approx 820.63$) |
| **Gate 4: Decaying dipole $D(n)$** | `0` / `0` | `50,514` | `50,514` (`c = 0`) | `172,205` ($\overline{C} = 55.1056$) | `4 / 390` | `9,412,435,453,600` ($\approx 19,802.63$) |

At this finite $r = 3$ diagnostic scale (without claiming unproved asymptotic $\Omega(L^2)$ concentration for $\tau_{\mathrm{TM}}$ or $D$, and treating any random-occupancy comparison on $A$ purely as heuristic context), all five controls exhibit large single-direction concentration at $c_{\mathrm{act}}$ ($\mathcal{V}_{1953} / L_3^2 > 820.63$), whereas actual BBP observes $C(4) = 27$, $\max_c C(c) = 45$, and $\mathcal{V}_{1953} / L_3^2 = 265{,}948{,}850 / 475{,}312{,}500 \approx 0.5595$. Cycle 6 (paired with the scheduled Cycle 6 Strategy Review) compares direct active-direction $C(4)$ bounds against compatible-chord variance $\mathcal{V}_{N_r}$ alongside orthogonal multi-anchor and Padé/Hankel routes.

---

## 6. Reproducible exact-arithmetic checker and receipt

**Checker path:** `/tmp/pi-m4-cycle5-dispersion-20261225/checker_v3.py`
**Checker SHA-256:** `ee84ddb57dee4c7aa4256af25afa7ee624b88531801213ef1b6a72e01ef0ed08`
**Receipt path:** `/tmp/pi-m4-cycle5-dispersion-20261225/receipt_v3.txt`
**Receipt SHA-256:** `665d147c277923de584a20ccdd9a035fb08d7d4be7df4dfa8b4dd5695f8ae690`

```python
#!/usr/bin/env python3
"""Exact rational verification for Research Cycle 5 (v3):
Collision-to-visitation bridge, top-octave `4C` local isomorphism & finite-scale irrational `R_B`
obstruction, Euler-Beta step cancellation, and `5^(2r-1)` chord-slope incidence dispersion.

All arithmetic uses exact Python integers, math.floor on Fraction, and fractions.Fraction (zero
floating-point assertions, and exact equality assertions on every reported diagnostic list, set,
tuple, and dictionary, including exact integer variance numerators M * V_N, discharging I7 & Q1).

Verifies four Cycle 5 outcome groups:
1. Half-order sporadic top-octave pole vanishing & `4C` top-octave local isomorphism (`I5`):
   - Across 3 <= N <= 400 (k = N // 2), verifies exact top-octave {1, 5} mod 8 prime pair count
     (21,625) and the exact ordered 20-tuple list of sporadic vanishing pairs where
     p | F_k(N - p // 8), including (33, 16, 257, 1) where F_16(1) = 0 and 257 does not divide
     den(R_{33,16}^{(A)}).
   - Verifies across r in {1, 2, 3} (N in {3, 78, 1953}, k = N // 2) and every prime
     p in (4N + 3, 8N + 5] with p in {1, 5} mod 8 that p does NOT divide den(R_{N,k}^{(A)} - R_{N,k}^{(4C)}),
     while |R_{N,k}^{(4C)}| <= (1/2) * (4/15)^k and E_{1953}^{(4C)}(256) = 75,855 = comb(390, 2)
     despite 389/389 non-integral lags (16^h - 1) * R_{1953,976}^{(4C)} not in Z.
2. Finite-scale global rational-forcing irrational-sum obstruction R_B(m):
   - At r = 3 (N = 1953, k = 976, L = 390, H = 256), with B = N + L + ceil(log_16(H)) + 2 = 2347,
     R_B(m) = 4C(m) + 16^-B * (A(m) - 4C(m)) has irrational sum 16^-B * pi, exact set equality
     between eligible {1, 5} mod 8 top-octave primes (414) and surviving denominator primes of
     R_{1953,976}^{(A)}, R_{1953,976}^{(4C)}, and R_{1953,976}^{(R_B)} (414/414), and 100% window
     collisions E_{1953}^{(R_B)}(256) = 75,855 (1/256 occupied cell).
3. Exact Euler-Beta step identity & alternating bracketing of 16^N * pi:
   - Across N in {5, 12, 33}, verifies R_{N,k+1} - R_{N,k} equals the closed-form Pochhammer
     Euler-Beta rational sum ((-1)^k * 128^k * k! / 15^(k+1)) * sum_r c_r / prod_{m=N-k}^N (8m + r)
     for all 0 <= k < N (removing all lower-index summands m < N - k), and verifies strict
     alternating bracketing R_{N, 2j} < 16^N * pi (2j <= N) and 16^N * pi < R_{N, 2j+1} (2j+1 <= N)
     across all 0 <= k <= N using a 60-term BBP tail enclosure.
4. Complete floor-rounded 6-model r = 3 (N = 1953, L = 390, M = 3125 = 5^5, T = 394) chord-slope
   incidence diagnostic & certified two-sided collision bridge:
   - Uses mathematical floor math.floor(16^T * tail_T) on all truncated tails (including negative
     null-model tails), verifying separate terminal 5-adic valuations v_5(den(Z_A)) = 6,
     v_5(den(Z_S)) = 0, v_5(den(Z_4C)) = 6, v_5(den(Z_F)) = 5, v_5(den(Z_TM)) = 0,
     v_5(den(Z_D)) = 0, gcd(den(M * Y_N), 5) == 1, pairwise distinctness of x_i mod M, and
     v_5(x_j - x_i) == v_5(j - i) for all 0 <= i < j < 390.
   - Freshly computes (EA_r3, occA_r3) = (608, 190) on R_{1953,976}^{(A)} and certifies 0 undecided
     pairs out of 75,855 against 1/256 under uniform error Delta = 2 * 16^389 * (4/15)^977
     (independently certifying E_pi(256) == EA_r3 == 608), then verifies the two-sided bridge
     C(4) <= EA_r3 == E_pi(256) <= (2K + 1) * (C(4) + L // 2) at K = 14 (27 <= 608 <= 6438).
   - Asserts exact 6-tuples (c_act, C(c_act), (max_C, argmax_c), sum_C, occ_M, M * V_1953) across
     all 6 models inside a single frozen dictionary EXPECTED_CHORD_DIAGNOSTICS.
"""

from fractions import Fraction
import math


EXPECTED_VANISH_EVENTS = [
    (25, 12, 113, 11),
    (33, 16, 257, 1),
    (48, 24, 241, 18),
    (99, 49, 521, 34),
    (103, 51, 701, 16),
    (111, 55, 541, 44),
    (117, 58, 857, 10),
    (120, 60, 541, 53),
    (162, 81, 857, 55),
    (173, 86, 829, 70),
    (270, 135, 1777, 48),
    (279, 139, 2137, 12),
    (301, 150, 1373, 130),
    (313, 156, 2221, 36),
    (314, 157, 1433, 135),
    (329, 164, 1381, 157),
    (342, 171, 1693, 131),
    (362, 181, 2689, 26),
    (369, 184, 1489, 183),
    (382, 191, 2749, 39),
]

EXPECTED_CHORD_DIAGNOSTICS = {
    "A": (4, 27, (45, 228), 76070, 363, 265948850),
    "A_star": (0, 75855, (75855, 0), 234915, 1, 21306914708400),
    "4C": (4, 75855, (75855, 4), 234915, 1, 21306914708400),
    "F": (0, 25155, (25155, 0), 103215, 3, 2308619060650),
    "TM": (0, 10368, (10368, 0), 84515, 8, 390057617900),
    "D": (0, 50514, (50514, 0), 172205, 4, 9412435453600),
}

EXPECTED_V5_DEN_Z = {
    "A": 6,
    "A_star": 0,
    "4C": 6,
    "F": 5,
    "TM": 0,
    "D": 0,
}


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


def compute_F_coeffs(N: int, k: int) -> list[int]:
    comb_k = [((-1) ** j) * math.comb(k, j) for j in range(k + 1)]
    F = [0] * (N + 1)
    acc = 0
    for t in range(N + 1):
        acc = 16 * acc + (comb_k[t] if t <= k else 0)
        F[t] = acc
    return F


def compute_accel_shadow(fn, N: int, k: int) -> Fraction:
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


def rational_collision_count(R: Fraction, L: int, H: int) -> tuple[int, int]:
    P, Q = R.numerator, R.denominator
    residues = []
    cur = P % Q
    for _ in range(L):
        residues.append(cur)
        cur = (cur * 16) % Q
    thresh = Q // H
    E_total = 0
    for h in range(1, L):
        for i in range(L - h):
            diff = abs(residues[i + h] - residues[i])
            if diff <= thresh or (Q - diff) <= thresh:
                E_total += 1
    occupied = len(set((r * H) // Q for r in residues))
    return E_total, occupied


def certify_pi_collision_count(RA: Fraction, L: int, H: int, k: int) -> tuple[int, int]:
    P, Q = RA.numerator, RA.denominator
    residues = []
    cur = P % Q
    for _ in range(L):
        residues.append(cur)
        cur = (cur * 16) % Q
    delta = 2 * (Fraction(16) ** (L - 1)) * (Fraction(4, 15) ** (k + 1))
    inv_H = Fraction(1, H)
    inc, undecided = 0, 0
    for i in range(L):
        for j in range(i + 1, L):
            diff = abs(residues[j] - residues[i])
            circ = Fraction(min(diff, Q - diff), Q)
            if circ + delta <= inv_H:
                inc += 1
            elif circ - delta > inv_H:
                pass
            else:
                undecided += 1
    return inc, undecided


def main() -> None:
    # 1. Sporadic half-order vanishing scan (3 <= N <= 400, k = N // 2) & (33, 16, 257) witness
    total_top_pairs = 0
    vanish_events = []
    for N in range(3, 401):
        k = N // 2
        F = compute_F_coeffs(N, k)
        for p in range(4 * N + 4, 8 * N + 6):
            if is_prime(p) and (p % 8 in (1, 5)):
                total_top_pairs += 1
                if F[N - (p // 8)] % p == 0:
                    vanish_events.append((N, k, p, N - (p // 8)))
    assert total_top_pairs == 21625
    assert vanish_events == EXPECTED_VANISH_EVENTS
    R_33_16 = compute_accel_shadow(bbp_A, 33, 16)
    assert R_33_16.denominator % 257 != 0

    # Top-octave {1, 5} mod 8 local isomorphism R_{N,k}^{(A)} - R_{N,k}^{(4C)} in Z_{(p)} across r=1,2,3
    RA_map = {}
    R4C_map = {}
    elig_top_primes = {}
    for r in (1, 2, 3):
        N = (5 ** (2 * r) - 1) // 8
        k = N // 2
        RA = compute_accel_shadow(bbp_A, N, k)
        R4C = compute_accel_shadow(null_4C, N, k)
        RA_map[r] = RA
        R4C_map[r] = R4C
        diff_den = (RA - R4C).denominator
        assert abs(R4C) <= Fraction(1, 2) * (Fraction(4, 15) ** k)
        elig = [
            p
            for p in range(4 * N + 4, 8 * N + 6)
            if is_prime(p) and (p % 8 in (1, 5))
        ]
        elig_top_primes[r] = elig
        for p in elig:
            assert diff_den % p != 0
            assert (RA.denominator % p == 0) == (R4C.denominator % p == 0)

    non_int_lags_4C_r3 = sum(
        1 for h in range(1, 390) if ((16 ** h - 1) * R4C_map[3]).denominator > 1
    )
    assert non_int_lags_4C_r3 == 389
    assert rational_collision_count(R4C_map[3], 390, 256) == (75855, 1)

    # 2. Finite-scale global rational-forcing irrational-sum obstruction R_B(m) at r = 3
    B_exp = 1953 + 390 + 2 + 2  # 2347 = N + L + ceil(log_16(256)) + 2
    RB_r3 = R4C_map[3] + Fraction(1, 16 ** B_exp) * (RA_map[3] - R4C_map[3])
    elig_r3 = elig_top_primes[3]
    assert len(elig_r3) == 414
    surv_A_r3 = [p for p in elig_r3 if RA_map[3].denominator % p == 0]
    surv_4C_r3 = [p for p in elig_r3 if R4C_map[3].denominator % p == 0]
    surv_RB_r3 = [p for p in elig_r3 if RB_r3.denominator % p == 0]
    assert surv_A_r3 == elig_r3 and surv_4C_r3 == elig_r3 and surv_RB_r3 == elig_r3
    assert rational_collision_count(RB_r3, 390, 256) == (75855, 1)

    # 3. Exact Euler-Beta step identity (0 <= k < N) & alternating brackets across ALL 0 <= k <= N
    for N in (5, 12, 33):
        S_N, tail_60 = compute_prefix_and_tail(bbp_A, N, 60)
        rem_err = Fraction(8, 15 * (16 ** 60))
        pi_lo = S_N + tail_60 - rem_err
        pi_hi = S_N + tail_60 + rem_err
        shadows_N = [compute_accel_shadow(bbp_A, N, k) for k in range(N + 1)]
        for k in range(N):
            term_sum = Fraction(0, 1)
            for s_exp, coeff in [(0, 4), (3, -2), (4, -1), (5, -1)]:
                prod_den = 1
                for m in range(N - k, N + 1):
                    prod_den *= 8 * m + s_exp + 1
                term_sum += Fraction(coeff * (8 ** k) * math.factorial(k), prod_den)
            beta_step = Fraction(((-1) ** k) * (16 ** k), 15 ** (k + 1)) * term_sum
            assert shadows_N[k + 1] - shadows_N[k] == beta_step
        for k in range(N + 1):
            if k % 2 == 0:
                assert shadows_N[k] < pi_lo
            else:
                assert shadows_N[k] > pi_hi

    # 4. Complete floor-rounded 6-model r = 3 (N = 1953, L = 390, M = 3125, T = 394) diagnostic
    N3, k3, L3, M3, T3, H3 = 1953, 976, 390, 3125, 394, 256
    q3 = 5 * M3
    x_pts = [((16 ** i - 1) // 5) % M3 for i in range(L3)]
    assert len(set(x_pts)) == L3
    for j in range(L3):
        for i in range(j):
            assert val_p((x_pts[j] - x_pts[i]) % M3, 5) == val_p(j - i, 5)

    ub_first_moment = sum((L3 - h) * (5 ** val_p(h, 5)) for h in range(1, L3))
    assert ub_first_moment == 234915 <= 5 * L3 * L3

    def Z_from_fn(fn):
        S, tail_T = compute_prefix_and_tail(fn, N3, T3)
        return S + Fraction(math.floor((16 ** T3) * tail_T), 16 ** T3)

    def tm_bit(m: int) -> int:
        return bin(m).count("1") % 2

    # Exact T3-hex-digit floor of fract(16^N3 * tau_TM) and of 16^N3 * theta_D:
    Z_TM = sum(Fraction(15 * tm_bit(N3 + m), 16 ** (m + 1)) for m in range(T3))
    thD = Fraction(1, 5) + sum(
        Fraction(1, (16 ** (kk + 1)) + 1) / (16 ** (10 * kk * kk))
        + Fraction(1, (16 ** (kk + 1)) + 1) / (16 ** (10 * kk * kk + kk + 1))
        for kk in range(1, 18)
    )
    Z_D = Fraction(math.floor((16 ** (N3 + T3)) * thD), 16 ** T3)

    Z_models = {
        "A": (Z_from_fn(bbp_A), 4),
        "A_star": (Z_from_fn(tele_star), 0),
        "4C": (Z_from_fn(null_4C), 4),
        "F": (Z_from_fn(wall_F), 0),
        "TM": (Z_TM, 0),
        "D": (Z_D, 0),
    }

    observed_v5_Z = {name: val_p(Z.denominator, 5) for name, (Z, _) in Z_models.items()}
    assert observed_v5_Z == EXPECTED_V5_DEN_Z

    def chord_tuple(Z: Fraction, c_act: int):
        Y = Z - Fraction(c_act, q3)
        U, D = (M3 * Y).as_integer_ratio()
        assert math.gcd(D, 5) == 1
        b = [((16 ** i * U) // D) % M3 for i in range(L3)]
        C0 = [0] * M3
        for a in range(M3):
            freq = {}
            for i in range(L3):
                v = (b[i] + a * x_pts[i]) % M3
                freq[v] = freq.get(v, 0) + 1
            C0[a] = sum(cnt * (cnt - 1) // 2 for cnt in freq.values())
        sum_C = sum(C0)
        assert sum_C <= ub_first_moment
        M_mul_V = M3 * sum(t * t for t in C0) - sum_C ** 2
        max_a = max(range(M3), key=lambda a: C0[a])
        occ_M = len(set((b[i] + c_act * x_pts[i]) % M3 for i in range(L3)))
        return (c_act, C0[c_act], (C0[max_a], max_a), sum_C, occ_M, M_mul_V)

    observed_diagnostics = {
        name: chord_tuple(Z, c_act) for name, (Z, c_act) in Z_models.items()
    }
    assert observed_diagnostics == EXPECTED_CHORD_DIAGNOSTICS

    # Freshly compute accelerated-shadow and certified pi collision counts at r = 3, K = 14
    EA_r3, occA_r3 = rational_collision_count(RA_map[3], L3, H3)
    E_pi_r3, undecided_pi_r3 = certify_pi_collision_count(RA_map[3], L3, H3, k3)
    assert (EA_r3, occA_r3) == (608, 190)
    assert (E_pi_r3, undecided_pi_r3) == (608, 0)
    K3 = (M3 + H3 - 1) // H3 + 1
    assert K3 == 14
    C4_A = observed_diagnostics["A"][1]
    assert C4_A <= EA_r3 == E_pi_r3 <= (2 * K3 + 1) * (C4_A + L3 // 2)

    print(
        f"PASS: N=3..400 half-order vanishing=20/21625 exact list (incl N=33,k=16,p=257 F_16(1)=0); "
        f"r=1,2,3 A-4C Z_(p) local iso & |R_4C|<=(1/2)(4/15)^k (r=3 4C: 389/389 non-Z lags, E=75855) "
        f"& irrational R_B (B=2347, surv_A=surv_4C=surv_RB=414/414, E=75855); "
        f"N=5,12,33 Euler-Beta step (0<=k<N) & all-order pi brackets (0<=k<=N); "
        f"r=3 certified EA=E_pi=608 (undecided=0, occ_256=190, 27<=608<=6438), v5_Z={observed_v5_Z}, "
        f"floor chord-slope (c,C(c),max_C,sum_C,occ_M,M*V): {observed_diagnostics}."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Verification requires enabled assertions")
    main()
```

```text
PASS: N=3..400 half-order vanishing=20/21625 exact list (incl N=33,k=16,p=257 F_16(1)=0); r=1,2,3 A-4C Z_(p) local iso & |R_4C|<=(1/2)(4/15)^k (r=3 4C: 389/389 non-Z lags, E=75855) & irrational R_B (B=2347, surv_A=surv_4C=surv_RB=414/414, E=75855); N=5,12,33 Euler-Beta step (0<=k<N) & all-order pi brackets (0<=k<=N); r=3 certified EA=E_pi=608 (undecided=0, occ_256=190, 27<=608<=6438), v5_Z={'A': 6, 'A_star': 0, '4C': 6, 'F': 5, 'TM': 0, 'D': 0}, floor chord-slope (c,C(c),max_C,sum_C,occ_M,M*V): {'A': (4, 27, (45, 228), 76070, 363, 265948850), 'A_star': (0, 75855, (75855, 0), 234915, 1, 21306914708400), '4C': (4, 75855, (75855, 4), 234915, 1, 21306914708400), 'F': (0, 25155, (25155, 0), 103215, 3, 2308619060650), 'TM': (0, 10368, (10368, 0), 84515, 8, 390057617900), 'D': (0, 50514, (50514, 0), 172205, 4, 9412435453600)}.
```
