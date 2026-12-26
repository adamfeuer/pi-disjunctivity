# Multi-shift BBP prefix operators, `1 / 17` non-collapse, and accelerated 5-adic shadow synthesis

**Date:** 2026-12-25 (Research cycle 3 & scheduled Cycle 3 Strategy Review)
**Status:** Standalone Lean module [MultiShiftNonCollapse.lean](../PiDisjunctivity/BBP/MultiShiftNonCollapse.lean) kernel-checked and audited in [Test.lean](../Test.lean) (`10` full-type checks, concrete `M_u ∈ {-1, 0, 15, 4095}` boundary checks including nonempty zero `u = (-16, 1)`, and `10` `#print axioms` guards = `323` repo-wide, strictly `[propext, Classical.choice, Quot.sound]`); exact rational arithmetic checks verified in `/tmp/pi-m4-cycle3-multishift-20261225/checker_v4.py` (SHA-256 `2970399045ecdc86dd242d0a774e8cabfe3ed81179b017d1f96579738c497209`, embedded verbatim in §5).
**Impact on `V` / `PiHexadecimalDisjunctivity`:** **`V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain open.** Importing `Mathlib.Analysis.Real.Pi.Irrational` (`irrational_pi`) into `PiDisjunctivity` establishes a sufficient unconditional non-collapse bound — cofinal visits of `bbpRecurrence (n + 1)` and every nonzero integer multi-shift BBP prefix combination $\sum_{j=0}^{d-1} u_j S_{n+j}^{(A)}$ ($M_u = \sum u_j 16^j \neq 0$) to $(\delta, 1 - \delta)$ for every $\delta < 1/17$ — kernel-separating $A(n)$ on $(1/18, 17/18)$ from Gate-1 $4 C(n)$ ($u = (-1, 1)$, $n \ge 1$) and Gate-2 $F(n)$ ($u = (-1, 0, 0, 1)$, $n \ge 15$). Meanwhile, the decaying-dipole mirror-partner countermodel $(D, D - 4 C)$ retires *cofinal desert-index* ($n \ge 1$) top-octave denominator coprimality without global $c_n \in \mathbb{Q}(n)$ or complementary top-octave residue-class allocation (while sharing top-octave prime $p = 241$ at active non-desert index $n = 40$, leaving all-index coprimality and actual BBP's $\{1, 5\}$ vs. $\{3, 7\} \pmod 8$ top-octave residue partitioning as stronger untested hypotheses). Reconciling Carbon's and Astra's Cycle 3 Strategy Review assessments identifies a concrete cross-route join for Cycle 4: normalized backward-difference shadows $R_{N,k} = (16/15)^k \nabla^k S_N$ at 5-adic anchors $N = (5^{2r} - 1)/8$, $k = \lfloor N/2 \rfloor$.

---

## 1. Multi-shift BBP prefix operators and exact visitation equivalence with `V`

All declarations below live in namespace `PiDisjunctivity` inside [MultiShiftNonCollapse.lean](../PiDisjunctivity/BBP/MultiShiftNonCollapse.lean) and are exported by [PiDisjunctivity.lean](../PiDisjunctivity.lean).

For any window length $d \in \mathbb{N}$ and integer weight vector $u : \mathrm{Fin}\,d \to \mathbb{Z}$, define:
- **Base-16 polynomial multiplier (`bbpMultiShiftMultiplier`):**
  $$M_u := \sum_{j : \mathrm{Fin}\,d} u_j \cdot 16^{j.\mathrm{val}} \in \mathbb{Z}.$$
- **Multi-shift BBP prefix and tail (`bbpMultiShiftPrefix`, `bbpMultiShiftTail`):**
  $$S_n^{[u]} := \sum_{j : \mathrm{Fin}\,d} u_j\,\mathrm{bbpPartialSum}(n + j.\mathrm{val}), \qquad R_n^{[u]} := \sum_{j : \mathrm{Fin}\,d} u_j\,\mathrm{bbpTail}(n + j.\mathrm{val}).$$

1. **Exact prefix-plus-tail split (`bbpMultiShift_split`) and vanishing error (`tendsto_bbpMultiShiftTail`):**
   For every $n \in \mathbb{N}$,
   $$16^n (M_u \pi) = S_n^{[u]} + R_n^{[u]}, \qquad \lim_{n \to \infty} R_n^{[u]} = 0.$$
2. **Exact late open-interval visitation equivalence (`bbpMultiShift_hitsOpenIntervals_late_iff`):**
   Combining `hitsOpenIntervals_late_fract_add_iff_of_tendsto_zero` ([OrbitCriteria.lean](../PiDisjunctivity/OrbitCriteria.lean)) with rational-affine orbit-density invariance `AffineOrbit.hitsOpenIntervals_late_rat_affine_iff` ([AffineOrbit.lean](../PiDisjunctivity/AffineOrbit.lean)), whenever $M_u \neq 0$ (positive or negative, e.g. $u = (-1)$ with $M_u = -1$, whereas nonempty $u = (-16, 1)$ has $M_u = 0$),
   $$\Bigl(\forall a\, b \in \mathbb{R},\ 0 \le a < b \le 1 \implies \forall N \in \mathbb{N},\ \exists n \ge N,\ \operatorname{fract}\!\bigl(S_n^{[u]}\bigr) \in (a, b)\Bigr) \iff V.$$

---

## 2. Sufficient `1 / 17` base-16 irrational non-collapse bound and Gate 1/2 annihilation

1. **Sufficient base-16 irrational non-collapse bound (`irrational_cofinal_fract_mem_Ioo`) and rational two-cycle endpoint (`rat_one_div_seventeen_fract_not_mem_Ioo`):**
   - For **every** irrational real $\beta$ (`Irrational β`), **every** $\delta < 1/17$ (including $\delta \le 0$), and **every** $N \in \mathbb{N}$, there exists $n \ge N$ such that
     $$\operatorname{fract}(16^n \beta) \in (\delta, 1 - \delta).$$
     *Proof sketch:* With $\eta = \max(\delta, 0) \in [0, 1/17)$, if $\operatorname{fract}(16^N \beta) \notin (\eta, 1 - \eta)$, write $16^N \beta = z_0 + e_0$ with $z_0 \in \mathbb{Z}$ and $|e_0| \le \eta$, where $e_0 \neq 0$ by irrationality of $\beta$. Taking the minimal $k = m + 1 \ge 1$ with $16^k |e_0| > \eta$ yields $\eta < 16^{m+1} |e_0| = 16(16^m |e_0|) \le 16 \eta < 16/17 < 1 - \eta$, placing $\operatorname{fract}(16^{N+m+1} \beta) \in (\eta, 1 - \eta) \subseteq (\delta, 1 - \delta)$.
   - *Rational two-cycle witness (`rat_one_div_seventeen_fract_not_mem_Ioo`) and paper-level threshold remarks:* At the rational two-cycle $\beta = 1/17 \in \mathbb{Q}$, $\operatorname{fract}(16^n \cdot \frac{1}{17}) \in \{\frac{1}{17}, \frac{16}{17}\}$ for all $n \in \mathbb{N}$, never entering $(\frac{1}{17}, \frac{16}{17})$. At paper level (not formalized as additional Lean declarations), the same minimal-scaling step applies to any real $\beta \notin \mathbb{Z}[1/2]$ (since $16^N \beta \notin \mathbb{Z}$), making $1/17$ the sharp uniform threshold across all never-eventually-integral real orbits, whereas restricting strictly to *irrational* inputs admits strictly larger constants (e.g., $\delta = 3/50 > 1/17$ forces eventual alternating sign flips satisfying $a_{n+1} = 1 - 16 a_n$, hence $a_n = 1/17 \in \mathbb{Q}$; see §3.1 for the Thue–Morse irrational upper bound $\tau_{\mathrm{TM}}$).
2. **Unconditional cofinal `(δ, 1 - δ)` visits for `bbpRecurrence` and all `M_u ≠ 0` operators (`bbpMultiShiftPrefix_cofinal_mem_Ioo`, `pi_orbit_cofinal_mem_Ioo`, `bbpRecurrence_cofinal_mem_Ioo`):**
   Importing `Mathlib.Analysis.Real.Pi.Irrational` (`irrational_pi`), every $M_u \neq 0$ satisfies $\operatorname{Irrational}(M_u \pi)$, so for every $\delta < 1/17$ and every $N \in \mathbb{N}$:
   $$\exists n \ge N,\ \operatorname{fract}\!\bigl(S_n^{[u]}\bigr) \in (\delta, 1 - \delta), \qquad \exists n \ge N,\ \mathrm{bbpRecurrence}(n + 1) \in (\delta, 1 - \delta).$$
3. **Kernel-checked annihilation of Gate-1 `4 C(n)` and Gate-2 `F(n)` on `(1/18, 17/18)` (`nullBBPFour_shift1_not_mem_Ioo`, `wallCF_shift3_not_mem_Ioo`):**
   - *Gate 1 (`nullBBPFourPartialSumRat`, sum $0$):* For $u = (-1, 1)$ ($M_u = 15 \neq 0$), $0 < S_m^{(4C)} < \frac{1}{2(8m+9)} < \frac{1}{18}$ for all $m \ge 1$ implies $|S_{n+1}^{(4C)} - S_n^{(4C)}| < \frac{1}{18}$, so $\operatorname{fract}(S_{n+1}^{(4C)} - S_n^{(4C)}) \notin (\frac{1}{18}, \frac{17}{18})$ (and hence avoids $(\delta, 1 - \delta)$ for every $1/18 \le \delta < 1/17$) for **all** $n \ge 1$.
   - *Gate 2 (`wallCFPartialSumRat`, sum $32/21$):* For $u = (-1, 0, 0, 1)$ ($M_u = 4095 \neq 0$), `two_mul_wallCFPartialSumRat` gives $S_{n+3}^{(F)} - S_n^{(F)} = 390 \cdot 16^{n+1} + (E_n - E_{n+3})$ with $390 \cdot 16^{n+1} \in \mathbb{Z}$ and $|E_m| \le \frac{1}{36}$ for all $m \ge 15$, so $\operatorname{fract}(S_{n+3}^{(F)} - S_n^{(F)}) \notin (\frac{1}{18}, \frac{17}{18})$ for **all** $n \ge 15$ (and for $0 \le n \le 120$ in `checker_v4.py`).

---

## 3. 4-Gate boundary analysis: Thue–Morse irrational threshold and decaying-dipole mirror pair

1. **Base-16 symmetric-hole survivor hierarchy ($\frac{1}{17} < \frac{16}{257} < \tau_{\mathrm{TM}} < \frac{271}{4352}$):**
   While $\delta = 1/17$ is the smallest symmetric hole radius avoided by a never-eventually-integral real orbit ($(0F)^\infty$), periodic phase-slip starting values $x_L = \frac{16^{2L+1} - 16}{17(16^{2L+1} - 1)} \to \frac{1}{17}$ with period $(0F)^L 0$ achieve maximum orbit distance to $\mathbb{Z}$ (realized at the $0.F0(0F)^{L-1}\ldots_{16}$ rotation) equal to
   $$m_L := \max_{0 \le n < 2L+1} \operatorname{dist}(16^n x_L, \mathbb{Z}) = \frac{1}{16} - \frac{x_L}{256} \xrightarrow{L \to \infty} \frac{271}{4352} = \frac{1}{16} - \frac{1}{256 \cdot 17}.$$
   As identified during the independent Cycle 3 Strategy Review (`01a2ab2d-4598-7132-a631-c8a2e91a8359`) and verified with exact 60-hex-digit rational enclosures in `checker_v4.py`, $\frac{271}{4352}$ is **not** the infimum over unrestricted irrational orbits: period-doubled $(00FF)^\infty$ ($x = 1/257$) achieves maximum orbit distance $\frac{16}{257}$, and the Thue–Morse series over $\{0, F\}$,
   $$\tau_{\mathrm{TM}} := 15 \sum_{m=0}^\infty \frac{\mathrm{tm}(m)}{16^{m+1}} \qquad (\mathrm{tm}(0) = 0,\ \mathrm{tm}(2m) = \mathrm{tm}(m),\ \mathrm{tm}(2m+1) = 1 - \mathrm{tm}(m)),$$
   satisfies $\frac{1}{17} < \frac{16}{257} < \tau_{\mathrm{TM}} < \frac{271}{4352}$, is irrational, and obeys $\operatorname{dist}(16^n \tau_{\mathrm{TM}}, \mathbb{Z}) \le \tau_{\mathrm{TM}}$ for **all** $n \in \mathbb{N}$ (leaving the matching lower bound $\inf_{\beta \notin \mathbb{Q}} \limsup_{n \to \infty} \operatorname{dist}(16^n \beta, \mathbb{Z}) = \tau_{\mathrm{TM}}$ open as a paper/desubstitution question):
   - *Irrationality of $\tau_{\mathrm{TM}}$:* Because $\mathrm{tm}(2m+1) = 1 - \mathrm{tm}(2m)$, $\mathrm{tm}$ is neither eventually $0$ nor eventually $1$, so $\tau_{\mathrm{TM}} \in \mathbb{Q}$ iff $\mathrm{tm}$ has a minimal eventual period $q \ge 1$ ($\mathrm{tm}(n + q) = \mathrm{tm}(n)$ for all $n \ge M$). If $q = 2r$ is even, $\mathrm{tm}(n + r) = \mathrm{tm}(2n + 2r) = \mathrm{tm}(2n) = \mathrm{tm}(n)$ for $n \ge M$, contradicting minimality of $q$. If $q = 2r + 1$ is odd, then for $n \ge M$, $\mathrm{tm}(n) = \mathrm{tm}(2n) = \mathrm{tm}(2n + q) = \mathrm{tm}(2(n + r) + 1) = 1 - \mathrm{tm}(n + r)$; for $r = 0$ this is impossible, while for $r \ge 1$ iterating twice gives $\mathrm{tm}(n + 2r) = \mathrm{tm}(n)$ with $1 \le 2r < q$, again contradicting minimality.
   - *All-shifts upper bound $\operatorname{dist}(16^n \tau_{\mathrm{TM}}, \mathbb{Z}) \le \tau_{\mathrm{TM}}$:* Let $\tau(n) := \operatorname{fract}(16^n \tau_{\mathrm{TM}}) = 15 \sum_{m=0}^\infty \mathrm{tm}(n + m) 16^{-(m+1)}$, so $1 - \tau(n) = 15 \sum_{m=0}^\infty (1 - \mathrm{tm}(n + m)) 16^{-(m+1)}$. Define the $0$-normalized binary tail $w^{(n)}(m) := \mathrm{tm}(n + m) \oplus \mathrm{tm}(n)$ ($w^{(n)}(0) = 0$) and $\sigma(n) := 15 \sum_{m=0}^\infty w^{(n)}(m) 16^{-(m+1)} \in (0, \frac{1}{16})$. When $\mathrm{tm}(n) = 0$, $\tau(n) = \sigma(n) < \frac{1}{2}$; when $\mathrm{tm}(n) = 1$, $1 - \tau(n) = \sigma(n) < \frac{1}{2}$; hence $\operatorname{dist}(16^n \tau_{\mathrm{TM}}, \mathbb{Z}) = \sigma(n)$ for all $n \ge 0$, with $\sigma(0) = \tau_{\mathrm{TM}}$ and $w^{(0)} = 01101001\ldots$. We prove $w^{(n)} \le_{\mathrm{lex}} w^{(0)}$ for all $n \in \mathbb{N}$ by strong induction on $n$: the case $n = 0$ is trivial; for even $n = 2k > 0$, $w^{(2k)}(2j) = w^{(k)}(j)$ and $w^{(2k)}(2j+1) = 1 - w^{(k)}(j)$, so $w^{(2k)} = \Phi(w^{(k)})$ under the strictly $\le_{\mathrm{lex}}$-order-preserving morphism $\Phi(0) = 01, \Phi(1) = 10$, giving $w^{(2k)} = \Phi(w^{(k)}) \le_{\mathrm{lex}} \Phi(w^{(0)}) = w^{(0)}$; for odd $n = 2k + 1$, indices $m = 1, 2$ of $w^{(2k+1)}$ correspond to $2(k+1)$ and $2(k+1)+1$, which always have opposite Thue–Morse bits ($\mathrm{tm}(2(k+1)+1) = 1 - \mathrm{tm}(2(k+1))$), forcing $(w^{(2k+1)}(0), w^{(2k+1)}(1), w^{(2k+1)}(2)) \in \{001, 010\} <_{\mathrm{lex}} 011 = (w^{(0)}(0), w^{(0)}(1), w^{(0)}(2))$. Since no $w^{(n)}$ is eventually all-$1$s, base-$16$ evaluation preserves $\le_{\mathrm{lex}}$, yielding $\operatorname{dist}(16^n \tau_{\mathrm{TM}}, \mathbb{Z}) = \sigma(n) \le \sigma(0) = \tau_{\mathrm{TM}}$ for every $n \in \mathbb{N}$.
2. **Decaying-dipole mirror-partner countermodel $(D(n), D(n) - 4 C(n))$ — exact scope ($n \ge 1$ desert indices vs. all-index coprimality and $\{1, 5\}$ vs. $\{3, 7\} \pmod 8$ BBP partition, Gate 4 boundary):**
   Define $D(0) = \frac{1}{5}$ and $D(10 k^2) = D(10 k^2 + k + 1) = \frac{1}{16^{k+1} + 1} \to 0$ ($k \ge 1$), with $D(j) = 0$ elsewhere, and define its mirror partner $D_{\mathrm{mir}}(n) := D(n) - 4 C(n)$ (`y_0 = 0` on both).
   - At $n = 0$, $S_0^{(D)} = \frac{1}{5}$ and $S_0^{(D_{\mathrm{mir}})} = \frac{1}{5} - \frac{4}{105} = \frac{17}{105} \in (0, \frac{1}{6})$, so both already avoid $[\frac{1}{3}, 1)$ at $n = 0$ (while sharing the prime $5 \in (3, 7]$). At completion $n = 10 k^2 + k + 1$ ($k \ge 1$), $\frac{16^{k+1}}{16^{k+1} + 1} + \frac{1}{16^{k+1} + 1} = 1 \in \mathbb{Z}$, while during $[10 k^2, 10 k^2 + k]$ the active perturbation lies in $(0, \frac{1}{16})$, keeping $\operatorname{fract}(S_n^{(D)}) \in [\frac{1}{5}, \frac{1}{5} + \frac{1}{16})$.
   - Both $D$ and $D_{\mathrm{mir}}$ converge to the same irrational sum $\frac{1}{5} + \sum_{k=1}^\infty 16^{-(10k^2 + k + 1)}$. For all $n \ge 1$, $S_n^{(D)} - S_n^{(D_{\mathrm{mir}})} = S_n^{(4C)} \in (0, \frac{1}{40})$ keeps **both** $\operatorname{fract}(S_n^{(D)})$ and $\operatorname{fract}(S_n^{(D_{\mathrm{mir}})})$ inside $(\frac{1}{6}, \frac{4}{15})$; combined with $n = 0$, both orbits permanently avoid $[\frac{1}{3}, 1)$ for all $n \ge 0$.
   - *Exact hypothesis retired vs. stronger untested hypotheses:* Across every positive desert index $n \ge 1$ with $n \notin \bigcup_{k \ge 1} [10 k^2, 10 k^2 + k]$, $\operatorname{den}(S_n^{(D)}) = 5$ has no primes in $(4n + 3, 8n + 7]$ whereas $\operatorname{den}(S_n^{(D_{\mathrm{mir}})})$ is divisible by every prime $p \in (4n + 3, 8n + 7]$ (`105` positive desert indices verified across $1 \le n \le 114$). Thus $(D, D_{\mathrm{mir}})$ retires **cofinal positive desert-index top-octave denominator coprimality without global $c_n \in \mathbb{Q}(n)$ or complementary top-octave residue-class support on both components**. By contrast, on the actual BBP pair $(A, A - 4 C)$, no multiple $2p$ of an odd prime $p > 4n + 3$ can occur up to $8n + 7$ ($2p \ge 8n + 10$), so top-octave primes $p \in (4n + 3, 8n + 7]$ partition strictly into **$p \equiv 1, 5 \pmod 8$ dividing $\operatorname{den}(S_n^{(A)})$** versus **$p \equiv 3, 7 \pmod 8$ dividing $\operatorname{den}(S_n^{(A - 4C)})$** for every $n \ge 1$ (verified across $1 \le n \le 30$ in `checker_v4.py`, e.g. $p = 13$ vs. $p = 11$ at $n = 1$). Meanwhile, $(D, D_{\mathrm{mir}})$ fails *all-index* top-octave coprimality at active non-desert index $n = 40$ ($k = 2$, $16^3 + 1 = 4097 = 17 \cdot 241$ with $241 \in (163, 327]$ and $8 \cdot 30 + 1 = 241$), where $241 S_{40}^{(D)} \equiv 17^{-1} \equiv 156 \pmod{241}$ and $241 S_{40}^{(4C)} \equiv 4 \cdot 16^{10} \equiv 177 \pmod{241}$, so $p = 241$ divides **both** denominators ($\gcd = 20485 = 5 \cdot 17 \cdot 241$). All-index top-octave coprimality and complementary $\{1, 5\}$ vs. $\{3, 7\} \pmod 8$ residue-class allocation remain stronger untested hypotheses.
   - Simultaneously, because the sum $\theta_D$ is irrational and $D(n) \to 0$, $S_n^{(D)}$ still visits $(\frac{1}{18}, \frac{17}{18})$ cofinally for every $M_u \neq 0$ (`{'id': 114, 'shift1': 6, 'shift3': 6}` over $1 \le n \le 114$), confirming that individual fixed-multiplier non-collapse does not imply `V`.

---

## 4. Cycle 3 Strategy Review synthesis: accelerated 5-adic initialized shadows (paper pilot for Cycle 4)

In the scheduled Cycle 3 Strategy Review, Carbon's pre-Astra provisional Rank 1 (choosing polynomial multi-shift weights $u$ to cancel leading Borel–Laplace moments of `bbpTail`) and Astra's independent Rank 1 (`01a2ab2d-4598-7132-a631-c8a2e91a8359`) converged on the same operator family, with Astra identifying the explicit binomial specialization $u_j = (-1)^{k-j} \binom{k}{j}$ ($0 \le j \le k$, $M_u = (16 - 1)^k = 15^k$):
$$R_{N,k} := \left(\frac{16}{15}\right)^k \nabla^k S_N = \frac{16^k}{15^k}\,\mathrm{bbpMultiShiftPrefix}\,(k + 1)\,u\,(N - k) \qquad (0 \le k \le N).$$

At paper level (verified concretely at $r = 2 \implies N = 78, k = 39, L = 15$ in `checker_v4.py`, not yet kernel-formalized in Lean):
1. **Contiguous linear-window exponential shadow:** Using $\mathrm{bbpTail}\,m = \int_0^1 \frac{x^{8m+8} P(x)}{16 - x^8}\,dx$ ($0 \le P(x) = 4 - 2x^3 - x^4 - x^5 \le 4$ on $[0, 1]$) and $\nabla^k(x^{8N+8}) = (-1)^k x^{8(N-k)+8}(1 - x^8)^k$, for $k = \lfloor N/2 \rfloor$ ($N - k + 1 \ge k$) the inequality $y(1 - y) \le 1/4$ gives
   $$|16^N \pi - R_{N,k}| \le b_N := \left(\frac{4}{15}\right)^{k+1},$$
   so for all contiguous shifts $0 \le t \le L := \lfloor N/5 \rfloor$, $|16^{N+t} \pi - 16^t R_{N,k}| \le 16^t b_N = e^{-\Omega(N)}$ without any separate $B_{N,t} \pmod 1$ error.
2. **Exact $5^{2r+k} D_N$ denominator factorization vs. conditional 5-adic grid cardinality $G_N$ at $N = (5^{2r} - 1)/8$:**
   - Every term $A(m)$ has $v_2(\operatorname{den}(A(m))) \le 1$, so $v_2(\operatorname{den}(S_m)) \le 1$ (since $16^{m-j}$ clears $2$ for all $j < m$) and therefore $16^k = 2^{4k}$ clears $2$ completely in $R_{N,k} = (16/15)^k \nabla^k S_N$ for every $k \ge 1$. Because $8N + 1 = 5^{2r}$ is the unique pole through $N$ with $v_5 \ge 2r$ (appearing only in the $j = 0$ term of $\nabla^k S_N$) and $15^{-k} = 3^{-k} 5^{-k}$ adds $k$ factors of $5$, the reduced denominator of $R_{N,k}$ factors as
     $$Q_N := \operatorname{den}(R_{N,k}) = 5^a D_N, \qquad a = 2r + k = v_5(Q_N) = -v_5(R_{N,k}), \qquad \gcd(D_N, 10) = 1.$$
   - Because $\operatorname{ord}_{5^a}(16) = 5^{a-1}$ ($16 - 1 = 3 \cdot 5$), the kernel of $\langle 16 \rangle \to (\mathbb{Z}/D_N\mathbb{Z})^\times$ inside $(\mathbb{Z}/Q_N\mathbb{Z})^\times \cong (\mathbb{Z}/5^a\mathbb{Z})^\times \times (\mathbb{Z}/D_N\mathbb{Z})^\times$ has exact conditional 5-adic complete-period grid cardinality (distinct from the modulus $5^a$ itself):
     $$G_N = 5^{\max(0,\ a - 1 - v_5(\operatorname{ord}_{D_N}(16)))}.$$
     Every *prime* divisor $p \mid D_N$ satisfies $p \le 8N + 7 = 5^{2r} + 6$ and $p \notin \{2, 5\}$ (whereas *prime powers* dividing $D_N$ can exceed $8N + 7$ because $15^{-k}$ introduces $3^k$; e.g., at $r = 2, N = 78, k = 39$, `checker_v4.py` verifies $v_3(D_{78}) = 43$ with $3^{43} > 631$). Crucially, for every prime power $p^e \parallel D_N$, $\operatorname{ord}_{p^e}(16) \mid p^{e-1}(p - 1)$ with $p \neq 5$, so $v_5(\operatorname{ord}_{p^e}(16)) \le v_5(p - 1)$ depends only on $p - 1$ and is independent of $e$. Moreover, no odd prime $p \le 5^{2r} + 6$ can satisfy $5^{2r} \mid (p - 1)$ (as $p - 1$ is even, which would force $p \ge 2 \cdot 5^{2r} + 1 > 5^{2r} + 6$ for $r \ge 1$), giving the non-asymptotic bound $v_5(\operatorname{ord}_{D_N}(16)) \le \max_{p \mid D_N} v_5(p - 1) \le 2r - 1 \le \log_5(8N + 7)$ and hence **$G_N \ge 5^k$ unconditionally for every $r \ge 1$** ($G_{78} = 5^{40} \ge 5^{39} > 16^{15}$ verified at $r = 2$).
3. **Boundary-thickened exceptional grid-start bound and telescoping control $A_*(n)$ (mandatory Gate 1/2 check):**
   - For $A_*(n) = \frac{16}{8n+1} - \frac{1}{8n+9}$ ($S_m^* = 16^{m+1} - \frac{1}{8m+9}$), at $N = (5^{2r} - 1)/8$ we have $8(N - 1) + 9 = 5^{2r}$ in the $j = 1$ term $-k S_{N-1}^*$ of $\nabla^k S_N^*$, and $5^{2r} \equiv 25 \text{ or } 65 \pmod{80}$ forces $k = \lfloor (5^{2r} - 1)/16 \rfloor \equiv \pm 1 \pmod 5$ for every $r \ge 1$. Thus $\operatorname{den}(R_{N,k}^*) = 5^{2r+k} D_N^*$ with $\gcd(D_N^*, 10) = 1$ ($a = 43$ at $N = 78, k = 39$) while shadowing an exact integer orbit.
   - *Cylinder-boundary transfer correction and asymptotic quantifiers:* As `A_*` directly illustrates at even $k$ (e.g., $r = 3 \implies N = 1953, k = 976$, and concretely verified at $(N, k) \in \{(4, 2), (8, 4), (12, 6)\}$ in `checker_v4.py`), $R_{N,k}^* = 16^{N+1} - (16/15)^k \int_0^1 x^{8(N-k)+8}(1 - x^8)^k\,dx < 16^{N+1}$ lies strictly below an integer, so $\operatorname{fract}(R_{N,k}^*)$ has leading hexadecimal digit `F` whereas the shadowed integer orbit has digit `0`. Consequently, transferring real-orbit avoidance of a non-empty word of fixed positive length $w \ge 1$ across $L = \lfloor N/5 \rfloor$ digits to the translated $1/G_N$-grid of $R_{N,k}$ requires enlarging each avoiding length-$L$ cylinder (width $16^{-L}$) by $b_N = (4/15)^{k+1}$ on both sides on $\mathbb{R}/\mathbb{Z}$, yielding at most
     $$\left(1 + 2 \cdot 16^L b_N + \frac{16^L}{G_N}\right)(1 - 16^{-w})^{\lfloor L/w \rfloor}$$
     for the proportion of $G_N$-grid starts compatible with real-orbit avoidance. Both boundary losses decay exponentially at $L = \lfloor N/5 \rfloor, k = \lfloor N/2 \rfloor$ since $16^{2/5}(4/15) = (262144/759375)^{1/5} < 1$ and $16^{2/5}/5 = (256/3125)^{1/5} < 1$ (via $G_N \ge 5^k$): **for every fixed $w \ge 1$, there exists $c_w > 0$ such that this proportion is at most $e^{-c_w N}$ for all sufficiently large $r$** (when $L < w$ the product can exceed $1$, while the empty word $w = 0$ is trivial).
   - *Downstream collision diagnostic scale and shadow prerequisite:* At $r = 2$ ($N = 78, L = 15$), $H = 16^{\lfloor \log_{16} L \rfloor} = 1$ makes every pair trivially satisfy $\| \cdot \| \le H^{-1}$; thus $r \ge 3$ ($N = 1953, k = 976, L = 390, H = 256$ at $r = 3$) is the first discriminating anchor for the Priority 2 lag-decomposed collision diagnostic $E_N(H)$ comparing $A(n)$ against $A_*(n)$ (noting that any analogous accelerated-window comparison on piecewise dipole or other countermodels requires first establishing a justified growing-order shadow estimate for that model).

---

## 5. Reproducible exact arithmetic checker and receipt

Frozen Python 3 script `/tmp/pi-m4-cycle3-multishift-20261225/checker_v4.py` (SHA-256 `2970399045ecdc86dd242d0a774e8cabfe3ed81179b017d1f96579738c497209`) and output receipt `/tmp/pi-m4-cycle3-multishift-20261225/receipt_v4.txt` (SHA-256 `379e3486e7b5f4c453bd465c038b02f705d8fe59fba50891f604131b6d9f5e30`, exit `0`):

```text
PASS: 65 non-dyadic 1/17 checks & Thue-Morse hierarchy 1/17 < 16/257 < tau_TM < 271/4352 (m_L = 1/16 - x_L/256) verified; 120 Gate-1 shift-1 & 121 Gate-2 shift-3 annihilations; A(n) (1/18,17/18) hits {'id': 105, 'shift1': 102, 'shift3': 107} & BBP {1,5} vs {3,7} mod 8 partition (n=1..30); (D, D-4C) n=0..114 avoidance (< 1/3) & n=1..114 (105 desert indices, n=40 gcd=20485 with p=241, hits {'id': 114, 'shift1': 6, 'shift3': 6}); R_{78,39} Q=5^43*D_78 (gcd(D_78,10)=1, v_3(D_78)=43, G_78=5^40>=5^39>16^15), even-k A_* boundary crossing, & 16 shifts t=0..15 (< 1/50000) verified.
```

For durable reproducibility independent of `/tmp`, the exact source of `checker_v4.py` is preserved below:

```python
#!/usr/bin/env python3
"""Exact rational verification for Research Cycle 3 & Cycle 3 Strategy Review (v4):
Multi-shift BBP operator non-collapse, 1/17 non-dyadic boundary & Thue-Morse irrational survivor,
Gate-1 / Gate-2 rational-orbit annihilation, actual BBP {1,5} vs. {3,7} mod 8 top-octave prime
partition vs. decaying-dipole mirror-partner desert-index (n >= 1) and active-index (n = 40, p = 241)
scope, and accelerated 5-adic BBP shadow R_{N,k} = (16/15)^k nabla^k S_N at N = 78, k = 39
(including odd coprime cofactor D_78 with v_3(D_78) = 43, exact grid G_78 = 5^40 >= 5^39, and
even-k cylinder-boundary crossing on the telescoping control A_*).

All arithmetic uses exact Python integers and fractions.Fraction (zero floating-point predicates).

Checks:
1. Non-dyadic boundary 1/17 & Thue-Morse irrational survivor hierarchy:
   - For n = 0..64, fract(16^n * (1/17)) is in {1/17, 16/17}, never entering (1/17, 16/17).
   - Verifies 1/17 < 16/257 < tau_lo < tau_hi < 271/4352, where 16/257 is realized by periodic (00FF)^inf,
     [tau_lo, tau_hi] is the exact 60-hex-digit rational bracket of the irrational Thue-Morse series
     tau_TM = 15 * sum_{m>=0} tm(m) * 16^(-m-1) (with max_{0 <= n < 40} dist(16^n * tau_TM, Z) <= tau_hi),
     and for periodic (0F)^L 0 starting values x_L = (16^(2L+1) - 16) / (17 * (16^(2L+1) - 1)) -> 1/17,
     the maximum orbit distance to Z is m_L = max_{0 <= n < 2L+1} dist(16^n * x_L, Z) = 1/16 - x_L/256,
     converging to 271/4352 (L = 2..7).
2. Multi-shift operator S_n^[u] = sum_{j=0}^{d-1} u_j S_{n+j} for u in [(1,), (-1, 1), (-1, 0, 0, 1)]
   (multipliers M_u in {1, 15, 4095}, all nonzero):
   - Gate 1 (4C(n)): at u = (-1, 1) (M_u = 15), fract(S_{n+1}^(4C) - S_n^(4C)) never enters
     (1/18, 17/18) across 1 <= n <= 120.
   - Gate 2 (F(n)): at u = (-1, 0, 0, 1) (M_u = 4095), fract(S_{n+3}^(F) - S_n^(F)) never enters
     (1/18, 17/18) across 0 <= n <= 120 (complementing the Lean proof for all n >= 15).
   - Actual BBP A(n): for every u in [(1,), (-1, 1), (-1, 0, 0, 1)], fract(S_n^[u]) enters
     (1/18, 17/18) across 1 <= n <= 120 with exact deterministic counts {'id': 105, 'shift1': 102, 'shift3': 107}.
3. Decaying Dipole & Mirror-Partner Countermodel (D(n), D_mir(n) = D(n) - 4C(n)) vs. Actual BBP Partition:
   - Actual BBP pair (A, A - 4C) across 1 <= n <= 30: every top-octave prime p in (4*n + 3, 8*n + 7]
     with p % 8 in {1, 5} divides den(S_n^(A)) and not den(S_n^(A - 4C)), whereas every such prime with
     p % 8 in {3, 7} divides den(S_n^(A - 4C)) and not den(S_n^(A)).
   - On (D, D_mir): at n = 0, S_0^(D) == 1/5 and S_0^(D_mir) == 17/105 < 1/6 < 1/3 (both avoid [1/3, 1)
     at n = 0 while sharing prime 5); across 1 <= n <= 114, S_n^(D) - S_n^(D_mir) == S_n^(4C) in (0, 1/40),
     BOTH fract(S_n^(D)) and fract(S_n^(D_mir)) lie strictly inside (1/6, 4/15) (avoiding [1/3, 1) for all
     n >= 0), at all 105 desert indices n >= 1 outside active blocks [10*k^2, 10*k^2 + k], den(S_n^(D)) == 5
     while den(S_n^(D_mir)) is divisible by every prime p in (4*n + 3, 8*n + 7], whereas at active index
     n = 40 (k = 2, 16^3 + 1 = 17 * 241), p = 241 in (163, 327] divides BOTH denominators (gcd == 20485);
     yet D(n) enters (1/18, 17/18) under id, shift1, shift3 with exact counts {'id': 114, 'shift1': 6, 'shift3': 6}.
4. Strategy-Review Join Pilot — Accelerated 5-adic shadow R_{N,k} = (16/15)^k nabla^k S_N at r = 2 (N = 78, k = 39):
   - Verifies Q_78 = den(R_{78,39}) = 5^43 * D_78 with gcd(D_78, 10) == 1, v_3(D_78) == 43 (3^43 > 631 = 8*78 + 7,
     while max_{p | D_78} p <= 631), v_5(ord_{D_78}(16)) == 2 <= 2*2 - 1, and conditional 5-adic complete-period
     grid cardinality G_78 = 5^(43 - 1 - 2) = 5^40 >= 5^39 > 16^15 (and gcd(D^*_78, 10) == 1 with v_5 == 43 on A_*).
   - Verifies even-k cylinder-boundary crossing on A_* for (N_ev, k_ev) in [(4, 2), (8, 4), (12, 6)].
   - Verifies rigorous rational tail enclosure |16^(78+t) * pi - 16^t * R_{78,39}| <= 16^t * (4/15)^40 < 1 / 50000
     across 0 <= t <= 15.
"""

from fractions import Fraction
import math


def bbp_A(j: int) -> Fraction:
    return (
        Fraction(4, 8 * j + 1)
        - Fraction(2, 8 * j + 4)
        - Fraction(1, 8 * j + 5)
        - Fraction(1, 8 * j + 6)
    )


def tele_A_star(j: int) -> Fraction:
    return Fraction(16, 8 * j + 1) - Fraction(1, 8 * j + 9)


def null_4C(j: int) -> Fraction:
    return (
        Fraction(4, 8 * j + 1)
        - Fraction(4, 8 * j + 2)
        - Fraction(2, 8 * j + 3)
        - Fraction(4, 8 * j + 4)
        - Fraction(1, 8 * j + 5)
        - Fraction(1, 8 * j + 6)
        + Fraction(1, 2 * (8 * j + 7))
    )


def wall_F(j: int) -> Fraction:
    t_curr = Fraction(16, (8 * j + 1) * (8 * j + 5))
    t_next = Fraction(1, (8 * j + 9) * (8 * j + 13))
    return Fraction(1, 2) * (t_curr - t_next - null_4C(j) / 4 + null_4C(j + 1) / 4)


def dipole_fermat_decay(j: int) -> Fraction:
    if j == 0:
        return Fraction(1, 5)
    for k in range(1, 12):
        ak = 10 * k * k
        rk = k + 1
        if j == ak or j == ak + rk:
            return Fraction(1, (16 ** rk) + 1)
    return Fraction(0, 1)


def prefix_table(fn, max_n: int) -> list[Fraction]:
    out = []
    acc = Fraction(0, 1)
    for j in range(max_n + 1):
        acc = 16 * acc + fn(j)
        out.append(acc)
    return out


def fract_rat(q: Fraction) -> Fraction:
    return q - math.floor(q)


def dist_int(q: Fraction) -> Fraction:
    f = fract_rat(q)
    return f if f <= Fraction(1, 2) else Fraction(1, 1) - f


def is_prime(p: int) -> bool:
    if p < 2:
        return False
    for d in range(2, int(math.isqrt(p)) + 1):
        if p % d == 0:
            return False
    return True


def tm_bit(m: int) -> int:
    return bin(m).count("1") % 2


def val_p(m: int, p: int) -> int:
    v = 0
    while m % p == 0:
        m //= p
        v += 1
    return v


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


def main() -> None:
    # 1. Non-dyadic boundary 1/17 & Thue-Morse hierarchy 1/17 < 16/257 < tau_TM < 271/4352
    q17 = Fraction(1, 17)
    for n in range(65):
        f = fract_rat((16 ** n) * q17)
        assert f in (Fraction(1, 17), Fraction(16, 17))

    q_00ff = Fraction(15 * 16 + 15, (16 ** 4) - 1)  # 0.00FF00FF..._16 = 1/257
    assert q_00ff == Fraction(1, 257)
    assert max(dist_int((16 ** n) * q_00ff) for n in range(4)) == Fraction(16, 257)

    M_tm = 60
    tau_lo = sum(Fraction(15 * tm_bit(m), 16 ** (m + 1)) for m in range(M_tm))
    tau_hi = tau_lo + Fraction(1, 16 ** M_tm)
    acc_0F_0 = Fraction(271, 4352)
    assert Fraction(1, 17) < Fraction(16, 257) < tau_lo < tau_hi < acc_0F_0

    for n in range(40):
        rem_lo = sum(Fraction(15 * tm_bit(n + m), 16 ** (m + 1)) for m in range(M_tm))
        rem_hi = rem_lo + Fraction(1, 16 ** M_tm)
        d_hi = max(
            rem_hi if rem_hi <= Fraction(1, 2) else 1 - rem_lo,
            rem_lo if rem_lo <= Fraction(1, 2) else 1 - rem_hi,
        )
        assert d_hi <= tau_hi

    for L in range(2, 8):
        x_L = Fraction(16 ** (2 * L + 1) - 16, 17 * ((16 ** (2 * L + 1)) - 1))
        assert abs(x_L - Fraction(1, 17)) < Fraction(1, 16 ** (2 * L))
        m_L = max(dist_int((16 ** n) * x_L) for n in range(2 * L + 1))
        assert m_L == Fraction(1, 16) - x_L / 256
        assert abs(m_L - acc_0F_0) < Fraction(1, 16 ** (2 * L))

    # 2. Multi-shift operator separation: A(n) vs. Gate-1 4C(n) and Gate-2 F(n)
    max_n = 135
    SA = prefix_table(bbp_A, max_n)
    S4C = prefix_table(null_4C, max_n)
    SF = prefix_table(wall_F, max_n)
    SA_mir = [SA[j] - S4C[j] for j in range(max_n + 1)]

    lo18, hi18 = Fraction(1, 18), Fraction(17, 18)

    for n in range(1, 121):
        f4c = fract_rat(S4C[n + 1] - S4C[n])
        assert not (lo18 < f4c < hi18)

    for n in range(0, 121):
        ff = fract_rat(SF[n + 3] - SF[n])
        assert not (lo18 < ff < hi18)

    hits_A = {}
    for name, u in [("id", [1]), ("shift1", [-1, 1]), ("shift3", [-1, 0, 0, 1])]:
        M_u = sum(u[j] * (16 ** j) for j in range(len(u)))
        assert M_u != 0
        cnt = sum(
            1
            for n in range(1, 121)
            if lo18 < fract_rat(sum(u[j] * SA[n + j] for j in range(len(u)))) < hi18
        )
        hits_A[name] = cnt
    assert hits_A == {"id": 105, "shift1": 102, "shift3": 107}

    # 3. Actual BBP {1, 5} vs. {3, 7} mod 8 top-octave partition & Decaying Dipole (D, D - 4C)
    for n in range(1, 31):
        for p in range(4 * n + 4, 8 * n + 8):
            if is_prime(p):
                if p % 8 in (1, 5):
                    assert SA[n].denominator % p == 0 and SA_mir[n].denominator % p != 0
                else:
                    assert p % 8 in (3, 7)
                    assert SA_mir[n].denominator % p == 0 and SA[n].denominator % p != 0

    active_intervals = [(10 * k * k, 10 * k * k + k) for k in range(1, 12)]
    SD = prefix_table(dipole_fermat_decay, 125)
    SD_mir = prefix_table(lambda j: dipole_fermat_decay(j) - null_4C(j), 125)
    assert SD[0] == Fraction(1, 5) and SD_mir[0] == Fraction(17, 105) < Fraction(1, 6) < Fraction(1, 3)

    desert_checked = 0
    for n in range(1, 115):
        assert SD[n] - SD_mir[n] == S4C[n]
        assert Fraction(0, 1) < S4C[n] < Fraction(1, 40)
        in_active = any(lo <= n <= hi for lo, hi in active_intervals)
        if not in_active:
            desert_checked += 1
            assert SD[n].denominator == 5
            for p in range(4 * n + 4, 8 * n + 8):
                if is_prime(p):
                    assert SD_mir[n].denominator % p == 0
                    assert SD[n].denominator % p != 0
        fD = fract_rat(SD[n])
        fD_mir = fract_rat(SD_mir[n])
        assert Fraction(1, 6) < fD < Fraction(4, 15)
        assert Fraction(1, 6) < fD_mir < Fraction(4, 15)
    assert desert_checked == 105

    g40 = math.gcd(SD[40].denominator, SD_mir[40].denominator)
    assert 163 < 241 <= 327 and g40 == 20485 == 5 * 17 * 241

    hits_D = {}
    for name, u in [("id", [1]), ("shift1", [-1, 1]), ("shift3", [-1, 0, 0, 1])]:
        cnt_D = sum(
            1
            for n in range(1, 115)
            if lo18 < fract_rat(sum(u[j] * SD[n + j] for j in range(len(u)))) < hi18
        )
        hits_D[name] = cnt_D
    assert hits_D == {"id": 114, "shift1": 6, "shift3": 6}

    # 4. Accelerated 5-adic shadow R_{78, 39} = (16/15)^39 nabla^39 S_78 (and telescoping control A_*)
    N5, k5 = 78, 39
    S_star = prefix_table(tele_A_star, 100)
    nabla_A = sum(((-1) ** j) * math.comb(k5, j) * SA[N5 - j] for j in range(k5 + 1))
    nabla_star = sum(((-1) ** j) * math.comb(k5, j) * S_star[N5 - j] for j in range(k5 + 1))
    R_A = (Fraction(16, 15) ** k5) * nabla_A
    R_star = (Fraction(16, 15) ** k5) * nabla_star
    assert val_p(R_A.denominator, 5) == 43 and val_p(R_star.denominator, 5) == 43

    D_78 = R_A.denominator // (5 ** 43)
    D_star_78 = R_star.denominator // (5 ** 43)
    assert math.gcd(D_78, 10) == 1 and math.gcd(D_star_78, 10) == 1
    assert val_p(D_78, 3) == 43 and (3 ** 43) > 8 * N5 + 7

    rem_D = D_78
    ord_D78 = 1
    for p in range(3, 8 * N5 + 8, 2):
        if rem_D % p == 0:
            cnt_p = 0
            while rem_D % p == 0:
                rem_D //= p
                cnt_p += 1
            ord_D78 = math.lcm(ord_D78, fast_ord_16_prime_power(p, cnt_p))
    assert rem_D == 1
    e5_D78 = val_p(ord_D78, 5)
    G78_exp = max(0, 43 - 1 - e5_D78)
    assert e5_D78 == 2 <= 2 * 2 - 1 and G78_exp == 40 >= k5 and (5 ** G78_exp) > (16 ** 15)

    for N_ev, k_ev in [(4, 2), (8, 4), (12, 6)]:
        nabla_ev = sum(((-1) ** j) * math.comb(k_ev, j) * S_star[N_ev - j] for j in range(k_ev + 1))
        R_star_ev = (Fraction(16, 15) ** k_ev) * nabla_ev
        assert R_star_ev < 16 ** (N_ev + 1)
        assert int(16 * fract_rat(R_star_ev)) == 15

    rem_err = Fraction(8, 15 * (16 ** 30))
    for t in range(16):
        tail_30 = sum(bbp_A(N5 + t + r) / (16 ** r) for r in range(1, 31))
        diff_mid = (SA[N5 + t] + tail_30) - (16 ** t) * R_A
        err_upper = abs(diff_mid) + rem_err
        bound = (16 ** t) * (Fraction(4, 15) ** (k5 + 1))
        assert err_upper <= bound < Fraction(1, 50000)

    print(
        f"PASS: 65 non-dyadic 1/17 checks & Thue-Morse hierarchy 1/17 < 16/257 < tau_TM < 271/4352 (m_L = 1/16 - x_L/256) verified; "
        f"120 Gate-1 shift-1 & 121 Gate-2 shift-3 annihilations; "
        f"A(n) (1/18,17/18) hits {hits_A} & BBP {{1,5}} vs {{3,7}} mod 8 partition (n=1..30); "
        f"(D, D-4C) n=0..114 avoidance (< 1/3) & n=1..114 ({desert_checked} desert indices, n=40 gcd={g40} with p=241, hits {hits_D}); "
        f"R_{{78,39}} Q=5^43*D_78 (gcd(D_78,10)=1, v_3(D_78)=43, G_78=5^{G78_exp}>=5^39>16^15), even-k A_* boundary crossing, & 16 shifts t=0..15 (< 1/50000) verified."
    )


if __name__ == "__main__":
    main()
```

*Scope of kernel certificates vs. paper synthesis and finite checks:* Lean kernel certification applies specifically to the ten public theorems in `PiDisjunctivity/BBP/MultiShiftNonCollapse.lean` (`bbpMultiShift_split`, `tendsto_bbpMultiShiftTail`, `bbpMultiShift_hitsOpenIntervals_late_iff`, `irrational_cofinal_fract_mem_Ioo`, `rat_one_div_seventeen_fract_not_mem_Ioo`, `bbpMultiShiftPrefix_cofinal_mem_Ioo`, `pi_orbit_cofinal_mem_Ioo`, `bbpRecurrence_cofinal_mem_Ioo`, `nullBBPFour_shift1_not_mem_Ioo`, and `wallCF_shift3_not_mem_Ioo`). By contrast, the general non-dyadic real-orbit `1/17` observation and the `δ = 3/50` irrational improvement in §2.1, the Thue–Morse irrationality and all-shifts upper-bound proof in §3.1, the decaying-dipole mirror-partner desert-vs.-active and `{1, 5}` vs. `{3, 7} mod 8` partition analysis in §3.2, and the boundary-thickened accelerated 5-adic shadow derivation ($G_N \ge 5^k$) in §4 are paper-level results backed by exact rational arithmetic checks at the stated finite ranges (`0 ≤ n ≤ 114`, `1 ≤ n ≤ 30`, `n = 40`, and `r = 2, N = 78, k = 39, 0 ≤ t ≤ 15`), and make no claim of proving `V`.
