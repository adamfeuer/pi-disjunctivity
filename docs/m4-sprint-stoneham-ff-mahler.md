# M4 Tier-1 Parallel Sprint: Sharp Stoneham Dichotomy, Growing-$S(N)$ Smooth BBP, Carry-Free $\mathbb{F}_q((T^{-1}))$, and $\log 2$ Mahler Subclasses

*Audit date: 2026-12-23.*
*Follow-up to:* [m4-2026-playbook-audit.md](m4-2026-playbook-audit.md) and
[standalone-paper-draft.md §8](standalone-paper-draft.md#8-open-problems-and-frontier-benchmarks).

**Status:** `V` (`PiHexadecimalDisjunctivity`), `IsDisjunctive 2 (Real.log 2)`,
and full non-$2$-automaticity of $\pi$ and $\log 2$ remain **open (`0%`)**.
No Lean files are modified by this Tier-1 record.

---

## Executive Summary

A three-agent parallel Tier-1 sprint investigated:
1. **Option 2 Feasibility (Stoneham & Smooth-BBP Frontier):**
   - **Option 2a (Dependent composite-$g$ Stoneham sums) is FALSE as stated — resolved as a sharp dichotomy:**
     We constructed an explicit 4-term **positive**-integer-weighted counterexample
     $\theta^*$ at $b = 2, g = 247 = 13 \cdot 19$ whose rational BBP partial sums
     $q(247^{6m})$ collapse to **exact integers** for every $m \ge 1$ (verified
     independently mod $13^{12}$ and $19^{12}$), forcing $\ge \frac{246}{247} \approx 99.60\%$
     zero binary digits up to $247^{6m+1}$ and disproving base-2 normality.
     Conversely, **Option 2a'** (positive weighted sums of **prime-power**
     dependent $c_r = p^a$, or arbitrary positive weights under
     `PairwiseMultIndep`) is unconditionally base-$b$ normal—proving that
     `PairwiseMultIndep` in [MultiStonehamNormal.lean](../PiDisjunctivity/Stoneham/MultiStonehamNormal.lean)
     is mathematically sharp between single-prime and composite bases.
   - **Option 2b (Growing-$S(N)$ Smooth BBP) is 100% SOUND and Lean-ready:**
     Unconditional base-$b$ normality and disjunctivity for an **infinite-prime**
     smooth BBP series $\theta_{\mathrm{grow}}(b; y)$ goes through cleanly via
     either **Path II** (adaptive $y(m) \to \infty$, **0 edits** to existing
     files, ~380–450 LOC) or **Path I** (explicit computable
     $y(m) = \max(p_1, \lfloor \log_2\log_2\log_2 m \rfloor)$, ~95 LOC additive
     explicit-constant exports + ~650–800 LOC).
2. **Option 3a (Carry-Free Regime-4 Lemniscate $\theta_{\log,\mathbb{F}_q}$ in $\mathbb{F}_q((T^{-1}))$):**
   Removing carries **does not breach the Regime-4 cliff**. Explicit carry-free
   Wall-C countermodels (including Countermodel **2E**, the carry-free twin of
   $4C(n)$) permanently avoid `1` (`4097/4097` zeros) while *beating*
   $\theta_{\log,\mathbb{F}_2}$'s denominator degree ($4075 > 4065$) and matching
   $186/186$ squarefree top-shell survival. Even golden-ratio Sturmian sequences
   ($p(k) = k + 1$, avoiding `11` and `000`) achieve maximal Cartier span $2^D$.
   Separately, Carlitz degree-indexed $\theta_{\mathrm{deg},\mathbb{F}_q}$ admits
   a 2-line irrationality proof and linear zero-run bound $m < \frac{q}{q-1}N + \log_q N$.
3. **Option 3b (Value-Level $G$-Function / $2$-Mahler Separation for $\log 2$):**
   Padé–Legendre vs. stammering clashes coexist peacefully at $\mu = 2$ (even
   with maximal GCD $g = d_n$, threshold stays $2$), and $H_{\log 2}(2) = 0$ in
   $\mathbb{Q}_2$ is sealed by $Y^*(2) = \frac{1}{3}K_{\mathrm{TM}}(2)$. On the
   positive side, self-contained order-1 $q$-Mahler / infinite-product lower
   bounds and a 15-line arbitrary-intercept Sturmian bound
   $\mu(\xi_{\alpha,\rho}) \ge \frac{1 + \sqrt{1 + 4\lambda(\alpha)}}{2}$
   unconditionally exclude $\log 2$ (and $\pi$) from explicit infinite
   $2$-automatic, $q$-Mahler, and Sturmian families.

---

## 1. Option 2a: Sharp Dichotomy for Weighted Dependent Multi-Prime Stoneham Sums

### 1.1 Explicit Non-Normal Counterexample at $b = 2, g = 247 = 13 \cdot 19$

Consider the 4-term positive integer linear combination of base-2 normal Stoneham constants
$$\theta^* := W_1\,\alpha_{2, 247} + W_2\,\alpha_{2, 247^2} + W_3\,\alpha_{2, 247^3} + W_6\,\alpha_{2, 247^6},$$
with strictly positive integer weights
$$(W_1, W_2, W_3, W_6) = (122018,\; 30016922,\; 3722159091,\; 56088202915006248).$$
Write $W(E) := \sum_{a_r \mid E} W_{a_r}$ (periodic of period $6$) and
$X_j := 247^{5-j} W(j+1)$ for $j \in \{0, 1, 2, 3, 4, 5\}$.

- **Exact resonance identities:**
  - At $p = 13$: $\operatorname{ord}_{13}(2) = 12$ and $247 \equiv 7 \pmod{12}$, so the Teichmüller lift $\omega_{13}(2)^{247^E}$ alternates $\pm\omega_{13}(2)$ with **period $2$**.
  - At $p = 19$: $\operatorname{ord}_{19}(2) = 18$ and $247 \equiv 13 \pmod{18}$ ($13^3 \equiv 1 \pmod{18}$), so $\omega_{19}(2)^{247^E}$ cycles through $\omega_{19}(2)\{1, \eta, \eta^2\}$ ($1 + \eta + \eta^2 = 0$) with **period $3$**.
  - The weights satisfy **both** exact integer systems simultaneously:
    $$X_0 + X_2 + X_4 = X_1 + X_3 + X_5, \qquad X_0 + X_3 = X_1 + X_4 = X_2 + X_5.$$
- **Blockwise exact integer collapse (all $m \ge 1$):**
  Partitioning the rational partial sum $S(6m) = \sum_{E=1}^{6m} W(E) \frac{2^{247^{6m} - 247^E}}{247^E}$ into 6-term blocks $B_r$ ($E = 6(r-1) + j + 1$, $0 \le j \le 5$), at each $p \in \{13, 19\}$ the factor $g^{5-j}$ in $X_j$ shifts the Teichmüller congruence $2^{247^E} \equiv \omega_p(2)^{247^E} \pmod{p^{E+1}}$ uniformly to modulus $p^{(5-j)+(6(r-1)+j+2)} = p^{6r+1}$:
  $$247^{6r} B_r \equiv \omega_p(2)^{247^{6m}} \sum_{j=0}^5 X_j\,\omega_p(2)^{-247^{6(r-1)+j+1}} \equiv 0 \pmod{p^{6r+1}}.$$
  Hence $B_r \in \mathbb{Z}$ (in fact $247 \mid B_r$) for every $r \ge 1$, so **$S(6m) \in \mathbb{Z}$ for all $m \ge 1$** (independently verified mod $13^{12}, 19^{12}$ and blockwise mod $13^7, 19^7$).
- **Disproof of base-2 normality:** For every $m \ge 1$ and every $n \in [247^{6m}, 247^{6m+1} - 1]$, the fractional part $\{2^n \theta^*\}$ equals the pure tail $\sum_{E \ge 6m+1} W(E) / (247^E \cdot 2^{247^E - n}) \in (0, 1/2)$ (first term at $n = 247^{6m+1}-1$ is $\le W_1 / (2 \cdot 247^7) \approx 1.09 \times 10^{-12}$). Thus **all $246 \cdot 247^{6m}$ binary digits** in $[247^{6m}, 247^{6m+1})$ are `0`, forcing $\limsup_{N \to \infty} \frac{1}{N}\#\{n < N : d_n(\theta^*) = 0\} \ge \frac{246}{247} \approx 0.99595 > \frac{1}{2}$.

### 1.2 Sharp Positive Side (2a')

For any $b \ge 2$ and positive integer weights $w_r \ge 1$:
- If every primitive-root class $g_i$ has at least one prime $p \mid g_i$ whose Teichmüller limit $L_p(r)$ is nonzero for all $r$—which holds **unconditionally** whenever every $c_r = p_r^{a_r}$ is a **prime power** coprime to $b$ (for odd $p$, $p^{E_0} - p^E \equiv 0 \pmod{p-1} \implies \omega_p(b)^{p^{E_0} - p^E} = +1$; for $p = 2$ and odd $b$, $2 \mid (2^{E_0} - 2^E)$ for $E \ge 1 \implies (-1)^{2^{E_0} - 2^E} = +1$, so the numerator of $L_p(r)$ is a strictly positive integer with bounded valuation $O(1)$)—or whenever `PairwiseMultIndep c` holds, then $\sum_{r=1}^s w_r \alpha_{b, c_r}$ is **unconditionally base-$b$ normal and disjunctive**.
- **Lean 4 estimate (Target A):** ~160–200 LOC for the $g = 247$ non-normality counterexample + ~250–300 LOC for weighted prime-power dependent Stoneham normality (~430 LOC total).

---

## 2. Option 2b: Infinite-Prime Growing-$S(N)$ Smooth BBP Feasibility

Target: $\theta_{\mathrm{grow}}(b; y) := \sum_{m \ge 1,\, \gcd(m,b) = 1,\, \forall p \mid m,\, p \le y(m)} \frac{1}{m \, b^m}$ for monotone $y(m) \to \infty$.

1. **Non-cancellation survives verbatim:** The smallest coprime prime $p_1 = \min\{p \text{ prime} : p \nmid b\}$ is fixed independent of $N$, so `smallest_prime_no_cancellation` holds unchanged with $n_0 / P_h \le M \le n_0^{|S(N)|}$ ($P_h = p_1^{v_{p_1}(h) + 1}$ independent of $N$ and $y$).
2. **Existing Lean constants are already explicit inside proofs:** `SimultaneousLTE.lean` is 100% explicit; `DivisorBound.lean`, `WeylDifferencing.lean`, and `MultiPrimeExpSum.lean` construct every constant explicitly before hiding them behind `∃ C`. Tracking $s = |S(N)| \le y(N)$ with $\delta = \frac{1}{2s}$, $d = 2s+1$, $\sigma = \frac{1}{4s(s+1)4^s}$ gives $\varepsilon_0 \ge \frac{1}{32 s^4}$ and $\log\log C_W \le 32 s^4 \log 2 + O(\log s)$, so any monotone $y(N) \le (\log\log N)^{1/5}$ (in particular computable $y(N) = \max(p_1, \lfloor \log_2\log_2\log_2 N \rfloor)$) yields $C(N) N^{-\sigma(N)/2} \to 0$ with **zero changes to the underlying mathematical proof in `WeylDifferencing.lean` / `DivisorBound.lean`**.
3. **Two Lean 4 implementation paths (Target B):**
   - **Path II (Zero-edit black-box, ~380–450 LOC):** Uses `incomplete_geom_expSum_power_saving` as a black box via an adaptive threshold sequence $T_k$ to prove $\forall b \ge 2,\,\exists y$ monotone with $y(m) \to \infty$ such that $\theta_{\mathrm{grow}}(b; y)$ is $b$-normal and disjunctive (**0 edits** to existing files).
   - **Path I (Explicit computable $y$, ~750–900 LOC):** Adds ~95 LOC of purely additive explicit-constant exports to `DivisorBound.lean`, `WeylDifferencing.lean`, and `MultiPrimeExpSum.lean` (zero breaking changes) and proves $b$-normality and disjunctivity for explicit $y(m) = \max(p_1, \lfloor \log_2\log_2\log_2 m \rfloor)$.

---

## 3. Option 3a: Carry-Free Regime-4 Wall-C in $\mathbb{F}_q((T^{-1}))$

Exact computations for $\theta_{\log,\mathbb{F}_2} = \sum_{n \ge 1} \frac{1}{P_n(T) T^n}$ ($M = 65{,}536$), $\theta_{\mathrm{deg},\mathbb{F}_2} = \sum_{d \ge 1} \frac{1}{L_d(T) T^d}$, $\Pi_2(T^{-1})$, $\Pi_2^{-1}(T^{-1})$, $\log_C(1)$ ($M = 32{,}768$), and $\theta_{\log,\mathbb{F}_3}$ ($M = 4{,}096$) establish:

1. **Haar-random behavior of $\theta_{\log,\mathbb{F}_2}$:** Hits all $2^k$ words for $k = 1 \dots 12$ ($p(13) = 8191/8192$ at $M=65{,}536$), full linear Hankel ranks ($H_{512} = 511$), exact maximum Cartier span $\dim_{\mathbb{F}_2} W_D = 2^D$ and $\dim W_{\le D} = 2^{D+1}-1$ ($D = 0 \dots 7$), and near-zero cancellation at full shells ($N_{11} = 4094$: $\deg V_{4094} = 4065 / 4094 = 99.292\%$, $186/186$ degree-11 irreducibles surviving).
2. **Carry-free avoiding Wall-C countermodels (verified $N = 4096$):**
   - **2B** ($\theta_{\log,\mathbb{F}_2}^2$, $c_{2m}=1/P_m^2$): zero occurrences of `11`, $\deg L = 4092$, $\deg V = 4072$ ($99.511\%$).
   - **2A** ($c_n^* = 1/P_n + a_{n+1}/T$): $4097/4097$ zeros ($\alpha = 0$), identical $Q \neq T$ Sylow components to $\theta_{\log,\mathbb{F}_2}$, $186/186$ degree-11 irreducibles surviving.
   - **2E (carry-free $4C(n)$):** Explicit finite-memory octave-cancelled squarefree zero-relation with $4097/4097$ zeros ($\alpha = 0$), $\deg L_{4094} = 4094$, **$\deg V_{4094} = 4075$ ($99.536\%$, beating $\theta_{\log,\mathbb{F}_2}$)**, and $186/186$ degree-11 irreducibles surviving.
3. **Proved results & exact obstructions:**
   - **Unconditional top-shell survival (Lemma 1):** $\deg V_{N_d} \ge d I_q(d) = \frac{q-1}{q} N_d - O(\sqrt{N_d})$ for $\theta_{\log,\mathbb{F}_q}$, yet irrationality/transcendence of $\theta_{\log,\mathbb{F}_q}$ remains open (Countermodels 2A/2E show $\deg V_n \sim n \not\Rightarrow$ irrationality; sequential $T^{-n}$ indexing leaves only a $T^{-(d+1)}$ tail gap).
   - **Irrationality + linear zero-run bound for $\theta_{\mathrm{deg},\mathbb{F}_q}$ (Theorem 1):** Using Carlitz's identity $\theta_{\mathrm{deg},\mathbb{F}_q} = \sum_{d \ge 1} \frac{(-1)^d}{L_d(T) T^d}$, $Q_d \theta_{\mathrm{deg},\mathbb{F}_q} - P_d$ has leading degree $-q^{d+1}-1 \to -\infty$, proving irrationality and bounding every zero run `0^m` starting at $N+1$ ($N \ge q^2+1$) by $m < \frac{q}{q-1}N + \log_q N$.
   - **Maximal Cartier span $\not\Rightarrow$ complexity growth (Lemma 3):** Both sparse lacunary series $f_{\mathrm{lac}}$ and the golden-ratio Sturmian sequence ($p(k) = k + 1$, avoiding `11` and `000`) attain the exact maximum Cartier dimensions $\dim W_D = 2^D$ and $\dim W_{\le D} = 2^{D+1}-1$ (verified $D \le 7$). Likewise $\Pi_2^{-1}$ matches $\Pi_2$'s full linear Hankel ranks ($H_{512} = 506$) while having $p(k) = \Theta(k^2)$ and omitting `010, 111`.
   - **Conclusion:** Removing base-$b$ carries does not break the Regime-4 squarefree-prime cliff.

---

## 4. Option 3b: Value-Level $G$-Function / $2$-Mahler Separation for $\log 2$

1. **Provable subclass exclusions (via Marcovecchio 2009 $\mu(\log 2) \le 3.57455391$, elementary shifted-Legendre $\mu(\log 2) \le 4.62210083$, Zeilberger–Zudilin 2020 $\mu(\pi) \le 7.10320534$):**
   - **Order-1 $q$-Mahler & infinite-product lower bounds (Theorems 1–2):** For $D(z) = A(z) D(z^q) + B(z)$ ($D(1/b) \notin \mathbb{Q}$), $\mu(D(1/b)) \ge \frac{q(m(q-1)+r)}{d_B(q-1)+d_A}$; for $D(z) = \prod_{k \ge 0} R(z^{q^k})$ ($R = 1 + c z^m + \cdots$, degree $d$), $\mu(D(1/b)) \ge \frac{m(q-1)}{d}$. Unconditionally excludes $\log 2$ from all lacunary $2^s$-Mahler and constant-fill $(2^s, 1)$-Toeplitz series ($s \ge 2$, all $2$-automatic) and all $d = m$ infinite products ($q \ge 5$; $q = 4$ gives $\mu = 3$ and survives), and excludes $\pi$ for $s \ge 3$ / $q \ge 9$.
   - **Arbitrary-intercept Sturmian lower bound (15-line self-contained proof):** For every irrational slope $\alpha$ ($\lambda(\alpha) = \limsup q_{n+1}/q_n$) and every intercept $\rho$, $\mu(\xi_{\alpha,\rho}) \ge \frac{1 + \sqrt{1 + 4\lambda(\alpha)}}{2}$. Unconditionally excludes $\log 2$ from all arbitrary-intercept Sturmian numbers with $\limsup a_n \ge 10$ (and characteristic Sturmian with $\limsup a_n \ge 3$; $\pi$ for $\limsup a_n \ge 44$ / $\ge 7$).
2. **Sharp negative closures blocking full non-$2$-automaticity:**
   - **Classic $2$-automatic $\mu = 2$ wall:** Thue–Morse, paperfolding, period-doubling, Kempner, Baum–Sweet, and Rudin–Shapiro all lie at $\mu = 2$, surviving every $\mu(\log 2)$ bound.
   - **Padé–Legendre vs. stammering coexistence:** Even with impossibly maximal GCD $g = d_n$, the hybrid Liouville threshold drops only to $2$, so Padé–Legendre and $\tau = 2$ Mahler approximants coexist without contradiction.
   - **$2$-adic $H_{\log 2}(2) = 0$ seal:** In $\mathbb{Q}_2$, $H_{\log 2}(2) = -\log_2(-1) = 0$ yields $3 Y(2) = K(2)$, which is satisfied identically by Thue–Morse $K_{\mathrm{TM}}(z)$ via $Y^*(2) = \frac{1}{3} K_{\mathrm{TM}}(2)$ (verified mod $2^{100}$).
