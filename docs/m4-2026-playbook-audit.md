# M4 Tier-1 Audit: Testing the 2026 Proof Playbook Against the Cycles 1–9 Obstruction Map

*Audit date: 2026-12-23.*
*Inputs audited:* [math-strategy-2026-proof-playbook.md](math-strategy-2026-proof-playbook.md)
tested against [m4-non-shadow-obstructions.md](m4-non-shadow-obstructions.md),
[m4-multiprime-bbp-dynamics.md](m4-multiprime-bbp-dynamics.md),
[m4-mahler-separation.md](m4-mahler-separation.md),
[m4-global-rigidity-collapse.md](m4-global-rigidity-collapse.md),
[m4-adelic-wall-c.md](m4-adelic-wall-c.md), and
[standalone-paper-draft.md](standalone-paper-draft.md).

**Status:** `V` (`PiHexadecimalDisjunctivity`), `IsDisjunctive 2 (Real.log 2)`,
and non-automaticity of $\pi$ and $\log 2$ remain **open (`0%`)**. No Lean files
are modified by this Tier-1 pure-math audit.

---

## Executive Verdict

Across four parallel Tier-1 tracks auditing every mathematical mechanism in
[math-strategy-2026-proof-playbook.md](math-strategy-2026-proof-playbook.md),
the verdict on testing the late-2026 theorems as scratch-branch axioms is
**unanimously negative**:

> **Do NOT create an `exp/2026-axioms` Lean branch for Schanuel, $p$-adic
> Schanuel, Grothendieck/André Period Conjectures, effective $abc$, Vojta's
> Conjecture, or ERH/GRH.** Positing any combination of them as axioms yields
> **zero** conditional implications toward $\pi \notin 3 + K_w$,
> `IsDisjunctive 2 (Real.log 2)`, or non-automaticity of $\pi$ / $\log 2$. Every
> route fractures purely mathematically before reaching base-$b$ digits and is
> sealed by existing Cycles 1–9 countermodels ($K_w$, $\xi_{\mathrm{TM}}$,
> $4C(n)$, $F(n)$).

At the same time, the audit establishes **three sharp new quantitative/structural
facts** that tighten the project's obstruction map and pinpoint the exact
remaining targets:
1. **Unconditional near-squarefreeness kills effective $abc$ on Wall C:** For
   every Wall-C orbit with $v_{n+1} \mid \operatorname{lcm}(1, \dots, cn + O(1))$
   and $\log v_{n+1} = \lambda n + o(n)$,
   $\log\operatorname{rad}(v_{n+1}) / \log v_{n+1} = 1 - O(n^{-1/2}) \to 1$
   unconditionally (exact $q_{abc} \approx 0.37\text{–}0.45 \ll 1$), rendering
   effective $abc$ automatically satisfied and vacuous.
2. **Exact asymptotic reach of the Cycle 5 `Stoneham/` smooth-BBP engine:**
   Pushing fixed-$S$ smooth BBP to slowly growing prime sets $S(N)$ hits exact
   asymptotic ceilings: $|S(N)| \ll (\log\log N)^{1/3}$ with the current
   pointwise divisor bound in `DivisorBound.lean`,
   $|S(N)| \le \log_2\log N - \log_2\log\log N - \omega(1)$ with optimal
   $L^2$-averaged elementary Weyl differencing, and at most
   $|S(N)| \ll (\log N / \log\log N)^{1/3}$ even under Bourgain–Demeter–Guth
   MVT—all exponentially below the dense-prime regime $|S(N)| \sim N/\log N$.
3. **Carry-free function-field Wall-C reproduces the exact Regime-4 cliff:**
   In $\mathbb{F}_q((T^{-1}))$, Christol + Wade immediately prove
   non-automaticity of Carlitz $\tilde{\pi}$ and $\log_C(1)$, yet several
   natural Carlitz $\pi$-analogs (including $\Pi_q^{-1}$ for every $q \ge 2$)
   are **provably non-disjunctive**, while the carry-free dense-prime BBP toy
   $\theta_{\log,\mathbb{F}_q} = \sum_{n \ge 1} \frac{1}{P_n(T) T^n}$ satisfies
   $\deg L_N = N$ ($\rho_{\mathrm{BBP}} = 1$) at every full degree shell and
   reproduces the exact squarefree-prime cliff without carries.

---

## Consolidated Fracture Table

| Track / Playbook Mechanism | Target(s) Tested | Countermodel Seal | Exact First Unsupported Implication | Minimal Missing Bridge Lemma |
| --- | --- | --- | --- | --- |
| **1. Schanuel ($\mathbb{C}, \mathbb{C}_2$), GPC/AGPC, Tensor Rank** | (a) $\pi \notin 3 + K_w$<br>(b) $\pi, \log 2 \notin \mathcal{M}_2$<br>(c) $2$-adic $H(16)$ at $z=16$ | $\mu_w$-a.e. $\xi \in 3 + K_w$ is alg. indep. of $\overline{\mathbb{Q}}(e, \log p, \mathcal{P}^{\mathrm{exp}})$ with $\mu = 2, w_d = d$; $K_{\mathrm{TM}}(z)$ satisfies $(-255)Y^*(16) = 16(H(16)-K_{\mathrm{TM}}(16))$ in $\mathbb{Z}_2$ | (a) Digit omission forces a finite algebraic/exponential/motivic relation.<br>(b) $H(1/16)=D(1/16)$ gives $D$ a motive or joint finite $(\theta,\sigma_2)$-rank.<br>(c) $2$-automatic $K$ makes $Y(16)$ a $2$-Mahler value. | Value-level differential–Mahler disjointness ($H(\alpha) \neq D(\alpha)$ despite $\theta \circ \sigma_2 = 2\,\sigma_2 \circ \theta$); or Archimedean-to-$2$-adic coupling ($y_n \in [0,1)$) + hybrid $\exp_2$/Mahler independence. |
| **2. Effective $abc$ & Vojta's Conjecture** | (a) $\pi \notin 3 + K_w$<br>(b) Subspace non-automaticity<br>(c) Wall-C orbits / carries $P_n(16)$ | $3 + (K_w \cap \mathrm{Bad})$ has full $\dim_H$; $\xi_{\mathrm{TM}}$ satisfies stammering $S$-unit inequalities ($\delta' = 1/2$); Wall-C has $\operatorname{rad}(v_{n+1}) = v_{n+1}^{1-O(n^{-1/2})}$ ($q_{abc} \approx 0.4$) | Replacing $\alpha \in \overline{\mathbb{Q}}$ by transcendental $\pi, \log 2$ in a $\overline{\mathbb{Q}}$-divisor $D$; or expecting $v_{n+1}$ to have large prime-power defect. | Transcendental Subspace Theorem for mixed-Tate periods (failing on $\xi_{\mathrm{TM}}$); or Bailey–Crandall Hypothesis A itself. |
| **3. ERH/GRH, Stepanov / Behrend / Theta-Lifts, Growing $S(N)$** | $\log 2$ ($c_n = 1/(n+1)$) and $\pi$ ($A(n)$) across Regime-4 cliff | $4C(n)$ shares $\pi$'s exact top-octave $1 \bmod 4$ Sylow components and beats $\pi$'s height ($8n > 6n$); $F(n)$ is CM with height $8n$; altered seeds on $\log 2$ preserve $1/(n+1)$ and Sylow tower | Single-prime order/character bounds transfer to dynamic $\Theta(N/\log N)$-prime product sums of length $N \asymp \log M_N \ll (\log M_N)^2$; or non-multiplicative conductor $M_N \approx e^{cN}$ admits $\sqrt{M_N}$-length Stepanov/theta-lift chains. | Irrationality-sensitive global cross-shell decoupling separating $\log 2$ and $\pi$ from $4C(n)$ and $F(n)$ at $L = O(1)$ and $e_p = 1$. |
| **4. Function Fields ($\mathbb{F}_q((T^{-1}))$) & Fractal Rigidity (Shmerkin/Wu, Baker–Banaji)** | (a) Carlitz $\tilde{\pi}, \theta_{\log,\mathbb{F}_q}$<br>(b) $e^{i\pi}=-1$ pushforward & base-$16 \cap$ base-$5$ Cantor intersection | $\Pi_q^{-1}$ is provably non-disjunctive ($\forall q \ge 2$); $f^{-1}(\overline{\mathbb{Q}}) \cap (3+K_w)$ has $\mu_w$-measure $0$; $\dim_H X_{16,1} + \dim_H X_{5,1} - 1 \approx 0.838 > 0$ | Christol's carry-free Frobenius transfers to base-$16$ carries; or $\mu_w$-a.e. nonlinear Fourier decay / dimension intersection bounds constrain a single point $\pi$. | Pointwise (non-measure-theoretic) period rigidity excluding $\pi \in 3 + X_w$, or superlinear complexity on carry-free $\theta_{\log,\mathbb{F}_q}$. |

*Note on remaining Playbook §1.2 items (BSD, Geometric Langlands, Murmurations):*
BSD relates algebraic ranks of elliptic curves $E/\mathbb{Q}$ to $L(E,1)$, and
Geometric Langlands concerns sheaves on $\operatorname{Bun}_G$; neither supplies
any mechanism touching base-$b$ digit avoidance, $K_w$, $\xi_{\mathrm{TM}}$,
$4C(n)$, or $F(n)$.

---

## Track-by-Track Key Findings

### Track 1: Schanuel, $p$-Adic Schanuel, Period Conjectures & Tensor Rank

1. **Cardinality & typicality seal Target 1 ($\pi \notin 3 + K_w$):** The field
   generated by all exponential-logarithmic numbers and motivic/exponential
   periods is countable, whereas $3 + K_w$ ($\dim_H \ge \log_{16}(13) \approx 0.9251$)
   is uncountable with atomless Bernoulli measure $\mu_w$. By
   Kleinbock–Lindenstrauss–Weiss (2004), Host (1995), Hochman–Shmerkin (2015),
   and Baker–Banaji (2025), $\mu_w$-a.e. $\xi \in 3 + K_w$ matches every
   algebraic-independence consequence of Schanuel/GPC/AGPC for $\pi$, has
   optimal $\mu(\xi) = 2$ and $w_d(\xi) = d$ ($\forall d$), and is normal in
   every non-power-of-$2$ base.
2. **No motive on $2$-Mahler functions seals Target 2 ($\pi, \log 2 \notin \mathcal{M}_2$):**
   By Adamczewski–Dreyfus–Hardouin (2021), every non-rational $2$-Mahler
   function $D(z)$ is differentially hypertranscendental and carries no motive.
   Assuming $\pi = D(1/16)$ introduces only $\mathbb{Q}(-1)$ ($\dim G_{\mathrm{mot}} = 1$),
   satisfying Schanuel and GPC/AGPC identically; no exponential or motivic
   contradiction arises.
3. **$2$-adic $Y(16)$ absorption seals Target 3 (Cycle 6's $H(16)$):** Even if
   $K(z)$ is $2$-Mahler, $Y(z) = \frac{z}{1-16z}(H(z) - K(z))$ is **provably
   non-$2$-Mahler** (since $H$ is a non-rational $G$-function and $2$-Mahler
   functions form a $\mathbb{Q}(z)$-algebra), and $v_2(Y(16)) = v_2(\frac{2}{15}\cdot 16) = 5$
   so $Y(16) \neq 0$ unconditionally. Plugging $K_{\mathrm{TM}}(z)$ into the
   exact BBP $H(z)$ produces $Y^*(z) \in \mathbb{Z}_{(2)}[[z]]$ satisfying the
   identical $2$-adic relation $(-255)Y^*(16) = 16(H(16) - K_{\mathrm{TM}}(16))$
   (failing only Archimedean boundedness $y_n^* \in [0,1)$). Upgrading Brumer /
   Fuchs–Pham via $p$-adic Schanuel to $\operatorname{tr.deg}_{\mathbb{Q}}\mathbb{Q}(\log_2\alpha_1,\dots,\log_2\alpha_5) = 5$
   neither couples $y_n \in [0,1)$ into $\mathbb{Z}_2$ nor yields hybrid
   $\exp_2$/Mahler independence.
4. **Tensor / matrix-multiplication rank:** Strassen/interpolation-determinant
   rank methods require a closed finite-rank functional/algebraic module.
   $K_w$ has full generic Hankel rank, and $\theta \circ \sigma_2 = 2\,\sigma_2 \circ \theta$
   forces $\operatorname{rank}_{\sigma_2}(H) = \infty$ and $\operatorname{rank}_\theta(D) = \infty$.

### Track 2: Effective $abc$ & Vojta's Conjecture

1. **Transcendence mismatch seals Cantor exclusion and Subspace non-automaticity:**
   Vojta's Main Conjecture and Schmidt's Subspace Theorem require divisors $D$
   defined over $\overline{\mathbb{Q}}$. In Adamczewski–Bugeaud (2007),
   $\alpha \in \overline{\mathbb{Q}}$ is essential so the hyperplane
   $\alpha x_1 - \alpha x_2 - x_3 = 0$ is $\overline{\mathbb{Q}}$-defined and
   obeys the product formula. Replacing $\alpha$ by a transcendental fails on
   $\xi_{\mathrm{TM}} \in 3 + K_w$, which generates linearly independent
   stammering $S$-unit vectors $\mathbf{x}_k = (16^{2^{k+1}}, 16^{2^k}, p_k)$
   satisfying the exact Subspace inequality with exponent $-\delta' = -1/2$.
   Exponentiating $q_k \pi - p_k \approx 0$ or $q_k \log 2 - p_k \approx 0$
   produces transcendental terms (not $abc$ triples), and even for
   $\log 3 / \log 2$ exponential height blowup yields only doubly exponential
   bounds $3^{-\varepsilon q_k}$.
2. **Unconditional near-squarefreeness seals Wall-C orbits:** For any Wall-C
   orbit with $v_{n+1} \mid L_{n+1} = \operatorname{lcm}(1, \dots, cn + O(1))$
   and $\log v_{n+1} = \lambda n + o(n)$ ($\lambda = 6$ for $\pi$, $8$ for
   $4C, F$), every prime $p > \sqrt{cn + O(1)}$ divides $v_{n+1}$ at most once,
   so
   $$0 \le \log\frac{v_{n+1}}{\operatorname{rad}(v_{n+1})} \le \psi(cn + O(1)) - \theta(cn + O(1)) = O(\sqrt{n}) \implies \frac{\log\operatorname{rad}(v_{n+1})}{\log v_{n+1}} = 1 - O(n^{-1/2}) \to 1.$$
   Hence for every rational target $a/b$, $\operatorname{rad}(u_{n+1} \cdot b v_{n+1} \cdot (b u_{n+1} - a v_{n+1})) \ge v_{n+1}^{1 - O(n^{-1/2})}$,
   making effective $abc$ automatically satisfied. Exact rational checks confirm
   $q_{abc}(u, v-u, v)$ averages $\approx 0.37$ ($\pi$), $0.39$ ($4C$), $0.36$
   ($F$), and $0.42$ ($\log 2$), and $q_{abc}(v P_n, u, N_n) \approx 0.43$
   ($\pi$) vs. $0.38$ ($F$).

### Track 3: ERH/GRH, Stepanov/Behrend Techniques & the Smooth-BBP Cliff

1. **Scale mismatch + Cycle-9 filter seal ERH/GRH:** Under ERH/GRH,
   $\operatorname{ord}_p(b) \ge p / \psi(p)$ for almost all $p$, and short
   character-sum thresholds drop to $H > (\log q)^{2+\varepsilon}$. However, the
   top-octave squarefree modulus is $M_N \approx e^{cN}$, so the entire Weyl sum
   has length $N \asymp \log M_N \ll (\log M_N)^2$ (with plateaus $L = O(1)$).
   Decisively, ERH holds simultaneously for $A(n)$, $4C(n)$, and $F(n)$: since
   $4C(n)$ shares $\pi$'s exact top-octave $1 \bmod 4$ Sylow components
   $y_{n+1}^{(4C,p)} = y_{n+1}^{(A,p)} = \{4 \cdot 16^n / p\}$ and beats $\pi$'s
   exponential height ($8n$ vs. $6n$), no argument factoring through
   $\operatorname{ord}_p(b)$, prime distributions, or single-prime/shell
   character sums can separate $A(n)$ from $4C(n)$ or $F(n)$.
2. **Quantitative ceiling of growing-$S(N)$ smooth BBP:** Letting
   $S(N) = \{p \le y(N) : p \nmid b\}$, $s = |S(N)|$, on plateaus $L \ge N^\theta$
   ($\theta \to 1^-$) with $M_j \le N^s$ and Weyl degree $d \ge s+1$, the
   Theorem A log-saving is $\le (\log N)/2^s$. Comparing with divisor losses
   yields three exact tiers:
   - *Current Cycle 5 Lean pointwise bound (`DivisorBound.lean`):* $|S(N)| \ll (\log\log N)^{1/3}$ (or $(\log\log N)^{1/2}$ if $M_j \asymp N^s$).
   - *Optimal elementary $L^2$-averaged Weyl differencing:* $|S(N)| \le \log_2\log N - \log_2\log\log N - \omega(1)$.
   - *BDG / Wooley MVT replacement ($2^{1-d} \to \frac{1}{2d(d-1)}$):* $|S(N)| \ll (\log N / \log\log N)^{1/3}$.
   - *Hard Regime-4 walls:* Plateaus collapse subpolynomially once $y/\log N \to \infty$, and squarefree primes $p > \sqrt{N}$ ($e_p = 1$) kill LTE polynomialization completely ($e_p - d s_p' \le 0$ for all $d \ge 1$).
3. **Stepanov / Behrend / automorphic-weight fracture:** Sparse subsequences
   $n \in \mathcal{B}$ do not eliminate cumulative intermediate kicks and still
   suffer $100\%$ anti-phase-locking on $4C(n)$ and $F(n)$ (which avoid for
   *all* $n \ge 1$). Non-negative weights cannot cancel avoiding orbits;
   oscillating weights cancel even $y_n \equiv 0$. Alpöge's $\sqrt{X}$-length
   theta-lift chain uses multiplicativity in $n$ of $\Lambda(n)\chi(n)$ at fixed
   conductor, whereas $n \mapsto e(m y_{n+1})$ is non-multiplicative in $n$ with
   exponentially growing conductor $M_N \approx e^{cN}$ ($\sqrt{M_N} \approx e^{cN/2} \gg N$).

### Track 4: Function Fields ($\mathbb{F}_q((T^{-1}))$) & Fractal Rigidity

1. **Function-field / Carlitz reality check:**
   - *Proved:* Christol's Theorem + Wade (1941) immediately yield
     non-$q$-automaticity of $\Pi_q, e_C(1), \log_C(1)$—precisely because
     $\times T \bmod \mathbb{F}_q[T]$ is **carry-free** (making Frobenius
     $F(f)=f^q$ additive with $\mathbb{F}_q$-linear Cartier operators). Note
     that the analogy *inverts* on algebraic irrationals (all $q$-automatic and
     provably non-disjunctive in $\mathbb{F}_q((T^{-1}))$, never automatic in
     $\mathbb{R}$).
   - *Provably non-disjunctive analogs:* $\Pi_q(T^{-1})$ for $q \ge 3$ vanishes
     off multiples of $q-1$; by Firicel (2010/2013), the reciprocal
     $\Pi_q^{-1}(T^{-1}) = \prod_{j=1}^\infty (1 - T^{-(q^j-1)})$ has zero
     entropy ($p(k) = O(k)$ for $q \ge 3$, $\Theta(k^2)$ for $q = 2$) and is
     **provably non-disjunctive for every $q \ge 2$**.
   - *Exact Regime-4 reproduction without carries:* For the carry-free dense-prime
     BBP toy $\theta_{\log,\mathbb{F}_q} = \sum_{n=1}^\infty \frac{1}{P_n(T) T^n}$,
     the exact identity $\sum_{k \mid m} k I_q(k) = q^m$ gives
     $$\deg \operatorname{lcm}\{P \in \mathbb{F}_q[T]^+ : 1 \le \deg P \le d\} = \sum_{m=1}^d q^m = \frac{q^{d+1} - q}{q - 1} = N$$
     at every full degree shell—reproducing critical $\rho_{\mathrm{BBP}} = 1$
     (up to $\frac{q}{q-1} > 1$ mid-shell), $O(1)$ plateaus, and $e_P = 1$
     squarefree irreducibles even with zero carries. Disjunctivity of
     $\Pi_2, \log_C(1), e_C(1), \theta_{\log,\mathbb{F}_q}$ remains open.
2. **Nonlinear pushforwards & Furstenberg–Shmerkin–Wu thresholds:**
   - *Measure-to-point gap:* Polynomial Fourier decay of nonlinear pushforwards
     $f_*\mu_w$ (Mosquera–Shmerkin 2018; Baker–Banaji 2025; Algom–Rodriguez
     Hertz–Wang 2024/2026) yields $\mu_w$-a.e. normality of $f(x)$, but
     $f^{-1}(\overline{\mathbb{Q}}) \cap (3+K_w)$ has $\mu_w$-measure $0$, so
     $-1 \in e^{i(3+K_w)}$ and $1 \in \tan((3+K_w)/4)$ are trivial atomic events.
   - *Two-base dimension failure:* By Shmerkin (2019) and Wu (2019), even if
     $\pi$ omitted a digit in both base $16$ and base $5$ (cf. Zudilin 2024),
     $$\dim_H(X_{16,1}) + \dim_H(X_{5,1}) - 1 = \log_{16}(15) + \log_5(4) - 1 \approx 0.83808 > 0$$
     ($0.60765 > 0$ with base $3$). Driving the intersection dimension to $0$
     requires $\dim_H(F_b) < 1 - \log_{16}(15) \approx 0.02328$.

---

## Revised Actionable Roadmap

With the 2026-axiom scratch-branch hypothesis cleanly settled (no prototype
warranted), forward progress splits into **three sharp, non-redundant options**:

1. **Tier-2 Lean (Guaranteed, high-value library & paper advance):**
   - **Option 1A — Formalize the missing Reduction Atlas + Comparator isolation (`Stage 1`):**
     Add `PiDisjunctivity/ReductionAtlas.lean` (zero custom axioms) formalizing
     Cantor/closed-$\times 16$-invariant exclusion, weak-$*$ empirical-measure
     exclusion, and the parameterized Wall-C interface instantiated for both
     $\pi$ and $\log 2$, plus a standalone `Statement.lean` comparator check.
   - **Option 1B — Push the `Stoneham/` frontier (Open Benchmark #1):**
     Extend [MultiStonehamNormal.lean](../PiDisjunctivity/Stoneham/MultiStonehamNormal.lean)
     past `PairwiseMultIndep` to dependent composite-$g$ sums (e.g.,
     $\alpha_{2,15} + 14\,\alpha_{2,225}$), and optionally formalize the sharp
     growing-$S(N)$ smooth-BBP ceiling ($|S(N)| \ll (\log\log N)^{1/3}$) from
     Track 3.
2. **Tier-1 Pure Math (Cleanest carry-free diagnostic of the Regime-4 cliff):**
   Study $\theta_{\log,\mathbb{F}_q} = \sum_{n=1}^\infty \frac{1}{P_n(T) T^n} \in \mathbb{F}_q((T^{-1}))$
   ($\rho_{\mathrm{BBP}} = 1$) to test whether *any* method can prove superlinear
   subword complexity $p(k) \gg k^{1+\varepsilon}$ (beyond Christol
   non-automaticity) when carries are absent.
3. **Tier-1 Pure Math (Sharpest unbricked stepping stone for $\pi$ and $\log 2$):**
   Attack the exact missing bridge lemma isolated by Tracks 1 & 2:
   **value-level $G$-function / $2$-Mahler disjointness** ($H(\alpha) \neq D(\alpha)$
   at $\alpha = 1/16$ or $1/2$ despite $\theta \circ \sigma_2 = 2\,\sigma_2 \circ \theta$),
   which would prove $\pi$ or $\log 2$ is not $2$-automatic.
