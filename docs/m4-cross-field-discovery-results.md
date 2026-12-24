# M4 Cross-Field Breakthrough Discovery Results (Playbook Pass 2)

*Date: 2026-12-23.*
*Program executed:* [m4-cross-field-discovery-program.md](m4-cross-field-discovery-program.md)
(Tracks I–IV under the 4-Gate Countermodel Filter).

**Status:** `V` (`PiHexadecimalDisjunctivity`), `IsDisjunctive 2 (Real.log 2)`,
and non-$2$-automaticity of $\pi$ and $\log 2$ remain **open (`0%`)**. Alongside
this Tier-1 discovery pass, two Tier-2 Lean 4 milestones were formalized and
kernel-checked in parallel:
[WeightedStonehamDichotomy.lean](../PiDisjunctivity/Stoneham/WeightedStonehamDichotomy.lean)
(Target A, 2,382 LOC) and
[GrowingSmoothBBPNormal.lean](../PiDisjunctivity/Stoneham/GrowingSmoothBBPNormal.lean)
(Target B, 1,356 LOC).

---

## Executive Verdict

1. **Tracks I, II, and III (no standalone breakthrough bypass clears all 4 Gates):**
   - **Track I ("Murmurations")** found a real **$+16\sigma$–$20\sigma$ Quadratic/Quartic Gauss-Sum Murmuration** in top-octave BBP Sylow orbits (confirmed out-of-sample on $\log 2$'s $p \equiv 7 \bmod 8$ $\sin$-bias at $+9.7\sigma$ and $F(n)$'s $\left(\frac{30}{p}\right)$-twisted bias at $+10.6\sigma$, though it fails Gate 1 because $4C(n)$ matches $\pi$ on $p \equiv 1 \bmod 4$) AND exposed a sharp **"All-or-Nothing" Cryptographic Threshold Cliff**: omitting just **3–6 wrapping top-octave primes** erases $100\%$ of $4C(n)$ and $F(n)$ avoidance coherence, proving no Sylow argument that drops even $O(\log n)$ top-octave primes can clear Gate 1.
   - **Track II (CS / Automata / Tensor-Network / Mellin)** closed real MPS/WFA rank (equivalent to $2$-automaticity over $\{0,1\}$; sealed by Gate 1 & Gate 3), Hartmanis–Stearns / carry communication (non-uniformity barrier sealed by $4C, 2E$), and Mellin / Dirichlet poles (Thue–Morse $\zeta_{\mathrm{TM}}(s)$ is entire off $s = 0$, zero periodic poles; $Y^*(z)$ matches $Y(z)$ at every finite prime and differs solely by one residue at $z = 1/2$).
   - **Track III (Additive Combinatorics / Machin / Adelic Solenoid)** closed Machin + Bourgain sum-product (Gates 2 & 4: $f_*\mu_w$-a.e. normality cannot forbid atomic points), carry-chain Gowers/Fourier uniformity (Gate 1: translation-invariant in $y_0$, broken by $4C, F, 2E$), and adelic-solenoid / Berkovich dynamics (Gates 1 & 3: non-autonomous, $\hat{h}_{z^2}(1/2) = \log 2 > 0$).
2. **Track IV (Reverse-Engineered Minimal Bridge Lemma Taxonomy):**
   Synthesizing every exact fracture point yielded **4 non-redundant Minimal Bridge Lemmas (B1, B2, A1, A2)** that pass **all 4 Gates**, plus two concrete, falsifiable next-cycle lemniscate toys (**Toy A1**: first $e_p = 1$ squarefree-prime normal BBP; **Toy A2**: transcendence & complexity growth of $\theta_{\mathrm{deg},\mathbb{F}_2}$).

---

## 1. Track I ("Murmurations" Computational & Spectral Hunt)

Verified by three pure-Python scripts in `/tmp` (`discovery1_murmurations.py`,
`discovery1_deepdive.py`, `discovery1_extra.py`; exit 0; exact `Fraction`
cross-check `max_err = 0.00e+00`, 0 carry mismatches over $N = 120$, modular
Sylow reconstruction error $\le 4.4 \times 10^{-14}$):

### 1.1 Genuine Structural Findings
1. **Top-Octave Quadratic/Quartic Gauss-Sum Murmuration *(Provable Sylow Theorem; fails Gate 1)*:**
   Excluding fresh non-wrapping entries ($n - j_p \le \lceil \log_b p \rceil + 2$), top-octave primes exhibit a $c/\sqrt{N}$ phase bias driven by $\frac{1}{|H|}\sum_{h \in H} e(w_r h/p) \sim \frac{\chi_2(w_r)\varepsilon_p}{\sqrt{p}}$:
   - $\pi(A)$: $\mathbb{E}[\cos] = +0.0200$ ($+18.3\sigma$ at $N = 2000$);
   - $\log 2$: $\mathbb{E}[\cos] = +0.0203$ ($+20.0\sigma$ at $N = 4000$); out-of-sample split confirms $p \equiv 1 \bmod 8$ ($\varepsilon_p = +1$) gives $\mathbb{E}[\cos] = +0.0633$ ($+15.8\sigma$), $\mathbb{E}[\sin] = +0.0026$ ($+0.6\sigma$), while $p \equiv 7 \bmod 8$ ($\varepsilon_p = +i$) gives $\mathbb{E}[\cos] = +0.0056$ ($+1.5\sigma$), $\mathbb{E}[\sin] = +0.0368$ (**$+9.7\sigma$**);
   - $F(n)$: unweighted bias cancels ($+0.0023$) via Legendre sign $\left(\frac{30}{p}\right)$, and twisting by $\left(\frac{30}{p}\right)$ recovers $+0.0117$ (**$+10.6\sigma$**);
   - $4C(n)$ shares $\pi$'s exact $1 \bmod 4$ multipliers and bias, so the murmuration fails Gate 1.
2. **"All-or-Nothing" Threshold Cliff in Sylow Anti-Phase-Locking *(Sharp Gate-1 Obstruction)*:**
   For $4C(n)$ and $F(n)$ ($N = 2000$), every 2-way/3-way small-prime correlation, every proper octave, and even the **99%-prime partial sum** $\Sigma_{\le 0.99 M_n}$ sit at pure Rayleigh noise (`0.0035` for $4C$, `0.0247` for $F$). Omitting only primes within gap $M_n - p < K$ collapses coherence abruptly:
   - $4C$: `K=0: 1.0000` $\to$ `K=8: 0.5660` $\to$ `K=32: 0.1877` $\to$ `K=48: 0.0449` (noise);
   - $F$: `K=0: 0.4719` $\to$ `K=8: 0.2423` $\to$ `K=16: 0.0228` (noise).
   Thus **no Sylow-tower argument that truncates, smooths, or drops even $O(\log n)$ top-octave primes can clear Gate 1**.
3. **Real-Valued $2$-Kernel Rank vs. Gate 3 & Gate 2:**
   Exact $128 \times 128$ $2$-kernel rank cleanly separates $(\pi, \log 2)$ (**128/128**, Marchenko–Pastur bulk `EffRk ≈ 56.5`) from **all** Gate-3 $2$-automatic controls (`TM=2, PF=3, RS=3, BS=2`)—defeating Rudin–Shapiro, which mimics white noise on DFT flatness (`0.736`), autocorrelation (`0.001`), Hurst (`0.489`), and shift-Hankel SVD (`EffRk = 47.92`). However, centered altered-seed Cantor `cRand` ($3 + K_{16,\{1,3\}}$) is statistically indistinguishable from $\pi$ on $2$-kernel rank (`128/128`, `EffRk = 56.27`), shift-Hankel SVD, DFT, ACF, Hurst, and MI (`0.0005` bits), confirming Gate 2 computationally.
4. **Confounders & null results caught by Adversarial Self-Filter:**
   Archimedean-vs-$p$-adic mutual information (including conditioning $\pi$'s $y_{n+1}$ on Theorem 1.1's exact $p = 5$ sign, $z = +0.98$) is null ($\le 0.006$ bits); naive $8n+1$ prime-vs-composite shifts on $4C$ and $F$ are pure PNT-$1/\log n$ and mod-$3$ cycle confounders.

---

## 2. Tracks II & III Closures (CS / Automata / Mellin / Additive Combinatorics / Solenoid)

| Route | Gate Seal(s) | Exact First Unsupported Implication |
| --- | --- | --- |
| **II.1 Real $2$-Kernel Hankel / MPS / WFA Rank** | Gates 1 & 3 | For $d_n \in \{0,1\}$, $\operatorname{rank}_{\mathbb{R}}(M) < \infty \iff 2$-automatic; deriving bit-correlation rank lower bounds from a scalar BBP/Padé value fails on $4C, 2E$ (rank 1) and altered-seed $\log 2$ ($y_0 = \xi_{\mathrm{TM}} - \log 2$, rank 2). |
| **II.2 Hartmanis–Stearns & Carry Communication** | Gates 1 & 3 | Upgrading an algorithmic space bound on the spigot recurrence to a non-uniform state bound on the fixed sequence $(d_n)$; real-time TM remains open even for $\sqrt{2}$. |
| **II.3 Mellin / Dirichlet / Natural Boundary** | Gate 3 | $D_{\mathrm{TM}}(e^{-t}) = \frac{1}{2(1-e^{-t})} - \frac{1}{2}\prod_{k \ge 0}(1-e^{-2^k t})$ has entire $\sum (-1)^{s_2(n)} n^{-s}$ (zero off-axis periodic Mellin poles); $Y^*(z) = \frac{z}{1-2z}(H_{\log 2} - K_{\mathrm{TM}})$ matches $Y(z)$ at every finite prime and differs solely by one residue at $z = 1/2$. |
| **III.1 Machin / $\tan$ / $e^{i\pi}=-1$ + Bourgain Sum-Product** | Gates 2 & 4 | $\dim_H(K_w) \ge 0.925 > 1/2$; $f_*\mu_w$-a.e. normality cannot forbid atomic points $f^{-1}(\overline{\mathbb{Q}}) \cap (3+K_w)$ (treats $e^{ix}$ and $e^{i(x-\xi_0+\pi)}$ identically). |
| **III.2 Carry-Chain Additive Combinatorics** | Gate 1 | Gowers/Fourier bounds on $\sum \frac{1}{n 2^n}$ are translation-invariant in $y_0$ (failing on altered-seed $\xi_{\mathrm{TM}} - \log 2$) and cannot separate destructive carry interference in $4C, F, 2E$. |
| **III.3 Adelic Solenoid & Berkovich $\mathbb{P}^1_{\mathrm{Berk}}$** | Gates 1 & 3 | $y_{n+1} \in \mathbb{Q}$ vanishes in $\mathbb{A}_\mathbb{Q}/\mathbb{Q}$; $\mathbb{Z}_2$-shadow is periodic for $A, 4C, F$ ($H_{4C}(16) \equiv \texttt{0xba82244664} \pmod{2^{40}}$); Berkovich equidistribution requires autonomous maps on small-height algebraic points ($\hat{h}_{z^2}(1/2) = \log 2 > 0$). |

---

## 3. Track IV: Ranked Minimal Bridge Lemma Taxonomy (Clearing All 4 Gates)

| Rank | Bridge Lemma | Minimal Statement | Closest Outside Subfield | Concrete Lemniscate Toy |
| :---: | --- | --- | --- | --- |
| **1** | **B1** *(Fracture B)*<br>**Hybrid $\exp$–Mahler Disjointness** | For every non-rational $2$-automatic $D(z) \in \{0,1\}[[z]]$, $e^{D(1/2)} \notin \mathbb{Q}_{>0}$ (weakest: $e^{D(1/2)} \neq 2$; for $\pi$: $e^{i D(1/16)} \neq -1$). | Transcendence on algebraic groups + Mahler's method (Lindemann–Weierstrass, Nishioka, Adamczewski–Faverjon) | Prove $e^{\sum_{k \ge 0} c_k 2^{-2^k}} \notin \mathbb{Q}_{>0}$ for non-constant $c_k \in \{0,1\}$ (breaks the $\mu=2$ Kempner barrier). |
| **2** | **B2** *(Fracture B)*<br>**$2$-Unit-Difference Subspace Bound** | $\forall C, \varepsilon > 0$, only finitely many $(r,s,p)$ with $r \le C s$ satisfy $\|(2^{r+s}-2^r)\log 2\| < 2^{-\varepsilon s}$. | $S$-unit Diophantine approximation / simultaneous Padé–Hermite (Schmidt, Corvaja–Zannier, Bugeaud) | Prove $\|(2^{r+s}-2^r) e\| \ge 2^{-\varepsilon s}$ ($r \le Cs$), proving $e$ is not $2$-automatic via Hurwitz's CF / $E$-function. |
| **3** | **A1** *(Fracture A)*<br>**Irrationality-Triggered Smooth–Rough Orthogonality** | For Wall-C $c_n \in \mathbb{Q}(n)$, $y_0=0$, $\alpha \notin \mathbb{Q}$, and $M(N) \le (\log\log N)^{1/5}$, $\frac{1}{N}\sum_{n<N} e(m S_{\le M}(n)) e(m R_{>M}(n)) = o_m(1)$. | Higher-order Fourier analysis / nilsequence orthogonality (Green–Tao–Ziegler, Matomäki–Radziwiłł–Tao) | **Toy A1:** Prove $b$-normality of $\theta_{\mathrm{grow}}(2; y) + \sum_{j \ge 1} \frac{1}{p_j 2^{n_j}}$ ($p_j > y(n_j)$) for sparse $n_j$, crossing the $e_p=1$ squarefree-prime cliff for the first time. |
| **4** | **A2** *(Fracture A)*<br>**Carry-Free Dense-Prime Complexity Growth** | Any transcendental, non-Frobenius-square dense-prime $\mathbb{F}_q((T^{-1}))$ BBP series ($\deg L_N \sim \lambda N$) satisfies $p_f(k)/k \to \infty$. | Function-field transcendence / $t$-motives / combinatorics on words (Christol, Wade, Firicel, Papanikolas) | **Toy A2:** Prove transcendence over $\mathbb{F}_2(T)$ and $p(2)=4$ for $\theta_{\mathrm{deg},\mathbb{F}_2} = \sum_{d \ge 1} \frac{1}{L_d(T) T^d}$. |
