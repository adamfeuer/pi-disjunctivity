# M4 Cross-Field Breakthrough Discovery Program (Applying the 2026 Proof Playbook)

*Created: 2026-12-23.*
*Methodological source:* [math-strategy-2026-proof-playbook.md](math-strategy-2026-proof-playbook.md).
*Obstruction baseline:* Cycles 1–9 ([m4-adelic-wall-c.md](m4-adelic-wall-c.md),
[m4-global-rigidity-collapse.md](m4-global-rigidity-collapse.md),
[m4-mahler-separation.md](m4-mahler-separation.md),
[m4-non-shadow-obstructions.md](m4-non-shadow-obstructions.md)),
[m4-2026-playbook-audit.md](m4-2026-playbook-audit.md), and
[m4-sprint-stoneham-ff-mahler.md](m4-sprint-stoneham-ff-mahler.md).

**Scope.** Sections 2 and 5 supply the countermodel and handoff checks for
this program under the [current meta-plan](meta-proof-plan.md#6-the-proving-cycle).
Sections 1, 3 and 4 describe the December 23 investigation and its historical
assignments. See the [results](m4-cross-field-discovery-results.md) before
proposing new work. No assignment here starts a run or authorizes delegation.
Discovery workers remain read-only on Lean sources.

---

## 1. Why a Second Pass on the 2026 Playbook?

Our first audit ([m4-2026-playbook-audit.md](m4-2026-playbook-audit.md)) tested
whether importing the **headline 2026 theorems as black-box axioms** (Schanuel,
$p$-adic Schanuel, Grothendieck/André Period Conjectures, effective $abc$,
Vojta's Conjecture, ERH/GRH) yields any conditional bridge to $\pi$ or $\log 2$.
The answer was unanimously negative.

However, the deeper engine behind the late-2026 breakthroughs described in
[math-strategy-2026-proof-playbook.md](math-strategy-2026-proof-playbook.md)
was not applying existing number-theory conjectures as black boxes—it was
**three operational techniques**:
1. **Cross-field host-structure translation from outside number theory**
   (importing matrix-multiplication/tensor rank into transcendence; Behrend
   progression-free sets and theta-lift chains into $L$-functions).
2. **Data-driven invariant discovery before conjecturing** (analogous to
   *Murmurations* in elliptic curves: letting exact computational/spectral
   probes expose an unexpected separation before proving it).
3. **Reverse-engineering minimal missing bridge lemmas** (building an atlas of
   sharp fracture points and working backward to ask what weakest structural
   property separates the true constant from every surviving countermodel).

---

## 2. Mandatory 4-Gate Countermodel Filter

Every candidate invariant, heuristic, or proof sketch proposed under this
program **must** pass all four gates before any deep development or Lean effort.
Address each gate explicitly, explaining any inapplicable screen. On failure,
stop that candidate and record the exact obstruction. Retire any refuted claim.
A missing argument or timeout leaves a gap. Preserve useful components and
try a bounded repair when it changes the mechanism or assumptions and has a
new distinguishing test. Each replacement starts again at Gate 1. No repair,
synthesis or conditional Lean probe bypasses the checks in section 5.

| Gate | Exact Surviving Countermodel(s) | What the Candidate Must Separate |
| --- | --- | --- |
| **Gate 1 (Wall-C Avoiding Orbits)** | $4C(n)$ (avoids $>97.5\%$, height $8n > 6n$, identical top-octave $1\bmod 4$ Sylow components), completely monotone $F(n)$ (height $8n$), altered-seed Cantor orbits with exact forcing $A(n)$ or $1/(n+1)$, and carry-free $\mathbb{F}_2((T^{-1}))$ Countermodel **2E** | Any mechanism targeting Wall-C orbits ($\pi$ or $\log 2$) must demonstrably **fail** on $4C(n)$, $F(n)$, altered-seed orbits, and 2E. |
| **Gate 2 (Cantor $S$-Numbers)** | $\mu_w$-typical $\xi \in 3 + K_w$ ($\mu(\xi) = 2$, $w_d(\xi) = d$ for all $d$, alg. indep. of $\overline{\mathbb{Q}}(e, \log p, \mathcal{P}^{\mathrm{exp}})$, normal in all non-power-of-$2$ bases, $\xi^2$ normal in base $16$) | Any mechanism targeting $\pi \notin 3 + K_w$ cannot factor solely through irrationality measure, Mahler transcendence measure, algebraic independence, or normality in other bases. |
| **Gate 3 ($\mu = 2$ Automatic Models)** | Thue–Morse $\xi_{\mathrm{TM}}$, regular paperfolding, period-doubling, Kempner, Baum–Sweet, Rudin–Shapiro (all $2$-automatic with $\mu = 2$, plus golden-ratio Sturmian with maximal Cartier span $2^D$ and $\Pi_2^{-1}$ with full linear Hankel rank) | Any mechanism targeting non-$2$-automaticity of $\log 2$ or $\pi$ must **fail** on these $\mu = 2$ $2$-automatic constants (and cannot rely purely on $\mu \le 3.57$, Padé-vs-stammering spacing, or $H_{\log 2}(2) = 0$). |
| **Gate 4 (Measure-to-Point)** | Atomless fractal measures $\mu_w$ on $3 + K_w$ where $f^{-1}(\overline{\mathbb{Q}}) \cap (3+K_w)$ has $\mu_w$-measure $0$ | Any fractal/ergodic/Fourier-decay argument must explain how it constrains the **single point** $\pi$ or $\log 2$, not merely $\mu_w$-almost every point. |

---

## 3. Four Unexplored Cross-Field Discovery Tracks

### Track I — "Murmurations" Data-Driven Invariant Discovery (Playbook §1.2)
- **Core idea:** Rather than guessing invariants from known papers, run a
  systematic exact computational and spectral comparison between the true
  orbits/streams (**$\pi$** under $A(n)$, **$\log 2$** under $1/(n+1)$) and
  every surviving countermodel (**$4C(n)$, $F(n)$, altered-seed Cantor orbits,
  Thue–Morse $\xi_{\mathrm{TM}}$, paperfolding, Rudin–Shapiro, Baum–Sweet**).
- **Candidate observables to scan (in exact rational / high-precision arithmetic):**
  1. *Multi-scale cross-shell phase correlations:* Beyond pairwise small-prime
     correlations (which failed in Cycle 9), measure **higher-order ($3$-way /
     block / dyadic-scale) phase couplings** between low-prime, mid-octave, and
     top-octave Sylow components $(y_{n+1}^{(p)})$—specifically tracking *how*
     $4C(n)$ and $F(n)$ enforce $100\%$ anti-phase-locking across octaves while
     $\pi$ and $\log 2$ apparently decorrelate.
  2. *Carry-stream and digit-stream spectral / information-theoretic probes:*
     DFT power spectra, autocorrelation decay, singular-value spectra of real
     Hankel/trajectory matrices $H_{ij} = k_{i+j}$ or $y_{i+j}$ (and
     centered/windowed variants), Lempel–Ziv / block-entropy scaling, and
     $p$-adic-vs-Archimedean mutual information between $(y_n \bmod p)$ and
     $(y_n \in [0, 1))$.
  3. *Padé / continued-fraction / discrepancy micro-structure:* Joint statistics
     of partial quotients, carry-jump timing relative to prime-pole entries, and
     signed-carry discrepancy walks $\sum_{n < N} (k_n - \mathbb{E}[k])$.
- **Stopping / success rule:** Any empirical feature that cleanly separates
  $(\pi, \log 2)$ from **all** of $(4C, F, \text{altered-seed}, \xi_{\mathrm{TM}})$
  must be accompanied by a **falsifiable mathematical conjecture** explaining
  *why* it separates (not a finite-$N$ noise fluctuation).

### Track II — Theoretical CS, Automata Complexity & Tensor-Network Bridges
- **Core idea:** A $2$-automatic sequence is a **constant-memory ($O(1)$
  state) finite automaton**—equivalently, its digit tensor is an **exact
  finite bond-dimension Matrix Product State (MPS)** / finite-rank weighted
  automaton over $\mathbb{R}$ (not just $\mathbb{F}_2$). By contrast, computing
  the $n$-th bit of $\log 2$ or $\pi$ via BBP/spigot recurrences appears to
  require unbounded state.
- **Concrete questions to audit:**
  1. *Real-valued MPS / Hankel / SVD rank & algebraic branching programs:*
     For a $2$-automatic sequence $(d_n)$, the **prefix-suffix Hankel matrix**
     $M_{u,v} = d_{\mathrm{val}(uv)}$ (indexed by binary words of $n$, i.e.
     the $2$-kernel Hankel matrix, distinct from the shift-Hankel matrix
     $H_{i,j} = d_{i+j}$!) has **finite rank** $\le |\ker_2(d)|$ over $\mathbb{R}$
     (and $\mathbb{Q}$). Can the exact rational BBP representation of $\log 2$ or
     $\pi$ (or its Padé/integral representation) force a lower bound on the
     real-valued $2$-kernel rank, communication complexity, or streaming space
     of $(d_n)$?
  2. *Hartmanis–Stearns barrier audit:* Map the exact structural reason why
     complexity-theoretic separations (e.g., $\sqrt{2}$ or $\log 2$ not
     real-time / not $O(1)$-space / not $2$-automatic) stall in the CS
     literature (Cobham 1972; Loxton–van der Poorten; Adamczewski–Bugeaud;
     Shallit; Allouche–Shallit)—isolating whether the obstruction is strictly
     equivalent to value-level $G$-function/Mahler separation or admits a
     distinct combinatorial-complexity lever (e.g., carry-propagation
     communication bottlenecks in binary addition of $\sum \frac{1}{n 2^n}$).
  3. *Natural-boundary / singularity geometry:* For $2$-automatic $D(z)$,
     $|z| = 1$ is a Mahler natural boundary with self-similar dyadic-root
     singularities, whereas $H_{\log 2}(z) = -\log(1-z)$ is analytic on
     $\mathbb{C}\setminus[1,\infty)$. Audit whether any analytic-continuation,
     Mellin-transform, or Dirichlet-series ($L$-function / Mellin of $D(e^{-t})$)
     bridge converts a single-point equality $D(1/2) = \log 2$ into a global
     functional constraint—explicitly screening against Gate 3 ($\xi_{\mathrm{TM}}$).

### Track III — Additive Combinatorics, Discretized Sum-Product & Machin-Type Algebraic Couplings
- **Core idea:** Additive combinatorics (Behrend sets, Balog–Szemerédi–Gowers,
  Bourgain's discretized sum-product / projection theorem) rules out sets that
  carry simultaneous additive and multiplicative structure. Meanwhile, $\pi$ and
  $\log 2$ satisfy rich **nonlinear algebraic addition identities** that generic
  $K_w$ points do not:
  - Machin-type identities: $\frac{\pi}{4} = 4\arctan(1/5) - \arctan(1/239)$,
    coupling $\pi$ to finite-step algebraic $\tan$-addition orbits;
  - Group-law identities: $e^{i\pi} = -1$, $\exp(\log 2) = 2$, and the
    multiplicative-to-additive functional equations of $\log$ and $\arctan$.
- **Concrete questions to audit:**
  1. *Sum-product / arithmetic-combinatorics on missing-word sets $X_w$:*
     If $\pi \in 3 + X_w$, then rational multiples $q \pi$ and Machin-style
     linear combinations link $X_w$ to itself under algebraic scalings. Does
     Bourgain's discretized sum-product theorem or additive-energy bounds on
     $X_w$ yield any pointwise constraint, or does Gate 2 ($\mu_w$-typical
     $\xi \in 3 + K_w$) still seal every purely additive-multiplicative
     combination unless coupled with an exact algebraic relation like
     $\tan(r\pi) \in \overline{\mathbb{Q}}$?
  2. *Carry-propagation additive combinatorics on $\log 2 = \sum \frac{1}{n 2^n}$:*
     When adding the terms $1/(n 2^n)$ in base $2$, each prime $p \le N$
     contributes a periodic binary expansion of period $\operatorname{ord}_p(2)$.
     Can sum-product / Gowers-norm / Fourier-uniformity tools constrain the
     **carry chain** of adding $\Theta(N/\log N)$ periodic streams (passing
     Gate 1 by explicitly distinguishing $\log 2$ from the avoiding zero-sum
     $4C(n)$ and $F(n)$)?
  3. *Multi-scale / non-Archimedean Berkovich or $p$-adic dynamical couplings:*
     Does viewing the BBP recurrence simultaneously across $\mathbb{R}$ and
     $\mathbb{Q}_p$ (or in a Berkovich space / adelic solenoid $\mathbb{A}_\mathbb{Q}/\mathbb{Q}$)
     reveal any global rigidity invariant not already killed by Cycle 9's
     product-formula / Sylow-tower non-separation?

### Track IV — Reverse-Engineering the Minimal Missing Bridge Lemma (Playbook §3.1)
- **Core idea:** Instead of pushing forward from known theorems, work
  **backward** from our two sharpest fracture points:
  - **Fracture A (Wall C / $\log 2$):** What is the *weakest* additional
    hypothesis on a Wall-C rational forcing $c_n \in \mathbb{Q}(n)$ (beyond
    $y_0 = 0$, $\log v_{n+1} \asymp n$, and irrationality of $\sum c_n b^{-n}$)
    that *would* provably rule out all avoiding orbits like $4C(n)$ and $F(n)$?
  - **Fracture B (Non-automaticity / $\log 2$):** What is the *weakest*
    additional hypothesis on $\log 2$ (beyond $\mu(\log 2) \le 3.57455$ and
    $H_{\log 2}(z) = -\log(1-z)$) that *would* provably rule out
    $\log 2 = D(1/2)$ for every $2$-automatic $D$ (in particular ruling out
    Thue–Morse, paperfolding, Rudin–Shapiro, and Baum–Sweet)?
- **Deliverable:** A clean, minimal taxonomy of **candidate bridge lemmas**
  ranked by (a) whether they pass all 4 Gates, (b) which outside mathematical
  subfield (ergodic Ramsey theory, transfer-operator spectral gaps, transcendence
  on algebraic groups, complexity theory, $p$-adic Hodge / period theory,
  combinatorics on words) has theorems closest in shape to the lemma, and
  (c) whether a simpler "lemniscate" toy version of the bridge lemma is provable
  now.

---

## 4. Subagent Execution Specifications (Parallel Tier-1 Discovery)

Two read-only Tier-1 Pure-Math Discovery subagents run in parallel alongside the
Tier-2 Lean formalization subagents (Target A: Sharp Stoneham Dichotomy; Target
B: Growing-$S(N)$ Infinite-Prime Smooth BBP). Both discovery subagents **must
read this file first**, follow its 4-Gate Filter strictly, write zero edits to
repository files, and run any throwaway Python computations exclusively in `/tmp`.

### Discovery Subagent 1 — "Murmurations" Computational & Spectral Invariant Hunter (Track I)
- **Scope:** Execute **Track I** above.
- **Concrete protocol:**
  1. Write a self-contained exact-arithmetic / high-precision Python probe in
     `/tmp` generating long prefixes ($N \ge 500$ for exact rational Sylow/BBP
     orbits where feasible; $N \ge 10{,}000$ for binary/hex digit & carry
     streams) for:
     - **True targets:** $\pi$ (base 16, $A(n)$) and $\log 2$ (base 2, $1/(n+1)$).
     - **Countermodel control group:** $4C(n)$, $F(n)$, an altered-seed Cantor
       orbit with exact forcing $A(n)$, and $2$-automatic controls
       ($\xi_{\mathrm{TM}}$, paperfolding, Rudin–Shapiro, Baum–Sweet).
  2. Scan at least **four distinct cross-field observables** not previously
     tested in Cycles 1–9:
     - Higher-order ($3$-way / block / cross-octave) Sylow phase-coupling
       statistics separating $4C(n)$ and $F(n)$ from $A(n)$ and $\log 2$;
     - Real-valued SVD / singular-value decay of the **$2$-kernel prefix-suffix
       matrix** (and shift-Hankel trajectory matrix) for digit and carry streams;
     - Archimedean-vs-$p$-adic mutual information / conditional distribution of
       $y_{n+1} \in [0,1)$ conditioned on small-prime Sylow states
       $(y_{n+1}^{(3)}, y_{n+1}^{(5)}, y_{n+1}^{(7)})$ or top-octave phase;
     - Spectral / autocorrelation / discrepancy-walk scaling of carries $k_n$
       and fractional parts $y_n$ (e.g., DFT peak-to-mean ratio, Ruelle-style
       empirical transfer-operator eigenvalues on discretized $[0,1)$).
  3. **Adversarial self-filter:** For every apparent separation found, check
     whether it merely reflects *already-known* avoidance/rationality (e.g.,
     $y_n^{(4C)} \in (0, 1/40)$ trivially changes real-line marginals!) vs. a
     **genuinely non-circular, provable structural signature** that could serve
     as an *input* to a proof rather than a tautological restatement of the
     conclusion.
- **Return format (<= 1,300 words):** Table of all scanned observables across
  targets vs. controls, exact Python verification receipts, any non-circular
  candidate conjectures that survive the 4-Gate Filter, and honest negative
  closures where observables are tautological or non-separating.

### Discovery Subagent 2 — Cross-Field Translation & Reverse-Engineered Bridge Architect (Tracks II, III, IV)
- **Scope:** Execute **Tracks II, III, and IV** above.
- **Concrete protocol:**
  1. **Track II (CS / Automata / Tensor-Network / Mellin):** Audit real-valued
     $2$-kernel Hankel/MPS rank, communication/streaming-space lower bounds
     (including the exact Hartmanis–Stearns barrier), and Mellin / Dirichlet /
     natural-boundary bridges for $\log 2 = D(1/2)$ against Gate 3.
  2. **Track III (Additive Combinatorics / Machin Coupling / Adelic Solenoid):**
     Audit whether Machin's formula / $\tan$ addition / $e^{i\pi}=-1$ +
     Bourgain discretized sum-product, or carry-chain additive combinatorics,
     or Berkovich/solenoid dynamics yields *any* lever that clears Gates 1–4.
  3. **Track IV (Reverse-Engineering Minimal Bridge Lemmas):** Construct the
     sharpest possible taxonomy of **3–5 minimal missing bridge lemmas** for
     Fracture A (Wall C / $\log 2$) and Fracture B (Non-automaticity / $\log 2$),
     checking every candidate explicitly against Gates 1–4 and mapping each to
     the closest outside mathematical subfield + a testable "lemniscate" toy
     statement.
- **Return format (<= 1,300 words):** Rigorous gate-by-gate verdict on Tracks II
  and III (no hand-waving, exact first unsupported implication for every dead
  route), followed by the ranked Track IV Minimal Bridge Lemma Taxonomy and 1–2
  concrete, falsifiable next-cycle research questions.

---

<a id="discovery-handoff"></a>

## 5. Tier-1 $\to$ Tier-2 Handoff Rule

Nothing produced by discovery in this program enters Lean directly. Any
promising candidate conjecture or minimal bridge lemma must first pass:
1. All **4 Gates** above (with an explicit Python falsification script in `/tmp`),
2. An independent `pi-argument-critic` pass checking quantifier order, exact
   hypotheses, and the first unsupported implication, and
3. A **lemniscate toy check** (Playbook §3.2) before any Lean formalization is
   authorized.
