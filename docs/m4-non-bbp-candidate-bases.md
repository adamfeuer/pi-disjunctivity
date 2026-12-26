# M4 orthogonal scout specifications: candidate non-BBP bases for hexadecimal disjunctivity of π

Design and screening record, 2026-12-25. This document preserves the full
mathematical rationale, prioritization, known boundary exclusions, and
pre-commitment `Gate 0`–`Gate 1` screening specifications for the **orthogonal
non-BBP scout queue (`(S1)`–`(S3)`)** indexed in
[current M4 priorities](proof-plan.md#current-m4-priorities) and governed by the
[basis-point audit and bounded `K = 2` funnel](meta-proof-plan.md#basis-point-audits-and-bounded-multi-basis-exploration).

**Status and scope:** Strategy, candidate-route specification, and Research
Cycle 9 Level 2.5 Basis-Point Audit + Carbon-executed `(S1)` `Gate 0`–`Gate 1`
screening record (§5; independently accepted across 4 `gpt-6.3-astra` review
passes `01a2b0fb`, `01a2b10b`, `01a2b11f`, `01a2b127`). No new Lean declaration or proof progress on `V` is
claimed here. `V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain **open**.
External literature theorems cited below (including Cantor fractal-measure
exclusions, Furstenberg 1967 Theorem IV.1, Hata 1993, Allouche–Cosnard 1983, and
Komornik–Loreti 1998) are paper-level references with their stated hypotheses,
not kernel-checked declarations in this repository.

---

## 1. Root Lean interfaces (why M4 does not logically require BBP)

The repository's problem formulation and root dynamical reductions have zero
dependency on the Bailey–Borwein–Plouffe (BBP) series:

1. **Conjecture and orbit-closure equivalence:**
   [`Conjectures.lean`](../PiDisjunctivity/Conjectures.lean) defines
   `PiHexadecimalDisjunctivity` as `IsDisjunctive 16 Real.pi`, and
   [`OrbitEquivalence.lean`](../PiDisjunctivity/OrbitEquivalence.lean) proves
   `piHexadecimalDisjunctivity_iff_orbitClosure`:
   $$\operatorname{Disjunctive}_{16}(\pi) \iff \overline{\{\operatorname{fract}(16^n \pi) : n \in \mathbb{N}\}} = [0, 1].$$
2. **Bidirectional bridge between root late visits $H(\pi)$ and BBP visitation `V`:**
   Write $H(x)$ for arbitrarily late visits of $\operatorname{fract}(16^n x)$ to
   every nonempty open subinterval of $[0, 1]$:
   $$H(x) :\iff \forall a, b \in \mathbb{R},\; 0 \le a < b \le 1 \implies \forall N \in \mathbb{N},\; \exists n \ge N,\; \operatorname{fract}(16^n x) \in (a, b).$$
   Combining `fract_pow_mul_pi_eq_bbpRecurrence_add_bbpTail` and
   `bbpRecurrence_mem_Ico` ([`Orbit.lean`](../PiDisjunctivity/BBP/Orbit.lean)),
   `tendsto_bbpTail` ([`Tail.lean`](../PiDisjunctivity/BBP/Tail.lean)), and
   `hitsOpenIntervals_late_fract_add_iff_of_tendsto_zero`
   ([`OrbitCriteria.lean`](../PiDisjunctivity/OrbitCriteria.lean)) establishes
   $H(\pi) \iff V$ unconditionally (preserving recurrence index `n + 1` for
   orbit index `n`), while `hitsHexadecimalIntervals_of_hitsOpenIntervals` and
   `piHexadecimalDisjunctivity_of_hitsHexadecimalIntervals` reduce hexadecimal
   cell visits directly to $H(\pi)$.
3. **Fixed rational-affine invariance:**
   `AffineOrbit.hitsOpenIntervals_late_rat_affine_iff`
   ([`AffineOrbit.lean`](../PiDisjunctivity/AffineOrbit.lean)) proves that for
   any **fixed** $r, s \in \mathbb{Q}$ with $r \neq 0$ (chosen outside the
   interval and threshold quantifiers),
   $$H\bigl((r : \mathbb{R}) \cdot \pi + (s : \mathbb{R})\bigr) \iff H(\pi).$$
   (Fixing $s \in \mathbb{Q}$ is essential; arbitrary real translations such as
   $r = 1, s = -\pi$ collapse the orbit to $0$.)

Consequently, any non-BBP representation of $\pi$—or of a fixed nonzero rational
affine transform $\theta = (r : \mathbb{R}) \pi + (s : \mathbb{R})$
($r, s \in \mathbb{Q}, r \neq 0$)—that proves $H(\theta)$ discharges both `V`
and M4's open-interval obligation directly, while keeping M5's final
`PiHexadecimalDisjunctivity` assembly separate.

---

## 2. Why look beyond BBP—and which generic routes are already excluded

### 2.1 Structural motivation to test non-BBP bases

1. **Conjectured base generality:** $\pi$ is conjectured to be disjunctive (and
   normal) in every integer base $b \ge 2$, including non-binary bases such as
   $3$ and $10$ where Borwein, Borwein, and Galway (2004) proved that $\pi$
   admits no real degree-1 Machin-type BBP formula. While neither conjectured
   decimal disjunctivity nor that restricted formula-nonexistence theorem proves
   that an accessible non-BBP proof exists (or excludes generalized algebraic
   BBP representations), they motivate exploring characterizations of $\pi$ not
   tied to the 1997 base-$16$ BBP series.
2. **BBP's internal bottlenecks:** Passing from $\pi$ to the 1D recurrence
   $y_{n+1} = \operatorname{fract}(16 y_n + A(n))$ makes $16^n$-scaling local,
   but hides global analytic and geometric identities of $\pi$ while locking
   denominators into the fixed linear progressions $(8j+1)(8j+4)(8j+5)(8j+6)$.
   Those denominators introduce $\Theta(n / \log n)$ odd primes $p \le 8n + 5$
   with exponent $e_p = 1$ (the Regime-4 squarefree-prime cliff where
   Lifting-the-Exponent Weyl differencing stalls; see
   [m4-2026-playbook-audit.md](m4-2026-playbook-audit.md)), and at any single
   anchor scale admit local-pole impostors (`4C(n)` with sum $0$, and finite-scale
   irrational twists `R_B(m)`; see
   [m4-collision-visitation-bridge.md](m4-collision-visitation-bridge.md)).

### 2.2 Specific single-invariant exclusions from Cantor typicality (`Gate 0` baseline)

Before investing in an alternative basis, recall the specific single-invariant
exclusions established in
[m4-non-shadow-obstructions.md](m4-non-shadow-obstructions.md#21-full-measure-optimal-diophantine-and-transcendence-properties-inside-k_w-subset-x_w),
[m4-approximation-interfaces.md](m4-approximation-interfaces.md), and
[m4-2026-playbook-audit.md](m4-2026-playbook-audit.md):

- If $\pi$ omitted a nonempty hex word $w$, $\pi$ would belong to a missing-word
  subshift $3 + X_w$ containing an uncountable self-similar Cantor subset
  $3 + K_w$ of Hausdorff dimension $\ge \log_{16}(13) \approx 0.9251$ with
  nonatomic ergodic Bernoulli measure $\mu_w$.
- Under the published external theorems recorded in
  [m4-non-shadow-obstructions.md](m4-non-shadow-obstructions.md) §§2.1 and 3.2
  (Kleinbock–Lindenstrauss–Weiss 2004; Weiss 2001; Host 1995; Hochman–Shmerkin
  2015; Mosquera–Shmerkin 2018; Baker–Banaji 2025), $\mu_w$-almost every
  $\xi \in 3 + K_w$ simultaneously:
  1. is transcendental with optimal irrationality exponent $\mu(\xi) = 2$ and
     Mahler $S$-number exponents $w_d(\xi) = d$ for every $d \ge 1$;
  2. lies outside the algebraic closure $\overline{F}^{\,\mathrm{alg}}$ of any
     fixed countable subfield $F \subset \mathbb{C}$ (stated separately for each
     fixed countable $F$, since $\overline{F}^{\,\mathrm{alg}}$ is countable and
     $\mu_w$ is nonatomic: if $\pi \in \overline{F}^{\,\mathrm{alg}}$—for
     instance $F = \mathbb{Q}(\pi)$ or $F = \mathbb{Q}(\pi^2)$—transcendence
     over $F$ distinguishes $\xi$ from $\pi$, whereas for any fixed countable
     $F$ with $\pi \notin \overline{F}^{\,\mathrm{alg}}$, transcendence over $F$
     is shared by $\pi$ and $\mu_w$-a.e. $\xi$); in addition, the specific
     black-box reductions from Schanuel's Conjecture, the Grothendieck/André
     Period Conjectures, Vojta's Conjecture, effective $abc$, and ERH/GRH
     audited in [m4-2026-playbook-audit.md](m4-2026-playbook-audit.md) yield no
     contradiction with hex-digit avoidance;
  3. is normal in **every non-power-of-$2$** integer base ($3, 5, 6, 10, \dots$,
     i.e., bases multiplicatively independent of $16$ or with an odd prime
     factor—by contrast, base-$2^k$ normality *would* imply base-$16$ normality
     and disjunctivity); and
  4. has $\xi^2$ normal in every integer base $b \ge 2$, including base $16$.

**Scout-selection principle (`Gate 0` focus):** These countermodels rule out
arguments factoring *solely* through $\mu(\pi)$, Mahler $S$-number type,
marginal normality of $\pi$ in a non-power-of-$2$ base, or normality of $\pi^2$
(they do not prove that Diophantine or Subspace tools can never be combined with
$\pi$-specific structure). As a strategic selection rule, we prioritize scouts
that couple a specific defining identity of $\pi$ (unsatisfied by $\mu_w$-typical
points of $3 + K_w$) directly to base-$16$ fractional shifts.

---

## 3. Ranked non-BBP candidate bases (`(S1)`–`(S3)`, with `#4` inside `(S1)`)

Candidates are ranked under the repository's research-test preference
([AGENTS.md](../AGENTS.md#selecting-research-tests)): weighing expected learning
and proof impact together with total cost and uncertainty, rather than picking
cheap checks with negligible upside.

### 3.1 Priority `(S1)`: Tunable multidimensional period integrals and Padé / Beukers / hypergeometric Wronskian families *(incorporating $\mathbb{Q}(i) / \mathbb{Q}(\zeta_8)$ contour splitting)*

#### Core idea and distinction from earlier BBP–Padé work
In [m4-pade-residues.md](m4-pade-residues.md), Padé approximants were applied
*to the BBP series $H(z) = \sum A(n) z^n$ evaluated at $z = 1/16$*, which still
inherited BBP's fixed coefficient-clearing factor
$\delta = \operatorname{lcm}(\operatorname{den}(A(0)), \dots, \operatorname{den}(A(L))) \approx e^{6L}$
and coupled $\alpha$-height blowup.

By contrast, **`(S1)` bypasses $H(z)$ completely** and starts from classical or
multidimensional period integrals and simultaneous Padé systems for a fixed
target $\theta = (r : \mathbb{R})\pi + (s : \mathbb{R})$ ($r, s \in \mathbb{Q},
r \neq 0$), such as Beukers / Rhin–Viola / Zeilberger–Zudilin-type
rational-kernel integrals
$$I_n(P) = \int_{[0, 1]^d} \frac{P_n(\mathbf{x})}{Q(\mathbf{x})^n}\,d\mathbf{x} = A_n(P)\,\theta - B_n(P)$$
or simultaneous Padé / hypergeometric approximants to logarithmic, arctangent,
or exponential branches on contours over $\mathbb{Q}(i)$ or $\mathbb{Q}(\zeta_8)$.

#### What `(S1)` retains about $\pi$ that BBP discards—and its algebraic caveats
1. **Tunable polynomial degrees of freedom at fixed scale $n$:** Whereas BBP
   gives a single rigid rational prefix $S_N$ at scale $N$, varying the weight
   polynomial $P_n$ within an admissible subspace at fixed denominator kernel
   $Q(\mathbf{x})^n$ yields *families* of rational forms at the same scale.
2. **Nonvanishing Wronskian / Hankel determinants (projective non-collapse vs.
   dispersion):** Many classical Padé/hypergeometric families admit proved
   determinant identities
   $$W_n := A_n B_{n+1} - A_{n+1} B_n \neq 0$$
   (or nonvanishing $(m+1) \times (m+1)$ Wronskians across simultaneous
   branches; nonvanishing must be verified explicitly for each chosen family).
   Two sharp algebraic caveats govern `Gate 1`:
   - *Cancellation bound:* $W_n \neq 0$ implies $\gcd(A_n, B_n) \mid \lvert W_n\rvert$
     for integer pairs $(A_n, B_n)$, **not** automatic coprimality
     $\gcd(A_n, B_n) = 1$ when $\lvert W_n\rvert > 1$.
   - *Projective non-collapse $\neq$ quantitative dispersion:* $W_n \neq 0$
     prevents consecutive projective collapse $(A_{n+1}, B_{n+1}) = \lambda(A_n, B_n)$,
     but does not by itself force interval coverage (for example,
     $(A_n, B_n) = (n, 1)$ has $A_n B_{n+1} - A_{n+1} B_n = -1$ while
     $B_n / A_n = 1/n \to 0$). Quantitative modulo-$1$ dispersion inside the
     accuracy window must therefore be measured directly.
3. **Why `#4` ($\mathbb{Q}(i) / \mathbb{Q}(\zeta_8)$ splitting) is folded into
   `(S1)` rather than funded standalone:**
   Over $\mathbb{Q}(i)$ or $\mathbb{Q}(\zeta_8)$, $2$ ramifies ($2 = -i(1+i)^2$
   in $\mathbb{Z}[i]$) and primes in selected residue classes split into
   degree-$1$ prime ideals ($p \equiv 1 \pmod 4$ in $\mathbb{Q}(i)$, while
   $p \equiv 3 \pmod 4$ such as $3$ remains inert of residue degree $2$;
   $p \equiv 1 \pmod 8$ splits completely in $\mathbb{Q}(\zeta_8)$). Whether a
   contour or logarithmic splitting improves reduced odd-denominator structure
   requires a construction-specific prime-ideal calculation. In
   [m4-non-shadow-obstructions.md](m4-non-shadow-obstructions.md#33-exact-non-binary-algebraic-integer-bbp-formulas-for-pi-norm-5-and-norm-13)
   Proposition 3.1, two specific non-binary algebraic-integer logarithmic BBP
   identities were derived (Gaussian norm-$5$ $\lambda_5 = 1 + 2i$ and
   Eisenstein norm-$13$ $\lambda_{13} = 1 + 2i\sqrt{3}$), and the explicit
   dynamical analysis of the Gaussian norm-$5$ case showed that taking
   $\operatorname{Im}(\cdot)$ lost 1D real contractivity for
   $n < k < 2n - O(\log n)$ while lifting to $\mathbb{C}/\mathbb{Z}[i]$
   remained vulnerable to 2D altered-seed avoidance (the corresponding lattice
   analysis on $\mathbb{C}/\mathbb{Z}[\frac{1+\sqrt{-3}}{2}]$ for the Eisenstein
   norm-$13$ series was not separately developed). Rather than pursuing
   standalone algebraic-integer BBP series as a separate fourth track,
   $\mathbb{Q}(i) / \mathbb{Q}(\zeta_8)$ kernels and contours are treated as
   design choices *inside* `(S1)`.

#### Parameterized `Gate 0` and `Gate 1` screening contract for `(S1)`
- **`Gate 0` check:** Verify that the chosen integral/Padé family evaluates
  specifically to $\theta = (r : \mathbb{R})\pi + (s : \mathbb{R})$ with fixed
  $r, s \in \mathbb{Q}, r \neq 0$, verify $A_n \neq 0$ along the evaluated
  scales and nonvanishing of its Wronskian/determinant, and test the proposed
  dispersion mechanism against collapsing or rational-limit kernel impostors
  (distinguishing target-domain counterexamples, restricted mechanism
  countermodels, and cross-domain analogues per
  [meta-proof-plan.md](meta-proof-plan.md#basis-point-audits-and-bounded-multi-basis-exploration)).
- **`Gate 1` exact-arithmetic probe (parameterized pre-scout contract; Python
  only, zero Lean):** Do **not** optimize classical irrationality-measure
  exponents $\lvert\theta - p_n/q_n\rvert$. Before running an authorized `(S1)`
  probe, fix the specific integral kernel, scale sequence $n$, word depth
  $w \ge 1$, target-interval interior error margin $\eta \in (0, 1/2)$, and
  finite demotion threshold. Fix the exact target
  $\theta = (r : \mathbb{R})\pi + (s : \mathbb{R})$ represented by the family
  (using certified rational interval enclosures for $\theta$). For each evaluated
  scale $n$ (requiring $A_n \neq 0$), reduce $B_n / A_n$ to lowest terms
  $p_n / q_n$ ($\gcd(p_n, q_n) = 1$, $q_n > 0$) and factor
  $q_n = 2^{a_n} q_{n,\mathrm{odd}}$ with $q_{n,\mathrm{odd}}$ odd:
  1. **Certified usable shift window:** Define the valid integer shift set
     $$\mathcal{W}_n(\eta) := \bigl\{t \in \mathbb{N} : \operatorname{abs}\bigl(16^t (p_n / q_n - \theta)\bigr) < \eta\bigr\}$$
     and contiguous horizon
     $$T_n(\eta) := \begin{cases} \max\{T \in \mathbb{N} : \{0, \dots, T\} \subseteq \mathcal{W}_n(\eta)\} & \text{if } 0 \in \mathcal{W}_n(\eta), \\ -1\;\text{(empty usable prefix window)} & \text{if } 0 \notin \mathcal{W}_n(\eta). \end{cases}$$
     Require $T_n(\eta) \ge t_{0,n} := \lceil a_n / 4 \rceil$ so the
     post-preperiod shift window $J_n(\eta) := \{t_{0,n}, \dots, T_n(\eta)\}$
     is nonempty of length $L_n(\eta) := T_n(\eta) - t_{0,n} + 1$.
  2. **Period vs. exact window dispersion statistics (not order alone):** Record
     $\operatorname{ord}_{q_{n,\mathrm{odd}}}(16) = \min\{t \ge 1 : 16^t \equiv 1 \pmod{q_{n,\mathrm{odd}}}\}$,
     remembering that large multiplicative order alone does **not** certify
     interval coverage (for instance, $1/(16^m - 1)$ has odd denominator
     $16^m - 1$ and multiplicative order $m$, while its base-$16$ shifts visit
     only $m$ rational points with periodically repeated hexadecimal blocks
     containing a single nonzero digit per block and miss central intervals).
     Directly measure on $J_n(\eta)$ (or across a multi-weight family
     $\{p_n^{(j)} / q_n^{(j)}\}_{j=1}^m$, retaining each reduced denominator
     $q_n^{(j)}$ or an explicitly justified common denominator $Q_n$):
     - **Occupied $16^w$-cell count:** cardinality of
       $\bigl\{\bigl\lfloor 16^w \operatorname{fract}(16^t p_n / q_n)\bigr\rfloor : t \in J_n(\eta)\bigr\} \subseteq \{0, \dots, 16^w - 1\}$,
     - **Unordered strict-pair same-cell collision count:**
       $C_{n,w} := \sum_{c=0}^{16^w - 1} \binom{m_c}{2}$ where $m_c$ counts
       $t \in J_n(\eta)$ landing in cell $c$ (uniform independent reference
       expectation $\binom{L_n(\eta)}{2} \cdot 16^{-w}$), and
     - **Unordered circular near-collision count (`ratHexNearCollisionCount`):**
       instantiating `ratHexNearCollisionCount R_n L_n H` in
       [`CollisionVisitationBridge.lean`](../PiDisjunctivity/BBP/CollisionVisitationBridge.lean)
       at post-preperiod starting rational $R_n := 16^{t_{0,n}} (p_n / q_n) \in \mathbb{Q}$,
       window length $L_n := L_n(\eta)$, and resolution $H := 16^w$ ($w \ge 1$)
       counts strict pairs $0 \le i < j < L_n(\eta)$ with
       $\operatorname{ratCircleNorm}(16^j R_n - 16^i R_n) = d_{\mathbb{R}/\mathbb{Z}}\bigl(16^{t_{0,n}+j}(p_n / q_n),\, 16^{t_{0,n}+i}(p_n / q_n)\bigr) \le \frac{1}{16^w}$,
       which upper-bounds $C_{n,w}$ via
       `strictCollisionCount_cell_le_ratHexNearCollisionCount` and has uniform
       independent reference expectation $2 \binom{L_n(\eta)}{2} \cdot 16^{-w}$
       on $\mathbb{R}/\mathbb{Z}$ (since $1/16^w < 1/2$ for $w \ge 1$, giving
       arc measure $2 \cdot 16^{-w}$),
     compared side-by-side against impostor kernels.
  3. **Empirical scale trend, fixed-$w$ vs. growing-$H_n$ normalization, and
     `Gate 2` asymptotic slack $\Delta$:** For fixed word depth $w$,
     Cauchy–Schwarz forces $C_{n,w} \ge \frac{1}{2}\bigl(L_n(\eta)^2 / 16^w - L_n(\eta)\bigr)$,
     so fixed-$w$ counts serve finite-scale comparisons against impostors,
     whereas any asymptotic subquadratic collision proposal ($\le L_n(\eta)^{1+\varepsilon}$,
     analogous to `bbpRecurrence_hitsOpenIntervals_late_of_subquadratic_collisions`
     at $H_r = 16^{\lfloor \log_{16} L_r \rfloor}$) must let the resolution
     $H_n = 16^{w_n}$ grow with $L_n(\eta)$, whereas dividing fixed-$w$ counts
     by $L_n(\eta)^2 \cdot 16^{-w}$ defines a separate normalized objective
     (bounded by $\frac{16^w}{2}(1 - 1/L_n(\eta))$ even under total collapse)
     requiring its own quantitative separation criterion and downstream
     visitation argument.
     Finite `Gate 1` scans measure empirical growth of $L_n(\eta)$, occupied
     cells, collision counts, and $\log q_{n,\mathrm{odd}}$ across the chosen
     scale grid; promoting to `Gate 2` requires translating a favorable
     empirical separation into a falsifiable paper inequality with positive
     asymptotic exponent slack $\Delta > 0$. Existing conditional Lean consumers
     if `Gate 2` succeeds:
     [`OrbitCriteria.lean`](../PiDisjunctivity/OrbitCriteria.lean) and
     [`AffineOrbit.lean`](../PiDisjunctivity/AffineOrbit.lean) (with
     [`RationalLock.lean`](../PiDisjunctivity/RationalLock.lean) available only
     if its explicit denominator-chain and edge-spacing hypotheses are
     independently discharged).

---

### 3.2 Priority `(S2)`: Multi-radix / Furstenberg-style topological coupling ($\times 16$ coupled with $\times 3$ or $\times 5$)

#### Why `(S2)` is ranked #2: topological density without two-sided Weyl sums
Furstenberg's $\times 2, \times 3$ theorem yields **topological density in
$\mathbb{R}/\mathbb{Z}$ (disjunctivity) without requiring uniform frequencies**:
any infinite closed subset of $\mathbb{R}/\mathbb{Z}$ simultaneously invariant
under $\times 16$ and $\times p$ for an odd prime $p$ must equal
$\mathbb{R}/\mathbb{Z}$.

#### Narrowed boundary already retired in [m4-non-shadow-obstructions.md](m4-non-shadow-obstructions.md)
Sections 3.1–3.2 of
[m4-non-shadow-obstructions.md](m4-non-shadow-obstructions.md#32-base-independence-and-nonlinear-image-normality-barriers)
retire **marginal cross-base normality and Shmerkin–Wu dimension bounds used
alone**:
- By Host (1995) and Hochman–Shmerkin (2015), $\mu_w$-almost every
  $\xi \in 3 + K_w$ is normal in base $3$ and base $5$ ($F_3(\xi) = F_5(\xi) = [0, 1]$
  while $F_{16}(\xi) \subsetneq [0, 1]$), so proving base-$p$ normality of $\pi$
  alone cannot contradict hex-word avoidance.
- By Shmerkin (2019) and Wu (2019), for any closed $\times 16$-invariant set
  $A \subseteq [0, 1]$, any closed $\times p$-invariant set $B \subseteq [0, 1]$
  with $p \ge 2$ multiplicatively independent of $16$ (such as $p \in \{3, 5\}$),
  and any $u \neq 0, v \in \mathbb{R}$,
  $\dim_H((uA + v) \cap B) \le \max(0, \dim_H(A) + \dim_H(B) - 1)$; for
  single-digit omission ($\dim_H(K_{16,\mathrm{F}}) = \log_{16}(15)$),
  $\dim_H(K_{16,\mathrm{F}}) + \dim_H(F_p) - 1$ is strictly positive whenever
  $\dim_H(F_p) > 1 - \log_{16}(15) \approx 0.02328$ (and equals $0$ at the
  boundary $\dim_H(F_p) = 1 - \log_{16}(15)$), whereas $\dim_H(F_p(\pi))$ is
  expected to be $1$.

#### Selected `(S2)` target mechanism and pre-scout specification requirements
While those theorems do not rule out every conceivable joint argument using
$\pi$-specific structure across $F_{16}(\pi)$ and $F_p(\pi)$, `(S2)` focuses
specifically on **inducing $\times p$-invariance directly on the circle
hexadecimal $\omega$-limit (accumulation) set**
$$\Omega_{16}(\pi) := \bigcap_{N \ge 0} \overline{\bigl\{(16^n \pi \bmod 1) \in \mathbb{R}/\mathbb{Z} : n \ge N\bigr\}} \subseteq \mathbb{R}/\mathbb{Z}$$
(working directly on the quotient circle $\mathbb{R}/\mathbb{Z}$—`AddCircle (1 : ℝ)`
in [`AffineOrbit.lean`](../PiDisjunctivity/AffineOrbit.lean)—rather than
$[0, 1]$, where endpoint wrap-around at $1 \sim 0$ breaks continuity of
$x \mapsto \operatorname{fract}(16x)$). Because $\mathbb{R}/\mathbb{Z}$ is
compact and $z \mapsto 16z$ is continuous on $\mathbb{R}/\mathbb{Z}$,
$\Omega_{16}(\pi)$ (consisting of points $z \in \mathbb{R}/\mathbb{Z}$
approached by $(16^{n_k}\pi \bmod 1)$ along strictly increasing indices
$n_k \to \infty$) is nonempty, closed, forward $\times 16$-invariant, and
infinite because $\pi$ is irrational. By Furstenberg's theorem, if a coupled
$(2, p)$ functional or Euler-accelerated identity for $\pi$ implied that for
every $z \in \Omega_{16}(\pi)$ there exists a sequence $n_k \to \infty$ with
$(16^{n_k}\pi \bmod 1) \to p z$ in $\mathbb{R}/\mathbb{Z}$ (so
$p z \in \Omega_{16}(\pi)$), then $\Omega_{16}(\pi) = \mathbb{R}/\mathbb{Z}$,
immediately giving $H(\pi)$ via `AffineOrbit.hitsOpenIntervals_late_of_denseRange_circle`.
(Note that in Cycles 4–5's [`AcceleratedFiveAdicShadow.lean`](../PiDisjunctivity/BBP/AcceleratedFiveAdicShadow.lean),
the accelerated rational shadow has denominator $Q_N = 5^{2r+k} D_N$ with exact
$5$-primary factor $5^{2r+k}$ **and** an odd cofactor $D_N$ coprime to $10$—so
whenever $D_N > 1$, any `(S2)` correspondence must account for both integer
carries and non-$5$ denominator cofactors.)

- **Outstanding pre-execution specification for `(S2)`:** This subsection defines
  the research question and `Gate 0` negative control, not yet an executable
  `Gate 1` script. Before running an authorized `(S2)` scout, the investigator
  must specify one concrete $(2, 3)$ or $(2, 5)$ identity for $\pi$, a testable
  finite-scale approximate-invariance observable on $\Omega_{16}$, a scale range,
  and a falsification/demotion threshold (testing carry survival first against
  $3 + K_w$ and carry-free $\mathbb{F}_q((T^{-1}))$ analogues).

---

### 3.3 Priority `(S3)`: Differential–Mahler / hybrid $\exp$–Mahler rigidity *(targeted at weaker open $\pi$ benchmarks and related Mahler separations)*

#### Mechanism and exact class definitions (`2`-automatic vs. $2$-Mahler)
Distinguish two nested classes of real numbers:
1. **$2$-automatic (equivalently $16$-automatic) numbers:** Reals whose base-$2$
   (equivalently base-$16$) expansion is generated by a finite automaton (or
   coding of a $2^r$-uniform substitution). Their digit generating series
   $D(z) = \sum_{n \ge 0} d_n z^n \in \mathbb{Q}[[z]]$ satisfies a finite-rank
   polynomial-coefficient $\sigma_{16}$-Mahler functional equation
   ($\sigma_{16}(z) = z^{16}$), and their subword complexity is $O(k) \ll 16^k$
   (so **every base-$16$ disjunctive real is automatically non-$2$-automatic**).
   Note that **general** non-$2^r$-uniform substitutions of linear subword
   complexity need *not* satisfy a base-$16$ Mahler equation (for example,
   $D(z) = \sum_{k \ge 0} z^{3^k}$ comes from a $3$-uniform substitution but
   satisfies no finite-rank $\sigma_{16}$-Mahler equation because $3$ and $16$
   are multiplicatively independent, whereas periodic $3$-uniform substitutions
   yield rational $D(z)$ that do satisfy Mahler equations).
2. **General $2$-Mahler values ($\mathcal{M}_2$):** Real values $f(z_0)$ at
   algebraic points $z_0 \in \overline{\mathbb{Q}}$ inside the disk of
   convergence of power series $f(z) \in \mathbb{Q}[[z]]$ satisfying a
   finite-rank $\sigma_2$- or $\sigma_{16}$-Mahler equation. This class strictly
   contains $2$-automatic numbers: taking the rational (hence Mahler) series
   $f(z) = z$ at $z_0 = \sqrt{2}/2 \in (0, 1) \cap \overline{\mathbb{Q}}$ gives
   $\sqrt{2}/2 \in \mathcal{M}_2$, which is not $2$-automatic by
   Adamczewski–Bugeaud (2007). No implication from hexadecimal disjunctivity of
   $\pi$ to $\pi \notin \mathcal{M}_2$ is established here: the example
   $\sqrt{2}/2 \in \mathcal{M}_2$ (conjectured to be base-$16$ normal and
   disjunctive, yet non-$2$-automatic) illustrates why exclusion from the
   general Mahler-value class $\mathcal{M}_2$ is a separate
   transcendence/independence research target, strictly stronger than
   non-$2$-automaticity.

`(S3)` pits finite-rank $\sigma_2 / \sigma_{16}$-Mahler structure against the
differential and exponential period equations defining $\pi$ ($e^{i\pi} + 1 = 0$
and $\theta = z \frac{d}{dz}$, where
$\theta \circ \sigma_{16} = 16\,\sigma_{16} \circ \theta$).

#### Why `(S3)` is ranked #3 for full disjunctivity, and how its targets are ordered
1. **Gap from Mahler equations to general word omission:** While $K_w \subset X_w$
   contains special periodic and $2$-automatic sequences, membership in $3 + X_w$
   alone does not guarantee any finite-rank Mahler functional equation (and
   non-rational $2$-Mahler functions carry no motive; see
   [m4-2026-playbook-audit.md](m4-2026-playbook-audit.md#track-1-schanuel-p-adic-schanuel-period-conjectures--tensor-rank)
   Track 1).
2. **Open transcendence barrier even in the automatic case:** On the Kempner
   $2$-automatic toy (`Toy B1` in [m4-toys-a1-b1-b2.md](m4-toys-a1-b1-b2.md)),
   hybrid $\exp$–Mahler linear forms reduce to the open 1-parameter problem
   $\kappa - \log 2 \notin \mathbb{Z}[1/2]$.
3. **Ordering of `(S3)` targets (weaker consequences of disjunctivity vs.
   separate Mahler-value separation):**
   [`MultiShiftNonCollapse.lean`](../PiDisjunctivity/BBP/MultiShiftNonCollapse.lean)
   proves via `irrational_pi` that $\operatorname{fract}(16^n \pi)$ visits
   $(\delta, 1 - \delta)$ cofinally for every $\delta < 1/17$, whereas the
   $2$-automatic Thue–Morse series over $\{0, \mathrm{F}\}$ satisfies
   $1/17 < 16/257 < \tau_{\mathrm{TM}} < 271/4352 < 1/16$
   ([m4-multishift-noncollapse.md](m4-multishift-noncollapse.md)). For
   irrational $\pi$ (whose base-$16$ digits cannot be eventually all $0$ or
   eventually all $\mathrm{F}$), cofinal visits of $\operatorname{fract}(16^n \pi)$
   to $(1/16, 15/16)$ ($\delta = 1/16$) are **equivalent to infinitely many
   hexadecimal digits of $\pi$ lying in $\{1, 2, \dots, 14\}$** (outside
   $\{0, \mathrm{F}\}$—so excluding $\tau_{\mathrm{TM}}$ alone does not settle
   $\delta = 1/16$, which requires ruling out all $\{0, \mathrm{F}\}$-tail
   expansions). Accordingly, `(S3)` separates:
   - **Genuine weaker consequences of `IsDisjunctive 16 Real.pi` (`Rung 2`
     benchmarks, distinct from `V`):** proving $\pi$ is **not $2$-automatic**,
     or narrowing structured $\{0, \mathrm{F}\}$-tail survivors toward the
     $\delta = 1/16$ (`infinitely many hex digits outside {0, F}`) benchmark; and
   - **Separate stronger Mahler-value target:** proving $\pi \notin \mathcal{M}_2$
     (stronger than non-$2$-automaticity, with no established implication from
     hexadecimal disjunctivity).
   As with `(S2)`, an authorized `(S3)` scout must specify its exact auxiliary
   functional, scale test, and demotion threshold before execution.

---

## 4. Compact comparison and screening summary

| Rank & Candidate Basis | Defining $\pi$-Structure Used | How It Addresses the Cantor `3 + K_w` Screen (`Gate 0`) | Main Technical Risk / First Possible Break | `Gate 1` Readiness & First Probe (No Lean) |
| --- | --- | --- | --- | --- |
| **`(S1)`** Tunable Padé / Beukers / Wronskian period integrals *(incl. $\mathbb{Q}(i) / \mathbb{Q}(\zeta_8)$ contours)* | Multidimensional rational period integrals $A_n(P)\theta - B_n(P) = I_n(P)$ for fixed $\theta = r\pi + s$ ($r, s \in \mathbb{Q}, r \neq 0$) + verified Wronskians ($A_n \neq 0$) | Evaluates exact period-integral identities pinned to $\theta = r\pi + s$, unsustainable for $\mu_w$-typical $\xi \in 3 + K_w$ | Cancellation $\gcd(A_n, B_n) \mid \lvert W_n\rvert$, odd-denominator growth $\log q_{n,\mathrm{odd}}$, or sparse periodic blocks despite large $\operatorname{ord}_{q_{n,\mathrm{odd}}}(16)$ | **Parameterized contract (§3.1):** Fix kernel, scales, $w$ (or growing $H_n$), $\eta$, and demotion threshold; measure occupied $16^w$-cells, $C_{n,w}$ (benchmark $\binom{L_n}{2} 16^{-w}$), and `ratHexNearCollisionCount R_n L_n (16^w)` at $R_n = 16^{t_{0,n}}(p_n/q_n)$ ($\le 1/16^w$, benchmark $2\binom{L_n}{2} 16^{-w}$) on $J_n(\eta)$ vs. impostors |
| **`(S2)`** Multi-radix / Furstenberg topological coupling ($\times 16$ with $\times 3$ or $\times 5$) | Coupled $(2, 3)$ / $(2, 5)$ Machin, Euler, or accelerated difference identities for $\pi$ | Targets $\times p$-invariance of the circle accumulation set $\Omega_{16}(\pi) \subseteq \mathbb{R}/\mathbb{Z}$ itself (not marginal $F_p(\pi)$ normality) | Integer carries and non-$p$ denominator cofactors (such as $D_N$ when $D_N > 1$ in $Q_N = 5^{2r+k} D_N$) breaking convergence to $p z \in \Omega_{16}(\pi)$ | **Pre-scout template (§3.2):** Select one concrete $(2, p)$ identity, $\Omega_{16}$ observable, scale range, and demotion threshold; test carry survival on $3 + K_w$ and $\mathbb{F}_q((T^{-1}))$ first |
| **`(S3)`** Differential–Mahler / hybrid $\exp$–Mahler rigidity | $e^{i\pi} + 1 = 0$ and $\theta = z\frac{d}{dz}$ vs. $\sigma_2 / \sigma_{16}$-Mahler digit equations | Targets value-level disjointness between $\pi$'s period equations and $2$-automatic series (or $\mathcal{M}_2$, a separate stronger target) | Membership in $X_w$ or a non-$2^r$-uniform substitution class alone does not guarantee a finite-rank $\sigma_{16}$-Mahler equation; automatic toy hits $\kappa - \log 2 \notin \mathbb{Z}[1/2]$ | **Pre-scout template (§3.3):** Specify auxiliary functional and demotion criterion targeting weaker disjunctivity consequences (non-$2$-automaticity or $\delta = 1/16$) or separate $\pi \notin \mathcal{M}_2$ |
| *Folded into `(S1)` (not standalone):* $\mathbb{Q}(i) / \mathbb{Q}(\zeta_8)$ logarithm & contour splitting | Ramification of $2$ and partial prime-ideal splitting in $\mathbb{Q}(i)$ or $\mathbb{Q}(\zeta_8)$ ($3$ inert in $\mathbb{Q}(i)$) | Exact Gaussian/cyclotomic period evaluation | Tested Gaussian norm-$5$ standalone BBP series lost 1D real contractivity and admitted 2D $\mathbb{C}/\mathbb{Z}[i]$ seed avoidance ([Prop. 3.1](m4-non-shadow-obstructions.md#33-exact-non-binary-algebraic-integer-bbp-formulas-for-pi-norm-5-and-norm-13); Eisenstein norm-$13$ lattice analysis unexpanded) | Tested only as contour/kernel choices inside `(S1)` via construction-specific prime-ideal and `Gate 1` checks |

---

## 5. Research Cycle 9 Level 2.5 Basis-Point Audit, Executed `(S1)` `Gate 1` Probe, and Narrowed `(S2)` / `(S3)` Queue (`2026-12-26 UTC`)

At Research Cycle 9 (from baseline `51ba6c2`, independently accepted across 4 `gpt-6.3-astra` review passes
`01a2b0fb`, `01a2b10b`, `01a2b11f`, `01a2b127`), **Carbon** recorded its pre-consultation assessment (`cycle9_carbon_provisional.md`,
SHA-256 `45ec3a724c6d3cec...`) and executed the `(S1)` `Gate 0`–`Gate 1` exact-arithmetic Python probes,
while an unprimed independent **read-only** advisory `gpt-6.3-astra` strategist (`01a2b0df-ae60-7e93-930f-dd0f95dc677c`,
SHA-256 `13b0b08d8f268617...`) independently analyzed the five defining coordinates of $\pi$, audited the
supplied probe source and output without running shell tools, and derived the single-return and
desubstitution joins synthesized below.

### 5.0 Five-coordinate Level 2.5 Basis-Point Audit summary

| Defining coordinate of $\pi$ | Retained structure & tested limits | Symmetric stopping/demotion assessment |
| --- | --- | --- |
| **(i) Radix series** ($\sum_{j \ge 0} A(j) 16^{-j}$) | Local $\times 16$ shift recurrence and Euler-cover-free $5^{2r+k}$ denominators (`ExceptionalDirectionLift.lean`); Cycle 8 seals the coherent single-series $0 \le k < N_r - 2 L_r$ Pochhammer + $5$-adic + $3^k U_{N_r}$ relaxation via `globalCrossAnchorCoeff`, while literal anchor pinning or fixed-degree $\mathbb{Q}(m)$ reconstructs $R_{N_r, k_r}^{(A)}$ / $A(m)$ without a circle-placement bound. | Preserve $R_{\mathrm{same}} = 2$; **freeze further projected local-invariant BBP formalizations immediately** (retaining `ExceptionalDirectionLift.lean` as a valid conditional consumer; a third unchanged phase-selection attempt triggers $R_{\mathrm{same}} = 3$ demotion). |
| **(ii) Exponential kernel** ($e^{i\pi} + 1 = 0$) | Connects $\pi$ to $\exp$ and $\theta = z\frac{d}{dz}$ ($\theta \circ \sigma_{16} = 16\,\sigma_{16} \circ \theta$); generic $\mu(\pi)$ / Mahler $S$-number bounds fail the Cantor $3 + K_w$ screen, and `Toy B1` hits $\kappa - \log 2 \notin \mathbb{Z}[1/2]$. | Unsealed as a hybrid ingredient against structured $\{0, \mathrm{F}\} $ / Mahler survivors (`(S3)`); **no standalone direct-`V` promotion**. |
| **(iii) Period integrals, Padé & $\mathbb{Q}(i)$ contours** (`(S1)`) | Zero $2$-adic preperiod ($a_n = 0$) on `(S1-B)`–`(S1-D)` and $16^{L_n(\eta)} > q_{n,\mathrm{odd}}$ on sampled `(S1-D)` rows (§5.1); however, common-window multi-weight dispersion is sealed by $< 2\eta$ triangle-inequality locking, and `IMP-2` ($\tau_{\mathrm{TM}}$ convergents) achieves higher $L_k / \log_{16} q_{k,\mathrm{odd}}$ with $W_k = \pm 1$ while avoiding $(1/16, 15/16)$ (§5.2). | **Park standalone `(S1)` dispersion before `Gate 2`**; preserve `(S1-D)` period denominators solely for structured `(S2)` or numerator-sensitive hybrids. |
| **(iv) Multi-radix Machin/Euler & Furstenberg coupling** (`(S2)`) | Marginal non-power-of-$2$ normality is sealed by Host / Hochman–Shmerkin on $3 + K_w$; conditionally on Furstenberg (1967, Theorem IV.1), universal late visitation reduces to the single-return observable $\liminf_{n \to \infty} \lVert (16^n - p)\theta \rVert_{\mathbb{R}/\mathbb{Z}} = 0$ (§5.3). | **Active `#2` Scout (`Gate 0`–`Gate 1` paper/Python only)** joined to `(S1-D)` period denominators; no `Gate 2` crossover yet. |
| **(v) Modular, theta & continued-fraction forms** | Generic continued fractions of $\pi$ lack closed-form partial quotients and fail dispersion screens via `IMP-2`; modular/theta evaluations ($\theta_3(e^{-\pi}) = \pi^{1/4} / \Gamma(3/4)$) introduce $\Gamma(3/4)$ without a coupled $\times 16$ carry map. | **Park generic continued-fraction optimization**; keep modular/theta identities eligible only upon specifying a radix-carry observable. |

### 5.1 Carbon-executed `(S1)` `Gate 0`–`Gate 1` exact-arithmetic probe (`s1_gate1_probe_v5.py`)

Fixing word depth $w = 2$ ($H = 16^2 = 256$), strict quarter-cell error margin $\eta = 1/1024$
(leaving an open interior core of width $1/256 - 2/1024 = 1/512 > 0$ inside every $256$-cell), and
a certified rational enclosure $[\pi_{\mathrm{lo}}, \pi_{\mathrm{hi}}]$ from `bbpPartialSumRat 220`
and `abs_bbpTail_le` ($0 < \pi_{\mathrm{hi}} - \pi_{\mathrm{lo}} \le 8 / (15 \cdot 1769 \cdot 16^{220}) < 16^{-220}$,
with $\lfloor 16^{220} \pi_{\mathrm{lo}} \rfloor = \lfloor 16^{220} \pi_{\mathrm{hi}} \rfloor$ explicitly verified),
Carbon executed `/tmp/pi-m4-cycle9-s1-probe-20261226/s1_gate1_probe_v5.py` (`23157`
bytes, SHA-256 `8e873207fa273301c0bb557ec1edb79dbe69847bfcb2571bbd29faca9abe59ff`, receipt `/tmp/pi-m4-cycle9-s1-probe-20261226/receipt_v5.txt`
`5661` bytes, SHA-256 `3c32273affe54d0b913824b6cf0daebbbb7ba11ba29331712692845569e01d1c`; superseding `s1_gate1_probe.py` `53db8043b7f6e06f...`,
`s1_gate1_probe_v2.py` `4558c9da3bc350bd...`, `s1_gate1_probe_v3.py` `7bbefe7f3460a3c9...`, and
`s1_gate1_probe_v4.py` `430e47895f745564...`):

1. **`(S1-A)` Dalzell–Lucas $[0, 1]$ period integral ($\theta = \pi$):**
   $I_n = \int_0^1 x^{4n}(1 - x)^{4n}(1 + x^2)^{-1}\,dx = (-1)^n 4^{n-1}\pi - B_n$,
   with consecutive Wronskians $W_n = A_n B_{n+1} - A_{n+1} B_n \neq 0$ verified across
   $1 \le n \le 19$ and window diagnostics evaluated on $n \in \{2, 4, 8, 12, 16, 20\}$
   (at $n = 20$: $a_{20} = 36, t_{0,20} = 9, T_{20}(\eta) = 47, L_{20}(\eta) = 39$,
   $16^{L_{20}} < q_{20,\mathrm{odd}}$ with $\log_{16} q_{20,\mathrm{odd}} \approx 54.39$).
2. **`(S1-B)` Legendre–Stieltjes Padé $[n-1/n]$ over $\mathbb{Q}(i)$ poles $\pm i$ ($\theta = \pi / 4$):**
   $2^{2n} \int_0^1 P_{2n}(w)(1 + w^2)^{-1}\,dw = A_n (\pi / 4) - B_n$ ($A_n = 2^{2n} P_{2n}(i) \in \mathbb{Z} \setminus \{0\}$),
   with $W_n \neq 0$ verified across $1 \le n \le 32$ and window diagnostics evaluated on
   $n \in \{4, 8, 16, 24, 32\}$, observing $a_n = 0$ ($t_{0,n} = 0$) and $16^{L_n} < q_{n,\mathrm{odd}}$
   on every sampled row ($L_{32} / \log_{16} q_{32,\mathrm{odd}} \approx 0.851$).
3. **`(S1-C)` Higher-pole real even $[0, 1]$ integral ($\theta = \pi / 4$):**
   $\int_0^1 w^{2n}(1 - w^2)^{2n}(1 + w^2)^{-(n+1)}\,dw = A_n (\pi / 4) - B_n$
   (even integrand cancels $\log 2$ identically), with $W_n \neq 0$ verified on $1 \le n \le 19$
   and window diagnostics evaluated on $n \in \{4, 8, 12, 16, 20\}$, observing $a_n = 0$ throughout,
   $16^{L_n} > q_{n,\mathrm{odd}}$ on $n \in \{4, 8, 12\}$, and $16^{L_n} < q_{n,\mathrm{odd}}$ on $n \in \{16, 20\}$.
4. **`(S1-D)` Simplified Hata-type two-factor symmetric $\mathbb{Q}(i)$ contour integral ($\theta = \pi / 4$, incorporating `#4` $\mathbb{Q}(i)$ splitting inside `(S1)`):**
   $\frac{1}{2i} \int_{1-i}^{1+i} (z^2 - 2z + 2)^{2n}(z - 1)^{2n} z^{-(3n+1)}\,dz = A_n (\pi / 4) - B_n$
   ($\log\lvert 1+i\rvert - \log\lvert 1-i\rvert = 0$ cancels $\log 2$; inspired by M. Hata's complex contour
   rational-approximation method in *Acta Arith.* 63 (1993), no. 4, 335–349 and *J. Number Theory* 43
   (1993), no. 1, 51–67, using a simplified two-factor symmetric contour kernel rather than Hata's exact
   multi-factor weights). Consecutive Wronskians $W_n \neq 0$ are verified across $1 \le n \le 24$, and
   on every sampled row $n \in \{4, 8, 12, 16, 20, 24\}$ the probe verifies $a_n = 0$ ($t_{0,n} = 0$)
   and exact integer inequality **$16^{L_n(\eta)} > q_{n,\mathrm{odd}}$** (at $n = 24$: $L_{24} = 59$,
   $\log_{16} q_{24,\mathrm{odd}} \approx 49.31$, ratio $1.197$, occupying $55/256$ cells with $12$
   circular near-collisions vs. uniform reference $13.37$; finite row evaluations do not by themselves
   establish an asymptotic irrationality-measure bound).
5. **Negative controls `IMP-1` and `IMP-2`:**
   - `IMP-1` ($R_{38} = 1 / (16^{38} - 1)$ across full period $L = 38$): $\operatorname{ord}_{q_{\mathrm{odd}}}(16) = 38$,
     yet occupies only $3/256$ cells $\{0, 1, 16\}$ ($C_{38,2} = 630$, `ratHexNearCollisionCount` $= 666$)
     and avoids $(1/15, 1)$ across all $38$ shifts.
   - `IMP-2` (certified continued-fraction convergents $p_k / q_k$ of avoiding Thue–Morse
     $\tau_{\mathrm{TM}} = 15 \sum_{j \ge 0} t_j 16^{-(j+1)} \in (1/17, 1/16)$, computed through $k \ge 77$
     so both backward and forward unimodular determinants $p_k q_{k+1} - p_{k+1} q_k = \pm 1 \neq 0$
     are verified for every displayed convergent $k \in \{74, 75, 76\}$):
     on the two zero-preperiod rows **$k \in \{75, 76\}$**, $a_k = 0$ ($t_{0,k} = 0$),
     $\operatorname{ord}_{q_{k,\mathrm{odd}}}(16) > 50{,}000$, and **$16^{L_k(\eta)} > q_{k,\mathrm{odd}}$**
     with exact integer enclosure $q_{k,\mathrm{odd}}^{3905} < 16^{2000 L_k(\eta)} < q_{k,\mathrm{odd}}^{3909}$,
     i.e., $L_k(\eta) / \log_{16} q_{k,\mathrm{odd}} \in (1.9525, 1.9545)$ (approximately $1.953$ and $1.954$,
     respectively, rounded to three decimal places), while occupying only **$4/256$ cells**
     ($832$ and $858$ circular near-collisions vs. uniform reference $24.07$ and $24.69$) and avoiding
     $(1/16, 15/16)$ across every shift $t \in J_k(\eta)$. (Separately, at $k = 74$, $a_{74} = 5, t_{0,74} = 2, L_{74} = 77$,
     ratio $\approx 1.966$, occupying $5/256$ cells due to $\eta$-straddling near a cell boundary, with $794$
     near-collisions and avoiding $(1/16, 15/16)$ across $J_{74}(\eta)$.)

### 5.2 Analytic diagnosis and `Gate 1` decision on `(S1)` (park standalone `(S1)` before `Gate 2`)

Two proved paper obstructions prevent standalone `(S1)` dispersion from entering `Gate 2`:

1. **Common-window multi-weight collapse (representation sufficiency seal on common-window weight dispersion):**
   For *any* two rational approximations $u, v \in \mathbb{Q}$ to the same target $\theta$ across
   their common certified usable shift window $t \in J_u(\eta) \cap J_v(\eta)$, the triangle inequality gives
   $$d_{\mathbb{R}/\mathbb{Z}}(16^t u,\, 16^t v) \le 16^t \lvert u - \theta\rvert + 16^t \lvert v - \theta\rvert < 2\eta.$$
   Section 3 of `s1_gate1_probe_v5.py` evaluates the scaled combinations $(A_{24} + \lambda A_{25}, B_{24} + \lambda B_{25})$
   for $\lambda \in \{-1, 0, 1, 2\}$—which, because $A_{24} = 2^{48} P_{48}(i)$ and $A_{25} = 2^{50} P_{50}(i)$,
   represent the **effective unscaled polynomial weights $P_{48}(w) + 4\lambda P_{50}(w)$ with
   $4\lambda \in \{-4, 0, 4, 8\}$**—confirming $\max_{0 \le t \le 27} d_{\mathbb{R}/\mathbb{Z}}(16^t u_\lambda, 16^t u_0) \le 7.66 \times 10^{-5} < 2\eta = 1/512$.
   Varying polynomial weights cannot generate independent macroscopic phase samples at common certified shifts,
   whereas beyond $T_n(\eta)$ the certified $< \eta$ approximation bound to $16^t \theta$ expires (without
   implying circle separation, since a rational shift can still land near $16^t \theta \bmod 1$ accidentally).
2. **Insufficiency of $W_n \neq 0$ and $16^{L_n(\eta)} > q_{n,\mathrm{odd}}$ (`IMP-2` survival):**
   Within $J_n(\eta)$, each rational phase $16^t (p_n / q_n)$ lies within $\eta$ of $16^t \theta$
   (so cell membership transfers whenever $16^t \theta$ sits at least $\eta$ inside a cell, while boundary-adjacent
   phases can straddle an adjacent cell, as seen in `IMP-2` at $k = 74$ occupying $5$ vs. $4$ cells).
   Crucially, `IMP-2` ($k = 75, 76$) proves that unimodular consecutive determinants ($W_k = \pm 1$),
   zero $2$-adic preperiod ($a_k = 0$), $\operatorname{ord}_{q_{k,\mathrm{odd}}}(16) > 50{,}000$, and
   observed ratios $L_k(\eta) / \log_{16} q_{k,\mathrm{odd}} \in (1.9525, 1.9545)$ ($\approx 1.953$ and $1.954$)
   exceeding all sampled `(S1-A)`–`(S1-D)` rows still permit $4/256$-cell collapse and avoidance of $(1/16, 15/16)$.

**Decision:** **Do not advance standalone `(S1)` dispersion to `Gate 2`** (parked). Preserve `(S1-D)`
period forms solely for structured hybrids under three explicit reopening conditions: (i) an independent
reduced-numerator dispersion estimate with proved transfer to $\theta$; (ii) the `(S2)` + `(S1-D)`
single-return period-denominator join (§5.3); or (iii) a quantitative incompatibility with critical
symbolic carry blocks (§5.4).

### 5.3 Narrowed `(S2)` + `(S1-D)` Scout specification: single-return Furstenberg criterion

For any irrational $x \in \mathbb{R} \setminus \mathbb{Q}$ and any integer $p \ge 2$ **multiplicatively
independent of $16$** ($\log p / \log 16 \notin \mathbb{Q}$, such as $p \in \{3, 5\}$), **conditionally on
Furstenberg's published multiplicatively independent semigroup orbit-closure theorem** (H. Furstenberg,
*"Disjointness in ergodic theory, minimal sets, and a problem in Diophantine approximation"*, *Math. Systems
Theory* **1** (1967), 1–49, **Theorem IV.1**: for any two multiplicatively independent integers $a, b \ge 2$,
every nonempty closed subset of $\mathbb{R}/\mathbb{Z}$ forward-invariant under both $\times a$ and $\times b$
is either $\mathbb{R}/\mathbb{Z}$ or a finite set of rational torsion points—an external literature theorem
not formalized in Mathlib), universal late open-interval visitation satisfies the paper equivalence
$$H(x) \iff \liminf_{n \to \infty} \bigl\lVert (16^n - p) x\bigr\rVert_{\mathbb{R}/\mathbb{Z}} = 0.$$
*Paper derivation:* ($\Longrightarrow$) Density of $\{16^n x \bmod 1 : n \ge N\}$ in $\mathbb{R}/\mathbb{Z}$
for every $N$ produces $n_k \to \infty$ with $(16^{n_k} x \bmod 1) \to (p x \bmod 1)$.
($\Longleftarrow$) Let $O = \{16^j x \bmod 1 : j \in \mathbb{N}\} \subseteq \mathbb{R}/\mathbb{Z}$ and
$F = \overline{O}$. Irrationality of $x$ makes $O$ (hence $F$) infinite, and continuity of $\times 16$
makes $F$ closed and forward $\times 16$-invariant ($16^j F \subseteq F$). If $\lVert (16^{n_k} - p) x\rVert_{\mathbb{R}/\mathbb{Z}} \to 0$
along $n_k \to \infty$, then $p x \in F$, hence $p(16^j x) = 16^j(p x) \in 16^j F \subseteq F$ for every
$j \in \mathbb{N}$, so $p O \subseteq F$ and continuity of $\times p$ yields $p F \subseteq F$. Applying
Furstenberg (1967, Theorem IV.1) with $a = 16$ and $b = p$ forces $F = \mathbb{R}/\mathbb{Z}$; because
$\mathbb{R}/\mathbb{Z}$ has no isolated points, deleting any finite prefix $\{16^n x \bmod 1 : n < N\}$
preserves density, giving $H(x)$.

**Queued `#2` Scout `Gate 0`–`Gate 1` test (`(S2)` joined to `(S1-D)`):** Set $\theta = \pi / 4$
(equivalent to $H(\pi)$ via [`AffineOrbit.lean`](../PiDisjunctivity/AffineOrbit.lean)), let $u_n / q_n$
be the reduced `(S1-D)` approximants with signed residual $e_n := q_n \theta - u_n$, and for fixed
$p \in \{3, 5\}$ test whether consecutive denominators admit cofinal integer relations
$16^t - p = h q_n + k q_{n+1}$ ($t \to \infty$) with $\lvert h\rvert\lvert e_n\rvert + \lvert k\rvert\lvert e_{n+1}\rvert \to 0$:
1. Check divisibility $g_n := \gcd(q_n, q_{n+1}) \mid (16^t - p)$ first (noting that if $p \mid g_n$,
   $16^t - p \equiv 1 \not\equiv 0 \pmod p$ blocks exact two-denominator solvability at scale $n$).
2. Whenever $g_n \mid (16^t - p)$, write all integer solutions for fixed $(n, t, p)$ in terms of the single
   integer parameter $m \in \mathbb{Z}$ as $h(m) = h_0 + m (q_{n+1} / g_n)$, $k(m) = k_0 - m (q_n / g_n)$.
   Because $m \mapsto \lvert h(m)\rvert\lvert e_n\rvert + \lvert k(m)\rvert\lvert e_{n+1}\rvert$ is convex
   piecewise-linear **in $m$** (convexity across $t$ is not claimed), evaluate its exact minimum over
   $m \in \mathbb{Z}$ at the integers flanking its two real breakpoints $-h_0 g_n / q_{n+1}$ and
   $k_0 g_n / q_n$, and compare against $\tau_{\mathrm{TM}}$ / $3 + K_w$ continued-fraction controls
   (demoting immediately on a persistent $\gcd$ obstruction or negative coefficient-vs.-error exponent budget).

### 5.4 Narrowed `(S3)` / `MultiShiftNonCollapse` Core `Rung 2` join: sharp irrational $\tau_{\mathrm{TM}}$ threshold & quantified critical carry blocks

Both Carbon (`45ec3a72...`) and independent advisory Astra (`01a2b0df`, `13b0b08d...`) derived a
self-contained `Traction-Ladder Rung 2` strengthening of [`MultiShiftNonCollapse.lean`](../PiDisjunctivity/BBP/MultiShiftNonCollapse.lean).
*(Literature note: the underlying binary lexicographic characterization of the Thue–Morse word was
discovered in unimodal interval dynamics by J.-P. Allouche and M. Cosnard, "Itérations de fonctions
unimodales et suites engendrées par automates", C. R. Acad. Sci. Paris Sér. I Math. **296** (1983),
159–162, and in unique non-integer $\beta$-expansions by V. Komornik and P. Loreti, "Unique developments
in non-integer bases", Amer. Math. Monthly **105** (1998), no. 7, 636–639; the base-$16$ central-interval
orbit formulation below is proved directly by the self-contained paper argument recorded here and is new
to this project's formalization.)*

1. **Sharp universal irrational central-interval threshold (queued Cycle 10 Core Lean target, distinct from `V`):**
   Define $t_j := \operatorname{popcount}(j) \bmod 2 \in \{0, 1\}$ ($t = 0110100110010110\dots$) and
   $$\tau_{\mathrm{TM}} := 15 \sum_{j=0}^\infty t_j 16^{-(j+1)} \approx 0.0622701682$$
   (certified in `s1_gate1_probe_v5.py` via $\frac{6227016815}{10^{11}} < \sum_{j=0}^{15} 15 t_j 16^{-(j+1)} < \tau_{\mathrm{TM}} < \sum_{j=0}^{15} 15 t_j 16^{-(j+1)} + 16^{-16} < \frac{6227016825}{10^{11}}$,
   with $1/17 < 255/4096 < 16/257 < \tau_{\mathrm{TM}} < 271/4352 < 1/16$).
   - *Theorem claim:* For **every** irrational $x \in \mathbb{R} \setminus \mathbb{Q}$, **every**
     $\delta < \tau_{\mathrm{TM}}$, and **every** $N \in \mathbb{N}$, there exists $n \ge N$ such that
     $\delta < \operatorname{fract}(16^n x) < 1 - \delta$ (transferring unconditionally via `irrational_pi`
     to `Real.pi`, `bbpRecurrence (n + 1)`, and every $M_u \neq 0$ `bbpMultiShiftPrefix`).
   - *Self-contained paper proof sketch (for Cycle 10 Lean formalization):* Suppose $x \notin \mathbb{Q}$
     eventually avoids $(\delta, 1 - \delta)$ for some $\delta < \tau_{\mathrm{TM}} < 1/16$ from shift $N_0$
     onward. Then every hexadecimal digit of $\operatorname{fract}(16^{N_0} x)$ lies in $\{0, \mathrm{F}\}$,
     encoding an aperiodic binary word $u \in \{0, 1\}^{\mathbb{N}}$ such that every suffix of $u$
     starting with $0$, and the bitwise complement $\bar{w}$ of every suffix $w$ starting with $1$, is
     lexicographically $\le t = 01101001\dots$. Discard the finite initial constant run of $u$ (whose
     length need not be bounded, as $u = 0^m t$ for $16^{-m}\tau_{\mathrm{TM}}$ illustrates; the initial
     run is finite because $u$ is aperiodic, hence neither $0^\infty$ nor $1^\infty$). Every subsequent
     maximal run is preceded by the opposite bit and therefore has length at most $2$, since `0111` and `1000`
     are forbidden by $t = 0110\dots$. Any subsequent doublet `11` is preceded by `0`, and suffix comparison
     with `01101001...` forces that prefix to continue as either `01100` or `0110100` (indeed, both `011011`
     and `0110101` are forbidden by the lexicographic bound $\le 01101001\dots$), so the next doublet (`00`)
     begins at even distance $2$ or $4$ from the preceding doublet; bitwise complementation gives the identical
     distance-$2$-or-$4$ rule starting from any subsequent doublet `00`. Because $u$ is aperiodic (not
     eventually alternating $(01)^\infty$ or $(10)^\infty$), doublets occur cofinally, and all doublets
     after the discarded initial run start in one fixed parity class; pairing consecutive positions from the
     opposite parity partitions a tail of $u$ into aligned blocks $\mu(0) = 01$ and $\mu(1) = 10$
     ($u_{\ge S_1} = \mu(v)$ for an aperiodic word $v$). Because $\mu$ preserves strict lexicographic
     order, commutes with bitwise complementation, and fixes $t = \mu(t)$, $v$ inherits the same suffix bounds.
     Iterating $k$ times yields a depth-dependent offset $S_k$ such that $u_{\ge S_k} = \mu^k(v_k)$ is tiled
     by $\mu^k(0)$ and $\mu^k(1)$ (the length-$2^k$ Thue–Morse blocks, both occurring infinitely often by
     aperiodicity). Choosing $k$ with $16^{-2^k} < \tau_{\mathrm{TM}} - \delta$ produces arbitrarily late
     aligned `0`-blocks whose real value is $\ge \tau_{\mathrm{TM}} - 16^{-2^k} > \delta$, contradiction.
   - *Sharpness among irrationals:* Even shifts of $t$ reduce by $\mu$-desubstitution ($t_{\ge 2m} = \mu(t_{\ge m})$),
     while odd shifts of $t$ starting with $0$ begin `001` or `010`, both lexicographically smaller than `011`, so
     $\operatorname{fract}(16^n \tau_{\mathrm{TM}}) \notin (\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$
     for all $n \in \mathbb{N}$. Independently of any previously assumed aperiodicity, $t = \mu(t)$ implies
     $t_{2m} \neq t_{2m+1}$ for all $m \ge 0$ (no doublet of $t$ starts at an even index), whereas the
     explicit identities $t_{4n+1} = t_{4n+2} = 1 - t_n$ supply cofinally many doublets starting at odd
     indices $4n + 1$; if $\tau_{\mathrm{TM}}$ were rational, dividing powers of $2$ out of any eventual
     period of its base-$16$ digits via $t_m = t_{2m}$ would yield an odd eventual period $q \ge 1$ of $t$,
     shifting sufficiently late odd-index doublets $(4n + 1, 4n + 2)$ into the forbidden even parity class.
2. **Quantified critical endpoint carry-block implication ($\delta = \tau_{\mathrm{TM}}$):**
   Write $A(x) :\iff \exists N_0 \in \mathbb{N},\; \forall n \ge N_0,\; \operatorname{fract}(16^n x) \notin (\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$.
   For any irrational $x \notin \mathbb{Q}$, the desubstitution tiling above yields the exact quantified
   implication (with depth-dependent alignment offset $S_k$, since e.g. once-shifted Thue–Morse has no
   $k$-independent common alignment offset):
   $$A(x) \implies \forall k \ge 1,\; \exists S_k \in \mathbb{N},\; \forall j \ge 0,\quad \bigl\lVert (16^\ell + 1)\,16^{S_k + j 2^k} x\bigr\rVert_{\mathbb{R}/\mathbb{Z}} \le 16^{-\ell}, \qquad \ell := 2^{k-1}.$$
   *Arithmetic verification:* Put $B := 16^\ell$. Either aligned $\{0, \mathrm{F}\} $-block of length $2^k = 2\ell$
   consists of complementary half-blocks $(a, B - 1 - a)$ ($0 \le a < B$), so its integer value is
   $U = a B + (B - 1 - a) = (a + 1)(B - 1)$ (divisible by $16^\ell - 1$). At any aligned shift $s = S_k + j 2^k$,
   $\operatorname{fract}(16^s x) = (U + z) / B^2$ with $0 \le z < 1$, hence
   $$(B + 1)\operatorname{fract}(16^s x) - (a + 1) = \frac{(B + 1) z - (a + 1)}{B^2} \in \left[-\frac{1}{B},\, \frac{1}{B}\right],$$
   giving $\bigl\lVert (16^\ell + 1) 16^s x\bigr\rVert_{\mathbb{R}/\mathbb{Z}} \le 16^{-\ell}$.
   - *Specialization to $\pi$ and falsification contrapositive (unrun Cycle 10+ paper/exact-arithmetic test):*
     Specializing to $x = \pi$ requires assuming $A(\pi)$; conversely, proving for **one** fixed depth
     $k \ge 1$ ($\ell = 2^{k-1}$) that **every** residue class $r \in \{0, \dots, 2^k - 1\}$ admits
     arbitrarily large $j$ with $\bigl\lVert (16^\ell + 1) 16^{r + j 2^k} \pi\bigr\rVert_{\mathbb{R}/\mathbb{Z}} > 16^{-\ell}$
     refutes $A(\pi)$ and pushes $\pi$ strictly past $\tau_{\mathrm{TM}}$ (testing against $\tau_{\mathrm{TM}}$ and
     `globalCrossAnchorReal` controls first).

### 5.5 Frozen Cycle 9 `(S1)` `Gate 1` probe source and execution receipt

#### `/tmp/pi-m4-cycle9-s1-probe-20261226/s1_gate1_probe_v5.py` (SHA-256 `8e873207fa273301c0bb557ec1edb79dbe69847bfcb2571bbd29faca9abe59ff`)

```python
#!/usr/bin/env python3
r"""Exact-arithmetic Gate 1 probe (v5) for Orthogonal Non-BBP Basis (S1):
Tunable Padé / Beukers / Wronskian period-integral families vs. negative-control impostors.

Implements the parameterized Gate 1 screening contract in docs/m4-non-bbp-candidate-bases.md §3.1:
- All rational approximants, certified interval enclosures for pi and tau_TM, usable shift horizons
  T_n(eta), consecutive Wronskians, post-preperiod cell assignments, collision counts, exact integer
  scale comparisons (16^(L_n) vs. q_{n,odd}), and interval-avoidance checks run in 100% exact
  rational/integer arithmetic (fail-closed on python -O). Floating-point is used solely to format
  human-readable display columns (log_16(q_{n,odd}), L_n / log_16(q_{n,odd}), uniform reference
  expectations, and maximum common-window separation).
- Certified rational enclosure [pi_lo, pi_hi] for pi using the kernel-checked BBP partial sum S_M
  and abs_bbpTail_le bound 0 < pi - S_M <= 8 / (15 * (8*M + 9) * 16^M) at M = 220 (certified
  enclosure width pi_hi - pi_lo < 16^-220, with floor(16^220 * pi_lo) == floor(16^220 * pi_hi)
  explicitly checked).
- Certified 10-decimal-place rounding enclosure for the sharp irrational Thue-Morse threshold
  tau_TM = 15 * sum_{j>=0} t_j 16^-(j+1): verifies both endpoints of [tm_lo_16, tm_hi_16] lie
  strictly inside (6227016815 / 10^11, 6227016825 / 10^11), certifying 0.0622701682 (10 d.p.) and
  1/17 < 255/4096 < 16/257 < tm_lo_16 < tm_hi_16 < 271/4352 < 1/16.
- Strict cell-interior margin eta = 1 / 1024 at word depth w = 2 (H = 16^2 = 256, cell width
  1 / 256 = 4 * eta, leaving an open interior core of width 1 / 512 > 0 inside every 256-cell).
- Evaluates four exact period-integral / Padé families for theta = r * pi + s:
  (S1-A) Dalzell-Lucas [0, 1] period integral (theta = pi):
         I_n = int_0^1 x^(4n) (1 - x)^(4n) / (1 + x^2) dx = (-1)^n 4^(n-1) * pi - B_n,
         with consecutive Wronskians W_n != 0 verified on 1 <= n <= 19 and sample rows
         n in {2, 4, 8, 12, 16, 20}.
  (S1-B) Legendre-Stieltjes Padé [n-1 / n] over Q(i) poles +/- i (theta = pi / 4):
         2^(2n) int_0^1 P_{2n}(w) / (1 + w^2) dw = A_n * (pi / 4) - B_n (A_n = 2^(2n) P_{2n}(i)),
         with consecutive Wronskians W_n != 0 verified on 1 <= n <= 32, sample rows
         n in {4, 8, 16, 24, 32}, and scaled combinations A_24 + lam * A_25 (lam in {-1, 0, 1, 2}),
         representing effective unscaled polynomial weights P_48(w) + 4*lam * P_50(w) with
         4*lam in {-4, 0, 4, 8}.
  (S1-C) Higher-pole real even period integral on [0, 1] (theta = pi / 4):
         int_0^1 w^(2n) (1 - w^2)^(2n) / (1 + w^2)^(n + 1) dw = A_n * (pi / 4) - B_n
         (purely even integrand so log 2 vanishes identically), with W_n != 0 verified on 1 <= n <= 19
         and sample rows n in {4, 8, 12, 16, 20}.
  (S1-D) Simplified Hata-type two-factor symmetric Q(i) contour period integral (theta = pi / 4,
         incorporating #4 Q(i) contour splitting inside (S1); inspired by M. Hata, Acta Arith. 63
         (1993), 335-349 and J. Number Theory 43 (1993), 51-67):
         (1 / (2i)) int_{1-i}^{1+i} (z^2 - 2z + 2)^(2n) (z - 1)^(2n) / z^(3n + 1) dz
           = A_n * (pi / 4) - B_n,
         with consecutive Wronskians W_n != 0 verified on 1 <= n <= 24 and exact integer inequality
         16^(L_n) > q_{n,odd} (with a_n = 0) verified on the sampled rows n in {4, 8, 12, 16, 20, 24}
         (finite row checks only; no asymptotic irrationality-measure theorem is claimed from finite rows).
- Side-by-side against two negative-control impostors with full column parity:
  (IMP-1) Sparse-block high-order rational impostor R_m = 1 / (16^m - 1) at m = 38 (exact
          ord_{q_odd}(16) = 38, occupying only 3 of 256 cells {0, 1, 16} and avoiding (1/15, 1)
          across all 38 shifts).
  (IMP-2) Certified exact continued-fraction convergents p_k / q_k of avoiding Thue-Morse tau_TM
          (retaining one extra certified convergent k + 1 beyond the displayed rows so both backward
          and forward consecutive unimodular determinants p_k q_{k+1} - p_{k+1} q_k = +/- 1 != 0
          are verified for every displayed convergent; at k in {75, 76}, a_k = 0, ord_{q_odd}(16) > 50000,
          and 16^(L_k) > q_{k,odd} with exact integer rounding enclosures
          q_{75,odd}^3905 < 16^(2000 * L_75) < q_{75,odd}^3907 and q_{76,odd}^3907 < 16^(2000 * L_76) < q_{76,odd}^3909
          (certifying L_75 / log_16(q_{75,odd}) in (1.9525, 1.9535) -> 1.953 and
          L_76 / log_16(q_{76,odd}) in (1.9535, 1.9545) -> 1.954 to 3 d.p.),
          occupying 4/256 cells with 832 and 858 circular near-collisions and avoiding (1/16, 15/16) across
          J_k(eta); at k = 74, a_74 = 5, t_0 = 2, L_74 = 77, ord_{q_odd}(16) > 50000, occupying 5/256 cells
          with 794 near-collisions and avoiding (1/16, 15/16)).
- Strategic Gate 1 outcome: Passing all assertions certifies exact arithmetic consistency on the
  evaluated finite grids; strategically, standalone (S1) dispersion does NOT advance to Gate 2.
"""

from fractions import Fraction
import math

if not __debug__:
    raise RuntimeError("Verification requires enabled assertions (do not run with python -O).")


def certified_pi_interval(M: int = 220) -> tuple[Fraction, Fraction]:
    """Returns exact certified [pi_lo, pi_hi] using BBP partial sum S_M and
    0 < pi - S_M <= 8 / (15 * (8*M + 9) * 16^M)."""
    s = Fraction(0)
    p16 = 1
    for j in range(M + 1):
        aj = (
            Fraction(4, 8 * j + 1)
            - Fraction(2, 8 * j + 4)
            - Fraction(1, 8 * j + 5)
            - Fraction(1, 8 * j + 6)
        )
        s += Fraction(aj, p16)
        p16 *= 16
    err = Fraction(8, 15 * (8 * M + 9) * (16**M))
    hi = s + err
    assert err < Fraction(1, 16**M)
    assert ((16**M) * s).numerator // ((16**M) * s).denominator == (
        ((16**M) * hi).numerator // ((16**M) * hi).denominator
    )
    return s, hi


def factor_2adic(q: int) -> tuple[int, int]:
    assert q > 0
    a = 0
    while (q & 1) == 0:
        q >>= 1
        a += 1
    return a, q


def mult_order_16(q_odd: int, cap: int = 50000) -> str:
    assert q_odd >= 1 and (q_odd & 1) == 1
    if q_odd == 1:
        return "1"
    cur = 16 % q_odd
    for t in range(1, cap + 1):
        if cur == 1:
            return str(t)
        cur = (cur * 16) % q_odd
    return f">{cap}"


def exact_fract(q: Fraction) -> Fraction:
    fl = q.numerator // q.denominator
    fr = q - fl
    assert Fraction(0) <= fr < Fraction(1)
    return fr


def rat_circle_norm(q: Fraction) -> Fraction:
    fr = exact_fract(q)
    return fr if fr <= Fraction(1) - fr else Fraction(1) - fr


def rat_hex_near_collision_count(R: Fraction, L: int, H: int) -> int:
    thresh = Fraction(1, H)
    pts = [(16**i) * R for i in range(L)]
    cnt = 0
    for i in range(L):
        for j in range(i + 1, L):
            if rat_circle_norm(pts[j] - pts[i]) <= thresh:
                cnt += 1
    return cnt


def certified_usable_horizon(
    approx: Fraction, theta_lo: Fraction, theta_hi: Fraction, eta: Fraction, max_t: int = 300
) -> int:
    diff_lo = approx - theta_hi
    diff_hi = approx - theta_lo
    max_abs_err = max(abs(diff_lo), abs(diff_hi))
    min_abs_err = Fraction(0) if (diff_lo <= 0 <= diff_hi) else min(abs(diff_lo), abs(diff_hi))
    assert min_abs_err > 0, "Increase certified enclosure precision M!"

    T = -1
    for t in range(max_t + 1):
        scale = 16**t
        ub = scale * max_abs_err
        lb = scale * min_abs_err
        if ub < eta:
            T = t
        elif lb >= eta:
            return T
        else:
            raise AssertionError(f"Ambiguous enclosure at t={t}: lb={lb}, ub={ub}")
    raise AssertionError("Exceeded max_t")


# --- Family (S1-A): Dalzell-Lucas int_0^1 x^(4n) (1 - x)^(4n) / (1 + x^2) dx ---
def poly_div_1_plus_x2(coeffs: list[Fraction]) -> tuple[list[Fraction], Fraction, Fraction]:
    c = list(coeffs)
    d = len(c) - 1
    if d < 2:
        v = c[0] if d >= 0 else Fraction(0)
        u = c[1] if d >= 1 else Fraction(0)
        return [], u, v
    q = [Fraction(0)] * (d - 1)
    for k in range(d, 1, -1):
        qk = c[k]
        q[k - 2] = qk
        c[k - 2] -= qk
    return q, c[1], c[0]


def dalzell_lucas_pair(n: int) -> tuple[Fraction, Fraction]:
    assert n >= 1
    deg = 8 * n
    coeffs = [Fraction(0)] * (deg + 1)
    for j in range(4 * n + 1):
        coeffs[4 * n + j] = Fraction(((-1) ** j) * math.comb(4 * n, j))
    q, u, v = poly_div_1_plus_x2(coeffs)
    assert u == 0 and v == (-4) ** n
    int_q = sum(q[k] / (k + 1) for k in range(len(q)))
    A_n = Fraction(((-1) ** n) * (4 ** (n - 1)))
    B_n = -int_q
    return A_n, B_n


# --- Family (S1-B): Legendre-Stieltjes Padé [n-1 / n] int_0^1 P_{2n}(w) / (1 + w^2) dw ---
def legendre_even_poly_scaled(n: int) -> list[int]:
    out = [0] * (n + 1)
    for k in range(n + 1):
        m = n - k
        out[m] = ((-1) ** k) * math.comb(2 * n, k) * math.comb(4 * n - 2 * k, 2 * n)
    return out


def legendre_stieltjes_pair(n: int) -> tuple[int, Fraction]:
    r"""Returns (A_n, B_n) with A_n = 2^(2n) P_{2n}(i) in Z \ {0} and B_n in Q such that
    2^(2n) int_0^1 P_{2n}(w) / (1 + w^2) dw = A_n * (pi / 4) - B_n."""
    c_even = legendre_even_poly_scaled(n)
    c = list(c_even)
    q_even = [0] * n
    for m in range(n, 0, -1):
        qm = c[m]
        q_even[m - 1] = qm
        c[m - 1] -= qm
    A_n = c[0]
    assert A_n == sum(c_even[m] * ((-1) ** m) for m in range(n + 1)) and A_n != 0
    B_n = -sum(Fraction(q_even[m], 2 * m + 1) for m in range(n))
    return A_n, B_n


# --- Family (S1-C): Higher-pole int_0^1 w^(2n) (1 - w^2)^(2n) / (1 + w^2)^(n + 1) dw ---
def int_inv_1_plus_w2_pow(r: int) -> tuple[Fraction, Fraction]:
    """Returns (alpha_r, beta_r) such that J_r := int_0^1 dw / (1 + w^2)^r = alpha_r*(pi/4) + beta_r.
    Since (d/dw)(w / (1 + w^2)^k) = (1 - 2k)/(1 + w^2)^k + 2k/(1 + w^2)^(k+1), integrating on [0, 1]
    yields J_{k+1} = ((2k - 1)/(2k)) * J_k + 1 / (2k * 2^k)."""
    assert r >= 1
    alpha = Fraction(1)
    beta = Fraction(0)
    for k in range(1, r):
        alpha = Fraction(2 * k - 1, 2 * k) * alpha
        beta = Fraction(2 * k - 1, 2 * k) * beta + Fraction(1, 2 * k * (2**k))
    return alpha, beta


def higher_pole_even_pair(n: int) -> tuple[Fraction, Fraction]:
    assert n >= 1
    poly_u = [0] * (3 * n + 1)
    for a in range(n + 1):
        ca = math.comb(n, a) * ((-1) ** (n - a))
        for b in range(2 * n + 1):
            cb = math.comb(2 * n, b) * (2 ** (2 * n - b)) * ((-1) ** b)
            poly_u[a + b] += ca * cb
    alpha_tot = Fraction(0)
    beta_tot = Fraction(0)
    for j, cj in enumerate(poly_u):
        if cj == 0:
            continue
        if j >= n + 1:
            deg_v = j - n - 1
            for m in range(deg_v + 1):
                beta_tot += Fraction(cj * math.comb(deg_v, m), 2 * m + 1)
        else:
            r = (n + 1) - j
            al, be = int_inv_1_plus_w2_pow(r)
            alpha_tot += cj * al
            beta_tot += cj * be
    return alpha_tot, -beta_tot


# --- Family (S1-D): Simplified Hata-type Q(i) contour-splitting period integral ---
def _poly_mul_int(a: list[int], b: list[int]) -> list[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def _poly_pow_int(a: list[int], e: int) -> list[int]:
    res = [1]
    base = list(a)
    while e > 0:
        if e & 1:
            res = _poly_mul_int(res, base)
        base = _poly_mul_int(base, base)
        e >>= 1
    return res


def _gi_pow(re_part: int, im_part: int, m: int) -> tuple[int, int]:
    ra, rb = 1, 0
    ca, cb = re_part, im_part
    while m > 0:
        if m & 1:
            ra, rb = ra * ca - rb * cb, ra * cb + rb * ca
        ca, cb = ca * ca - cb * cb, 2 * ca * cb
        m >>= 1
    return ra, rb


def hata_qi_contour_pair(n: int) -> tuple[int, Fraction]:
    assert n >= 1
    P = _poly_mul_int(_poly_pow_int([2, -2, 1], 2 * n), _poly_pow_int([-1, 1], 2 * n))
    M = 3 * n
    A_n = P[M]
    assert A_n != 0
    B_n = Fraction(0)
    for k, ck in enumerate(P):
        if ck == 0 or k == M:
            continue
        m = k - M
        if m > 0:
            _, im = _gi_pow(1, 1, m)
            B_n -= Fraction(ck * im, m)
        else:
            _, im = _gi_pow(1, -1, -m)
            B_n -= Fraction(ck * im, m * (2 ** (-m)))
    return A_n, B_n


def analyze_window(
    label: str,
    n: int,
    approx: Fraction,
    t0: int,
    T_n: int,
    w: int = 2,
) -> dict:
    q_n = approx.denominator
    a_n, q_odd = factor_2adic(q_n)
    L_n = T_n - t0 + 1 if T_n >= t0 else 0
    ord_str = mult_order_16(q_odd, cap=50000)
    H = 16**w
    fracts = [exact_fract((16**t) * approx) for t in range(t0, T_n + 1)] if L_n > 0 else []
    if L_n > 0:
        cells = [int(H * fr) for fr in fracts]
        occ = len(set(cells))
        counts: dict[int, int] = {}
        for c in cells:
            counts[c] = counts.get(c, 0) + 1
        same_cell = sum(m * (m - 1) // 2 for m in counts.values())
        R_start = (16**t0) * approx
        near_coll = rat_hex_near_collision_count(R_start, L_n, H)
        exp_near = float(Fraction(2 * L_n * (L_n - 1) // 2, H))
        avoids_1_16 = all(not (Fraction(1, 16) < fr < Fraction(15, 16)) for fr in fracts)
        avoids_1_15 = all(not (Fraction(1, 15) < fr < Fraction(1)) for fr in fracts)
    else:
        occ, same_cell, near_coll, exp_near, avoids_1_16, avoids_1_15 = 0, 0, 0, 0.0, True, True
    exceeds_qodd = (16**L_n) > q_odd
    log16_qodd = math.log(q_odd, 16) if q_odd > 1 else 0.0
    return {
        "label": label,
        "n": n,
        "a_n": a_n,
        "t0": t0,
        "T_n": T_n,
        "L_n": L_n,
        "q_odd": q_odd,
        "exceeds_qodd": exceeds_qodd,
        "log16_qodd": log16_qodd,
        "ratio_L_over_log16q": (L_n / log16_qodd) if log16_qodd > 0 else 0.0,
        "ord16": ord_str,
        "occ_256": occ,
        "C_nw": same_cell,
        "near_256": near_coll,
        "exp_near": exp_near,
        "avoids_1_16": avoids_1_16,
        "avoids_1_15": avoids_1_15,
    }


def analyze_approximant(
    label: str,
    n: int,
    approx: Fraction,
    theta_lo: Fraction,
    theta_hi: Fraction,
    eta: Fraction,
    w: int = 2,
) -> dict:
    a_n, _ = factor_2adic(approx.denominator)
    t0 = (a_n + 3) // 4
    T_n = certified_usable_horizon(approx, theta_lo, theta_hi, eta)
    return analyze_window(label, n, approx, t0, T_n, w=w)


def format_row(row: dict) -> str:
    gt = "Y" if row["exceeds_qodd"] else "N"
    return (
        f"n={row['n']:2d}: a_n={row['a_n']:2d} t0={row['t0']:2d} T_n={row['T_n']:2d} L_n={row['L_n']:2d} "
        f"16^L>q_odd={gt} log16(q_odd)={row['log16_qodd']:6.2f} L/log16(q)={row['ratio_L_over_log16q']:.3f} "
        f"ord16={row['ord16']:>6s} occ={row['occ_256']:3d}/256 C_nw={row['C_nw']:3d} "
        f"near={row['near_256']:3d} (unif={row['exp_near']:.2f})"
    )


def main() -> None:
    assert int_inv_1_plus_w2_pow(1) == (Fraction(1), Fraction(0))
    assert int_inv_1_plus_w2_pow(2) == (Fraction(1, 2), Fraction(1, 4))
    assert int_inv_1_plus_w2_pow(3) == (Fraction(3, 8), Fraction(1, 4))

    # Exact certified 10-decimal-place enclosure for tau_TM = 15 * sum_{j>=0} t_j 16^-(j+1):
    tm_lo_16 = sum(Fraction(15 * (j.bit_count() & 1), 16 ** (j + 1)) for j in range(16))
    tm_hi_16 = tm_lo_16 + Fraction(1, 16**16)
    assert Fraction(6227016815, 10**11) < tm_lo_16 < tm_hi_16 < Fraction(6227016825, 10**11)
    assert (
        Fraction(1, 17)
        < Fraction(255, 4096)
        < Fraction(16, 257)
        < tm_lo_16
        < tm_hi_16
        < Fraction(271, 4352)
        < Fraction(1, 16)
    )

    pi_lo, pi_hi = certified_pi_interval(220)
    pi4_lo, pi4_hi = pi_lo / 4, pi_hi / 4
    eta = Fraction(1, 1024)  # quarter-cell margin for w = 2 (H = 256), leaving open core 1/512 > 0

    print("=== Cycle 9 Gate 1 Exact-Arithmetic Probe v5 for Non-BBP Candidate Basis (S1) ===")
    print("Parameters: w = 2 (H = 256), eta = 1/1024 (open cell core 1/512), pi width < 16^-220.")
    print("Verified tau_TM in (0.06227016815, 0.06227016825) -> 0.0622701682 (10 d.p.), < 271/4352.\n")

    print("--- 1. (S1-A) Dalzell-Lucas [0,1] Period Integral (theta = pi) ---")
    dl_pairs = {n: dalzell_lucas_pair(n) for n in range(1, 21)}
    assert dl_pairs[1][1] / dl_pairs[1][0] == Fraction(22, 7)
    for n in range(1, 20):
        A0, B0 = dl_pairs[n]
        A1, B1 = dl_pairs[n + 1]
        assert A0 * B1 - A1 * B0 != 0
    print("Verified Dalzell-Lucas Wronskian W_n != 0 on 1 <= n <= 19.")
    for n in (2, 4, 8, 12, 16, 20):
        A_n, B_n = dl_pairs[n]
        row = analyze_approximant("S1-A", n, B_n / A_n, pi_lo, pi_hi, eta)
        print(format_row(row))

    print("\n--- 2. (S1-B) Legendre-Stieltjes Padé [n-1/n] over Q(i) (theta = pi/4) ---")
    ls_pairs = {n: legendre_stieltjes_pair(n) for n in range(1, 34)}
    for n in range(1, 33):
        A0, B0 = ls_pairs[n]
        A1, B1 = ls_pairs[n + 1]
        assert A0 * B1 - A1 * B0 != 0
    print("Verified Legendre-Stieltjes Wronskian W_n != 0 on 1 <= n <= 32.")
    for n in (4, 8, 16, 24, 32):
        A_n, B_n = ls_pairs[n]
        row = analyze_approximant("S1-B", n, B_n / A_n, pi4_lo, pi4_hi, eta)
        assert row["a_n"] == 0
        print(format_row(row))

    print(
        "\n--- 3. Tunable Multi-Weight Common-Window Collapse (S1-B at n = 24: A_24 + lam*A_25 = 2^48*(P_48 + 4*lam*P_50)) ---"
    )
    A24, B24 = ls_pairs[24]
    A25, B25 = ls_pairs[25]
    base_approx = B24 / A24
    row_base = analyze_approximant("lam=0", 24, base_approx, pi4_lo, pi4_hi, eta)
    for lam in (-1, 0, 1, 2):
        eff_w = 4 * lam
        Am = A24 + lam * A25
        Bm = B24 + lam * B25
        assert Am != 0
        app_m = Bm / Am
        row_m = analyze_approximant(f"lam={lam}", 24, app_m, pi4_lo, pi4_hi, eta)
        T_common = min(row_base["T_n"], row_m["T_n"])
        max_sep = max(rat_circle_norm((16**t) * (app_m - base_approx)) for t in range(T_common + 1))
        assert max_sep < 2 * eta
        print(
            f"lam={lam:2d} (4*lam={eff_w:2d}): a_n={row_m['a_n']} T_n={row_m['T_n']:2d} T_common={T_common:2d} "
            f"L_n={row_m['L_n']:2d} log16(q_odd)={row_m['log16_qodd']:6.2f} occ={row_m['occ_256']:3d}/256 "
            f"C_nw={row_m['C_nw']:2d} near={row_m['near_256']:2d} "
            f"max_sep={float(max_sep):.3e} (< 2*eta={float(2*eta):.3e})"
        )

    print("\n--- 4. (S1-C) Higher-Pole Even Integral int_0^1 w^(2n)(1-w^2)^(2n)/(1+w^2)^(n+1) dw ---")
    hp_pairs = {n: higher_pole_even_pair(n) for n in range(1, 21)}
    for n in range(1, 20):
        A0, B0 = hp_pairs[n]
        A1, B1 = hp_pairs[n + 1]
        assert A0 * B1 - A1 * B0 != 0
    print("Verified Higher-Pole Even Wronskian W_n != 0 on 1 <= n <= 19.")
    for n in (4, 8, 12, 16, 20):
        A_n, B_n = hp_pairs[n]
        row = analyze_approximant("S1-C", n, B_n / A_n, pi4_lo, pi4_hi, eta)
        print(format_row(row))

    print("\n--- 5. (S1-D) Simplified Hata-Type Q(i) Contour Integral (theta = pi/4, 16^L_n > q_{n,odd}) ---")
    hata_pairs = {n: hata_qi_contour_pair(n) for n in range(1, 26)}
    for n in range(1, 25):
        A0, B0 = hata_pairs[n]
        A1, B1 = hata_pairs[n + 1]
        assert A0 * B1 - A1 * B0 != 0
    print("Verified Hata-type Q(i) Wronskian W_n != 0 on 1 <= n <= 24.")
    for n in (4, 8, 12, 16, 20, 24):
        A_n, B_n = hata_pairs[n]
        row = analyze_approximant("S1-D", n, B_n / A_n, pi4_lo, pi4_hi, eta)
        assert row["a_n"] == 0 and row["exceeds_qodd"]
        print(format_row(row))

    print("\n--- 6. Negative-Control Impostors (Full Column Parity & Interval Avoidance) ---")
    m_imp = 38
    R_imp1 = Fraction(1, 16**m_imp - 1)
    row_imp1 = analyze_window("IMP-1", m_imp, R_imp1, 0, m_imp - 1, w=2)
    assert row_imp1["ord16"] == "38" and row_imp1["occ_256"] == 3 and row_imp1["avoids_1_15"]
    print("IMP-1 (1/(16^38 - 1))  " + format_row(row_imp1) + " avoids_(1/15,1)=True")

    # IMP-2: Certified continued-fraction convergents of avoiding Thue-Morse tau_TM
    # Use M_tm = 90 so at least one additional certified convergent exists AFTER the 3 displayed
    # convergents, ensuring both backward and forward unimodular determinants are checked!
    M_tm = 90
    tm_lo = sum(Fraction(15 * (j.bit_count() & 1), 16 ** (j + 1)) for j in range(M_tm))
    tm_hi = tm_lo + Fraction(1, 16**M_tm)
    x_lo, x_hi = tm_lo, tm_hi
    p_prev, p_cur = 0, 1
    q_prev, q_cur = 1, 0
    cf_convs: list[Fraction] = []
    while True:
        a_lo = x_lo.numerator // x_lo.denominator
        a_hi = x_hi.numerator // x_hi.denominator
        if a_lo != a_hi:
            break
        p_prev, p_cur = p_cur, a_lo * p_cur + p_prev
        q_prev, q_cur = q_cur, a_lo * q_cur + q_prev
        if q_cur > 1:
            cf_convs.append(Fraction(p_cur, q_cur))
        rem_lo = x_lo - a_lo
        rem_hi = x_hi - a_hi
        if rem_lo == 0 or rem_hi == 0:
            break
        x_lo, x_hi = Fraction(1) / rem_hi, Fraction(1) / rem_lo
    assert len(cf_convs) >= 77
    for k_idx in range(len(cf_convs) - 1):
        c0, c1 = cf_convs[k_idx], cf_convs[k_idx + 1]
        assert abs(c0.numerator * c1.denominator - c1.numerator * c0.denominator) == 1
    # Display fixed certified indices k in (74, 75, 76) (0-based 73, 74, 75), with k=77 also in cf_convs
    assert len(cf_convs) >= 77  # 0-based index 76 (1-based k = 77) is present, checking forward det at k = 76!
    for k_1based in (74, 75, 76):
        conv = cf_convs[k_1based - 1]
        row_tm = analyze_approximant("IMP-2", k_1based, conv, tm_lo, tm_hi, eta)
        assert row_tm["exceeds_qodd"] and row_tm["avoids_1_16"] and row_tm["ord16"] == ">50000"
        if k_1based == 74:
            assert (
                row_tm["a_n"] == 5
                and row_tm["t0"] == 2
                and row_tm["L_n"] == 77
                and row_tm["occ_256"] == 5
                and row_tm["near_256"] == 794
            )
        else:
            q_odd = row_tm["q_odd"]
            L_k = row_tm["L_n"]
            assert (
                row_tm["a_n"] == 0
                and row_tm["t0"] == 0
                and row_tm["occ_256"] == 4
                and row_tm["near_256"] == (832 if k_1based == 75 else 858)
                and (
                    (q_odd**3905 < (1 << (8000 * L_k)) < q_odd**3907)
                    if k_1based == 75
                    else (q_odd**3907 < (1 << (8000 * L_k)) < q_odd**3909)
                )
            )
        print("IMP-2 (tau_TM CF conv) " + format_row(row_tm) + " avoids_(1/16,15/16)=True")

    print("\nARITHMETIC CONSISTENCY CHECKS (v5) PASSED.")
    print("STRATEGIC GATE 1 OUTCOME: DO NOT PROMOTE standalone (S1) dispersion to Gate 2")
    print("  (common-window multi-weight separation < 2*eta; IMP-2 rows k=75,76 satisfy W_k=+/-1,")
    print("   a_k=0 & 16^L > q_odd while occupying 4/256 cells and avoiding (1/16, 15/16) on J_k(eta)).")


if __name__ == "__main__":
    main()
```

#### `/tmp/pi-m4-cycle9-s1-probe-20261226/receipt_v5.txt` (SHA-256 `3c32273affe54d0b913824b6cf0daebbbb7ba11ba29331712692845569e01d1c`)

```text
=== Cycle 9 Gate 1 Exact-Arithmetic Probe v5 for Non-BBP Candidate Basis (S1) ===
Parameters: w = 2 (H = 256), eta = 1/1024 (open cell core 1/512), pi width < 16^-220.
Verified tau_TM in (0.06227016815, 0.06227016825) -> 0.0622701682 (10 d.p.), < 271/4352.

--- 1. (S1-A) Dalzell-Lucas [0,1] Period Integral (theta = pi) ---
Verified Dalzell-Lucas Wronskian W_n != 0 on 1 <= n <= 19.
n= 2: a_n= 0 t0= 0 T_n= 2 L_n= 3 16^L>q_odd=N log16(q_odd)=  3.47 L/log16(q)=0.865 ord16=    15 occ=  3/256 C_nw=  0 near=  0 (unif=0.02)
n= 4: a_n= 3 t0= 1 T_n= 7 L_n= 7 16^L>q_odd=N log16(q_odd)=  8.69 L/log16(q)=0.805 ord16=  3465 occ=  6/256 C_nw=  1 near=  1 (unif=0.16)
n= 8: a_n=10 t0= 3 T_n=17 L_n=15 16^L>q_odd=N log16(q_odd)= 20.59 L/log16(q)=0.729 ord16=>50000 occ= 13/256 C_nw=  2 near=  3 (unif=0.82)
n=12: a_n=20 t0= 5 T_n=27 L_n=23 16^L>q_odd=N log16(q_odd)= 28.41 L/log16(q)=0.810 ord16=>50000 occ= 21/256 C_nw=  2 near=  4 (unif=1.98)
n=16: a_n=25 t0= 7 T_n=37 L_n=31 16^L>q_odd=N log16(q_odd)= 43.45 L/log16(q)=0.713 ord16=>50000 occ= 30/256 C_nw=  1 near=  4 (unif=3.63)
n=20: a_n=36 t0= 9 T_n=47 L_n=39 16^L>q_odd=N log16(q_odd)= 54.39 L/log16(q)=0.717 ord16=>50000 occ= 36/256 C_nw=  4 near=  7 (unif=5.79)

--- 2. (S1-B) Legendre-Stieltjes Padé [n-1/n] over Q(i) (theta = pi/4) ---
Verified Legendre-Stieltjes Wronskian W_n != 0 on 1 <= n <= 32.
n= 4: a_n= 0 t0= 0 T_n= 2 L_n= 3 16^L>q_odd=N log16(q_odd)=  3.96 L/log16(q)=0.758 ord16=  2499 occ=  3/256 C_nw=  0 near=  0 (unif=0.02)
n= 8: a_n= 0 t0= 0 T_n= 7 L_n= 8 16^L>q_odd=N log16(q_odd)=  9.96 L/log16(q)=0.803 ord16=>50000 occ=  8/256 C_nw=  0 near=  0 (unif=0.22)
n=16: a_n= 0 t0= 0 T_n=17 L_n=18 16^L>q_odd=N log16(q_odd)= 23.57 L/log16(q)=0.764 ord16=>50000 occ= 17/256 C_nw=  1 near=  2 (unif=1.20)
n=24: a_n= 0 t0= 0 T_n=27 L_n=28 16^L>q_odd=N log16(q_odd)= 35.02 L/log16(q)=0.800 ord16=>50000 occ= 27/256 C_nw=  1 near=  4 (unif=2.95)
n=32: a_n= 0 t0= 0 T_n=38 L_n=39 16^L>q_odd=N log16(q_odd)= 45.84 L/log16(q)=0.851 ord16=>50000 occ= 37/256 C_nw=  2 near=  6 (unif=5.79)

--- 3. Tunable Multi-Weight Common-Window Collapse (S1-B at n = 24: A_24 + lam*A_25 = 2^48*(P_48 + 4*lam*P_50)) ---
lam=-1 (4*lam=-4): a_n=0 T_n=28 T_common=27 L_n=29 log16(q_odd)= 36.01 occ= 28/256 C_nw= 1 near= 4 max_sep=7.014e-05 (< 2*eta=1.953e-03)
lam= 0 (4*lam= 0): a_n=0 T_n=27 T_common=27 L_n=28 log16(q_odd)= 35.02 occ= 27/256 C_nw= 1 near= 4 max_sep=0.000e+00 (< 2*eta=1.953e-03)
lam= 1 (4*lam= 4): a_n=0 T_n=29 T_common=27 L_n=30 log16(q_odd)= 36.61 occ= 29/256 C_nw= 1 near= 4 max_sep=7.656e-05 (< 2*eta=1.953e-03)
lam= 2 (4*lam= 8): a_n=0 T_n=29 T_common=27 L_n=30 log16(q_odd)= 36.21 occ= 29/256 C_nw= 1 near= 4 max_sep=7.485e-05 (< 2*eta=1.953e-03)

--- 4. (S1-C) Higher-Pole Even Integral int_0^1 w^(2n)(1-w^2)^(2n)/(1+w^2)^(n+1) dw ---
Verified Higher-Pole Even Wronskian W_n != 0 on 1 <= n <= 19.
n= 4: a_n= 0 t0= 0 T_n= 4 L_n= 5 16^L>q_odd=Y log16(q_odd)=  4.14 L/log16(q)=1.208 ord16=  9345 occ=  5/256 C_nw=  0 near=  0 (unif=0.08)
n= 8: a_n= 0 t0= 0 T_n=11 L_n=12 16^L>q_odd=Y log16(q_odd)= 10.94 L/log16(q)=1.097 ord16=>50000 occ= 12/256 C_nw=  0 near=  1 (unif=0.52)
n=12: a_n= 0 t0= 0 T_n=19 L_n=20 16^L>q_odd=Y log16(q_odd)= 18.62 L/log16(q)=1.074 ord16=>50000 occ= 19/256 C_nw=  1 near=  2 (unif=1.48)
n=16: a_n= 0 t0= 0 T_n=26 L_n=27 16^L>q_odd=N log16(q_odd)= 30.20 L/log16(q)=0.894 ord16=>50000 occ= 26/256 C_nw=  1 near=  3 (unif=2.74)
n=20: a_n= 0 t0= 0 T_n=33 L_n=34 16^L>q_odd=N log16(q_odd)= 36.72 L/log16(q)=0.926 ord16=>50000 occ= 32/256 C_nw=  2 near=  6 (unif=4.38)

--- 5. (S1-D) Simplified Hata-Type Q(i) Contour Integral (theta = pi/4, 16^L_n > q_{n,odd}) ---
Verified Hata-type Q(i) Wronskian W_n != 0 on 1 <= n <= 24.
n= 4: a_n= 0 t0= 0 T_n= 7 L_n= 8 16^L>q_odd=Y log16(q_odd)=  7.13 L/log16(q)=1.121 ord16=>50000 occ=  8/256 C_nw=  0 near=  0 (unif=0.22)
n= 8: a_n= 0 t0= 0 T_n=17 L_n=18 16^L>q_odd=Y log16(q_odd)= 15.32 L/log16(q)=1.175 ord16=>50000 occ= 17/256 C_nw=  1 near=  2 (unif=1.20)
n=12: a_n= 0 t0= 0 T_n=28 L_n=29 16^L>q_odd=Y log16(q_odd)= 22.59 L/log16(q)=1.284 ord16=>50000 occ= 28/256 C_nw=  1 near=  4 (unif=3.17)
n=16: a_n= 0 t0= 0 T_n=38 L_n=39 16^L>q_odd=Y log16(q_odd)= 34.01 L/log16(q)=1.147 ord16=>50000 occ= 37/256 C_nw=  2 near=  6 (unif=5.79)
n=20: a_n= 0 t0= 0 T_n=47 L_n=48 16^L>q_odd=Y log16(q_odd)= 43.10 L/log16(q)=1.114 ord16=>50000 occ= 46/256 C_nw=  2 near=  9 (unif=8.81)
n=24: a_n= 0 t0= 0 T_n=58 L_n=59 16^L>q_odd=Y log16(q_odd)= 49.31 L/log16(q)=1.197 ord16=>50000 occ= 55/256 C_nw=  4 near= 12 (unif=13.37)

--- 6. Negative-Control Impostors (Full Column Parity & Interval Avoidance) ---
IMP-1 (1/(16^38 - 1))  n=38: a_n= 0 t0= 0 T_n=37 L_n=38 16^L>q_odd=Y log16(q_odd)= 38.00 L/log16(q)=1.000 ord16=    38 occ=  3/256 C_nw=630 near=666 (unif=5.49) avoids_(1/15,1)=True
IMP-2 (tau_TM CF conv) n=74: a_n= 5 t0= 2 T_n=78 L_n=77 16^L>q_odd=Y log16(q_odd)= 39.17 L/log16(q)=1.966 ord16=>50000 occ=  5/256 C_nw=769 near=794 (unif=22.86) avoids_(1/16,15/16)=True
IMP-2 (tau_TM CF conv) n=75: a_n= 0 t0= 0 T_n=78 L_n=79 16^L>q_odd=Y log16(q_odd)= 40.45 L/log16(q)=1.953 ord16=>50000 occ=  4/256 C_nw=832 near=832 (unif=24.07) avoids_(1/16,15/16)=True
IMP-2 (tau_TM CF conv) n=76: a_n= 0 t0= 0 T_n=79 L_n=80 16^L>q_odd=Y log16(q_odd)= 40.94 L/log16(q)=1.954 ord16=>50000 occ=  4/256 C_nw=858 near=858 (unif=24.69) avoids_(1/16,15/16)=True

ARITHMETIC CONSISTENCY CHECKS (v5) PASSED.
STRATEGIC GATE 1 OUTCOME: DO NOT PROMOTE standalone (S1) dispersion to Gate 2
  (common-window multi-weight separation < 2*eta; IMP-2 rows k=75,76 satisfy W_k=+/-1,
   a_k=0 & 16^L > q_odd while occupying 4/256 cells and avoiding (1/16, 15/16) on J_k(eta)).
```

---

## 6. Research Cycle 10 `(S2) + (S1-D)` single-return `Gate 1` refutation and Cycle 11 `(S3)` subshift scout queue (2026-12-26 UTC)

### 6.1 Executed `#2` Scout `Gate 1` outcome: two-denominator `(S2) + (S1-D)` single-return relations

In Research Cycle 10 ([`m4-thuemorse-threshold.md` §2.2](m4-thuemorse-threshold.md#22-part-b--2-scout-gate-1-exhaustive-1--n--23-s2--s1-d-single-return-screen), frozen checker `/tmp/pi-m4-cycle10-probes-20261226/cycle10_probe_v4.py` `27,705` bytes, SHA-256 `eb4587b86a7bb4057f7a5c5f5cf06577c151e9c56880dd014708ce1c9da87d03`, receipt `receipt_v4.txt` `4,068` bytes, SHA-256 `22fc8c28ed64401468abb841fc6ce92fb205c025bfd1f1683d310e2a8b75bcbc`), Carbon computed `25` reduced `(S1-D)` Hata-type $\mathbb{Q}(i)$ contour approximants $u_n / q_n$ ($1 \le n \le 25$, verifying $u_1 / q_1 = 11 / 14$, $u_2 / q_2 = 2851 / 3630$, and all `24` consecutive Wronskians $W_n \neq 0$ across $1 \le n \le 24$) and executed the queued §5.3 two-denominator test
$$16^t - p = h q_n + k q_{n+1}, \qquad \lvert h\rvert\lvert e_n\rvert + \lvert k\rvert\lvert e_{n+1}\rvert < \varepsilon \quad (\varepsilon = 1/2,\; e_n := q_n(\pi/4) - u_n \neq 0)$$
exhaustively across **all `23` consecutive pairs $(q_n, q_{n+1})$ for $1 \le n \le 23$** (`8` display rows `n \in \{1, 2, 4, 8, 12, 16, 20, 23\}` printed in `receipt_v4.txt`) and all $1 \le t \le T_{\max}(n, 1/2)$ (where $16^t - p \le (\lvert h\rvert\lvert e_n\rvert + \lvert k\rvert\lvert e_{n+1}\rvert)\max(q_n/\lvert e_n\rvert, q_{n+1}/\lvert e_{n+1}\rvert)$ yields the exact certified finite cutoff $T_{\max}(n, 1/2)$, increasing from $4$ at $n = 1$ to $60$ at $n = 23$ across the evaluated rows for $p \in \{3, 5\}$):

1. **Decisive `Gate 1` modular $\gcd$ obstruction across all tested rows (`0 / 1,480` solvable $(n, t, p)$ triples for $p \in \{3, 5\}$):**
   - At $n = 1$: $u_1 / q_1 = 11 / 14$ and $u_2 / q_2 = 2851 / 3630$, so $g_1 = \gcd(14, 3630) = 2$ (with reduced Wronskian step $\lvert 14 \cdot 2851 - 3630 \cdot 11\rvert / 2 = 8$), whereas $16^t - p$ is odd for every odd $p$ and every $t \ge 1$.
   - For **every** tested row $2 \le n \le 23$: **$5 \mid g_n = \gcd(q_n, q_{n+1})$**. Since $16 \equiv 1 \pmod 5$, $16^t - 3 \equiv 3 \not\equiv 0 \pmod 5$ and $16^t - 5 \equiv 1 \not\equiv 0 \pmod 5$ for **every $t \ge 0$** (blocking every integer $p \not\equiv 1 \pmod 5$ across all $t \ge 0$ on $2 \le n \le 23$, without claiming an unproved all-$n$ asymptotic divisibility theorem beyond $n = 23$).
   - Exact small-prime characterization on $1 \le n \le 23$: $3 \mid g_n \iff (n \ge 4 \land n \notin \{16, 17\})$ ($16 \equiv 1 \pmod{15}$), and $17 \mid g_n \iff (6 \le n \le 12 \lor 15 \le n \le 23)$ ($16^2 \equiv 1 \pmod{17}$). Even for auxiliary primes $p \in \{31, 241, 271\}$ chosen with $p \equiv 1 \pmod{15}$, `0` solvable $(n, t)$ pairs exist across $4 \le n \le 23$ and $1 \le t \le T_{\max}(n, 1/2)$.
2. **Finite homogeneous Wronskian separation diagnostic & `IMP-2` solver validation:**
   When $g_n \mid (16^t - p)$, shifting $m \mapsto m + 1$ in $h(m) = h_0 + m(q_{n+1}/g_n)$, $k(m) = k_0 - m(q_n/g_n)$ changes $h(m) e_n + k(m) e_{n+1}$ by $(q_{n+1} e_n - q_n e_{n+1}) / g_n = \widetilde{W}_n / g_n$, where $\widetilde{W}_n = q_n u_{n+1} - q_{n+1} u_n \in \mathbb{Z} \setminus \{0\}$ is the reduced consecutive Wronskian; thus adjacent homogeneous lattice solutions are separated in weighted cost by $(q_{n+1}\lvert e_n\rvert + q_n\lvert e_{n+1}\rvert)/g_n \ge \lvert\widetilde{W}_n\rvert / g_n$, observed across $1 \le n \le 23$ to rise from $8$ ($10^{0.90}$ at $n = 1$) to $\log_{10}(\lvert\widetilde{W}_{23}\rvert / g_{23}) \approx 26.03$ to 2 d.p. at $n = 23$ (`10^{5205} < (\lvert\widetilde{W}_{23}\rvert / g_{23})^{200} < 10^{5207}`). *(This lower-bounds homogeneous lattice spacing rather than the affine minimum over all $m \in \mathbb{Z}$ and is recorded strictly as a finite diagnostic rather than an established negative affine exponent budget.)* On `IMP-2` ($\tau_{\mathrm{TM}}$ continued-fraction convergents, $g_k = 1$, $\lvert\widetilde{W}_k\rvert = 1$, evaluated on `3` sampled pairs `(k, t) \in \{(20, 12), (40, 25), (75, 40)\}` with certified outward 6-d.p. rational decimal enclosures), every $(k, t, p)$ is solvable, and `thueMorseHexConst_orbit_not_mem_Ioo` keeps $\min_{m \in \mathbb{Z}}(\lvert h(m)\rvert\lvert e_k\rvert + \lvert k(m)\rvert\lvert e_{k+1}\rvert) \ge \lVert(16^t - p)\tau_{\mathrm{TM}}\rVert_{\mathbb{R}/\mathbb{Z}} \ge (p - 1)\tau_{\mathrm{TM}} > (p - 1)(16/257)$. Because the modular $\gcd$ trigger rejected `1,480 / 1,480` `(S1-D)` triples (`0` solvable `(S1-D)` candidates to benchmark), `IMP-2` sufficed to validate the `min_two_denom_error` solver without an additional $3 + K_w$ continued-fraction sweep.

**Scout decision:** On the **decisive `1 \le n \le 23` modular $\gcd$ demotion trigger** (§5.3), **park / demote the tested two-denominator `(S2) + (S1-D)` single-return sub-route at `Gate 1`** (without escalating to unconstrained multi-denominator searches).

### 6.2 Queued Cycle 11 `#2` Scout `Gate 0`–`Gate 1` test: `(S3)` Thue–Morse subshift closure & minimal-offset $S_k^{\min}(u)$ screen on critical avoidance $A(x)$

With Cycle 10's Core `Rung 2` theorem suite [`ThueMorseThreshold.lean`](../PiDisjunctivity/BBP/ThueMorseThreshold.lean) kernel-checked (`δ < τ_TM` sharp among all irrationals, plus `irrational_critical_avoidance_aligned_carry_le` and `pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_all_classes_bbpPrefix_gt`), Cycle 11's `~20%` `#2` Scout slot advances to `(S3)` (`Gate 0`–`Gate 1` paper and exact arithmetic only, zero Lean spend):
1. **Paper closure screen before computation (`Gate 0` — distinguishing three minimal-offset regimes on aperiodic words):** For any **aperiodic binary word $u \in \{0, 1\}^{\mathbb{N}}$ satisfying `SatisfiesTMLexBound u`** (as produced by irrational critical avoidance, where `desubst_iter_of_aperiodic_tmLex` guarantees nonemptiness at every depth $k \ge 1$; note that periodic $(01)^\infty$ satisfies `SatisfiesTMLexBound` yet has no $\mu^2$-tiling), define the *minimal admissible depth-$k$ desubstitution offset* $S_k^{\min}(u) := \min\{S \in \mathbb{N} : u_{\ge S} \in \mu^k(\{0, 1\}^{\mathbb{N}})\}$ and distinguish:
   - *(i) uniformly bounded offsets* $\sup_k S_k^{\min}(u) < \infty$, which holds for only **countably many** words (finite prefixes followed by $t$ or $\bar{t}$, since a single offset $S$ recurring along infinitely many $k$ forces $u_{\ge S} \in \{t, \bar{t}\}$);
   - *(ii) subshift-aligned offsets* $S_k^{\min}(u) < 2^k$ for all $k \ge 1$, satisfied by every word in the minimal Thue–Morse subshift $\Omega_{\mathrm{TM}}$; and
   - *(iii) unbounded excess beyond block length* $\sup_k (S_k^{\min}(u) - 2^k) = \infty$.
   Verify on paper directly from closedness and shift-invariance of `SatisfiesTMLexBound` that every word in the perfect uncountable minimal subshift $\Omega_{\mathrm{TM}}$ satisfies `SatisfiesTMLexBound`—so removing the countably many periodic words, countably many $2$-automatic words, and countably many algebraic real numbers already yields **uncountably many non-automatic transcendental irrationals $x$ in $\Omega_{\mathrm{TM}}$ satisfying $A(x)$ under the subshift-alignment bound $S_k^{\min}(u) < 2^k$** (necessarily with $\sup_k S_k^{\min}(u) = \infty$), testing at `Gate 0` whether non-`2`-automaticity of $\pi$ alone is insufficient to refute $A(\pi)$ even inside $\Omega_{\mathrm{TM}}$ itself!
2. **Minimal-offset excess rigidity & stammering probe (`Gate 0`–`Gate 1`):** For aperiodic binary words $u$ satisfying `SatisfiesTMLexBound u`, note first (`I10`) that discarding $u$'s finite initial constant run of length $S_{\mathrm{init}}$ does **not** bound $S_k^{\min}(u)$ by $S_{\mathrm{init}} + 2^k$: for $u = (01)^3 t$, every suffix starting in the prefix begins (after complementation when starting with $1$) with $010 <_{\mathrm{lex}} 011$, so $u$ is aperiodic and satisfies `SatisfiesTMLexBound u` with $S_{\mathrm{init}} = 1$, yet at depth $k = 2$ starts $0..4$ begin with $0101$ or $1010$ and start $5$ begins with $1011$, giving $S_2^{\min}(u) = 6 > 1 + 2^2$ while $S_k^{\min}(u) \le 6$ for all $k \ge 1$ (and $(01)^m t$ yields arbitrarily long finite transients across different words inside regime *(i)*). Separating finite transients across $(01)^m t$ from **unbounded excess $\sup_k (S_k^{\min}(u) - 2^k) = \infty$ within one single word $u$** (regime *(iii)*), test on paper whether regime *(iii)* is non-empty on aperiodic `SatisfiesTMLexBound` words and probe Adamczewski–Bugeaud-type stammering / rational-approximation witnesses on $\Omega_{\mathrm{TM}}$ vs. $\pi$ and one-sided BBP countermodels (`CancellingDipoleCountermodel`).


---

## 7. Research Cycle 11 `(S3)` Thue–Morse subshift closure, canonical minimal-offset decomposition, and `Gate 1` parking (2026-12-26 UTC)

Executing the queued §6.2 `#2` Scout assignment (`~20%` provisional `K = 2` slot, `Gate 0`–`Gate 1` paper & exact arithmetic only, `0` Scout Lean spend; frozen exact checker `/tmp/pi-m4-cycle11-probes-20261226/cycle11_probe_v2.py` `21,377` bytes, SHA-256 `4bb552c0b2a132da61b0920bb36cb650ccd9d9c8ccac06cf560dd241ca135bf8`, receipt `receipt_v2.txt` `1,357` bytes, SHA-256 `c2a88d5f9ea1e793ed96d41b3437773b2c3a164b8d25e21ad4127c0b2222e70a`, embedded in [`m4-thuemorse-subshift.md` §3](m4-thuemorse-subshift.md#3-frozen-cycle-11-probe-source-v2-and-execution-receipt)), Carbon (`f94ba706...`) and independent unprimed Astra (`01a2b189-8ca7-77f3-a2aa-473d4e5815b4`, `7a3ab7bc...`, refined under initial acceptance review `01a2b1c5-5e16-77e0-a476-563e76e35354`) resolved both `(S3)` subshift-closure and minimal-offset $S_k^{\min}$ questions:

### 7.1 `Gate 0` paper theorems: $\Omega_{\mathrm{TM}}$ closure, canonical minimal-offset decomposition, and regime-*(iii)* witnesses

1. **Uncountable non-`2`-automatic, non-$2$-Mahler transcendental critical avoiders inside $\Omega_{\mathrm{TM}}$ under $S_k^{\min}(u) < 2^k$:**
   Every word $u \in \Omega_{\mathrm{TM}}$ is binary, strictly aperiodic, and satisfies `SatisfiesTMLexBound u` (since every finite prefix of $u_{\ge k}$ or $\overline{u_{\ge k}}$ starting with $0$ equals a factor of $t$ starting with $0$, hence is lexicographically $\le t$; the corresponding real-orbit properties `irrational_tmHexVal_of_isInTMSubshift`, `tmHexVal_orbit_not_mem_Ioo`, and `tmHexVal_injOn_tmSubshift` are kernel-checked in [`ThueMorseSubshift.lean`](../PiDisjunctivity/BBP/ThueMorseSubshift.lean)). Moreover, at every depth $k \ge 1$, every finite factor of $u \in \Omega_{\mathrm{TM}}$ occurs inside $t = \mu^k(t)$, and by compactness / recognizability of $\mu^k$ on aperiodic words (`wordMu_iter`), $u$ admits a unique alignment residue $r_k \in \{0, \dots, 2^k - 1\}$ with $u_{\ge r_k} \in \mu^k(\Omega_{\mathrm{TM}})$, so **$S_k^{\min}(u) = r_k < 2^k$ for all $k \ge 1$**.
   - *Countability of the $2$-Mahler value class $\mathcal{M}_2$ (`Q2`, using the §3.3 definition):* Recall from §3.3 that $\mathcal{M}_2 \subset \mathbb{R}$ denotes the set of real values $f(z_0)$ at algebraic points $z_0 \in \overline{\mathbb{Q}}$ inside the disk of convergence of formal power series $f(z) = \sum_{n \ge 0} c_n z^n \in \overline{\mathbb{Q}}[[z]]$ (including $\mathbb{Q}[[z]]$ and all digit generating series) satisfying a nontrivial finite-rank polynomial-coefficient Mahler equation $\sum_{i = 0}^d P_i(z) f(z^{2^i}) = 0$ with $P_i(z) \in \overline{\mathbb{Q}}[z]$ not all zero. For each of the countably many nontrivial polynomial tuples $(P_0, \dots, P_d) \in (\overline{\mathbb{Q}}[z])^{d+1}$, let $i_0 = \min\{i : P_i \neq 0\}$ and write $P_{i_0}(z) = z^v Q(z)$ with $Q(0) \neq 0$; equating the coefficient of $z^{v + 2^{i_0} n}$ expresses $Q(0) c_n$ uniquely in terms of strictly earlier coefficients $c_m$ ($m < n$) for all $n \ge N_1(v, \max_i \deg P_i)$, so every solution $f \in \overline{\mathbb{Q}}[[z]]$ is uniquely determined by finitely many algebraic initial coefficients $(c_0, \dots, c_{N_1 - 1}) \in \overline{\mathbb{Q}}^{N_1}$ (note that trivial equations such as $f(z) = f(z^2)$ admit uncountably many constant solutions only over $\mathbb{R}$, whereas restricting coefficients to $\overline{\mathbb{Q}}$ keeps the solution set countable). Evaluating at countably many $z_0 \in \overline{\mathbb{Q}}$ proves $\lvert\mathcal{M}_2\rvert = \aleph_0$.
   - Because $\Omega_{\mathrm{TM}}$ is a minimal aperiodic shift, it is a perfect Cantor space of cardinality $2^{\aleph_0}$ (`tmHexVal` maps $\Omega_{\mathrm{TM}}$ injectively into $(0, 1)$). Removing the countably many $2$-automatic reals, countably many algebraic reals $\overline{\mathbb{Q}} \cap \mathbb{R}$, and countably many $2$-Mahler values $\mathcal{M}_2$ leaves **$2^{\aleph_0}$ non-$2$-automatic, non-$2$-Mahler ($\notin \mathcal{M}_2$) transcendental irrationals $x = H(u)$ ($u \in \Omega_{\mathrm{TM}}$) permanently avoiding $(\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$ with $S_k^{\min}(u) < 2^k$** (necessarily having $\sup_k S_k^{\min}(u) = \infty$ outside the countable class $\{u \in \Omega_{\mathrm{TM}} : \exists S \in \mathbb{N},\; u_{\ge S} \in \{t, \bar{t}\}\}$, which includes e.g. $0 t \in \Omega_{\mathrm{TM}}$ with $S_k^{\min}(0 t) = 1$ even though $0 t$ is not a forward shift of $t$ or $\bar{t}$). Thus neither non-$2$-automaticity nor $\pi \notin \mathcal{M}_2$ can refute $A(\pi)$, even under $S_k^{\min} < 2^k$.
2. **Canonical 1-step desubstitution decomposition, exact $S_k^{\min}(u)$ recursion, and 4-way disjoint offset partition (`D5` / `D11`):**
   Let $v \in \{0, 1\}^{\mathbb{N}}$ be any aperiodic binary word satisfying `SatisfiesTMLexBound v`, and let $r \ge 1$ be the length of $v$'s initial constant run ($v_0 = \dots = v_{r-1} = a \in \{0, 1\}$, $v_r = 1 - a$). Let $p \ge r$ be the starting index of the first doublet ($v_p = v_{p+1}$) at or after $r - 1$:
   - Every index $0 \le j < r - 1$ begins an $(a, a)$ doublet, so no offset $s < r - 1$ can desubstitute $v$ ($S_1^{\min}(v) \ge r - 1$).
   - By minimality of $p$, $v$ strictly alternates across $r - 1 \le j \le p$, so $(v_j, v_{j+1}) \in \{01, 10\}$ for every $r - 1 \le j < p$ of **either** parity; and since $p \ge r$ lies at or after the first transition $(r - 1, r)$, `doublet_step_dichotomy` locks all doublets at indices $\ge p$ to $p$'s parity ($j \equiv p \pmod 2$).
   - Choosing the unique $m \in \{r - 1, r\}$ with $m \not\equiv p \pmod 2$ yields $v_{m + 2q} \neq v_{m + 2q + 1}$ for **every** $q \ge 0$, whereas every odd-shifted offset $s \equiv p \pmod 2$ with $s \le p$ hits the doublet at $p$ (and every offset $s \equiv p \pmod 2$ with $s > p$ hits cofinally many later doublets because $v$ is not eventually alternating $(01)^\infty$ or $(10)^\infty$).
   Therefore **every** valid 1-step desubstitution offset of $v$ has the form $s = m + 2q$ ($q \in \mathbb{N}$), with **$S_1^{\min}(v) = m \in \{r - 1, r\}$** and unique factorization **$v = a^m \mu(v')$** ($v_{m + 2q} \dots = \mu(v'_{q}\dots)$) where $v'$ is aperiodic and inherits `SatisfiesTMLexBound v'`. Consequently, for $k \ge 2$, $u_{\ge S} \in \mu^k(\{0, 1\}^{\mathbb{N}}) = \mu(\mu^{k-1}(\{0, 1\}^{\mathbb{N}}))$ holds if and only if $S = m_0 + 2 S'$ with $v'_{\ge S'} \in \mu^{k-1}(\{0, 1\}^{\mathbb{N}})$, yielding $S_k^{\min}(u) = m_0 + 2 S_{k-1}^{\min}(v')$ and by induction the **exact minimal-offset formula**
   $$S_k^{\min}(u) = \sum_{i = 0}^{k - 1} m_i 2^i \qquad (\forall k \ge 1,\; m_i := S_1^{\min}(v_i)).$$
   On aperiodic `SatisfiesTMLexBound` words, this partitions minimal-offset growth into **four pairwise disjoint and exhaustive classes**:
   - *(i) bounded offsets* $\sup_k S_k^{\min}(u) < \infty$ ($m_i = 0$ for all sufficiently large $i$, i.e. $u_{\ge S} \in \{t, \bar{t}\}$ for some $S \in \mathbb{N}$—countably many words, including $t$ with $m_i = 0$, $0 t \in \Omega_{\mathrm{TM}}$ with $(1, 0, 0, \dots)$, and $(01)^3 t \notin \Omega_{\mathrm{TM}}$ with $(0, 3, 0, \dots)$ and $S_k^{\min} = [0, 6, 6, \dots]$);
   - *(ii) unbounded strictly subshift-aligned offsets* $\sup_k S_k^{\min}(u) = \infty$ and $\forall k \ge 1,\; S_k^{\min}(u) < 2^k$ ($m_i \in \{0, 1\}$ for all $i \ge 0$ with infinitely many $m_i = 1$, containing all of $\Omega_{\mathrm{TM}}$ outside class *(i)*);
   - *(ii') unbounded offsets failing strict $< 2^k$ alignment with bounded excess* ($\sup_k S_k^{\min}(u) = \infty$, $\exists k \ge 1,\; S_k^{\min}(u) \ge 2^k$, and $\sup_k (S_k^{\min}(u) - 2^k) < \infty$, e.g. $m = (2, 1, 1, \dots)$ where $S_K^{\min} = 2^K$ and $S_K^{\min} - 2^K = 0$); and
   - *(iii) unbounded excess beyond block length* $\sup_k (S_k^{\min}(u) - 2^k) = \infty$ ($\sup_k \sum_{i < k} (m_i - 1) 2^i = \infty$).
3. **Explicit uncountable non-emptiness of regime *(iii)* ($\sup_k (S_k^{\min}(u) - 2^k) = \infty$ within single words; `D18` / `I8`):**
   For any integer sequence $m = (m_k)_{k \ge 0}$ with $m_k \ge 1$, define the infinite concatenation
   $$u_*(m) := \prod_{k = 0}^{\infty} \bigl(\mu^k(0)\bigr)^{m_k} = 0^{m_0}\,\mu\bigl(u_*(S m)\bigr),$$
   where $(S m)_k = m_{k+1}$.
   - *Aperiodicity (`I8`):* For every $k \ge 1$, $u_*(m)$ contains the aligned Thue–Morse prefix $B_k := \mu^k(0)$ of length $2^k$ starting at index $\sum_{i < k} m_i 2^i$; any purported eventual period $P \ge 1$ from index $N_0$ onward fails at any $k$ with $\sum_{i < k} m_i 2^i \ge N_0$ and $2^k \ge 9 P$ by the $9 P$-window factor nonperiodicity of `thueMorseBit`.
   - *`SatisfiesTMLexBound` across all $u_*(m)$ (`I8`):* We check by strong induction on finite prefix comparison length $N \ge 1$ simultaneously across all $m \in \mathbb{N}_{\ge 1}^{\mathbb{N}}$ that every normalized suffix (complemented if starting with $1$) of $u_*(m)$ has length-$N$ prefix $\le_{\mathrm{lex}} t_{0..N-1}$. For $N \le 2$ every normalized suffix begins with $00$ or $01 \le_{\mathrm{lex}} t_{0..1}$. For $N \ge 3$, using $u_*(m) = 0^{m_0}\mu(w)$ where $w := u_*(S m)$ starts with $0$: (a) every suffix starting at $0 \le j \le m_0 - 1$ inside $0^{m_0}$ begins with $00$ (clear for $j < m_0 - 1$, and at $j = m_0 - 1$ the next two bits are $\mu(w_0) = \mu(0) = 01$, giving $001 <_{\mathrm{lex}} 011 = t_{0..2}$); (b) every odd-aligned suffix inside $\mu(w)$ starting at $m_0 + 2q + 1$ ($q \ge 0$) has first three bits $(1 - w_q, w_{q+1}, 1 - w_{q+1})$, which after complementation when $1 - w_q = 1$ becomes $(0, b, 1 - b) \in \{001, 010\} <_{\mathrm{lex}} 011 = t_{0..2}$; and (c) every even-aligned suffix starting at $m_0 + 2q$ ($q \ge 0$) is $\mu(w_{\ge q})$ (or $\mu(\overline{w_{\ge q}})$ after complementation), whose length-$N$ prefix comparison against $t = \mu(t)$ reduces by monotonicity of $\mu$ to comparing the length-$\lceil N / 2 \rceil < N$ prefix of the normalized suffix of $w = u_*(S m)$ against $t$, closing the induction.
   - *Exact minimal offsets, individual witnesses vs. $2^{\aleph_0}$ non-automatic / non-$\mathcal{M}_2$ subfamilies (`D18`):* Because $u_*(S^k m)$ starts with $0^{m_k}$ followed by $B_1^{m_{k+1}} = (01)^{m_{k+1}}$ and then $B_2 = 0110$ (whose first doublet `11` lies at index $m_k + 2 m_{k+1} + 1 \not\equiv m_k \pmod 2$), the canonical formula gives $S_1^{\min}(u_*(S^k m)) = m_k$ for every $k \ge 0$, hence
   $$S_K^{\min}\bigl(u_*(m)\bigr) = \sum_{k = 0}^{K - 1} m_k 2^k \qquad (\forall K \ge 1).$$
   We distinguish **individual illustrative examples** (some of which are themselves $2$-automatic and in $\mathcal{M}_2$) from **continuum $2^{\aleph_0}$ families**:
   - *Individual $2$-automatic / $\mathcal{M}_2$ examples:* $m_k = 2$ gives the self-similar word $u = u_*(2) = 00\,\mu(u)$ with $S_K^{\min} = 2(2^K - 1)$ and $S_K^{\min} - 2^K = 2^K - 2 \to \infty$; $m = (1, 2, 2, 2, \dots)$ gives the shifted **run-bounded** witness $w = u_*(1, 2, 2, \dots) = \sigma(u_*(2))$ avoiding both `000` and `111` globally across all indices $\ge 0$ (maximum constant-run length $2$, while containing the period-$2$ cube $(01)^3$ at positions $1..6$ per `D1`; whether a strictly cube-free word exists inside regime *(iii)* is left open) with $S_K^{\min} = 2^{K+1} - 3$. Note (`D18`) that $u_*(2)$ and $u_*(1, 2, 2, \dots)$ are individually $2$-automatic ($u_*(2)(n) = g(n+2)$ for $n \ge 0$ with $g(2n) = g(n), g(2n+1) = 1 - g(n)$ for $n \ge 2$ and $g(2) = g(3) = 0$) with generating series $F(z) = z^2(1 - z) F(z^2) + z^3/(1 - z^2)$, so $H(u_*(2)) = \tfrac{15}{16} F(1/16)$ and $H(u_*(1, 2, 2, \dots)) = 15 F(1/16)$ both lie in $\mathcal{M}_2$.
   - *Individual non-$2$-automatic superlinear-ratio growth witness (`D20`):* $m_k = k + 2$ gives $S_K^{\min} = \sum_{k=0}^{K-1} (k + 2) 2^k = K \cdot 2^K$ ($S_K^{\min} / 2^K = K \to \infty$). Unlike $u_*(2)$, $u := u_*(k + 2)$ is **not** $2$-automatic: for $T_k(n) := u(2^k n)$, the aligned decomposition starting at $S_k^{\min} = k 2^k$ gives $T_k(k + j) = u_*(S^k m)(j)$, which begins with $0^{k+2} 01\dots$, so $T_k(k) = \dots = T_k(2k + 2) = 0$ and $T_k(2k + 3) = 1$; since $T_{k+1}(n) = T_k(2n)$, finiteness of the $2$-kernel would make $(T_k)_{k \ge 0}$ eventually periodic with some period $d > 0$, yet for large $k$ ($k \ge d - 3$), $k + d \le 2k + 3 \le 2(k + d) + 2$ forces $T_{k+d}(2k + 3) = 0 \neq 1 = T_k(2k + 3)$, contradiction. *(Whether $H(u_*(k + 2)) \in \mathcal{M}_2$ is left unstated; the $\notin \mathcal{M}_2$ conclusion uses the continuum subfamilies below.)*
   - *Uncountable $2^{\aleph_0}$ non-$2$-automatic, non-$\mathcal{M}_2$ transcendental regime-(iii) subfamilies (`D18`):* Because distinct sequences $m = (m_k)_{k \ge 0}$ produce distinct canonical offset sequences $(S_K^{\min})_{K \ge 1}$ (recoverable via $m_k = (S_{k+1}^{\min} - S_k^{\min}) / 2^k$, and `tmHexVal` / $H$ is injective on aperiodic binary `{0, F}` series), setting $m_0 = 1$ and choosing $m_k \in \{2, 3\}$ independently for all $k \ge 1$ yields $2^{\aleph_0}$ distinct **run-bounded** (no `000` or `111`, since every block $B_k$ for $k \ge 1$ starts with $01$ and ends with $01$ or $10$, and $m_0 = 1$ gives $0 \cdot 01\dots$ at the start) regime-*(iii)* critical avoiders; likewise, for any prescribed growth function $g : \mathbb{N} \to \mathbb{N}$, choosing $m_k \in \{M_k, M_k + 1\}$ with $M_k \ge \max(2, g(k+1))$ yields $2^{\aleph_0}$ distinct regime-*(iii)* critical avoiders with $S_K^{\min} \ge g(K) \cdot 2^{K-1}$. Removing the countable sets of $2$-automatic reals, algebraic reals, and $\mathcal{M}_2$ values from either $2^{\aleph_0}$ family leaves **$2^{\aleph_0}$ non-$2$-automatic, non-$2$-Mahler ($\notin \mathcal{M}_2$) transcendental critical avoiders** both in the run-bounded regime-*(iii)* class and with arbitrarily fast prescribed offset growth.

### 7.2 `Gate 1` finite-prefix verification, stammering / Diophantine screen, and parking decision

1. **Finite-prefix exact-arithmetic verification (`cycle11_probe_v2.py` Part B):**
   Checks finite prefixes (`word_len = 16,384`) across shifts $0 \le k < 512$ (confirming strict finite-prefix undercut witnesses `lex512_lt = 512, lex512_eq = 0` on `u_*(1)`, `u_*(2)`, `u_*(1, 2, 2, ...)`, and `u_*(k + 2)`, and `lex512_lt = 511, lex512_eq = 1` on `thueMorseBit` and `(01)^3 t`) and checks finite-prefix minimal offsets `[S_1^min, ..., S_6^min]` (`check_pairs = 64` aligned pairs per level, with explicit finite misaligned-pair witnesses rejecting all earlier offsets $< s$ and validating all remaining complete pairs in the prefix) against the §7.1 paper formulas across `thueMorseBit` (`[0, 0, 0, 0, 0, 0]`), `u_*(1)` (`[1, 3, 7, 15, 31, 63]`), `u_*(2)` (`[2, 6, 14, 30, 62, 126]`), run-bounded `u_*(1, 2, 2, ...)` (`[1, 5, 13, 29, 61, 125]`, verifying `000=False, 111=False` and `U_STAR_122_PERIOD2_CUBE_AT_1_6=True`), `u_*(k + 2)` (`[2, 8, 24, 64, 160, 384]`), and `(01)^3 t` (`[0, 6, 6, 6, 6, 6]`). *(The unbounded infinite-word conclusions follow from the §7.1 paper proofs above, not from finite prefix checks alone.)*
2. **Uniform prefix-square stammering transcendence & self-contained Diophantine upper bounds $\mu \le 6$ on $\Omega_{\mathrm{TM}}$ and $\mu \le 5$ in regime *(iii)* (`D3` / `D14` / `I6` / `I9` / `Q1` / `Q4` / `Q5` / `Q6`):**
   Every $u \in \Omega_{\mathrm{TM}}$ admits arbitrarily deep aligned prefix-square factorizations $u = U_k V_k V_k \dots$ with $\lvert V_k\rvert \in \{2^k, 2^{k+1}\}$ and $\lvert U_k\rvert < 3 \lvert V_k\rvert$: at depth $k$, $u = U_0\,\mu^k(v_k)$ with $\lvert U_0\rvert = S_k^{\min}(u) < 2^k$ and $v_k \in \Omega_{\mathrm{TM}}$, and partitioning all $16$ binary prefixes of length $4$ of $v_k$ shows that either `00`/`11` occurs at offset $d_k \in \{0, 1, 2\}$ (`00**`, `11**`, `011*`, `100*`, `0100`, `1011`, giving $\lvert V_k\rvert = 2^k$ and $\lvert U_k\rvert = r_k + d_k 2^k < 3 \lvert V_k\rvert$) or `(01)^2` / `(10)^2` occurs at offset $d_k = 0$ (`0101`, `1010`, giving $\lvert V_k\rvert = 2^{k+1}$ and $\lvert U_k\rvert = r_k < \tfrac{1}{2}\lvert V_k\rvert$); across shifts $0 \le p < 128$ of `thueMorseBit`, `cycle11_probe_v2.py` verifies shortest prefix-square $\max \lvert U\rvert / \lvert V\rvert = 2 \le 4$ (attained at $p = 3$ with $\lvert U\rvert = 2, \lvert V\rvert = 1$). By Adamczewski–Bugeaud's stammering transcendence theorem (B. Adamczewski and Y. Bugeaud, "On the complexity of algebraic numbers I. Expansions in integer bases", *Ann. of Math.* **165** (2007), 547–565), bounded $\lvert U_k\rvert / \lvert V_k\rvert$ + aperiodicity implies that **every** $H(u)$ ($u \in \Omega_{\mathrm{TM}}$)—and likewise every $H(u_*(m))$ with bounded $1 \le m_k \le B$ ($m_k \ge 2$ infinitely often), where $\lvert V_k\rvert = 2^k$ and $\lvert U_k\rvert = S_k^{\min} < B \lvert V_k\rvert$—is **already transcendental over $\mathbb{Q}$**, matching $\pi \notin \overline{\mathbb{Q}}$ rather than contradicting it.
   - *Lower vs. upper irrationality-exponent bounds:* By D. Zeilberger and W. Zudilin ("The irrationality measure of $\pi$ is at most $7.103205334137\dots$", *Mosc. J. Comb. Number Theory* **9** (2020), no. 4, 407–419; primary source `arXiv:1912.06345v2`, p. 1, previously visually audited in [`m4-shared-residuals.md`](m4-shared-residuals.md)), $\mu(\pi) \le 7.103205334137\dots < 7.10321 < 8$ (outward-rounded). On the selected $\Omega_{\mathrm{TM}}$ prefix squares ($\lvert U_k\rvert < 3\lvert V_k\rvert$), the two-copy periodic-approximation estimate guarantees only a lower bound $(\lvert U_k\rvert + 2\lvert V_k\rvert)/(\lvert U_k\rvert + \lvert V_k\rvert) \in (5/4, 2]$ on achieved approximation exponents (while on bounded-multiplicity $u_*(m)$ with $1 \le m_i \le B$ and $m_k \ge 2$, $\lvert U_k\rvert < B \lvert V_k\rvert$ guarantees $> 1 + 1/(B + 1)$, e.g. $m_i = 4$ gives $44/36 = 11/9 < 5/4$ at $k = 3$; and individual high-multiplicity families in $u_*(m)$ such as $m_i = 30$ when $8 \mid i$ and $m_i = 2$ otherwise *are* excluded by $\mu(\pi) < 7.10321$ because $30$ repeated blocks at $k \equiv 0 \pmod 8$ achieve approximation exponent $> (2 + 28/255 + 30)/(3 + 28/255) > 10 > 7.10321$).
   - **Self-contained uniform upper bound $\mu(H(u)) \le 6$ for all $u \in \Omega_{\mathrm{TM}}$ (`I6`):** Let $b = 16$, $u \in \Omega_{\mathrm{TM}}$, $x = H(u) = 15 \sum_{n \ge 0} u_n b^{-(n+1)}$, and let $p/q \in \mathbb{Q}$ be any reduced fraction ($\gcd(p, q) = 1$) with $q > 4$. Choose the unique $k \ge 1$ ($L := 2^k \ge 2$) such that $b^{L/2} < 4q \le b^L$ (so $b^L < 16 q^2$). By $\Omega_{\mathrm{TM}}$ alignment ($S_k^{\min}(u) < L$), write $u = U \mu^k(v)$ with $r := \lvert U\rvert \le L - 1$ and $v \in \Omega_{\mathrm{TM}}$, let $E := \mu^k(v(0))$ and $F := \mu^k(v(1))$ be the first two aligned length-$L$ blocks, and set $y := H(U (EF)^\infty) \in \mathbb{Q}$. Because $u$ and $U(EF)^\infty$ agree on their first $r + 2L$ `{0, F}` digits, $\lvert x - y\rvert \le b^{-(r + 2L)}$. Writing $A_{\mathrm{hex}} := 15 \sum_{j=0}^{L-1} E_j b^{L-1-j}$ and $U_{\mathrm{hex}} := 15 \sum_{j=0}^{r-1} U_j b^{r-1-j}$, the reduced denominator $Q$ of $y$ divides $b^r(b^L - 1)$ when $F = E$ ($v(1) = v(0)$) and divides $b^r(b^L + 1)$ when $F = \overline{E}$ ($v(1) \neq v(0)$, since $(EF)_{\mathrm{hex}} = b^L A_{\mathrm{hex}} + (b^L - 1 - A_{\mathrm{hex}}) = (b^L - 1)(A_{\mathrm{hex}} + 1)$ cancels $b^L - 1$ against $b^{2L} - 1 = (b^L - 1)(b^L + 1)$ to give $y = \frac{(b^L + 1) U_{\mathrm{hex}} + (A_{\mathrm{hex}} + 1)}{b^r(b^L + 1)}$).
     1. *If $p/q \neq y$:* Since $4q \le b^L$ and $b^L \ge 256$, $q Q \le \frac{b^L}{4} b^r(b^L + 1) < \frac{1}{2} b^{r + 2L}$, so $b^{-(r+2L)} < \frac{1}{2 q Q}$ and $\lvert x - p/q\rvert \ge \frac{1}{q Q} - b^{-(r+2L)} > \frac{1}{2 q Q} \ge \frac{1}{2 q b^r(b^L + 1)} > \frac{1}{4 q b^{L-1} b^L} = \frac{4}{q b^{2L}} > \frac{4}{q(16 q^2)^2} = \frac{1}{64} q^{-5}$.
     2. *If $p/q = y$ and $F = E$ ($v(1) = v(0)$):* Since $v \in \Omega_{\mathrm{TM}}$ avoids `000` and `111`, $v(2) = 1 - v(0)$, so the third aligned block of $\mu^k(v)$ is $\overline{E}$, whose leading bit at index $r + 2L$ differs from $E_0$; thus the `{0, F}` digits of $x$ and $y$ differ by $15$ at index $r + 2L$ and by at most $b^{-(r+2L+1)}$ thereafter, giving $\lvert x - p/q\rvert = \lvert x - y\rvert \ge 14 b^{-(r + 2L + 1)} \ge 14 b^{-3L} > 14 (16 q^2)^{-3} = \frac{7}{2048} q^{-6}$.
     3. *If $p/q = y$ and $F = \overline{E}$ ($v(1) \neq v(0)$):* Using $2 t_j = 1 - (-1)^{t_j}$ and the Thue–Morse product identity $\sum_{j=0}^{L-1} (-1)^{t_j} b^{L-1-j} = \pm \prod_{h=0}^{k-1} (b^{2^h} - 1)$, both $E = \mu^k(0)$ and $E = \mu^k(1)$ satisfy $2(A_{\mathrm{hex}} + 1) = (b^L + 1) \mp (b - 1)\prod_{h=0}^{k-1} (b^{2^h} - 1)$. Any prime $\ell \mid \gcd(A_{\mathrm{hex}} + 1, b^L + 1)$ is odd (as $16^L + 1$ is odd) and divides $(b - 1)\prod_{h=0}^{k-1} (b^{2^h} - 1)$, whose every factor divides $b^L - 1$ (since $2^h \mid L$); thus $\ell \mid \gcd(b^L + 1, b^L - 1) \mid 2$, impossible. Hence $\gcd(A_{\mathrm{hex}} + 1, b^L + 1) = 1$, and since $\gcd(b^r, b^L + 1) = 1$ as well, the reduced denominator $Q$ of $y = \frac{(b^L + 1)U_{\mathrm{hex}} + (A_{\mathrm{hex}} + 1)}{b^r(b^L + 1)}$ is divisible by $b^L + 1$, forcing $q = Q \ge b^L + 1 > 4q$, contradiction.
     Therefore $\lvert H(u) - p/q\rvert > \frac{7}{2048} q^{-6}$ for every $u \in \Omega_{\mathrm{TM}}$ and every reduced rational $p/q$ with $q > 4$, establishing **$\mu(H(u)) \le 6 < 7.10321$ uniformly across all $u \in \Omega_{\mathrm{TM}}$** (including $u = t$, without relying on external Thue–Morse–Mahler literature such as Y. Bugeaud, *Ann. Inst. Fourier (Grenoble)* **61** (2011), no. 5, 2065–2076, which is cited in [`multi-gate-filter-briefing.md`](multi-gate-filter-briefing.md) as historical background and whose primary PDF is not cached in-repo, `Q6`).
   - **Self-contained uniform upper bound $\mu(H(u)) \le 5$ across a $2^{\aleph_0}$ run-bounded regime-*(iii)* subfamily (`I9`):** Restrict the §7.1(3) run-bounded continuum family to $m_0 = 1$, $m_2 = 3$, and $m_i \in \{2, 3\}$ independently for all $i \ge 1, i \neq 2$ ($2^{\aleph_0}$ distinct words, all avoiding `000` and `111` and all in regime *(iii)*). For every $k \ge 3$ ($L := 2^k$), $r := S_k^{\min}(u_*(m)) = \sum_{i=0}^{k-1} m_i 2^i$ satisfies $2L + 1 = 1 + 2\cdot 2 + 3\cdot 4 + \sum_{i=3}^{k-1} 2\cdot 2^i \le r \le 1 + \sum_{i=1}^{k-1} 3\cdot 2^i = 3L - 5 < 3L$. Given any reduced $p/q \in \mathbb{Q}$ with $q > 2^{30}$ (so $4q > 16^8 = b^{2\cdot 2^2}$), choose the least power of two $L = 2^k$ ($k \ge 3$) with $b^{2L} \ge 4q$, so $b^L < 4q \le b^{2L}$. Let $U := \prod_{i=0}^{k-1} B_i^{m_i}$ ($\lvert U\rvert = r$), $E := B_k = \mu^k(0)$ ($\lvert E\rvert = L$), and $y := H(U E^\infty) = \frac{U_{\mathrm{hex}}(b^L - 1) + A_{\mathrm{hex}}}{b^r(b^L - 1)}$. Because $m_k \in \{2, 3\}$ and $B_{k+1} = B_k\overline{B_k}$ starts with $E$, $u_*(m)$ begins with $U E E E$ (at least three copies of $E$), giving $\lvert H(u_*(m)) - y\rvert \le b^{-(r + 3L)}$. Since $b = 16$ is even ($b^L - 1 \equiv 1 \pmod 2$ and $15 d \equiv d \pmod 2$) and $k \ge 3$ ($m_{k-1} \ge 2$), $U$ ends in $B_{k-1}$ whereas $E = B_{k-1}\overline{B_{k-1}}$ ends in $\overline{B_{k-1}}$, whose last bits are opposite; hence $U_{\mathrm{hex}}(b^L - 1) + A_{\mathrm{hex}} \equiv U_{\mathrm{hex}} + A_{\mathrm{hex}} \equiv 1 \pmod 2$ is **odd** and coprime to $b^r = 2^{4r}$. Reduction therefore preserves the full factor $b^r$ in $Q := \operatorname{den}(y)$, giving $4q \le b^{2L} < b^{2L+1} \le b^r \le Q \le b^r(b^L - 1) < b^{r+L}$, which excludes rational coincidence ($p/q \neq y$) and yields $q Q < \frac{b^{2L}}{4} b^{r+L} = \frac{1}{4} b^{r+3L}$ ($b^{-(r+3L)} < \frac{1}{4 q Q} < \frac{1}{2 q Q}$). By rational separation (using $r + L < 4L$), $\lvert H(u_*(m)) - p/q\rvert \ge \frac{1}{q Q} - b^{-(r+3L)} > \frac{1}{2 q Q} > \frac{1}{2 q b^{4L}} > \frac{1}{2 q(4q)^4} = \frac{1}{512} q^{-5}$, proving **$\mu(H(u_*(m))) \le 5 < 7.10321$** across the entire $2^{\aleph_0}$ subfamily. Removing the countable $2$-automatic, algebraic, and $\mathcal{M}_2$ sets yields **$2^{\aleph_0}$ non-$2$-automatic, non-$2$-Mahler ($\notin \mathcal{M}_2$) transcendental critical avoiders satisfying $\mu(x) \le 6 < 7.10321$ inside $\Omega_{\mathrm{TM}}$ AND $\mu(x) \le 5 < 7.10321$ in run-bounded regime *(iii)***, retiring the joint `non-2-automatic ∧ non-2-Mahler ∧ μ(x) < 7.10321` exclusion in both regimes!
3. **Scout decision (`Gate 1` parking):**
   Because $2^{\aleph_0}$ non-$2$-automatic, non-$2$-Mahler ($\notin \mathcal{M}_2$) transcendental irrationals satisfy $A(x)$ with self-contained irrationality-measure bounds below $7.10321$ both inside $\Omega_{\mathrm{TM}}$ ($S_k^{\min} < 2^k$, $\mu(H(u)) \le 6$) and in run-bounded regime *(iii)* ($\sup_k (S_k^{\min} - 2^k) = \infty$, avoiding `000` and `111`, $\mu(H(u)) \le 5$), while prefix-square stammering confirms transcendence, **park the tested `(S3)` exclusions (standalone and joint `2`-automaticity, $\mathcal{M}_2$ membership, stammering transcendence, $\mu(\pi) < 7.10321$, and $S_k^{\min} < 2^k$ offset rigidity) at `Gate 1`** (`0` Scout Lean spend). Entering the scheduled **Cycle 12 Strategy Review & Level `2.5` Basis-Point Audit**, evaluate the conditional depth-one supercritical BBP consumers (`bbp_supercritical_mem_Ioo_of_two_parity_ge_15_div_256` and `bbp_supercritical_mem_Ioo_of_parity_free_gap_or_upper_wall` in [`ThueMorseSubshift.lean`](../PiDisjunctivity/BBP/ThueMorseSubshift.lean)) alongside all five defining coordinate families of $\pi$ while preserving BBP's direct-`V` `R_same = 2` counter.


---

## 8. Research Cycle 12 Level 2.5 Basis-Point Audit, denominator-preserving BBP steering obstructions, and $C_{256}$ restricted-digit scout contract (2026-12-26 UTC)

At the scheduled **Research Cycle 12 Strategy Review, second five-coordinate Level `2.5` Basis-Point Audit, Plain-English Frame Card update, and three-cycle (`Cycles 10–12`) Pre-Review Evidence Reconciliation assessment** ([`retrospective-2026-12-26-m4-cycle12.md`](retrospectives/retrospective-2026-12-26-m4-cycle12.md)), Carbon pre-recorded its provisional assessment (`scratch/cycle12_carbon_provisional.md`, `13,619` bytes, SHA-256 `1ea7c111ca664d5561747a1f166bcd416f3bd4eda7aab9a099225293d51aba63`) and pre-executed `/tmp/pi-m4-cycle12-audit-probe-20261226/cycle12_audit_probe.py` (`21,107` bytes, SHA-256 `ded5a5636188ac8234b1f6f44a2917ace6969446d178538f1748a065e90b847e`, receipt `16e7ded8a32b0f14ccc21649ed56037ec7e0265e59e12de9a7a06768fc03a475`), consulted an unprimed read-only `gpt-6.3-astra` strategist (`01a2b213-12b4-7303-a3de-5923a18ca4b6`, `/tmp/pi-m4-cycle12-astra-strategy-20261226/response.md`, `28,804` bytes, SHA-256 `725e9b6dd433890d55a0562049fb068b0f954fd79ff6ad3ac2922eb955ba3bb9`) with Carbon's ranking withheld, and verified and froze the synthesized three-part exact-arithmetic probe `/tmp/pi-m4-cycle12-audit-probe-20261226/cycle12_audit_probe_v3.py` (`29,266` bytes, SHA-256 `0d8e5d3dca2430fb2a4c2fe4db6661d4f3f3893ad477688a3f89826dd2f918a0`, receipt `receipt_v3.txt` `800` bytes, SHA-256 `4f6e1af7c5512415c2a7e6bc21d5d0fc3b986481061ef19cb473a3cc690adaa4`; superseding initial-review snapshot `v2` `e97ae4c0...`), paired with the paper proofs of all-order Hausdorff finite-prime-support rigidity (§8.2(4)) and the $C_{256}$ restricted-digit rational-approximation reduction & Farey count (§8.3). **No Lean files were modified in Cycle 12, and universal visitation `V`, `H(Real.pi)`, cofinal supercritical BBP exceedance, and `PiHexadecimalDisjunctivity` all remain open.**

### 8.1 Five-coordinate Level 2.5 Basis-Point Audit and Part A quotient-lattice / slab theorem on `(S2) + (S1)`

1. **Five-coordinate audit across defining representations of $\pi$ (Cycle 12):**

   | Coordinate family | Arithmetic/symbolic structure retained vs. discarded | Symmetric 4-trigger status & Cycle 13+ disposition |
   | --- | --- | --- |
   | **(i) Radix series** ($\pi = \sum_{n \ge 0} A(n) 16^{-n}$) | Retains exact initialization $A(0) = 47/15$, global fixed-degree rational-function law $A(n) \in \mathbb{Q}(n)$, all-order Hausdorff complete monotonicity, and joint real/$p$-adic prefix phases; local shadow projections and finite-order relaxations discard global rigidity. | Direct-`V` local-invariant relaxations remain sealed (`CrossAnchorObstruction.lean`, **`R_same = 2` preserved** on direct-`V` phase selection). On Cycle 11's supercritical `271 / 4352` consumer, `M_3` (§8.2) seals initialization + odd polynomial coefficients + finite-$K$ monotonicity + exact non-$3$ denominator valuations. **Active Cycle 13 Core (`~80%`, `Gate 0`–`Gate 1` paper/Python first, `0` unscreened Lean)** testing all-order Hausdorff / fixed-degree $\mathbb{Q}(n)$ quantitative phase leverage beyond uniqueness. |
   | **(ii) Exponential kernel** ($e^{i\pi} + 1 = 0$, `(S3)`) | Exact period/differential identity; generic automaticity, Mahler-class, stammering, and irrationality-exponent tests discard carry coupling to $z = 1/16$. | Tested standalone and joint `2`-automatic, $\mathcal{M}_2$, stammering, $\mu(\pi) < 7.10321$, and $S_k^{\min} < 2^k$ exclusions remain **parked at `Gate 1`** (§7: $2^{\aleph_0}$ avoiders with $\mu \le 6$ in $\Omega_{\mathrm{TM}}$ and $\mu \le 5$ in run-bounded regime *(iii)*); reopen only upon a quantitative mixed period-carry identity. |
   | **(iii) Period integrals & Padé families** (`(S1)`) | Explicit approximations $u_n / q_n \to \pi/4$, Wronskian/minor ideals, and denominator factorizations; standalone dispersion ignores restricted-digit geometry. | Standalone common-window dispersion remains parked (§5: `< 2\eta` + `IMP-2`); Part A below determines the exact quotient step $(G / g)\mathbb{Z}$ and slab lower bound $L_e(c) \ge \lVert M \theta\rVert_{\mathbb{R}/\mathbb{Z}}$. **Active Cycle 13 `#2` Scout ingredient (`Gate 0`–`Gate 1` paper/Python)** testing odd denominators $Q_n$ against the aligned base-$256$ `{15, 240}` Cantor set $C_{256}$ (§8.3). |
   | **(iv) Gaussian/cyclotomic & multi-radix coupling** (`(S2)`) | Multiplicatively independent scales $(16, p)$ can in principle produce single returns $\lVert(16^t - p)\theta\rVert \to 0$ (conditional on Furstenberg 1967 Theorem IV.1); marginal normality discards cross-base phase coupling. | Marginal non-power-of-$2$ normality remains sealed; $5 \mid q_n$ blocks $p \in \{3, 5\}$ across computed `(S1-D)` windows within $2 \le n \le 24$, and homogeneous kernel moves alone cannot force $L_e(c) \to 0$ without $\lVert(16^t - p)\theta\rVert$ already small. **Hold inhomogeneous `(S2) + (S1)` lattice searches** (keeping saturated 2-row $(g, G)$ optimization only as backup Rank 3 if the $C_{256}$ Scout finishes early). |
   | **(v) Modular, theta, AGM & continued fractions** | Quadratic/modular transformations and best rational convergents ($\sigma = 1$); standalone dispersion defeated by `IMP-2`. | Generic continued-fraction dispersion remains parked (`IMP-2`); $\pi/4$ vs. `IMP-2` / dipole continued fractions enter the Cycle 13 $C_{256}$ Scout (§8.3), while modular/AGM forms remain parked pending a carry-sensitive observable (`Gate 0`). |

   **Portfolio crossover status:** No Scout has yet cleared both `Gate 1` and `Gate 2` with a surviving $\pi$-specific analytic obligation for `V`, so `K = 2` (`~80% Core / ~20% #2 Scout`) continues into Cycles 13–15 without a Primary-basis swap.

2. **Quotient-lattice refinement and inhomogeneous slab lower bound on `(S2) + (S1)` (`cycle12_audit_probe_v3.py` Part A; refining Carbon's provisional claim per Astra `01a2b213` §2.1 & initial review `D5`–`D6`):**
   Let $(u_0/q_0, \dots, u_{m-1}/q_{m-1})$ ($m \ge 2$) be rational approximations to $\theta \in \mathbb{R}$ ($q_j \in \mathbb{Z}_{> 0}, u_j \in \mathbb{Z}$) with **at least two distinct fractions** $u_i / q_i \neq u_j / q_j$ (so $\operatorname{rank}\binom{q^\top}{u^\top} = 2$), approximation errors $e_j := q_j \theta - u_j$, weighted $\ell^1$ error $L_e(c) := \sum_{j=0}^{m-1} \lvert c_j\rvert\,\lvert e_j\rvert$, denominator greatest common divisor $g := \gcd_{0 \le j < m} q_j > 0$, and $2 \times 2$ minor greatest common divisor
   $$G := \gcd_{0 \le i < j < m} \lvert q_i u_j - q_j u_i\rvert > 0.$$
   - *Exact numerator image on $\ker_{\mathbb{Z}}(q)$:* Choose $U \in \operatorname{GL}_m(\mathbb{Z})$ such that $q^\top U = (g, 0, \dots, 0)$, and write $u^\top U = (w_0, w_1, \dots, w_{m-1}) \in \mathbb{Z}^m$. Because right multiplication by $U \in \operatorname{GL}_m(\mathbb{Z})$ induces an invertible $\mathbb{Z}$-linear automorphism of $\bigwedge^2 \mathbb{Z}^m$, it preserves the greatest common divisor of all $2 \times 2$ minors of $\binom{q^\top}{u^\top}$, giving $G = \gcd_{1 \le j < m} \lvert g w_j - 0 \cdot w_0\rvert = g \gcd_{1 \le j < m} \lvert w_j\rvert$. Since $\ker_{\mathbb{Z}}(q) = U(\{0\} \times \mathbb{Z}^{m-1})$, we have $g \mid G$ and
     $$u\bigl(\ker_{\mathbb{Z}}(q)\bigr) = \sum_{j=1}^{m-1} w_j \mathbb{Z} = \frac{G}{g}\mathbb{Z}.$$
     For any particular integer solution $c_0 \in \mathbb{Z}^m$ of $q \cdot c = M$ ($g \mid M$), the attainable numerator values $u \cdot c$ across $q \cdot c = M$ are therefore $u \cdot c_0 + (G / g)\mathbb{Z}$.
   - *Homogeneous slab inequality vs. simultaneous kernel $K_0$ (`D5`):* Every $v \in \ker_{\mathbb{Z}}(q)$ satisfies $e \cdot v = (q \theta - u) \cdot v = -u \cdot v \in (G / g)\mathbb{Z}$. Consequently, **for every $v \in \ker_{\mathbb{Z}}(q)$ satisfying $u \cdot v \neq 0$** (equivalently $v \in \ker_{\mathbb{Z}}(q) \setminus K_0$, where $K_0 := \ker_{\mathbb{Z}}(q) \cap \ker_{\mathbb{Z}}(u)$),
     $$L_e(v) = \sum_{j=0}^{m-1} \lvert v_j\rvert\,\lvert e_j\rvert \ge \lvert e \cdot v\rvert = \lvert u \cdot v\rvert \ge \frac{G}{g} \ge 1.$$
     For $m \ge 3$ (under $\operatorname{rank}\binom{q^\top}{u^\top} = 2$), the simultaneous kernel $K_0 = \ker_{\mathbb{Z}}(q) \cap \ker_{\mathbb{Z}}(u)$ has rank $m - 2 \ge 1$ (explicitly witnessed at $m = 3$ whenever the three fractions are not all equal by the nonzero cross product $v_{\times} = q \times u \in K_0 \setminus \{0\}$), and $L_e(v) \ge 1$ genuinely fails on $K_0 \setminus \{0\}$: for example, at $\theta = \pi / 4$ with $q = (4, 5, 9)$, $u = (3, 4, 7)$, and $v = (1, 1, -1) \in K_0 \setminus \{0\}$, one has $4\theta - 3 = \pi - 3 > 0$, $5\theta - 4 < 0$, and $9\theta - 7 > 0$, giving
     $$L_e(v) = (\pi - 3) + \left(4 - \frac{5\pi}{4}\right) + \left(\frac{9\pi}{4} - 7\right) = 2(\pi - 3) < 0.2832 < 1.$$
     Thus any two solutions $q \cdot c_1 = q \cdot c_2 = M$ with $L_e(c_1), L_e(c_2) < 1/2$ must share the same numerator value $u \cdot c_1 = u \cdot c_2$, while their difference $c_1 - c_2 \in K_0$ may still reduce weighted $\ell^1$ cost within that fixed numerator fiber.
   - *Inhomogeneous lower bound vs. existential unimodular convergent upper bound (`D5`):* Every solution $q \cdot c = M$ ($c \in \mathbb{Z}^m$) satisfies the exact algebraic lower bound
     $$L_e(c) \ge \lvert e \cdot c\rvert = \lvert M \theta - u \cdot c\rvert \ge \lVert M \theta\rVert_{\mathbb{R}/\mathbb{Z}},$$
     showing that homogeneous kernel reduction alone cannot force $L_e(c) \to 0$ unless $\lVert(16^t - p)\theta\rVert_{\mathbb{R}/\mathbb{Z}}$ is already small. Conversely, for consecutive continued-fraction convergents ($m = 2$, $q_n u_{n+1} - q_{n+1} u_n = (-1)^n$, alternating error signs giving $q_{n+1}\lvert e_n\rvert + q_n\lvert e_{n+1}\rvert = 1$), writing $M \theta = P + \delta$ with $P \in \mathbb{Z}$ and $\lvert\delta\rvert = \lVert M \theta\rVert_{\mathbb{R}/\mathbb{Z}}$ yields an **explicit integer solution** $c = (c_0, c_1) \in \mathbb{Z}^2$ of $q_n c_0 + q_{n+1} c_1 = M$, $u_n c_0 + u_{n+1} c_1 = P$—namely $c_0 = (-1)^n(q_{n+1}\delta - M e_{n+1})$, $c_1 = (-1)^n(M e_n - q_n \delta)$—satisfying
     $$L_e(c) \le \bigl(q_{n+1}\lvert e_n\rvert + q_n\lvert e_{n+1}\rvert\bigr)\lvert\delta\rvert + 2\lvert M e_n e_{n+1}\rvert = \lVert M \theta\rVert_{\mathbb{R}/\mathbb{Z}} + 2\lvert M e_n e_{n+1}\rvert.$$
     Thus unconstrained unimodular approximants can approximate the return distance $\lVert M \theta\rVert_{\mathbb{R}/\mathbb{Z}}$ arbitrarily closely, reproducing the original `(S2)` single-return problem rather than proving universal multi-denominator impossibility.
   - *Verified finite scope in `cycle12_audit_probe_v3.py` Part A (`D6`, `I3`):* Evaluates `(S1-B)` ($1 \le n \le 20$, attaining $g_n^{(3)} = 1$ on `2 / 18` triples, first `6` pair gcds `[1, 1, 5, 35, 315, 3465]`, first `4` $m = 3$ quotient-step bit lengths `[1, 1, 1, 7]`), `(S1-C)` ($1 \le n \le 18$, attaining $g_n^{(3)} = 1$ on `1 / 16` triples, first `6` pair gcds `[3, 3, 11, 77, 14549535, 47805615]`, first `4` $m = 3$ quotient-step bit lengths `[1, 5, 5, 11]`), and `(S1-D)` ($1 \le n \le 24$, verifying $u_1/q_1 = 11/14$, $u_2/q_2 = 2851/3630$, and $5 \mid q_n$ across the computed range $2 \le n \le 24$—blocking $p \in \{3, 5\}$ on windows contained in $2 \le n \le 24$ without claiming an unproved all-$n$ divisibility theorem, while yielding `22` modularly solvable $(m, \mathrm{start}, t)$ **window–exponent instances** across $t \in \{4, 8, 12\}$ for $p = 11$ since $16^t - 11 \equiv 0 \pmod 5$). Across the first `10` starting indices in each family and $m \in \{2, 3, 4, 5\}$, verifies `300` primitive coordinate-`0` pair vectors ($u \cdot v \neq 0$), `30` $m = 3$ cross-product joint-kernel witnesses $q \times u \in K_0 \setminus \{0\}$, and `316` greedy pair-contracted inhomogeneous instances against the width-$\frac{1}{4} 16^{-920}$ rational $\theta = \pi / 4$ enclosure (`PART_A_CHECKS=slab_pairs:300,joint_ker_m3:30,inhom:316,s1d_p11_solvable:22`; exact algebra above supplies the proof of $L_e(c) \ge \lVert M \theta\rVert_{\mathbb{R}/\mathbb{Z}}$, while the checker's $10^{-150}$-tolerance interval comparison is a finite consistency check and greedy pair contraction is not global $\ell^1$ minimization).

### 8.2 Coordinate `(i) + (ii)`: `15 × CancellingDipole` replica, Astra's `Z[1/3]` prime-valuation-preserving smooth BBP perturbation $M_3$, and all-order Hausdorff collapse

1. **Exact oddness of actual BBP coefficient denominators for all $n \ge 0$:**
   Combining the two even-denominator partial fractions of $A(n) = \frac{4}{8n+1} - \frac{2}{8n+4} - \frac{1}{8n+5} - \frac{1}{8n+6}$ gives
   $$-\frac{2}{8n+4} - \frac{1}{8n+6} = -\frac{1}{2(2n+1)} - \frac{1}{2(4n+3)} = -\frac{3n + 2}{(2n + 1)(4n + 3)}$$
   for **every** $n \ge 0$, cancelling the factor of $2$ identically so $A(n) = \frac{4}{8n+1} - \frac{1}{8n+5} - \frac{3n+2}{(2n+1)(4n+3)}$ is a sum of fractions with strictly odd denominators $(8n+1), (8n+5), (2n+1), (4n+3)$ (`BBP_COEFF_DEN_ALL_ODD_0_260=True` verified across $0 \le n \le 260$ in `cycle12_audit_probe_v3.py`). Thus $v_2(\operatorname{den}(A(n))) = 0$ and $v_2(\operatorname{den}(S_n^{(A)})) = 0$ for all $n \ge 0$.
2. **Part B — Mathematical replica of $K = 1$ `15 × CancellingDipole` supercritical avoidance (`cycle12_audit_probe_v3.py` Part B; `D1`, `D7`, `Q1`, `Q2`):**
   For any $K \ge 1$ and $w \in \Omega_{\mathrm{TM}}$ (taking $w = \operatorname{thueMorseBit}$ in Part B), let $m_0(K) := \operatorname{dipoleThreshold}(K) = 144(K + 2)^4$ (`11664` at $K = 1$), $d_K(m) := \operatorname{dipoleSpan}(K, m) = \lfloor\log_{16}(m^{K+2})\rfloor + 1 + \operatorname{dipoleRK}(K)$ ($\lfloor\log_{16}(m^3)\rfloor + 3$ at $K = 1$), $b_w(m) := (w(m - m_0(K)) == 1)$, and
   $$M^*(K, w, n) := 15 \cdot \operatorname{dipoleForcingRat}(K, b_w, n) = 15\bigl(\operatorname{dipoleBaseFRat}(n) + \operatorname{dipolePertRat}(K, b_w, n)\bigr),$$
   where in [`CancellingDipoleCountermodel.lean`](../PiDisjunctivity/BBP/CancellingDipoleCountermodel.lean) `dipoleTermRat K b m := if dipoleThreshold K ≤ m ∧ b m then 1 / (16 ^ dipoleSpan K m + 1) else 0`, `dipoleStartSumRat K b n := ∑ m ∈ (Finset.Icc (dipoleThreshold K) (2 * n)).filter (fun m => m - dipoleSpan K m = n), dipoleTermRat K b m`, and `dipolePertRat K b n := dipoleStartSumRat K b n + dipoleTermRat K b n`.
   - *Paper properties & uniform three-boundary separation (`D1`, `Q2`):* Multiplying by $15$ preserves strict positivity and strict $K$-monotonicity (`0 < altDiff (fun m => (M^*(K, w, m) : ℝ)) j n` for all $1 \le K$, $0 \le j \le K$, $n \ge 0$ via `dipoleForcing_k_monotone`), as well as strictly odd piecewise-polynomial denominator bounds $\operatorname{den}(M^*(K, w, n)) \le C_1(n + 1)^{2K + 8}$ and $\operatorname{den}(S_n^{(M^*)}) \le C_2(n + 1)^{2K + 6}$ (`dipoleForcingRat_den_odd_and_poly`, `dipolePartialSumRat_den_odd_and_poly`). By `dipoleForcing_hasSum_cantor`, the weighted series sums to
     $$X^*(K, w) := \sum_{n \ge 0} M^*(K, w, n)\,16^{-n} = 15 \cdot \frac{16}{5} + 15 \sum_{k \ge 0} w(k)\,16^{-(m_0(K) + k)} = 48 + \frac{\operatorname{tmHexVal}(w)}{16^{m_0(K) - 1}}.$$
     For all $n \ge m_0(K) - 1$, $\operatorname{fract}(16^n X^*(K, w)) = \operatorname{fract}(16^{n - (m_0(K) - 1)} \operatorname{tmHexVal}(w)) \notin (\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$ (`tmHexVal_orbit_not_mem_Ioo`), with $\mu(X^*(K, w)) = \mu(\operatorname{tmHexVal}(w)) \le 6 < 7.10321$ (§7.2 `I6`). More generally (`D1`), for **any** irrational $x$ eventually avoiding `Set.Ioo τ' (1 - τ')` from $N_0$ onward with $\tau_{\mathrm{TM}} \le \tau' < 271 / 4352$, `irrational_avoid_supercritical_seventeen_norm_dichotomy` and `supercritical_avoid_word_and_no_triple` in [`ThueMorseSubshift.lean`](../PiDisjunctivity/BBP/ThueMorseSubshift.lean) give a threshold $M_0 \ge N_0 + 2$ above which no three consecutive steps stay on the same side (`000` or `111`): writing $y_s := \operatorname{fract}(16^s x)$ for $s \ge M_0$ (and considering the low branch $y_s \le \tau'$ by complement symmetry), if $y_{s+1}$ switches to $[1 - \tau', 1)$ then $(1 - \tau')/16 \le y_s \le \tau'$ gives $-\frac{17\tau' - 1}{16} \le 17 y_s - 1 \le 17\tau' - 1$ and hence $\lVert 17 \cdot 16^s x\rVert_{\mathbb{R}/\mathbb{Z}} = \lvert 17 y_s - 1\rvert \le 17\tau' - 1 < 15/256$, whereas if $y_{s+1} = 16 y_s \le \tau'$ stays low ($y_s \le \tau'/16$) then absence of triples forces the preceding step $y_{s-1} = (15 + y_s)/16 \ge 1 - \tau'$ to be high ($y_s \ge 1 - 16\tau'$), giving
     $$17(1 - 16\tau') \le \lVert 17 \cdot 16^s x\rVert_{\mathbb{R}/\mathbb{Z}} = 17 y_s \le \frac{17\tau'}{16} < \frac{271}{4096},$$
     with **strict positive lower margin above $1/16$** equal to $17(1 - 16\tau') - 1/16 = 256(271/4096 - 17\tau'/16) > 0$ (and upper gap margin $15/256 - (17\tau' - 1) = 16(271/4096 - 17\tau'/16) > 0$). Thus for all $s \ge M_0$, $\lVert 17 \cdot 16^s x\rVert_{\mathbb{R}/\mathbb{Z}}$ stays uniformly at distance at least
     $$\eta_0(\tau') := \min\!\left(\frac{15}{256} - (17\tau' - 1),\; 17(1 - 16\tau') - \frac{1}{16},\; \frac{271}{4096} - \frac{17\tau'}{16}\right) = \frac{271}{4096} - \frac{17\tau'}{16} > 0$$
     from $[15/256, 1/16] \cup [271/4096, 1/2]$ (at $\tau' = \tau_{\mathrm{TM}}$, $\eta_0(\tau_{\mathrm{TM}}) > 5.56 \times 10^{-8}$ via `thueMorseHexConst_decimal_enclosure`). Because the positive scaled tail $0 < 16^s X^*(K, w) - S_s^{(M^*)} = \sum_{j = 1}^{\infty} M^*(K, w, s + j)\,16^{-j} = O_K(s^{-2}) \to 0$ (`dipoleForcing_bbp_asymptotic`), $D_s^{(M^*)} := \operatorname{ratCircleNorm}(17 S_s^{(M^*)} + M^*(s + 1))$ **avoids both $[15/256, 1/16]$ and $[271/4096, 1/2]$ for all sufficiently large $s$**.
   - *Exact start-map correspondence & globally certified finite replica at $K = 1, w = \operatorname{thueMorseBit}$ (`D7`, `Q1`):* For **every** integer $m \ge 1$, $(m + 1)^3 \le 8 m^3 < 16 m^3$, so $\lfloor\log_{16}((m + 1)^3)\rfloor \le \lfloor\log_{16}(m^3)\rfloor + 1$, whence $d_1(m + 1) \le d_1(m) + 1$ and $m \mapsto m - d_1(m)$ is **globally nondecreasing on all $m \ge 1$** (also kernel-checked for $m \ge m_0(K)$ in `sub_dipoleSpan_mono`). Moreover, for $m \ge m_0(1) = 11664$, $2 d_1(m) \le m$, so $m - d_1(m) = n \implies m \le 2n$ (matching Lean's upper filter bound `2 * n` in `dipoleStartSumRat`), while at $m = 11832$ one has $d_1(11832) = 13$ and $11832 - 13 = 11819 > 11791$, proving globally that **no** $m \ge 11832$ can satisfy $m - d_1(m) \le 11791$. `cycle12_audit_probe_v3.py` Part B evaluates `11,792` forcing entries ($0 \le n \le 11791$) and `11,791` prefix steps ($0 \le n \le 11790$), confirming $M^*(n) > 0$, $\operatorname{Odd}(\operatorname{den}(M^*(n)))$, $\operatorname{Odd}(\operatorname{den}(S_n^{(M^*)}))$, and across the `128` post-threshold steps $11663 \le s \le 11790$ (`64` even, `64` odd; odd shift `11663` reverses parity relative to $\tau_{\mathrm{TM}}$) `even_ge = 43, odd_ge = 0, gap = 0, wall = 0`, with `111`-bit odd denominator (`9` milli-bits/step) on $17 S_{11790}^{(M^*)} + M^*(11791)$ vs. finite actual-BBP non-$2$ odd-denominator samples `[(32, 8593), (64, 8671), (128, 8765), (256, 8550)]` (`PART_B_K1_15X_DIPOLE_11663_11790`, `ODD_DEN_MILLIBITS_SAMPLE_BBP`; finite contrast only—the asymptotic growth lower bound is proved in item 3 below).
3. **Part C — Stronger smooth $\mathbb{Z}[1/3]$ prime-valuation-preserving BBP perturbation $M_3$ overturning exponential-denominator-growth sufficiency (Astra `01a2b213` §3.1; `D1`, `D3`, `I3`; verified in `cycle12_audit_probe_v3.py` Part C):**
   Fix any finite smoothness order $K \ge 1$ and $d \ge K + 3$. Choose $L \in \mathbb{N}$ ($L \ge 2$) and an eventual critical avoider
   $$X := \frac{\lfloor 16^L \pi \rfloor + \tau_{\mathrm{TM}}}{16^L}, \qquad \delta := X - \pi$$
   (note $\lvert\delta\rvert \le 16^{-L}$, and at most one $L \in \mathbb{N}$ could satisfy $\{16^L \pi\} = \tau_{\mathrm{TM}}$ since $\pi \notin \mathbb{Q}$; choosing $L$ past any such index—or choosing between two distinct $\Omega_{\mathrm{TM}}$ tails—ensures $X \neq \pi$ while $\operatorname{fract}(16^n X) = \operatorname{fract}(16^{n - L}\tau_{\mathrm{TM}}) \notin (\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$ for all $n \ge L$). For $C > 0$, set $B_n := 3^{\lceil \log_3(C(n + 1)^d) \rceil}$ ($n \ge 1$), $R_0 := 0$, and choose $R_n \in B_n^{-1}\mathbb{Z} \subset \mathbb{Z}[1/3]$ with $\lvert R_n - 16^n \delta\rvert \le B_n^{-1}$ (e.g. $R_n = \lfloor B_n 16^n \delta + 1/2 \rfloor / B_n$). Define
   $$M_3(0) := A(0) = \frac{47}{15}, \qquad M_3(n) := A(n) + R_n - 16 R_{n-1} \quad (n \ge 1).$$
   - *Exact telescoping and supercritical avoidance (`D1`):* By induction on $n \ge 0$, $S_n^{(M_3)} := \sum_{j=0}^n 16^{n - j} M_3(j) = S_n^{(A)} + R_n$, so $\sum_{j=0}^n M_3(j) 16^{-j} = \sum_{j=0}^n A(j) 16^{-j} + 16^{-n} R_n \to \pi + \delta = X$ as $n \to \infty$ (since $\lvert 16^{-n} R_n - \delta\rvert \le (16^n B_n)^{-1} \to 0$). Moreover, writing $R_s = 16^s(X - \pi) + \varepsilon_s$ ($\lvert\varepsilon_s\rvert \le B_s^{-1}$) and $S_s^{(A)} = 16^s \pi - \operatorname{bbpTail}(s)$ gives
     $$17 S_s^{(M_3)} + M_3(s + 1) = 17 S_s^{(A)} + A(s + 1) + R_s + R_{s+1} = 17 \cdot 16^s X - \bigl(\operatorname{bbpTail}(s) + \operatorname{bbpTail}(s + 1)\bigr) + (\varepsilon_s + \varepsilon_{s+1}).$$
     By the three-boundary separation in item 2 applied to the irrational critical avoider $X$ ($\tau' = \tau_{\mathrm{TM}}$; note that for $s \ge L + 1$, $y_{s - 1}(X) = \operatorname{fract}(16^{s - 1 - L}\tau_{\mathrm{TM}})$ already avoids triples because `thueMorseBit` is cube-free), $\lVert 17 \cdot 16^s X\rVert_{\mathbb{R}/\mathbb{Z}}$ stays at distance $\ge \eta_0(\tau_{\mathrm{TM}}) = 271/4096 - 17\tau_{\mathrm{TM}}/16 > 5.56 \times 10^{-8}$ from $[15/256, 1/16] \cup [271/4096, 1/2]$ for all $s \ge L + 1$, while $\operatorname{bbpTail}(s) + \operatorname{bbpTail}(s + 1) + B_s^{-1} + B_{s+1}^{-1} \to 0$, so $D_s^{(M_3)} := \operatorname{ratCircleNorm}(17 S_s^{(M_3)} + M_3(s + 1))$ **avoids both $[15/256, 1/16]$ and $[271/4096, 1/2]$ (and locks $\ge 15/256$ to a single parity) for all sufficiently large $s$**.
   - *Exact prime-by-prime reduced-denominator preservation outside $p = 3$ & positive exponential mixed-prefix denominator growth (`D3`):* Let $q = a / b \in \mathbb{Q}$ ($\gcd(a, b) = 1, b > 0$) and $r = c / 3^e \in \mathbb{Z}[1/3]$ ($e \ge 0$), and let $p \neq 3$ be any prime with $v := v_p(b) \ge 0$. In $q + r = \frac{a \cdot 3^e + b c}{b \cdot 3^e}$, if $v = 0$ then $p \nmid b \cdot 3^e$, so $v_p(\operatorname{den}(q + r)) = 0 = v$; if $v \ge 1$, then $p \nmid a \cdot 3^e$ while $p^v \mid b c$, so $p \nmid (a \cdot 3^e + b c)$ and $p^v \parallel b \cdot 3^e$, giving $v_p(\operatorname{den}(q + r)) = v = v_p(\operatorname{den}(q))$. Applying this to $R_n - 16 R_{n-1}, R_n, R_s + R_{s+1} \in \mathbb{Z}[1/3]$ proves that **for every prime $p \neq 3$ and every $n, s \ge 0$**:
     $$v_p\bigl(\operatorname{den}(M_3(n))\bigr) = v_p\bigl(\operatorname{den}(A(n))\bigr), \quad v_p\bigl(\operatorname{den}(S_n^{(M_3)})\bigr) = v_p\bigl(\operatorname{den}(S_n^{(A)})\bigr), \quad v_p\bigl(\operatorname{den}(17 S_s^{(M_3)} + M_3(s+1))\bigr) = v_p\bigl(\operatorname{den}(17 S_s^{(A)} + A(s+1))\bigr).$$
     Because $\operatorname{Odd}(\operatorname{den}(A(n)))$ holds for all $n \ge 0$ (item 1) and $3$ is odd, $\operatorname{den}(M_3(n))$ is **strictly odd** and polynomially bounded ($\le 3 C (n + 1)^{d + 4} \cdot O(1)$), and elementarily $\bigl\lvert\log\operatorname{den}(17 S_s^{(M_3)} + M_3(s + 1)) - \log\operatorname{den}(17 S_s^{(A)} + A(s + 1))\bigr\rvert \le \log B_{s+1} = O(\log s)$ (so $M_3$ shares the exact same exponential mixed-prefix denominator growth rate as actual BBP whenever that rate exists). Furthermore (`D3`), to establish positive exponential growth directly: for every $s \ge 3$ and every prime $p \in (4s + 7,\; 8s + 5]$ with $p \equiv 1 \pmod 4$ (so $p \equiv 1 \text{ or } 5 \pmod 8$ and $p > 19 > 17$, $p \neq 3$), we have $2p > 8s + 14 > 8(s + 1) + 5$ and $p > 4(s + 1) + 3 > 2(s + 1) + 1$, so across all $0 \le j \le s + 1$ the prime $p$ divides $\operatorname{den}(A(j))$ at a **unique** index $j = m \le s$ (where $p = 8m + 1$ contributes $+4/p$ or $p = 8m + 5$ contributes $-1/p$) with $v_p(\operatorname{den}(A(m))) = 1$. Since $p \nmid 17 \cdot 16^{s - m} \cdot 4$, $p$ cannot cancel in $17 S_s^{(A)} + A(s + 1) = \sum_{j=0}^s 17 \cdot 16^{s - j} A(j) + A(s + 1)$, proving elementarily that $\prod_{4s + 7 < p \le 8s + 5,\, p \equiv 1 \pmod 4} p$ divides **both** $\operatorname{den}(17 S_s^{(A)} + A(s + 1))$ and $\operatorname{den}(17 S_s^{(M_3)} + M_3(s + 1))$ for every $s \ge 3$. By the prime number theorem in arithmetic progressions modulo $4$ ($\sum_{p \le x,\, p \equiv 1 \pmod 4} \log p \sim x / 2$; H. Davenport, *Multiplicative Number Theory*, 3rd ed., Springer, 2000, Ch. 20), this product is $\exp(2s + o(s))$, giving
     $$\liminf_{s \to \infty} \frac{1}{s}\log\operatorname{den}\bigl(17 S_s^{(M_3)} + M_3(s + 1)\bigr) = \liminf_{s \to \infty} \frac{1}{s}\log\operatorname{den}\bigl(17 S_s^{(A)} + A(s + 1)\bigr) \ge 2 > 0.$$
   - *Preservation of strict positivity and all alternating finite differences through order $K$:* For all $x \in [0, 1]$, $(4 - 2x^3 - x^4 - x^5) - (1 - x) = 2(1 - x^3) + (1 + x)(1 - x^4) \ge 0$ and $1 - x^8 = (1 - x)\sum_{r=0}^7 x^r \le 8(1 - x)$, so $4 - 2x^3 - x^4 - x^5 \ge \frac{1}{8}(1 - x^8)$ and $x^{8n} \ge (x^8)^n x^7$. Substituting $u = x^8$ ($du = 8 x^7\,dx$) in $A(n) = \int_0^1 x^{8n}(4 - 2x^3 - x^4 - x^5)\,dx$ gives, for every $j \ge 0$ and $n \ge 0$,
     $$\operatorname{altDiff}(A, j, n) = \int_0^1 x^{8n}(1 - x^8)^j(4 - 2x^3 - x^4 - x^5)\,dx \ge \frac{1}{64}\int_0^1 u^n(1 - u)^{j+1}\,du = \frac{n!(j+1)!}{64(n + j + 2)!} \ge \frac{1}{64(n + j + 2)^{j+2}}.$$
     Meanwhile, for $n \ge 2$, $16^n \delta$ cancels in $R_n - 16 R_{n-1} = (R_n - 16^n \delta) - 16(R_{n-1} - 16^{n-1}\delta)$, giving $\lvert M_3(n) - A(n)\rvert \le B_n^{-1} + 16 B_{n-1}^{-1} \le 17 C^{-1} n^{-d}$ ($d \ge K + 3$), whereas at $n = 1$, $\lvert M_3(1) - A(1)\rvert = \lvert R_1\rvert \le B_1^{-1} + 16\lvert\delta\rvert \le C^{-1} 2^{-d} + 16^{1 - L}$ and $M_3(0) - A(0) = 0$. Choosing $C$ large enough that $17 \cdot 2^K C^{-1} n^{-d} < \frac{1}{64(n + K + 2)^{K + 2}}$ for all $n \ge 2$ (possible since $d \ge K + 3 > K + 2$) and choosing $C, L$ large enough that $2^K(17 C^{-1} + 16^{1 - L}) < \min_{0 \le j \le K,\, n \in \{0, 1\}} \operatorname{altDiff}(A, j, n)$ yields $\operatorname{altDiff}(M_3, j, n) > 0$ for **all $0 \le j \le K$ and all $n \ge 0$**.
   - *Verified finite demonstration instance (`cycle12_audit_probe_v3.py` Part C, `I3`):* Evaluates $K = 2, d = 5, L = 16, C = 3^{32}$ across $0 \le n \le 880$ using certified rational enclosures `[pi_lo, pi_hi]` and `[tau_lo, tau_hi]` of exact width $16^{-920}$ with strict interior series bounds (verifying unique nearest-integer rounding $k_{\mathrm{lo}} = k_{\mathrm{hi}}$ across $1 \le n \le 880$), confirming $M_3(0) = 47/15$, $M_3(n) > 0$, $\operatorname{Odd}(\operatorname{den}(M_3(n)))$, and strict $K = 2$ differences $d_1 > 0, d_2 > 0$ across $0 \le n \le 878$, **exact `strip_prime(den, 3)` equality** between $M_3$ and $A$ on coefficients, prefixes, and $17 S_s + \text{next coeff}$ across **every** $0 \le s \le 879$ (reaching `8,610` non-$3$ milli-bits/step at $s = 879$), certified conservative-endpoint tail-plus-grid margin $\operatorname{bbpTail}_{\mathrm{hi}}(750) + \operatorname{bbpTail}_{\mathrm{hi}}(751) + B_{750}^{-1} + B_{751}^{-1} < 271/4096 - 17\tau_{\mathrm{hi}}/16$ at $s = 750$, and across all `128` steps $750 \le s \le 877$ (`64` even, `64` odd; even shift $L = 16$ locks $\ge 15/256$ to odd indices) `even_ge = 0, odd_ge = 42, gap = 0, wall = 0` (`PART_C_Z13_SMOOTH_750_877`).
4. **Surviving paper all-order Hausdorff finite-prime-support rigidity discriminator (Astra `01a2b213` §3.2; `D7`, `I2`, `I3`) and its phase limitation:**
   Suppose $M : \mathbb{N} \to \mathbb{Q}$ is **completely monotone of all orders** on $n \ge 0$ ($\operatorname{altDiff}(M, k, n) \ge 0$ for all $k, n \ge 0$) with $\lim_{n \to \infty} M(n) = 0$, and suppose $M(n) - A(n) \in \mathbb{Z}[S^{-1}]$ for a fixed finite set of primes $S$ ($\lvert S\rvert \ge 1$) with $d_n := \operatorname{den}(M(n) - A(n)) \le C'(n + 1)^D$ for some degree $D \in \mathbb{N}$ ($n \ge 0$; for real $D \ge 0$, take $k := \lfloor\lvert S\rvert D\rfloor + 1$). *(Note: this subsection is a paper theorem; it is not executed inside `cycle12_audit_probe_v3.py`.)*
   - By Hausdorff's moment theorem, $M(n) = \int_{[0, 1]} u^n\,d\mu_M(u)$ and $A(n) = \int_{[0, 1]} u^n\,d\mu_A(u)$ ($0^0 := 1$) for finite non-negative Borel measures $\mu_M, \mu_A$ on $[0, 1]$, and $\lim_{n \to \infty} M(n) = \lim_{n \to \infty} A(n) = 0$ gives $\mu_M(\{1\}) = \mu_A(\{1\}) = 0$ by dominated convergence. With $\nu := \mu_M - \mu_A$ and integral difference order $k := \lvert S\rvert D + 1 \in \mathbb{N}_{\ge 1}$, for every $n \ge 1$,
     $$\bigl\lvert \Delta^k(M - A)(n) \bigr\rvert = \left\lvert \int_{[0, 1)} u^n(1 - u)^k\,d\nu(u) \right\rvert \le \lVert\nu\rVert_{\mathrm{TV}} \sup_{u \in [0, 1]} u^n(1 - u)^k = \lVert\nu\rVert_{\mathrm{TV}}\left(\frac{n}{n+k}\right)^n\left(\frac{k}{n+k}\right)^k \le \frac{\lVert\nu\rVert_{\mathrm{TV}}\,k^k}{(n + k)^k}.$$
   - Meanwhile, $\operatorname{den}(\Delta^k(M - A)(n))$ divides $\operatorname{lcm}_{0 \le j \le k} d_{n+j} = \prod_{p \in S} p^{\max_{0 \le j \le k} v_p(d_{n+j})} \le \prod_{p \in S} C'(n + k + 1)^D = (C')^{\lvert S\rvert}(n + k + 1)^{\lvert S\rvert D}$ (which equals $(C')^{\lvert S\rvert}(n + k + 1)^{k - 1}$ for integral $D \in \mathbb{N}$). Hence the non-negative integer $\lvert\operatorname{num}(\Delta^k(M - A)(n))\rvert = \lvert\Delta^k(M - A)(n)\rvert \cdot \operatorname{den}(\Delta^k(M - A)(n)) = O_{k, S, C', \nu}(n^{\lvert S\rvert D - k}) = o(1) \to 0$ ($O(n^{-1})$ for $D \in \mathbb{N}$, and $o(1)$ for any real $D \ge 0$ since $k = \lfloor\lvert S\rvert D\rfloor + 1 > \lvert S\rvert D$) vanishes for all $n \ge N_*$. Thus $(M - A)(n)$ agrees on $n \ge N_*$ with a polynomial of degree $< k$ tending to $0$, forcing $(M - A)(n) = 0$ for all $n \ge N_*$. Finally, the signed Borel measure $d\sigma(u) := u^{N_*} d\nu(u)$ on $[0, 1]$ has all polynomial moments $\int_{[0, 1]} u^j\,d\sigma(u) = (M - A)(N_* + j) = 0$ ($j \ge 0$), so Weierstrass approximation on $C([0, 1])$ gives $\sigma \equiv 0$, hence $\nu\rvert_{(0, 1]} \equiv 0$ ($\nu = c\,\delta_0$) and **$M(n) = A(n)$ for all $n \ge 1$** ($\sum_{n \ge 0} M(n) 16^{-n} - \pi = M(0) - A(0) \in \mathbb{Q}$; and if $M(0) = A(0)$ then $M = A$ identically).
   - *Strategic implication & Cycle 13 Core witness specification (`I2`):* While this rules out finite-prime-support polynomial perturbations under **all-order** complete monotonicity, uniqueness $M = A$ alone reproduces Cycle 8's Outcome `(c)` rigidity unless all-order complete monotonicity or fixed-degree $A(n) \in \mathbb{Q}(n)$ yields a **quantitative phase inequality** on $D_s$. Conversely, when testing in Cycle 13 whether an all-order completely monotone moving-odd-denominator rational sequence $M(n)$ can still avoid $(\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$, one must explicitly require an **irrational weighted sum** $X = \sum_{n \ge 0} M(n) 16^{-n} \notin \mathbb{Q}$ (preserving strictly odd polynomially bounded coefficient denominators and BBP leading decay $15 / (64 n^2)$ or $M(0) = 47/15$), because the unperturbed rational-sum base $15 \cdot \operatorname{dipoleBaseFRat}(n)$ already has a positive Hausdorff density on $[0, 1]$, all-order strict alternating differences (`dipoleBaseF_altDiff_ge_all`), moving odd denominators, and rational sum $48$ (`dipoleBaseFRat_hasSum`), trivially avoiding $(\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$.

### 8.3 Queued Cycle 13 `#2` Scout `Gate 0`–`Gate 1` paper reduction & contract: parity-aligned base-$256$ `{15, 240}` Cantor proximity against period denominators

1. **Aligned base-$256$ `{15, 240}` tail consequence of supercritical avoidance (Astra `01a2b213` §3.3; `D1`, `D4`, `D7`):**
   *(Note: §8.3 is a paper reduction and pre-committed Cycle 13 `#2` Scout contract; the $d_{C_{256}}(Q)$ solver will be implemented in Cycle 13.)* Suppose `Irrational Real.pi` (`irrational_pi`) and suppose `Real.pi` eventually avoids `Set.Ioo τ' (1 - τ')` from some index $N_0 \in \mathbb{N}$ onward for some $\tau' < 271 / 4352$ (for $\tau_{\mathrm{TM}} < \tau' < 271/4352$, $(\tau', 1 - \tau') \subset (\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$, so eventual avoidance of `Ioo τ' (1 - τ')` is a **weaker** hypothesis than critical avoidance $A(\pi)$ and refuting it establishes the stronger supercritical benchmark $\forall \delta < 271/4352$ and *a fortiori* refutes $A(\pi)$; for $\tau' < \tau_{\mathrm{TM}}$ eventual avoidance is already impossible by `irrational_cofinal_fract_mem_Ioo_thueMorse`).
   - *Explicit parity-lock-to-opposite-digit proof (`D1`):* In [`ThueMorseSubshift.lean`](../PiDisjunctivity/BBP/ThueMorseSubshift.lean), `supercritical_avoid_word_and_no_triple` assigns to $k \ge 0$ the binary `{0, F}` side label $u(k) \in \{0, 1\}$ ($u(k) = 0 \implies \operatorname{fract}(16^{N_0 + k}\pi) \in (0, \tau'] \subset (0, 1/16)$, leading hexadecimal digit $0$; $u(k) = 1 \implies \operatorname{fract}(16^{N_0 + k}\pi) \in [1 - \tau', 1) \subset (15/16, 1)$, leading hexadecimal digit $15$) and supplies $m_0 \in \mathbb{N}$ such that no triple $u(p) = u(p + 1) = u(p + 2)$ occurs for $p \ge m_0 + 1$. By §8.2(2) above (`realCircleNorm_seventeen_of_pair_or_doublet`), for every $s = N_0 + k \ge N_0 + m_0 + 2$, a same-side pair $u(k) = u(k + 1)$ forces $\lVert 17 \cdot 16^s \pi\rVert_{\mathbb{R}/\mathbb{Z}} \ge 17(1 - 16\tau') > 1/16$. Meanwhile, `irrational_avoid_supercritical_locked_parity` supplies an alignment parity $r < 2$ and $M_0 \in \mathbb{N}$ such that $\lVert 17 \cdot 16^{r + 2j}\pi\rVert_{\mathbb{R}/\mathbb{Z}} \le 17\tau' - 1 < 15/256 < 1/16$ for all $j \ge M_0$. Hence for $M_1 := r + 2\max(M_0,\; N_0 + m_0 + 2)$ and every $j \ge 0$, index $s = M_1 + 2j \ge N_0 + m_0 + 2$ cannot have a same-side pair, forcing $u(M_1 - N_0 + 2j) \neq u(M_1 - N_0 + 2j + 1)$ (at $\tau' = \tau_{\mathrm{TM}}$, this conclusion is also given directly by public theorem `irrational_critical_avoidance_pair_alternation_and_occupancy`).
   - Thus every aligned hexadecimal digit pair starting at $N \ge M_1$ with $N \equiv M_1 \pmod 2$ is `0F` ($15$) or `F0` ($240$); by irrationality of $\pi$, $\{16^N \pi\}$ has a unique non-terminating base-$256$ expansion and therefore satisfies
     $$\{16^N \pi\} \in C_{256} := \left\{\sum_{j = 1}^{\infty} \frac{c_j}{256^j} : c_j \in \{15, 240\}\right\} \qquad (\forall N \ge M_1,\; N \equiv M_1 \pmod 2),$$
     a fixed self-similar two-digit base-$256$ Cantor set of Hausdorff and box dimension **$\dim_H(C_{256}) = \frac{\log 2}{\log 256} = \frac{1}{8} = 0.125$** (`D4`: far thinner than $\frac{\log 15}{\log 16} > 0.9767$ for avoiding one hex digit, $\frac{\log 255}{\log 256} > 0.9992$ for avoiding one *aligned* base-$256$ two-digit block, or $\frac{\log(8 + \sqrt{63})}{\log 16} > 0.9985$ for avoiding an overlapping length-$2$ hex word such as `01`).
2. **Primitive odd-denominator Cantor distance $d_{C_{256}}(Q_n) = O(\lvert e_n\rvert)$:**
   For any odd integer $Q \ge 1$, define the primitive Cantor proximity
   $$d_{C_{256}}(Q) := \min_{\substack{P \in \mathbb{Z} \\ \gcd(P, Q) = 1}} \min_{x \in C_{256}} \lvert Q x - P\rvert.$$
   Given any reduced rational approximation $u_n / q_n$ to $\theta = \pi / 4$ ($\gcd(u_n, q_n) = 1$, $q_n = 2^{a_n} Q_n$ with $a_n \ge 0$ and $Q_n \ge 1$ odd, $e_n := q_n \theta - u_n$), choose the **least** integer $N \ge M_1$ with $N \equiv M_1 \pmod 2$ and $4N + 2 \ge a_n$, and set $r_n := 4N + 2 - a_n \ge 0$. If $4 M_1 + 2 \ge a_n$ then $N = M_1$ gives $r_n \le 4 M_1 + 2$; if $4 M_1 + 2 < a_n$ then stepping $N$ by $+2$ advances $4N + 2$ by $+8$, so minimality of $N$ ($4(N - 2) + 2 \le a_n - 1$) gives $r_n \le 7$. Thus $0 \le r_n \le \max(4 M_1 + 2, 7)$ uniformly in $n$. Setting $P_n := 2^{r_n} u_n - Q_n \lfloor 16^N \pi \rfloor \in \mathbb{Z}$, we have $\gcd(P_n, Q_n) = \gcd(2^{r_n} u_n, Q_n) = 1$ (since $Q_n$ is odd and $\gcd(u_n, Q_n) = 1$) and, using $16^N \pi = 2^{4N + 2} \theta = 2^{r_n}(2^{a_n}\theta)$,
   $$Q_n \{16^N \pi\} - P_n = Q_n\bigl(16^N \pi - \lfloor 16^N \pi \rfloor\bigr) - \bigl(2^{r_n} u_n - Q_n \lfloor 16^N \pi \rfloor\bigr) = 2^{r_n}(q_n \theta - u_n) = 2^{r_n} e_n.$$
   Since $\{16^N \pi\} \in C_{256}$, eventual avoidance of `Ioo τ' (1 - τ')` forces
   $$d_{C_{256}}(Q_n) \le 2^{r_n}\lvert e_n\rvert \le \max(4 \cdot 16^{M_1}, 128)\,\lvert e_n\rvert \qquad (\forall n).$$
   Consequently, exhibiting **any** reduced approximation family $u_n / q_n \to \pi / 4$ with $\limsup_{n \to \infty} d_{C_{256}}(Q_n) / \lvert e_n\rvert = \infty$ would refute eventual avoidance of `Ioo τ' (1 - τ')` for **every** $\tau' < 271 / 4352$!
3. **Dyadic Farey counting scale ($\sigma > 1 / 7$ sublinear threshold), delayed-control & exact-zero solver requirements (`D2`, `I1`, `I4`):**
   For $T \ge 2$ and $0 < \sigma \le 1$, any reduced fraction $P / Q$ with $T \le Q < 2T$, $\gcd(P, Q) = 1$, and $\min_{x \in C_{256}} \lvert Q x - P\rvert \le T^{-\sigma}$ satisfies $\min_{x \in C_{256}} \lvert x - P / Q\rvert \le T^{-1 - \sigma}$. Choosing $k \ge 1$ with $256^{k - 1} < T^{1 + \sigma} \le 256^k$ ($2^k < 2 T^{(1 + \sigma)/8}$), $C_{256}$ is covered by $2^k$ depth-$k$ cylinders of length $\le 256^{-k} \le T^{-1 - \sigma}$, whose $T^{-1 - \sigma}$-neighborhoods each have length $\le 3 T^{-1 - \sigma}$. Since distinct reduced fractions in $[T, 2T)$ are separated by $\lvert P/Q - P'/Q'\rvert \ge \frac{1}{Q Q'} > \frac{1}{4 T^2}$, each neighborhood contains at most $1 + \lfloor 12 T^{1 - \sigma} \rfloor$ reduced fractions, bounding the number of **reduced fractions $P / Q$ ($T \le Q < 2T, \gcd(P, Q) = 1$) with $\min_{x \in C_{256}} \lvert Q x - P\rvert \le T^{-\sigma}$**—and consequently the number of **distinct exceptional denominators $T \le Q < 2T$ satisfying $d_{C_{256}}(Q) \le T^{-\sigma}$** (`D2`)—by
   $$2 T^{(1 + \sigma)/8}\bigl(1 + 12 T^{1 - \sigma}\bigr) = O\!\left(T^{(1 + \sigma)/8}(1 + T^{1 - \sigma})\right) = O\!\left(T^{(9 - 7\sigma)/8}\right),$$
   which is **strictly sublinear $o(T)$ whenever $\sigma > 1 / 7 \approx 0.1429$** ($O(T^{1/4})$ at $\sigma = 1$ for continued-fraction convergents, and sublinear at `(S1-D)`'s observed finite error exponent $\sigma \approx 0.247 > 1/7$). Cycle 13's `~20%` `#2` Scout (`Gate 0`–`Gate 1` exact Python solver, `0` Lean spend) must enforce two concrete safeguards before drawing strategic conclusions:
   - *Terminating exact-zero and interval-enclosure solver design (`I4`):* Primitive rationals can lie **inside** $C_{256}$ and yield exact zero distance—for example $Q = 17$, where $1 / 17 = \sum_{j \ge 1} 15 \cdot 256^{-j} \in C_{256}$ and $16 / 17 = \sum_{j \ge 1} 240 \cdot 256^{-j} \in C_{256}$ give $d_{C_{256}}(17) = 0$! Because pure depth refinement never terminates at $d_{C_{256}}(Q) = 0$, the solver must (a) detect periodic base-$256$ `{15, 240}` expansion membership $P / Q \in C_{256}$ directly via finite-state remainder cycling modulo $Q$ ($r_{j+1} = 256 r_j - c_j Q \in [15 Q / 255, 240 Q / 255] = [Q / 17, 16 Q / 17]$), (b) return certified rational enclosures $[d_{\mathrm{lo}}, d_{\mathrm{hi}}]$ using exact endpoints $\min C_{256} = 1 / 17$ and $\max C_{256} = 16 / 17$ of each cylinder, and (c) report an explicit `INCONCLUSIVE` outcome whenever a node/depth cap is reached before $[d_{\mathrm{lo}}, d_{\mathrm{hi}}]$ resolves the requested threshold comparison (including both $d_{\mathrm{lo}} = 0 < d_{\mathrm{hi}}$ and positive enclosures straddling a comparison threshold, retaining $[d_{\mathrm{lo}}, d_{\mathrm{hi}}]$ as partial evidence, `I5`).
   - *Deliberately delayed avoiding control (`I1`, `D11`):* Include the delayed $K = 1$ scaled dipole target $\theta^* := X^*(1, t) / 4 = 12 + \tau_{\mathrm{TM}} / (4 \cdot 16^{11663})$ alongside `IMP-2` ($\tau_{\mathrm{TM}}$ convergents) and $M_3 / 4$: at the trivial approximation $u_0 / q_0 = 12 / 1$ ($Q_0 = 1$), $d_{C_{256}}(1) = 1 / 17$ while $\lvert e_0\rvert = \tau_{\mathrm{TM}} / (4 \cdot 16^{11663})$, producing a huge isolated finite ratio $d_{C_{256}}(1) / \lvert e_0\rvert = \frac{4}{17\tau_{\mathrm{TM}}} 16^{11663} > 16^{11662}$ absorbed by the finite onset multiplier $4 \cdot 16^{M_1}$ ($M_1 = 11663$, or any $11663 + 2j$ with $j \ge 0$, since `thueMorseBit` pairs into `01`/`10` at even bit offsets whereas $11664$ starts with $t_1 t_2 = 11$). Record each control's `/ 4` normalization and alignment delay $M_1$, and advance toward `Gate 2` only upon identifying an arithmetic mechanism preventing persistent exceptional-set membership across growing denominators $Q_n \to \infty$, never from isolated finite ratios alone.

### 8.4 Reproducible frozen Cycle 12 Level 2.5 audit probe (`v3`) and execution receipt

- **Frozen script path:** `/tmp/pi-m4-cycle12-audit-probe-20261226/cycle12_audit_probe_v3.py` (`29,266` bytes, SHA-256 `0d8e5d3dca2430fb2a4c2fe4db6661d4f3f3893ad477688a3f89826dd2f918a0`, 100% `int` / `Fraction` exact arithmetic, `0` floats, verified under `python3 -W error` and `python3 -W error -O` with `0` warnings and byte-identical stdout; superseding pre-consultation `v1` snapshot `cycle12_audit_probe.py`, `21,107` bytes, SHA-256 `ded5a5636188ac8234b1f6f44a2917ace6969446d178538f1748a065e90b847e`, and initial-review `v2` snapshot `cycle12_audit_probe_v2.py`, `29,104` bytes, SHA-256 `e97ae4c0f902623522f8c5609bcff8a8a8b4f968a5f57c3bd218644c221e6cf1`).
- **Frozen receipt path:** `/tmp/pi-m4-cycle12-audit-probe-20261226/receipt_v3.txt` (`800` bytes, SHA-256 `4f6e1af7c5512415c2a7e6bc21d5d0fc3b986481061ef19cb473a3cc690adaa4`; superseding initial-review `receipt_v2.txt`, `800` bytes, SHA-256 `598a5f74c7d8b651e5ad61e9d8170babf0ccbf27312f9698a51970fd8086e04f`).

```python
#!/usr/bin/env python3
# Copyright (c) 2026 Adam Feuer. All rights reserved.
# SPDX-License-Identifier: MIT
r"""Cycle 12 Level 2.5 Basis-Point Audit exact-arithmetic probe v3 (zero floats, fail-closed on -O).

Tests:
1. Part A — Coordinate (iii)+(iv) Homogeneous-Kernel Quotient & Slab Lower Bound on (S2)+(S1):
   - Computes exact rational period-integral / Pade approximants u_n / q_n to theta = pi / 4 across:
     * (S1-B) Legendre-Stieltjes Pade [n-1/n] over Q(i) poles +/- i (1 <= n <= 20),
     * (S1-C) Higher-pole real even [0, 1] integral int_0^1 w^(2n)(1-w^2)^(2n)(1+w^2)^(-n-1) dw
       (1 <= n <= 18),
     * (S1-D) Simplified Hata-type symmetric Q(i) contour integral (1 <= n <= 24).
   - Evaluates m-way denominator gcds g_n^(m) = gcd(q_n, ..., q_{n+m-1}) and 2x2 minor gcds
     G_n^(m) = gcd_{0 <= i < j < m} |q_{n+i} u_{n+j} - q_{n+j} u_{n+i}| across m in {2, 3, 4, 5}
     on windows contained in the computed ranges (noting u(ker_Z(q)) = (G_n^(m) / g_n^(m)) Z):
     verifies in the computed range 2 <= n <= 24 of (S1-D) that 5 | q_n (blocking p in {3, 5} on
     windows within 2 <= n <= 24 while allowing modularly solvable p = 11 cases since
     16^t - 11 == 0 mod 5), whereas (S1-B) and (S1-C) attain coprime windows g_n^(m) = 1.
   - Checks across 300 primitive pair kernel vectors v in ker_Z(q) that u . v != 0 and the exact
     algebraic slab identity e . v = -u . v in Z holds within the width-(1/4)*16^-920 rational theta enclosure
     (giving L_e(v) >= |u . v| >= 1 whenever u . v != 0, while noting ker_Z(q) cap ker_Z(u) has
     rank >= m - 2 for m >= 3), and checks across 316 solvable inhomogeneous instances q . c = M
     (including 22 solvable (m, start, t) window-exponent instances with p = 11, t in {4, 8, 12} on (S1-D) at n >= 2) consistency with the algebraic lower
     bound L_e(c) >= ||M * (pi / 4)||_{R/Z} (showing homogeneous kernel reduction alone cannot
     force L_e(c) -> 0 unless ||(16^t - p) theta||_{R/Z} is already small).
2. Part B — Coordinate (i)+(ii) Mathematical Replica of Lean K=1 15x Cancelling-Dipole Forcing:
   - Evaluates M*(n) = 15 * (dipoleBaseFRat(n) + dipolePertRat(1, b_TM, n)) with dipoleRK(1) = 2,
     dipoleThreshold(1) = 11664, dipoleSpan(1, m) = floor(log_16(m^3)) + 3, and
     b_TM(m) = (thueMorseBit(m - 11664) == 1) across 0 <= n <= 11791 (`11,792` forcing entries;
     certifying global start-map completeness via (m+1)^3 < 16 m^3 => m - span(m) globally nondecreasing for m >= 1 and 11832 - span(11832) = 11819 > 11791).
   - Verifies M*(n) > 0 and Odd(den(M*(n))) across 0 <= n <= 11791, Odd(den(S_n^(M*))) across
     0 <= n <= 11790 (`11,791` prefix steps), and across the 128 post-threshold steps
     11663 <= s <= 11790 (`64` even, `64` odd) verifies `0 / 128` forbidden-gap [15/256, 1/16]
     hits, `0 / 128` upper-wall >= 271/4096 hits, and single-parity `even_ge = 43, odd_ge = 0`
     (with 111-bit odd combined denominator at s = 11790, 9 milli-bits/step vs. 8,550 milli-bits/step
     at s = 256 on actual BBP).
3. Part C — Stronger Z[1/3] Prime-Valuation-Preserving Smooth BBP Perturbation Countermodel:
   - Verifies first on paper-matched formula that actual BBP A(n) has STRICTLY ODD reduced
     denominator for every 0 <= n <= 260 (since -2/(8n+4) - 1/(8n+6) = -(3n+2)/((2n+1)(4n+3))).
   - Constructs a finite demonstration instance of Astra 01a2b213's Z[1/3] perturbation
     M_3(0) = A(0) = 47/15, M_3(n) = A(n) + R_n - 16 R_{n-1} (n >= 1) targeting the eventual
     critical avoider X = (floor(16^L pi) + tau_TM) / 16^L at L = 16 with R_n in B_n^(-1) Z,
     B_n = 3^(ceil(log_3(C (n + 1)^5))) (C = 3^32 > 1.85e15 > 16^12), evaluated across 0 <= n <= 880
     using rational enclosures [pi_lo, pi_hi] and [tau_lo, tau_hi] of exact width 16^-920 (with strict interior endpoints) so the
     nearest 1/B_n-grid point round(B_n * 16^n * (X - pi)) is certified uniquely across 1 <= n <= 880.
   - Verifies across 0 <= n <= 878 that M_3(n) > 0, altDiff_1(M_3, n) > 0, altDiff_2(M_3, n) > 0
     (`K = 2` strict monotonicity), Odd(den(M_3(n))), and for EVERY 0 <= s <= 879:
     strip3(den(M_3(s))) == strip3(den(A(s))),
     strip3(den(S_s^(M_3))) == strip3(den(S_s^(A))), and
     strip3(den(17 S_s^(M_3) + M_3(s+1))) == strip3(den(17 S_s^(A) + A(s+1)))
     (exact reduced-denominator p-adic valuation agreement at EVERY prime p != 3, reaching
     8,610 non-3 milli-bits/step at s = 879!), while across all 128 post-tail-decay steps
     750 <= s <= 877 (where bbpTail(s) + bbpTail(s+1) + B_s^(-1) + B_(s+1)^(-1) < 271/4096 - 17*tau_TM/16),
     D_s^(M_3) = ratCircleNorm(17 S_s^(M_3) + M_3(s+1)) achieves `0 / 128` forbidden-gap
     [15/256, 1/16] hits, `0 / 128` upper-wall >= 271/4096 hits, and strict single-parity locking
     (`even_ge = 0, odd_ge = 42`).
"""

from fractions import Fraction
import math


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def rat_circle_norm(q: Fraction) -> Fraction:
    f = q - (q.numerator // q.denominator)
    return f if f <= Fraction(1, 2) else Fraction(1, 1) - f


def thue_morse_bit(n: int) -> int:
    return n.bit_count() & 1


def bbp_coeff_rat(n: int) -> Fraction:
    return (
        Fraction(4, 8 * n + 1)
        - Fraction(2, 8 * n + 4)
        - Fraction(1, 8 * n + 5)
        - Fraction(1, 8 * n + 6)
    )


def certified_pi_interval(n_terms: int = 260) -> tuple[Fraction, Fraction]:
    s = Fraction(0, 1)
    p16 = 1
    for k in range(n_terms + 1):
        s += Fraction(bbp_coeff_rat(k), p16)
        p16 *= 16
    # Unscaled remainder sum_{k >= n_terms + 1} A(k) 16^(-k) satisfies 0 < rem < 16^(-n_terms)
    rem_hi = Fraction(1, 16 ** n_terms)
    return (s, s + rem_hi)


def certified_tau_tm_interval(n_digits: int = 260) -> tuple[Fraction, Fraction]:
    s = Fraction(0, 1)
    p16 = 16
    for j in range(n_digits):
        if thue_morse_bit(j) == 1:
            s += Fraction(15, p16)
        p16 *= 16
    return (s, s + Fraction(1, 16 ** n_digits))


def ext_gcd(a: int, b: int) -> tuple[int, int, int]:
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        return (-old_r, -old_s, -old_t)
    return (old_r, old_s, old_t)


def multi_bezout(vals: list[int]) -> tuple[int, list[int]]:
    require(len(vals) >= 1, "empty bezout input")
    g = vals[0]
    coeffs = [1]
    if g < 0:
        g = -g
        coeffs = [-1]
    for v in vals[1:]:
        g_new, x, y = ext_gcd(g, v)
        coeffs = [c * x for c in coeffs] + [y]
        g = g_new
    require(sum(c * v for c, v in zip(coeffs, vals)) == g, "bezout identity failed")
    return (g, coeffs)


def poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0, 1)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] += ai * bj
    return out


def poly_pow(base: list[Fraction], exp: int) -> list[Fraction]:
    res = [Fraction(1, 1)]
    cur = base[:]
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul(res, cur)
        e >>= 1
        if e:
            cur = poly_mul(cur, cur)
    return res


def poly_divmod(num: list[Fraction], den: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    num = num[:]
    while len(den) > 1 and den[-1] == 0:
        den = den[:-1]
    require(den[-1] != 0, "zero denominator polynomial")
    ddeg = len(den) - 1
    if len(num) - 1 < ddeg:
        return ([Fraction(0, 1)], num)
    q = [Fraction(0, 1)] * (len(num) - ddeg)
    while len(num) - 1 >= ddeg:
        if num[-1] != 0:
            lead = num[-1] / den[-1]
            shift = len(num) - 1 - ddeg
            q[shift] = lead
            for j in range(ddeg + 1):
                num[shift + j] -= lead * den[j]
        num.pop()
    if not num:
        num = [Fraction(0, 1)]
    return (q, num)


def compute_s1b_approximants(max_n: int) -> list[tuple[int, int]]:
    out: list[tuple[int, int]] = []
    leg: dict[int, list[Fraction]] = {
        0: [Fraction(1, 1)],
        1: [Fraction(0, 1), Fraction(1, 1)],
    }
    for m in range(2, 2 * max_n + 1):
        xp = [Fraction(0, 1)] + leg[m - 1]
        cur = [Fraction(0, 1)] * (m + 1)
        for j, v in enumerate(xp):
            cur[j] += Fraction(2 * m - 1, m) * v
        for j, v in enumerate(leg[m - 2]):
            cur[j] -= Fraction(m - 1, m) * v
        leg[m] = cur
    for n in range(1, max_n + 1):
        poly = [(4 ** n) * c for c in leg[2 * n]]
        q_poly, r_poly = poly_divmod(poly, [Fraction(1, 1), Fraction(0, 1), Fraction(1, 1)])
        require(len(r_poly) == 1 or r_poly[1] == 0, "odd remainder in even Legendre")
        a_rat = r_poly[0]
        b_rat = -sum(c / (j + 1) for j, c in enumerate(q_poly))
        ratio = b_rat / a_rat
        out.append((ratio.numerator, ratio.denominator))
    return out


def compute_s1c_approximants(max_n: int) -> list[tuple[int, int]]:
    out: list[tuple[int, int]] = []
    j_tab: dict[int, tuple[Fraction, Fraction]] = {1: (Fraction(1, 1), Fraction(0, 1))}
    for m in range(1, max_n + 2):
        cpi, crat = j_tab[m]
        j_tab[m + 1] = (
            Fraction(2 * m - 1, 2 * m) * cpi,
            Fraction(2 * m - 1, 2 * m) * crat + Fraction(1, 2 * m * (2 ** m)),
        )
    for n in range(1, max_n + 1):
        p1 = poly_pow([Fraction(-1, 1), Fraction(1, 1)], n)
        p2 = poly_pow([Fraction(2, 1), Fraction(-1, 1)], 2 * n)
        prod = poly_mul(p1, p2)
        cpi_tot = Fraction(0, 1)
        crat_tot = Fraction(0, 1)
        for k, ck in enumerate(prod):
            if ck == 0:
                continue
            power = k - (n + 1)
            if power < 0:
                jp, jr = j_tab[-power]
                cpi_tot += ck * jp
                crat_tot += ck * jr
            else:
                up = poly_pow([Fraction(1, 1), Fraction(1, 1)], power)
                val = sum(c / (2 * idx + 1) for idx, c in enumerate(up))
                crat_tot += ck * val
        require(cpi_tot != 0, f"S1-C zero pi coeff at n={n}")
        ratio = -crat_tot / cpi_tot
        out.append((ratio.numerator, ratio.denominator))
    return out


def compute_s1d_approximants(max_n: int) -> list[tuple[int, int]]:
    out: list[tuple[int, int]] = []
    p_quad = [Fraction(2, 1), Fraction(-2, 1), Fraction(1, 1)]
    p_lin = [Fraction(-1, 1), Fraction(1, 1)]
    for n in range(1, max_n + 1):
        poly = poly_mul(poly_pow(p_quad, 2 * n), poly_pow(p_lin, 2 * n))
        c_res = poly[3 * n]
        require(c_res.denominator == 1, "non-integer residue")
        a_n = int(c_res)
        require(a_n != 0, f"S1-D zero A_n at n={n}")
        b_sum = Fraction(0, 1)
        for m_deg, cm in enumerate(poly):
            if cm == 0 or m_deg == 3 * n:
                continue
            k = m_deg - 3 * n
            if k > 0:
                re, im = 1, 0
                for _ in range(k):
                    re, im = re - im, re + im
                b_sum += cm * Fraction(im, k)
            else:
                mk = -k
                re, im = 1, 0
                for _ in range(mk):
                    re, im = re + im, -re + im
                b_sum += cm * Fraction(im, (-mk) * (2 ** mk))
        ratio = -b_sum / Fraction(a_n, 1)
        out.append((ratio.numerator, ratio.denominator))
    return out


def nat_log_16(x: int) -> int:
    if x == 0:
        return 0
    lg = 0
    cur = 16
    while cur <= x:
        lg += 1
        cur *= 16
    return lg


def strip_prime(x: int, p: int) -> int:
    require(x > 0, "strip_prime expects positive integer")
    while x % p == 0:
        x //= p
    return x


def ceil_pow3_ge(target: int) -> int:
    p = 1
    while p < target:
        p *= 3
    return p


def main() -> None:
    pi_lo, pi_hi = certified_pi_interval(920)
    tau_lo, tau_hi = certified_tau_tm_interval(920)
    theta_lo, theta_hi = pi_lo / 4, pi_hi / 4
    require(0 < theta_hi - theta_lo < Fraction(1, 16 ** 920), "theta enclosure too wide")

    # Verify BBP A(n) has strictly odd reduced denominator on 0 <= n <= 260
    for n in range(261):
        an = bbp_coeff_rat(n)
        even_comb = -Fraction(2, 8 * n + 4) - Fraction(1, 8 * n + 6)
        require(even_comb == -Fraction(3 * n + 2, (2 * n + 1) * (4 * n + 3)), "even-term cancellation id")
        require(an.denominator % 2 == 1, f"A({n}) had even denominator")

    s1b = compute_s1b_approximants(20)
    s1c = compute_s1c_approximants(18)
    s1d = compute_s1d_approximants(24)

    require(s1d[0] == (11, 14), f"unexpected s1d[0]={s1d[0]}")
    require(s1d[1] == (2851, 3630), f"unexpected s1d[1]={s1d[1]}")

    for name, seq in [("S1-B", s1b), ("S1-C", s1c), ("S1-D", s1d)]:
        u_last, q_last = seq[-1]
        err_hi = max(abs(Fraction(u_last, q_last) - theta_lo), abs(Fraction(u_last, q_last) - theta_hi))
        require(err_hi < Fraction(1, 10 ** 12), f"{name} did not converge to pi/4: {err_hi}")

    # Part A: m-way gcds, 2x2 minor gcds G_n^(m), and Homogeneous-Kernel Slab checks
    s1d_five_div_2_24 = all(q % 5 == 0 for _, q in s1d[1:])
    require(s1d_five_div_2_24, "expected 5 | q_n for 2 <= n <= 24 in S1-D")

    gcd_summary: dict[str, dict[int, list[int]]] = {}
    quotient_step_m3_first4: dict[str, list[int]] = {}
    for name, seq in [("S1-B", s1b), ("S1-C", s1c), ("S1-D", s1d)]:
        gcd_summary[name] = {}
        for m in (2, 3, 4, 5):
            gs = []
            qsteps = []
            for start in range(len(seq) - m + 1):
                g_val = 0
                for j in range(m):
                    g_val = math.gcd(g_val, seq[start + j][1])
                gs.append(g_val)
                big_g = 0
                for i in range(m):
                    for j in range(i + 1, m):
                        minor = abs(seq[start + i][1] * seq[start + j][0] - seq[start + j][1] * seq[start + i][0])
                        big_g = math.gcd(big_g, minor)
                require(big_g > 0 and big_g % g_val == 0, "minor gcd not divisible by g")
                if m == 3 and start < 4:
                    qsteps.append((big_g // g_val).bit_length())
            gcd_summary[name][m] = gs
            if m == 3:
                quotient_step_m3_first4[name] = qsteps

    require(any(g == 1 for g in gcd_summary["S1-B"][2]), "expected coprime pair in S1-B")
    require(any(g == 1 for g in gcd_summary["S1-B"][3]), "expected coprime triple in S1-B")
    require(any(g == 1 for g in gcd_summary["S1-C"][3]), "expected coprime triple in S1-C")
    require(all(g % 5 == 0 for g in gcd_summary["S1-D"][5][1:]), "expected 5 | g_n^(5) on 2..24 in S1-D")

    slab_checks = 0
    inhom_checks = 0
    s1d_p11_solvable = 0
    joint_ker_m3_checks = 0
    for name, seq in [("S1-B", s1b), ("S1-C", s1c), ("S1-D", s1d)]:
        for m in (2, 3, 4, 5):
            for start in range(min(10, len(seq) - m + 1)):
                us = [seq[start + j][0] for j in range(m)]
                qs = [seq[start + j][1] for j in range(m)]
                elos = [q * theta_lo - u for u, q in zip(us, qs)]
                ehis = [q * theta_hi - u for u, q in zip(us, qs)]
                eabs_lo = [min(abs(a), abs(b)) for a, b in zip(elos, ehis)]
                eabs_hi = [max(abs(a), abs(b)) for a, b in zip(elos, ehis)]
                for a, b in zip(elos, ehis):
                    require((a > 0 and b > 0) or (a < 0 and b < 0), "enclosure straddles 0")

                # At m = 3, also verify cross-product v_cross = q x u lies in joint kernel ker(q) cap ker(u)!
                if m == 3:
                    vc = [
                        qs[1] * us[2] - qs[2] * us[1],
                        qs[2] * us[0] - qs[0] * us[2],
                        qs[0] * us[1] - qs[1] * us[0],
                    ]
                    require(any(x != 0 for x in vc), "zero cross product")
                    require(sum(x * q for x, q in zip(vc, qs)) == 0, "vc not in ker(q)")
                    require(sum(x * u for x, u in zip(vc, us)) == 0, "vc not in ker(u)")
                    joint_ker_m3_checks += 1

                for k in range(1, m):
                    g0k = math.gcd(qs[0], qs[k])
                    v = [0] * m
                    v[0] = qs[k] // g0k
                    v[k] = -(qs[0] // g0k)
                    require(sum(vj * qj for vj, qj in zip(v, qs)) == 0, "not in kernel")
                    int_slab = -sum(vj * uj for vj, uj in zip(v, us))
                    sum_lo = sum(vj * (elo if vj >= 0 else ehi) for vj, elo, ehi in zip(v, elos, ehis))
                    sum_hi = sum(vj * (ehi if vj >= 0 else elo) for vj, elo, ehi in zip(v, elos, ehis))
                    require(sum_lo <= int_slab <= sum_hi, "slab identity failed")
                    require(int_slab != 0, "pair collapsed")
                    l1_lo = sum(abs(vj) * e_lo for vj, e_lo in zip(v, eabs_lo))
                    l1_hi = sum(abs(vj) * e_hi for vj, e_hi in zip(v, eabs_hi))
                    require(abs(int_slab) >= 1 and l1_hi >= abs(int_slab), "kernel vector L_e < 1")
                    require(l1_lo > abs(int_slab) - Fraction(1, 10 ** 150), "l1 enclosure too loose")
                    slab_checks += 1

                g_m, bez_c = multi_bezout(qs)
                targets = [g_m]
                for t in (4, 8, 12):
                    for p in (3, 5, 11):
                        val_M = (16 ** t) - p
                        if val_M % g_m == 0:
                            targets.append(val_M)
                            if name == "S1-D" and p == 11 and start >= 1:
                                s1d_p11_solvable += 1
                for val_M in targets:
                    mult = val_M // g_m
                    c_vec = [bc * mult for bc in bez_c]
                    for k in range(m - 1, 0, -1):
                        g0k = math.gcd(qs[0], qs[k])
                        step0 = qs[k] // g0k
                        stepk = -(qs[0] // g0k)
                        num_r = -2 * c_vec[k] + stepk
                        r_shift = num_r // (2 * stepk)
                        c_vec[0] += r_shift * step0
                        c_vec[k] += r_shift * stepk
                    require(sum(cj * qj for cj, qj in zip(c_vec, qs)) == val_M, "inhom eq broken")
                    lhs_lo = sum(abs(cj) * e_lo for cj, e_lo in zip(c_vec, eabs_lo))
                    lhs_hi = sum(abs(cj) * e_hi for cj, e_hi in zip(c_vec, eabs_hi))
                    m_lo = val_M * theta_lo
                    m_hi = val_M * theta_hi
                    require((m_lo.numerator // m_lo.denominator) == (m_hi.numerator // m_hi.denominator),
                            "M*theta straddles integer")
                    cn_lo = min(rat_circle_norm(m_lo), rat_circle_norm(m_hi))
                    require(lhs_hi >= cn_lo and lhs_lo > cn_lo - Fraction(1, 10 ** 150),
                            f"violated slab lower bound: [{lhs_lo}, {lhs_hi}] vs {cn_lo}")
                    inhom_checks += 1

    require(slab_checks == 300 and inhom_checks == 316 and s1d_p11_solvable == 22 and joint_ker_m3_checks == 30,
            "unexpected Part A counts")

    # Part B: Mathematical replica of Lean K=1 15 * dipoleForcingRat(1, b_TM, n) across 0 <= n <= 11791
    m0_k1 = 144 * (3 ** 4)
    require(m0_k1 == 11664, "unexpected m0_k1")
    max_lean_n = 11791  # 11,792 forcing entries 0..11791; 11,791 prefix steps 0..11790

    def dipole_span_k1(m: int) -> int:
        return nat_log_16(m ** 3) + 3

    scan_hi = max_lean_n + 40  # 11831
    # Certify completeness: m - dipole_span_k1(m) is nondecreasing on [m0_k1, scan_hi + 1]
    # and at scan_hi + 1 = 11832 strictly exceeds max_lean_n = 11791!
    prev_start = m0_k1 - dipole_span_k1(m0_k1)
    starts_at: dict[int, list[int]] = {}
    for m in range(m0_k1, scan_hi + 1):
        cur_start = m - dipole_span_k1(m)
        require(cur_start >= prev_start, "m - span not nondecreasing")
        prev_start = cur_start
        if 0 <= cur_start <= max_lean_n:
            starts_at.setdefault(cur_start, []).append(m)
    first_omitted_start = (scan_hi + 1) - dipole_span_k1(scan_hi + 1)
    require(first_omitted_start >= prev_start and first_omitted_start > max_lean_n,
            f"incomplete start scan: {first_omitted_start} <= {max_lean_n}")

    def dipole_base_t(n: int) -> Fraction:
        return Fraction(1, (8 * n + 1) * (8 * n + 5))

    def dipole_base_f(n: int) -> Fraction:
        return 16 * dipole_base_t(n) - dipole_base_t(n + 1)

    def m_star_k1(n: int) -> Fraction:
        pert = Fraction(0, 1)
        for m in starts_at.get(n, ()):
            if thue_morse_bit(m - m0_k1) == 1:
                pert += Fraction(1, (16 ** dipole_span_k1(m)) + 1)
        if n >= m0_k1 and thue_morse_bit(n - m0_k1) == 1:
            pert += Fraction(1, (16 ** dipole_span_k1(n)) + 1)
        return 15 * (dipole_base_f(n) + pert)

    m_vals = [m_star_k1(n) for n in range(max_lean_n + 1)]
    require(len(m_vals) == 11792, "unexpected m_vals length")
    for n, mv in enumerate(m_vals):
        require(mv > 0, f"m_star_k1 non-positive at {n}")
        require(mv.denominator % 2 == 1, f"m_star_k1 even den at {n}")

    s_cur = Fraction(0, 1)
    k1_gap_hits = 0
    k1_wall_hits = 0
    k1_even_ge = 0
    k1_odd_ge = 0
    k1_den_bits_11790 = 0
    for n in range(max_lean_n):
        if n == 0:
            s_cur = m_vals[0]
        else:
            s_cur = 16 * s_cur + m_vals[n]
        require(s_cur.denominator % 2 == 1, f"s_cur even den at {n}")
        if 11663 <= n <= 11790:
            dv = rat_circle_norm(17 * s_cur + m_vals[n + 1])
            require(dv != Fraction(15, 256) and dv != Fraction(1, 16) and dv != Fraction(271, 4096),
                    "boundary equality on m_star_k1")
            if Fraction(15, 256) <= dv <= Fraction(1, 16):
                k1_gap_hits += 1
            if dv >= Fraction(271, 4096):
                k1_wall_hits += 1
            if dv >= Fraction(15, 256):
                if n % 2 == 0:
                    k1_even_ge += 1
                else:
                    k1_odd_ge += 1
            if n == 11790:
                q_comb = (17 * s_cur + m_vals[n + 1]).denominator
                require(q_comb % 2 == 1, "combined k1 den even")
                k1_den_bits_11790 = q_comb.bit_length()

    require(k1_gap_hits == 0 and k1_wall_hits == 0, "K=1 15x dipole hit supercritical region")
    require(k1_even_ge == 43 and k1_odd_ge == 0, f"unexpected K=1 parity split: {k1_even_ge}, {k1_odd_ge}")
    k1_millibits_11790 = (1000 * k1_den_bits_11790) // 11790
    require(k1_den_bits_11790 == 111 and k1_millibits_11790 == 9, "unexpected K=1 dipole den bits")

    # Part C: Astra 01a2b213's Z[1/3] Prime-Valuation-Preserving Smooth Perturbation Countermodel
    L_av = 16
    p16_L = 16 ** L_av
    fl_lo = (p16_L * pi_lo).numerator // (p16_L * pi_lo).denominator
    fl_hi = (p16_L * pi_hi).numerator // (p16_L * pi_hi).denominator
    require(fl_lo == fl_hi, "16^16 * pi straddled integer")
    x_av_lo = Fraction(fl_lo, p16_L) + Fraction(tau_lo, p16_L)
    x_av_hi = Fraction(fl_lo, p16_L) + Fraction(tau_hi, p16_L)
    delta_lo = x_av_lo - pi_hi
    delta_hi = x_av_hi - pi_lo

    c_scale = 3 ** 32
    max_c_n = 880
    r_three = [Fraction(0, 1)] * (max_c_n + 1)
    for n in range(1, max_c_n + 1):
        b_n = ceil_pow3_ge(c_scale * ((n + 1) ** 5))
        # Certified nearest integer round(b_n * 16^n * delta): floor(2 * val + 1) // 2
        val_lo = 2 * b_n * (16 ** n) * delta_lo + 1
        val_hi = 2 * b_n * (16 ** n) * delta_hi + 1
        k_lo = (val_lo.numerator // val_lo.denominator) // 2
        k_hi = (val_hi.numerator // val_hi.denominator) // 2
        require(k_lo == k_hi, f"Z[1/3] rounding straddled half-integer at n={n}")
        r_three[n] = Fraction(k_lo, b_n)

    m_three = [Fraction(0, 1)] * (max_c_n + 1)
    m_three[0] = bbp_coeff_rat(0)
    for n in range(1, max_c_n + 1):
        m_three[n] = bbp_coeff_rat(n) + r_three[n] - 16 * r_three[n - 1]

    # Verify M_3(0) == A(0), Odd(den(M_3(n))), and K = 2 strict alternating differences across 0 <= n <= 878
    require(m_three[0] == Fraction(47, 15), "M_3(0) != 47/15")
    for n in range(max_c_n - 1):
        require(m_three[n] > 0, f"M_3({n}) <= 0")
        require(m_three[n].denominator % 2 == 1, f"M_3({n}) even den")
        d1 = m_three[n] - m_three[n + 1]
        d2 = m_three[n] - 2 * m_three[n + 1] + m_three[n + 2]
        require(d1 > 0 and d2 > 0, f"M_3 failed K=2 monotonicity at n={n}")

    # Verify prime-by-prime reduced-denominator equality outside p = 3 across 0 <= s <= 879,
    # plus supercritical avoidance across all 128 post-tail-decay steps 750 <= s <= 877!
    s_a_cur = bbp_coeff_rat(0)
    s_3_cur = m_three[0]
    z3_gap_hits = 0
    z3_wall_hits = 0
    z3_even_ge = 0
    z3_odd_ge = 0
    for s in range(max_c_n):
        if s > 0:
            s_a_cur = 16 * s_a_cur + bbp_coeff_rat(s)
            s_3_cur = 16 * s_3_cur + m_three[s]
        require(s_3_cur == s_a_cur + r_three[s], f"S_s^(M_3) != S_s^(A) + R_s at s={s}")
        require(s_3_cur.denominator % 2 == 1, f"S_s^(M_3) even den at s={s}")
        require(strip_prime(m_three[s].denominator, 3) == strip_prime(bbp_coeff_rat(s).denominator, 3),
                f"coeff non-3 den mismatch at s={s}")
        require(strip_prime(s_3_cur.denominator, 3) == strip_prime(s_a_cur.denominator, 3),
                f"prefix non-3 den mismatch at s={s}")
        comb_a = 17 * s_a_cur + bbp_coeff_rat(s + 1)
        comb_3 = 17 * s_3_cur + m_three[s + 1]
        require(strip_prime(comb_3.denominator, 3) == strip_prime(comb_a.denominator, 3),
                f"mixed non-3 den mismatch at s={s}")
        if s == 750:
            tail_s_hi = (16 ** s) * pi_hi - s_a_cur
            tail_sp1_hi = (16 ** (s + 1)) * pi_hi - (16 * s_a_cur + bbp_coeff_rat(s + 1))
            b_s = ceil_pow3_ge(c_scale * ((s + 1) ** 5))
            b_sp1 = ceil_pow3_ge(c_scale * ((s + 2) ** 5))
            require(
                tail_s_hi + tail_sp1_hi + Fraction(1, b_s) + Fraction(1, b_sp1)
                < Fraction(271, 4096) - Fraction(17, 16) * tau_hi,
                "s=750 tail + grid error exceeded supercritical margin",
            )
        if 750 <= s <= 877:
            dv3 = rat_circle_norm(comb_3)
            require(dv3 != Fraction(15, 256) and dv3 != Fraction(1, 16) and dv3 != Fraction(271, 4096),
                    "boundary equality on M_3")
            if Fraction(15, 256) <= dv3 <= Fraction(1, 16):
                z3_gap_hits += 1
            if dv3 >= Fraction(271, 4096):
                z3_wall_hits += 1
            if dv3 >= Fraction(15, 256):
                if s % 2 == 0:
                    z3_even_ge += 1
                else:
                    z3_odd_ge += 1

    require(z3_gap_hits == 0 and z3_wall_hits == 0, "Z[1/3] smooth countermodel hit supercritical region")
    require(z3_even_ge == 0 and z3_odd_ge == 42, f"unexpected Z[1/3] parity counts: {z3_even_ge}, {z3_odd_ge}")
    z3_non3_millibits_879 = (1000 * strip_prime((17 * s_3_cur + m_three[880]).denominator, 3).bit_length()) // 879
    require(z3_non3_millibits_879 == 8610, f"unexpected Z[1/3] non-3 millibits at s=879: {z3_non3_millibits_879}")

    # Also record actual BBP non-2 odd-denominator millibits on {32, 64, 128, 256}
    s_bbp = bbp_coeff_rat(0)
    bbp_bits_per_step = []
    for n in range(1, 258):
        if n - 1 in (32, 64, 128, 256):
            s_idx = n - 1
            q_b = strip_prime((17 * s_bbp + bbp_coeff_rat(n)).denominator, 2)
            bbp_bits_per_step.append((s_idx, (1000 * q_b.bit_length()) // s_idx))
        s_bbp = 16 * s_bbp + bbp_coeff_rat(n)
    require(bbp_bits_per_step == [(32, 8593), (64, 8671), (128, 8765), (256, 8550)], "BBP bits unexpected")

    print("CYCLE12_AUDIT_PROBE_V3_STATUS=PASS")
    print(f"BBP_COEFF_DEN_ALL_ODD_0_260=True")
    print(f"S1D_FIVE_DIV_2_24={s1d_five_div_2_24}")
    print(f"S1B_GCD_M2_FIRST6={gcd_summary['S1-B'][2][:6]} S1B_GCD_M3_ONE_COUNT={sum(1 for g in gcd_summary['S1-B'][3] if g == 1)}/{len(gcd_summary['S1-B'][3])} QSTEP_M3_BITS_FIRST4={quotient_step_m3_first4['S1-B']}")
    print(f"S1C_GCD_M2_FIRST6={gcd_summary['S1-C'][2][:6]} S1C_GCD_M3_ONE_COUNT={sum(1 for g in gcd_summary['S1-C'][3] if g == 1)}/{len(gcd_summary['S1-C'][3])} QSTEP_M3_BITS_FIRST4={quotient_step_m3_first4['S1-C']}")
    print(f"S1D_GCD_M3_FIRST6={gcd_summary['S1-D'][3][:6]} S1D_GCD_M5_FIRST6={gcd_summary['S1-D'][5][:6]} QSTEP_M3_BITS_FIRST4={quotient_step_m3_first4['S1-D']}")
    print(f"PART_A_CHECKS=slab_pairs:{slab_checks},joint_ker_m3:{joint_ker_m3_checks},inhom:{inhom_checks},s1d_p11_solvable:{s1d_p11_solvable}")
    print(f"PART_B_K1_15X_DIPOLE_11663_11790=even_ge:{k1_even_ge},odd_ge:{k1_odd_ge},gap:{k1_gap_hits},wall:{k1_wall_hits},odd_den_bits_11790:{k1_den_bits_11790},millibits:{k1_millibits_11790}")
    print(f"PART_C_Z13_SMOOTH_750_877=even_ge:{z3_even_ge},odd_ge:{z3_odd_ge},gap:{z3_gap_hits},wall:{z3_wall_hits},exact_non3_den_match_0_879:True,non3_millibits_879:{z3_non3_millibits_879}")
    print(f"ODD_DEN_MILLIBITS_SAMPLE_BBP={bbp_bits_per_step}")


if __name__ == "__main__":
    main()
```

```text
CYCLE12_AUDIT_PROBE_V3_STATUS=PASS
BBP_COEFF_DEN_ALL_ODD_0_260=True
S1D_FIVE_DIV_2_24=True
S1B_GCD_M2_FIRST6=[1, 1, 5, 35, 315, 3465] S1B_GCD_M3_ONE_COUNT=2/18 QSTEP_M3_BITS_FIRST4=[1, 1, 1, 7]
S1C_GCD_M2_FIRST6=[3, 3, 11, 77, 14549535, 47805615] S1C_GCD_M3_ONE_COUNT=1/16 QSTEP_M3_BITS_FIRST4=[1, 5, 5, 11]
S1D_GCD_M3_FIRST6=[1, 5, 5, 495, 195, 23205] S1D_GCD_M5_FIRST6=[1, 5, 5, 15, 15, 1785] QSTEP_M3_BITS_FIRST4=[1, 5, 1, 5]
PART_A_CHECKS=slab_pairs:300,joint_ker_m3:30,inhom:316,s1d_p11_solvable:22
PART_B_K1_15X_DIPOLE_11663_11790=even_ge:43,odd_ge:0,gap:0,wall:0,odd_den_bits_11790:111,millibits:9
PART_C_Z13_SMOOTH_750_877=even_ge:0,odd_ge:42,gap:0,wall:0,exact_non3_den_match_0_879:True,non3_millibits_879:8610
ODD_DEN_MILLIBITS_SAMPLE_BBP=[(32, 8593), (64, 8671), (128, 8765), (256, 8550)]
```


---

## 9. Research Cycle 13 all-order Hausdorff dichotomy, Pade scale barrier, and terminating C_256 Cantor proximity solver (2026-12-26 UTC)

Executing the pre-committed Cycle 13 `K = 2` (`~80% Core / ~20% #2 Scout`) `Gate 0`–`Gate 1` portfolio (`0` Lean files modified; timed research wall-clock split `32.04` min Core [`77.1%`] vs. `9.54` min `#2` Scout [`22.9%`] across `41.58` min from `12:35:37Z` to `13:17:12Z`), Carbon first derived the shifted-Jacobi all-order completely monotone critical avoider $M_{\mathrm{CM}}(n)$, the BBP accelerated-shadow divergence diagnostic, and the terminating exact branch-and-bound $d_{C_{256}}(Q)$ solver, freezing the pre-consultation probe `/tmp/pi-m4-cycle13-probes-20261226/cycle13_probe_v1.py` (`31,638` bytes, SHA-256 `6cca5774a73e18c065c0dd69d37bcff902628c2b592a16eaf601aefe8302e37c`, receipt `receipt_v1.txt` `1,590` bytes, SHA-256 `5a559657737666622f8ad7080f0d852e18701636115c367d83650788c7f98fc4`) and provisional assessment (`scratch/cycle13_carbon_provisional.md`, `8,061` bytes, SHA-256 `f12ce7bd584b17f3a087abfeccc117c153be5d35a5a462f0f54421efaf9597e7`). Carbon then consulted an unprimed read-only `gpt-6.3-astra` exploration helper (`01a2b272-8fd5-71a0-a085-7a9c68ba8b0a`, `/tmp/pi-m4-cycle13-astra-explore-20261226/prompt.md` `11,498` bytes, SHA-256 `8762aeee322a45c5f9c7c8217c7f4b0c0aca2cea43fd2773fec2e5825a9c9399`; `response.md` `14,391` bytes, SHA-256 `19decfda9b8a7b88b074c4960fb27dbb387b6c74a6ba9bd561b5501a8b8d485e`, `0` tool calls) with Carbon's construction, empirical numbers, and provisional ranking withheld, audited every returned proof step on paper, and verified and froze `/tmp/pi-m4-cycle13-probes-20261226/cycle13_probe_v5.py` (`46,732` bytes, SHA-256 `3afcac6ad959fd7c5fa4ccddc3e8ddaa449462f9f786de265040d2eb4b8d4f22`, receipt `receipt_v5.txt` `2,576` bytes, SHA-256 `33469c1993ef978463d4560f158b21d34f4fe516c612614ba2a4a108d4b5406a`; superseding initial-review `v2` `cycle13_probe_v2.py` [`58d9110d...`, receipt `fbe39704...`], Recheck 1 `v3` `cycle13_probe_v3.py` [`ef759c9e...`, receipt `bba40a0e...`], and Recheck 2 `v4` `cycle13_probe_v4.py` [`66d7acb1...`, receipt `cfffd809...`], `D18`). **No Lean files were modified in Cycle 13, and universal visitation `V`, `H(Real.pi)`, cofinal supercritical BBP exceedance, M4, and `PiHexadecimalDisjunctivity` all remain open.**

### 9.1 Core (`~80%`, `Gate 0`–`Gate 1`): All-order Hausdorff denominator-degree dichotomy and Coordinate `(i)` linear-elimination scale barriers at `z = 1 / 16`

1. **Unrestricted (no polynomial denominator bound) regime — explicit shifted-Jacobi all-order Hausdorff completely monotone irrational-sum critical avoider $M_{\mathrm{CM}}(n)$ (`cycle13_probe_v5.py` Part A; `D9`, `Q2`):**
   *(Terminology note, `Q2`: Here "unbounded-degree / unrestricted denominator regime" means the hypothesis class in which no polynomial upper bound $\operatorname{den}(M(n)) \le C(n + 1)^D$ is imposed on reduced coefficient denominators; while the unreduced rising-factorial denominator of $\sum_{k=1}^n c_k J_k(n)$ below has growing degree $n + 3$, no separate proof is claimed here that reduced denominators of $M_{\mathrm{CM}}(n)$ violate every polynomial bound.)*
   Substituting $t = x^8 \in (0, 1)$ ($dx = \frac{1}{8} t^{-7/8}\,dt$) into $A(n) = \int_0^1 x^{8n}(4 - 2x^3 - x^4 - x^5)\,dx$ gives $A(n) = \int_0^1 t^n W_A(t)\,dt$ with Hausdorff density $W_A(t) := \frac{1}{8} t^{-7/8}(4 - 2 t^{3/8} - t^{1/2} - t^{5/8})$. Using $4 - 2x^3 - x^4 - x^5 \ge \frac{1}{8}(1 - x^8)$ on $[0, 1]$ (§8.2(3)) and $1 - t > (1 - t)^2$ on $(0, 1)$, we have
   $$W_A(t) \ge \frac{1}{64} t^{-7/8}(1 - t) > \frac{1}{64} t^{-7/8}(1 - t)^2 \qquad (\forall t \in (0, 1)).$$
   For each integer $k \ge 1$, define the shifted-Jacobi Rodrigues basis density on $t \in (0, 1)$:
   $$g_k(t) := t^{k - 7/8}(1 - t)^{k + 2}, \qquad \Phi_k(t) := \frac{(-1)^k}{8^{k + 3}\,k!\,(k + 2)!}\frac{d^k}{dt^k}\bigl[g_k(t)\bigr].$$
   - *Pointwise $L^1$ control and exact rational moments:* Expanding $\frac{d^k}{dt^k}[g_k(t)]$ by Leibniz's rule, for each $0 \le j \le k$ we have $0 < \prod_{i=0}^{j-1}(k - \frac{7}{8} - i) \le \frac{k!}{(k - j)!}$ and $\bigl\lvert\frac{d^{k-j}}{dt^{k-j}}(1 - t)^{k+2}\bigr\rvert = \frac{(k+2)!}{(j+2)!}(1 - t)^{j+2}$. Since $(k - j)!\,(j + 2)! \ge 2$ for every $0 \le j \le k$,
     $$\bigl\lvert \Phi_k(t) \bigr\rvert \le \frac{1}{8^{k + 3}} t^{-7/8}(1 - t)^2 \sum_{j=0}^k \binom{k}{j} \frac{t^{k - j}(1 - t)^j}{(k - j)!\,(j + 2)!} \le \frac{1}{2 \cdot 8^{k + 3}} t^{-7/8}(1 - t)^2 \qquad (\forall k \ge 1,\; \forall t \in (0, 1)).$$
     For $0 \le r \le k - 1$, $\frac{d^r}{dt^r}[g_k(t)]$ vanishes at $t \to 0^+$ (lowest exponent $k - r - 7/8 \ge 1/8 > 0$) and at $t \to 1^-$ (lowest exponent $k + 2 - r \ge 3 > 0$). Hence $k$-fold integration by parts in $J_k(n) := \int_0^1 t^n \Phi_k(t)\,dt$ produces zero boundary terms, yielding $J_k(n) = 0$ for all $0 \le n < k$ and, for $n \ge k$ (integrating $\int_0^1 t^{n - 7/8}(1 - t)^{k + 2}\,dt = \frac{8^{k + 3}(k + 2)!}{\prod_{j=0}^{k+2}(8n + 8j + 1)}$ by parts $k + 2$ times),
     $$J_k(n) = \frac{\binom{n}{k}}{\prod_{j = 0}^{k + 2}(8n + 8j + 1)} > 0 \qquad (n \ge k),$$
     with strictly odd denominator factors $8n + 8j + 1 \equiv 1 \pmod 8$ and $0 < J_k(n) \le \frac{n^k / k!}{8^{k+3} n^{k+3}} = \frac{1}{8^{k+3} k!\,n^3}$ for all $n \ge k \ge 1$.
   - *Cauchy–Schwarz ratio bound on $\gamma_k := \sum_{n = k}^{\infty} J_k(n) 16^{-n}$:* By Tonelli's theorem and $k$-fold integration by parts against $\frac{d^k}{dt^k}\bigl(\frac{16}{16 - t}\bigr) = \frac{16\,k!}{(16 - t)^{k + 1}}$,
     $$\gamma_k = \int_0^1 \frac{16\,\Phi_k(t)}{16 - t}\,dt = \frac{16}{8^{k + 3}\,(k + 2)!} I_k, \qquad I_k := \int_0^1 w_0(t)\,h(t)^k\,dt > 0 \quad (k \ge 0),$$
     where $w_0(t) := \frac{t^{-7/8}(1 - t)^2}{16 - t} > 0$ ($w_0 \in L^1(0, 1)$) and $h(t) := \frac{t(1 - t)}{16 - t} \in (0, \frac{1}{60}]$ on $(0, 1)$. By Cauchy–Schwarz, $I_k^2 \le I_{k - 1} I_{k + 1}$ for all $k \ge 1$, so $I_k / I_{k + 1}$ is non-increasing for $k \ge 1$; in particular, for all $k \ge 1$,
     $$\frac{I_k}{I_{k + 1}} \le \frac{I_1}{I_2} = \frac{\gamma_1}{32 \gamma_2} \in (108, 109) \implies 480(k + 3) \le \frac{\gamma_k}{\gamma_{k + 1}} = 8(k + 3)\frac{I_k}{I_{k + 1}} < 872(k + 3),$$
     where $\gamma_1 / (32 \gamma_2) \in (108, 109)$ is certified directly by rational enclosures in `cycle13_probe_v5.py`.
   - *Greedy $\mathbb{Z}[1/3]$ steering to an irrational critical avoider:* At $L = 8$, $X := \frac{\lfloor 16^8 \pi \rfloor + \tau_{\mathrm{TM}}}{16^8} \notin \mathbb{Q}$ satisfies $\delta_0 := X - \pi < 0$ ($X \neq \pi$ certified directly via `rem_hi < 0`) and $\lvert\delta_0\rvert < 16^{-8} < \gamma_1$ ($\gamma_1 > \frac{1}{2 \cdot 10^6} > 16^{-6}$). Setting $B_k := 3^{\lceil \log_3(872(k + 3)) \rceil} \ge 872(k + 3) > \gamma_k / \gamma_{k + 1}$ ($k \ge 1$) and inductively choosing $c_k = m_k / B_k \in \mathbb{Z}[1/3]$ ($m_k = \lfloor B_k \delta_{k - 1} / \gamma_k + 1/2 \rfloor$) and $\delta_k := \delta_{k - 1} - c_k \gamma_k$ maintains $\lvert\delta_k\rvert \le \frac{\gamma_k}{2 B_k} < \frac{1}{2}\gamma_{k + 1} \to 0$ and $\lvert c_k\rvert \le \frac{\lvert\delta_{k-1}\rvert}{\gamma_k} + \frac{1}{2 B_k} \le 1 + \frac{1}{6} = \frac{7}{6} < 2$ for every $k \ge 1$. Defining
     $$M_{\mathrm{CM}}(n) := A(n) + \sum_{k = 1}^n c_k J_k(n) \qquad (n \ge 0),$$
     we have: (i) $M_{\mathrm{CM}}(0) = A(0) = 47 / 15$ and $\lvert M_{\mathrm{CM}}(n) - A(n)\rvert \le \frac{7/6}{512 n^3}\sum_{k \ge 1} \frac{1}{8^k k!} \le \frac{7/6}{512 n^3}\cdot \frac{1}{7} = \frac{1}{3072 n^3}$, preserving BBP's exact leading asymptotic $M_{\mathrm{CM}}(n) = \frac{15}{64 n^2} + O(n^{-3})$; (ii) $\sum_{k=1}^{\infty} \lvert c_k\rvert\,\lvert\Phi_k(t)\rvert \le \frac{2}{2 \cdot 512}\sum_{k \ge 1} 8^{-k} t^{-7/8}(1 - t)^2 = \frac{1}{3584} t^{-7/8}(1 - t)^2$, so $W_{M_{\mathrm{CM}}}(t) := W_A(t) + \sum_{k \ge 1} c_k \Phi_k(t) \ge \frac{55}{3584} t^{-7/8}(1 - t)^2 > 0$ pointwise on $(0, 1)$, proving **strict Hausdorff complete monotonicity of all orders** $\operatorname{altDiff}(M_{\mathrm{CM}}, j, n) = \int_0^1 t^n(1 - t)^j W_{M_{\mathrm{CM}}}(t)\,dt > 0$ for all $j, n \ge 0$; (iii) strictly odd reduced denominators on every $M_{\mathrm{CM}}(n)$, $S_n^{(M_{\mathrm{CM}})}$, and $17 S_s^{(M_{\mathrm{CM}})} + M_{\mathrm{CM}}(s + 1)$; and (iv) by Fubini's theorem, $\sum_{n = 0}^{\infty} M_{\mathrm{CM}}(n) 16^{-n} = \pi + \sum_{k = 1}^{\infty} c_k \gamma_k = X \notin \mathbb{Q}$, with scaled tail difference $\bigl\lvert(16^s X - S_s^{(M_{\mathrm{CM}})}) - \operatorname{bbpTail}(s)\bigr\rvert \le \sum_{r \ge 1} \frac{16^{-r}}{3072(s + r)^3} < \frac{1}{46080(s + 1)^3}$, so by §8.2(2) $D_s^{(M_{\mathrm{CM}})} := \operatorname{ratCircleNorm}(17 S_s^{(M_{\mathrm{CM}})} + M_{\mathrm{CM}}(s + 1))$ eventually avoids $[15/256, 1/16] \cup [271/4096, 1/2]$ and locks $\ge 15/256$ to odd indices ($L = 8$ even). *(Astra `01a2b272` §1 independently confirmed existence in the unrestricted denominator regime via a non-constructive compactly supported $L^2(J, \mu_A)$ orthogonal-projection multiplier achieving $M(n) - A(n) = O(b^n)$.)*
   - *Verified exact prefix and separate enclosure widths (`cycle13_probe_v5.py` Part A; `D9`):* At fixed-point scale $16^{-4600}$, `cycle13_probe_v5.py` explicitly asserts the three exact separate enclosure widths $\pi_{\mathrm{hi}} - \pi_{\mathrm{lo}} = 4602 \cdot 16^{-4600}$ (across `4,601` rounded BBP terms plus unit tail), $\tau_{\mathrm{hi}} - \tau_{\mathrm{lo}} = 1 \cdot 16^{-4600}$, and $\max_{1 \le k \le 880}(\gamma_{k, \mathrm{hi}} - \gamma_{k, \mathrm{lo}}) = 1 \cdot 16^{-4600}$ (using `64` internal binary guard bits, scale factor `guard = 1 << 64`), uniquely certifies the first `880` infinite-series greedy coefficients $c_1, \dots, c_{880}$ (strict non-half-integer separation across all four interval corners for every $1 \le k \le 880$), and evaluates $M_{\mathrm{CM}}(0), \dots, M_{\mathrm{CM}}(880)$ with **zero series truncation** (since $J_k(n) = 0$ for $k > n$), verifying $M_{\mathrm{CM}}(0) = 47/15$, $M_{\mathrm{CM}}(n) > 0$, $\operatorname{Odd}(\operatorname{den}(M_{\mathrm{CM}}(n)))$, strict positivity of $\operatorname{altDiff}(M_{\mathrm{CM}}, j, n)$ across $0 \le j \le 10$ and $0 \le n \le 180$, certified post-tail-decay supercritical margin at $s = 750$, and across all `128` steps $750 \le s \le 877$ `even_ge = 0, odd_ge = 42, gap = 0, wall = 0` (`11,792`-bit odd coefficient denominator at $n = 880$; `16,545`-bit / `18,822` milli-bits/step odd mixed-prefix denominator at $s = 879$).

2. **Polynomially bounded moving-denominator regime — paper Hausdorff rational-function rigidity theorem (Astra `01a2b272` §1, audited on paper by Carbon; `I4`, `Q1`):**
   *(Note: item 2 is a paper theorem closing the moving-prime polynomial-denominator relaxation; it is not executed inside `cycle13_probe_v5.py`.)* Let $\nu$ be any finite signed Borel measure on $[0, 1]$ ($\lVert\nu\rVert_{\mathrm{TV}} < \infty$, covering every all-order Hausdorff completely monotone sequence $M(n) = \int_{[0, 1]} t^n\,d\mu_M(t)$ as well as signed differences) such that $M(n) := \int_{[0, 1]} t^n\,d\nu(t) \in \mathbb{Q}$ satisfies
   $$q_n := \operatorname{den}(M(n)) \le C(n + 1)^D \qquad (\forall n \ge 1)$$
   for some constants $C > 0$ and real $D \ge 0$, **with no restriction on the prime support of $q_n$**. Then there exist coprime integer polynomials $U, V \in \mathbb{Z}[x]$ ($\gcd_{\mathbb{Q}[x]}(U, V) = 1$) with $\deg V \le D$ and $V(n) \neq 0$ for all $n \in \mathbb{N}_{\ge 1}$ such that
   $$M(n) = \frac{U(n)}{V(n)} \qquad (\forall n \ge 1).$$
   - *Holomorphic interpolation and $(d, d)$-bidegree Siegel pigeonhole:* Define $F(z) := \int_{(0, 1]} t^z\,d\nu(t)$ on the right half-plane $\Omega := \{z \in \mathbb{C} : \operatorname{Re} z > 0\}$. Then $F$ is holomorphic on $\Omega$, uniformly bounded by $\lvert F(z)\rvert \le \lVert\nu\rVert_{\mathrm{TV}}$ on $\operatorname{Re} z \ge 0$, satisfies $F(n) = M(n)$ for all integers $n \ge 1$, and for every $x > 0$ and $j \ge 1$ satisfies $\lvert F^{(j)}(x)\rvert \le \lVert\nu\rVert_{\mathrm{TV}} \sup_{t \in (0, 1]} t^x \lvert\log t\rvert^j = \lVert\nu\rVert_{\mathrm{TV}} \bigl(\frac{j}{e x}\bigr)^j$ (attained at $-\log t = j / x$). Fix an integer $d \ge 1$ large enough that $(d + 1)^2 > 4\lceil(D + 1)d\rceil + 4$, and set $B := \lceil(D + 1)d\rceil \ge d$ and $K := 2B + 2 \ge 2d + 2 > d$, so $(d + 1)^2 > 2K$. Writing $M(n) = p_n / q_n$ ($\lvert p_n\rvert \le \lVert\nu\rVert_{\mathrm{TV}} q_n \le \lVert\nu\rVert_{\mathrm{TV}} C(n + 1)^D$), for any integer $N \ge K$ consider coefficient vectors $c = (c_{a, b})_{0 \le a, b \le d} \in \{0, 1, \dots, \lfloor N^B \rfloor\}^{(d + 1)^2}$ and the $K$ integer linear forms $L_n(c) := \sum_{a=0}^d \sum_{b=0}^d c_{a, b}\,n^a p_n^b q_n^{d - b} = q_n^d P_c(n, M(n)) \in \mathbb{Z}$ ($N \le n < N + K$). Since $\lvert L_n(c)\rvert \le O_{d, D, C, \nu}(N^{B + d + D d}) \le O_{d, D, C, \nu}(N^{2B})$, the number of distinct image vectors in $\mathbb{Z}^K$ is $O_{d, D, C, \nu}(N^{2 B K})$, whereas the number of coefficient vectors exceeds $N^{B(d + 1)^2}$ with $B(d + 1)^2 > 2 B K$. Choosing $N \ge K$ sufficiently large and taking the difference $c = c' - c''$ of two colliding vectors, Dirichlet's pigeonhole principle yields a nonzero polynomial $P(X, Y) = \sum_{a, b = 0}^d c_{a, b} X^a Y^b \in \mathbb{Z}[X, Y] \setminus \{0\}$ with $\lvert c_{a, b}\rvert \le N^B$ and $P(n, F(n)) = 0$ for all $N \le n < N + K$. Because $K > d$, no nonzero univariate polynomial in $\mathbb{Z}[X]$ of degree $\le d$ can vanish at all $K$ nodes $N \le n < N + K$, so $\deg_Y P \ge 1$.
   - *Inductive Newton zero propagation and Blaschke half-plane uniqueness (`Q1`):* Let $G(x) := P(x, F(x))$ for $x > 0$. By generalized Leibniz expansion of $\frac{d^m}{dx^m}(F(x)^b)$, each derivative $\frac{d^{K - r}}{dx^{K - r}}(F(x)^b)$ is $O_{d, K, \nu}(x^{-(K - r)})$, so $\frac{d^K}{dx^K}(x^a F(x)^b) = O_{d, K, \nu}(x^{a - K}) = O_{d, K, \nu}(x^{d - K})$ for $x \ge 1$, giving $\lvert G^{(K)}(x)\rvert \le C_1 N^B x^{d - K}$ ($x \ge 1$) for a constant $C_1$ independent of $N$. Whenever $G$ vanishes at $K$ consecutive integers $\{n - K, \dots, n - 1\}$ with $n \ge N + K$ (so $n - K \ge N \ge K$ and every $\xi \in (n - K, n)$ satisfies $\xi > n / 2$), Rolle's interpolation error formula gives $G(n) = \frac{G^{(K)}(\xi)}{K!} \prod_{j=1}^K j = G^{(K)}(\xi)$ for some $\xi \in (n - K, n)$, whence $\lvert G(n)\rvert \le C_1 2^{K - d} N^B n^{d - K}$. Since $q_n^d G(n) \in \mathbb{Z}$ and $q_n^d \le C^d(n + 1)^{D d}$, for $n > N$ we obtain
     $$\bigl\lvert q_n^d G(n) \bigr\rvert \le C_2 N^B n^{(D + 1)d - K} \le C_2 N^B n^{B - (2B + 2)} = C_2 N^B n^{-B - 2} < C_2 N^{-2}$$
     with $C_2$ independent of $N$ and $n$. Taking $N \ge K$ with $C_2 N^{-2} < 1$ forces the integer $q_n^d G(n)$ to vanish inductively for **every** integer $n \ge N$. The holomorphic function $H(z) := P(z, F(z)) / (z + 1)^d$ is uniformly bounded on $\Omega$ and vanishes at every integer $z = n \ge N$; mapping $\Omega$ conformally to the unit disk $\mathbb{D}$ via $w = \frac{z - 1}{z + 1}$ sends $z = n$ to $w_n = \frac{n - 1}{n + 1}$ with $\sum_{n \ge N}(1 - \lvert w_n\rvert) = \sum_{n \ge N}\frac{2}{n + 1} = \infty$, so the classical Blaschke zero condition for bounded holomorphic functions in $H^\infty(\mathbb{D})$ (every nonzero bounded holomorphic function on $\mathbb{D}$ has $\sum(1 - \lvert w_n\rvert) < \infty$; see e.g. W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, Ch. 15, and P. L. Duren, *Theory of $H^p$ Spaces*, Academic Press, 1970, Ch. 2; primary print pages not cached in-repo) forces $H \equiv 0$ and hence $P(z, F(z)) = 0$ identically on $\Omega$.
   - *Hilbert irreducibility collapse to $\mathbb{Q}(z)$ (`Q1`):* Factor $P(X, Y) = A_0(X) \prod_{i=1}^r P_i(X, Y)$ in $\mathbb{Q}[X, Y]$ with $A_0 \in \mathbb{Q}[X] \setminus \{0\}$ and each $P_i \in \mathbb{Q}[X, Y]$ irreducible with $\deg_Y P_i \ge 1$ ($r \ge 1$ since $\deg_Y P \ge 1$). Because the ring of holomorphic functions $\mathcal{O}(\Omega)$ on the connected open set $\Omega$ is an integral domain and $A_0(z) \not\equiv 0$, some irreducible factor $P_{\min} := P_i$ ($\deg_Y P_{\min} =: m \ge 1$, leading coefficient $a_m(X) \not\equiv 0$) satisfies $P_{\min}(z, F(z)) = 0$ identically on $\Omega$. If $m \ge 2$, Hilbert's Irreducibility Theorem over $\mathbb{Q}$—including positive-integer specializations (D. Hilbert, *J. Reine Angew. Math.* **110** (1892), 104–129; S. Lang, *Fundamentals of Diophantine Geometry*, Springer, 1983, Ch. 9, where reducible integer specializations in $[1, X]$ form a thin set of density $0$, leaving infinitely many $n \in \mathbb{N}_{\ge 1}$ with $a_m(n) \neq 0$ and $P_{\min}(n, Y) \in \mathbb{Q}[Y]$ irreducible of degree $m \ge 2$ over $\mathbb{Q}$; primary print pages not cached in-repo)—contradicts $P_{\min}(n, M(n)) = 0$ with $M(n) \in \mathbb{Q}$. Thus $m = 1$, so $F(z) = U(z) / V(z) \in \mathbb{Q}(z)$ with coprime $U, V \in \mathbb{Z}[z]$. Since $F$ is holomorphic on $\Omega \supset \mathbb{N}_{\ge 1}$ and $\gcd_{\mathbb{Q}[z]}(U, V) = 1$, $V$ has no root in $\mathbb{N}_{\ge 1}$, giving $M(n) = U(n) / V(n)$ for all $n \ge 1$. Finally, clearing denominators in Bézout's identity in $\mathbb{Q}[x]$ yields $A_1, B_1 \in \mathbb{Z}[x]$ and a positive integer $R_0 \in \mathbb{Z}_{> 0}$ with $A_1 U + B_1 V = R_0$, bounding $\gcd(U(n), V(n)) \mid R_0$ so $\lvert V(n)\rvert / R_0 \le \operatorname{den}(M(n)) \le C(n + 1)^D$ forces $\deg V \le D$ (with any adjustment at $n = 0$ coming solely from an atom $\nu(\{0\})\delta_0$).
   - *Strategic consequence (`I4`):* Together, items 1 and 2 establish a **sharp denominator-degree dichotomy**: without a polynomial coefficient-denominator bound, all-order Hausdorff complete monotonicity admits explicit irrational critical avoiders ($M_{\mathrm{CM}}$); with $\operatorname{den}(M(n)) \le C(n + 1)^D$ (even with unrestricted moving primes), **every** non-rational-function perturbation is impossible and $M(n)$ collapses on $n \ge 1$ to $U(n) / V(n) \in \mathbb{Q}(n)$ ($\deg V \le D$). When $\lim_{n \to \infty} M(n) = 0$ ($\deg U < \deg V$), partial-fraction expansion over $\overline{\mathbb{Q}}$ expresses $\sum_{n \ge 1} (U(n)/V(n)) 16^{-n}$ as an explicit $\overline{\mathbb{Q}}$-linear combination of Lerch transcendent values $\Phi(1/16, r, \alpha)$ at algebraic shifts $\alpha \in \overline{\mathbb{Q}} \setminus \mathbb{Z}_{\le -1}$ (specializing to logarithmic / polylogarithmic periods when all poles of $V$ are rational).

3. **Coordinate `(i)` linear-elimination scale barriers on $A(n) \in \mathbb{Q}(n)$ at $z = 1 / 16$ (`cycle13_probe_v5.py` Part A, Initial Review `D1`, `D2`, `D5`, `D6`, & Astra `01a2b272` §2):**
   - *Exponential product divergence of BBP accelerated shadows (`D1`, `D2`):* In [`AcceleratedFiveAdicShadow.lean`](../PiDisjunctivity/BBP/AcceleratedFiveAdicShadow.lean), let $R_{N, k}^{(A)} := \bigl(\frac{16}{15}\bigr)^k \sum_{j=0}^k (-1)^j \binom{k}{j} S_{N - j}^{(A)} = P_{N, k} / Q_{N, k}$ ($\gcd(P_{N, k}, Q_{N, k}) = 1$, $Q_{N, k}$ odd) at $k := \lfloor N / 2 \rfloor$ ($N \ge 2$).
     1. *Reduced-denominator lower bound $\log Q_{N, \lfloor N/2 \rfloor} \ge N + o(N)$:* Let $p \in (2N + 1,\; 4N + 1]$ be any prime with $p \equiv 1 \pmod 4$ and $p > 5$. Across all $0 \le m \le N$ in $A(m) = \frac{4}{8m+1} - \frac{1}{8m+5} - \frac{1}{2(2m+1)} - \frac{1}{2(4m+3)}$: (i) $2m + 1 \le 2N + 1 < p \implies p \nmid (2m + 1)$; (ii) $4m + 3 \le 4N + 3 < 6N + 9 \le 3p$ admits $1 \cdot p$ as its only candidate odd multiple of $p$, and $p \equiv 1 \pmod 4 \not\equiv 3 \pmod 4 \implies p \nmid (4m + 3)$; and (iii) $8m + 1 < 8m + 5 \le 8N + 5 < 10N + 15 \le 5p$ admits $1 \cdot p$ and $3 \cdot p$ as its only candidate odd multiples of $p$, where $p \equiv 1, 5 \pmod 8 \implies 3p \equiv 3, 7 \pmod 8 \notin \{1, 5\} \pmod 8$. Hence $1 \cdot p$ is the **unique** multiple of $p$ dividing any denominator of $A(0), \dots, A(N)$, occurring at the unique index $j_p \in \{(p - 1)/8, (p - 5)/8\}$ with $j_p \le N / 2 \le N - k$ and $v_p(\operatorname{den}(A(j_p))) = 1$. Since $j_p \le N - k \le N - j$ for every $0 \le j \le k$, the coefficient of $A(j_p)$ in $R_{N, k}^{(A)}$ is $\bigl(\frac{16}{15}\bigr)^k \sum_{j=0}^k (-1)^j \binom{k}{j} 16^{N - j - j_p} = 16^{N - j_p}$ (coprime to odd $p$), forcing $p \mid Q_{N, \lfloor N/2 \rfloor}$. By the prime number theorem in arithmetic progressions modulo $4$ (H. Davenport, *Multiplicative Number Theory*, 3rd ed., Springer, 2000, Ch. 20), $\log Q_{N, \lfloor N/2 \rfloor} \ge \sum_{2N + 1 < p \le 4N + 1,\, p \equiv 1 \pmod 4} \log p = N + o(N)$.
     2. *Integral error lower bound & product divergence:* By `bbpAccelShadow_error_eq_integral` ($t = x^8 \in (0, 1)$), $\lvert 16^N \pi - R_{N, k}^{(A)}\rvert = \bigl(\frac{16}{15}\bigr)^k \int_0^1 \frac{t^{N - k + 1}(1 - t)^k W_A(t)}{16 - t}\,dt$. At $k = \lfloor N / 2 \rfloor$ ($N - 2k + 1 \in \{1, 2\}$), restricting the positive integrand to $t \in [\frac{1}{3}, \frac{2}{3}]$ (length $\frac{1}{3}$, concave minimum $t(1 - t) \ge \frac{2}{9}$, $t^{N - 2k + 1} \ge \frac{1}{9}$, $W_A(t) > \frac{1}{192}$, $16 - t < 16$) yields $\lvert 16^N \pi - R_{N, \lfloor N/2 \rfloor}^{(A)}\rvert > \frac{1}{82944}\bigl(\frac{32}{135}\bigr)^{\lfloor N/2 \rfloor}$, and hence
        $$Q_{N, \lfloor N / 2 \rfloor}\,\bigl\lvert 16^N \pi - R_{N, \lfloor N / 2 \rfloor}^{(A)} \bigr\rvert \ge \exp\!\left(\Bigl(1 + \frac{1}{2}\log\frac{32}{135} + o(1)\Bigr) N\right) \to \infty \qquad \left(1 + \frac{1}{2}\log\frac{32}{135} \approx 0.2802 > 0\right).$$
        Consequently, under assumed supercritical avoidance ($\tau' < 271/4352$), along the §8.3(1) aligned parity indices $N \ge M_1, N \equiv M_1 \pmod 2$ where $\{16^N \pi\} \in C_{256}$ (`D11`), the direct shadow approximation bound $d_{C_{256}}(Q_{N, \lfloor N/2 \rfloor}) \le Q_{N, \lfloor N/2 \rfloor}\lvert 16^N \pi - R_{N, \lfloor N/2 \rfloor}^{(A)}\rvert$ diverges past $1$ exponentially and cannot place $Q_{N, \lfloor N/2 \rfloor}$ into §8.3(3)'s Farey exceptional regime $d_{C_{256}}(Q) \le T^{-\sigma}$ for any $\sigma > 0$ (where $T^{-\sigma} < 1$ for $T \ge 2$). Note per `D2`/`D11` that unrestricted $\min_{P \in \mathbb{Z}}\lvert Q x - P\rvert \le 1/2$ does not bound primitive $d_{C_{256}}(Q)$ over $\gcd(P, Q) = 1$: at $Q = 51$, the depth-$1$ scaled cylinder hulls are $51\cdot[\frac{1}{17}, \frac{15 + 16/17}{256}] = [3, \frac{813}{256}]$ and its reflection $[\frac{12243}{256}, 48]$ about $51/2$, whose nearest integers coprime to $51$ ($P = 2$ or $4$, resp. $P = 47$ or $49$) give $d_{C_{256}}(51) = 4 - \frac{813}{256} = \frac{211}{256} > \frac{1}{2}$ (verified in `cycle13_probe_v5.py`), while testing the universal coprime numerator $P = 1$ at $x = 1/17 \in C_{256}$ gives $d_{C_{256}}(Q) \le \lvert Q/17 - 1\rvert$ for all odd $Q \ge 1$ (with $\lvert Q/17 - 1\rvert < Q/17$ for all odd $Q \ge 9$, and $d_{C_{256}}(1) = 1/17$). `cycle13_probe_v5.py` verifies strict same-sign error enclosures (`D6`), all `37` prime survival checks $p \mid Q_{N, k}$, the explicit lower bound $> \frac{1}{82944}(32/135)^k$, and strict growth of matching floored lower- and upper-enclosure integer bit-lengths (`lo_hi_bits_eq:9/9`, `D19`) of $Q_{N, k}\lvert 16^N \pi - R_{N, k}^{(A)}\rvert$ from `33` bits ($N = 4$) to `324` bits ($N = 36$).
   - *Diagonal `[m - 1 / m]` Padé orthogonal-polynomial linear-form divergence at $z = 1 / 16$ (Astra `01a2b272` §2; `D5`, `D6`):* Let $F_A(z) := \sum_{n=0}^{\infty} A(n) z^n = \int_0^1 \frac{W_A(t)}{1 - z t}\,dt$, let $P_m(t) = t^m + \sum_{j=1}^m q_{m, j} t^{m - j} \in \mathbb{Q}[t]$ ($m \ge 1$) be the unique monic degree-$m$ orthogonal polynomial for $W_A(t)\,dt$ on $(0, 1)$, set $Q_m(z) := z^m P_m(1/z) = 1 + \sum_{j=1}^m q_{m, j} z^j$ and $R_m(z) := \int_0^1 \frac{Q_m(z) - z^m P_m(t)}{1 - z t} W_A(t)\,dt \in \mathbb{Q}[z]$ ($\deg R_m \le m - 1$, $Q_m(z) F_A(z) - R_m(z) = O(z^{2m})$), and let $H_m := \operatorname{lcm}_{1 \le j \le m} \operatorname{den}(q_{m, j}) \in \mathbb{N}_{\ge 1}$.
     1. *First-entry prime survival in $H_m$:* Writing $A(n) = \frac{4}{8n+1} - \frac{1}{8n+5} - \frac{1}{2(2n+1)} - \frac{1}{2(4n+3)}$, every prime $p > 5$ first divides $\operatorname{den}(A(n))$ at $j_p = (p - 1)/8$ ($p \equiv 1 \pmod 8$), $j_p = (p - 5)/8$ ($p \equiv 5 \pmod 8$), or $j_p = (p - 3)/4$ ($p \equiv 3, 7 \pmod 8$, since $2n + 1 \le (p - 1)/2 < p$ for $n \le (p - 3)/4$), with $v_p(\operatorname{den}(A(j_p))) = 1$ and $p \nmid \operatorname{den}(A(r))$ for all $0 \le r < j_p$. Whenever $m \le j_p < 2m$, the $[z^{j_p}]$ Padé equation $H_m A(j_p) + \sum_{j=1}^m (H_m q_{m, j}) A(j_p - j) = 0$ has $p$-integral terms for $1 \le j \le m$, forcing $p \mid H_m$. Summing $\log p$ over $8m < p < 16m$ ($p \equiv 1 \pmod 4$, contributing $4m + o(m)$) and $4m < p < 8m$ ($p \equiv 3 \pmod 4$, contributing $2m + o(m)$) via the prime number theorem in arithmetic progressions modulo $4$ (Davenport 2000, Ch. 20) yields $\log H_m \ge (6 + o(1)) m$.
     2. *Self-contained trigonometric Parseval remainder lower bound:* Because $t \mapsto \frac{P_m(16) - P_m(t)}{16 - t}$ has degree $m - 1$, orthogonality of $P_m$ gives $16^m\bigl(Q_m(1/16)\pi - R_m(1/16)\bigr) = \frac{1}{P_m(16)}\int_0^1 \frac{P_m(t)^2}{1 - t/16} W_A(t)\,dt$. All $m$ roots of $P_m$ lie in $(0, 1)$, so $0 < P_m(16) < 16^m$. On $(0, 1)$, $W_A(t) \ge \frac{1}{64} t^{-7/8}(1 - t) > \frac{1}{64} t^{1/2}(1 - t)^{3/2}$; substituting $t = \sin^2\theta$ ($\theta \in (0, \pi / 2)$, $t^{1/2}(1 - t)^{3/2}\,dt = \frac{1}{2}\sin^2(2\theta)\cos^2\theta\,d\theta$) expands $f(\theta) := \sin(2\theta)\cos\theta\,P_m(\sin^2\theta) = (-1)^m 2^{-(2m+1)}\sin((2m + 3)\theta) + \sum_{r=0}^m c_r \sin((2r + 1)\theta)$. Since $\{\sin((2r + 1)\theta)\}_{r \ge 0}$ are pairwise orthogonal on $[0, \pi / 2]$ with $\int_0^{\pi/2} \sin^2((2r + 1)\theta)\,d\theta = \frac{\pi}{4}$, dropping $0 \le r \le m$ gives $\int_0^1 t^{1/2}(1 - t)^{3/2} P_m(t)^2\,dt = \frac{1}{2}\int_0^{\pi/2} f(\theta)^2\,d\theta \ge \frac{\pi}{32 \cdot 16^m}$, whence $\int_0^1 \frac{P_m(t)^2}{1 - t/16} W_A(t)\,dt > \frac{\pi}{2048 \cdot 16^m} > \frac{1}{1024 \cdot 16^m}$ and
        $$H_m 16^m \bigl\lvert Q_m(1/16)\pi - R_m(1/16) \bigr\rvert > \frac{H_m}{1024 \cdot 256^m} \ge \exp\bigl((6 - \log 256 + o(1)) m\bigr) \to \infty \qquad (6 - \log 256 \approx 0.45482 > 0).$$
        `cycle13_probe_v5.py` verifies strict same-sign enclosures (`D6`), all `103` first-entry prime divisibilities $p \mid H_m$, this explicit rational Parseval lower bound, **and across all `12 / 12` indices $1 \le m \le 12$** (`D5`) verifies both $D_m > H_m$ and $D_m \lvert Q_m(1/16)\pi - R_m(1/16)\rvert > 1$ (`D_m = \operatorname{lcm}(\operatorname{den}(Q_m(1/16)), \operatorname{den}(R_m(1/16)))` reaching `1,402` bits vs. `1,264`-bit $H_m$, with matching floored lower- and upper-enclosure integer bit-lengths across all `12 / 12` indices (`lo_hi_bits_eq:12/12`, `D19`) reaching `1,257` bits on $D_m\lvert Q_m(1/16)\pi - R_m(1/16)\rvert$ at $m = 12$; this finite `12 / 12` check does not algebraically exclude post-evaluation cancellation for larger $m$ or non-Padé multi-shift eliminations).

### 9.2 `#2` Scout (`~20%`, `Gate 0`–`Gate 1`): Terminating exact $d_{C_{256}}(Q)$ solver, empirical separation, smoothness obstruction, and adversarial `lcm` cofactors

1. **Terminating exact rational branch-and-bound $d_{C_{256}}(Q)$ solver and independent oracle (`I2`, `I3`, `I4`, `I5`; `cycle13_probe_v5.py` Part B):**
   For any odd integer $Q \ge 1$ and depth-$k$ cylinder $C_{256}(A, k) = (A + C_{256}) / 256^k$ ($A = \sum_{j=1}^k c_j 256^{k - j}$, $c_j \in \{15, 240\}$, extreme points $\frac{17 A + 1}{17 \cdot 256^k}, \frac{17 A + 16}{17 \cdot 256^k} \in C_{256}(A, k)$), self-similarity yields the exact identity $\min_{x \in C_{256}(A, k)} \lvert Q x - P\rvert = 256^{-k} f_Q(256^k P - Q A)$ for every $P \in \mathbb{Z}$, where $f_Q(R) := \min_{y \in C_{256}} \lvert Q y - R\rvert$.
   - *Deterministic zero-branching single-numerator evaluation $f_Q(R)$ (`I3`):* If $17 R \le Q$ (resp. $17 R \ge 16 Q$), $f_Q(R) = (Q - 17 R)/17$ (resp. $(17 R - 16 Q)/17$) in one step. Inside $(Q/17, 16 Q/17)$, seeding `visited = {R}`, if $271 Q \le 4352 R \le 4081 Q$ ($R / Q$ in the central gap of $C_{256}$), $f_Q(R) = \min(4352 R - 271 Q, 4081 Q - 4352 R) / 4352$ in one step; otherwise $4352 R \in (256 Q, 271 Q)$ forces the unique left transition $R \mapsto 256 R - 15 Q \in (Q/17, 16 Q/17)$ and $4352 R \in (4081 Q, 4096 Q)$ forces the unique right transition $R \mapsto 256 R - 240 Q \in (Q/17, 16 Q/17)$. Checking `cur in visited` **immediately after each transition** (`I3`) detects every periodic base-$256$ $\{15, 240\}$ expansion of minimal period $r$ within `max_cycle_steps = r` transitions (explicitly verified on period-$2$ witness $16 / 257$ at `max_cycle_steps = 2`), returning a certified fallback enclosure $[0, \max(17 R_S - Q, 16 Q - 17 R_S)/(17 \cdot 256^S)]$ if a cap $S = 4096$ is reached first.
   - *Best-first cylinder pruning, independent non-recurrence oracle, & fail-closed `INCONCLUSIVE` classification (`I2`):* `solve_d_c256(Q)` expands open cylinders `[L, U] = [Q(17 A + 1)/(17 · 256^k), Q(17 A + 16)/(17 · 256^k)]` up to `max_nodes`, closing any cylinder whenever $\lfloor U \rfloor - \lceil L \rceil \le 16$ (or whenever $[\lceil L \rceil, \lfloor U \rfloor]$ contains no integer coprime to $Q$) via interior coprime candidates plus `prev_coprime(⌈L⌉ - 1, Q)` and `next_coprime(⌊U⌋ + 1, Q)`. `classify_enclosure_vs_threshold(d_lo, d_hi, threshold)` returns `"DECIDED"` iff $d_{\mathrm{lo}} = d_{\mathrm{hi}}$, $d_{\mathrm{hi}} < \tau_{\mathrm{cmp}}$, or $d_{\mathrm{lo}} > \tau_{\mathrm{cmp}}$, and `"INCONCLUSIVE"` whenever $d_{\mathrm{lo}} < d_{\mathrm{hi}}$ straddles `threshold` (tested separately via an end-to-end capped `solve_d_c256(1001, max_nodes=0, enum_span=0, threshold=1/34)` run and a synthetic positive-enclosure unit check on `classify_enclosure_vs_threshold(1/40, 1/20, 1/30)`, `I2`). Across all `501` odd denominators $1 \le Q \le 1001$, `solve_d_c256(Q)` matches primitive enumeration `501 / 501` times (unique exact zeros `{17, 257}`), **and across all `151` odd denominators $1 \le Q \le 301$ its exact value lies inside the independent non-recurrence depth-$3$ cylinder-hull oracle `independent_depth_oracle_d_c256(Q, depth=3)` (`151 / 151`, `I2`)**, alongside Fermat zeros $d_{C_{256}}(17) = d_{C_{256}}(257) = d_{C_{256}}(65537) = 0$ and primitive separations $d_{C_{256}}(51) = 211 / 256$ and $d_{C_{256}}(255) = 31 / 256$.

2. **Comparative `Gate 1` evaluation across $\pi / 4$ families and avoiding controls (`D3`, `D7`, `D8`, `Q3`; `cycle13_probe_v5.py` Part B):**

   | Sequence / target ($\theta = X / 4$) | Alignment delay $M_1$ & §8.3(2) avoiding ceiling $\max(4 \cdot 16^{M_1}, 128)$ | Evaluated rows | `DECIDED` / `INCONCLUSIVE` (vs. $128\lvert e_n\rvert_{\mathrm{hi}}$) | Certified exact $d_{C_{256}}(Q_n) = 0$ hits (`D13`) | Max $\operatorname{bit\_length}(Q_n)$ | Certified row-level ratio & error diagnostics (`cycle13_probe_v5.py`) |
   | --- | --- | ---:| --- | ---:| ---:| --- |
   | **`(S1-B)`** ($\theta = \pi / 4$) | N/A (evaluated rows `12..20` have $\lvert e_n\rvert_{\mathrm{lo}} > 1$) | `20` ($1 \le n \le 20$) | `20 / 0` (`20` exact) | `0` | `113` | Max lower-ratio bits `4`, final `0`; **certified upper ratio $d_{\mathrm{hi}} / \lvert e_n\rvert_{\mathrm{lo}} < 1$ across all rows `6..20`** |
   | **`(S1-C)`** ($\theta = \pi / 4$) | N/A ($\lvert e_n\rvert_{\mathrm{lo}} > 1$ on rows `{11, 13, 14, 16, 18}`) | `18` ($1 \le n \le 18$) | `18 / 0` (`15` exact on rows `1..15`; asserted unclosed rows `[16, 17, 18]` resolved `< 128\lvert e_n\rvert_{\mathrm{hi}}$) | `0` | `136` | Max lower-ratio bits `10`, final `0`; **certified upper ratio $d_{\mathrm{hi}} / \lvert e_n\rvert_{\mathrm{lo}} < 1$ across all rows `13..18`** (incl. asserted unclosed rows `[16, 17, 18]`, `D7`, `D13`) |
   | **`(S1-D)`** ($\theta = \pi / 4$, observed $\sigma \approx +0.247 > 1/7$) | N/A (open $\pi$ target) | `24` ($1 \le n \le 24$) | `14 / 10` (`rows 1..14` exact with $Q_{\mathrm{bits}} \le 113$; `rows 15..24` at $124 \le Q_{\mathrm{bits}} \le 200$ `INCONCLUSIVE` at `max_nodes = 16384`) | `0` (on `14` exact) | `200` (`113` decided) | **Row `12` attains max `21` lower-ratio bits (`> 2^{20}`)**; row `14` (`113`-bit $Q_{14}$) attains `19` bits (`D7`) |
   | **`CF (π / 4)`** ($\theta = \pi / 4$, $\sigma = 1 > 1/7$) | N/A (open $\pi$ target) | `62` ($Q_{\mathrm{bits}} \le 96$) | `62 / 0` (`62` exact) | `0` | `96` | **Max / final lower-ratio bits `87` / `87`** (`> 2^{86}`) |
   | **`CTRL-1` (`IMP-2`)** ($\tau_{\mathrm{TM}} / 4$) | $M_1 = 0$, ceiling $\max(4, 128) = \mathbf{128}$ (`D3`) | `53` ($Q_{\mathrm{bits}} \le 96$) | `53 / 0` (`53` exact) | **`5`** | `96` | Max / final lower-ratio bits `7` / `1`; certified $d_{\mathrm{hi}} \le 128\lvert e_n\rvert_{\mathrm{lo}}$ on all `53` rows |
   | **`CTRL-2` (shifted $\Omega_{\mathrm{TM}}$)** ($\{16\tau_{\mathrm{TM}}\} / 4$) | $M_1 = 1$, ceiling $\max(64, 128) = \mathbf{128}$ (`D3`) | `59` ($Q_{\mathrm{bits}} \le 96$) | `59 / 0` (`59` exact) | **`7`** | `96` | Max / final lower-ratio bits `6` / `6`; certified $d_{\mathrm{hi}} \le 128\lvert e_n\rvert_{\mathrm{lo}}$ on all `59` rows |
   | **`CTRL-3` (delayed $K = 1$ dipole)** ($12 + \frac{\tau_{\mathrm{TM}}}{4 \cdot 16^{11663}}$) | $M_1 = 11663$, ceiling $4 \cdot 16^{11663} = 2^{46654}$ | $u_0 / q_0 = 12 / 1$ ($Q_0 = 1$) | `1 / 0` (`1` exact) | `0` | `1` | **`46,654` lower-ratio bits** ($> 16^{11662}$ and $\le 4 \cdot 16^{11663}$) |
   | **`CTRL-4a` ($L = 8$ target of $M_{\mathrm{CM}}$ & $L = 8$ $M_3$)** ($\frac{\lfloor 16^8 \pi \rfloor + \tau_{\mathrm{TM}}}{4 \cdot 16^8}$) | $M_1 = 8$, ceiling $4 \cdot 16^8 = \mathbf{2^{34}}$ | `48` ($Q_{\mathrm{bits}} \le 96$) | `48 / 0` (`48` exact) | `0` | `95` | `22` pre-delay rows ($Q_{\mathrm{bits}} \le 32$), then **`26` post-delay rows (`23..48`, $33 \le Q_{\mathrm{bits}} \le 95$) all in `30..34` bits** ($\le 2^{34}$, `D7`) |
   | **`CTRL-4b` ($L = 16$ target $M_3 / 4$ of Cycle 12 §8.2(3) demo, `Q3`)** ($\frac{\lfloor 16^{16} \pi \rfloor + \tau_{\mathrm{TM}}}{4 \cdot 16^{16}}$) | $M_1 = 16$, ceiling $4 \cdot 16^{16} = \mathbf{2^{66}}$ | `46` ($Q_{\mathrm{bits}} \le 96$) | `46 / 0` (`46` exact) | `0` | `93` | Max / final lower-ratio bits **`66` / `64`**; all `11` post-delay rows ($Q_{\mathrm{bits}} \ge 65$) stay $\le 66$ bits ($\le 2^{66}$, `Q3`) |

   *Heuristic interpretation vs. proved bounds (`D8`, `Q3`):* Heuristically (not proved as a metric or density theorem, whereas §8.3(3)'s dyadic Farey count $O(T^{(9 - 7\sigma)/8})$ for $1/7 < \sigma \le 1$ is proved unconditionally), $2^k \asymp Q^{1/8}$ cylinders at scale $256^k \asymp Q$ suggest typical proximity $d_{C_{256}}(Q) \approx Q^{-1/8}$ and ratio scaling $Q_n^{\sigma - 1/8}$, consistent with the finite `87`-bit maximum observed on `CF (π/4)` at `96`-bit $Q_n$ and `21`-bit maximum on `(S1-D)` row `12` (these finite tables do not prove unbounded asymptotic divergence on $\pi/4$ or all-$n$ non-decay of `(S1-B/C)` errors). Both `CTRL-4a` ($L = 8$, shared by $M_{\mathrm{CM}}$ and the $L = 8$ member of §8.2(3)'s $M_3$ family) and `CTRL-4b` ($L = 16$, the exact limit $M_3 / 4$ of Cycle 12's $L = 16$ $M_3$ demonstration, `Q3`) reach the highest integer bit-length strictly below their $4 \cdot 16^{M_1} = 2^{4 M_1 + 2}$ ceiling (`34` bits $< \operatorname{bit\_length}(2^{34}) = 35$ and `66` bits $< \operatorname{bit\_length}(2^{66}) = 67$, i.e. lower ratio in $[2^{4 M_1 + 1}, 2^{4 M_1 + 2}]$, demonstrating sharpness within a factor of $2$ where $2^{4 M_1 + 2} > 128$, just as `CTRL-3` reaches `46,654` bits in $[2^{46653}, 2^{46654}]$, `D14`), while `CTRL-1` ($M_1 = 0$) and `CTRL-2` ($M_1 = 1$) exercise the `128` floor of $\max(2^{4 M_1 + 2}, 128)$ (`D3`).

3. **Exact-zero characterization, $p^2 \mid Q$ smoothness obstruction, and adversarial `lcm`-cofactor construction shaping `Gate 2` (Astra `01a2b272` §3, audited on paper & checked on finite instances in `cycle13_probe_v5.py` Part B; `D4`, `I1`, `I5`):**
   - *Exact-zero characterization & $5 \mid Q$ compatibility:* For odd $Q > 1$, put $r := \operatorname{ord}_Q(256)$. Because $C_{256}$ is compact and any reduced $P / Q \in (0, 1)$ ($\gcd(P, Q) = 1$) has a unique purely periodic base-$256$ expansion of minimal period $r$,
     $$d_{C_{256}}(Q) = 0 \iff Q = \frac{256^r - 1}{\gcd\bigl(256^r - 1,\; \sum_{j=0}^{r-1} c_j 256^j\bigr)} \quad \text{for some } c_0, \dots, c_{r-1} \in \{15, 240\}.$$
     Divisibility by $5$ does not exclude $d_{C_{256}}(Q) = 0$: the period-$25$ point $x = \frac{1}{17} + \frac{225}{256^{25} - 1} \in C_{256}$ has $x = \frac{(256^{25} - 1)/15 + 255}{17(256^{25} - 1)/15}$, where $v_5(256^{25} - 1) = 3 \implies v_5((256^{25} - 1)/15) = 2$ while $v_5(255) = 1$, leaving $v_5(Q) = 1$ (`per25_v5_1_zero:True` verified in `cycle13_probe_v5.py`).
   - *Prime-square order-lifting obstruction & $S$-smooth exact-zero finiteness (`D4`):* Suppose $Q > 1$ is odd, $p \ge 3$ is prime with **$p^2 \mid Q$**, and $r = \operatorname{ord}_Q(256) > r_0 := \operatorname{ord}_{Q / p}(256)$. Writing $256^{r_0} = 1 + k(Q / p)$ gives $p \nmid k$, and $(Q / p)^2 \equiv 0 \pmod Q$ gives $256^{m r_0} \equiv 1 + m k(Q / p) \pmod Q$ for $0 \le m < p$. If $P / Q \in C_{256}$ with $\gcd(P, Q) = 1$, base-$256$ shift invariance places all $p$ shifted points $\{256^{m r_0}(P / Q)\} = \{\alpha + j / p : 0 \le j < p\}$ ($\alpha := \frac{P \bmod (Q/p)}{Q} \in [0, 1/p)$) inside $C_{256}$, impossible since step size $1 / p \le 1 / 3$ is strictly smaller than the central gap $(\frac{271}{4352}, \frac{4081}{4352})$ of width $\frac{3810}{4352} > \frac{1}{2}$. Hence **$p^2 \mid Q \land \operatorname{ord}_Q(256) > \operatorname{ord}_{Q/p}(256) \implies d_{C_{256}}(Q) > 0$** (`77` finite instances checked across odd $Q \le 1001$). Consequently, writing $Q = \prod_{i=1}^s p_i^{e_i}$ and $R_{\mathrm{rad}} := \operatorname{rad}(Q) = \prod_{i=1}^s p_i$, if $\operatorname{ord}_Q(256) > \operatorname{ord}_{R_{\mathrm{rad}}}(256)$ then some prime $p = p_i$ has $v_p(\operatorname{ord}_Q(256)) > v_p(\operatorname{ord}_{R_{\mathrm{rad}}}(256))$; since $v_p(\operatorname{ord}_{p_j^{e_j}}(256)) = v_p(\operatorname{ord}_{p_j}(256)) \le v_p(\operatorname{ord}_{R_{\mathrm{rad}}}(256))$ for every $j \neq i$, the excess $p$-power comes uniquely from $p_i^{e_i}$ ($e_i \ge 2$), so $\operatorname{ord}_{Q / p_i}(256) < \operatorname{ord}_Q(256)$ and $d_{C_{256}}(Q) > 0$. Thus every exact-zero odd denominator satisfies
     $$d_{C_{256}}(Q) = 0 \implies \operatorname{ord}_Q(256) = \operatorname{ord}_{\operatorname{rad}(Q)}(256) \;\land\; Q \mid \bigl(256^{\operatorname{ord}_{\operatorname{rad}(Q)}(256)} - 1\bigr),$$
     proving that **for every fixed finite set of odd primes $S$, at most finitely many $S$-smooth odd denominators satisfy $d_{C_{256}}(Q) = 0$** (partial resolution of fixed-$S$-smoothness: establishes eventual strict positivity $d_{C_{256}}(Q) > 0$ for fixed-$S$-smooth $Q$; while terminating before $r = \operatorname{ord}_Q(256)$ transitions yields the trivial finite-state floor $d_{C_{256}}(Q) \ge \frac{1}{17 \cdot 256^{\operatorname{ord}_Q(256)}}$ whenever $d_{C_{256}}(Q) > 0$—since $Q$ odd and $\gcd(4352, 271) = \gcd(4352, 4081) = 1$ prevent zero central-gap numerators, verified across odd $1 \le Q \le 1001$ in `cycle13_probe_v5.py`—a **useful power-law lower bound** $d_{C_{256}}(Q) \gg_S Q^{-\kappa}$ strong enough to beat the approximation error along a fixed-$S$-smooth subsequence remains open, `D4`, `I6`).
   - *Adversarial growing-`lcm` cofactor construction (`Gate 2` filter, `D4`):* Generic divisibility by $H_m := \operatorname{odd}(\operatorname{lcm}(1, \dots, m))$ ($m \ge 17$, so $17 \mid H_m$) with an **unrestricted** odd cofactor $L$ **cannot** bound $d_{C_{256}}(H_m L)$ away from $Q^{-\beta}$ ($\beta < 1$), nor can natural Cantor-measure Fourier decay ($\widehat{\mu}_{C_{256}}(256^k) = \widehat{\mu}_{C_{256}}(1) \neq 0$): for any prime $r > \max(17, m)$, $R := \frac{256^r - 1}{255}$ satisfies $R \equiv r \pmod{255}$ ($\gcd(R, 255) = 1$) and every prime $q \mid R$ has $\operatorname{ord}_q(256) = r \mid (q - 1)$ ($q \ge r + 1 > m$), so $\gcd(R, 17 \cdot 15 H_m) = 1$. Choosing an odd integer $L = 17 u$ ($1 \le u < 2R$ odd) with $17 u \cdot 15(H_m / 17) \equiv 1 \pmod R$ gives $Q := H_m L$ odd with $H_m \mid Q$ and $17^2 \mid Q$, $x := \frac{R + 15}{17 R} = \frac{1}{17} + \frac{225}{256^r - 1} \in C_{256}$, and $P := \frac{(R + 15)(Q / 17) - 1}{R} \in \mathbb{Z}$ satisfying $P R \equiv -1 \pmod{Q / 17}$ (hence $\gcd(P, Q) = 1$ since $17^2 \mid Q$) and
     $$d_{C_{256}}(Q) \le \lvert Q x - P\rvert = \frac{1}{R} = Q^{-\frac{\log R}{\log H_m + \log L}},$$
     whose exponent approaches $1$ as $(\log R) / m \to \infty$ (`cycle13_probe_v5.py` verifies the concrete instance $m = 17, r = 19$: $H_{17} = 765,765 \mid Q$, `169`-bit $Q$, `145`-bit $R$, $\gcd(P, Q) = 1$, and $d_{C_{256}}(Q) \le 1 / R < Q^{-4/5} \ll Q^{-0.247}$).
   - *Cycle 14 `K = 2` (`~80% Core / ~20% #2 Scout`) `Gate 0`–`Gate 2` queue (`I1`, `I5`):* Retain `solve_d_c256` at its current cap without Lean solver formalization (`0` Cycle 13 Lean spend, `I5`), and in Cycle 14 test: (i) **Core (`~80%`, `Gate 0`–`Gate 2`):** having reduced moving-prime polynomial-denominator Hausdorff moment sequences on $n \ge 1$ to $U(n) / V(n) \in \mathbb{Q}(n)$ ($\deg V \le D$) and sealed diagonal `[m - 1 / m]` Padé coefficient clearing at $z = 1/16$, test whether simultaneous multi-shift / Hermite–Padé relations on $A(n) \in \mathbb{Q}(n)$ or bounded-degree rational-moment carry-block constraints $\lVert(16^\ell + 1) 16^{S_k + j 2^k} X_R\rVert \le 16^{-\ell}$ yield quantitative phase separation or hit a general multi-Padé denominator barrier ahead of Cycle 15's Strategy Review; (ii) **`#2` Scout (`~20%`, `Gate 1` → `Gate 2` analytic screen, `I1`, `I7`, `I8`, `D15`):** test whether an explicit $\pi / 4$ period-integral family—actual `(S1-D)` Cauchy-residue cofactor $A_n = [x^{3n}](x - 1)^{2n}(x^2 - 2x + 2)^{2n}$ and numerator $B_n$ (whose observed $\sigma \approx +0.247$ is currently empirical) or an alternative higher-$\sigma$ Hata/Rhin–Viola period integral—admits **along the same growing-denominator subsequence ($Q_n \to \infty$)** (`I8`) **both** an independently established error bound $\lvert e_n\rvert \ll Q_n^{-\sigma}$ ($\sigma > \kappa$) (`I7`) **and** primitive depth-$k = \lceil (1 + \kappa)\log_{256} Q_n \rceil$ ($\kappa = 0.20$) base-$256$ carry exclusion
     $$\forall W \in \left\{\sum_{j=1}^k c_j 256^{k - j} : c_j \in \{15, 240\}\right\},\quad \min_{\substack{P \in \mathbb{Z} \\ \gcd(P, Q_n) = 1}} \lvert Q_n W - 256^k P\rvert > 2 Q_n$$
     (yielding $d_{C_{256}}(Q_n) > \frac{2 - 16/17}{256^k} Q_n \ge \frac{18}{17 \cdot 256} Q_n^{-\kappa}$ and hence $d_{C_{256}}(Q_n)/\lvert e_n\rvert \to \infty$ on that subsequence; whereas prime-square order lifting currently establishes only qualitative positivity $d_{C_{256}}(Q_n) > 0$ with an exponentially weak finite-state floor and would require a separate quantitative power-law lower-bound estimate before advancing past `Gate 2`, `I8`; and restricting $P$ explicitly to **primitive** numerators $\gcd(P, Q_n) = 1$, since for $17 \mid Q_n$ **with $Q_n > 17$** the non-primitive pair $W = (256^k - 1)/17$, $P = Q_n / 17$ [$\gcd(P, Q_n) = Q_n / 17 > 1$] gives $\lvert Q_n W - 256^k P\rvert = Q_n / 17 < 2 Q_n$ even at $Q_n = 289$, `I1`, `D15`).

### 9.3 Reproducible frozen Cycle 13 exact-arithmetic probe (`v5`) and execution receipt

- **Frozen script path:** `/tmp/pi-m4-cycle13-probes-20261226/cycle13_probe_v5.py` (`46,732` bytes, SHA-256 `3afcac6ad959fd7c5fa4ccddc3e8ddaa449462f9f786de265040d2eb4b8d4f22`, 100% `int` / `Fraction` exact arithmetic, `0` floats verified via `ast.walk`, byte-identical stdout under `python3 -W error` and `python3 -W error -O`; superseding pre-consultation `v1` `cycle13_probe_v1.py` [`31,638` bytes, `6cca5774...`, receipt `5a559657...`], initial-review `v2` `cycle13_probe_v2.py` [`39,612` bytes, `58d9110d...`, receipt `fbe39704...`], Recheck 1 `v3` `cycle13_probe_v3.py` [`45,067` bytes, `ef759c9e...`, receipt `bba40a0e...`], and Recheck 2 `v4` `cycle13_probe_v4.py` [`46,090` bytes, `66d7acb1...`, receipt `cfffd809...`], `D18`).
- **Frozen receipt path:** `/tmp/pi-m4-cycle13-probes-20261226/receipt_v5.txt` (`2,576` bytes, SHA-256 `33469c1993ef978463d4560f158b21d34f4fe516c612614ba2a4a108d4b5406a`).

```python
#!/usr/bin/env python3
# Copyright (c) 2026 Adam Feuer. All rights reserved.
# SPDX-License-Identifier: MIT
r"""Cycle 13 Core & #2 Scout synthesized exact-arithmetic probe v5 (zero float literals/calls, fail-closed on -O).

Tests:
1. Part A — Coordinate (i) Shifted-Jacobi All-Order Hausdorff Completely Monotone Irrational-Sum
   Critical Avoider M_CM(n), BBP Accelerated-Shadow Divergence, and [m-1/m] Pade Scale Barrier:
   - Certifies separate fixed-point enclosure widths at scale 16^(-4600):
     pi_hi - pi_lo == 4602 * 16^(-4600), tau_hi - tau_lo == 1 * 16^(-4600), and
     max_{1 <= k <= 880}(gk_hi - gk_lo) == 1 * 16^(-4600) (using 64 internal binary guard bits), plus I_1 / I_2 = gamma_1 / (32 * gamma_2)
     in (108, 109) (giving gamma_k / gamma_{k+1} < 872(k + 3) for all k >= 1 via Cauchy-Schwarz).
   - Certifies uniquely the first 880 greedy Z[1/3] coefficients c_k = m_k / B_k (1 <= k <= 880,
     B_k = 3^(ceil(log_3(872(k + 3)))), |c_k| <= 7/6 < 2) of sum_{k >= 1} c_k gamma_k = X - pi
     targeting X = (floor(16^8 pi) + tau_TM) / 16^8 (L = 8, X - pi < 0, |X - pi| < gamma_1).
   - Evaluates the exact prefix M_CM(n) = A(n) + sum_{k=1}^n c_k J_k(n) for 0 <= n <= 880 via
     Horner's rule (zero series truncation), verifying M_CM(0) = 47/15, M_CM(n) > 0,
     Odd(den(M_CM(n))), strict alternating differences altDiff(M_CM, j, n) > 0 across 0 <= j <= 10
     and 0 <= n <= 180, certified conservative-endpoint post-tail-decay margin at s = 750, and
     `even_ge = 0, odd_ge = 42, gap = 0, wall = 0` across 750 <= s <= 877.
   - Evaluates BBP's accelerated rational shadow R_{N, floor(N/2)}^(A) across even N in
     {4, 8, ..., 36} (with strict same-sign endpoint verification on 16^N pi - R_{N, k}^(A)),
     verifying Odd(Q_{N, k}), prime survival p | Q_{N, k} for all primes 2N + 1 < p <= 4N + 1 with
     p == 1 (mod 4), explicit integral lower bound |16^N pi - R_{N, k}^(A)| > (1/82944)*(32/135)^k,
     and strict growth of matching floored lower/upper certified integer bit-lengths of
     Q_{N, k} * |16^N pi - R_{N, k}^(A)| from 33 bits to 324 bits.
   - Solves exact [m-1/m] Pade equations Q_m(z) F_A(z) - R_m(z) = O(z^(2m)) (Q_m(0) = 1) across
     all 1 <= m <= 12 (with strict same-sign endpoint verification on Q_m(1/16) pi - R_m(1/16)),
     verifying first-entry prime survival p | H_m (103 checks), the trigonometric Parseval lower
     bound H_m * 16^m * |Q_m(1/16) pi - R_m(1/16)| > H_m / (1024 * 256^m), AND across all 12
     indices 1 <= m <= 12 verifying D_m > H_m, D_m * |Q_m(1/16) pi - R_m(1/16)| > 1, and
     matching floored lower/upper certified integer bit-lengths of D_m * |Q_m(1/16) pi - R_m(1/16)|.
2. Part B — Coordinate (iii)+(v) vs. C_256 Exact Rational Interval-Tree Cantor Proximity Solver,
   Independent Small-Q Oracle, Smoothness Obstruction, Adversarial lcm Witness, and Screen:
   - Implements terminating exact single-numerator distance min_dist_single_num(Q, R) with
     post-transition modulo-Q remainder cycling detection (catching minimal period r within
     max_cycle_steps = r, e.g. 16/257 at max_cycle_steps = 2), matching brute-force primitive
     enumeration 501 / 501 on odd 1 <= Q <= 1001 AND matching an independent non-recurrence
     depth-3 cylinder-hull & endpoint oracle across odd 1 <= Q <= 301, plus verifying both
     end-to-end capped solver INCONCLUSIVE reporting and positive-enclosure classifier straddling.
   - Verifies period-25 v_5(Q) = 1 exact zero, p^2 | Q order-lifting obstruction (77 checks on
     odd Q <= 1001), and the m = 17, r = 19 adversarial lcm-divisible witness Q = H * L.
   - Evaluates d_{C_256}(Q_n) / |e_n| with explicit row-level assertions across (S1-B) (1..20),
     (S1-C) (1..18), (S1-D) (1..24), and pi/4 convergents (Q_bits <= 96) against 5 avoiding
     control series (CTRL-1 IMP-2 M_1=0, CTRL-2 shifted M_1=1, CTRL-3 delayed dipole 12/1
     M_1=11663, CTRL-4a L=8 M_1=8 target of M_CM / L=8 M_3, and CTRL-4b L=16 M_1=16 exact target
     M_3 / 4 of Cycle 12's L=16 M_3 demonstration).
"""

from fractions import Fraction
import heapq
import math


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def rat_circle_norm(q: Fraction) -> Fraction:
    f = q - (q.numerator // q.denominator)
    return f if f <= Fraction(1, 2) else Fraction(1, 1) - f


def thue_morse_bit(n: int) -> int:
    return n.bit_count() & 1


def bbp_coeff_rat(n: int) -> Fraction:
    return (
        Fraction(4, 8 * n + 1)
        - Fraction(2, 8 * n + 4)
        - Fraction(1, 8 * n + 5)
        - Fraction(1, 8 * n + 6)
    )


def certified_pi_scaled_int(p_prec: int) -> tuple[int, int]:
    scale = 16 ** p_prec
    pi_int_lo = 0
    pi_int_hi = 0
    p16_rev = scale
    for k in range(p_prec + 1):
        ak = bbp_coeff_rat(k)
        num_scaled = ak.numerator * p16_rev
        fl = num_scaled // ak.denominator
        pi_int_lo += fl
        pi_int_hi += fl + (0 if num_scaled % ak.denominator == 0 else 1)
        p16_rev //= 16
    pi_int_hi += 1
    return (pi_int_lo, pi_int_hi)


def certified_tau_scaled_int(p_prec: int) -> tuple[int, int]:
    tau_num = 0
    for j in range(p_prec):
        tau_num = 16 * tau_num + (15 if thue_morse_bit(j) == 1 else 0)
    return (tau_num, tau_num + 1)


def ceil_pow3_ge(target: int) -> int:
    p = 1
    while p < target:
        p *= 3
    return p


def certified_gamma_scaled_int(k: int, p_prec: int) -> tuple[int, int]:
    require(k >= 1 and p_prec >= k, "invalid k or p_prec")
    den_cur = 1
    for j in range(k + 3):
        den_cur *= (8 * k + 8 * j + 1)
    guard = 1 << 64
    num_start = (16 ** (p_prec - k)) * guard
    term_lo = num_start // den_cur
    require(term_lo > 0, f"underflow in gamma_{k} at p_prec={p_prec}")
    term_hi = term_lo + 1
    sum_lo = term_lo
    sum_hi = term_hi
    n = k
    while True:
        mul_num = (n + 1) * (8 * n + 1)
        mul_den = 16 * (n + 1 - k) * (8 * n + 8 * k + 25)
        term_lo = (term_lo * mul_num) // mul_den
        term_hi = (term_hi * mul_num + mul_den - 1) // mul_den
        sum_lo += term_lo
        sum_hi += term_hi
        n += 1
        if n - k >= k and term_hi <= 2:
            sum_hi += term_hi
            break
    out_lo = sum_lo // guard
    out_hi = (sum_hi + guard - 1) // guard
    require(0 < out_lo <= out_hi, f"non-positive enclosure at k={k}")
    return (out_lo, out_hi)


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


def certified_abs_bounds_strict_sign(lo: Fraction, hi: Fraction, label: str) -> tuple[Fraction, Fraction]:
    require(lo <= hi, f"{label}: lo > hi")
    require((lo > 0 and hi > 0) or (lo < 0 and hi < 0), f"{label}: enclosure straddles 0")
    a_lo, a_hi = abs(lo), abs(hi)
    return (a_lo if a_lo <= a_hi else a_hi, a_hi if a_hi >= a_lo else a_lo)


def solve_linear_system_rat(mat: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction]:
    m = len(rhs)
    aug = [row[:] + [rhs[i]] for i, row in enumerate(mat)]
    for col in range(m):
        piv = None
        for r in range(col, m):
            if aug[r][col] != 0:
                piv = r
                break
        require(piv is not None, "singular Hankel system")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for c in range(col, m + 1):
            aug[col][c] /= pv
        for r in range(m):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for c in range(col, m + 1):
                    aug[r][c] -= fac * aug[col][c]
    return [aug[i][m] for i in range(m)]


def mult_order_256(q: int) -> int:
    require(q >= 1 and (q & 1) == 1, "q must be positive odd")
    if q == 1:
        return 1
    cur = 256 % q
    steps = 1
    while cur != 1:
        cur = (cur * 256) % q
        steps += 1
    return steps


def ext_gcd(a: int, b: int) -> tuple[int, int, int]:
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        return (-old_r, -old_s, -old_t)
    return (old_r, old_s, old_t)


def mod_inv(a: int, m: int) -> int:
    g, x, _ = ext_gcd(a % m, m)
    require(g == 1, "mod_inv non-coprime")
    return x % m


def odd_part_and_v2(q: int) -> tuple[int, int]:
    require(q > 0, "q must be positive")
    a = 0
    while (q & 1) == 0:
        q >>= 1
        a += 1
    return (q, a)


def prev_coprime(p: int, q: int) -> int:
    cur = p
    while math.gcd(cur, q) != 1:
        cur -= 1
    return cur


def next_coprime(p: int, q: int) -> int:
    cur = p
    while math.gcd(cur, q) != 1:
        cur += 1
    return cur


def min_dist_single_num(q: int, r: int, max_cycle_steps: int = 4096) -> tuple[Fraction, Fraction, bool]:
    require(q >= 1 and (q & 1) == 1, "q must be positive odd")
    if 17 * r <= q:
        val = Fraction(q - 17 * r, 17)
        return (val, val, val == 0)
    if 17 * r >= 16 * q:
        val = Fraction(17 * r - 16 * q, 17)
        return (val, val, val == 0)

    visited: set[int] = {r}
    cur = r
    scale = 1
    for _ in range(max_cycle_steps):
        lhs = 4352 * cur
        lo_gap = 271 * q
        hi_gap = 4081 * q
        if lo_gap <= lhs <= hi_gap:
            diff_num = min(lhs - lo_gap, hi_gap - lhs)
            val = Fraction(diff_num, 4352 * scale)
            return (val, val, val == 0)
        if lhs < lo_gap:
            cur = 256 * cur - 15 * q
        else:
            cur = 256 * cur - 240 * q
        scale <<= 8
        if cur in visited or 17 * cur == q or 17 * cur == 16 * q:
            return (Fraction(0, 1), Fraction(0, 1), True)
        visited.add(cur)

    hi_num = max(17 * cur - q, 16 * q - 17 * cur)
    return (Fraction(0, 1), Fraction(hi_num, 17 * scale), False)


def independent_depth_oracle_d_c256(q: int, depth: int = 3) -> tuple[Fraction, Fraction]:
    """
    Independent non-recurrence enclosure [o_lo, o_hi] for d_{C_256}(q) by enumerating all 2^depth
    explicit cylinder hulls [(17 A + 1)/(17 * 256^depth), (17 A + 16)/(17 * 256^depth)], both
    endpoints of which belong to C_256, and all coprime numerators 0 <= p <= q (which cover [0, q] containing all scaled hulls).
    """
    require(q >= 1 and (q & 1) == 1, "q must be positive odd")
    pow256 = 1 << (8 * depth)
    den = 17 * pow256
    hulls: list[tuple[Fraction, Fraction]] = []
    for mask in range(1 << depth):
        a_val = 0
        for b in range(depth):
            a_val = (a_val << 8) + (240 if ((mask >> b) & 1) else 15)
        hulls.append((Fraction(q * (17 * a_val + 1), den), Fraction(q * (17 * a_val + 16), den)))

    best_lo: Fraction | None = None
    best_hi: Fraction | None = None
    for p_cand in range(0, q + 1):
        if math.gcd(p_cand, q) != 1:
            continue
        p_fr = Fraction(p_cand, 1)
        for h_lo, h_hi in hulls:
            # Exact distance from p_fr to interval [h_lo, h_hi], and upper bound from endpoints in C_256
            if p_fr < h_lo:
                d_int = h_lo - p_fr
            elif p_fr > h_hi:
                d_int = p_fr - h_hi
            else:
                d_int = Fraction(0, 1)
            d_end = min(abs(h_lo - p_fr), abs(h_hi - p_fr))
            if best_lo is None or d_int < best_lo:
                best_lo = d_int
            if best_hi is None or d_end < best_hi:
                best_hi = d_end
    require(best_lo is not None and best_hi is not None, "empty oracle")
    return (best_lo, best_hi)


def classify_enclosure_vs_threshold(d_lo: Fraction, d_hi: Fraction, threshold: Fraction | None) -> str:
    require(0 <= d_lo <= d_hi, "invalid enclosure order")
    if threshold is None:
        return "DECIDED" if d_lo == d_hi else "INCONCLUSIVE"
    if d_lo == d_hi or d_hi < threshold or d_lo > threshold:
        return "DECIDED"
    return "INCONCLUSIVE"


def solve_d_c256(
    q: int,
    max_nodes: int = 16384,
    enum_span: int = 16,
    max_cycle_steps: int = 4096,
    hint_numerators: list[int] | None = None,
    threshold: Fraction | None = None,
) -> tuple[Fraction, Fraction, str, int]:
    require(q >= 1 and (q & 1) == 1, "q must be positive odd")
    if q == 1:
        val = Fraction(1, 17)
        return (val, val, "DECIDED", 0)

    seed_ps = [
        prev_coprime(q // 17, q),
        next_coprime((q + 16) // 17, q),
        prev_coprime((16 * q) // 17, q),
        next_coprime((16 * q + 16) // 17, q),
    ]
    if hint_numerators:
        for hp in hint_numerators:
            if math.gcd(hp, q) == 1:
                seed_ps.append(hp)

    best_hi: Fraction | None = None
    for sp in seed_ps:
        _, fhi, is_zero = min_dist_single_num(q, sp, max_cycle_steps)
        if best_hi is None or fhi < best_hi:
            best_hi = fhi
        if is_zero or best_hi == 0:
            return (Fraction(0, 1), Fraction(0, 1), "DECIDED", 0)
    require(best_hi is not None, "empty seed_ps")

    closed_min_lo = best_hi
    heap: list[tuple[Fraction, int, int]] = []

    def process_cylinder(k: int, a_val: int) -> None:
        nonlocal best_hi, closed_min_lo
        if best_hi == 0:
            return
        pow256 = 1 << (8 * k)
        den_k = 17 * pow256
        num_l = q * (17 * a_val + 1)
        num_u = q * (17 * a_val + 16)
        p_start = (num_l + den_k - 1) // den_k
        p_end = num_u // den_k

        if p_end - p_start <= enum_span:
            for p_cand in range(p_start, p_end + 1):
                if math.gcd(p_cand, q) == 1:
                    r_shifted = (p_cand << (8 * k)) - q * a_val
                    flo, fhi, is_zero = min_dist_single_num(q, r_shifted, max_cycle_steps)
                    flo_s = flo / pow256
                    fhi_s = fhi / pow256
                    if fhi_s < best_hi:
                        best_hi = fhi_s
                    if flo_s < closed_min_lo:
                        closed_min_lo = flo_s
                    if is_zero or best_hi == 0:
                        best_hi = Fraction(0, 1)
                        closed_min_lo = Fraction(0, 1)
                        return
            p_minus = prev_coprime(p_start - 1, q)
            val_minus = Fraction(num_l - p_minus * den_k, den_k)
            if val_minus < best_hi:
                best_hi = val_minus
            if val_minus < closed_min_lo:
                closed_min_lo = val_minus

            p_plus = next_coprime(p_end + 1, q)
            val_plus = Fraction(p_plus * den_k - num_u, den_k)
            if val_plus < best_hi:
                best_hi = val_plus
            if val_plus < closed_min_lo:
                closed_min_lo = val_plus
            return

        p_first = next_coprime(p_start, q)
        if p_first > p_end:
            p_minus = prev_coprime(p_start - 1, q)
            val_minus = Fraction(num_l - p_minus * den_k, den_k)
            val_plus = Fraction(p_first * den_k - num_u, den_k)
            val_min = val_minus if val_minus <= val_plus else val_plus
            if val_min < best_hi:
                best_hi = val_min
            if val_min < closed_min_lo:
                closed_min_lo = val_min
            return

        r_first = (p_first << (8 * k)) - q * a_val
        _, fhi_first, is_zero = min_dist_single_num(q, r_first, max_cycle_steps)
        fhi_first_s = fhi_first / pow256
        if fhi_first_s < best_hi:
            best_hi = fhi_first_s
        if is_zero or best_hi == 0:
            best_hi = Fraction(0, 1)
            closed_min_lo = Fraction(0, 1)
            return
        heapq.heappush(heap, (Fraction(0, 1), k, a_val))

    process_cylinder(0, 0)
    nodes_expanded = 0
    while heap and nodes_expanded < max_nodes:
        if best_hi == 0:
            heap.clear()
            break
        lb, k, a_val = heapq.heappop(heap)
        if lb >= best_hi:
            heap.clear()
            break
        nodes_expanded += 1
        process_cylinder(k + 1, (a_val << 8) + 15)
        process_cylinder(k + 1, (a_val << 8) + 240)

    if best_hi == 0:
        d_lo = Fraction(0, 1)
        d_hi = Fraction(0, 1)
    elif not heap:
        d_lo = closed_min_lo
        d_hi = best_hi
    else:
        d_lo = closed_min_lo if closed_min_lo <= heap[0][0] else heap[0][0]
        d_hi = best_hi

    status = classify_enclosure_vs_threshold(d_lo, d_hi, threshold)
    return (d_lo, d_hi, status, nodes_expanded)


def certified_cf_convergents(lo: Fraction, hi: Fraction, max_terms: int = 80) -> list[tuple[int, int]]:
    require(lo <= hi, "lo > hi")
    a_list: list[int] = []
    cur_lo, cur_hi = lo, hi
    for _ in range(max_terms):
        fl_lo = cur_lo.numerator // cur_lo.denominator
        fl_hi = cur_hi.numerator // cur_hi.denominator
        if fl_lo != fl_hi:
            break
        a_list.append(fl_lo)
        rem_lo = cur_lo - fl_lo
        rem_hi = cur_hi - fl_hi
        if rem_lo == 0 or rem_hi == 0:
            break
        cur_lo, cur_hi = Fraction(1, 1) / rem_hi, Fraction(1, 1) / rem_lo

    convs: list[tuple[int, int]] = []
    u_prev, u_cur = 1, a_list[0]
    q_prev, q_cur = 0, 1
    convs.append((u_cur, q_cur))
    for a in a_list[1:]:
        u_prev, u_cur = u_cur, a * u_cur + u_prev
        q_prev, q_cur = q_cur, a * q_cur + q_prev
        convs.append((u_cur, q_cur))
    return convs


def poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0, 1)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] += ai * bj
    return out


def poly_pow(base: list[Fraction], exp: int) -> list[Fraction]:
    res = [Fraction(1, 1)]
    cur = base[:]
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul(res, cur)
        e >>= 1
        if e:
            cur = poly_mul(cur, cur)
    return res


def poly_divmod(num: list[Fraction], den: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    num = num[:]
    while len(den) > 1 and den[-1] == 0:
        den = den[:-1]
    require(den[-1] != 0, "zero denominator polynomial")
    ddeg = len(den) - 1
    if len(num) - 1 < ddeg:
        return ([Fraction(0, 1)], num)
    q = [Fraction(0, 1)] * (len(num) - ddeg)
    while len(num) - 1 >= ddeg:
        if num[-1] != 0:
            lead = num[-1] / den[-1]
            shift = len(num) - 1 - ddeg
            q[shift] = lead
            for j in range(ddeg + 1):
                num[shift + j] -= lead * den[j]
        num.pop()
    if not num:
        num = [Fraction(0, 1)]
    return (q, num)


def compute_s1b(max_n: int) -> list[tuple[int, int]]:
    out = []
    leg = {0: [Fraction(1, 1)], 1: [Fraction(0, 1), Fraction(1, 1)]}
    for m in range(2, 2 * max_n + 1):
        xp = [Fraction(0, 1)] + leg[m - 1]
        cur = [Fraction(0, 1)] * (m + 1)
        for j, v in enumerate(xp):
            cur[j] += Fraction(2 * m - 1, m) * v
        for j, v in enumerate(leg[m - 2]):
            cur[j] -= Fraction(m - 1, m) * v
        leg[m] = cur
    for n in range(1, max_n + 1):
        poly = [(4 ** n) * c for c in leg[2 * n]]
        q_poly, r_poly = poly_divmod(poly, [Fraction(1, 1), Fraction(0, 1), Fraction(1, 1)])
        require(len(r_poly) == 1 or r_poly[1] == 0, "odd remainder in even Legendre")
        a_rat = r_poly[0]
        b_rat = -sum(c / (j + 1) for j, c in enumerate(q_poly))
        ratio = b_rat / a_rat
        out.append((ratio.numerator, ratio.denominator))
    return out


def compute_s1c(max_n: int) -> list[tuple[int, int]]:
    out = []
    j_tab = {1: (Fraction(1, 1), Fraction(0, 1))}
    for m in range(1, max_n + 2):
        cpi, crat = j_tab[m]
        j_tab[m + 1] = (
            Fraction(2 * m - 1, 2 * m) * cpi,
            Fraction(2 * m - 1, 2 * m) * crat + Fraction(1, 2 * m * (2 ** m)),
        )
    for n in range(1, max_n + 1):
        prod = poly_mul(
            poly_pow([Fraction(-1, 1), Fraction(1, 1)], n),
            poly_pow([Fraction(2, 1), Fraction(-1, 1)], 2 * n),
        )
        cpi_tot = Fraction(0, 1)
        crat_tot = Fraction(0, 1)
        for k, ck in enumerate(prod):
            if ck == 0:
                continue
            power = k - (n + 1)
            if power < 0:
                jp, jr = j_tab[-power]
                cpi_tot += ck * jp
                crat_tot += ck * jr
            else:
                up = poly_pow([Fraction(1, 1), Fraction(1, 1)], power)
                crat_tot += ck * sum(c / (2 * idx + 1) for idx, c in enumerate(up))
        require(cpi_tot != 0, f"S1-C zero pi coeff at n={n}")
        ratio = -crat_tot / cpi_tot
        out.append((ratio.numerator, ratio.denominator))
    return out


def compute_s1d(max_n: int) -> list[tuple[int, int]]:
    out = []
    p_quad = [Fraction(2, 1), Fraction(-2, 1), Fraction(1, 1)]
    p_lin = [Fraction(-1, 1), Fraction(1, 1)]
    for n in range(1, max_n + 1):
        poly = poly_mul(poly_pow(p_quad, 2 * n), poly_pow(p_lin, 2 * n))
        c_res = poly[3 * n]
        require(c_res.denominator == 1, "non-integer residue")
        a_n = int(c_res)
        require(a_n != 0, f"S1-D zero A_n at n={n}")
        b_sum = Fraction(0, 1)
        for m_deg, cm in enumerate(poly):
            if cm == 0 or m_deg == 3 * n:
                continue
            k = m_deg - 3 * n
            if k > 0:
                re, im = 1, 0
                for _ in range(k):
                    re, im = re - im, re + im
                b_sum += cm * Fraction(im, k)
            else:
                mk = -k
                re, im = 1, 0
                for _ in range(mk):
                    re, im = re + im, -re + im
                b_sum += cm * Fraction(im, (-mk) * (2 ** mk))
        ratio = -b_sum / Fraction(a_n, 1)
        out.append((ratio.numerator, ratio.denominator))
    return out


def main() -> None:
    # === PART A: Shifted-Jacobi All-Order Completely Monotone Critical Avoider M_CM(n) ===
    max_n = 880
    p_prec = 4600
    scale = 16 ** p_prec
    pi_lo_i, pi_hi_i = certified_pi_scaled_int(p_prec)
    tau_lo_i, tau_hi_i = certified_tau_scaled_int(p_prec)
    pi_width_units = pi_hi_i - pi_lo_i
    tau_width_units = tau_hi_i - tau_lo_i
    require(pi_width_units == 4602 and tau_width_units == 1, f"unexpected pi/tau enclosure widths: {pi_width_units},{tau_width_units}")
    for bad_lo, bad_hi in ((Fraction(-1, 1), Fraction(1, 1)), (Fraction(0, 1), Fraction(1, 1)), (Fraction(-1, 1), Fraction(0, 1))):
        caught = False
        try:
            certified_abs_bounds_strict_sign(bad_lo, bad_hi, "straddle_unit")
        except AssertionError:
            caught = True
        require(caught, "certified_abs_bounds_strict_sign failed to reject straddle")
    pi_lo = Fraction(pi_lo_i, scale)
    pi_hi = Fraction(pi_hi_i, scale)
    tau_lo = Fraction(tau_lo_i, scale)
    tau_hi = Fraction(tau_hi_i, scale)

    g1_lo, g1_hi = certified_gamma_scaled_int(1, 200)
    g2_lo, g2_hi = certified_gamma_scaled_int(2, 200)
    require(108 * 32 * g2_hi < g1_lo and g1_hi < 109 * 32 * g2_lo, "unexpected I_1 / I_2 bracket")

    L_av = 8
    shift_L = p_prec - L_av
    fl8 = pi_lo_i >> (4 * shift_L)
    require(fl8 == (pi_hi_i >> (4 * shift_L)), "16^8 * pi straddled integer")
    x_lo_i = (fl8 << (4 * shift_L)) + (tau_lo_i >> (4 * L_av))
    x_hi_i = (fl8 << (4 * shift_L)) + ((tau_hi_i + (1 << (4 * L_av)) - 1) >> (4 * L_av))
    rem_lo = x_lo_i - pi_hi_i
    rem_hi = x_hi_i - pi_lo_i
    require(rem_hi < 0, "expected X - pi < 0 at L=8")

    c_num = [0] * (max_n + 1)
    c_den = [1] * (max_n + 1)
    max_gamma_width_units = 0
    for k in range(1, max_n + 1):
        gk_lo, gk_hi = certified_gamma_scaled_int(k, p_prec)
        gw = gk_hi - gk_lo
        if gw > max_gamma_width_units:
            max_gamma_width_units = gw
        require(abs(rem_lo) <= gk_lo and abs(rem_hi) <= gk_lo, f"|rem| > gamma_{k} at k={k}")
        bk = ceil_pow3_ge(872 * (k + 3))
        corners = []
        for r_end in (rem_lo, rem_hi):
            for g_end in (gk_lo, gk_hi):
                num_2 = 2 * bk * r_end + g_end
                den_2 = 2 * g_end
                require(num_2 % den_2 != 0, f"exact half-integer boundary at k={k}")
                corners.append(num_2 // den_2)
        require(min(corners) == max(corners), f"greedy Z[1/3] rounding straddled at k={k}")
        mk = corners[0]
        require(6 * abs(mk) <= 7 * bk, f"|c_k| > 7/6 at k={k}")
        c_num[k] = mk
        c_den[k] = bk
        if mk >= 0:
            sub_lo = (mk * gk_lo) // bk
            sub_hi = (mk * gk_hi + bk - 1) // bk
        else:
            sub_lo = (mk * gk_hi) // bk
            sub_hi = (mk * gk_lo + bk - 1) // bk
        rem_lo = rem_lo - sub_hi
        rem_hi = rem_hi - sub_lo
    require(max_gamma_width_units == 1, f"unexpected gamma enclosure width {max_gamma_width_units}")

    m_cm = [Fraction(0, 1)] * (max_n + 1)
    m_cm[0] = bbp_coeff_rat(0)
    for n in range(1, max_n + 1):
        bn = c_den[n]
        comb_nk = 1
        h_num = 0
        h_den = 1
        for k in range(n, 0, -1):
            scale_3 = bn // c_den[k]
            term_int = c_num[k] * scale_3 * comb_nk
            fk = 8 * n + 8 * k + 17
            h_num = term_int * h_den + h_num
            h_den = h_den * fk
            if k > 1:
                comb_nk = (comb_nk * k) // (n - k + 1)
        base_den = bn * (8 * n + 1) * (8 * n + 9) * (8 * n + 17) * h_den
        m_cm[n] = bbp_coeff_rat(n) + Fraction(h_num, base_den)

    require(m_cm[0] == Fraction(47, 15), "M_CM(0) != 47/15")
    for n in range(max_n + 1):
        require(m_cm[n] > 0, f"M_CM({n}) <= 0")
        require(m_cm[n].denominator % 2 == 1, f"M_CM({n}) even den")

    cur_diff = m_cm[:191]
    for j in range(1, 11):
        nxt_diff = [cur_diff[i] - cur_diff[i + 1] for i in range(len(cur_diff) - 1)]
        require(all(dv > 0 for dv in nxt_diff), f"altDiff order {j} failed positivity")
        cur_diff = nxt_diff
    require(len(cur_diff) == 181, "unexpected altDiff_10 length")

    s_a_cur = bbp_coeff_rat(0)
    s_cm_cur = m_cm[0]
    mcm_gap = 0
    mcm_wall = 0
    mcm_even_ge = 0
    mcm_odd_ge = 0
    for s in range(max_n):
        if s > 0:
            s_a_cur = 16 * s_a_cur + bbp_coeff_rat(s)
            s_cm_cur = 16 * s_cm_cur + m_cm[s]
        require(s_cm_cur.denominator % 2 == 1, f"S_s^(M_CM) even den at s={s}")
        if s == 750:
            tail_s_hi = (16 ** s) * pi_hi - s_a_cur
            tail_sp1_hi = (16 ** (s + 1)) * pi_hi - (16 * s_a_cur + bbp_coeff_rat(s + 1))
            pert_tail_hi = Fraction(1, 46080 * ((s + 1) ** 3)) + Fraction(1, 46080 * ((s + 2) ** 3))
            require(
                tail_s_hi + tail_sp1_hi + pert_tail_hi
                < Fraction(271, 4096) - Fraction(17, 16) * tau_hi,
                "s=750 M_CM tail exceeded supercritical margin",
            )
        if 750 <= s <= 877:
            dv = rat_circle_norm(17 * s_cm_cur + m_cm[s + 1])
            require(dv != Fraction(15, 256) and dv != Fraction(1, 16) and dv != Fraction(271, 4096),
                    "boundary equality on M_CM")
            if Fraction(15, 256) <= dv <= Fraction(1, 16):
                mcm_gap += 1
            if dv >= Fraction(271, 4096):
                mcm_wall += 1
            if dv >= Fraction(15, 256):
                if s % 2 == 0:
                    mcm_even_ge += 1
                else:
                    mcm_odd_ge += 1

    require(mcm_gap == 0 and mcm_wall == 0 and mcm_even_ge == 0 and mcm_odd_ge == 42,
            f"unexpected M_CM supercritical counts: {mcm_even_ge},{mcm_odd_ge},{mcm_gap},{mcm_wall}")
    mcm_coeff_bits_880 = m_cm[880].denominator.bit_length()
    mcm_comb_bits_879 = (17 * s_cm_cur + m_cm[880]).denominator.bit_length()
    mcm_comb_millibits_879 = (1000 * mcm_comb_bits_879) // 879

    # BBP accelerated rational shadow Q_{N, floor(N/2)} * |16^N pi - R_{N, floor(N/2)}^(A)|
    s_partials = [bbp_coeff_rat(0)]
    for n in range(1, 37):
        s_partials.append(16 * s_partials[-1] + bbp_coeff_rat(n))
    shadow_q_err_bits = []
    shadow_prime_checks = 0
    for big_n in range(4, 37, 4):
        k = big_n // 2
        acc = Fraction(0, 1)
        for j in range(k + 1):
            term = math.comb(k, j) * s_partials[big_n - j]
            acc = acc - term if (j & 1) == 1 else acc + term
        r_nk = acc * (Fraction(16, 15) ** k)
        q_den = r_nk.denominator
        require((q_den & 1) == 1, f"even shadow den at N={big_n}")
        # Verify survival of primes 2N + 1 < p <= 4N + 1 with p == 1 (mod 4) (p > 5)
        for p_surv in range(2 * big_n + 3, 4 * big_n + 2, 2):
            if (p_surv & 3) == 1 and p_surv > 5 and is_prime(p_surv):
                require(q_den % p_surv == 0, f"prime {p_surv} did not survive in Q_{{{big_n},{k}}}")
                shadow_prime_checks += 1
        err_lo, err_hi = certified_abs_bounds_strict_sign(
            (16 ** big_n) * pi_lo - r_nk, (16 ** big_n) * pi_hi - r_nk, f"shadow_N_{big_n}"
        )
        # Verify explicit [1/3, 2/3] integral lower bound > (1 / 82944) * (32 / 135)^k
        require(err_lo > Fraction(1, 82944) * (Fraction(32, 135) ** k), f"shadow integral lb failed at N={big_n}")
        prod_lo = q_den * err_lo
        prod_hi = q_den * err_hi
        prod_lo_bits = (prod_lo.numerator // prod_lo.denominator).bit_length()
        prod_hi_bits = (prod_hi.numerator // prod_hi.denominator).bit_length()
        require(prod_lo > 1 and prod_lo_bits == prod_hi_bits, f"shadow Q*|err| bit straddle at N={big_n}")
        shadow_q_err_bits.append((big_n, q_den.bit_length(), prod_lo_bits))
    require(all(shadow_q_err_bits[i][2] < shadow_q_err_bits[i + 1][2] for i in range(len(shadow_q_err_bits) - 1)),
            "BBP shadow Q*|err| not strictly increasing")

    # [m-1/m] Pade elimination on A(n) at z = 1/16 across ALL 1 <= m <= 12
    a_cache = [bbp_coeff_rat(i) for i in range(30)]
    pade_eval_bits = []
    pade_prime_checks = 0
    pade_d_gt_h_count = 0
    pade_form_gt_one_count = 0
    for m_deg in range(1, 13):
        mat = [[a_cache[k - j] for j in range(1, m_deg + 1)] for k in range(m_deg, 2 * m_deg)]
        rhs = [-a_cache[k] for k in range(m_deg, 2 * m_deg)]
        q_tail = solve_linear_system_rat(mat, rhs)
        q_coeffs = [Fraction(1, 1)] + q_tail
        h_m = 1
        for qc in q_coeffs:
            h_m = math.lcm(h_m, qc.denominator)
        for p_test in range(7, 16 * m_deg + 8, 2):
            if not is_prime(p_test):
                continue
            rem8 = p_test & 7
            if rem8 == 1:
                jp = (p_test - 1) // 8
            elif rem8 == 5:
                jp = (p_test - 5) // 8
            else:
                jp = (p_test - 3) // 4
            if m_deg <= jp < 2 * m_deg:
                require(h_m % p_test == 0, f"prime {p_test} (j_p={jp}) did not divide H_{m_deg}")
                pade_prime_checks += 1
        r_coeffs = [
            sum(q_coeffs[j] * a_cache[k - j] for j in range(k + 1))
            for k in range(m_deg)
        ]
        q_val = sum(q_coeffs[j] / (16 ** j) for j in range(m_deg + 1))
        r_val = sum(r_coeffs[k] / (16 ** k) for k in range(m_deg))
        d_eval = math.lcm(q_val.denominator, r_val.denominator)
        err_eval_lo, err_eval_hi = certified_abs_bounds_strict_sign(
            q_val * pi_lo - r_val, q_val * pi_hi - r_val, f"pade_m_{m_deg}"
        )
        require(h_m * (16 ** m_deg) * err_eval_lo > Fraction(h_m, 1024 * (256 ** m_deg)),
                f"Pade lower bound failed at m={m_deg}")
        eval_form_lo = d_eval * err_eval_lo
        eval_form_hi = d_eval * err_eval_hi
        eval_form_lo_bits = (eval_form_lo.numerator // eval_form_lo.denominator).bit_length()
        eval_form_hi_bits = (eval_form_hi.numerator // eval_form_hi.denominator).bit_length()
        require(d_eval > h_m and eval_form_lo > 1 and eval_form_lo_bits == eval_form_hi_bits,
                f"Pade full-range comparison or bit-length straddle failed at m={m_deg}")
        pade_d_gt_h_count += 1
        pade_form_gt_one_count += 1
        if m_deg in (2, 4, 6, 8, 10, 12):
            pade_eval_bits.append((m_deg, h_m.bit_length(), d_eval.bit_length(), eval_form_lo_bits))
    require(pade_d_gt_h_count == 12 and pade_form_gt_one_count == 12, "Pade 1..12 counts mismatch")

    # === PART B: Terminating Exact d_{C_256}(Q) Solver, Independent Oracle & Screen ===
    for fq in (17, 257, 65537):
        dlo, dhi, st, _ = solve_d_c256(fq)
        require(dlo == 0 and dhi == 0 and st == "DECIDED", f"Fermat prime {fq} not exact 0")
    # Verify post-transition cycle check catches minimal period r = 2 at max_cycle_steps = 2 (I3)
    p2_lo, p2_hi, p2_zero = min_dist_single_num(257, 16, max_cycle_steps=2)
    require(p2_lo == 0 and p2_hi == 0 and p2_zero, "period-2 exact zero missed at max_cycle_steps=2")

    d51_lo, d51_hi, st51, _ = solve_d_c256(51)
    require(d51_lo == Fraction(211, 256) and d51_hi == Fraction(211, 256) and st51 == "DECIDED",
            "unexpected d_{C_256}(51)")
    d255_lo, d255_hi, st255, _ = solve_d_c256(255)
    require(d255_lo == Fraction(31, 256) and d255_hi == Fraction(31, 256) and st255 == "DECIDED",
            "unexpected d_{C_256}(255)")

    x_per25 = Fraction(1, 17) + Fraction(225, (256 ** 25) - 1)
    q_per25 = x_per25.denominator
    require((q_per25 & 1) == 1 and q_per25 % 5 == 0 and q_per25 % 25 != 0, "expected v_5(q_per25) == 1")
    f25_lo, f25_hi, f25_zero = min_dist_single_num(q_per25, x_per25.numerator)
    require(f25_lo == 0 and f25_hi == 0 and f25_zero, "period-25 5|Q witness failed exact 0")

    # Distinguish end-to-end capped solver INCONCLUSIVE test from synthetic positive-enclosure classifier test (I2)
    inc_lo, inc_hi, inc_st, _ = solve_d_c256(1001, max_nodes=0, enum_span=0, threshold=Fraction(1, 34))
    require(inc_lo == 0 and inc_hi >= Fraction(1, 34) and inc_st == "INCONCLUSIVE",
            "failed end-to-end capped solver INCONCLUSIVE check")
    require(
        classify_enclosure_vs_threshold(Fraction(1, 40), Fraction(1, 20), Fraction(1, 30)) == "INCONCLUSIVE",
        "failed synthetic positive-enclosure classifier check",
    )

    zero_qs_1001 = []
    p2_lifting_checked = 0
    oracle_checked = 0
    for q_test in range(1, 1002, 2):
        d_lo, d_hi, st, _ = solve_d_c256(q_test)
        require(st == "DECIDED" and d_lo == d_hi, f"not decided on q={q_test}")
        bf_best: Fraction | None = None
        for p_test in range(0, q_test + 1):
            if math.gcd(p_test, q_test) == 1:
                flo, fhi, _ = min_dist_single_num(q_test, p_test)
                require(flo == fhi, "bf not exact")
                if bf_best is None or flo < bf_best:
                    bf_best = flo
        require(d_lo == bf_best, f"mismatch on q={q_test}")
        if q_test <= 301:
            o_lo, o_hi = independent_depth_oracle_d_c256(q_test, depth=3)
            require(o_lo <= d_lo <= o_hi, f"independent depth-3 oracle disagreed at q={q_test}: {d_lo} not in [{o_lo},{o_hi}]")
            oracle_checked += 1
        if d_lo == 0:
            zero_qs_1001.append(q_test)
        ord_q = mult_order_256(q_test)
        if d_lo > 0:
            require(d_lo >= Fraction(1, 17 * (256 ** ord_q)), f"finite-state floor failed at q={q_test}")
        p_div = 3
        tmp = q_test
        while p_div * p_div <= tmp:
            if tmp % (p_div * p_div) == 0:
                if ord_q > mult_order_256(q_test // p_div):
                    require(d_lo > 0, f"p^2 lifting obstruction violated at q={q_test}, p={p_div}")
                    p2_lifting_checked += 1
            while tmp % p_div == 0:
                tmp //= p_div
            p_div += 2
    require(zero_qs_1001 == [17, 257] and oracle_checked == 151, "unexpected small-Q audit counts")

    h_lcm17 = 1
    for i in range(1, 18):
        odd_i, _ = odd_part_and_v2(i)
        h_lcm17 = math.lcm(h_lcm17, odd_i)
    require(h_lcm17 == 765765, f"unexpected h_lcm17={h_lcm17}")
    r_adv = ((256 ** 19) - 1) // 255
    require(math.gcd(r_adv, 34 * 15 * h_lcm17) == 1, "r_adv not coprime to 34*15*H")
    inv_target_mod_r = mod_inv(15 * (h_lcm17 // 17), r_adv)
    u_mod_r = (inv_target_mod_r * mod_inv(17, r_adv)) % r_adv
    if (u_mod_r & 1) == 0:
        u_mod_r += r_adv
    l_adv = 17 * u_mod_r
    q_adv = h_lcm17 * l_adv
    require((q_adv & 1) == 1 and q_adv % h_lcm17 == 0 and q_adv % (17 * 17) == 0, "q_adv divisibility failed")
    p_adv_num = (r_adv + 15) * (q_adv // 17) - 1
    require(p_adv_num % r_adv == 0, "p_adv not integral")
    p_adv = p_adv_num // r_adv
    require(math.gcd(p_adv, q_adv) == 1, "gcd(p_adv, q_adv) != 1")
    x_adv = Fraction(r_adv + 15, 17 * r_adv)
    x_adv_lo, x_adv_hi, x_adv_zero = min_dist_single_num(x_adv.denominator, x_adv.numerator)
    require(x_adv_lo == 0 and x_adv_hi == 0 and x_adv_zero, "x_adv not in C_256")
    require(abs(q_adv * x_adv - p_adv) == Fraction(1, r_adv) and (q_adv ** 4) < (r_adv ** 5),
            "adversarial witness check failed")

    theta_pi_lo, theta_pi_hi = pi_lo / 4, pi_hi / 4
    s1b = compute_s1b(20)
    s1c = compute_s1c(18)
    s1d = compute_s1d(24)

    def filter_cf_by_qbits(lo: Fraction, hi: Fraction, max_qbits: int = 96) -> list[tuple[int, int]]:
        raw = certified_cf_convergents(lo, hi, 110)
        out = []
        for u_n, q_n in raw:
            odd_q, _ = odd_part_and_v2(q_n)
            if odd_q.bit_length() <= max_qbits:
                out.append((u_n, q_n))
            else:
                break
        return out

    cf_pi = filter_cf_by_qbits(theta_pi_lo, theta_pi_hi, 96)
    cf_imp2 = filter_cf_by_qbits(tau_lo / 4, tau_hi / 4, 96)
    x2_lo = 16 * tau_lo - ((16 * tau_lo).numerator // (16 * tau_lo).denominator)
    x2_hi = 16 * tau_hi - ((16 * tau_hi).numerator // (16 * tau_hi).denominator)
    cf_shift1 = filter_cf_by_qbits(x2_lo / 4, x2_hi / 4, 96)
    t8_lo = (Fraction(fl8, 1) + tau_lo) / (4 * (16 ** 8))
    t8_hi = (Fraction(fl8, 1) + tau_hi) / (4 * (16 ** 8))
    cf_l8 = filter_cf_by_qbits(t8_lo, t8_hi, 96)

    shift_L16 = p_prec - 16
    fl16 = pi_lo_i >> (4 * shift_L16)
    require(fl16 == (pi_hi_i >> (4 * shift_L16)), "16^16 * pi straddled integer")
    t16_lo = (Fraction(fl16, 1) + tau_lo) / (4 * (16 ** 16))
    t16_hi = (Fraction(fl16, 1) + tau_hi) / (4 * (16 ** 16))
    cf_l16 = filter_cf_by_qbits(t16_lo, t16_hi, 96)

    def eval_seq(
        seq: list[tuple[int, int]],
        t_lo: Fraction,
        t_hi: Fraction,
        max_nodes: int = 16384,
        ceiling_mult: int | None = None,
    ) -> tuple[dict[str, int], list[dict[str, object]]]:
        decided = 0
        exact_closed = 0
        inconc = 0
        zero_hits = 0
        max_ratio_lo_bits = 0
        max_q_bits = 0
        last_ratio_lo_bits = 0
        rows: list[dict[str, object]] = []
        for idx, (u_n, q_n) in enumerate(seq, start=1):
            odd_q, a_n = odd_part_and_v2(q_n)
            e_abs_lo, e_abs_hi = certified_abs_bounds_strict_sign(
                q_n * t_lo - u_n, q_n * t_hi - u_n, f"row_{idx}"
            )
            hints = []
            for n_shift in (0, 1, 2, 8, 16):
                if 4 * n_shift + 2 >= a_n and 4 * n_shift + 2 - a_n <= 75:
                    r_n = 4 * n_shift + 2 - a_n
                    fl_x = ((16 ** n_shift) * 4 * t_lo).numerator // ((16 ** n_shift) * 4 * t_lo).denominator
                    hints.append((u_n << r_n) - odd_q * fl_x)
            d_lo, d_hi, st, _ = solve_d_c256(
                odd_q, max_nodes=max_nodes, hint_numerators=hints, threshold=128 * e_abs_hi
            )
            if st == "DECIDED":
                decided += 1
            else:
                inconc += 1
            if d_lo == d_hi:
                exact_closed += 1
                if d_lo == 0:
                    zero_hits += 1
            if ceiling_mult is not None:
                require(d_hi <= ceiling_mult * e_abs_lo, f"violated avoiding ceiling {ceiling_mult}")
            r_lo = d_lo / e_abs_hi
            r_lo_bits = (r_lo.numerator // r_lo.denominator).bit_length()
            if r_lo_bits > max_ratio_lo_bits:
                max_ratio_lo_bits = r_lo_bits
            if odd_q.bit_length() > max_q_bits:
                max_q_bits = odd_q.bit_length()
            last_ratio_lo_bits = r_lo_bits
            rows.append({
                "row": idx,
                "q_bits": odd_q.bit_length(),
                "st": st,
                "exact": d_lo == d_hi,
                "r_lo_bits": r_lo_bits,
                "d_hi_lt_e_lo": d_hi < e_abs_lo,
                "e_lo_gt_one": e_abs_lo > Fraction(1, 1),
            })
        return (
            {
                "len": len(seq),
                "decided": decided,
                "exact": exact_closed,
                "inconc": inconc,
                "zeros": zero_hits,
                "max_q_bits": max_q_bits,
                "max_r_bits": max_ratio_lo_bits,
                "last_r_bits": last_ratio_lo_bits,
            },
            rows,
        )

    res_s1b, rows_s1b = eval_seq(s1b, theta_pi_lo, theta_pi_hi, 16384)
    res_s1c, rows_s1c = eval_seq(s1c, theta_pi_lo, theta_pi_hi, 16384)
    res_s1d, rows_s1d = eval_seq(s1d, theta_pi_lo, theta_pi_hi, 16384)
    res_cf_pi, _ = eval_seq(cf_pi, theta_pi_lo, theta_pi_hi, 32768)
    res_imp2, _ = eval_seq(cf_imp2, tau_lo / 4, tau_hi / 4, 32768, ceiling_mult=128)
    res_shift1, _ = eval_seq(cf_shift1, x2_lo / 4, x2_hi / 4, 32768, ceiling_mult=128)
    res_l8, rows_l8 = eval_seq(cf_l8, t8_lo, t8_hi, 32768, ceiling_mult=4 * (16 ** 8))
    res_l16, rows_l16 = eval_seq(cf_l16, t16_lo, t16_hi, 32768, ceiling_mult=4 * (16 ** 16))

    # Row-specific assertions for D7, D8, Q3
    require(all(bool(r["d_hi_lt_e_lo"]) for r in rows_s1b[5:]) and all(bool(r["e_lo_gt_one"]) for r in rows_s1b[11:]),
            "S1-B rows 6..20 failed certified d_hi/|e|_lo < 1 or rows 12..20 |e|_lo > 1")
    s1c_e_gt_1_rows = [int(r["row"]) for r in rows_s1c if bool(r["e_lo_gt_one"])]
    s1c_unclosed_rows = [int(r["row"]) for r in rows_s1c if not bool(r["exact"])]
    require(
        all(bool(r["d_hi_lt_e_lo"]) for r in rows_s1c[12:])
        and s1c_e_gt_1_rows == [11, 13, 14, 16, 18]
        and s1c_unclosed_rows == [16, 17, 18],
        "S1-C rows 13..18 / unclosed [16, 17, 18] mismatch",
    )
    require(all(r["st"] == "DECIDED" and int(r["q_bits"]) <= 113 for r in rows_s1d[:14]),
            "S1-D rows 1..14 not all DECIDED <= 113 bits")
    require(rows_s1d[11]["r_lo_bits"] == 21 and rows_s1d[13]["q_bits"] == 113 and rows_s1d[13]["r_lo_bits"] == 19,
            "S1-D row 12 / row 14 values mismatch")
    require(all(r["st"] == "INCONCLUSIVE" and 124 <= int(r["q_bits"]) <= 200 for r in rows_s1d[14:]),
            "S1-D rows 15..24 capped suffix mismatch")
    require(len(rows_l8[:22]) == 22 and all(int(r["q_bits"]) <= 32 for r in rows_l8[:22]),
            "CTRL-4a pre-delay rows 1..22 mismatch")
    require(len(rows_l8[22:]) == 26 and all(33 <= int(r["q_bits"]) <= 95 and 30 <= int(r["r_lo_bits"]) <= 34 for r in rows_l8[22:]),
            "CTRL-4a post-delay 26 rows 23..48 mismatch")
    l16_post = [r for r in rows_l16 if int(r["q_bits"]) >= 65]
    require(len(l16_post) >= 10 and all(int(r["r_lo_bits"]) <= 66 for r in l16_post),
            "CTRL-4b L=16 post-delay rows mismatch")

    e0_hi = tau_hi / (4 * (16 ** 11663))
    e0_lo = tau_lo / (4 * (16 ** 11663))
    d1_lo, d1_hi, _, _ = solve_d_c256(1)
    ctrl3_r0_lo = d1_lo / e0_hi
    ctrl3_r0_bits = (ctrl3_r0_lo.numerator // ctrl3_r0_lo.denominator).bit_length()
    require(ctrl3_r0_lo > 16 ** 11662 and d1_hi <= 4 * (16 ** 11663) * e0_lo, "CTRL-3 12/1 check failed")

    require(res_s1d["decided"] == 14 and res_s1d["inconc"] == 10 and res_s1d["max_r_bits"] == 21,
            f"unexpected S1-D summary: {res_s1d}")
    require(res_cf_pi["inconc"] == 0 and res_cf_pi["max_r_bits"] >= 80,
            f"unexpected CF(pi/4) summary: {res_cf_pi}")
    require(res_imp2["inconc"] == 0 and res_imp2["max_r_bits"] <= 7 and res_imp2["zeros"] >= 4,
            f"unexpected IMP-2 summary: {res_imp2}")
    require(res_shift1["inconc"] == 0 and res_shift1["max_r_bits"] <= 7 and res_shift1["zeros"] >= 4,
            f"unexpected SHIFT-1 summary: {res_shift1}")
    require(res_l8["inconc"] == 0 and res_l8["max_r_bits"] == 34 and res_l8["last_r_bits"] <= 34,
            f"unexpected CTRL-4a L=8 summary: {res_l8}")
    require(res_l16["inconc"] == 0 and res_l16["max_r_bits"] <= 66 and res_l16["last_r_bits"] <= 66,
            f"unexpected CTRL-4b L=16 summary: {res_l16}")

    print("CYCLE13_PROBE_V5_STATUS=PASS")
    print(f"PART_A_WIDTH_UNITS_16_NEG_4600=pi:{pi_width_units},tau:{tau_width_units},gamma_max:{max_gamma_width_units} I1_I2_BRACKET=(108,109) GREEDY_Z13_CERTIFIED_1_880=True ALTDIFF_POS_J0_10_N0_180=True")
    print(f"PART_A_MCM_750_877=even_ge:{mcm_even_ge},odd_ge:{mcm_odd_ge},gap:{mcm_gap},wall:{mcm_wall},coeff_den_bits_880:{mcm_coeff_bits_880},comb_den_bits_879:{mcm_comb_bits_879},comb_millibits_879:{mcm_comb_millibits_879}")
    print(f"PART_A_BBP_ACCEL_SHADOW=prime_survival_checks:{shadow_prime_checks},lo_hi_bits_eq:9/9,q_err_bits:{shadow_q_err_bits}")
    print(f"PART_A_PADE_EVAL_1_12=prime_survival_checks:{pade_prime_checks},d_gt_h_all_12:{pade_d_gt_h_count}/12,form_gt_1_all_12:{pade_form_gt_one_count}/12,lo_hi_bits_eq:12/12,samples:{pade_eval_bits}")
    print(f"PART_B_SOLVER_VALIDATION=bf_odd_1_1001:501/501,indep_depth3_oracle_1_301:{oracle_checked}/151,per2_step2_zero:True,zero_qs_1001:{zero_qs_1001},d_51:211/256,d_255:31/256,fermat_zeros:[17, 257, 65537]")
    print(f"PART_B_SMOOTH_AND_ADV_LCM=per25_v5_1_zero:True,p2_lifting_checks_1_1001:{p2_lifting_checked},adv_lcm17_q_bits:{q_adv.bit_length()},adv_r_bits:{r_adv.bit_length()},adv_exp_gt_4_div_5:True")
    print(f"PART_B_PI_S1B={res_s1b} rows6_20_dhi_lt_elo=True,rows12_20_elo_gt_1=True")
    print(f"PART_B_PI_S1C={res_s1c} unclosed_rows={s1c_unclosed_rows},rows13_18_dhi_lt_elo=True,elo_gt_1_rows={s1c_e_gt_1_rows}")
    print(f"PART_B_PI_S1D={res_s1d} row12_rbits=21,row14_qbits_rbits=(113,19),rows15_24_inconc_qbits=[124..200]")
    print(f"PART_B_PI_CF_LE96B={res_cf_pi}")
    print(f"PART_B_CTRL1_IMP2_M0={res_imp2}")
    print(f"PART_B_CTRL2_SHIFT1_M1={res_shift1}")
    print(f"PART_B_CTRL3_DIPOLE_M11663=u0_12_div_1_ratio_bits:{ctrl3_r0_bits},gt_16_pow_11662:True,le_4_16_pow_11663:True")
    print(f"PART_B_CTRL4A_DELAY_L8_M8={res_l8} pre22_le32b_post26_33_95b_rbits_30_34=True")
    print(f"PART_B_CTRL4B_M3_L16_M16={res_l16} post_ge65b_count={len(l16_post)}_all_le66b=True")


if __name__ == "__main__":
    main()
```

```text
CYCLE13_PROBE_V5_STATUS=PASS
PART_A_WIDTH_UNITS_16_NEG_4600=pi:4602,tau:1,gamma_max:1 I1_I2_BRACKET=(108,109) GREEDY_Z13_CERTIFIED_1_880=True ALTDIFF_POS_J0_10_N0_180=True
PART_A_MCM_750_877=even_ge:0,odd_ge:42,gap:0,wall:0,coeff_den_bits_880:11792,comb_den_bits_879:16545,comb_millibits_879:18822
PART_A_BBP_ACCEL_SHADOW=prime_survival_checks:37,lo_hi_bits_eq:9/9,q_err_bits:[(4, 44, 33), (8, 79, 63), (12, 130, 110), (16, 169, 145), (20, 214, 186), (24, 252, 220), (28, 281, 246), (32, 320, 280), (36, 368, 324)]
PART_A_PADE_EVAL_1_12=prime_survival_checks:103,d_gt_h_all_12:12/12,form_gt_1_all_12:12/12,lo_hi_bits_eq:12/12,samples:[(2, 44, 64, 39), (4, 165, 207, 158), (6, 310, 378, 305), (8, 539, 634, 537), (10, 847, 955, 834), (12, 1264, 1402, 1257)]
PART_B_SOLVER_VALIDATION=bf_odd_1_1001:501/501,indep_depth3_oracle_1_301:151/151,per2_step2_zero:True,zero_qs_1001:[17, 257],d_51:211/256,d_255:31/256,fermat_zeros:[17, 257, 65537]
PART_B_SMOOTH_AND_ADV_LCM=per25_v5_1_zero:True,p2_lifting_checks_1_1001:77,adv_lcm17_q_bits:169,adv_r_bits:145,adv_exp_gt_4_div_5:True
PART_B_PI_S1B={'len': 20, 'decided': 20, 'exact': 20, 'inconc': 0, 'zeros': 0, 'max_q_bits': 113, 'max_r_bits': 4, 'last_r_bits': 0} rows6_20_dhi_lt_elo=True,rows12_20_elo_gt_1=True
PART_B_PI_S1C={'len': 18, 'decided': 18, 'exact': 15, 'inconc': 0, 'zeros': 0, 'max_q_bits': 136, 'max_r_bits': 10, 'last_r_bits': 0} unclosed_rows=[16, 17, 18],rows13_18_dhi_lt_elo=True,elo_gt_1_rows=[11, 13, 14, 16, 18]
PART_B_PI_S1D={'len': 24, 'decided': 14, 'exact': 14, 'inconc': 10, 'zeros': 0, 'max_q_bits': 200, 'max_r_bits': 21, 'last_r_bits': 0} row12_rbits=21,row14_qbits_rbits=(113,19),rows15_24_inconc_qbits=[124..200]
PART_B_PI_CF_LE96B={'len': 62, 'decided': 62, 'exact': 62, 'inconc': 0, 'zeros': 0, 'max_q_bits': 96, 'max_r_bits': 87, 'last_r_bits': 87}
PART_B_CTRL1_IMP2_M0={'len': 53, 'decided': 53, 'exact': 53, 'inconc': 0, 'zeros': 5, 'max_q_bits': 96, 'max_r_bits': 7, 'last_r_bits': 1}
PART_B_CTRL2_SHIFT1_M1={'len': 59, 'decided': 59, 'exact': 59, 'inconc': 0, 'zeros': 7, 'max_q_bits': 96, 'max_r_bits': 6, 'last_r_bits': 6}
PART_B_CTRL3_DIPOLE_M11663=u0_12_div_1_ratio_bits:46654,gt_16_pow_11662:True,le_4_16_pow_11663:True
PART_B_CTRL4A_DELAY_L8_M8={'len': 48, 'decided': 48, 'exact': 48, 'inconc': 0, 'zeros': 0, 'max_q_bits': 95, 'max_r_bits': 34, 'last_r_bits': 30} pre22_le32b_post26_33_95b_rbits_30_34=True
PART_B_CTRL4B_M3_L16_M16={'len': 46, 'decided': 46, 'exact': 46, 'inconc': 0, 'zeros': 0, 'max_q_bits': 93, 'max_r_bits': 66, 'last_r_bits': 64} post_ge65b_count=11_all_le66b=True
```


---

## 10. Research Cycle 14 8-channel Hermite-Pade interpolation, quasipolynomial carry-complexity bound, `(S1-D)` rigorous exponent, and dyadic-window `Gate 2` obstruction (2026-12-26 UTC)

Executing the pre-committed Cycle 14 `K = 2` (`~80% Core / ~20% #2 Scout`) `Gate 0`–`Gate 2` portfolio ahead of Cycle 15's scheduled Strategy Review & Level `2.5` Basis-Point Audit (`0` Lean files modified; timed research wall-clock split `33.64` min Core [`73.1%`] vs. `12.40` min `#2` Scout [`26.9%`] across `46.04` min from `14:29:25Z` to `15:15:27Z`), Carbon first derived the 8-channel radix-$16$ period matrix and 2-dimensional pure-$\pi$ subspace, canonical off-diagonal / 2-channel Type I / closed-form 4-channel Type II Simultaneous Padé evaluations, the $M_{\mathrm{dyad}}$ vs. $M(0) = 47/15$ rational-moment dichotomy, `(S1-D)` 2-integrality and Frobenius prime-gap cancellation, and the exact primitive depth-$k$ carry-exclusion solver `exact_min_prim_carry(Q, k)`, freezing the pre-consultation probe `/tmp/pi-m4-cycle14-probes-20261226/cycle14_probe_v1.py` (`24,642` bytes, SHA-256 `8195f2e65cfde34052111253dc7151c2520a97e47d855eee73efd80d4563fc30`, receipt `receipt_v1.txt` `1,576` bytes, SHA-256 `9d600799315bdabd1ba61b341572ae6837b61cbe576e31c3bbc60520d7a6755a`) and provisional assessment (`scratch/cycle14_carbon_provisional.md`, `7,158` bytes, SHA-256 `e064a527f8105f371696aaf587a53876f27e07b09586083291d9b827cd7936e1`). Carbon then consulted an unprimed read-only `gpt-6.3-astra` exploration helper (`01a2b2d7-1dc0-7bd0-91b1-bc4eaaca29e4`, `/tmp/pi-m4-cycle14-astra-explore-20261226/prompt.md` `5,662` bytes, SHA-256 `c345a9615a18470e46c01d41dcf66f0838393f806780162a53c4ee5f49d3be61`; `response.md` `42,205` bytes, SHA-256 `1a109cca75f57d3aee1942ac0559dafc011ccf6a13a918558fc7b9e4fdd610b4`, `0` tool calls) with Carbon's empirical numbers, closed-form Type II polynomials, and provisional assessment withheld, audited every returned proof step on paper, and verified and froze `/tmp/pi-m4-cycle14-probes-20261226/cycle14_probe_v5.py` (`45,835` bytes, SHA-256 `bacb989514ed295c7c3775d77683667355cafcb0cc682d55d097133f1847c449`, receipt `receipt_v5.txt` `1,923` bytes, SHA-256 `2efe3a9d86bdef6d41984c0a244f051663d85dafdb761b9fad2ced2b90ab860b`; superseding initial-review `v2` `cycle14_probe_v2.py` [`38,000` bytes, SHA-256 `b59f682d9fdc5bf0a989840e9b01f98d12369ff12e9ea2307524fc9e058367cd`, receipt `receipt_v2.txt` `1,625` bytes, SHA-256 `85879e4aeeed7ebf9c78954108a2d32fcda5e8d043782d111247efa77ebb5acf`], Focused Recheck 1 `v3` `cycle14_probe_v3.py` [`43,263` bytes, SHA-256 `ede4dd0a210b4ae734a2555cbd58685785ed30ecce39480483bd81072274e4af`, receipt `receipt_v3.txt` `1,829` bytes, SHA-256 `2cc398afa66544efa1d562d3e7b37d211cecd013412b72d1b2cddd21a45f105e`], and Focused Recheck 2 `v4` `cycle14_probe_v4.py` [`45,384` bytes, SHA-256 `7f05622caa94d8e44d37e9a1caa17d0f99b6bbf3716b67090578457e607b04ec`, receipt `receipt_v4.txt` `1,905` bytes, SHA-256 `9b02853501b472bb918b1a15e86467d7fa8ba5b64f55da835510c7ce13fc3f3e`]). **No Lean files were modified in Cycle 14, and universal visitation `V`, `H(Real.pi)`, cofinal supercritical BBP exceedance, M4, and `PiHexadecimalDisjunctivity` all remain open.**

### 10.1 Core (`~80%`, `Gate 0`–`Gate 2`): 8-channel BBP pure-$\pi$ subspace, canonical Hermite-Pade finite evaluations vs. unrestricted 8-channel interpolation, and quasipolynomial carry-complexity bound

1. **8-channel BBP radix-$16$ period matrix, 2-dimensional pure-$\pi$ kernel, and unrestricted 8-channel period-preserving interpolation (`cycle14_probe_v5.py` Parts A1–A2; Carbon + Astra `01a2b2d7` §1; `D3`, `D4`, `D11`, `D14`, `I8`):**
   - *8-channel period matrix and formal 2D pure-$\pi$ subspace:* Factoring $16 - x^8 = (2 - x^2)(2 + x^2)(x^2 - 2x + 2)(x^2 + 2x + 2)$ over $\mathbb{R}[x]$, each radix-$16$ channel integral $I_r := \int_0^1 \frac{16 x^r}{16 - x^8}\,dx = \int_0^1 \frac{x^r}{1 - x^8/16}\,dx = \sum_{n=0}^{\infty} \frac{16^{-n}}{8n + r + 1} =: \Phi_{r + 1}(1 / 16)$ ($0 \le r \le 7$) expands by exact partial fractions over the 7 real periods
     $$\Pi := \left(\pi,\; \arctan 2,\; \frac{\arctan(1/\sqrt{2})}{\sqrt{2}},\; \log 2,\; \log 3,\; \log 5,\; \frac{\log(1 + \sqrt{2})}{\sqrt{2}}\right)$$
     with zero rational constant term (since $\deg(16 x^r) = r < 8$). Across $0 \le r \le 7$, the $6 \times 8$ rational matrix of coefficients of the $6$ non-$\pi$ periods has **exact $\mathbb{Q}$-rank $6$** (`non_pi_rank:6` verified in `cycle14_probe_v5.py`), so its right nullspace—the space of polynomials $K(x) = \sum_{r=0}^7 c_r x^r \in \mathbb{Q}[x]_{\le 7}$ whose formal partial-fraction decomposition annihilates all $6$ non-$\pi$ period rows—has **exact dimension $2$**, spanned by
     $$K_A(x) := 4 - 2x^3 - x^4 - x^5 \quad (\text{BBP } F_A(1/16) = \pi), \qquad K_B(x) := 4x + 2x^2 + 2x^3 - \frac{1}{2}x^6 \quad \left(F_B(1/16) := \sum_{n=0}^{\infty} B(n) 16^{-n} = \pi\right),$$
     where $B(n) := \frac{4}{8n+2} + \frac{2}{8n+3} + \frac{2}{8n+4} - \frac{1}{2(8n+7)}$. Adding the two pure-$\pi$ generators gives the exact polynomial bridge to `(S1-D)`:
     $$2 K_A(x) + 2 K_B(x) = 8 + 8x + 4x^2 - 2x^4 - 2x^5 - x^6 = (4 - x^4)(x^2 + 2x + 2) = \frac{16 - x^8}{x^2 - 2x + 2}, \qquad \int_0^1 \frac{dx}{x^2 - 2x + 2} = \frac{\pi}{4}.$$
     *(Note: dimension $2$ above is an exact $\mathbb{Q}$-linear-algebra identity on the $7 \times 8$ partial-fraction period matrix; algebraic multi-channel eliminations require formal annihilation of the $6$ non-$\pi$ period coordinates without invoking unproved transcendental independence beyond the Baker logarithmic rank results in [`m4-logarithmic-constraints.md`](m4-logarithmic-constraints.md).)*
   - *Scalar invariance, canonical Padé finite evaluations, and closed-form 4-channel Type II Simultaneous Padé properties at $z = 1/16$ (`D3`, `D4`, `D11`, `D14`, `I8`):*
     1. In scalar $t = x^8$ ($F_A(z)$ alone), any polynomial multiplier $P(x^8)$ is $\langle\zeta_8\rangle$-invariant, whereas the root $1 + i$ of $x^2 - 2x + 2$ satisfies $(1 + i)^8 = 16$, so $(x^2 - 2x + 2) \mid P(x^8) \iff P(16) = 0$ (collapsing $Q(1/16) = 0$).
     2. In `cycle14_probe_v5.py` Part A2 (all entries certified with strict same-sign enclosures and matching floored lower/upper integer bit-lengths), finite post-evaluation reduced linear forms $\lvert Q_{\mathrm{red}}\pi - P_{\mathrm{red}}\rvert$ exceed $1$ and grow rapidly across the evaluated ranges (`D11`): (i) off-diagonal `[L / m]` Padé on $F_A(1/16)$ across all `9 / 9` tested pairs $(L, m) \in \{(4,4), (8,4), (16,4), (24,4), (6,6), (12,6), (24,6), (8,8), (16,8)\}$ (`167` to `849` bits); (ii) 2-channel Type I Hermite–Padé $P_A(z) F_A(z) + P_B(z) F_B(z) - R(z) = O(z^{3m + 2})$ (`P_A(1/16) + P_B(1/16)` scaling $\pi$) across `m = 1..6` (`\operatorname{bit\_length}(H_{\mathrm{lcm}})` growing from `97` to `1,276` bits, and $\lvert Q_{\mathrm{red}}\pi - P_{\mathrm{red}}\rvert$ from `82` to `1,238` bits); and (iii) **closed-form 4-channel Type II Simultaneous Padé** on $(\Phi_1, \Phi_4, \Phi_5, \Phi_6)$ ($Q_d(z) = \sum_{j=0}^{4d} q_{d, j} z^j$, $\deg Q_d = 4d$, $[z^k]\bigl(Q_d(z)\Phi_r(z)\bigr) = 0$ for all $4d \le k < 5d$ and $r \in \{1, 4, 5, 6\}$, with associated Padé numerator $R_d(z) := \sum_{n=0}^{4d - 1}\bigl(\sum_{j=0}^n q_{d, j} A(n - j)\bigr) z^n$), where partial-fraction expansion of the auxiliary rational function $\mathcal{A}_d(u) := \prod_{k=4d}^{5d-1}\bigl((8u+8k+1)(8u+8k+5)(4u+4k+3)(2u+2k+1)\bigr)/\prod_{j=0}^{4d}(u + j)$ (`D3`) yields
        $$q_{d, j} = (-1)^j \binom{4d}{j} \prod_{k = 4d}^{5d - 1} \frac{\bigl(8(k - j) + 1\bigr)\bigl(8(k - j) + 5\bigr)\bigl(4(k - j) + 3\bigr)\bigl(2(k - j) + 1\bigr)}{(8k + 1)(8k + 5)(4k + 3)(2k + 1)} \qquad (0 \le j \le 4d).$$
        On paper, for every $d \ge 1$:
        - *(a) Linear $O(d)$ logarithmic pre-evaluation denominator bound $\log H_{4d} = O(d)$ (`D4`):* Let $D_d := \prod_{k=4d}^{5d-1}(8k+1)(8k+5)(4k+3)(2k+1)$ (strictly odd) and $H_{4d} := \operatorname{lcm}_{0 \le j \le 4d}\operatorname{den}(q_{d, j})$. Note that the stronger divisibility claim $H_{4d} \mid \operatorname{lcm}(1, \dots, 40d - 3)$ is **false** (`D4`: at $d = 84, j = 29, p = 73$, $\binom{336}{29} \not\equiv 0 \pmod{73}$ while the denominator progression $[336, 419]$ carries two more factors of $73$ than the numerator progression $[307, 390]$, giving $v_{73}(q_{84, 29}) = -2$ with $73^2 = 5329 > 3357 = 40d - 3$; verified in `cycle14_probe_v5.py`). Instead, for each fixed $j$, each of the four shifted numerator products $\prod_{k=4d}^{5d-1}(8(k-j)+1)$, $\prod_{k=4d}^{5d-1}(8(k-j)+5)$, $\prod_{k=4d}^{5d-1}(4(k-j)+3)$, and $\prod_{k=4d}^{5d-1}(2(k-j)+1)$ consists of $d$ consecutive nonzero odd terms of an arithmetic progression whose step is a power of $2$ ($8, 8, 4, 2$). Because multiplication by $2^s$ permutes residue classes modulo every odd prime power $p^e$, each of the four products contains at least $\lfloor d / p^e \rfloor$ multiples of $p^e$ and is therefore divisible by $\operatorname{odd}(d!)$. Hence **$H_{4d} \mid \frac{D_d}{\operatorname{odd}(d!)^4}$ for every $d \ge 1$** (`odd_dfac4_div_all7:True` verified across $1 \le d \le 7$ in `cycle14_probe_v5.py`); using $D_d < (320{,}000\,d^4)^d$ and $\operatorname{odd}(d!) > 2^{-d}(d/e)^d = (d/(2e))^d$ yields $H_{4d} < \bigl(320{,}000(2e)^4\bigr)^d < 2^{29 d}$, so $\log H_{4d} < 29 d \log 2 = O(d)$ (`17 -> 133` bits across $d = 1..7$).
        - *(b) Self-contained interior root bound $(15/16)^{4d} < Q_d(1/16) < 1$ (`D3`, `I8`):* For $P_d(t) := \sum_{j=0}^{4d} q_{d, j} t^{4d - j}$ (monic of degree $4d$), writing $k = 4d + h$ ($0 \le h < d$) gives $\int_0^1 P_d(t)\,t^{h + r/8 - 1}\,dt = 8\sum_{j=0}^{4d} \frac{q_{d, j}}{8(4d + h - j) + r} = 0$ for all **$0 \le h < d$** and $r \in \{1, 4, 5, 6\}$ (`D3`: integrable since $h + r/8 - 1 \ge -7/8 > -1$). Substituting $t = x^8$ ($dt = 8 x^7\,dx$) transforms these $4d$ orthogonality relations into $\int_0^1 P_d(x^8)\,x^{8h + r - 1}\,dx = 0$ against the $4d$ ordinary monomials $\{x^{e_\nu}\}_{\nu=0}^{4d-1} := \{x^{8h + r - 1} : 0 \le h < d,\; r \in \{1, 4, 5, 6\}\}$ of distinct nonnegative integer degrees $0 \le e_0 < \dots < e_{4d - 1}$ (`I8`). If $P_d(t)$ had only $m < 4d$ odd-multiplicity roots $0 < t_1 < \dots < t_m < 1$ in $(0, 1)$, then $P_d(x^8)$ would change sign on $(0, 1)$ exclusively at the $m$ points $x_i := t_i^{1/8}$ ($1 \le i \le m$). Choosing a nontrivial linear combination $S(x) := \sum_{\nu=0}^m c_\nu x^{e_\nu}$ satisfying $S(x_i) = 0$ for $1 \le i \le m$ ($m$ homogeneous linear equations in $m + 1$ unknowns), ordinary polynomial Descartes' rule of signs on $(0, \infty)$ bounds the number of positive roots of $S$ (counted with multiplicity) by $m$, so $x_1, \dots, x_m$ are **all** positive roots of $S$ and each is simple. Thus $P_d(x^8) S(x)$ is nonzero a.e. and never changes sign on $(0, 1)$, contradicting $\int_0^1 P_d(x^8) S(x)\,dx = 0$ (cf. also P. Borwein & T. Erdélyi, *Polynomials and Polynomial Inequalities*, Springer, 1995, §3.1; primary print pages not cached in-repo). Hence $P_d(t)$ has all $4d$ roots strictly inside $(0, 1)$, proving **$(15/16)^{4d} < Q_d(1/16) = 16^{-4d} P_d(16) < 1$ unconditionally for all $d \ge 1$**.
        - *(c) Conditional post-evaluation prime survival & finite $d = 1..7$ evaluations (`D11`, `D14`, `D19`):* Every prime $16d + 1 < p \le 32d - 3$ with $p \equiv 1 \pmod 4$ ($p > 5$) satisfies $p \nmid H_{4d}$ (since $8k + 5 > 8k + 1 \ge 32d + 1 > p$, $2k + 1 \le 10d - 1 < p$, and $4k + 3 \in [16d + 3, 20d - 1] < 2p$ has $4k + 3 \equiv 3 \not\equiv 1 \pmod 4$) and divides $\operatorname{den}(A(m))$ on $0 \le m \le 4d - 1$ at a unique index $m_p \in [2d, 4d - 1]$, surviving in $Q_{\mathrm{red}, d} := \operatorname{den}(R_d(1/16)/Q_d(1/16))$ whenever the truncated prefix satisfies $\sum_{j=0}^{4d - 1 - m_p} q_{d, j} 16^{-j} \not\equiv 0 \pmod p$ (automatic at $m_p = 4d - 1$ where the prefix is $q_{d, 0} = 1$; in `cycle14_probe_v5.py`, `prefix_and_prime_surv_pairs:38_distinct_primes:18` directly verifies **both** unique-index truncated-prefix nonvanishing modulo $p$ and final reduced-denominator survival $p \nmid H_{4d} \land p \mid Q_{\mathrm{red}, d}$ across all `38` eligible `(d, p)` degree–prime pairs—covering `18` distinct primes—for $1 \le d \le 7$, `D14`, `D19`, where $\lvert Q_{\mathrm{red}, d}\pi - P_{\mathrm{red}, d}\rvert$ grows across $d = 1..7$ from `26` to `206` bits without claiming an unconditional all-$d$ post-evaluation reduced-form divergence theorem).
   - *Unrestricted 8-channel period-preserving Type I interpolation theorem refuting a universal post-evaluation reduced-denominator barrier (Astra `01a2b2d7` §1.2, audited on paper & verified at $m = 1, 2$ in `cycle14_probe_v5.py` Part A1):*
     Let $E(x) := \frac{1 - x^8/16}{x^2 - 2x + 2} = \frac{1}{16}(4 - x^4)(x^2 + 2x + 2) \in \mathbb{Q}[x]$ ($\deg E = 6$, $\int_0^1 \frac{E(x)}{1 - x^8/16}\,dx = \frac{\pi}{4}$). For any $P(x) = \sum_{j=0}^{8m + 7} p_j x^j \in \mathbb{Q}[x]$ ($m \ge 1$), setting $\mathcal{L}_P(z) := \int_0^1 \frac{P(x)}{1 - z x^8}\,dx = \sum_{k \ge 0} z^k \int_0^1 x^{8k} P(x)\,dx$ and $Q_r(z) := \sum_{i=0}^m p_{8i + r - 1} z^{m - i}$ ($1 \le r \le 8$, $\deg Q_r \le m$) yields the exact 8-channel Type I identity
     $$z^m \mathcal{L}_P(z) = \sum_{r = 1}^8 Q_r(z)\Phi_r(z) - R(z), \qquad R(z) := \sum_{r = 1}^8 \sum_{i = 1}^m p_{8i + r - 1} z^{m - i} \sum_{h = 0}^{i - 1} \frac{z^h}{8h + r} \in \mathbb{Q}[z] \quad (\deg R \le m - 1).$$
     For **every** $m \ge 1$ and **every** $(a, b) \in \mathbb{Q}^2$, substitute the period-preserving ansatz $P(x) := a E(x) + (1 - x^8/16) T(x)$ with $T(x) = \sum_{i=0}^{8m - 1} t_i x^i \in \mathbb{Q}[x]_{\le 8m - 1}$ ($\deg P \le 8m + 7$):
     1. At $z = 1/16$, $(1 - x^8/16)$ cancels identically on $T(x)$, so $\mathcal{L}_P(1/16) = a\frac{\pi}{4} + \int_0^1 T(x)\,dx$ **automatically annihilates all $6$ non-$\pi$ periods**.
     2. Writing $I_k(T) := \int_0^1 x^{8k} T(x)\,dx$, the $8m$ linear conditions $\int_0^1 T(x)\,dx = b$ and $\int_0^1 x^{8k} P(x)\,dx = 0$ ($0 \le k \le 8m - 2$) are equivalent via $I_k(T) - \frac{1}{16} I_{k+1}(T) = -a\int_0^1 x^{8k} E(x)\,dx$ to the $(8m) \times (8m)$ Cauchy moment system $\sum_{i=0}^{8m - 1} \frac{t_i}{8k + i + 1} = s_k$ ($0 \le k \le 8m - 1$) with $s_0 := b$ and $s_{k+1} := 16(s_k + a\int_0^1 x^{8k} E(x)\,dx)$. Since $x_k = 8k$ are pairwise distinct, $y_i = i + 1$ are pairwise distinct, and $x_k + y_i \ge 1 > 0$, Cauchy's determinant $\det\bigl(\frac{1}{x_k + y_i}\bigr) = \frac{\prod_{k < k'}(x_{k'} - x_k)\prod_{i < i'}(y_{i'} - y_i)}{\prod_{k, i}(x_k + y_i)} \neq 0$ guarantees a **unique** solution $T \in \mathbb{Q}[x]_{\le 8m - 1}$.
     3. Then $\mathcal{L}_P(z) = O(z^{8m - 1})$ gives $\sum_{r=1}^8 Q_r(z)\Phi_r(z) - R(z) = O(z^{9m - 1})$, while at $z = 1/16$ one has $\sum_{r=1}^8 Q_r(1/16)\Phi_r(1/16) = \frac{a}{16^m}\cdot \frac{\pi}{4}$ and $R(1/16) = -\frac{b}{16^m}$. Taking $(a, b) = (q, -u)$ for any rational approximation $u / q$ to $\pi / 4$ embeds $4u / q$ into arbitrarily high Hermite–Padé vanishing order $9m - 1$ with exact post-evaluation reduced recovery (`cycle14_probe_v5.py` verifies $(q, u) = (452, 355)$ recovering $355 / 113$ with `0` leakage across all $6$ non-$\pi$ periods at $m = 1, 2$). Thus **no universal post-evaluation reduced-denominator barrier based solely on multi-channel Type I vanishing order and non-$\pi$ period cancellation exists without restricting the polynomial/ansatz class**.

2. **Complete rational carry classification, periodic rational critical avoiders, bounded-degree rational-moment dichotomy, and unconditional quasipolynomial recurrent-word complexity bound (`cycle14_probe_v5.py` Part A3; Carbon + Astra `01a2b2d7` §2; `D2`, `D5`, `D9`, `D10`, `D13`, `I1`, `I2`, `I4`, `I5`, `I7`, `I10`, `Q1`):**
   Let $\mathcal{K}(X)$ denote the all-$k$ aligned carry-block system $\forall k \ge 1,\; \exists S_k \in \mathbb{N},\; \forall j \ge 0,\; \lVert(16^\ell + 1) 16^{S_k + j 2^k} X\rVert_{\mathbb{R}/\mathbb{Z}} \le 16^{-\ell}$ ($\ell := 2^{k-1}$).
   - *Complete rational carry classification ($\mathcal{K}(X) \iff X \in \mathbb{Z}[1/2]$ for $X \in \mathbb{Q}$) vs. self-contained periodic rational critical-avoider equivalence (`D10`, `I1`, `I10`, `Q1`):*
     1. If $X = a / 2^m \in \mathbb{Z}[1/2]$, taking $S_k \ge \lceil m / 4 \rceil$ makes $16^{S_k + j 2^k} X \in \mathbb{Z}$ (`norm = 0`). Conversely, if $X = P / (2^a Q) \in \mathbb{Q}$ with $a \ge 0$, $Q \ge 1$ odd, $\gcd(P, 2^a Q) = 1$, and $Q > 1$, choose $k_0 \ge 1$ so $\ell_0 := 2^{k_0 - 1}$ satisfies $16^{\ell_0} > Q$. For $j$ large enough that $4(S_{k_0} + j 2^{k_0}) \ge a$, $16^{S_{k_0} + j 2^{k_0}} X = P' / Q$ with $\gcd(P', Q) = 1$, so $\lVert(16^{\ell_0} + 1) P' / Q\rVert_{\mathbb{R}/\mathbb{Z}} \in Q^{-1}\mathbb{Z} \cap [0, 16^{-\ell_0}] = \{0\}$, forcing $Q \mid (16^{\ell_0} + 1)$. Repeating at scale $k_0 + 1$ ($\ell_1 = 2\ell_0$, $16^{2\ell_0} > Q$) forces $Q \mid (16^{2\ell_0} + 1)$; since $16^{2\ell_0} + 1 = (16^{\ell_0} + 1)(16^{\ell_0} - 1) + 2$ and $Q$ is odd, $Q \mid \gcd(16^{\ell_0} + 1, 2) = 1$ (contradiction). Hence **for $X \in \mathbb{Q}$, $\mathcal{K}(X) \iff X \in \mathbb{Z}[1/2]$**.
     2. In contrast (explaining why `irrational_critical_avoidance_aligned_carry_le` in [`ThueMorseThreshold.lean`](../PiDisjunctivity/BBP/ThueMorseThreshold.lean) requires `Irrational x`), a rational $X \in \mathbb{Q}$ eventually avoids the open critical interval `Set.Ioo τ_TM (1 - τ_TM)` iff either $X \in \mathbb{Z}[1/2]$ ($\operatorname{fract}(16^n X) = 0$ eventually, represented symbolically at $s = 0$ by both $0^\infty = \mu^0(0)^\infty$ and $\mathrm{F}^\infty = \mu^0(1)^\infty$) or $X \in \mathbb{Q} \setminus \mathbb{Z}[1/2]$ has an eventually periodic `{0, F}` hexadecimal expansion whose periodic binary `{0, 1}` tail $w$ is a **cyclic shift of $\mu^s(0)^\infty$ for some $s \ge 1$** (`I1`, `Q1`):
        - *Self-contained periodic descent:* For $X \in \mathbb{Q} \setminus \mathbb{Z}[1/2]$, $\operatorname{fract}(16^n X) \in (0, 1)$ is eventually purely periodic of minimal period $p \ge 1$; avoiding $(\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$ ($\tau_{\mathrm{TM}} \notin \mathbb{Q}$) forces a purely periodic binary `{0, 1}` tail $w$ of minimal period $p \ge 2$ (`0 -> hex 0`, `1 -> hex 15`) satisfying `SatisfiesTMLexBound` ($w(n) = 0 \implies \sigma^n(w) <_{\mathrm{lex}} t$; $w(n) = 1 \implies \overline{\sigma^n(w)} <_{\mathrm{lex}} t$). Because $p \ge 2$, $w$ is nonconstant, so some $m_0$ has $w(m_0 + 1) \neq w(m_0)$. If $w(n + 1) \neq w(n)$ for all $n \ge m_0 + 1$, periodicity from index $0$ yields $w \in \{(01)^\infty, (10)^\infty\}$ ($s = 1$). Otherwise some $p_0 \ge m_0 + 1$ satisfies $w(p_0) = w(p_0 + 1)$; applying `aligned_pairs_opposite_after_doublet` (`ThueMorseThreshold.lean` line 941, whose hypotheses are solely `IsBinWord w`, `SatisfiesTMLexBound w`, and `w (m₀ + 1) ≠ w m₀`, with **no** aperiodicity premise, `I10`, `Q1`) gives $w(S + 2j) \neq w(S + 2j + 1)$ for all $j \ge 0$ ($S := p_0 + 1$). Shifting by any even multiple $2 m p \ge S$ extends opposite-pair alignment globally to $w(r + 2j) \neq w(r + 2j + 1)$ for all $j \ge 0$ ($r := S \bmod 2 \in \{0, 1\}$), and $p$ must be even (if $p$ were odd, shifting by $p$ would force $w(1 - r + 2j) \neq w(2 - r + 2j)$ as well, making $w \in \{(01)^\infty, (10)^\infty\}$ of period $2$, contradiction). Hence $\sigma^r(w) = \mu(w^{(1)})$ with $w^{(1)}(j) := w(r + 2j)$ purely periodic of minimal period $p / 2$ satisfying `SatisfiesTMLexBound` (via $\mu(u) \le_{\mathrm{lex}} \mu(t) = t \iff u \le_{\mathrm{lex}} t$), and induction on $p$ reaches $p = 1$ ($w^{(s)} \in \{0^\infty, 1^\infty\}$), proving $w$ is a cyclic shift of $\mu^s(0)^\infty$ ($\mu^s(1)^\infty$ being its $2^{s-1}$-shift for $s \ge 1$).
        - *Self-contained converse (`I1`):* By induction on $s \ge 0$, $u_s := \mu^s(0)^\infty$ satisfies `SatisfiesTMLexBound` ($u_0 = 0^\infty <_{\mathrm{lex}} t$; for $u_{s+1} = \mu(u_s)$, even shifts $\sigma^{2k}(u_{s+1}) = \mu(\sigma^k(u_s))$ preserve `SatisfiesTMLexBound` via $\mu(t) = t$, while at odd shifts $2k + 1$ the $2$-bit block $u_s(k) u_s(k+1) \in \{00, 01, 10, 11\}$ maps to $\{0101, 0110, 1001, 1010\}$, so $\sigma^{2k+1}(u_{s+1})$ starts with `001` or `010` $<_{\mathrm{lex}} 011 = t_{0..2}$ when $u_{s+1}(2k+1) = 0$ and with `101` or `110`—whose complement starts with `010` or `001` $<_{\mathrm{lex}} 011$—when $u_{s+1}(2k+1) = 1$). By shift invariance and strict inequality $u_s \neq t, \bar{t}$, every cyclic shift of $\mu^s(0)^\infty$ ($s \ge 1$) maps under hexadecimal valuation into $(0, \tau_{\mathrm{TM}}) \cup (1 - \tau_{\mathrm{TM}}, 1)$ (`cycle14_probe_v5.py` verifies exact set equality across all $510$ periodic templates of periods $1 \le p \le 8$, including the `16` symbolic period-dividing-`8` words—`14` distinct non-dyadic fractional values for $s \in \{1, 2, 3\}$ plus the two constant encodings $0^8, \mathrm{F}^8$ of $0 \bmod 1$ at $s = 0$, `D10`; e.g. $X = 1/17$ avoids `Ioo τ_TM (1 - τ_TM)` via $(01)^\infty = \mu^1(0)^\infty$ while failing $\mathcal{K}(1/17)$ for all $k \ge 2$).
   - *Bounded-degree Hausdorff rational-moment dichotomy ($M_{\mathrm{dyad}}$ vs. $0 < M(n) \le M(0) = 47/15$ and odd-denominator telescoping exclusion; `D2`, `D5`, `D10`):*
     1. *Without pinning $M(0) = 47/15$ (`D2`, `D10`):* Setting $G(n) := \frac{16}{(8n + 1)(8n + 9)} = 2\bigl(\frac{1}{8n+1} - \frac{1}{8n+9}\bigr) = \frac{1}{4}\int_0^1 t^{n - 7/8}(1 - t)\,dt$, the degree-$3$ sequence $M_{\mathrm{dyad}}(0) := \frac{458}{153}$ and $M_{\mathrm{dyad}}(n) := G(n) - \frac{1}{16} G(n + 1) = \frac{120 n + 271}{(8n + 1)(8n + 9)(8n + 17)}$ ($n \ge 1$) satisfies $G(n) - \frac{1}{16} G(n + 1) = \frac{1}{64}\int_0^1 t^n \cdot t^{-7/8}(1 - t)(16 - t)\,dt$ (zeroth continuous moment $\frac{1}{8}(16 - \frac{17}{9} + \frac{1}{17}) = \frac{271}{153}$) and is therefore the exact moment sequence of the positive Hausdorff measure
        $$d\mu_{\mathrm{dyad}}(t) := \frac{187}{153}\delta_0 + \frac{1}{64} t^{-7/8}(1 - t)(16 - t)\,dt$$
        on $[0, 1]$ (`m_dyad_moments_0_89:True` verified for $0 \le n \le 89$ in `cycle14_probe_v5.py`), yielding all-order strict Hausdorff complete monotonicity, strictly odd denominators, exact BBP leading decay $\frac{15}{64 n^2} + O(n^{-3})$, and exact telescoping sum $\frac{458}{153} + \frac{G(1)}{16} = \frac{458}{153} + \frac{1}{153} = 3 \in \mathbb{Z}$ (`m_dyad_exact_sum3:True` verified via prefix $0..70$ plus exact remainder $16^{-71} G(71)$, satisfying $\mathcal{K}(3)$).
     2. *With $0 < M(n) \le M(0) = 47/15$ pinned (`D5`, `D10`):* First, **unconditionally for any rational telescoping series** $M(n) = F(n) - \frac{1}{16} F(n + 1)$ ($n \ge 1$, $F \in \mathbb{Q}(x)$) with $M(0) \in \mathbb{Z}_{(2)}$ and $M(n) \in \mathbb{Z}_{(2)}$ ($\forall n \ge 1$): $F$ has no pole in $\mathbb{N}_{\ge 1}$ (its largest pole $n_{\max} \in \mathbb{N}_{\ge 1}$ would be a pole of $M$), $\sum_{n \ge 1} M(n) 16^{-n} = \frac{1}{16} F(1)$, and $F(n + 1) = 16(F(n) - M(n))$ gives $v_2(F(n + 1)) \ge \min(v_2(F(n)) + 4,\; 4)$, so $v_2(F(n)) \ge 4$ for all $n \ge n_0$; by $2$-adic continuity of $F$ at $x = 1$ along $1 + 2^j \to 1$ in $\mathbb{Q}_2$, $F(1) \in 16\mathbb{Z}_{(2)}$, proving $X_R := M(0) + \frac{1}{16} F(1) \in \mathbb{Z}_{(2)}$ (strictly odd reduced denominator; without positivity/monotonicity $X_R$ can still be an integer, e.g. $M(0) = 47/15, F(x) = 208/15, M(n) = 13 \implies X_R = 4 \in \mathbb{Z}$, `D5`). Second, **when $0 < M(n) \le M(0) = \frac{47}{15}$ for all $n \ge 1$** (in particular for every positive Hausdorff moment sequence with $M(0) = 47/15$), $\frac{47}{15} < X \le \frac{47}{15}\cdot\frac{16}{15} = \frac{752}{225}$ traps $\{X\} \in (\frac{2}{15}, \frac{77}{225}] \subset (\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$ (`M_nondyad` telescopes exactly to $\frac{47}{15} + \frac{1}{153} = \frac{2402}{765}$, and since $16^6 \equiv 1 \pmod{765}$ while $16^2, 16^3 \not\equiv 1 \pmod{765}$—certifying exact multiplicative order $\operatorname{ord}_{765}(16) = 6$, `I13`—checking $0 \le s < 6$ in `cycle14_probe_v5.py` certifies $\min_{s \in \mathbb{N}} \operatorname{ratCircleNorm}((16^\ell + 1) 16^s \cdot \frac{2402}{765}) = \frac{41}{765} > 16^{-\ell}$ across **all** shifts $s \ge 0$ for $k = 2, 3, 4$, `D10`). For any odd-denominator rational $X \in (\frac{47}{15}, \frac{752}{225}]$, $X \notin \mathbb{Z}$ forces $Q := \operatorname{den}(X) > 1$ odd (violating $\mathcal{K}(X)$) and $\{16^{j \cdot \operatorname{ord}_Q(16)} X\} = \{X\} \in (\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$ for all $j \ge 0$ (violating eventual critical avoidance)—**excluding every odd-denominator rational telescoping series satisfying $0 < M(n) \le M(0) = 47/15$ from both $\mathcal{K}$ and eventual critical avoidance** (leaving open non-telescoping rational sums of Lerch series and irrational sums such as $A(n)$ itself at $\deg V = 4$).
   - *Unconditional quasipolynomial recurrent-word complexity bound for all irrational solutions of $\mathcal{K}(X)$, compared against linear $< 8N$ complexity for actual critical avoidance (`D9`, `D13`, `I2`, `I4`, `I5`, `I7`):*
     Let $X \in \mathbb{R} \setminus \mathbb{Q}$ satisfy $\mathcal{K}(X)$ (with **no** `{0, F}` digit restriction and **no** compatibility assumption across $(S_k)_{k \ge 1}$), let $\{X\} = \sum_{n=1}^{\infty} d_n 16^{-n}$ ($d_n \in \{0, \dots, 15\}$), and let $p_{\mathrm{rec}}(N; X)$ count length-$N$ words occurring infinitely often in $(d_n)_{n \ge 1}$.
     1. *Subblock 3-residue carry lemma (`I2`, `D13`):* At $n_0 = S_k + j 2^k$ ($\ell = 2^{k-1}$), write $\{16^{n_0} X\} = \frac{U + \eta_0}{16^\ell}$ and $\eta_0 = \{16^{n_0 + \ell} X\} = \frac{V + \eta_1}{16^\ell}$ with $U = \sum_{r=1}^\ell d_{n_0 + r} 16^{\ell - r}$, $V = \sum_{r=1}^\ell d_{n_0 + \ell + r} 16^{\ell - r}$, and $\eta_0, \eta_1 \in (0, 1)$ ($X \notin \mathbb{Q}$). Then $(16^\ell + 1)\{16^{n_0} X\} = U + \frac{U + V + \eta_0 + \eta_1}{16^\ell}$ with $0 < \eta_0 + \eta_1 < 2$, so $\lVert(16^\ell + 1) 16^{n_0} X\rVert_{\mathbb{R}/\mathbb{Z}} \le 16^{-\ell}$ forces $U + V = M \cdot 16^\ell - r_0$ for some $M \in \mathbb{Z}$ and $r_0 \in \{0, 1, 2\}$. For **every** contiguous subinterval $[a, b) \subseteq [0, \ell]$ ($0 \le a < b \le \ell$), splitting $U = 16^{\ell - a} U_{\mathrm{pre}} + 16^{\ell - b} U_{\mathrm{mid}} + U_{\mathrm{suf}}$ and $V = 16^{\ell - a} V_{\mathrm{pre}} + 16^{\ell - b} V_{\mathrm{mid}} + V_{\mathrm{suf}}$ ($0 \le U_{\mathrm{suf}}, V_{\mathrm{suf}} \le 16^{\ell - b} - 1$) gives
        $$M \cdot 16^b - 16^{b - a}(U_{\mathrm{pre}} + V_{\mathrm{pre}}) - (U_{\mathrm{mid}} + V_{\mathrm{mid}}) = \frac{U_{\mathrm{suf}} + V_{\mathrm{suf}} + r_0}{16^{\ell - b}} \in \mathbb{Z} \cap [0, 2] = \{0, 1, 2\},$$
        proving $U_{\mathrm{mid}} + V_{\mathrm{mid}} \equiv 0, -1, -2 \pmod{16^{b - a}}$ (`144` checks on $\tau_{\mathrm{TM}}$ plus `2,304` exhaustive $\ell = 2$ integer subblock checks across all five admissible sums $U + V \in \{0, 254, 255, 256, 510\}$ exercising all three proper-subblock residues $\{0, 14, 15\} \bmod 16$ verified in `cycle14_probe_v5.py`, `I2`, `D13`).
     2. *Dyadic-shell cut bound and left-to-right reconstruction (`D9`, `I7`):* Fix $K \ge 1$, $T_K := \max_{1 \le k \le K} S_k$, and any recurrent word $W_0 \dots W_{2^K - 1} = d_{t + 1} \dots d_{t + 2^K}$ occurring at $t \ge T_K$. Because $S_1, \dots, S_K$ are fixed for $(X, K)$ and $2^k \mid 2^K$, the single residue $t \bmod 2^K$ ($2^K$ choices) fixes all $K$ local phases $\phi_k := (S_k - t) \bmod 2^k$. On each dyadic shell $I_m := \{2^{m-1}, \dots, 2^m - 1\}$ ($1 \le m \le K$), define at each scale $k \in \{1, \dots, m\}$ the first-half and second-half residue subsets $A_k := \{n \in I_m : ((n - \phi_k) \bmod 2^k) < 2^{k-1}\}$ and $B_k := I_m \setminus A_k = \{n \in I_m : ((n - \phi_k) \bmod 2^k) \ge 2^{k-1}\}$, initialize the surviving unmarked set at $U_m := I_m$ ($c_m = 1$ contiguous integer component), and inductively for $k = m, m - 1, \dots, 1$ let $d_k$ be the number of maximal contiguous integer components of $U_k \cap B_k$ (newly marked at scale $k$), set $U_{k-1} := U_k \cap A_k$, and let $c_{k-1}$ be the number of maximal contiguous integer components of $U_{k-1}$ (`I7`). Starting from $\lvert U_m\rvert = 2^{m-1} < 2^m$, $U_k$ injects into $\mathbb{Z} / 2^k\mathbb{Z}$ and $U_{k-1} = U_k \cap A_k$ restricts residues modulo $2^k$ to an interval of length $2^{k-1}$ (hence injecting into $\mathbb{Z} / 2^{k-1}\mathbb{Z}$), so traversing $U_k$ encounters at most two cyclic transitions ($A_k \to B_k$ and $B_k \to A_k$), giving $c_{k-1} + d_k \le c_k + 2$. Summing $k = 1, \dots, m$ yields **$c_0 + \sum_{k=1}^m d_k \le c_m + 2m = 2m + 1$** with $\lvert U_0\rvert = c_0 \in \{0, 1\}$ (`mk_cnt + sv_cnt <= 2 * m_sh + 1` and `sv_cnt <= 1` asserted directly across all `1,098` phase vectors for $m = 1..4$ in `cycle14_probe_v5.py`, `D9`). Each marked interval $J = [a_J, b_J] \subseteq B_{k_J} \cap I_m$ satisfies $b_J - a_J + 1 \le 2^{k_J - 1} \le a_J$, placing $[a_J - 2^{k_J - 1}, b_J - 2^{k_J - 1}] \subseteq [0, a_J - 1]$ strictly to the left of $a_J$. Reconstructing pieces in increasing order of left endpoints requires at most $\max(16 \cdot 3^{2m}, 3^{2m+1}) = 16 \cdot 3^{2m}$ choices on shell $I_m$, proving unconditionally for every irrational $X$ satisfying $\mathcal{K}(X)$:
        $$p_{\mathrm{rec}}(2^K; X) \le 2^K \cdot 16^{K + 1} \cdot 3^{K(K + 1)} \quad (\forall K \ge 1), \qquad p_{\mathrm{rec}}(N; X) \le \exp\Bigl(\bigl(\log 3 + o(1)\bigr)(\log_2 N)^2\Bigr).$$
     3. *Comparison with actual critical avoidance (`I4`, `I5`):* To refute the 16-digit carry-block system $\mathcal{K}(\pi)$ directly, it suffices to establish recurrent word growth **exceeding the proved quasipolynomial bound**, namely $\limsup_{N \to \infty} \frac{\log p_{\mathrm{rec}}(N; \pi)}{(\log_2 N)^2} > \log 3$ (`I5`). For the narrower objective of refuting **actual critical avoidance $A(\pi)$**, the already kernel-checked Cycle 10–11 subshift consequence `irrational_critical_avoidance_omega_limit_tmSubshift` ([`ThueMorseSubshift.lean`](../PiDisjunctivity/BBP/ThueMorseSubshift.lean)) places every sufficiently late length-$N$ binary `{0, F}` factor inside `thueMorseBit`—where at depth $k = \lceil \log_2 N \rceil$, any length-$N$ factor ($N \le 2^k$) spans at most two consecutive $\mu^k$-tiles ($4$ ordered tile pairs and $2^k < 2N$ starting offsets), giving the **linear** bound **$p_{\mathrm{rec}}(N; \pi) < 8N$** (`I4`), so even a **superlinear** recurrent-complexity lower bound $\limsup_{N \to \infty} p_{\mathrm{rec}}(N; \pi) / N = \infty$ already suffices to refute $A(\pi)$! (`cycle14_probe_v5.py` also records finite BBP carry exceedances $\operatorname{ratCircleNorm}(S_{s + \ell}^{(A)} + S_s^{(A)}) \ge 16^{-\ell} + 16^{-(\ell + 1)}$ on $16 \le s < 256$ for $k = 1..4$: `216/240`, `239/240`, `240/240`, `240/240`.)

### 10.2 `#2` Scout (`~20%`, `Gate 1` → `Gate 2`): `(S1-D)` guaranteed exponent range `0 < sigma < sigma_*`, controlled `2`-adic subsequence, finite `sigma_n < 1/8` samples, and dyadic-window prescribed-divisor `Gate 2` obstruction

1. **`(S1-D)` guaranteed positive reduced exponent range $0 < \sigma < \sigma_* := \frac{b - c}{a + c} \approx 0.068047$, corner-saddle & $\{2^j, 2^j + 1\}$ reduction, and finite $\sigma_n < 1/8$ samples (`cycle14_probe_v5.py` Part B1; Carbon + Astra `01a2b2d7` §3; `D1`, `D6`, `D7`, `D10`, `D11`, `D12`, `I10`, `Q2`):**
   In `(S1-D)` (Hata 1993, *J. Reine Angew. Math.* **437**, 145–188; primary print pages not cached in-repo), put $f(x) := (x - 1)(x^2 - 2x + 2)$, expand $f(x)^{2n} = \sum_{m=0}^{6n} c_{n, m} x^m \in \mathbb{Z}[x]$, write $d_s := c_{n, 3n + s}$ ($-3n \le s \le 3n$, $A_n := d_0 \neq 0$), and set $J_n := \int_1^{1 + i} \frac{f(x)^{2n}}{x^{3n + 1}}\,dx = \int_0^i g(1 + t)^n\,\frac{dt}{1 + t}$ where $g(1 + t) := \frac{t^2(t^2 + 1)^2}{(1 + t)^3}$. Termwise integration gives $\operatorname{Im} J_n = A_n \frac{\pi}{4} + B_n$ with $B_n := \sum_{-3n \le s \le 3n,\, s \neq 0} d_s \frac{\operatorname{Im}((1 + i)^s)}{s} \in \mathbb{Q}$. Define the reduced fraction $\frac{u_n}{q_n} := -\frac{B_n}{A_n}$ ($\gcd(u_n, q_n) = 1, q_n \ge 1$), its odd denominator part $Q_n := \operatorname{odd}(q_n) = q_n / 2^{v_2(q_n)}$, the reduced linear-form error $e_n := q_n\frac{\pi}{4} - u_n$, and (whenever $Q_n > 1$ and $e_n \neq 0$) the finite odd-denominator exponent $\sigma_n := -\frac{\log\lvert e_n\rvert}{\log Q_n}$ (`D7`).
   - *Exact central-coefficient growth $a = \lim_{n \to \infty} n^{-1}\log\lvert A_n\rvert \approx 4.55634$:* Substituting $x = -s$ ($s > 0$) gives $(-1)^n A_n = [s^0] H(s)^n > 0$, where $H(s) := \frac{(1 + s)^2(s^2 + 2s + 2)^2}{s^3} = \frac{(s^3 + 3s^2 + 4s + 2)^2}{s^3}$ has strictly positive coefficients on every exponent $-3, \dots, 3$ (`(-1)^n A_n >= 28^n` verified across $1 \le n \le 65$). Since $(\log H(e^u))'' > 0$, $H(s)$ has a unique minimum on $(0, \infty)$ at $s_* = r - 1$, where $r \in (2.275, 2.276)$ is the unique real root of $3r^3 - 6r^2 - r - 2 = 0$, with minimum value $\alpha := H(r - 1) = \frac{r^2(r^2 + 1)^2}{(r - 1)^3}$ ($a := \log\alpha \approx 4.55634$). Tilting the 7-point support $\{-3, \dots, 3\}$ at $s_*$ yields a mean-zero span-$1$ lattice probability law whose characteristic function satisfies $\lvert\phi(\theta)\rvert < 1$ on $[-\pi, \pi] \setminus \{0\}$ and $\phi(\theta) = 1 - \frac{1}{2} v \theta^2 + O(\lvert\theta\rvert^3)$ ($v > 0$), giving $\lvert A_n\rvert = \Theta(n^{-1/2}\alpha^n)$ and $\lim_{n \to \infty} n^{-1}\log\lvert A_n\rvert = a$.
   - *Vieta critical-value product, 2-segment contour concavity, and corner-saddle asymptotic $\limsup \lvert\operatorname{Im} J_n\rvert^{1/n} = e^{-b}$ ($b \approx 2.45485$; `D6`, `D12`, `I11`):* The critical points of $g(1 + t)$ with nonzero critical value (`I11`, excluding its double zeros at $t = 0, \pm i$) satisfy $q(t) := 3t^3 + 6t^2 - t + 2 = 0$ (irreducible over $\mathbb{Q}$, as $(q(0), \dots, q(6)) \bmod 7 = (2, 3, 6, 1, 6, 4, 6)$ has no root in $\mathbb{F}_7$, `D12`, verified via `q_mod7_irred:True` in `cycle14_probe_v5.py`), with roots $t_1 = -r$ ($g(1 - r) = -\alpha$) and $t_2, t_3 = w, \bar{w}$ ($w = u + i v$, $u = \frac{r - 2}{2} \in (0.137, 0.138)$, $v = \sqrt{\frac{2}{3r} - u^2} \in (0.523, 0.524)$). Evaluating $q$ at $0, -1, \pm i$ gives $\prod_{j=1}^3 t_j = -\frac{2}{3}$, $\prod_{j=1}^3(1 + t_j) = -\frac{q(-1)}{3} = -2$, and $\prod_{j=1}^3(1 + t_j^2) = \frac{\lvert q(i)\rvert^2}{9} = \frac{32}{9}$, whence $\prod_{j=1}^3 g(1 + t_j) = \frac{(4/9)(1024/81)}{-8} = -\frac{512}{729}$, $\lvert\beta\rvert := \lvert g(1 + w)\rvert = \sqrt{\frac{512}{729\alpha}}$, and $b := -\log\lvert\beta\rvert = \frac{1}{2}\bigl(a + \log\frac{729}{512}\bigr) \approx 2.45485$. Moreover, $\beta \notin \mathbb{R}$ (`D6`, `D12`: since the cubic $q$ has no root in $\mathbb{F}_7$ and is therefore irreducible over $\mathbb{Q}$, $\operatorname{Gal}(\mathbb{Q}(t_1, w, \bar{w})/\mathbb{Q})$ acts transitively on $\{t_1, w, \bar{w}\}$, so $\beta = \bar{\beta} = g(1 + \bar{w})$ would force $\beta = g(1 + t_1) = -\alpha$, contradicting $\lvert\beta\rvert < 1 < 95 < \alpha$). Deforming $[0, i]$ in $\operatorname{Re} t \ge 0$ (crossing no pole) into $0 \to w$ ($t = (\lambda_1 + i)y$, $\lambda_1 = u / v < 0.27$, $0 < y \le v < 0.53$) and $w \to i$ ($t = i + (\mu_1 - i)y$, $\mu_1 = u / (1 - v) < 0.30$, $0 < y \le 1 - v < 0.48$), elementary differentiation of $\log\lvert a_0 + a_1 y\rvert^2$ shows $\log\lvert t\rvert, \log\lvert t - i\rvert, \log\lvert t + i\rvert$ are strictly concave and $\log\lvert 1 + t\rvert$ is strictly convex on both segments; since $g'(1 + w) = 0$, $\lvert g(1 + t)\rvert$ attains its unique maximum $\lvert\beta\rvert = e^{-b}$ on $[0, w] \cup [w, i]$ at $t = w$, giving $\lvert\operatorname{Im} J_n\rvert \le \lvert J_n\rvert = O(n^{-1/2} e^{-b n})$. For the matching corner-saddle expansion (`D6`, `D12`), write $\phi(t) := \log(g(1 + t)/\beta)$ near $t = w$ ($\phi(w) = \phi'(w) = 0$, $\phi''(w) = \frac{q'(w)}{w(w^2+1)(1+w)} \neq 0$) and set $\mathbf{e}_1 := w / \lvert w\rvert$ (incoming parametrization $t = w - s\mathbf{e}_1$ running from $s = \lvert w\rvert$ down to $s = 0$ with $dt = -\mathbf{e}_1\,ds$, so reversing the limits $\int_{\lvert w\rvert}^0 (\cdots)(-\mathbf{e}_1\,ds) = +\mathbf{e}_1\int_0^{\lvert w\rvert} (\cdots)\,ds$ carries factor $+\mathbf{e}_1$, `D12`) and $\mathbf{e}_2 := (i - w)/\lvert i - w\rvert$ (outgoing parametrization $t = w + s\mathbf{e}_2$ running from $s = 0$ to $s = \lvert i - w\rvert$ with $dt = +\mathbf{e}_2\,ds$). Strict quadratic decay along both segments gives $\operatorname{Re}(\phi''(w)\mathbf{e}_1^2) < 0$ and $\operatorname{Re}(\phi''(w)\mathbf{e}_2^2) < 0$, while the Euclidean inner product $(-u^2 + v(1 - v)) / (\lvert w\rvert\,\lvert i - w\rvert) > (0.248 - 0.020)/(\lvert w\rvert\,\lvert i - w\rvert) > 0$ makes the angle between $\mathbf{e}_1$ and $\mathbf{e}_2$ strictly acute ($< \pi / 2$). Choosing the square root $\lambda$ of $-\frac{1}{2}\phi''(w)$ so $z_1 := \lambda\mathbf{e}_1$ lies in the open Gaussian sector $S_+ := \{\lvert\arg z\rvert < \pi / 4\}$ therefore forces $z_2 := \lambda\mathbf{e}_2 \in S_+$ as well (since vectors in $S_+$ and $-S_+$ have angle $> \pi / 2$). Localizing to $0 \le s \le n^{-2/5}$ (outside which strict concavity bounds the tail by $O(e^{-c_0 n^{1/5}})$) and applying Cauchy sector deformation $\int_0^\infty e^{-z_m^2 \tau^2}\,d\tau = \frac{\sqrt{\pi}}{2 z_m}$ ($m \in \{1, 2\}$, where $+\mathbf{e}_m / z_m = 1/\lambda$) adds the two half-Gaussians identically to
     $$J_n = \frac{\beta^n}{\sqrt{n}}\bigl(D + O(n^{-1/2})\bigr), \qquad D := \frac{\sqrt{\pi}}{(1 + w)\lambda} \neq 0.$$
     Because $\beta \notin \mathbb{R}$, $z \mapsto (\operatorname{Im} z, \operatorname{Im}(\beta z))$ is $\mathbb{R}$-invertible, proving that **for all sufficiently large $n$, at least one index $j \in \{n, n + 1\}$ satisfies $\lvert\operatorname{Im} J_j\rvert \gg j^{-1/2} e^{-b j}$**, and hence $\limsup_{n \to \infty} \lvert\operatorname{Im} J_n\rvert^{1/n} = e^{-b}$.
   - *Unconditional $2$-integrality of $B_n$, forced $2^{\lfloor n/2 \rfloor}\Omega_n$ cancellation, and guaranteed positive exponent range $0 < \sigma < \sigma_* := \frac{b - c}{a + c} \approx 0.068047$ (`D1`):* Since $f(x) = x^3 - 3x^2 + 4x - 2$ has $v_2([x^j] f) \ge 1 - j / 2$, every product in $d_s = [x^{3n + s}] f(x)^{2n}$ has $v_2(d_s) \ge \lceil \frac{n - s}{2} \rceil$ (in particular $v_2(A_n) \ge \lceil n / 2 \rceil$). For every $s \in \mathbb{Z}$ with $4 \nmid s$ ($\operatorname{Im}((1 + i)^s) \neq 0$), $v_2(\operatorname{Im}((1 + i)^s)) = \lfloor s / 2 \rfloor$, so $v_2\bigl(d_s\operatorname{Im}((1 + i)^s)\bigr) \ge \lceil\frac{n - s}{2}\rceil + \lfloor\frac{s}{2}\rfloor \ge \lfloor\frac{n}{2}\rfloor$ (and $\ge \lceil\frac{n}{2}\rceil$ when $s$ is even). Because $4 \nmid s \implies v_2(s) \in \{0, 1\}$ ($v_2(s) = 1$ only for $s \equiv 2 \pmod 4$, where $\lceil n / 2 \rceil - 1 = \lfloor (n - 1)/2 \rfloor \ge 0$ for $n \ge 1$), **every $B_n$ ($n \ge 1$) is unconditionally $2$-integral** (`Odd(den(B_n))`, verified `65 / 65` across $1 \le n \le 65$), and with $L_n := \operatorname{lcm}(1, \dots, 3n)$ we have $L_n B_n \in \mathbb{Z}$ and $2^{\lfloor n/2 \rfloor} \mid \gcd(\lvert L_n A_n\rvert, \lvert L_n B_n\rvert)$. Furthermore, for every odd prime $p > \sqrt{3n}$ with $\frac{1}{2} \le \{n / p\} < \frac{2}{3}$ (equivalently $p(3 q_{\mathrm{idx}} + 1) > 6n$ and $p q_{\mathrm{idx}} \le 2n$ for odd $q_{\mathrm{idx}} = 2\lfloor n/p \rfloor + 1$), writing $n = a p + b_0$ ($p \le 2 b_0 < \frac{4}{3} p$) gives $f(x)^{2n} \equiv f(x^p)^{2a + 1} f(x)^{2 b_0 - p} \pmod p$ where $\deg(f(x)^{2 b_0 - p}) = 6 b_0 - 3p < 3 b_0 - p < p$, forcing $p \mid d_s$ whenever $p \mid s$ (including $p \mid A_n$, and cancelling $p^{-1}$ in $s^{-1}$ since $p^2 > 3n \ge \lvert s\rvert$; `297` prime-gap checks $p \nmid \operatorname{den}(B_n)$ verified across $1 \le n \le 65$). Hence $\Omega_n := \prod_{p > \sqrt{3n},\, 1/2 \le \{n/p\} < 2/3} p$ satisfies **$2^{\lfloor n/2 \rfloor}\Omega_n \mid G_n := \gcd(\lvert L_n A_n\rvert, \lvert L_n B_n\rvert)$**. By the prime number theorem ($\log L_n = (3 + o(1))n$) and interval summation,
     $$\frac{\log\Omega_n}{n} \to \omega := \sum_{j = 0}^{\infty}\left(\frac{1}{j + 1/2} - \frac{1}{j + 2/3}\right) = \int_0^1 \frac{6 t^2\,dt}{(1 + t)(t^2 + t + 1)(t^2 - t + 1)} = 2\log 2 - \frac{3}{2}\log 3 + \frac{\pi}{2\sqrt{3}} \approx 0.64528,$$
     giving guaranteed net clearing rate $c := 3 - \omega - \frac{1}{2}\log 2 \approx 2.00815 < b$, reduced denominator $Q_n \le q_n = \frac{L_n\lvert A_n\rvert}{G_n} \le \exp((a + c + o(1))n)$, and reduced error $\lvert e_n\rvert = \frac{L_n\lvert\operatorname{Im} J_n\rvert}{G_n} \le \exp(-(b - c + o(1))n)$, proving **unconditionally for all $n$** (`D1`):
     $$Q_n^{\sigma}\lvert e_n\rvert \longrightarrow 0 \qquad \text{for every } 0 < \sigma < \sigma_* := \frac{b - c}{a + c} \approx 0.068047 \quad \left(\text{in particular at } \sigma = \frac{1}{15} \approx 0.06667 < \sigma_*\right),$$
     while leaving $\sigma \ge \sigma_*$ unproved on the full sequence.
   - *Controlled $2$-adic pairs $\{2^j, 2^j + 1\}$, exponential odd-denominator growth, and finite $\sigma_n < 1/8$ samples (`D1`, `D7`, `D10`, `D11`, `I10`, `Q2`):* Substituting $s = \sqrt{2} z$ writes $\lvert A_n\rvert = 2^{n/2}[z^0] H_*(z)^n$ where $H_*(z) = z^{-3}(1 + \sqrt{2} z)^2(1 + \sqrt{2} z + z^2)^2 \equiv H_0(z) := z^{-3}(1 + z^2)^2 \pmod{\sqrt{2}}$. For $N = 2^j$, $v_2\bigl(\binom{2^j}{l}(\sqrt{2})^l\bigr) = j - v_2(l) + l / 2 \ge j$ ($1 \le l \le 2^j$) while Kummer's binary-carry count gives $v_2([z^0] H_0^N) = v_2\bigl(\binom{2^{j+1}}{2^{j-1}}\bigr) = 2$, proving **$v_2(A_{2^j}) = 2^{j-1} + 2$ for all $j \ge 3$** (`(8, 6), (16, 10), (32, 18), (64, 34)` verified in `cycle14_probe_v5.py`); for $N + 1 = 2^j + 1$, $[z^{\mp 1}] H_0^N = [z^{\mp 3}] H_0^N = 0$ and $v_2([z^{\mp 2}] H_0^N) = v_2\bigl(\binom{2^{j+1}}{2^{j-1} \pm 1}\bigr) \ge j$, while $v_2(([z^0] H_*^N)([z^0] H_*)) = 2 + v_2(28/\sqrt{2}) = \frac{7}{2} < j$ for $j \ge 4$, proving **$v_2(A_{2^j + 1}) = 2^{j-1} + 4$ for all $j \ge 4$** (`(17, 12), (33, 20), (65, 36)` verified; `7` controlled $v_2(A_n)$ checks total alongside `6` reduced-denominator $v_2(q_n) \le \lfloor\log_2(3n)\rfloor + 4$ checks on $n \in \{16, 17, 32, 33, 64, 65\}$, `I10`). Combining **two distinct inputs** (`D7`)—(i) $0 \le v_2(q_n) \le \lfloor\log_2(3n)\rfloor + 4 = O(\log n)$ on **both** members of $\{2^j, 2^j + 1\}$ ($j \ge 4$), and (ii) the consecutive-pair corner-saddle lower bound selecting **at least one favorable member** $n_j \in \{2^j, 2^j + 1\}$ (for all large $j$) with $\lvert\operatorname{Im} J_{n_j}\rvert \gg n_j^{-1/2} e^{-b n_j}$—we obtain $\lvert\frac{\pi}{4} - \frac{u_{n_j}}{q_{n_j}}\rvert = \frac{\lvert\operatorname{Im} J_{n_j}\rvert}{\lvert A_{n_j}\rvert} = \exp(-(a + b + o(1)) n_j)$ (with $G_{n_j}$ cancelling identically). Comparing $n := n_j$ against $m := n_{j - 1}$ ($n = 2m + O(1)$), for large $j$ we have $\lvert\frac{\pi}{4} - \frac{u_n}{q_n}\rvert < \frac{1}{2}\lvert\frac{\pi}{4} - \frac{u_m}{q_m}\rvert$, so $\frac{u_n}{q_n} \neq \frac{u_m}{q_m}$ and $\frac{1}{q_m q_n} \le \lvert\frac{u_m}{q_m} - \frac{u_n}{q_n}\rvert \le 2\exp(-(a + b + o(1)) m)$; using $q_m \le \exp((a + c + o(1)) m)$ and $v_2(q_n) = O(\log n)$ proves **exponential odd-denominator growth** (`D7`):
     $$Q_{n_j} \ge \exp\!\left(\Bigl(\frac{b - c}{2} + o(1)\Bigr) n_j\right) \longrightarrow \infty \qquad \left(\frac{b - c}{2} \approx 0.2233 > 0\right).$$
     Writing $\delta_n := \frac{1}{n}\log\frac{\operatorname{odd}(G_n)}{\Omega_n} \ge 0$, this bounds $a + c - \delta_{n_j} \ge \frac{b - c}{2} + o(1) > 0$ away from zero and yields
     $$\sigma_{n_j} = \frac{b - c + \delta_{n_j} + o(1)}{a + c - \delta_{n_j} + o(1)},$$
     so achieving $\limsup_{j \to \infty} \sigma_{n_j} \ge s$ requires $\limsup_{j \to \infty} \delta_{n_j} \ge \frac{s(a + c) - (b - c)}{1 + s}$ (`> 0.3321` for $s = 1/8$, `> 0.4289` for $s = 1/7$, `> 0.7218` for $s = 1/5$, rounded conservatively downward, `D1`). In `cycle14_probe_v5.py`, pure-integer certifications confirm $Q_n \lvert e_n\rvert^{15} < 1$ ($\sigma_n > 1/15$) across all `10` milestones, invalidate extrapolating Cycle 13's $n \le 14$ finite $\sigma_n > 1/7$ values to an asymptotic exponent above $1/7$ or $1/8$ (`D11`: $\sigma_n > 1/7$ holds at $n \in \{10, 14, 20\}$ plus a transient finite-exponent bump at $n = 32$ [`278`-bit $Q_{32}$], `D10`), and certify **$\sigma_n < 1/7$ at $n \in \{25, 30, 33, 50, 64, 65\}$ and $\sigma_n < 1/8$ at $n \in \{50, 64, 65\}$**—including **both** members of $\{64, 65\}$ (`582`-bit $Q_{64}$ and `601`-bit $Q_{65}$), while preserving asymptotic $\delta_n = o(1)$ and permanent asymptotic $\sigma_n < 1/8$ as open paper questions (`Q2`).

2. **Exact primitive depth-$k$ carry solver and dyadic-window prescribed-divisor `Gate 2` obstruction (`cycle14_probe_v5.py` Part B2; Carbon + Astra `01a2b2d7` §4; `D8`, `D10`, `I3`, `I9`):**
   - *Exact primitive carry solver `exact_min_prim_carry(Q, k)` (`D10`, `I3`, `I9`):* Validates `28 / 28` exact matches against an independent primitive scan over `gcd(P, Q) = 1` in `[-Q, 2Q]` (using neither `prev_coprime` nor `next_coprime`, `I3`) across $Q \in \{3, 15, 17, 51, 255, 257, 289\}$ and $1 \le k \le 4$, independently verifies by direct primitive scan the exact minimum `447406503` at $Q = 1001, k = 4$ and exercises the capped non-exact `"ENCLOSED"` path at $\mathrm{max\_nodes} = 1$ against `447406503` (`I3`, `I9`), confirms the $Q = 289 = 17^2$ primitive ($> 2 \cdot 289$) vs. non-primitive ($17 < 2 \cdot 289$ at $P = 17$) contrast at $k = 3$, and across `(S1-D)` rows $1 \le n \le 14$ asserts `13 / 14` rows exceeding $2 Q_n$ at both $\kappa = 1/5$ and $\kappa = 3/20$ with unique failing row `[(2, 1815, 2, 368)]` (`D10`).
   - *Dyadic-window single-digit-flip counterexample defeating prescribed-divisor-only `Gate 2` criteria (Astra `01a2b2d7` §4.2, verified across $\kappa \in \{1/5, 3/20, 1/8\}$ in `cycle14_probe_v5.py`; `D8`):* Fix any $0 < \kappa < 1$ and set $c_\kappa := \frac{1}{17 \cdot 19 \cdot 65536 \cdot 2^\kappa} > 0$. For any $T \ge 2^{17}$ and **any** odd prescribed divisor $M \le c_\kappa T^{1 - \kappa}$ (occupying up to $\asymp T^{7/8}$ at $\kappa = 1/8$), choose $h \ge 1$ minimally so $b := 256^h \ge 256(2T)^\kappa$ ($b < 256^2(2T)^\kappa$) and flip the $h$-th base-$256$ digit of $1/17 \in C_{256}$ from `15` to `240`:
     $$x_h := \frac{1}{17} + \frac{225}{256^h} = \frac{b + 3825}{17 b} \in C_{256}, \qquad a := b + 3825 \equiv 1 \pmod{17}.$$
     Setting $H := \operatorname{lcm}(M, 17)$ and $m := H / 17$ (both odd), $a m$ is odd, so $a m l \equiv 1 \pmod b$ defines a unique odd residue class $l_0 \bmod b$, and $\frac{T}{H} \ge 19 b$ guarantees at least $18$ consecutive representatives $l \in [\lceil T / H \rceil, \lfloor 2T / H \rfloor]$; when $17 \nmid m$, $a m l \equiv m l \pmod{17}$ runs through all $17$ residues across any $17$ consecutive steps, allowing selection of $l$ with $a m l \not\equiv 1 \pmod{17}$. Then $q := m l$, $Q := 17 q = H l \in [T, 2T]$ (odd, $M \mid Q$, with window-bounded cofactor $\tilde{L} = Q / M \in [T / M, 2T / M]$, where $\tilde{L} \ge c_\kappa^{-1} T^\kappa$, `D8`), and $P := \frac{a q - 1}{b} \in \mathbb{Z}$ satisfy $a q - b P = 1$ ($\gcd(P, q) = 1$) and $17 \nmid P$, hence $\gcd(P, Q) = 1$ and $\lvert Q x_h - P\rvert = 1 / b \ll T^{-\kappa}$. At depth $k := \lceil (1 + \kappa)\log_{256} Q \rceil > h$, $256^k < 256 Q^{1 + \kappa} \le Q b$, so the length-$k$ prefix $W = \frac{256^k - 1}{17} + 225 \cdot 256^{k - h} \in \{15, 240\}_{256}^k$ of $x_h = (W + 1/17)/256^k$ satisfies
     $$\lvert Q W - 256^k P\rvert \le \frac{256^k}{b} + \frac{Q}{17} < \frac{18}{17} Q < 2 Q,$$
     defeating primitive depth-$k$ carry exclusion (`cycle14_probe_v5.py` certifies explicit `97`-bit odd witnesses $Q \in [2^{96}, 2^{97}]$ divisible by $M = \operatorname{odd}(\operatorname{lcm}(1, \dots, 19)) = 14,549,535$ across $\kappa \in \{1/5, 3/20, 1/8\}$). Consequently (`D8`), even for higher-$\sigma$ Hata/Salikhov/Zeilberger–Zudilin period integrals (where an infinite sequence $Q_n \to \infty$ can lie inside §8.3(3)'s zero-density $o(T)$ Farey exceptional set), **arguments knowing only a prescribed odd divisor $M_n \mid Q_n$ ($M_n \le c_\kappa T_n^{1 - \kappa}$) and dyadic size $Q_n \in [T_n, 2 T_n]$ cannot close `Gate 2`**: additional sequence-specific information about the reduced denominators $Q_n$ is required (with modular control of the actual reduced cofactor $L_n' = Q_n / M_n$ retained as a concrete candidate mechanism).

### 10.3 Reproducible frozen Cycle 14 exact-arithmetic probe (`v5`) and execution receipt

- **Frozen script path:** `/tmp/pi-m4-cycle14-probes-20261226/cycle14_probe_v5.py` (`45,835` bytes, SHA-256 `bacb989514ed295c7c3775d77683667355cafcb0cc682d55d097133f1847c449`, 100% `int` / `Fraction` exact arithmetic, `0` floats verified via `ast.walk`, byte-identical stdout under `python3 -W error` and `python3 -W error -O`; superseding pre-consultation `v1` `/tmp/pi-m4-cycle14-probes-20261226/cycle14_probe_v1.py`, `24,642` bytes, SHA-256 `8195f2e65cfde34052111253dc7151c2520a97e47d855eee73efd80d4563fc30`, initial-review `v2` `/tmp/pi-m4-cycle14-probes-20261226/cycle14_probe_v2.py`, `38,000` bytes, SHA-256 `b59f682d9fdc5bf0a989840e9b01f98d12369ff12e9ea2307524fc9e058367cd`, Focused Recheck 1 `v3` `/tmp/pi-m4-cycle14-probes-20261226/cycle14_probe_v3.py`, `43,263` bytes, SHA-256 `ede4dd0a210b4ae734a2555cbd58685785ed30ecce39480483bd81072274e4af`, and Focused Recheck 2 `v4` `/tmp/pi-m4-cycle14-probes-20261226/cycle14_probe_v4.py`, `45,384` bytes, SHA-256 `7f05622caa94d8e44d37e9a1caa17d0f99b6bbf3716b67090578457e607b04ec`).
- **Frozen receipt path:** `/tmp/pi-m4-cycle14-probes-20261226/receipt_v5.txt` (`1,923` bytes, SHA-256 `2efe3a9d86bdef6d41984c0a244f051663d85dafdb761b9fad2ced2b90ab860b`; superseding pre-consultation `receipt_v1.txt`, `1,576` bytes, SHA-256 `9d600799315bdabd1ba61b341572ae6837b61cbe576e31c3bbc60520d7a6755a`, initial-review `receipt_v2.txt`, `1,625` bytes, SHA-256 `85879e4aeeed7ebf9c78954108a2d32fcda5e8d043782d111247efa77ebb5acf`, Focused Recheck 1 `receipt_v3.txt`, `1,829` bytes, SHA-256 `2cc398afa66544efa1d562d3e7b37d211cecd013412b72d1b2cddd21a45f105e`, and Focused Recheck 2 `receipt_v4.txt`, `1,905` bytes, SHA-256 `9b02853501b472bb918b1a15e86467d7fa8ba5b64f55da835510c7ce13fc3f3e`).

```python
#!/usr/bin/env python3
# Copyright (c) 2026 Adam Feuer. All rights reserved.
# SPDX-License-Identifier: MIT
r"""Cycle 14 Core & #2 Scout synthesized exact-arithmetic probe v5 (zero floats, fail-closed on -O).

Tests:
1. Part A — Core (~80%, Gate 0-Gate 2):
   - 8-channel BBP radix-16 period matrix I_r = int_0^1 16 x^r / (16 - x^8) dx (0 <= r <= 7) over
     (pi, atan 2, atan(1/sqrt 2)/sqrt 2, log 2, log 3, log 5, log(1 + sqrt 2)/sqrt 2): verifies
     rank 6 of the 6 non-pi period constraints, exact dimension 2 of the pure-pi subspace modulo
     (16 - x^8) spanned by K_A(x) = 4 - 2x^3 - x^4 - x^5 and 2 K_B(x) = 8x + 4x^2 + 4x^3 - x^6,
     the exact bridge 2 K_A(x) + 2 K_B(x) = (4 - x^4)(x^2 + 2x + 2) = (16 - x^8)/(x^2 - 2x + 2),
     AND Astra 01a2b2d7's period-preserving 8-channel Type I Hermite-Pade interpolation theorem
     P(x) = a E(x) + (1 - x^8/16) T(x) (m = 1, 2) embedding arbitrary rational approximations u/q
     to pi/4 into order O(z^(9m - 1)) with post-evaluation reduced recovery.
   - Scalar/canonical table scale barriers at z = 1/16: off-diagonal [L / m] Pade on F_A(1/16),
     2-channel Type I Hermite-Pade on (F_A(1/16), F_B(1/16)), and closed-form 4-channel Type II
     Simultaneous Pade Q_d(z) (1 <= d <= 7, exact Pochhammer vanishing [z^k](Q_d(z) F_A(z)) == 0
     for 4d <= k < 5d, linear O(d)-bit log H_{4d} via H_{4d} | D_d / odd(d!)^4 < 2^(29d) (plus d=84,j=29,p=73 lcm counterexample), unique-index m_p in [2d, 4d-1], truncated-prefix nonvanishing mod p, and post-evaluation survival across all 38 eligible (d, p) degree-prime pairs (covering 18 distinct primes)
     with 16d + 1 < p <= 32d - 3 and p == 1 (mod 4), and matching floored lower/upper certified integer
     bit-lengths of |Q_red * pi - P_red| > 1).
   - Bounded-degree rational-moment carry-block dichotomy, periodic rational critical-avoider
     classification, dyadic-shell quasipolynomial complexity encoder, & BBP carry-block exceedances:
     verifies M_dyad exact Hausdorff moments (187/153 delta_0 + (1/64) t^(-7/8)(1-t)(16-t) dt on 0..89)
     and exact telescoping sum 3 in Z (via G(n) = 16/((8n+1)(8n+9))) vs. M_nondyad (M_nondyad(0) = 47/15,
     telescoping sum 2402/765 in (47/15, 752/225] \ Z, ord_765(16) = 6 all-shift min norm 41/765 > 16^-ell
     for k = 2..4), verifies across all periods 1 <= p <= 8 (510 templates) that periodic {0, F} words
     avoiding Ioo tau_TM (1 - tau_TM) are exclusively the two constant encodings {0^infty, F^infty} of 0 mod 1
     together with cyclic shifts of mu^s(0)^infty for s in {1, 2, 3} (16 period-dividing-8 symbolic words), verifies c_0 + sum d_k <= 2m + 1
     and c_0 <= 1 across all 1,098 phase vectors (m = 1..4), verifies 144 tau_TM subblock checks plus
     2,304 exhaustive ell = 2 (U + V in {0, 254, 255, 256, 510}) all-three-residue {0, -1, -2} integer subblock checks, and evaluates BBP carry
     exceedances ratCircleNorm(S_{s+ell}^(A) + S_s^(A)) across k = 1..4.
2. Part B — #2 Scout (~20%, Gate 1 -> Gate 2):
   - (S1-D) Hata complex-segment approximations (1 <= n <= 65): verifies (-1)^n A_n >= 28^n > 0,
     2-integrality Odd(den(B_n)) across 1 <= n <= 65, all 297 odd-q Frobenius prime-gap
     cancellations p not | den(B_n) with p^2 > 3n (1 <= n <= 65), Astra 01a2b2d7's controlled 2-adic valuation
     identities v_2(A_{2^j}) == 2^(j - 1) + 2 (j = 3..6: N = 8, 16, 32, 64) and
     v_2(A_{2^j + 1}) == 2^(j - 1) + 4 (j = 4..6: N + 1 = 17, 33, 65; 7 A_n checks + 6 reduced v_2(q_n) checks on 16,17,32,33,64,65 + F_7 cubic irreducibility of 3t^3 + 6t^2 - t + 2), and pure-integer exponent
     certifications showing Q_n |e_n|^15 < 1 (sigma_n > 1/15) across all 10 milestones,
     finite sigma_n > 1/7 at n in {10, 14, 20} (plus a transient finite-exponent bump at n = 32),
     vs. finite sigma_n < 1/7 at n in {25, 30, 33, 50, 64, 65} and sigma_n < 1/8 at
     n in {50, 64, 65} (including both controlled dyadic indices 64 = 2^6 and 65 = 2^6 + 1).
   - Terminating exact branch-and-bound primitive depth-k base-256 carry-exclusion solver
     exact_min_prim_carry(Q, k) (28/28 coprime-scan-independent brute-force validation, independent Q = 1001, k = 4 exact minimum 447406503 + capped ENCLOSED
     verification, Q = 289 contrast, 13/14 (S1-D) rows 1..14 exceeding 2 Q_n with unique
     failing row [(2, 1815, 2, 368)] at kappa in {1/5, 3/20}), AND Astra 01a2b2d7's dyadic-window single-digit-flip counterexample
     x_h = 1/17 + 225/256^h defeating prescribed-divisor carry exclusion Q = M * L_tilde in [T, 2T]
     across kappa in {1/5, 3/20, 1/8} for M = odd(lcm(1..19)) = 14,549,535.
"""

from fractions import Fraction
import heapq
import math


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def rat_circle_norm(q: Fraction) -> Fraction:
    f = q - (q.numerator // q.denominator)
    return f if f <= Fraction(1, 2) else Fraction(1, 1) - f


def thue_morse_bit(n: int) -> int:
    return n.bit_count() & 1


def bbp_coeff_rat(n: int) -> Fraction:
    return (
        Fraction(4, 8 * n + 1)
        - Fraction(2, 8 * n + 4)
        - Fraction(1, 8 * n + 5)
        - Fraction(1, 8 * n + 6)
    )


def second_pi_channel_rat(n: int) -> Fraction:
    return (
        Fraction(4, 8 * n + 2)
        + Fraction(2, 8 * n + 3)
        + Fraction(2, 8 * n + 4)
        - Fraction(1, 2 * (8 * n + 7))
    )


def certified_pi_bounds(p_prec: int) -> tuple[Fraction, Fraction]:
    scale = 16 ** p_prec
    lo_i = 0
    hi_i = 0
    rev = scale
    for k in range(p_prec + 1):
        ak = bbp_coeff_rat(k)
        ns = ak.numerator * rev
        fl = ns // ak.denominator
        lo_i += fl
        hi_i += fl + (0 if ns % ak.denominator == 0 else 1)
        rev //= 16
    hi_i += 1
    return (Fraction(lo_i, scale), Fraction(hi_i, scale))


def certified_tau_bounds(p_prec: int) -> tuple[Fraction, Fraction]:
    scale = 16 ** p_prec
    tau_num = 0
    for j in range(p_prec):
        tau_num = 16 * tau_num + (15 if thue_morse_bit(j) == 1 else 0)
    return (Fraction(tau_num, scale), Fraction(tau_num + 1, scale))


def certified_abs_bounds_strict_sign(lo: Fraction, hi: Fraction, label: str) -> tuple[Fraction, Fraction]:
    require(lo <= hi, f"{label}: lo > hi")
    require((lo > 0 and hi > 0) or (lo < 0 and hi < 0), f"{label}: straddles 0")
    alo, ahi = abs(lo), abs(hi)
    return (alo if alo <= ahi else ahi, ahi if ahi >= alo else alo)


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


def v2_int(n: int) -> int:
    require(n != 0, "v2_int(0) undefined")
    a = abs(n)
    return (a & -a).bit_length() - 1


def poly_mul_int(a: list[int], b: list[int]) -> list[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] += ai * bj
    return out


def poly_pow_int(base: list[int], exp: int) -> list[int]:
    res = [1]
    cur = base[:]
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul_int(res, cur)
        e >>= 1
        if e:
            cur = poly_mul_int(cur, cur)
    return res


def solve_linear_system_rat(mat: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction]:
    n = len(rhs)
    aug = [row[:] + [rhs[i]] for i, row in enumerate(mat)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        require(piv is not None, "singular linear system")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for c in range(col, n + 1):
            aug[col][c] /= pv
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for c in range(col, n + 1):
                    aug[r][c] -= fac * aug[col][c]
    return [aug[i][n] for i in range(n)]


def q_closed_4ch_type2(d: int) -> list[Fraction]:
    m_deg = 4 * d
    out: list[Fraction] = []
    for j in range(m_deg + 1):
        prod = Fraction(math.comb(m_deg, j) * (-1 if (j & 1) else 1), 1)
        for k in range(m_deg, m_deg + d):
            num = (8 * (k - j) + 1) * (8 * (k - j) + 5) * (4 * (k - j) + 3) * (2 * (k - j) + 1)
            den = (8 * k + 1) * (8 * k + 5) * (4 * k + 3) * (2 * k + 1)
            prod *= Fraction(num, den)
        out.append(prod)
    return out


def ext_gcd(a: int, b: int) -> tuple[int, int, int]:
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        return (-old_r, -old_s, -old_t)
    return (old_r, old_s, old_t)


def mod_inv(a: int, m: int) -> int:
    g, x, _ = ext_gcd(a % m, m)
    require(g == 1, "mod_inv non-coprime")
    return x % m


def prev_coprime(p: int, q: int) -> int:
    while math.gcd(p, q) != 1:
        p -= 1
    return p


def next_coprime(p: int, q: int) -> int:
    while math.gcd(p, q) != 1:
        p += 1
    return p


def exact_min_prim_carry(q: int, k: int, max_nodes: int = 32768) -> tuple[int, int, str]:
    """
    Certified enclosure [min_lo, min_hi, status] for
    min_{W in {15, 240}^k, gcd(P, q) = 1} |q * W - 256^k * P|.
    """
    require(q >= 1 and (q & 1) == 1 and k >= 1, "invalid q or k")
    pow256_k = 1 << (8 * k)

    def interval_lb_and_ub(m: int, a_val: int) -> tuple[int, int]:
        r = k - m
        pow_r = 1 << (8 * r)
        require((pow_r - 1) % 17 == 0, "256^r - 1 not divisible by 17")
        t_unit = (pow_r - 1) // 17
        w_lo = a_val * pow_r + t_unit
        w_hi = a_val * pow_r + 16 * t_unit
        qw_lo = q * w_lo
        qw_hi = q * w_hi
        p_start = (qw_lo + pow256_k - 1) // pow256_k
        p_end = qw_hi // pow256_k
        p_in = next_coprime(p_start, q)
        if p_in <= p_end:
            lb = 0
        else:
            p_minus = prev_coprime(p_start - 1, q)
            d_minus = qw_lo - pow256_k * p_minus
            d_plus = pow256_k * p_in - qw_hi
            lb = d_minus if d_minus <= d_plus else d_plus
        if m == k:
            p_fl = qw_lo // pow256_k
            pm = prev_coprime(p_fl, q)
            pp = next_coprime(p_fl + 1, q)
            dm = qw_lo - pow256_k * pm
            dp = pow256_k * pp - qw_lo
            exact = dm if dm <= dp else dp
            return (exact, exact)
        best_end: int | None = None
        for qw_end in (qw_lo, qw_hi):
            pfl = qw_end // pow256_k
            pm = prev_coprime(pfl, q)
            pp = next_coprime(pfl + 1, q)
            de = min(qw_end - pow256_k * pm, pow256_k * pp - qw_end)
            if best_end is None or de < best_end:
                best_end = de
        require(best_end is not None, "missing endpoint bound")
        return (lb, best_end)

    lb0, ub0 = interval_lb_and_ub(0, 0)
    best_hi = ub0
    heap: list[tuple[int, int, int]] = [(lb0, 0, 0)]
    nodes = 0
    while heap and nodes < max_nodes:
        lb, m, a_val = heapq.heappop(heap)
        if lb >= best_hi:
            return (best_hi, best_hi, "EXACT")
        nodes += 1
        for dig in (15, 240):
            nm = m + 1
            na = (a_val << 8) + dig
            clb, cub = interval_lb_and_ub(nm, na)
            if cub < best_hi:
                best_hi = cub
            if nm < k and clb < best_hi:
                heapq.heappush(heap, (clb, nm, na))
    if not heap or heap[0][0] >= best_hi:
        return (best_hi, best_hi, "EXACT")
    return (heap[0][0], best_hi, "ENCLOSED")


def shell_decomposition_counts(m: int, phases: dict[int, int]) -> tuple[int, int]:
    """
    Decomposes dyadic shell I_m = [2^(m-1), 2^m) across scales k = m, m-1, ..., 1 under
    arbitrary offsets phases[k] (mod 2^k), returning (num_marked_intervals, num_surviving_digits).
    """
    surviving_intervals: list[tuple[int, int]] = [(1 << (m - 1), (1 << m) - 1)]
    marked_count = 0
    for k in range(m, 0, -1):
        mod_k = 1 << k
        half_k = 1 << (k - 1)
        sk = phases[k] % mod_k
        # Check pairwise distinctness mod 2^k across all surviving positions
        all_pos = [p for a, b in surviving_intervals for p in range(a, b + 1)]
        require(len({p % mod_k for p in all_pos}) == len(all_pos), "lost mod 2^k distinctness")
        next_surviving: list[tuple[int, int]] = []
        for a, b in surviving_intervals:
            cur_start = a
            cur_second = ((a - sk) % mod_k) >= half_k
            for pos in range(a + 1, b + 1):
                is_sec = ((pos - sk) % mod_k) >= half_k
                if is_sec != cur_second:
                    if cur_second:
                        require(cur_start - half_k >= 0, "negative reference index")
                        marked_count += 1
                    else:
                        next_surviving.append((cur_start, pos - 1))
                    cur_start = pos
                    cur_second = is_sec
            if cur_second:
                require(cur_start - half_k >= 0, "negative reference index")
                marked_count += 1
            else:
                next_surviving.append((cur_start, b))
        surviving_intervals = next_surviving
    surviving_digits = sum(b - a + 1 for a, b in surviving_intervals)
    return (marked_count, surviving_digits)


def main() -> None:
    pi_lo, pi_hi = certified_pi_bounds(560)
    tau_lo, tau_hi = certified_tau_bounds(120)

    # Straddle rejection unit test on certified_abs_bounds_strict_sign
    for bad_lo, bad_hi in ((Fraction(-1), Fraction(1)), (Fraction(0), Fraction(1)), (Fraction(-1), Fraction(0))):
        caught = False
        try:
            certified_abs_bounds_strict_sign(bad_lo, bad_hi, "unit_straddle")
        except AssertionError:
            caught = True
        require(caught, "certified_abs_bounds_strict_sign failed to reject straddle")

    # === PART A1: 8-channel BBP radix-16 period matrix, 2D pure-pi kernel & period-preserving interpolation ===
    q1 = [2, 0, -1]
    q2 = [2, 0, 1]
    q3 = [2, -2, 1]
    q4 = [2, 2, 1]
    denom_prod = poly_mul_int(poly_mul_int(q1, q2), poly_mul_int(q3, q4))
    require(denom_prod == [16, 0, 0, 0, 0, 0, 0, 0, -1], "unexpected 16 - x^8 factorization")
    bridge_lhs = [8, 8, 4, 0, -2, -2, -1]
    bridge_rhs = poly_mul_int([4, 0, 0, 0, -1], q4)
    require(bridge_lhs == bridge_rhs and poly_mul_int(bridge_rhs, q3) == denom_prod,
            "BBP-to-(S1-D) polynomial bridge failed")

    nums_int = [
        poly_mul_int([1], poly_mul_int(q2, poly_mul_int(q3, q4))),
        poly_mul_int([0, 1], poly_mul_int(q2, poly_mul_int(q3, q4))),
        poly_mul_int([1], poly_mul_int(q1, poly_mul_int(q3, q4))),
        poly_mul_int([0, 1], poly_mul_int(q1, poly_mul_int(q3, q4))),
        poly_mul_int([1], poly_mul_int(q1, poly_mul_int(q2, q4))),
        poly_mul_int([-1, 1], poly_mul_int(q1, poly_mul_int(q2, q4))),
        poly_mul_int([1], poly_mul_int(q1, poly_mul_int(q2, q3))),
        poly_mul_int([1, 1], poly_mul_int(q1, poly_mul_int(q2, q3))),
    ]
    for j in range(8):
        nums_int[j] = nums_int[j] + [0] * (8 - len(nums_int[j]))
    pf_mat = [[Fraction(nums_int[j][deg], 1) for j in range(8)] for deg in range(8)]
    i_table: list[list[Fraction]] = []
    for r in range(8):
        rhs = [Fraction(16, 1) if deg == r else Fraction(0, 1) for deg in range(8)]
        c = solve_linear_system_rat(pf_mat, rhs)
        row = [
            (c[4] - c[6]) * Fraction(1, 4),
            c[6],
            c[2],
            (c[1] - c[3] - c[5] - c[7]) * Fraction(1, 2),
            c[3] * Fraction(1, 2),
            c[7] * Fraction(1, 2),
            c[0],
        ]
        i_table.append(row)
    aug = [[i_table[r][p_idx] for r in range(8)] for p_idx in(1, 2, 3, 4, 5, 6)]
    piv_cols: list[int] = []
    r_idx = 0
    for col in range(8):
        piv = next((rr for rr in range(r_idx, 6) if aug[rr][col] != 0), None)
        if piv is None:
            continue
        aug[r_idx], aug[piv] = aug[piv], aug[r_idx]
        pv = aug[r_idx][col]
        for cc in range(col, 8):
            aug[r_idx][cc] /= pv
        for rr in range(6):
            if rr != r_idx and aug[rr][col] != 0:
                fac = aug[rr][col]
                for cc in range(col, 8):
                    aug[rr][cc] -= fac * aug[r_idx][cc]
        piv_cols.append(col)
        r_idx += 1
    require(len(piv_cols) == 6, f"expected rank 6 non-pi constraints, got {len(piv_cols)}")
    k_a_vec = [Fraction(4), Fraction(0), Fraction(0), Fraction(-2), Fraction(-1), Fraction(-1), Fraction(0), Fraction(0)]
    k_b_vec = [Fraction(0), Fraction(4), Fraction(2), Fraction(2), Fraction(0), Fraction(0), Fraction(-1, 2), Fraction(0)]
    for vec in (k_a_vec, k_b_vec):
        periods_eval = [sum(vec[r] * i_table[r][k] for r in range(8)) for k in range(7)]
        require(periods_eval == [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
                f"pure-pi channel check failed: {periods_eval}")

    # Verify Astra 01a2b2d7 §1.2 8-channel period-preserving interpolation on u/q = 355 / (4 * 113) (pi/4 ~ 355/452)
    e_poly = [Fraction(c, 16) for c in bridge_rhs]  # E(x) = (1 - x^8/16)/(x^2 - 2x + 2)
    interp_checks = 0
    for m_int, (q_in, u_in) in ((1, (452, 355)), (2, (452, 355))):
        h_ord = 8 * m_int - 1
        s_vec = [Fraction(0)] * (h_ord + 1)
        s_vec[0] = Fraction(-u_in, 1)
        for j in range(h_ord):
            int_xj_e = sum(e_poly[d] / (8 * j + d + 1) for d in range(len(e_poly)))
            s_vec[j + 1] = 16 * (s_vec[j] + Fraction(q_in, 1) * int_xj_e)
        c_mat = [[Fraction(1, 8 * j + i + 1) for i in range(h_ord + 1)] for j in range(h_ord + 1)]
        t_coeffs = solve_linear_system_rat(c_mat, s_vec)
        # P(x) = q_in * E(x) + (1 - x^8/16) * T(x), degree <= 8*m_int + 7
        p_coeffs = [Fraction(0)] * (8 * m_int + 8)
        for d, ev in enumerate(e_poly):
            p_coeffs[d] += Fraction(q_in, 1) * ev
        for i, tv in enumerate(t_coeffs):
            p_coeffs[i] += tv
            p_coeffs[i + 8] -= tv * Fraction(1, 16)
        # Verify vanishing moments int_0^1 x^(8j) P(x) dx == 0 for all 0 <= j < 8*m_int - 1
        for j in range(h_ord):
            mom_j = sum(p_coeffs[d] / (8 * j + d + 1) for d in range(len(p_coeffs)))
            require(mom_j == 0, f"interpolation moment j={j} nonzero at m={m_int}")
        # Build 8-channel Type I polynomials Q_r(z) (deg m_int) and R(z) (deg m_int - 1)
        q_r_vals = []
        r_poly_val = Fraction(0)
        for r_ch in range(1, 9):
            qr_coeffs = [p_coeffs[8 * (m_int - idx) + r_ch - 1] for idx in range(m_int + 1)]
            q_r_vals.append(sum(qr_coeffs[idx] / (16 ** idx) for idx in range(m_int + 1)))
            for i_sh in range(1, m_int + 1):
                p_coef = p_coeffs[8 * i_sh + r_ch - 1]
                # Subtracted prefix of z^(m_int - i_sh) * Phi_r(z) for 0 <= h < i_sh
                for h_pre in range(i_sh):
                    deg_z = m_int - i_sh + h_pre
                    r_poly_val += p_coef * Fraction(1, 8 * h_pre + r_ch) / (16 ** deg_z)
        # Verify period cancellation across all 6 non-pi periods at z = 1/16 and exact recovery of 4 * u_in / q_in = 355 / 113
        for p_idx in range(1, 7):
            non_pi = sum(q_r_vals[r_ch] * i_table[r_ch][p_idx] for r_ch in range(8))
            require(non_pi == 0, f"non-pi period {p_idx} leaked in 8-channel interpolation")
        pi_mult = sum(q_r_vals[r_ch] * i_table[r_ch][0] for r_ch in range(8))
        require(pi_mult == Fraction(q_in, 4 * (16 ** m_int)) and r_poly_val == Fraction(u_in, 16 ** m_int),
                "8-channel interpolation failed exact reduced recovery")
        require(r_poly_val / pi_mult == Fraction(355, 113), "failed to recover 355/113")
        interp_checks += 1

    # === PART A2: Scalar/canonical Padé & Hermite-Padé scale barriers at z = 1/16 ===
    a_cache = [bbp_coeff_rat(i) for i in range(60)]
    b_cache = [second_pi_channel_rat(i) for i in range(60)]

    offdiag_samples = []
    for big_l, m_deg in ((4, 4), (8, 4), (16, 4), (24, 4), (6, 6), (12, 6), (24, 6), (8, 8), (16, 8)):
        mat = [[a_cache[k - j] for j in range(1, m_deg + 1)] for k in range(big_l + 1, big_l + m_deg + 1)]
        rhs = [-a_cache[k] for k in range(big_l + 1, big_l + m_deg + 1)]
        qc = [Fraction(1)] + solve_linear_system_rat(mat, rhs)
        rc = [sum(qc[j] * a_cache[k - j] for j in range(min(k, m_deg) + 1)) for k in range(big_l + 1)]
        qv = sum(qc[j] / (16 ** j) for j in range(m_deg + 1))
        rv = sum(rc[k] / (16 ** k) for k in range(big_l + 1))
        apx = rv / qv
        q_red, p_red = apx.denominator, apx.numerator
        elo, ehi = certified_abs_bounds_strict_sign(
            q_red * pi_lo - p_red, q_red * pi_hi - p_red, f"offdiag_{big_l}_{m_deg}"
        )
        blo = (elo.numerator // elo.denominator).bit_length()
        bhi = (ehi.numerator // ehi.denominator).bit_length()
        require(elo > 1 and blo == bhi, f"off-diagonal Pade failed at L={big_l}, m={m_deg}")
        offdiag_samples.append((big_l, m_deg, q_red.bit_length(), blo))

    type1_2ch_samples = []
    for m_deg in range(1, 7):
        big_l = m_deg
        n_unk = 2 * m_deg + 1
        mat = [
            [a_cache[k - j] for j in range(1, m_deg + 1)] + [b_cache[k - j] for j in range(0, m_deg + 1)]
            for k in range(big_l + 1, big_l + 1 + n_unk)
        ]
        rhs = [-a_cache[k] for k in range(big_l + 1, big_l + 1 + n_unk)]
        sol = solve_linear_system_rat(mat, rhs)
        pa = [Fraction(1)] + sol[:m_deg]
        pb = sol[m_deg:]
        h_lcm = 1
        for c in pa + pb:
            h_lcm = math.lcm(h_lcm, c.denominator)
        rc = [
            sum(pa[j] * a_cache[k - j] for j in range(min(k, m_deg) + 1))
            + sum(pb[j] * b_cache[k - j] for j in range(min(k, m_deg) + 1))
            for k in range(big_l + 1)
        ]
        qv = sum((pa[j] + pb[j]) / (16 ** j) for j in range(m_deg + 1))
        rv = sum(rc[k] / (16 ** k) for k in range(big_l + 1))
        apx = rv / qv
        q_red, p_red = apx.denominator, apx.numerator
        elo, ehi = certified_abs_bounds_strict_sign(
            q_red * pi_lo - p_red, q_red * pi_hi - p_red, f"type1_2ch_{m_deg}"
        )
        blo = (elo.numerator // elo.denominator).bit_length()
        bhi = (ehi.numerator // ehi.denominator).bit_length()
        require(elo > 1 and blo == bhi, f"Type I 2-channel failed at m={m_deg}")
        type1_2ch_samples.append((m_deg, h_lcm.bit_length(), q_red.bit_length(), blo))

    type2_4ch_samples = []
    type2_prime_surv_checks = 0
    type2_distinct_primes: set[int] = set()
    for d in range(1, 8):
        m_deg = 4 * d
        qc = q_closed_4ch_type2(d)
        for r_ch in (1, 4, 5, 6):
            for k in range(m_deg, 5 * d):
                val = sum(qc[j] * Fraction(1, 8 * (k - j) + r_ch) for j in range(m_deg + 1))
                require(val == 0, f"Type II 4ch vanishing failed at d={d}, r={r_ch}, k={k}")
        h_4d = 1
        for c in qc:
            h_4d = math.lcm(h_4d, c.denominator)
        d_prod = 1
        for k_den in range(m_deg, 5 * d):
            d_prod *= (8 * k_den + 1) * (8 * k_den + 5) * (4 * k_den + 3) * (2 * k_den + 1)
        dfac = math.factorial(d)
        odd_dfac = dfac >> v2_int(dfac)
        require(d_prod % (odd_dfac ** 4) == 0, f"odd(d!)^4 did not divide D_d at d={d}")
        m_clear = d_prod // (odd_dfac ** 4)
        require(m_clear % h_4d == 0 and h_4d < (1 << (29 * d)), f"Type II H_4d bound failed at d={d}")
        rc = [sum(qc[j] * a_cache[k - j] for j in range(k + 1)) for k in range(m_deg)]
        qv = sum(qc[j] / (16 ** j) for j in range(m_deg + 1))
        rv = sum(rc[k] / (16 ** k) for k in range(m_deg))
        require(Fraction(15, 16) ** m_deg < qv < Fraction(1, 1), f"Q_d(1/16) outside ((15/16)^(4d), 1) at d={d}")
        apx = rv / qv
        q_red, p_red = apx.denominator, apx.numerator
        for p_test in range(16 * d + 3, 32 * d - 2, 2):
            if (p_test & 3) == 1 and p_test > 5 and is_prime(p_test):
                hit_ms = [m_i for m_i in range(m_deg) if a_cache[m_i].denominator % p_test == 0]
                require(len(hit_ms) == 1 and 2 * d <= hit_ms[0] <= m_deg - 1,
                        f"unexpected m_p indices {hit_ms} at d={d}, p={p_test}")
                m_p = hit_ms[0]
                pref_val = sum(qc[j_p] / (16 ** j_p) for j_p in range(m_deg - m_p))
                require(pref_val.denominator % p_test != 0 and pref_val.numerator % p_test != 0,
                        f"Type II truncated prefix vanished mod p={p_test} at d={d}")
                require(h_4d % p_test != 0 and q_red % p_test == 0,
                        f"Type II reduced-den prime survival failed at d={d}, p={p_test}")
                type2_prime_surv_checks += 1
                type2_distinct_primes.add(p_test)
        elo, ehi = certified_abs_bounds_strict_sign(
            q_red * pi_lo - p_red, q_red * pi_hi - p_red, f"type2_4ch_{d}"
        )
        blo = (elo.numerator // elo.denominator).bit_length()
        bhi = (ehi.numerator // ehi.denominator).bit_length()
        require(elo > 1 and blo == bhi, f"Type II 4-channel failed at d={d}")
        type2_4ch_samples.append((d, h_4d.bit_length(), q_red.bit_length(), blo))
    require(type2_prime_surv_checks == 38 and len(type2_distinct_primes) == 18,
            f"expected 38 (d, p) pairs / 18 distinct primes, got {type2_prime_surv_checks} / {len(type2_distinct_primes)}")
    # Verify D4 counterexample d=84, j=29, p=73 showing H_{4d} need not divide lcm(1..40d-3)
    v73_num = 0
    v73_den = 0
    for k84 in range(336, 420):
        for val_n in (8 * (k84 - 29) + 1, 8 * (k84 - 29) + 5, 4 * (k84 - 29) + 3, 2 * (k84 - 29) + 1):
            tmp = val_n
            while tmp % 73 == 0:
                v73_num += 1
                tmp //= 73
        for val_d in (8 * k84 + 1, 8 * k84 + 5, 4 * k84 + 3, 2 * k84 + 1):
            tmp = val_d
            while tmp % 73 == 0:
                v73_den += 1
                tmp //= 73
    require(math.comb(336, 29) % 73 != 0 and v73_den - v73_num == 2 and 73 * 73 > 40 * 84 - 3,
            "D4 counterexample d=84, j=29, p=73 check failed")

    # === PART A3: Rational-moment dichotomy, periodic {0,F} avoiders, shell complexity & BBP carry ===
    def g_dyad(n: int) -> Fraction:
        return Fraction(16, (8 * n + 1) * (8 * n + 9))

    m_dyad = [Fraction(458, 153)] + [
        Fraction(120 * n + 271, (8 * n + 1) * (8 * n + 9) * (8 * n + 17)) for n in range(1, 90)
    ]
    # Verify exact Hausdorff moments of (187/153) delta_0 + (1/64) t^(-7/8) (1 - t) (16 - t) dt across 0 <= n < 90 (D2)
    for n_mom in range(90):
        atom = Fraction(187, 153) if n_mom == 0 else Fraction(0, 1)
        cont_mom = Fraction(1, 8) * (
            Fraction(16, 8 * n_mom + 1) - Fraction(17, 8 * n_mom + 9) + Fraction(1, 8 * n_mom + 17)
        )
        require(atom + cont_mom == m_dyad[n_mom], f"M_dyad Hausdorff moment mismatch at n={n_mom}")
        if n_mom >= 1:
            require(m_dyad[n_mom] == g_dyad(n_mom) - g_dyad(n_mom + 1) * Fraction(1, 16),
                    f"M_dyad telescoping step mismatch at n={n_mom}")
    m_nondyad = [Fraction(47, 15)] + m_dyad[1:]
    for seq in (m_dyad, m_nondyad):
        require(all(v > 0 and (v.denominator & 1) == 1 for v in seq), "invalid rational-moment positivity/parity")
        cur = seq[:75]
        for j in range(1, 13):
            cur = [cur[i] - cur[i + 1] for i in range(len(cur) - 1)]
            require(all(v > 0 for v in cur), f"rational-moment altDiff failed at order {j}")
    # Verify exact telescoping sums via finite partial sum + exact remainder 16^(-(N+1)) G(N+1) at N = 70 (D10)
    exact_sum_dyad = sum(m_dyad[n] / (16 ** n) for n in range(71)) + g_dyad(71) / (16 ** 71)
    require(exact_sum_dyad == m_dyad[0] + g_dyad(1) * Fraction(1, 16) == Fraction(3, 1), "M_dyad exact sum != 3")
    x_nd = sum(m_nondyad[n] / (16 ** n) for n in range(71)) + g_dyad(71) / (16 ** 71)
    require(x_nd == m_nondyad[0] + g_dyad(1) * Fraction(1, 16) == Fraction(2402, 765), "M_nondyad exact sum != 2402/765")
    require(Fraction(47, 15) < x_nd <= Fraction(752, 225), "M_nondyad outside (47/15, 752/225]")
    # Certify exact multiplicative order ord_765(16) = 6 (dividing 6 and neither 2 nor 3), so s = 0..5 exhausts ALL shifts s >= 0! (I13)
    require(((16 ** 6) - 1) % 765 == 0 and ((16 ** 2) - 1) % 765 != 0 and ((16 ** 3) - 1) % 765 != 0,
            "ord_765(16) != 6")
    for k in (2, 3, 4):
        ell = 1 << (k - 1)
        min_cn = min(rat_circle_norm(((16 ** ell) + 1) * (16 ** s) * x_nd) for s in range(6))
        require(min_cn == Fraction(41, 765) and min_cn > Fraction(1, 16 ** ell),
                f"M_nondyad carry-block exclusion failed at k={k}")

    # Verify periodic {0, F} critical-avoider classification across ALL periods 1 <= p_per <= 8 (510 templates, D10)
    mu_words = {1: [0], 2: [0, 1], 4: [0, 1, 1, 0], 8: [0, 1, 1, 0, 1, 0, 0, 1]}
    total_periodic_templates = 0
    periodic_avoiders_8_count = 0
    for p_per in range(1, 9):
        expected_p: set[tuple[int, ...]] = set()
        for d_div, base_mu in mu_words.items():
            if p_per % d_div == 0:
                rep = base_mu * (p_per // d_div)
                comp = [1 - b for b in rep]
                for bw in (rep, comp):
                    for sh in range(p_per):
                        expected_p.add(tuple(bw[sh:] + bw[:sh]))
        found_p: set[tuple[int, ...]] = set()
        for mask in range(1 << p_per):
            total_periodic_templates += 1
            bits = tuple((mask >> (p_per - 1 - i)) & 1 for i in range(p_per))
            num_val = sum((15 * bits[i]) * (16 ** (p_per - 1 - i)) for i in range(p_per))
            x_rat = Fraction(num_val, (16 ** p_per) - 1)
            avoids = True
            for sh in range(p_per):
                sx = (16 ** sh) * x_rat
                fr = sx - (sx.numerator // sx.denominator)
                if tau_hi < fr < Fraction(1) - tau_hi:
                    avoids = False
                    break
                require(fr <= tau_lo or fr >= Fraction(1) - tau_lo, f"straddled tau_TM on p={p_per}, mask={mask}")
            if avoids:
                found_p.add(bits)
        require(found_p == expected_p, f"periodic avoider mismatch at period {p_per}")
        if p_per == 8:
            periodic_avoiders_8_count = len(found_p)
    require(total_periodic_templates == 510 and periodic_avoiders_8_count == 16,
            f"unexpected periodic template counts: {total_periodic_templates}, {periodic_avoiders_8_count}")

    # Verify exact paper shell inequality c_0 + sum_{k=1}^m d_k <= 2m + 1 and c_0 <= 1 across all 1,098 phase vectors (D9)
    shell_phase_checks = 0
    for m_sh in range(1, 5):
        total_vecs = 1 << (m_sh * (m_sh + 1) // 2)
        for p_mask in range(total_vecs):
            phases: dict[int, int] = {}
            rem_m = p_mask
            for k in range(1, m_sh + 1):
                phases[k] = rem_m & ((1 << k) - 1)
                rem_m >>= k
            mk_cnt, sv_cnt = shell_decomposition_counts(m_sh, phases)
            require(mk_cnt + sv_cnt <= 2 * m_sh + 1 and sv_cnt <= 1,
                    f"shell bound violated at m={m_sh}, phases={phases}: {mk_cnt}, {sv_cnt}")
            shell_phase_checks += 1

    # Verify subblock 3-residue carry property on tau_TM (144 checks) AND exhaustively across all 3 residues at ell = 2 (I2)
    tm_digits = [15 if thue_morse_bit(i) else 0 for i in range(64)]
    subblock_checks = 0
    for j_blk in range(4):
        base_pos = j_blk * 16
        for a_sub in range(8):
            for b_sub in range(a_sub + 1, 9):
                mod_sub = 16 ** (b_sub - a_sub)
                u_mid = 0
                v_mid = 0
                for idx_d in range(a_sub, b_sub):
                    u_mid = 16 * u_mid + tm_digits[base_pos + idx_d]
                    v_mid = 16 * v_mid + tm_digits[base_pos + 8 + idx_d]
                rem_sub = (u_mid + v_mid) % mod_sub
                require(rem_sub in (0, mod_sub - 1, mod_sub - 2), f"subblock carry residue failed: {rem_sub}")
                subblock_checks += 1
    exhaust_subblock_checks = 0
    observed_proper_residues: set[int] = set()
    for u_blk in range(256):
        for target_sum in (0, 254, 255, 256, 510):
            v_blk = target_sum - u_blk
            if 0 <= v_blk < 256:
                u_d = [u_blk >> 4, u_blk & 15]
                v_d = [v_blk >> 4, v_blk & 15]
                for a_sub in range(2):
                    for b_sub in range(a_sub + 1, 3):
                        mod_sub = 16 ** (b_sub - a_sub)
                        um = 0
                        vm = 0
                        for idx_d in range(a_sub, b_sub):
                            um = 16 * um + u_d[idx_d]
                            vm = 16 * vm + v_d[idx_d]
                        rem_s = (um + vm) % mod_sub
                        require(rem_s in (0, mod_sub - 1, mod_sub - 2), f"exhaustive subblock failed: {rem_s}")
                        if b_sub - a_sub == 1 and a_sub == 0:
                            observed_proper_residues.add(rem_s)
                        exhaust_subblock_checks += 1
    require(observed_proper_residues == {0, 14, 15} and exhaust_subblock_checks == 2304,
            f"unexpected exhaustive subblock result: {observed_proper_residues}, {exhaust_subblock_checks}")

    s_bbp = [bbp_coeff_rat(0)]
    for n in range(1, 270):
        s_bbp.append(16 * s_bbp[-1] + bbp_coeff_rat(n))
    bbp_carry_summary = []
    for k in (1, 2, 3, 4):
        ell = 1 << (k - 1)
        mod_p = 1 << k
        margin = Fraction(1, 16 ** ell) + Fraction(1, 16 ** (ell + 1))
        class_hits = [0] * mod_p
        class_tot = [0] * mod_p
        for s in range(16, 256):
            r = s % mod_p
            class_tot[r] += 1
            if rat_circle_norm(s_bbp[s + ell] + s_bbp[s]) >= margin:
                class_hits[r] += 1
        require(min(class_hits) > 0, f"BBP empty residue class at k={k}")
        bbp_carry_summary.append((k, min(class_hits), min(class_tot), sum(class_hits), sum(class_tot)))

    # === PART B1: (S1-D) Frobenius cancellation, controlled 2-adic subsequence, & finite sigma collapse ===
    q_mod7_vals = [(3 * (t_f7 ** 3) + 6 * (t_f7 ** 2) - t_f7 + 2) % 7 for t_f7 in range(7)]
    require(q_mod7_vals == [2, 3, 6, 1, 6, 4, 6] and 0 not in q_mod7_vals,
            f"q(t) mod 7 irreducibility check failed: {q_mod7_vals}")
    frob_checks = 0
    s1d_sigma_milestones = []
    s1d_q_odd_14: list[int] = []
    v2_controlled_checks = []
    v2_qn_controlled_count = 0
    for n in range(1, 66):
        poly = poly_mul_int(poly_pow_int([2, -2, 1], 2 * n), poly_pow_int([-1, 1], 2 * n))
        a_n = poly[3 * n]
        signed_an = (-a_n) if (n & 1) else a_n
        require(signed_an >= 28 ** n, f"(-1)^n A_n < 28^n at n={n}")
        if n in (8, 16, 32, 64):
            require(v2_int(a_n) == (n // 2) + 2, f"v_2(A_{n}) != n/2 + 2: got {v2_int(a_n)}")
            v2_controlled_checks.append((n, v2_int(a_n)))
        if n in (17, 33, 65):
            require(v2_int(a_n) == ((n - 1) // 2) + 4, f"v_2(A_{n}) != (n-1)/2 + 4: got {v2_int(a_n)}")
            v2_controlled_checks.append((n, v2_int(a_n)))
        b_sum = Fraction(0, 1)
        for m_deg, cm in enumerate(poly):
            if cm == 0 or m_deg == 3 * n:
                continue
            k_idx = m_deg - 3 * n
            if k_idx > 0:
                re, im = 1, 0
                for _ in range(k_idx):
                    re, im = re - im, re + im
                b_sum += Fraction(cm * im, k_idx)
            else:
                mk = -k_idx
                re, im = 1, 0
                for _ in range(mk):
                    re, im = re + im, -re + im
                b_sum += Fraction(cm * im, (-mk) * (1 << mk))
        d_n = b_sum.denominator
        require((d_n & 1) == 1, f"B_n not 2-integral at n={n}")
        q_idx = 1
        while 2 * n >= 3 * q_idx:
            for p_frob in range(3, (2 * n) // q_idx + 1, 2):
                if p_frob * p_frob > 3 * n and is_prime(p_frob):
                    if p_frob * (3 * q_idx + 1) > 6 * n and p_frob * q_idx <= 2 * n:
                        require(d_n % p_frob != 0, f"Frobenius gap cancellation failed at n={n}, q={q_idx}, p={p_frob}")
                        frob_checks += 1
            q_idx += 2
        ratio = -b_sum / Fraction(a_n, 1)
        q_n, u_n = ratio.denominator, ratio.numerator
        q_odd = q_n >> v2_int(q_n)
        if n in (16, 17, 32, 33, 64, 65):
            require(v2_int(q_n) <= (3 * n).bit_length() + 3, f"unexpectedly large v_2(q_{n})={v2_int(q_n)}")
            v2_qn_controlled_count += 1
        if n <= 14:
            s1d_q_odd_14.append(q_odd)
        if n in (10, 14, 20, 25, 30, 32, 33, 50, 64, 65):
            elo, ehi = certified_abs_bounds_strict_sign(
                q_n * (pi_lo / 4) - u_n, q_n * (pi_hi / 4) - u_n, f"s1d_n_{n}"
            )
            gt_1_15 = (q_odd * (ehi ** 15)) < 1
            gt_1_7 = (q_odd * (ehi ** 7)) < 1
            lt_1_7 = (q_odd * (elo ** 7)) > 1
            lt_1_8 = (q_odd * (elo ** 8)) > 1
            require(gt_1_15 and (gt_1_7 or lt_1_7), f"ambiguous 1/15 or 1/7 comparison at n={n}")
            s1d_sigma_milestones.append((n, q_odd.bit_length(), gt_1_7, lt_1_7, lt_1_8))
    require(
        all(s1d_sigma_milestones[i][2] for i in (0, 1, 2, 5))
        and all(s1d_sigma_milestones[i][3] for i in (3, 4, 6, 7, 8, 9))
        and all(s1d_sigma_milestones[i][4] for i in (7, 8, 9)),
        f"unexpected (S1-D) sigma milestone pattern: {s1d_sigma_milestones}",
    )
    require(len(v2_controlled_checks) == 7 and v2_qn_controlled_count == 6,
            f"unexpected controlled v2 counts: {len(v2_controlled_checks)}, {v2_qn_controlled_count}")

    # === PART B2: Exact primitive carry-exclusion solver & Astra §4.2 dyadic-window counterexample ===
    bf_carry_checks = 0
    for q_t in (3, 15, 17, 51, 255, 257, 289):
        coprime_ps = [p_c for p_c in range(-q_t, 2 * q_t + 1) if math.gcd(p_c, q_t) == 1]
        for k_t in range(1, 5):
            mlo, mhi, st = exact_min_prim_carry(q_t, k_t)
            require(st == "EXACT" and mlo == mhi, f"carry solver not exact on q={q_t}, k={k_t}")
            pow_k = 1 << (8 * k_t)
            bf_min: int | None = None
            for mask in range(1 << k_t):
                w_val = 0
                for b in range(k_t):
                    w_val = (w_val << 8) + (240 if ((mask >> b) & 1) else 15)
                qw = q_t * w_val
                cand = min(abs(qw - pow_k * p_c) for p_c in coprime_ps)
                if bf_min is None or cand < bf_min:
                    bf_min = cand
            require(mlo == bf_min, f"carry solver mismatch on q={q_t}, k={k_t}: {mlo} != {bf_min}")
            bf_carry_checks += 1
    # Exercise capped non-exact ENCLOSED path at Q=1001, k=4 against independently scanned minimum 447406503 (I3, I9)
    coprime_1001 = [p_c for p_c in range(-1001, 2003) if math.gcd(p_c, 1001) == 1]
    bf_1001_k4 = min(
        min(
            abs(1001 * sum((240 if ((mask >> (3 - b)) & 1) else 15) << (8 * (3 - b)) for b in range(4)) - (1 << 32) * p_c)
            for p_c in coprime_1001
        )
        for mask in range(16)
    )
    require(bf_1001_k4 == 447406503, f"unexpected brute-force Q=1001,k=4 minimum: {bf_1001_k4}")
    cap_lo, cap_hi, cap_st = exact_min_prim_carry(1001, 4, max_nodes=1)
    uncap_lo, uncap_hi, uncap_st = exact_min_prim_carry(1001, 4)
    require(
        cap_st == "ENCLOSED"
        and uncap_st == "EXACT"
        and uncap_lo == uncap_hi == 447406503
        and 0 <= cap_lo <= 447406503 <= cap_hi
        and cap_lo < cap_hi,
        f"capped ENCLOSED test failed: {cap_lo}, {cap_hi}, {cap_st} vs {uncap_lo}",
    )
    m289_lo, _, _ = exact_min_prim_carry(289, 3)
    w_const15_3 = ((256 ** 3) - 1) // 17
    nonprim_289 = abs(289 * w_const15_3 - (256 ** 3) * (289 // 17))
    require(nonprim_289 == 17 < 2 * 289 < m289_lo, "Q=289 primitive/non-primitive contrast failed")

    carry_pass_k020 = 0
    carry_pass_k015 = 0
    fail_rows_k020: list[tuple[int, int, int, int]] = []
    fail_rows_k015: list[tuple[int, int, int, int]] = []
    for idx, q_odd in enumerate(s1d_q_odd_14, start=1):
        k20 = 1
        while (1 << (40 * k20)) < (q_odd ** 6):
            k20 += 1
        k15 = 1
        while (1 << (160 * k15)) < (q_odd ** 23):
            k15 += 1
        lo20, hi20, st20 = exact_min_prim_carry(q_odd, k20)
        lo15, hi15, st15 = exact_min_prim_carry(q_odd, k15)
        require(st20 == "EXACT" and lo20 == hi20 and st15 == "EXACT" and lo15 == hi15,
                f"non-exact carry on (S1-D) row {idx}")
        if lo20 > 2 * q_odd:
            carry_pass_k020 += 1
        else:
            fail_rows_k020.append((idx, q_odd, k20, lo20))
        if lo15 > 2 * q_odd:
            carry_pass_k015 += 1
        else:
            fail_rows_k015.append((idx, q_odd, k15, lo15))
    require(fail_rows_k020 == [(2, 1815, 2, 368)] and fail_rows_k015 == [(2, 1815, 2, 368)],
            f"unexpected (S1-D) 1..14 failing carry rows: {fail_rows_k020}, {fail_rows_k015}")

    # Verify Astra 01a2b2d7 §4.2 dyadic-window prescribed-divisor counterexample x_h = 1/17 + 225/256^h
    m_prescribed = 1
    for i_m in range(1, 20):
        m_prescribed = math.lcm(m_prescribed, i_m >> v2_int(i_m))
    require(m_prescribed == 14549535, f"unexpected odd(lcm(1..19))={m_prescribed}")
    dyadic_adv_witnesses = []
    for kap_num, kap_den in ((1, 5), (3, 20), (1, 8)):
        # Choose T = 2^96 so M = 14,549,535 (~24 bits) << T^(1 - kappa) (>= 2^76)
        big_t = 1 << 96
        two_t = 2 * big_t
        h_pos = 1
        while (1 << (8 * (h_pos - 1))) ** kap_den < (two_t ** kap_num):
            h_pos += 1
        b_256 = 1 << (8 * h_pos)
        require((b_256 // 256) ** kap_den >= two_t ** kap_num, "b_256 < 256 * (2T)^kappa")
        h_div = math.lcm(m_prescribed, 17)
        m_small = h_div // 17
        a_num = b_256 + 3825
        l0_mod_b = mod_inv(a_num * m_small, b_256)
        l_min = (big_t + h_div - 1) // h_div
        l_max = two_t // h_div
        j_start = (l_min - l0_mod_b + b_256 - 1) // b_256
        chosen_q = None
        chosen_p = None
        for j_step in range(j_start, j_start + 20):
            l_cand = l0_mod_b + j_step * b_256
            require(l_min <= l_cand <= l_max, "dyadic window too narrow for 18 steps")
            if (m_small % 17 != 0) and ((a_num * m_small * l_cand) % 17 == 1):
                continue
            q_sub = m_small * l_cand
            q_cand = 17 * q_sub
            p_num = a_num * q_sub - 1
            require(p_num % b_256 == 0, "p_cand not integral")
            p_cand = p_num // b_256
            if math.gcd(p_cand, q_cand) == 1:
                chosen_q = q_cand
                chosen_p = p_cand
                break
        require(chosen_q is not None and chosen_p is not None, "failed to find dyadic-window witness")
        require((chosen_q & 1) == 1 and chosen_q % m_prescribed == 0 and big_t <= chosen_q <= two_t,
                "dyadic-window witness violated Q constraints")
        x_h = Fraction(1, 17) + Fraction(225, b_256)
        require(abs(chosen_q * x_h - chosen_p) == Fraction(1, b_256), "unexpected |Q x_h - P|")
        # Minimal k >= 1 with 256^(kap_den * k) >= chosen_q^(kap_den + kap_num)
        k_dep = 1
        while (1 << (8 * kap_den * k_dep)) < (chosen_q ** (kap_den + kap_num)):
            k_dep += 1
        require(h_pos < k_dep, "expected h_pos < k_dep")
        # Exact depth-k prefix W of x_h: digit h_pos is 240, all other digits 1..k_dep are 15!
        w_xh = ((1 << (8 * k_dep)) - 1) // 17 + 225 * (1 << (8 * (k_dep - h_pos)))
        carry_res = abs(chosen_q * w_xh - (1 << (8 * k_dep)) * chosen_p)
        require(17 * carry_res < 18 * chosen_q, f"carry residual >= (18/17)Q: {carry_res} vs {chosen_q}")
        dyadic_adv_witnesses.append((f"{kap_num}/{kap_den}", chosen_q.bit_length(), h_pos, k_dep, carry_res < 2 * chosen_q))

    print("CYCLE14_PROBE_V5_STATUS=PASS")
    print(f"PART_A_8CH_PURE_PI_AND_INTERP=non_pi_rank:6,pure_pi_dim:2,s1d_bridge:True,period_preserving_interp_checks:{interp_checks}/2")
    print(f"PART_A_OFFDIAG_PADE_FA={offdiag_samples}")
    print(f"PART_A_TYPE1_2CH_FA_FB={type1_2ch_samples}")
    print(f"PART_A_TYPE2_4CH_CLOSED_FORM=odd_dfac4_div_all7:True,d84_p73_lcm_counterex:True,prefix_and_prime_surv_pairs:{type2_prime_surv_checks}_distinct_primes:{len(type2_distinct_primes)},samples:{type2_4ch_samples}")
    print(f"PART_A_RATIONAL_MOMENT_AND_COMPLEXITY=m_dyad_moments_0_89:True,m_dyad_exact_sum3:True,m_nondyad_allshift_excluded_k2_4:True,per_1_8_templates:{total_periodic_templates}_per8_words:{periodic_avoiders_8_count}/16,shell_c0_plus_dk_checks:{shell_phase_checks},subblock_tm:{subblock_checks},subblock_exhaust_3res:{exhaust_subblock_checks},bbp_k1_4:{bbp_carry_summary}")
    print(f"PART_B_S1D_CONTROLLED_AND_COLLAPSE=odd_den_1_65:65/65,frobenius_gap_checks:{frob_checks},q_mod7_irred:True,v2_an_controlled:{v2_controlled_checks},v2_qn_controlled:{v2_qn_controlled_count}/6,gt_1_15_all10:True,milestones:{s1d_sigma_milestones}")
    print(f"PART_B_CARRY_SOLVER_AND_DYADIC_ADV=bf_indep_checks:{bf_carry_checks}/28,q1001_k4_min:447406503,capped_enclosed_check:True,q289_contrast:True,s1d_1_14_k020:{carry_pass_k020}/14,s1d_1_14_k015:{carry_pass_k015}/14,fail_rows:{fail_rows_k020},dyadic_adv_M14549535:{dyadic_adv_witnesses}")


if __name__ == "__main__":
    main()
```

```text
CYCLE14_PROBE_V5_STATUS=PASS
PART_A_8CH_PURE_PI_AND_INTERP=non_pi_rank:6,pure_pi_dim:2,s1d_bridge:True,period_preserving_interp_checks:2/2
PART_A_OFFDIAG_PADE_FA=[(4, 4, 222, 167), (8, 4, 280, 202), (16, 4, 470, 353), (24, 4, 597, 443), (6, 6, 407, 328), (12, 6, 582, 470), (24, 6, 858, 687), (8, 8, 653, 551), (16, 8, 996, 849)]
PART_A_TYPE1_2CH_FA_FB=[(1, 97, 115, 82), (2, 231, 263, 209), (3, 409, 457, 382), (4, 645, 706, 611), (5, 934, 1012, 896), (6, 1276, 1374, 1238)]
PART_A_TYPE2_4CH_CLOSED_FORM=odd_dfac4_div_all7:True,d84_p73_lcm_counterex:True,prefix_and_prime_surv_pairs:38_distinct_primes:18,samples:[(1, 17, 59, 26), (2, 36, 134, 66), (3, 54, 184, 80), (4, 78, 265, 126), (5, 96, 337, 162), (6, 112, 388, 178), (7, 133, 452, 206)]
PART_A_RATIONAL_MOMENT_AND_COMPLEXITY=m_dyad_moments_0_89:True,m_dyad_exact_sum3:True,m_nondyad_allshift_excluded_k2_4:True,per_1_8_templates:510_per8_words:16/16,shell_c0_plus_dk_checks:1098,subblock_tm:144,subblock_exhaust_3res:2304,bbp_k1_4:[(1, 107, 120, 216, 240), (2, 59, 60, 239, 240), (3, 30, 30, 240, 240), (4, 15, 15, 240, 240)]
PART_B_S1D_CONTROLLED_AND_COLLAPSE=odd_den_1_65:65/65,frobenius_gap_checks:297,q_mod7_irred:True,v2_an_controlled:[(8, 6), (16, 10), (17, 12), (32, 18), (33, 20), (64, 34), (65, 36)],v2_qn_controlled:6/6,gt_1_15_all10:True,milestones:[(10, 80, True, False, False), (14, 113, True, False, False), (20, 173, True, False, False), (25, 225, False, True, False), (30, 268, False, True, False), (32, 278, True, False, False), (33, 294, False, True, False), (50, 455, False, True, True), (64, 582, False, True, True), (65, 601, False, True, True)]
PART_B_CARRY_SOLVER_AND_DYADIC_ADV=bf_indep_checks:28/28,q1001_k4_min:447406503,capped_enclosed_check:True,q289_contrast:True,s1d_1_14_k020:13/14,s1d_1_14_k015:13/14,fail_rows:[(2, 1815, 2, 368)],dyadic_adv_M14549535:[('1/5', 97, 4, 15, True), ('3/20', 97, 3, 14, True), ('1/8', 97, 3, 14, True)]
```
