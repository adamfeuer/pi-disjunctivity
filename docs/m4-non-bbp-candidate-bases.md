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
