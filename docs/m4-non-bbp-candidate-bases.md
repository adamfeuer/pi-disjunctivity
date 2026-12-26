# M4 orthogonal scout specifications: candidate non-BBP bases for hexadecimal disjunctivity of π

Design and screening record, 2026-12-25. This document preserves the full
mathematical rationale, prioritization, known boundary exclusions, and
pre-commitment `Gate 0`–`Gate 1` screening specifications for the **orthogonal
non-BBP scout queue (`(S1)`–`(S3)`)** indexed in
[current M4 priorities](proof-plan.md#current-m4-priorities) and governed by the
[basis-point audit and bounded `K = 2` funnel](meta-proof-plan.md#basis-point-audits-and-bounded-multi-basis-exploration).

**Status and scope:** Strategy and candidate-route specification only. No new
Lean declaration, empirical `Gate 1` computation, or proof progress is claimed
here. `V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain **open**. External
literature theorems cited below for boundary exclusions are paper-level
references with their stated hypotheses, not kernel-checked declarations in this
repository.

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
