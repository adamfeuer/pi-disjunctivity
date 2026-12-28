# Reduction roadmap: from hexadecimal disjunctivity to universal visitation

This document summarizes the verified reduction chain (Steps 1–4) from
`PiHexadecimalDisjunctivity` to the open universal visitation problem `V` for
the Bailey–Borwein–Plouffe (BBP) recurrence, together with the proved
obstructions showing why standard analytic, $p$-adic, and Diophantine routes do
not close Step 5.

**Open-problem status:** `PiHexadecimalDisjunctivity`, $H(\pi)$, and `V` are
**unproved**. Every checked result below is either an unconditional identity /
equivalence or a conditional implication whose remaining hypothesis is kept
explicit in Lean.

## Reduction overview

| Step | Statement | Lean status & primary modules |
| --- | --- | --- |
| **1. Foundations** | Base-$b$ digits, finite-word values `blockValue`, word–cylinder correspondence, and orbit closure equivalence `PiHexadecimalDisjunctivity ↔ PiHexadecimalOrbitClosure`. | **Checked** (`Definitions.lean`, `BlockValue.lean`, `Digits.lean`, `Cylinders.lean`, `OrbitEquivalence.lean`). |
| **2. Interval-hitting criterion** | `IsDisjunctive 16 x ↔ H(x)` for $x \ge 0$, where $H(x)$ asserts that $t_n(x) = \mathrm{fract}(16^n x)$ visits every cell $[m/16^k, (m+1)/16^k)$; rational-affine invariance $H_{\mathrm{late}}(r x + s) \iff H_{\mathrm{late}}(x)$ for fixed $r, s \in \mathbb{Q}, r \neq 0$. | **Checked** (`OrbitCriteria.lean`, `AffineOrbit.lean`). |
| **3. BBP series identity** | Unconditional `HasSum` proof of $\pi = \sum_{j=0}^{\infty} A(j) / 16^j$, where $A(j) = \frac{4}{8j+1} - \frac{2}{8j+4} - \frac{1}{8j+5} - \frac{1}{8j+6}$. | **Checked** (`BBP/Series.lean`). |
| **4. Exact orbit bridge & tail control** | $16^n \pi = S_n + R_n$, $y_0 = 0$, $y_{n+1} = \mathrm{fract}(16 y_n + A(n)) = \mathrm{fract}(S_n)$, $t_n(\pi) = \mathrm{fract}(y_{n+1} + R_n)$, $|R_n| \le \frac{8}{15(8n+9)} \to 0$, and bidirectional equivalence $H_{\mathrm{late}}(\pi) \iff V$. | **Checked** (`BBP/Orbit.lean`, `BBP/Tail.lean`, `BBP/RationalEntry.lean`, `OrbitCriteria.lean`). |
| **5. Universal visitation `V`** | For every $0 \le a < b \le 1$ and $N \in \mathbb{N}$, there exists $n \ge N$ with $y_{n+1} \in (a, b)$ (equivalently, late open-interval visitation of $t_n(\pi)$). | **Open.** |

## Step 1–2: Root problem objects and equivalences

For $x \ge 0$, let $t_n(x) = \mathrm{fract}(16^n x)$ and $I(k, m) = [m / 16^k, (m+1) / 16^k)$.
The library proves:

- Every length-$k$ hexadecimal word $s : \mathrm{Fin}\, k \to \mathrm{Fin}\, 16$
  encodes a unique integer $m_s = \mathrm{blockValue}(k, s) < 16^k$ preserving
  leading zeros, and the word occurs at position $n$ in $x$ if and only if
  $t_n(x) \in I(k, m_s)$ (`block_iff_mem_interval`).
- `IsDisjunctive 16 x` holds if and only if
  $\overline{\{t_n(x) : n \in \mathbb{N}\}} = [0, 1]$
  (`isDisjunctive_iff_orbitClosure`) and if and only if $t_n(x)$ visits every
  hexadecimal cell $I(k, m)$ (`isDisjunctive_iff_hitsHexadecimalIntervals`).
- General vanishing-error transfer (`hitsOpenIntervals_fract_add_of_tendsto_zero`)
  and open-interval-to-cell conversion (`hitsHexadecimalIntervals_of_hitsOpenIntervals`)
  separate analytic perturbation bounds from orbit visitation: if $r_n \to 0$
  and $u_n$ visits every nonempty open interval $(a, b) \subseteq [0, 1]$
  arbitrarily late, then $\mathrm{fract}(u_n + r_n)$ visits every hexadecimal
  cell.
- Late open-interval visitation is invariant under every fixed nonzero
  rational-affine map $x \mapsto r x + s$ ($r \in \mathbb{Q}^\times$,
  $s \in \mathbb{Q}$) (`AffineOrbit.hitsOpenIntervals_late_rat_affine_iff`), so
  any route establishing late open-interval visitation for $r\pi + s$ is
  logically equivalent to establishing it for $\pi$.

## Step 3–4: The BBP series and recurrence-to-orbit bridge

Define the rational BBP forcing sequence and prefix/tail split:

$$
A(j) = \frac{4}{8j+1} - \frac{2}{8j+4} - \frac{1}{8j+5} - \frac{1}{8j+6}
     = \frac{120 j^2 + 151 j + 47}{(2j+1)(4j+3)(8j+1)(8j+5)},
$$

$$
S_n = \sum_{j=0}^{n} 16^{n-j} A(j), \qquad
R_n = \sum_{r=0}^{\infty} \frac{A(n+r+1)}{16^{r+1}}, \qquad
y_0 = 0, \quad y_{n+1} = \mathrm{fract}(16 y_n + A(n)).
$$

In `PiDisjunctivity/BBP/`, Lean checks unconditionally:

1. **Integral evaluation and series identity (`Series.lean`):**
   $\sum_{j=0}^{\infty} A(j) / 16^j = \pi$ (`hasSum_bbpCoeff`), proved via term
   integrals, dominated convergence on $[0, 1]$, partial fractions, and the
   fundamental theorem of calculus.
2. **Exact split and recurrence identity (`Orbit.lean`):**
   $16^n \pi = S_n + R_n$, $y_n \in [0, 1)$, $y_{n+1} = \mathrm{fract}(S_n)$,
   and $t_n(\pi) = \mathrm{fract}(y_{n+1} + R_n)$ for every $n \in \mathbb{N}$.
3. **Explicit tail decay (`Tail.lean`, `TailAsymptotics.lean`):**
   $|A(j)| \le \frac{8}{8j+1}$, $|R_n| \le \frac{8}{15(8n+9)}$,
   $R_n \in (0, 1/120)$, and $R_n \to 0$ (`tendsto_bbpTail`), together with
   exact finite shifted-moment expansions and signed remainder bounds.
4. **Rational-prefix arithmetic and bidirectional equivalence (`RationalPrefix.lean`, `RationalEntry.lean`):**
   $S_n \in \mathbb{Q}_{>0}$ has odd reduced denominator coprime to $16$ with
   all prime factors $\le 8n + 5$, exact $5$-adic non-cancellation
   $v_5(\mathrm{den}(S_n)) = \lfloor \log_5(8n+5) \rfloor$
   (`FiveAdicNonCancellation.lean`), and bidirectional equivalence
   `bbpRecurrence_hitsOpenIntervals_late_iff_pi` between `V` and late
   open-interval visitation of $t_n(\pi)$ (and similarly for any fixed rational
   entry $e \in \mathbb{Q}$ injected after anchor $N$).

## Step 5 (Open): Universal visitation `V`

What remains open is the single statement:

> **Universal visitation (`V`):** For all real $0 \le a < b \le 1$ and every
> $N \in \mathbb{N}$, there exists $n \ge N$ such that
> `bbpRecurrence (n + 1) ∈ Set.Ioo a b`.

Equivalently, by Step 4, prove that $t_n(\pi) = \mathrm{fract}(16^n \pi)$
visits every nonempty open interval $(a, b) \subseteq [0, 1]$ arbitrarily late.

The library also records several kernel-checked conditional landing pads that
imply `V` (each retaining its open arithmetic premise explicitly):

- **Sparse dyadic-window placement (`DyadicComparison.lean`):** cofinal
  permitted-shift frozen-prefix placement with explicit margin
  `dyadicShadowError s` is equivalent to sparse-window visitation and implies
  `V`.
- **Multi-shift non-collapse (`MultiShiftNonCollapse.lean`):** for any finite
  integer weight vector $u$ with $M_u = \sum_j u_j 16^j \neq 0$, late
  open-interval visitation of $\mathrm{fract}(\sum_j u_j S_{n+j})$ is
  equivalent to `V`.
- **Subquadratic $5$-adic shadow collisions (`CollisionVisitationBridge.lean`):**
  cofinal near-collision bounds $\le L_r^{1+\varepsilon}$ for every
  $\varepsilon > 0$ along the $5$-adic anchors $N_r = (5^{2r} - 1)/8$ imply `V`.
- **Non-exceptional $5$-adic primary directions (`ExceptionalDirectionLift.lean`):**
  cofinal avoidance by `bbpPrimaryDir r` of the uniformly $O_I(1)$-bounded
  Fourier exceptional direction set implies `V`.

## Why Step 5 is hard: verified barriers

The repository formalizes both positive model theorems and sharp negative
controls delineating where accessible methods stop:

1. **Positive normality vs. dense-prime cliff:** Complete exponential-sum
   methods establish unconditional normality for $S$-smooth, infinite-prime
   growing-smoothness, and two-tier $e_p = 1$ squarefree-prime BBP constants
   ([multi-prime-bbp-and-stoneham-normality.md](../results/multi-prime-bbp-and-stoneham-normality.md)),
   but fail to transfer to dense-prime series such as $\log 2$ or $\pi$.
2. **Sharp irrational ceiling:** Irrationality of $\pi$ alone guarantees
   cofinal visits to $(\delta, 1 - \delta)$ up to the sharp Thue–Morse
   threshold $\tau_{\mathrm{TM}} \approx 0.0622701682$ and no further
   ([thuemorse-avoidance-thresholds.md](../results/thuemorse-avoidance-thresholds.md)).
3. **Countermodels defeating local, smoothness, and rational-forcing relaxations:**
   Altered real seeds with exact forcing $A(n)$, $K$-monotone odd-polynomial
   cancelling dipoles, global $C^r(\mathbb{Z}_2)$ isometries, Wall-C rational
   forcing models ($4C(n)$, $F(n)$), growing-height $3$-adic twists, and a
   single-series global multi-anchor block-steering model all avoid large open
   intervals permanently despite sharing local arithmetic invariants with BBP
   ([countermodels-and-rigidity-walls.md](../results/countermodels-and-rigidity-walls.md)).

See [the declaration blueprint](blueprint.md) for the full module-by-module
theorem index.
