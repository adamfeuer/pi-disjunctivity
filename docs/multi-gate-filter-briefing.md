# Pre-Compiled Multi-Gate Countermodel Filtering and Basis-Point Audits for $\pi$-Disjunctivity and Formal/AI Proof Search

*Technical briefing — 2026-12-25. Author: Adam Feuer.*

> **Scope and open-problem status:** This document is a standalone reader-facing
> technical briefing—not a formal peer-reviewed paper or empirical productivity
> study (a formal methodology manuscript and unifying `BarrierGates.lean` wrapper
> remain on the
> [deferred backlog](standalone-paper-draft.md#deferred-publication-and-companion-artifact-plan)).
> **Hexadecimal disjunctivity of $\pi$ (`PiHexadecimalDisjunctivity`), root
> open-interval visitation $H(\pi)$, universal BBP recurrence visitation `V`,
> and Milestone M4 remain completely open.** Kernel-checked Lean 4 declarations
> (verified under Lean/Mathlib `v4.37.0-rc1` with standard axioms in
> [`Test.lean`](../Test.lean)) are explicitly distinguished below from
> paper-level and external-literature theorems. Cost percentages (`~2–5%` at
> `Gate 0`) and portfolio splits (`K = 2`, `~80/20` Primary + Scout) are
> **provisional, unmeasured, reversible heuristics** scheduled for evaluation at
> the Cycle 9 process review.

---

## 1. Two Failure Modes in Open-Problem Formal and AI Proof Search

When human mathematicians or AI-assisted theorem-proving loops attack a genuinely
open conjecture inside a proof assistant such as Lean 4, two structural failure
modes repeatedly consume scarce engineering and reasoning budget:

1. **Late counterexample discovery after heavy formalization spend:**
   In library-building formalization (porting a known textbook proof), every
   intermediate lemma is already known to lie on a valid path. In *open-problem*
   proof search, most plausible intermediate reductions subtly discard a
   necessary hypothesis of the target constant. Without pre-cached negative
   controls, an agent or researcher can spend thousands of lines of Lean proving
   genuine, non-trivial intermediate theorems before discovering that an
   avoiding sequence satisfies every retained premise.
2. **Representation lock-in ("framing bias") versus route thrashing:**
   An early lossless equivalence $T \iff V$ fixes a coordinate frame. Even when
   $T$ and $V$ have identical truth values, **logical equivalence does not
   guarantee equal proof-search tractability** under bounded compute. In an
   AI + Lean codebase, four forces lock subsequent search into the incumbent
   frame:
   - *API gravity:* once 30+ modules exist for a particular recurrence,
     extending that API is locally easier than starting from an unformalized
     defining identity;
   - *autoregressive context priming:* handoffs, variable names, and failed-route
     logs prime future prompts with the incumbent representation's vocabulary;
   - *literature inheritance:* adopting a classic reduction (such as 1D
     Bailey–Crandall rational forcing) silently imports its unsolved bottlenecks;
     and
   - *scope discipline:* strict milestone contracts keep agents focused on `V`
     unless the root equivalence is kept visible.

   Conversely, abandoning a route every time an estimate is hard causes
   **unproductive thrashing**. Effective open-problem proof search aims to pair
   early pre-formalization falsification with symmetric rules separating
   coordinate-frame artifacts from genuine dead ends.

---

## 2. Layer 1 — The Pre-Compiled 4-Gate Countermodel Atlas

In this project, the root target `PiHexadecimalDisjunctivity`
(`IsDisjunctive 16 Real.pi` in
[`Conjectures.lean`](../PiDisjunctivity/Conjectures.lean)) is equivalent to
density of $\{\operatorname{fract}(16^n \pi) : n \in \mathbb{N}\}$ in $[0, 1]$
(`piHexadecimalDisjunctivity_iff_orbitClosure` in
[`OrbitEquivalence.lean`](../PiDisjunctivity/OrbitEquivalence.lean)) and reduces
to arbitrarily late open-interval visits $H(\pi)$, which in turn are
bidirectionally equivalent ($H(\pi) \iff V$) to arbitrarily late open-interval
visits of the zero-initialized BBP recurrence
$$y_0 = 0, \qquad y_{n+1} = \operatorname{fract}\bigl(16 y_n + A(n)\bigr), \qquad A(n) = \frac{4}{8n+1} - \frac{2}{8n+4} - \frac{1}{8n+5} - \frac{1}{8n+6}$$
at index $n + 1$ ([`Orbit.lean`](../PiDisjunctivity/BBP/Orbit.lean),
[`Tail.lean`](../PiDisjunctivity/BBP/Tail.lean),
[`OrbitCriteria.lean`](../PiDisjunctivity/OrbitCriteria.lean)).

Under the repository's discovery program
([m4-cross-field-discovery-program.md](m4-cross-field-discovery-program.md#2-mandatory-4-gate-countermodel-filter)),
proposed invariants and proof sketches must first address four pre-cached
negative-control families on paper (explaining any inapplicable screen) before
Lean formalization:

| Gate | Negative-Control Family | Selected Kernel-Checked Lean 4 Declarations & Key Hypotheses | Paper-Level / External Literature Controls | Proof Attempts Screened Out |
| --- | --- | --- | --- | --- |
| **Gate 1: Wall-C & rational-orbit impostors** | Zero-initialized or altered-seed recurrences $y_{n+1} = \operatorname{fract}(16 y_n + c_n)$ mimicking BBP decay, smoothness, $K$-monotonicity, or top-octave prime poles while permanently avoiding intervals | [`WallCAvoidingModels.lean`](../PiDisjunctivity/BBP/WallCAvoidingModels.lean): `nullBBPFour_hasSum_zero`, `nullBBPFourRecurrence_avoids` ($n \ge 1 \implies y_{n+1}^{(4C)} \in (0, 1/40)$), `nullBBPFourCompressionConst_ne_zero` ($1 \le \ell \le 7$, or $\ell = 0 \land h \ge 1$), `prod_top_octave_primes_dvd_nullBBPFourPartialSumRat_den` ($p \in (4n+3, 8n+7]$); `wallCFKernel_nonneg`, `wallCFRecurrence_avoids` ($y_{n+1}^{(F)} \in (31/350, 11/21)$), `prod_top_octave_primes_dvd_wallCFPartialSumRat_den` ($p \in (\max(7, 4n+7), 8n+7]$); `mirrorBBP_hasSum_pi`, `prod_top_octave_three_mod_four_primes_dvd_mirrorBBPPartialSumRat_den`, `not_prime_dvd_mirrorBBPPartialSumRat_den_of_top_octave_one_mod_four` ($p > 4n+3, p \equiv 1 \pmod 4$). [`AlteredSeedCountermodel.lean`](../PiDisjunctivity/BBP/AlteredSeedCountermodel.lean): `cantorAlteredSeed_injective`, `bbpAlteredRecurrence_cantorAlteredSeed_mem_Ioo` ($y_{n+1} \in (1/8, 1/5)$ with exact forcing $A(n)$). [`CancellingDipoleCountermodel.lean`](../PiDisjunctivity/BBP/CancellingDipoleCountermodel.lean): `dipoleOrbit_avoids` ($K \ge 1$, $y_{n+1} \in [112/585, 4/15)$), `dipoleForcingRat_den_odd_and_poly` (odd $\le C(n+1)^{2K+8}$), `dipoleForcing_k_monotone` ($j \le K$), `dipoleForcing_bbp_asymptotic` ($n \ge 1$). [`TwoAdicSmoothCountermodel.lean`](../PiDisjunctivity/BBP/TwoAdicSmoothCountermodel.lean): `mahlerB_twoAdic_isometry`, `mahlerG_twoAdic_isometry`, `mahlerG_den_odd_and_poly` (odd $\le C(n+1)^{r+K+3}$), `mahlerOrbit_avoids`. [`HausdorffChebyshev.lean`](../PiDisjunctivity/Moments/HausdorffChebyshev.lean) & [`HausdorffLeibnizCollapse.lean`](../PiDisjunctivity/Moments/HausdorffLeibnizCollapse.lean): `hausdorff_moment_width_le`, `hausdorff_poly_den_finite`, `fixed_poly_den_hausdorff_collapse`. [`AcceleratedFiveAdicShadow.lean`](../PiDisjunctivity/BBP/AcceleratedFiveAdicShadow.lean): `teleStarShadowRat_val5` ($r \ge 1, N = (5^{2r}-1)/8, k = \lfloor N/2\rfloor$). [`CollisionVisitationBridge.lean`](../PiDisjunctivity/BBP/CollisionVisitationBridge.lean): `prime_dvd_bbpAccelShadowRat_den_iff_nullBBP` ($N \ge 1, k \le N, p > 4N+3, p \equiv 1 \pmod 4$), `nullBBPAccelShadow_all_pairs_collide` ($2k \le N+1, H > 0, 16^L (4/15)^k \le 1/H$). | Exponential Weil height PNT comparison ($\log v_{n+1} = 8n + o(n)$ on $4C, F$ vs. $6n + o(n)$ on $A$; [m4-adelic-wall-c.md](m4-adelic-wall-c.md)); finite-scale irrational twists $R_B = 4C + 16^{-B}(A - 4C)$ ([m4-collision-visitation-bridge.md](m4-collision-visitation-bridge.md)) and $7$-pole $3$-adic twists $\tilde{R}_B = 4C + 3^{-B}(A - 4C)$ ([m4-exceptional-direction-lifts.md](m4-exceptional-direction-lifts.md)); carry-free $\mathbb{F}_2((T^{-1}))$ Countermodel **2E** ([m4-sprint-stoneham-ff-mahler.md](m4-sprint-stoneham-ff-mahler.md)) | Seed-blind forcing arguments; finite $K$-monotonicity or $C^r(\mathbb{Z}_2)$ smoothness; complete-period $5$-adic grid size alone; pure top-octave $\{1,5\}\bmod 8$ pole counts; raw denominator height bounds |
| **Gate 2: Generic missing-word Cantor points ($\xi \in 3 + K_w$)** | Self-similar missing-word Cantor subsets $3 + K_w \subset 3 + X_w$ ($\dim_H \ge \log_{16}(13)$) carrying atomless ergodic Bernoulli measure $\mu_w$ | None (external metric/ergodic theorems retained as paper-level screens; root missing-word equivalence checked via `isDisjunctive_iff_hitsHexadecimalIntervals` in [`OrbitCriteria.lean`](../PiDisjunctivity/OrbitCriteria.lean)) | Published theorems (Kleinbock–Lindenstrauss–Weiss 2004; Weiss 2001; Host 1995; Hochman–Shmerkin 2015; Mosquera–Shmerkin 2018; [m4-non-shadow-obstructions.md](m4-non-shadow-obstructions.md) §§2.1, 3.2): $\mu_w$-a.e. $\xi \in 3 + K_w$ has $\mu(\xi) = 2$, Mahler $S$-number exponents $w_d(\xi) = d$ ($\forall d \ge 1$), normality in every **non-power-of-$2$** integer base, and $\xi^2$ normal in every base $b \ge 2$; separately, for each fixed countable subfield $F \subset \mathbb{C}$ with $\pi \notin \overline{F}^{\,\mathrm{alg}}$, $\mu_w$-a.e. $\xi \in 3 + K_w$ satisfies $\xi \notin \overline{F}^{\,\mathrm{alg}}$ | Arguments factoring *solely* through $\mu(\pi)$, Mahler $S$-number type, transcendence over a fixed $\pi$-independent countable field, marginal base-$3$/$5$/$10$ normality of $\pi$, or base-$16$ normality of $\pi^2$ |
| **Gate 3: $\mu = 2$ automatic & low-complexity models** | $2$-automatic ($16$-automatic) numbers (including $\mu = 2$ witnesses) and positive-characteristic period analogues | [`MultiShiftNonCollapse.lean`](../PiDisjunctivity/BBP/MultiShiftNonCollapse.lean) proves the irrational threshold `irrational_cofinal_fract_mem_Ioo` ($\delta < 1/17$) and rational boundary `rat_one_div_seventeen_fract_not_mem_Ioo` ($\beta = 1/17$) flanking the Thue–Morse survivor | Thue–Morse–Mahler constants ($\mu = 2$ by Bugeaud 2011, including $\tau_{\mathrm{TM}}$ over $\{0, \mathrm{F}\}$ in base $16$ with $1/17 < 16/257 < \tau_{\mathrm{TM}} < 271/4352 < 1/16$; [m4-multishift-noncollapse.md](m4-multishift-noncollapse.md)), Kempner series $\sum_{k \ge 0} B^{-2^k}$ in bases $B = 2^u \ge 2$ (bounded CF partial quotients, hence $\mu = 2$, by Shallit 1979; [m4-line3-kempner-wall.md](m4-line3-kempner-wall.md)), additional $2$-automatic $2$-kernel test streams (paperfolding, Rudin–Shapiro, Baum–Sweet; [m4-cross-field-discovery-results.md](m4-cross-field-discovery-results.md)), and Carlitz period analogue $\Pi_q^{-1} \in \mathbb{F}_q((T^{-1}))$ (non-disjunctive for all $q \ge 2$ by Firicel 2010/2013) | Non-automaticity or digit-diversity proofs relying solely on $\mu(\pi) < 7.10321$, generic Hankel-rank heuristics without $\pi$'s defining equation, or $\delta < 1/17$ irrationality bounds |
| **Gate 4: Measure-to-point gap** | Atomless measures $\mu_w$ on $3 + K_w$ where $\mu_w$-measure-zero exceptional sets may still contain the specified point $\pi$ (and may even be uncountable) | None (paper-level quantifier screen) | Shmerkin (2019) / Wu (2019) intersection-dimension upper bounds and Fourier-decay theorems on self-similar measures ([m4-non-shadow-obstructions.md](m4-non-shadow-obstructions.md) §3.2) | Ergodic, Hausdorff-dimension, or almost-everywhere Fourier-decay arguments lacking an algebraic/analytic mechanism pinning the single point $\pi$ |

---

## 3. Four Worked Pre-Formalization Eliminations

To see how pre-compiled negative controls steer proof search away from dead-end
formalizations, consider four concrete candidate strategies evaluated during M4:

### Walkthrough A — Improving $\mu(\pi)$ or proving decimal normality of $\pi$ (stopped at Gate 2)
- *Candidate idea:* Combine Zeilberger–Zudilin's irrationality measure bound
  $\mu(\pi) < 7.10321$ ($\mu(\pi) \le 7.103205334137\dots$, Zeilberger–Zudilin
  2020; or a future improvement toward $\mu(\pi) = 2$) with missing-digit Cantor
  geometry, or deduce hexadecimal disjunctivity from a hypothetical proof that
  $\pi$ is normal in base $10$ or base $3$.
- *Pre-compiled test:* Substitute a $\mu_w$-typical point $\xi \in 3 + K_w$
  (omitting hex word $w$). By Gate 2's external metric theorems, $\mu_w$-almost
  every $\xi \in 3 + K_w$ *already* achieves the sharpest possible irrationality
  exponent $\mu(\xi) = 2$ and is *already* normal in base $3$ and base $10$, yet
  omits $w$ in base $16$ (and even single-digit Cantor avoidance requires
  $\mu > \tau_{\mathrm{crit}} \approx 42.96$ for naive rational-proximity
  thinning; [m4-non-shadow-obstructions.md](m4-non-shadow-obstructions.md)).
- *Outcome:* Both single-invariant architectures are rejected on paper before
  writing Diophantine or cross-base Lean infrastructure.

### Walkthrough B — Top-octave $\{1, 5\} \bmod 8$ prime pole survival in accelerated shadows (stopped at Gate 1; certified in Lean)
- *Candidate idea:* In Cycle 4's accelerated rational shadow
  $R_{N,k} = (16/15)^k \sum_{j=0}^k (-1)^j \binom{k}{j} S_{N-j}$, primes
  $p \in (4N + 3, 8N + 5]$ with $p \equiv 1 \text{ or } 5 \pmod 8$ can appear in
  the reduced denominator with multiplicity at most $1$—governed for
  $N \ge 1, k \le N$ by `topOctave_prime_dvd_bbpAccelShadowRat_den_iff`
  ($p \mid \operatorname{den}(R_{N,k}) \iff \neg(p \mid F_k(N - \lfloor p/8\rfloor))$,
  where $F_k := \mathrm{bbpBackwardLinearCoeff}\ k$ denotes the backward-difference
  linear-form coefficient, distinct from Wall-C forcing $F(n)$, with sporadic
  half-order cancellation certified at $(N, k, p) = (33, 16, 257)$ by
  `bbpAccelShadowRat_halfOrder_vanishing_witness`). Could proving cofinal
  survival of these top-octave prime poles force large multiplicative orders and
  near-linear collision counts `ratHexNearCollisionCount`?
- *Pre-compiled test:* Substitute Gate 1's null-BBP rational forcing $4C(n)$
  (whose series sums to $0$, not $\pi$). Although small $1 \bmod 4$ primes
  $\le 4N + 3$ can divide $\operatorname{den}(A(j) - 4C(j))$ (for example,
  $A(1) - 4C(1) = 118/165$ has denominator factor $5$), for all $N \ge 1$,
  $k \le N$, and **top-octave primes $p > 4N + 3$ with $p \equiv 1 \pmod 4$**,
  `not_prime_dvd_bbp_sub_nullBBP_accelShadow_den` proves
  $\neg\bigl(p \mid \operatorname{den}(R_{N,k} - R_{N,k}^{(4C)})\bigr)$, yielding
  the exact pole-survival equivalence
  $$p \mid \operatorname{den}(R_{N,k}) \iff p \mid \operatorname{den}(R_{N,k}^{(4C)})$$
  (`prime_dvd_bbpAccelShadowRat_den_iff_nullBBP` in
  [`CollisionVisitationBridge.lean`](../PiDisjunctivity/BBP/CollisionVisitationBridge.lean)).
  Yet $\lvert R_{N,k}^{(4C)}\rvert \le \frac{1}{2}(4/15)^k$ for $2k \le N + 1$
  (`abs_nullBBPAccelShadow_le`), so whenever $H > 0$ and
  $16^L (4/15)^k \le 1/H$, **every** pair of shifts in $[0, L)$ collides:
  `ratHexNearCollisionCount (nullBBPAccelShadowRat N k) L H = L * (L - 1) / 2`
  (`nullBBPAccelShadow_all_pairs_collide`).
- *Outcome:* Pure top-octave $\{1, 5\} \bmod 8$ pole survival is retired
  permanently as a collision discriminator, redirecting effort to invariants that
  couple $\{1, 5\} \bmod 8$ and $\{3, 7\} \bmod 8$ strata or track exact
  $5$-adic primary directions.

### Walkthrough C — Importing effective $abc$ on fixed-rational-target BBP prefix triples (stopped at Gate 1 / paper Chebyshev audit)
- *Candidate idea:* Assume an effective $abc$ conjecture as a conditional
  hypothesis and apply it to the reduced fractional BBP prefix
  $y_{n+1} = \{S_n\} = u_{n+1} / v_{n+1}$ ($\gcd(u_{n+1}, v_{n+1}) = 1$,
  $v_{n+1} = \operatorname{den}(S_n)$, $\log v_{n+1} = 6n + o(n)$) around a
  fixed rational target $a/b \in \mathbb{Q}$ ($b > 0, \gcd(\lvert a\rvert, b) = 1$)
  via the additive identity $u_{n+1} + (v_{n+1} - u_{n+1}) = v_{n+1}$ (for
  $a = 0$) or $a v_{n+1} + (b u_{n+1} - a v_{n+1}) = b u_{n+1}$ (for $a \neq 0$).
- *Pre-compiled test:* Bound the repeated prime-power contribution across the
  entire reduced denominator $v_{n+1} \mid \operatorname{lcm}(1, \dots, 8n + 6)$.
  Paper Chebyshev bounds ([m4-2026-playbook-audit.md](m4-2026-playbook-audit.md)
  Track 2) show that every prime $p > \sqrt{8n + 6}$ divides $v_{n+1}$ at most
  once, so
  $$0 \le \log\frac{v_{n+1}}{\operatorname{rad}(v_{n+1})} \le \psi(8n + 6) - \theta(8n + 6) = O(\sqrt{n}) \implies \frac{\log\operatorname{rad}(v_{n+1})}{\log v_{n+1}} = 1 - O(n^{-1/2}) \to 1.$$
  For all sufficiently large $n$ ($v_{n+1} > \max(1, b)$, so $0 < u_{n+1} < v_{n+1}$
  and $b u_{n+1} - a v_{n+1} \neq 0$): at $a = 0$,
  $u_{n+1} + (v_{n+1} - u_{n+1}) = v_{n+1}$ is already a primitive positive
  $abc$ triple of height $v_{n+1}$ and radical $\ge \operatorname{rad}(v_{n+1})$;
  for fixed $a \neq 0$, dividing $a v_{n+1} + (b u_{n+1} - a v_{n+1}) = b u_{n+1}$
  by $g := \gcd(\lvert a v_{n+1}\rvert, \lvert b u_{n+1}\rvert) \mid \lvert a b\rvert$
  (using $\gcd(u_{n+1}, v_{n+1}) = 1$) and ordering signs onto $A + B = C$
  ($A, B, C \in \mathbb{Z}_{>0}, \gcd(A, B) = 1$) yields a primitive $abc$
  triple of height $C \le (\lvert a\rvert + b) v_{n+1} = O_{a,b}(v_{n+1})$ whose
  radical satisfies
  $$\operatorname{rad}(A B C) \ge \frac{\operatorname{rad}(v_{n+1})}{\operatorname{rad}(g)} \ge \frac{\operatorname{rad}(v_{n+1})}{\lvert a b\rvert} \ge \frac{v_{n+1}^{1 - O(n^{-1/2})}}{\lvert a b\rvert}.$$
  Thus any effective $abc$ bound $C_\varepsilon \operatorname{rad}(A B C)^{1+\varepsilon}$
  with fixed exponent slack $\varepsilon > 0$ asymptotically exceeds the
  $O_{a,b}(v_{n+1})$ triple height without constraining $y_{n+1}$.
- *Outcome:* Conditional `abc` formalization for these fixed-target prefix
  triples is skipped.

### Walkthrough D — Partial separators versus surviving finite-scale twists
Pre-compiled controls also clarify **exactly how much** a positive theorem
achieves and where the next barrier sits:
- [`MultiShiftNonCollapse.lean`](../PiDisjunctivity/BBP/MultiShiftNonCollapse.lean)
  uses `irrational_pi` to prove that $\operatorname{fract}(16^n \pi)$
  (`pi_orbit_cofinal_mem_Ioo`) and the fractional parts
  $\operatorname{fract}\bigl(\mathrm{bbpMultiShiftPrefix}\ d\ u\ n\bigr) = \operatorname{fract}\bigl(\sum_{j < d} u_j S_{n+j}\bigr)$
  of every finite integer-weight prefix combination with nonzero integer
  multiplier $M_u = \sum_{j < d} u_j 16^j \neq 0$ (shadowing the scaled real
  orbit $\operatorname{fract}(16^n (M_u \pi))$,
  `bbpMultiShiftPrefix_cofinal_mem_Ioo`) visit $(\delta, 1 - \delta)$ cofinally
  for all $\delta < 1/17$, while `nullBBPFour_shift1_not_mem_Ioo` ($u = (-1, 1)$,
  $M_u = 15$, $n \ge 1$) and `wallCF_shift3_not_mem_Ioo` ($u = (-1, 0, 0, 1)$,
  $M_u = 4095$, $n \ge 15$) keep those specific shifted differences of $4C$ and
  $F$ outside $(1/18, 17/18)$. Gate 3's $2$-automatic Thue–Morse series
  $\tau_{\mathrm{TM}} \in (16/257, 271/4352) \subset (1/17, 1/16)$ immediately
  explains why pushing from $\delta < 1/17$ to $\delta = 1/16$ (infinitely many
  hex digits of $\pi$ outside $\{0, \mathrm{F}\}$) requires structure beyond
  irrationality alone.
- [`ExceptionalDirectionLift.lean`](../PiDisjunctivity/BBP/ExceptionalDirectionLift.lean)
  proves an $(r, Y)$-uniform $O_I(1)$ upper bound on `5`-adic directions
  $c < 5^{2r}$ whose length-$L_r$ window misses $(a, b)$ for any residual $Y$,
  and constructs the projectively compatible BBP direction tower `bbpPrimaryDir`
  ($a_{r+1}^{(A)} \equiv a_r^{(A)} \pmod{5^{2r}}$). Defining the analogous
  cutoff primary direction $a_r^{(M)} \in \mathbb{Z}/5^{2r}\mathbb{Z}$ and
  residual $Y_r^{(M)} = R_{N_r, k_r}^{(M)} - a_r^{(M)} / 5^{2r}$ for each model
  $M$ ([m4-exceptional-direction-lifts.md](m4-exceptional-direction-lifts.md)
  §§3–4.1), exact rational diagnostics at $r = 3$ ($q_3 = 15625, L_3 = 390$)
  verify that actual BBP $A$ ($a_3^{(A)} = 14159$) has **`0 / 15,625`
  exceptional directions** across $(1/4, 1/2)$, $(3/4, 7/8)$, and all $16$ raw
  and $10^{-4}$-margin-shrunk single-hex-digit intervals, whereas on their
  tested avoided intervals ($4C$ with $a_3^{(4C)} = 4489$ and $A_*$ with
  $a_3^* = 0$ on $(1/4, 1/2)$ & $(3/4, 7/8)$; $F$ with $a_3^{(F)} = 10370$ on
  $(3/4, 7/8)$, while $F$ visits $(1/4, 1/2)$ with $\mathcal{E}_3^{(F)}(1/4, 1/2) = \{4120\} \not\ni 10370$)
  each control's exceptional list contains its own primary direction
  $a_3^{(M)}$. Yet Gate 1's $7$-pole $3$-adic twist
  $\tilde{R}_{200000} = 4C + 3^{-200000}(A - 4C)$ shares $A$'s primary directions
  $a_1, a_2, a_3 = [9, 409, 14159]$ while its $(1/4, 1/2)$ exceptional list
  $\{1659, 7909, 11034, 14159\}$ contains $a_3^{(\tilde{R}_{200000})} = 14159$,
  pinpointing the exact height / complementary-sum `25`-decimation question
  queued for Cycle 7.

---

## 4. Layer 2 — Basis-Point Audits and the `Gate 0`–`Gate 3` Scout Funnel

*(Note on terminology: the **4-Gate Countermodel Filter** in §2 numbers its four
negative-control families `Gate 1`–`Gate 4`, whereas the **cost-escalation
funnel** below numbers its four sequential investment stages `Gate 0`–`Gate 3`.)*

Notice a crucial feature of Gate 1's impostor $4C(n)$: its series sums to **$0$**,
not $\pi$. It fools local-pole BBP arguments only because passing from $\pi$ to
the 1D recurrence $y_{n+1} = \operatorname{fract}(16 y_n + A(n))$ discarded
global analytic and geometric identities of $\pi$ ($e^{i\pi} + 1 = 0$,
multidimensional period integrals, and Wronskian determinants). Meanwhile, the
root Lean interfaces—[`Conjectures.lean`](../PiDisjunctivity/Conjectures.lean),
[`OrbitEquivalence.lean`](../PiDisjunctivity/OrbitEquivalence.lean),
[`OrbitCriteria.lean`](../PiDisjunctivity/OrbitCriteria.lean), and fixed nonzero
rational-affine invariance
$H\bigl((r : \mathbb{R})\pi + (s : \mathbb{R})\bigr) \iff H(\pi)$ for fixed
$r, s \in \mathbb{Q}, r \neq 0$ in
[`AffineOrbit.lean`](../PiDisjunctivity/AffineOrbit.lean)—have **zero dependency
on BBP**.

To counter BBP sunk-formalization lock-in without causing route thrashing,
[meta-proof-plan.md](meta-proof-plan.md#basis-point-audits-and-bounded-multi-basis-exploration)
pairs a **Level `2.5` Basis-Point Audit** (run every 3 cycles at Strategy Reviews
or sooner on a repeated same-wall stall `R_same >= 2`) with four operational
controls:

1. **Three-way `Gate 0` countermodel classification:**
   Every `Gate 0` paper litmus check (~2–5% of a cycle's cost, provisional
   unmeasured order-of-magnitude estimate) classifies any blocking object into
   one of three categories:
   - *(i) Target-domain counterexamples* satisfying every premise of the
     proposed theorem (such as $\xi \in 3 + K_w$ for a claim depending only on
     $\mu(\pi) = 2$) $\implies$ **retire the claim immediately**;
   - *(ii) Frame-specific countermodels* defeating only a restricted coordinate
     mechanism (such as $4C(n)$ defeating 1D local-pole BBP arguments)
     $\implies$ **retire that restricted mechanism, and flag the coordinate frame
     for a Basis-Point Audit if every visible invariant in the frame is
     mimicked**; or
   - *(iii) Cross-domain analogues* (such as $\Pi_q^{-1} \in \mathbb{F}_q((T^{-1}))$)
     $\implies$ **use to locate potential friction points, without treating them
     as automatic refutations of real-number theorems**.
2. **Staged `Gate 0` $\to$ `Gate 3` escalation for orthogonal non-BBP scouts:**
   Alternative defining representations of $\pi$—currently ranked in
   [m4-non-bbp-candidate-bases.md](m4-non-bbp-candidate-bases.md) as **`(S1)`**
   tunable multidimensional period integrals and Padé/Beukers/Wronskian families
   (incorporating $\mathbb{Q}(i)/\mathbb{Q}(\zeta_8)$ contours), **`(S2)`**
   multi-radix $\times 16, \times p$ topological coupling on the circle
   accumulation set $\Omega_{16}(\pi) \subseteq \mathbb{R}/\mathbb{Z}$, and
   **`(S3)`** differential–Mahler / hybrid $\exp$–Mahler separation—earn Lean
   investment only sequentially:
   - **`Gate 0` (Paper Litmus Filter):** Verify that the candidate uses a
     defining identity of $\theta = r\pi + s$ ($r, s \in \mathbb{Q}, r \neq 0$)
     unsatisfied by $\mu_w$-typical $\xi \in 3 + K_w$ and test against collapsing
     impostor kernels.
   - **`Gate 1` (Exact-Arithmetic Scale & Slack Probe — paper or Python, zero Lean):**
     Test mechanism-appropriate downstream invariants across scales against
     impostors and estimate asymptotic exponent slack $\Delta = \text{Gain} - \text{Loss}$
     (for rational-approximation routes such as `(S1)`, concrete observables
     include Wronskian rank, multiplicative order $\operatorname{ord}_{q_{n,\mathrm{odd}}}(16)$,
     post-preperiod usable shift windows, occupied $16^w$-cells, same-cell
     collisions $C_{n,w}$, and `ratHexNearCollisionCount`).
   - **`Gate 2` (Adversarial Paper Bridge):** Reduce to root interval hitting
     (or an explicitly separated weaker open $\pi$ benchmark) and subject the
     paper argument to an exploratory adversarial critic pass, leaving **at most
     one** (including zero) non-conjunctive, non-reformulative analytic
     obligation that supplies identifiable new $\pi$ leverage **and a
     discriminating next test** (this exploratory critic pass never substitutes
     for mandatory independent changed-file review on committed artifacts).
   - **`Gate 3` (Lean 4 Formalization):** Only `Gate 2` survivors earn Lean
     formalization budget.
3. **Provisional `K = 2` portfolio & symmetric stopping triggers (no sunk-cost immunity):**
   Under the provisional, unmeasured, reversible ~80/20 (`Primary` + `Scout`)
   pilot (preserving the one-active-helper/reviewer ceiling and completing any
   already queued high-value binary test on the Primary track before launching a
   scout at the review/stall trigger), **both BBP and non-BBP tracks obey the
   same four stopping/demotion rules**: negative asymptotic exponent slack
   $\Delta < 0$, representation impostor seal, three-cycle premise-renaming stall
   (`R_same = 3`), and `Gate 2` dominance crossover.
4. **Clean-room scouts & the 5-line Plain-English Frame Card:**
   Initial scout prompts receive only the BBP-free root goal and `Gate 0`
   barriers (withholding `BBP/*` modules until `Gate 2`–`Gate 3` integration to
   avoid context priming), while a 5-line jargon-free **Plain-English Frame
   Card** at the top of [m4-handoff.md](m4-handoff.md) lets a human reviewer
   spot framing blind spots asynchronously.

---

## 5. Adapting This Pattern to Other Open-Problem Formalization Projects

Although developed for hexadecimal disjunctivity of $\pi$ and not yet
empirically benchmarked across projects, the underlying design pattern is
intended to offer five transferable practices for hard open conjectures in
formal and AI-assisted proof search:

1. **Formalize and cache negative controls early, not just positive lemmas:**
   Kernel-checked countermodels (such as
   [`WallCAvoidingModels.lean`](../PiDisjunctivity/BBP/WallCAvoidingModels.lean)
   and
   [`CancellingDipoleCountermodel.lean`](../PiDisjunctivity/BBP/CancellingDipoleCountermodel.lean))
   are intended to certify sharp boundary hypotheses permanently and guard
   against quantifier or domain regressions in later research cycles.
2. **Compile deep external theorems into structured paper-level substitution gates:**
   Even when external theorems (such as fractal Diophantine or cross-base
   ergodic theorems) are too large to formalize immediately in Mathlib,
   recording their exact hypotheses and quantifiers as a pre-formalization
   paper screen aims to filter out dead-end Lean subprojects early.
3. **Keep root problem modules strictly separate from coordinate-frame adapters:**
   Isolating root definitions and equivalences
   ([`Definitions.lean`](../PiDisjunctivity/Definitions.lean),
   [`Conjectures.lean`](../PiDisjunctivity/Conjectures.lean),
   [`OrbitCriteria.lean`](../PiDisjunctivity/OrbitCriteria.lean),
   [`AffineOrbit.lean`](../PiDisjunctivity/AffineOrbit.lean)) from coordinate
   machinery (`PiDisjunctivity/BBP/*`) lets alternative bases plug directly into
   the root goal without dismantling earlier formalizations.
4. **Distinguish frame-artifact countermodels from target counterexamples:**
   When a countermodel blocks an active route, testing whether it mimics the
   *root object* or only the *lossy projection* retained by the current
   representation helps signal when to audit the basis point rather than abandon
   the conjecture.
5. **Gate Lean formalization behind exact-arithmetic probes and single-gap paper bridges:**
   Requiring `Gate 0` $\to$ `Gate 1` $\to$ `Gate 2` survival before `Gate 3`
   is designed to concentrate Lean formalization effort where kernel checking
   delivers durable mathematical value: discriminating reductions, sharp
   boundary countermodels, and standalone positive theorems.
