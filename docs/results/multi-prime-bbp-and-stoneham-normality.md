# Multi-prime BBP normality, Stoneham dichotomy, and Weyl-free disjunctivity

This guide summarizes the **13 standalone positive Lean 4 modules** in
`PiDisjunctivity/Stoneham/` (12 modules) and
[PiDisjunctivity/OneSidedBBPDisjunctivity.lean](../../PiDisjunctivity/OneSidedBBPDisjunctivity.lean),
all kernel-checked with zero `sorry` and standard axioms only
(`[propext, Classical.choice, Quot.sound]`).

These theorems establish unconditional base-$b$ normality and disjunctivity for
broad multi-prime, infinite-prime, and squarefree-prime BBP-type series—and
characterize precisely where those methods break down before reaching dense-prime
constants such as $\log 2$ or $\pi$.

## 1. Incomplete exponential sums on $S$-smooth moduli

**Modules:**
[Normality.lean](../../PiDisjunctivity/Stoneham/Normality.lean),
[DivisorBound.lean](../../PiDisjunctivity/Stoneham/DivisorBound.lean),
[WeylDifferencing.lean](../../PiDisjunctivity/Stoneham/WeylDifferencing.lean),
[SimultaneousLTE.lean](../../PiDisjunctivity/Stoneham/SimultaneousLTE.lean),
[MultiPrimeExpSum.lean](../../PiDisjunctivity/Stoneham/MultiPrimeExpSum.lean).

Fix an integer base $b \ge 2$ and a finite nonempty set $S$ of primes coprime to
$b$. Using simultaneous Lifting-the-Exponent (LTE) polynomialization of
$b^x \bmod p^e$, ultrametric leading-denominator control, and Vaughan Lemma 2.4
Weyl differencing, the library proves an elementary power-saving bound for
incomplete geometric exponential sums

$$
\left|\sum_{n=0}^{L-1} e\!\left(\frac{h \, b^n}{M}\right)\right| \ll L \, M^{-\eta}
$$

for every $S$-smooth modulus $M$, every residue $h$ coprime to the relevant
prime-power factors, and every interval length $L \ge M^\delta$ ($\delta > 0$),
including explicit constant tracking and two-tier extensions where a squarefree
prime factor $Q$ accompanies the smooth modulus.

## 2. $S$-smooth BBP and multi-prime Stoneham normality

**Modules:**
[PlateauHelpers.lean](../../PiDisjunctivity/Stoneham/PlateauHelpers.lean),
[SmoothBBPNormal.lean](../../PiDisjunctivity/Stoneham/SmoothBBPNormal.lean),
[MultiStonehamNormal.lean](../../PiDisjunctivity/Stoneham/MultiStonehamNormal.lean).

Applying the incomplete exponential-sum engine to the discrepancy criterion for
base-$b$ normality (`IsNormalInBase b x`, which implies `IsDisjunctive b x`)
establishes:

- **$S$-smooth BBP constants:** For every integer base $b \ge 2$ and every
  finite nonempty set $S$ of primes coprime to $b$, the $S$-smooth BBP constant
  $\theta_{\mathrm{smooth}}(b; S)$ is unconditionally normal and disjunctive in
  base $b$.
- **Finite weighted sums of Stoneham constants:** Every finite positive-weighted
  sum of Stoneham constants $\sum_{r=1}^s w_r \alpha_{b, c_r}$ whose bases
  $c_r$ are pairwise multiplicatively independent (`PairwiseMultIndep`) or
  dependent powers of primes is unconditionally normal in base $b$.

## 3. Sharp composite-base dichotomy ($b = 2, g = 247$)

**Module:**
[WeightedStonehamDichotomy.lean](../../PiDisjunctivity/Stoneham/WeightedStonehamDichotomy.lean).

Removing the `PairwiseMultIndep` hypothesis for composite bases makes the
positive weighted-sum theorem **false**:

- **Counterexample (`counterexample247`):** At $b = 2$ and composite base
  $g = 247 = 13 \cdot 19$, an explicit 4-term positive integer linear
  combination of Stoneham constants collapses every 6-term BBP block to an
  exact integer, forcing at least $99.60\%$ of its binary digits to be zero and
  proving `¬ IsNormalInBase 2 counterexample247`.
- **Dichotomy counterpart:** Positive weighted sums over dependent prime-power
  bases $c_r = p_r^{a_r}$ remain unconditionally normal, showing that the
  composite-base obstruction is sharp.

## 4. Infinite-prime growing-smoothness and two-tier $e_p = 1$ BBP constants

**Modules:**
[GrowingSmoothBBPNormal.lean](../../PiDisjunctivity/Stoneham/GrowingSmoothBBPNormal.lean),
[ExplicitGrowingSmoothBBP.lean](../../PiDisjunctivity/Stoneham/ExplicitGrowingSmoothBBP.lean),
[TwoTierSquarefreeBBPNormal.lean](../../PiDisjunctivity/Stoneham/TwoTierSquarefreeBBPNormal.lean).

Extending beyond fixed finite prime sets $S$, the library proves normality in
every base $b \ge 2$ for two infinite-prime families:

1. **Growing-smoothness BBP constants $\theta_{\mathrm{grow}}(b; y)$:** Both
   an adaptive growing-smoothness threshold (`GrowingSmoothBBPNormal.lean`) and
   the explicit computable threshold
   $y(m) = \max(\mathrm{minFac}(b + 1), \lfloor \log_2 \log_2 \log_2 m \rfloor)$
   (`ExplicitGrowingSmoothBBP.lean`) yield unconditionally base-$b$ normal BBP
   constants supported on infinitely many primes.
2. **Two-tier smooth + $e_p = 1$ squarefree-prime BBP constants (`TwoTierSquarefreeBBPNormal.lean`):**
   Combining arithmetic-progression splitting with adaptive Weyl differencing
   degree $d$ crosses the $e_p = 1$ squarefree-prime exponent cliff whenever
   block positions satisfy $n_j \ge Q_j^{3 + \varepsilon}$, proving
   unconditional base-$b$ normality for series carrying squarefree prime
   denominators $Q_j$.

## 5. Weyl-free one-sided BBP disjunctivity without normality

**Module:**
[OneSidedBBPDisjunctivity.lean](../../PiDisjunctivity/OneSidedBBPDisjunctivity.lean).

Disjunctivity does not require equidistribution or Weyl exponential sums. Using
only complete-period $17$-adic rational-grid discrepancy (`< 1 / (2 \cdot 16^w)`)
and signed perturbation transfer—with **zero** `WeylDifferencing` modules in
its transitive import closure—this module constructs a positive irrational BBP
constant `dipole17BBPConst` satisfying both:

- `IsDisjunctive 16 dipole17BBPConst`, and
- `¬ IsNormalInBase 16 dipole17BBPConst`.

It also formalizes the conditional joint `(hcell, hblock)` transfer criterion
for actual $17$-cover BBP prefixes of $\pi$.

## Relationship to $\pi$ and $\log 2$

These positive theorems highlight the exact structural gap separating tractable
sparse/two-tier BBP series from dense-prime series such as $\log 2$ (base $2$,
$c_n = 1/(n+1)$) and $\pi$ (base $16$, BBP forcing $A(n)$): for dense-prime
series, plateau lengths collapse to $L = O(1)$, effective smoothness ratios
vanish ($\delta_{\mathrm{eff}} = O(1/N) \to 0$), and top-octave squarefree
primes $p \in (N/2, N]$ appear at every step rather than at sparse positions
$n_j \ge Q_j^{3+\varepsilon}$.
