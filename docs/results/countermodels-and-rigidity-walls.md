# Countermodels, rigidity walls, and structural obstructions

This guide summarizes the kernel-checked negative-control modules in
`PiDisjunctivity/Moments/` and `PiDisjunctivity/BBP/` alongside established
external fractal-measure theorems that rule out broad classes of partial
approaches to universal visitation `V`.

Every countermodel below is formalized in Lean 4 with zero `sorry` and standard
axioms only (`[propext, Classical.choice, Quot.sound]`).

## 1. Local and smoothness relaxations of the BBP recurrence

### Altered real initial seeds with exact BBP forcing

**Module:**
[AlteredSeedCountermodel.lean](../../PiDisjunctivity/BBP/AlteredSeedCountermodel.lean).

Replacing only the zero initial seed $y_0 = 0$ while keeping the **exact** BBP
forcing sequence $A(n)$ unchanged breaks universal visitation:
`exists_altered_seed_avoiding_bbpRecurrence` constructs an initial seed
$\alpha \in [0, 1)$ whose positive iterates under
$y_{n+1} = \mathrm{fract}(16 y_n + A(n))$ remain strictly inside $(1/18, 14/15)$
for all $n \in \mathbb{N}$ (avoiding $[0, 1/18] \cup [14/15, 1)$ permanently).
Any proof of `V` must therefore use the arithmetic initialization $y_0 = 0$ (or
a fixed rational seed via `RationalEntry.lean`).

### $K$-monotone odd-polynomial-denominator cancelling dipoles

**Module:**
[CancellingDipoleCountermodel.lean](../../PiDisjunctivity/BBP/CancellingDipoleCountermodel.lean).

For any finite monotonicity order $K \in \mathbb{N}$, there exists a strictly
$K$-monotone rational forcing sequence with zero initial seed $y_0 = 0$, odd
polynomial denominators ($O(n^{2K+8})$ / $O(n^{2K+6})$), and exact BBP leading
asymptotic decay $\frac{15}{64 n^2}$ whose weighted sum is non-disjunctive in
base $16$ and whose recurrence avoids more than $92.4\%$ of $[0, 1)$
permanently. Finite monotonicity, positivity, odd polynomial denominators, and
leading decay rate do not force visitation.

### Global $C^r(\mathbb{Z}_2)$ $2$-adic isometries

**Module:**
[TwoAdicSmoothCountermodel.lean](../../PiDisjunctivity/BBP/TwoAdicSmoothCountermodel.lean).

For every finite smoothness order $r$ and monotonicity order $K$, there exists
a zero-initialized forcing sequence extending to a global $C^r(\mathbb{Z}_2)$
exact $2$-adic isometry with odd $3$-power polynomial denominators
$O(n^{r+K+3})$, strict $K$-monotonicity, and exact BBP leading decay whose
rational orbit stays confined to $[112/585, 4/15)$ permanently and whose sum
fails `IsDisjunctive 16`. Finite $2$-adic smoothness therefore does not force
visitation.

## 2. Hausdorff moment rigidity (Wall A)

**Modules:**
[HausdorffChebyshev.lean](../../PiDisjunctivity/Moments/HausdorffChebyshev.lean),
[HausdorffLeibnizCollapse.lean](../../PiDisjunctivity/Moments/HausdorffLeibnizCollapse.lean).

Pushing monotonicity to $K = \infty$ (complete monotonicity, i.e., Hausdorff
moment sequences $c_n = \int_0^1 t^n \, d\mu(t)$) does not escape rational
forcing:

- **Chebyshev–Hausdorff width bound (`HausdorffChebyshev.lean`):** Given the
  first $m$ moments, the feasible width satisfies $U_m - L_m \le 4^{1-m} c_0$,
  yielding finite-prefix uniqueness and finiteness for subexponential
  denominator growth ($\rho < 2$).
- **Leibniz rational collapse (`HausdorffLeibnizCollapse.lean`):** If a signed
  Hausdorff moment sequence satisfies $Q(n) c_n \in \mathbb{Z}$ for a fixed
  nonzero polynomial $Q$, then $c_n$ collapses to a rational function
  $c_n \in \mathbb{Q}(n)$ for all sufficiently large $n$.

## 3. Wall-C rational-forcing avoiding models

**Modules:**
[WallCAvoidingModels.lean](../../PiDisjunctivity/BBP/WallCAvoidingModels.lean),
[FiveAdicNonCancellation.lean](../../PiDisjunctivity/BBP/FiveAdicNonCancellation.lean).

Even within fixed-degree rational forcing $c_n \in \mathbb{Q}(n)$ and $y_0 = 0$:

- **Null BBP forcing $4 C(n)$:** Sums identically to $0$, avoids more than
  $97.5\%$ of $[0, 1)$, yet shares top-octave $(4n+3, 8n+7]$ primorial
  divisibility and non-vanishing prime-compression residues with $A(n)$.
- **Completely monotone rational forcing $F(n)$:** Positive, completely
  monotone, top-octave primorial-divisible, yet its recurrence avoids outside
  $(31/350, 11/21)$.
- **Mirror forcing $-A^-(n) = A(n) - 4 C(n)$:** Sums to $\pi$ with disjoint
  $3 \bmod 4$ top-octave prime support.
- **Unconditional $5$-adic non-cancellation (`FiveAdicNonCancellation.lean`):**
  For actual BBP $S_n$, $v_5(\mathrm{den}(S_n)) = \lfloor \log_5(8n+5) \rfloor$
  with zero $5$-adic cancellation across all $n \in \mathbb{N}$.

## 4. Accelerated $5$-adic shadows, height rigidity, and multi-anchor steering

**Modules:**
[AcceleratedFiveAdicShadow.lean](../../PiDisjunctivity/BBP/AcceleratedFiveAdicShadow.lean),
[CollisionVisitationBridge.lean](../../PiDisjunctivity/BBP/CollisionVisitationBridge.lean),
[ExceptionalDirectionLift.lean](../../PiDisjunctivity/BBP/ExceptionalDirectionLift.lean),
[TwoOrderHeightRigidity.lean](../../PiDisjunctivity/BBP/TwoOrderHeightRigidity.lean),
[CrossAnchorObstruction.lean](../../PiDisjunctivity/BBP/CrossAnchorObstruction.lean).

These five modules establish conditional $5$-adic bridges to `V` paired with
sharp structural obstructions:

1. **Accelerated shadows & telescoping control (`AcceleratedFiveAdicShadow.lean`):**
   Along anchors $N_r = (5^{2r} - 1)/8$, the Borel–Laplace backward-difference
   shadows $R_{N_r, k}$ have Euler-cover-free denominator
   $5^{2r+k} D_{N_r, k}$ ($\gcd(D_{N_r, k}, 10) = 1$) and complete-period
   discrepancy $< 1/5^k$, while the telescoping control $A_*(j) = \frac{16}{8j+1} - \frac{1}{8j+9}$
   shares the exact $5$-adic valuation $-(2r + \lfloor N_r/2 \rfloor)$ yet stays
   bounded away from $(1/16, 15/16)$.
2. **Collision bridge & $4C$ top-octave non-separation (`CollisionVisitationBridge.lean`):**
   Cofinal subquadratic near-collision counts $\le L_r^{1+\varepsilon}$ imply
   `V`, and chord-slope collisions satisfy an unconditional $O(L \log L)$
   average bound over $\mathbb{Z}/5^s\mathbb{Z}$; however, $4C(n)$ has
   **identical** top-octave $1 \bmod 4$ prime pole-survival behavior to $A(n)$
   at every anchor $N \ge 1$ and order $k \le N$ while collapsing to maximal
   $\binom{L}{2}$ near-collisions once $16^L (4/15)^k \le 1/H$.
3. **Uniform $O_I(1)$ exceptional-direction lists (`ExceptionalDirectionLift.lean`):**
   For every open interval $I = (a, b) \subseteq [0, 1]$, at most $O_I(1)$
   directions $c \bmod 5^{2r}$ avoid $I$ over the window $0 \le i < L_r$,
   uniformly in $r \ge 2$ and the complementary real residual $Y_r$; moreover
   the actual primary directions `bbpPrimaryDir r` form a projectively
   compatible $5$-adic tower $a_{r+1} \equiv a_r \pmod{5^{2r}}$. Cofinal
   non-membership of $a_r$ implies `V`, but translation invariance shows list
   size and projective compatibility alone cannot rule out eventual membership.
4. **Two-order $5$-adic height rigidity vs. growing-height twists (`TwoOrderHeightRigidity.lean`):**
   On $\mathrm{span}\{4C, A - 4C\}$, matching normalized $5$-adic shadow
   measurements mod $5^s$ at the two window-accurate orders
   $(34, 35) \cdot 5^{2r-4}$ forces uniqueness $(u, w) = (1, 1)$ whenever
   reduced height satisfies $2H < 5^{s-1}$; conversely, the growing-height
   twist $4C + 3^{-4\cdot 5^{2r-1}}(A - 4C)$ matches actual BBP measurements
   mod $5^{2r+1}$ at **every** order $k$ while avoiding $(1/4, 3/4)$ across
   the entire window $0 \le i < L_r$.
5. **Single-series global multi-anchor block-steering (`CrossAnchorObstruction.lean`):**
   While pinning $S_0 = 47/15$ plus **all** $N$ Pochhammer order differences
   uniquely reconstructs $S_n$ (and cofinal step-$0$ agreement uniquely pins
   fixed-degree rational functions in $\mathbb{Q}(m)$), relaxing to a single
   global computable positive rational series `globalCrossAnchorCoeff` matching
   $M(0) = 47/15$, all Pochhammer steps $0 \le k < N_r - 2 L_r$, all-order
   $\bmod\,5^{2r+1}$ measurement congruences, `bbpPrimaryDir r`, and the
   common-denominator envelope $D' \mid 3^k U_{N_r}$ still allows simultaneous
   avoidance of $(1/16, 15/16)$ across $0 \le i < L_r$ at **every** $r \ge 2$.

## 5. Adelic shift-slack conservation and Cantor linear-form barriers

**Modules:**
[AdelicShiftSlack.lean](../../PiDisjunctivity/BBP/AdelicShiftSlack.lean),
[CantorLinearFormBarrier.lean](../../PiDisjunctivity/BBP/CantorLinearFormBarrier.lean).

1. **Adelic product-formula identity and Shift-Slack Conservation Law (`AdelicShiftSlack.lean`):**
   Separating every nonzero rational $q \in \mathbb{Q}^\times$ into its archimedean modulus $|q|$,
   its $2$-adic absolute value $|q|_2 = 2^{-v_2(q)}$ (`ratTwoAdicAbs`), and its positive odd
   numerator/denominator parts (`ratOddNum`, `ratOddDen`) yields the exact three-factor Ostrowski
   product identity $|q| \cdot |q|_2 \cdot (\mathrm{ratOddDen}(q) / \mathrm{ratOddNum}(q)) = 1$.
   For any real target $\xi \in \mathbb{R}$ and any two distinct rational approximations
   $r_1 \neq r_2 \in \mathbb{Q}$ with $\varepsilon_j = |\xi - r_j| > 0$, odd-denominator LCM
   divisibility forces the parameter-free **Adelic Shift-Slack Conservation Law**:
   $$
   \frac{8 \min(\varepsilon_1, \varepsilon_2)}{|r_2 - r_1|_2}
   \le \frac{16 \varepsilon_1 \varepsilon_2}{(\varepsilon_1 + \varepsilon_2)\,|r_2 - r_1|_2}
   \le \bigl(4\,\mathrm{ratOddDen}(r_1)\,\varepsilon_1\bigr)\bigl(4\,\mathrm{ratOddDen}(r_2)\,\varepsilon_2\bigr).
   $$
   Whenever two approximations are $2$-adically closer than $8 \min(\varepsilon_1, \varepsilon_2)$,
   at least one neighbor has $4\,\mathrm{ratOddDen}(r_j)\,\varepsilon_j \ge 1$ and admits no
   strict feasible radix-$b$ shift (`exists_neighbor_no_strict_shift`, instantiated on `Real.pi`),
   whereas purely dyadic approximants must diverge $2$-adically at least as fast as
   $1 / (\varepsilon_1 + \varepsilon_2)$.
2. **Complex orthogonality, Machin-type Gaussian factorizations, and Cantor linear-form bounds (`CantorLinearFormBarrier.lean`):**
   In $\mathbb{C}$, real multiples $b \beta$ and purely imaginary multiples $a \xi i$ are
   orthogonal (`complex_orthogonality_norm`), forcing $\|b \log 2 + a \xi i\| \ge \log 2$ for every
   $\xi \ge \log 2$ and nonzero $(a, b) \in \mathbb{Z}^2$ (including $\xi = \pi$ and every
   $\xi \in [3, 4]$). The module also verifies exact $\mathbb{Z}[i]$ phase factorizations over
   $\{2, 5, 13\}$ and real $\pi/4$ arctangent identities for Machin, Størmer, and Gauss alongside
   strict monotonicity, derivative $200/13$ at $0$, and interval surjectivity of the smooth
   perturbed Machin family $16\arctan(1/5 + \delta) - 4\arctan(1/239)$. Finally, for any radix-$b$
   set $K \subseteq \mathbb{R}$ covered at depth $k$ by at most $M^k$ intervals of length $b^{-k}$
   ($2 \le M < b$, similarity dimension $s = \log M / \log b \in (0, 1)$) and any Borel measure
   $\mu$ satisfying the Ahlfors upper bound $\mu([x, y]) \le C_0 (y - x)^s$, cylinder covering
   cancels $|a|^s$ against $|a|^{-s}$ in the First Borel–Cantelli Lemma to establish that for each
   fixed slope $\beta \in \mathbb{R}$ and exponent $\kappa > 2 / s$, $\mu$-almost every $\xi$
   (conditional on $\xi \in K$) satisfies
   $c_\xi \max(|a|, |b_{\mathrm{coeff}}|, |c|)^{-\kappa} \le |a \xi + b_{\mathrm{coeff}} \beta + c|$
   for all $(a, b_{\mathrm{coeff}}, c) \in \mathbb{Z}^3$ with $a \neq 0$
   (`ae_cantor_linear_form_lower_bound`, giving $2/s = 8$ for $\{0, \mathrm{F}\}$ and
   $2/s \in (43/21, 256/125)$ for single-missing-digit hexadecimal sets at $\beta = \log 2$).

## 6. Peer-reviewed metric barriers on missing-word Cantor sets

Outside the Lean library, published theorems on self-similar fractal measures
supported on missing-word base-$16$ Cantor sets $K_w$ (Kleinbock–Lindenstrauss–Weiss
2004, Weiss 2001, Host 1995, Hochman–Shmerkin 2015, Mosquera–Shmerkin 2018)
show that typical points $\xi \in 3 + K_w$ simultaneously have:

- irrationality exponent $\mu(\xi) = 2$ (far stronger than the best known bound
  $\mu(\pi) \le 7.1032$, Zeilberger–Zudilin 2020),
- Mahler $S$-number exponents $w_d(\xi) = d$ for all $d \ge 1$,
- normality in every integer base not a power of $2$, and
- $\xi^2$ normal in every integer base, including base $16$.

Consequently, generic Diophantine approximation bounds, algebraic-independence
exponents, or marginal non-power-of-$2$ normality properties cannot by
themselves force base-$16$ disjunctivity of $\pi$.
