# Thue–Morse avoidance thresholds and supercritical BBP criteria

This guide summarizes the kernel-checked theorems in
[MultiShiftNonCollapse.lean](../../PiDisjunctivity/BBP/MultiShiftNonCollapse.lean),
[ThueMorseThreshold.lean](../../PiDisjunctivity/BBP/ThueMorseThreshold.lean), and
[ThueMorseSubshift.lean](../../PiDisjunctivity/BBP/ThueMorseSubshift.lean), all
verified with zero `sorry`, standard axioms only, and **zero**
`WeylDifferencing` or `Stoneham` imports.

These results determine the exact central-interval visitation threshold
guaranteed by irrationality alone, characterize the extremal minimal subshift
at that boundary, and give conditional depth-one BBP criteria for crossing into
the supercritical regime.

## 1. Multi-shift equivalence and the $1/17$ baseline

**Module:**
[MultiShiftNonCollapse.lean](../../PiDisjunctivity/BBP/MultiShiftNonCollapse.lean).

- **Multi-shift equivalence with `V`:** For any finite integer weight vector
  $u : \mathrm{Fin}\, d \to \mathbb{Z}$ with nonzero weighted radix sum
  $M_u = \sum_{j=0}^{d-1} u_j 16^j \neq 0$, late open-interval visitation of
  $\mathrm{fract}\!\left(\sum_j u_j S_{n+j}\right)$ is logically equivalent
  (`↔`) to `V`.
- **Irrational $1/17$ bound and Wall-C separation:** Every irrational real
  $\beta$ visits $(\delta, 1 - \delta)$ cofinally under
  $\mathrm{fract}(16^n \beta)$ for all $\delta < 1/17$ (sharp across
  non-terminating real orbits at the rational two-cycle $\beta = 1/17$). Via
  `irrational_pi`, this transfers unconditionally to `bbpRecurrence (n + 1)`
  and every $M_u \neq 0$ linear combination—separating actual BBP forcing
  $A(n)$ on $(1/18, 17/18)$ from the rational-sum avoiding differences
  $S_{n+1}^{(4C)} - S_n^{(4C)}$ ($n \ge 1$) and $S_{n+3}^{(F)} - S_n^{(F)}$
  ($n \ge 15$).

## 2. Sharp universal irrational threshold $\tau_{\mathrm{TM}}$

**Module:**
[ThueMorseThreshold.lean](../../PiDisjunctivity/BBP/ThueMorseThreshold.lean).

Let $t_n = (\text{binary digit sum of } n) \bmod 2$ be the Thue–Morse sequence
(`thueMorseBit`), and define the hexadecimal Thue–Morse constant

$$
\tau_{\mathrm{TM}} = 15 \sum_{j=0}^{\infty} \frac{t_j}{16^{j+1}}
\approx 0.0622701682
$$

(`thueMorseHexConst`). Lean checks unconditionally:

1. **Tight rational brackets:**
   $$
   \frac{1}{17} < \frac{255}{4096} < \frac{16}{257} < \tau_{\mathrm{TM}}
   < \frac{271}{4352} < \frac{1}{16}, \qquad
   \frac{6227016815}{10^{11}} < \tau_{\mathrm{TM}} < \frac{6227016825}{10^{11}}.
   $$
2. **Extremality and sharpness:** $\tau_{\mathrm{TM}}$ is irrational
   (`irrational_thueMorseHexConst`), yet its base-$16$ orbit permanently avoids
   $(\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$ for all $n \in \mathbb{N}$.
3. **Universal irrational visitation below $\tau_{\mathrm{TM}}$:** For **every**
   irrational $\beta$, every $\delta < \tau_{\mathrm{TM}}$, and every $N$,
   there exists $n \ge N$ with $\mathrm{fract}(16^n \beta) \in (\delta, 1 - \delta)$.
   This transfers unconditionally to $\mathrm{fract}(16^n \pi)$
   (`pi_orbit_cofinal_mem_Ioo_thueMorse`), `bbpRecurrence (n + 1)`
   (`bbpRecurrence_cofinal_mem_Ioo_thueMorse`), and every $M_u \neq 0$
   multi-shift prefix.
4. **Quantified critical carry-block contrapositive:** Let
   $\|x\|_{\mathbb{R}/\mathbb{Z}} = \min(\mathrm{fract}(x), 1 - \mathrm{fract}(x))$
   (`realCircleNorm`). If an irrational $x$ eventually avoids
   $(\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$, then for every $k \ge 1$
   there exists an offset $S_k$ such that
   $\|(16^{2^{k-1}} + 1) 16^{S_k + j 2^k} x\|_{\mathbb{R}/\mathbb{Z}} \le 16^{-2^{k-1}}$
   for all $j \in \mathbb{N}$. Conversely, cofinal exceedance across all $2^k$
   residue classes at any single fixed $k \ge 1$ forces cofinal visits to
   $(\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$, with an explicit BBP prefix
   formulation for $\pi$.

## 3. Minimal subshift $\Omega_{\mathrm{TM}}$, one-sided thresholds, and supercritical $271/4352$ criteria

**Module:**
[ThueMorseSubshift.lean](../../PiDisjunctivity/BBP/ThueMorseSubshift.lean).

1. **Minimal Thue–Morse subshift $\Omega_{\mathrm{TM}}$:** Every word $w$ in
   the Thue–Morse subshift `isInTMSubshift` maps injectively under `tmHexVal`
   to an irrational real whose base-$16$ orbit permanently avoids
   $(\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$. Conversely, if an irrational
   $x$ eventually avoids $(\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$, then
   aligned step pairs $(M_1 + 2j, M_1 + 2j + 1)$ alternate between
   $(0, \tau_{\mathrm{TM}}]$ and $[1 - \tau_{\mathrm{TM}}, 1)$ with exact
   $L/L$ balance over $[M_1, M_1 + 2L)$, every finite threshold factor occurs
   in `thueMorseBit`, and every `tmHexVal w` ($w \in \Omega_{\mathrm{TM}}$) is
   an $\omega$-limit cluster point of the orbit. By contrast,
   `lacunaryHexZeroFConst` ($15 \sum_{r \ge 1} 16^{-r^2}$) avoids
   $(1/16, 15/16)$ permanently while visiting $(\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$
   cofinally.
2. **Sharp one-sided asymmetric thresholds:** Every irrational $\beta$ visits
   $(a, 1 - \tau_{\mathrm{TM}})$ (for every $a < \tau_{\mathrm{TM}}$) and
   $(\tau_{\mathrm{TM}}, b)$ (for every $b > 1 - \tau_{\mathrm{TM}}$)
   cofinally; both transfer unconditionally to $\pi$ and `bbpRecurrence`.
3. **Conditional supercritical $271/4352$ depth-one BBP criterion:** Define the
   rational observable
   $D_s = \mathrm{ratCircleNorm}(17 S_s^{(A)} + A(s + 1))$. In
   `bbp_supercritical_mem_Ioo_of_parity_free_gap_or_upper_wall`, Lean proves
   that if $D_s$ hits $[15/256, 1/16]$ cofinally **or** satisfies
   $D_s \ge 271/4096$ cofinally (eliminating both the $+\varepsilon$ margin and
   the residue-class parity quantifier), then both $\mathrm{fract}(16^n \pi)$
   and `bbpRecurrence (n + 1)` visit $(\delta, 1 - \delta)$ cofinally for every
   supercritical $\delta < 271/4352$.

**Open status:** Whether $\pi$ crosses $\tau_{\mathrm{TM}}$ or satisfies the
cofinal $D_s$ hypothesis remains **open**; crossing $\tau_{\mathrm{TM}}$ is
also strictly weaker than universal visitation `V`.
