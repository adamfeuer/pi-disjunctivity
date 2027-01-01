# Thue–Morse avoidance thresholds and supercritical BBP criteria

This guide summarizes the kernel-checked theorems in
[MultiShiftNonCollapse.lean](../../PiDisjunctivity/BBP/MultiShiftNonCollapse.lean),
[ThueMorseThreshold.lean](../../PiDisjunctivity/BBP/ThueMorseThreshold.lean),
[ThueMorseSubshift.lean](../../PiDisjunctivity/BBP/ThueMorseSubshift.lean),
[ThueMorseEndpoint.lean](../../PiDisjunctivity/BBP/ThueMorseEndpoint.lean),
[DyadicFermatEndpoint.lean](../../PiDisjunctivity/BBP/DyadicFermatEndpoint.lean),
[CriticalWaitingTime.lean](../../PiDisjunctivity/BBP/CriticalWaitingTime.lean),
[SupercriticalReduction.lean](../../PiDisjunctivity/BBP/SupercriticalReduction.lean),
[BinaryAnnularSubshift.lean](../../PiDisjunctivity/BBP/BinaryAnnularSubshift.lean),
and [FarkasCoboundaryThreshold.lean](../../PiDisjunctivity/BBP/FarkasCoboundaryThreshold.lean),
all verified with zero `sorry`, standard axioms only, and **zero**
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

## 4. Conditional critical endpoints, waiting-time deadlines, and all-depth supercritical reductions

**Modules:**
[ThueMorseEndpoint.lean](../../PiDisjunctivity/BBP/ThueMorseEndpoint.lean),
[DyadicFermatEndpoint.lean](../../PiDisjunctivity/BBP/DyadicFermatEndpoint.lean),
[CriticalWaitingTime.lean](../../PiDisjunctivity/BBP/CriticalWaitingTime.lean),
and [SupercriticalReduction.lean](../../PiDisjunctivity/BBP/SupercriticalReduction.lean).

1. **Conditional exact critical $\delta = \tau_{\mathrm{TM}}$ endpoints and `{2, 3}` strict-weakening separation:**
   For every irrational $x \in \mathbb{R}$, both the written-denominator smooth-part premise
   `SmoothPartBoundAt 16 (1 / 150) x` ($16^n \mid q$) and its pure `+1` dyadic-Fermat
   restriction `DyadicFermatPlusBoundAt 16 (1 / 150) x` ($q = 16^a(16^m + 1)$, $m \ge 1$)
   force cofinal visits $\mathrm{fract}(16^n x) \in (\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$,
   instantiated conditionally on `Real.pi` while unconditionally excluding all
   `tmHexVal w` ($w \in \Omega_{\mathrm{TM}}$). On the non-disjunctive 2-automatic
   `{2, 3}`-hexadecimal Thue–Morse constant
   $\xi_{\mathrm{TM}}(2, 3) = \frac{2}{15} + \frac{\tau_{\mathrm{TM}}}{15}$
   (`thueMorseTwoThreeConst`), `DyadicFermatPlusBoundAt 16 ε` holds unconditionally for all
   $\varepsilon \ge 0$ while `SmoothPartBoundAt 16 (1 / 150)` fails
   (`exists_irrational_dyadicFermatPlusBoundAt_not_smoothPartBoundAt`).
2. **Conditional quadratic, cubic, and polynomial critical waiting-time deadlines:**
   For every irrational $x \in \mathbb{R}$ (with no $x \ge 0$ sign restriction),
   `SmoothPartBoundAt 16 (1 / 150) x` forces eventual critical hits inside $[N, N^2]$ (and
   $[N, N^3]$), while all-exponent `SmoothPartBound 16 x` forces eventual hits inside
   $[N, \lfloor N^{1+\varepsilon} \rfloor]$ for every $\varepsilon > 0$ (whereas every
   `tmHexVal w` with $w \in \Omega_{\mathrm{TM}}$ violates eventual $[N, N^d]$ hits for every
   $d \in \mathbb{N}$).
3. **All-depth supercritical Cantor hierarchy and binary annular sufficiency:**
   For every depth $j \ge 1$, $\delta_j = H(\mu^{j-1}(0110101)\,0^\infty)$ (`supercritDelta`)
   satisfies $\tau_{\mathrm{TM}} < \delta_{j+1} < \delta_j \le \delta_1 < 271/4352 < 1/16$ and
   $\delta_j \to \tau_{\mathrm{TM}}$. Eventual avoidance of $(\delta, 1 - \delta)$ ($\delta < \delta_j$)
   by an irrational $x \in \mathbb{R}$ forces aligned membership $\mathrm{fract}(16^N x) \in C^{(j)}$
   (`supercritCantorSet`) along $N \ge M, N \equiv M \pmod{2^j}$, where
   $\dim_{\mathrm{H}}(C^{(j)}) \le \mathrm{ENNReal.ofReal}((4 \cdot 2^j)^{-1}) \to 0$ and
   conversely $C^{(j+1)}$ permanently avoids $(\delta_j, 1 - \delta_j)$ at all shifts.
   Independently, cofinal binary hits in $(4\delta, \frac{1}{2} - \frac{\delta}{2}) \cup (\frac{1}{2} + \frac{\delta}{2}, 1 - 4\delta)$
   ($0 < \delta \le 1/16$) unconditionally force cofinal hexadecimal hits in $(\delta, 1 - \delta)$
   without tracking $m \bmod 4$.

## 5. Binary annular Pisot subshift, universal Farkas coboundary ceilings, and two-mode criteria

**Modules:**
[BinaryAnnularSubshift.lean](../../PiDisjunctivity/BBP/BinaryAnnularSubshift.lean)
and [FarkasCoboundaryThreshold.lean](../../PiDisjunctivity/BBP/FarkasCoboundaryThreshold.lean).

1. **Exact 5-bit forbidden-window characterization and 8-state Pisot de Bruijn pruning:**
   At $\delta = 1/16$, the binary annular target `binaryAnnularBand` is
   $(1/4, 15/32) \cup (17/32, 3/4)$ (Lebesgue measure $7/16$). Every non-$1/32$-grid
   $u \in [0, 1)$ lands in `binaryAnnularBand` if and only if $\lfloor 32 u \rfloor$ belongs to
   the $14$ forbidden 5-bit short-interior-run windows `isShortInteriorRun5`
   ($\{8, \dots, 14\} \cup \{17, \dots, 23\}$, encoding completed interior binary runs of length
   $1$, $2$, or $3$), giving an exact symbolic characterization along every irrational binary
   orbit (`irrational_mem_binaryAnnularBand_iff_binWindow5`). Eventual hexadecimal avoidance of
   $(1/16, 15/16)$ implies eventual avoidance of `binaryAnnularBand`, while the periodic witnesses
   $2/17$ and $1/33$ establish strict one-way separation. Under the 16-state 4-bit de Bruijn
   transition relation `annularTrans4`, all $8$ non-recurrent states terminate within two steps
   (`transientAnnular4_dies_in_two_steps`), leaving the exact $8$-state run-length-$\ge 4$
   recurrent core `isRecurrentAnnular4` ($\{0, 1, 3, 7, 8, 12, 14, 15\}$, with zero non-constant
   periodic orbits of periods $2 \le p \le 7$), whose Perron–Frobenius quartic
   $t^4 - t^3 - 1 = 0$ (`annularPisotQuartic`) has a unique positive root
   $\lambda \in (1.380277, 1.380278)$ and satisfies the Pisot–Vijayaraghavan property
   $\lvert z\rvert^2 < 885/1000 < 1$ for every conjugate root $z \neq \lambda$.
2. **Universal measure-invariance Farkas coboundary ceilings and the $0.9514$ `{1, 17}` certificate:**
   For any Borel probability measure $\mu$ supported on $K \subseteq \mathbb{R}$, any
   measure-preserving transformation $T$ (`MeasureTheory.MeasurePreserving T μ μ`), and any
   $\mu$-integrable potential $\varphi$, integrating a trigonometric coboundary minorant
   $a_0 + P(x) + \varphi(T x) - \varphi(x) \le 0$ against $\mu$ annihilates the coboundary and
   bounds $a_0$ by $\mu$'s peak Fourier modulus on the active frequency set $H$
   (`farkas_coboundary_measure_ceiling`). Evaluating against the $T_{16}$-invariant Fermat cycle
   mixture $\frac{9}{25}\mu_{1/17} + \frac{16}{25}\mu_{1/257}$ proves unconditionally—for
   **every** arbitrary function $\varphi : \mathbb{R} \to \mathbb{R}$—that any `{1, 17}` minorant
   on $[0, 1/16] \cup [15/16, 1)$ or on the 4-step avoidance domain $E_4$ satisfies
   $a_0 \le \frac{951481}{1000000}\sum_{h \in \{1, 17\}}\sqrt{a_h^2 + b_h^2}$. Conversely, the
   explicit 3-step coboundary `twoModeCoboundary3` certifies a 4-step `{1, 17}` minorant at
   $a_0 = 9514/10000 = 0.9514$ (`two_mode_four_step_minorant_9514`, closing the common-$E_4$
   primal–dual gap to $0.000081$), reducing cofinal $(1/16, 15/16)$ visits for any real $x$ (and
   conditionally `Real.pi`) to a constant-factor $< 0.9514$ two-mode Weyl saving on $\{1, 17\}$.
3. **Exact `{15, 17}` quadratic-distance telescoping criterion:**
   Writing $\|u\|_{\mathbb{R}/\mathbb{Z}} = \min(\mathrm{fract}(u), 1 - \mathrm{fract}(u))$, any
   two consecutive shifts $t_n, t_{n+1} \notin [1/16, 15/16]$ satisfy the exact step identity
   $289\|15 \cdot 16^n x\|_{\mathbb{R}/\mathbb{Z}}^2 + 225\|17 \cdot 16^n x\|_{\mathbb{R}/\mathbb{Z}}^2 = 4(b_{n+1} - b_n)^2 + 510(y_{n+1}^2 - y_n^2)$
   (`joint_15_17_distInt_sq_step`), so finitary window sums $\ge 4N + 255/128$ at arbitrarily
   late starting positions $N_0$ force cofinal hexadecimal visits to $(1/16, 15/16)$ for any
   irrational $x$ (`irrational_cofinal_mem_Ioo_one_sixteenth_of_joint_15_17`).

**Open status:** Inside this Mathlib-only core, `SmoothPartBoundAt 16 (1 / 150) Real.pi`,
`SmoothPartBound 16 Real.pi`, `DyadicFermatPlusBoundAt 16 (1 / 150) Real.pi`, whether $\pi$
crosses $\tau_{\mathrm{TM}}$ or any supercritical $\delta > \tau_{\mathrm{TM}}$, and the
cofinal $D_s$, binary annular, $< 0.9514$ `{1, 17}` Weyl-saving, and `{15, 17}` quadratic-distance
hypotheses for $\pi$ all remain **open**; crossing $(1/16, 15/16)$ or $\tau_{\mathrm{TM}}$ is also
strictly weaker than universal visitation `V`.
