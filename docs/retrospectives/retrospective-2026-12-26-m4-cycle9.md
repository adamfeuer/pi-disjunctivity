# M4 unified research process: nine-cycle strategy, basis-point, and process retrospective

Research Cycle 9 checkpoint, 2026-12-26 UTC (`m4/bbp-5adic` from baseline `51ba6c2`;
independently accepted across 4 `gpt-6.3-astra` review passes). Cycles 1–8 added eight
kernel-checked Lean modules (`OneSidedBBPDisjunctivity.lean` and seven modules in
`PiDisjunctivity/BBP/` totaling `13,258` LOC across `413` repo-wide `#print axioms`
checks) and Cycle 9 completed the scheduled third Strategy Review, Level `2.5`
Basis-Point Audit across all five defining coordinates of $\pi$, Carbon-executed
`(S1)` `Gate 0`–`Gate 1` clean-room probe, and first 9-Cycle Process Review.
**This block did not prove universal visitation `V`, `H(Real.pi)`, or a new
digit-string occurrence beyond irrationality bounds. M4 and
`PiHexadecimalDisjunctivity` remain open.** The [research log](../research-log.md)
owns mathematical cycle receipts; the [handoff](../m4-handoff.md) owns live
budget and publication state.

## Authorization and usage accounting across Cycles 1–9

All work ran on account `afdb1338-33ae-4d64-b876-e4d7ed91ce1a` (`prolite`) under
the user's active M4 authorization (`0` paid spending-credit debits, keeping
`credit_balance = 31793.4978140000` unchanged throughout, and `0` banked resets
redeemed by the supervisor; Gemini Carbon tracked separately under its own host
limits). Because `m4-usage` reports account-wide whole-percentage weekly
windows and crossed two external window boundaries during Cycles 1–9, each
comparable segment was closed explicitly per `ai-usage` rules:

1. **Segment 1 (`reset_at = 2026-12-27T00:55:01.000000Z`):** `38% → 18%`
   remaining (`20` account-wide percentage points observed across Cycles 1–6,
   Cycle 3 & Cycle 6 Strategy Reviews, and the 2026-12-25 meta-proving +
   candidate-bases specification commits).
2. **Segment 2 (`reset_at = 2027-01-01T22:58:06.000000Z`):** `98% → 90%`
   remaining (`8` points observed across `README` / briefing reviews, Cycle 7
   6-pass acceptance review `95% → 91%`, and Cycle 8 advisory exploration at
   `90%`).
3. **Segment 3 (`reset_at = 2027-01-02T04:13:57.000000Z`, active window after
   external user quota replenishment):** `100% → 96%` remaining through Cycle 9
   Focused Recheck 2 (`2` points across Cycle 8's 3-pass acceptance review
   `100% → 98%`, `1` point across Cycle 9's advisory consultation
   `01a2b0df-ae60-7e93-930f-dd0f95dc677c` `98% → 97%` at
   `2026-12-26T06:03:58.087121Z`, `97% → 97%` across Cycle 9 Initial Review
   `01a2b0fb-49c9-75a1-987c-ea08840a9c06` at `2026-12-26T06:18:41.008130Z`, and
   `96%` observed across Focused Recheck 1 `01a2b10b-49b1-7bf1-9a89-d56241b3c052`
   and Focused Recheck 2 `01a2b11f-6cd7-73d2-b475-1cb55e064d6e` through
   `2026-12-26T06:56:56.191464Z`).

Account-wide rounded readings cannot isolate per-call worker costs or rule out
concurrent account traffic.

## Mathematical and Level 2.5 Basis-Point Audit assessment

### Five-coordinate Basis-Point Audit summary

Carbon (`cycle9_carbon_provisional.md`, SHA-256 `45ec3a724c6d3cec...`) and the
independent read-only advisory `gpt-6.3-astra` strategist (`01a2b0df`, SHA-256
`13b0b08d8f268617...`) audited all five defining coordinates of $\pi$ against
the four symmetric stopping/demotion triggers:

| Coordinate | Assessment across Cycles 1–9 | Decision |
| --- | --- | --- |
| **(i) Radix series** ($\sum A(j) 16^{-j}$) | `ExceptionalDirectionLift.lean` reduces `V` to cofinal non-membership $a_r \notin E_r(I; Y_r)$; Cycle 7 suspends Priority 2 ($5^{2s}$-decimation recombination cancels the logarithmic null direction with $\Theta(5^{-2r})$ boundary blowup across $L_r$), and Cycle 8 seals projected admissible-order + $5$-adic + $3^k U_{N_r}$ relaxations via `globalCrossAnchorCoeff` while literal pinning / $\mathbb{Q}(m)$ reconstructs $R_{N_r, k_r}^{(A)}$ without a phase bound. | Preserve $R_{\mathrm{same}} = 2$; **freeze further projected local-invariant BBP formalization** while retaining `ExceptionalDirectionLift.lean` as conditional consumer. |
| **(ii) Exponential kernel** ($e^{i\pi} + 1 = 0$) | Single-invariant $\mu(\pi)$ / Mahler $S$-number routes fail the Cantor $3 + K_w$ screen; exact period/differential coupling $\theta \circ \sigma_{16} = 16\,\sigma_{16} \circ \theta$ remains unsealed for structured automatic/Mahler exclusions. | Retain as hybrid ingredient for `(S3)`; no standalone direct-`V` promotion. |
| **(iii) Period integrals, Padé & $\mathbb{Q}(i)$ contours** (`(S1)`) | Carbon's probe `s1_gate1_probe_v5.py` (SHA-256 `8e873207fa273301...`) verifies $W_n \neq 0$ ($1 \le n \le 24$) and $a_n = 0, 16^{L_n(\eta)} > q_{n,\mathrm{odd}}$ on sampled `(S1-D)` Hata-type $\mathbb{Q}(i)$ rows $n \in \{4, 8, 12, 16, 20, 24\}$; however, common-window multi-weight separation is $< 2\eta$, and `IMP-2` ($\tau_{\mathrm{TM}}$ convergents, $k \in \{75, 76\}$) satisfies $W_k = \pm 1, a_k = 0, \operatorname{ord}_{q_{k,\mathrm{odd}}}(16) > 50{,}000$, and $L_{75} / \log_{16} q_{75,\mathrm{odd}} \in (1.9525, 1.9535)$ ($1.953$ to 3 d.p., $q_{75,\mathrm{odd}}^{3905} < 16^{2000 L_{75}} < q_{75,\mathrm{odd}}^{3907}$) and $L_{76} / \log_{16} q_{76,\mathrm{odd}} \in (1.9535, 1.9545)$ ($1.954$ to 3 d.p., $q_{76,\mathrm{odd}}^{3907} < 16^{2000 L_{76}} < q_{76,\mathrm{odd}}^{3909}$) while occupying $4/256$ cells ($832$ and $858$ near-collisions; $k = 74$ has $a_{74} = 5$, $5/256$ cells, $794$ near-collisions) and avoiding $(1/16, 15/16)$. | **Park standalone `(S1)` dispersion before `Gate 2`**; preserve `(S1-D)` denominators solely for structured hybrids. |
| **(iv) Multi-radix & Furstenberg coupling** (`(S2)`) | Marginal non-power-of-$2$ normality is sealed on $3 + K_w$; conditionally on Furstenberg (1967, *Math. Systems Theory* 1, 1–49, Theorem IV.1, external, not in Mathlib), $H(\theta) \iff \liminf_{n \to \infty} \lVert (16^n - p)\theta \rVert_{\mathbb{R}/\mathbb{Z}} = 0$ for irrational $\theta = \pi/4$ and $p \in \{3, 5\}$. | **Active `#2` Scout (`Gate 0`–`Gate 1` paper/Python)** testing $16^t - p = h q_n + k q_{n+1}$ ($t \to \infty$) with $\lvert h\rvert\lvert e_n\rvert + \lvert k\rvert\lvert e_{n+1}\rvert \to 0$ on `(S1-D)` denominators. |
| **(v) Modular, theta & continued-fraction forms** | Generic continued fractions fail dispersion screens via `IMP-2`; modular/theta identities ($\theta_3(e^{-\pi}) = \pi^{1/4} / \Gamma(3/4)$) lack a coupled $\times 16$ carry observable. | **Park generic continued-fraction optimization**; require an explicit radix-carry observable before opening a modular scout. |

### Selected constructive joins for Cycle 10+

1. **Immediate Core (`Rung 2` benchmark + critical carry-block gateway, distinct
   from `V`):** Both Carbon (`45ec3a72...`) and advisory Astra (`01a2b0df`,
   `13b0b08d...`) independently proved on paper that **every** irrational
   $x \notin \mathbb{Q}$ visits $(\delta, 1 - \delta)$ cofinally under
   $\operatorname{fract}(16^n x)$ for **all
   $\delta < \tau_{\mathrm{TM}} = 15 \sum_{j \ge 0} t_j 16^{-(j+1)} \approx 0.0622701682$**
   (certified via $6227016815 / 10^{11} < \tau_{\mathrm{TM}} < 6227016825 / 10^{11}$
   and $1/17 < 255/4096 < 16/257 < \tau_{\mathrm{TM}} < 271/4352 < 1/16$;
   historically corresponding in binary symbolic dynamics / $\beta$-expansions
   to Allouche–Cosnard 1983 and Komornik–Loreti 1998, proved directly in
   [m4-non-bbp-candidate-bases.md §5.4](../m4-non-bbp-candidate-bases.md#54-narrowed-s3--multishiftnoncollapse-core-rung-2-join-sharp-irrational-tau_mathrmtm-threshold--quantified-critical-carry-blocks)),
   sharp at irrational $\tau_{\mathrm{TM}}$. Moreover, writing $A(x)$ for
   eventual avoidance of $(\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$,
   iterated $\mu(0) = 01, \mu(1) = 10$ desubstitution gives the quantified
   aligned-block condition
   $$A(x) \implies \forall k \ge 1,\; \exists S_k \in \mathbb{N},\; \forall j \ge 0,\quad \bigl\lVert (16^\ell + 1)\,16^{S_k + j 2^k} x\bigr\rVert_{\mathbb{R}/\mathbb{Z}} \le 16^{-\ell} \qquad (\ell = 2^{k-1}),$$
   so specializing to $A(\pi)$ yields a concrete contrapositive (cofinal
   violations in every residue class $\bmod\,2^k$ at a fixed depth $k$).
2. **Immediate `#2` Scout (`(S2)` + `(S1-D)` single-return Furstenberg probe):**
   Test on paper and exact arithmetic for $\theta = \pi/4$, $p \in \{3, 5\}$
   whether `(S1-D)` denominators $q_n$ ($e_n = q_n \theta - u_n$) satisfy
   $g_n = \gcd(q_n, q_{n+1}) \mid (16^t - p)$ and minimize the convex
   piecewise-linear objective $m \mapsto \lvert h_0 + m q_{n+1}/g_n\rvert\lvert e_n\rvert + \lvert k_0 - m q_n/g_n\rvert\lvert e_{n+1}\rvert$
   to $0$ along a subsequence $t \to \infty$.

## Cross-model collaboration and `K = 2` portfolio evaluation

### Carbon pre-consultation vs. post-consultation synthesis (Cycles 1–9)

| Cycle | Advisory Astra call? | Material delta over Carbon's pre-consultation position | Later reuse / outcome |
| --- | --- | --- | --- |
| 1 | Yes (`01a2aacd`) | Added rational-perturbation test yielding Wall-C dyadic anchor rigidity | Sharpened `ℚ(n)` reopening criterion |
| 2 | No | Carbon executed Weyl-free `dipole17BBPConst` + `N = 36` transfer diagnostic directly | Reused as `WeylDifferencing`-free witness |
| 3 (Strategy) | Yes (`01a2ab2d`) | Specialized moment cancellation to $R_{N,k} = (16/15)^k \nabla^k S_N$ at $5$-adic anchors and tightened $\tau_{\mathrm{TM}}$ bracket | Anchored Cycles 4–8 shadow stack |
| 4 | No | Carbon formalized Euler-cover-free $5^{2r+k}$ shadows and $r = 3$ 4-Gate table directly | Base import for Cycles 5–8 |
| 5 | Yes (`01a2ab92`) | Contributed $5^{2r-1}$ chord-slope incidence graph and finite-scale twist $R_B$ | Formalized in `CollisionVisitationBridge.lean` |
| 6 (Strategy) | Yes (`01a2ae32`) | Replaced global collision variance (normal-number strength mismatch) with $O_I(1)$ fixed-hole exceptional lists, `bbpPrimaryDir`, and $7$-pole $\tilde{R}_B$ | Formalized in `ExceptionalDirectionLift.lean` |
| 7 | Yes (`01a2ae8d`) | Converged on suspending Priority 2; added $(34, 35)\cdot 5^{2r-4}$ Lucas $v_5(\Delta_r) = 1$ determinant and growing-height twist | Formalized in `TwoOrderHeightRigidity.lean` |
| 8 | Yes (`01a2b06d`) | Converged on Outcomes `(b)`/`(c)` & suspending Priority 3; added disjoint $[L_r, 2 L_r]$ block geometry joined to Carbon's partial-fraction $B_L > 145 \cdot 16^L$ proof | Formalized in `CrossAnchorObstruction.lean` |
| 9 (Strategy & Process) | Yes (`01a2b0df`) | Read-only analysis independently co-discovered $\delta < \tau_{\mathrm{TM}}$ (`Rung 2`), added desubstitution carry blocks, derived single-return `(S2)` + `(S1-D)` hybrid, and audited 12 reporting items in Carbon's `s1_gate1_probe.py` | Adopted for Cycle 10+ Core & Scout |

**Assessment of optional consultations:** Retain selective Astra consultations at
genuine missing connections and scheduled strategy/process reviews (`7` calls
across `9` cycles, each producing an explicit mechanism, countermodel, or join;
skipping consultations in Cycles 2 and 4 avoided consultation expenditure on
already-specified tasks, with counterfactual consultation quality unmeasured).
This before/after record does not establish a causal model advantage over an
unmatched counterfactual.

### Creative Destruction finding and reversible process change

- **Observed friction (not a proof-kernel failure):** Across Cycles 7 and 8,
  mandatory independent Astra changed-file acceptance reviews found **`0` Lean
  proof or theorem-contract defects**, yet required **`6` total review passes in
  Cycle 7** (`1` initial + `5` focused rechecks; `14` doc/checker defects, `2`
  questions) and **`3` total review passes in Cycle 8** (`1` initial + `2`
  focused rechecks; `11` doc/checker defects, `2` questions)—an average of
  **`4.5` total review passes (`3.5` focused rechecks) per cycle**—because prose
  summaries and diagnostic checkers were submitted before reconciling
  strict-vs.-weak inequalities, sampled vs. determinant index ranges, decimal
  enclosures, and qualifying hypotheses (as Cycle 9's own initial review `01a2b0fb`
  and Focused Rechecks 1–2 `01a2b10b`, `01a2b11f` confirmed on `D1–D14`).
- **Adopted reversible process change — Carbon Pre-Review Evidence Reconciliation
  Pass:**
  - *Owner:* Gemini Carbon (Supervisor).
  - *Habit stopped:* Submitting prose narratives, roadmap tables, and Python
    probe docstrings/receipts to independent review before line-by-line
    reconciliation against executed code, decimal enclosures, Markdown table
    escaping, and exact quantifiers.
  - *Replacement:* Before preparing any initial review packet, Carbon runs and
    times a 7-point reconciliation check: (1) every prose theorem summary
    retains its subject, alignment/order quantifiers, and qualifying hypotheses;
    (2) every empirical statement separates determinant/recurrence ranges from
    sampled row indices; (3) checker docstrings, effective polynomial weights,
    and receipt labels match the actual called expressions; (4) strict vs. weak
    inequalities and certified decimal enclosures are asserted in exact rational
    arithmetic; (5) finite checks are never labeled as asymptotic theorems or
    gate promotions; (6) negative controls report full column parity and
    row-specific avoidance assertions; and (7) all byte counts, SHA-256 digests,
    and Markdown table pipe escapes (`\lvert`, `\lVert`) are verified
    programmatically.
  - *Review point & consistent metrics:* **Cycle 12** (measuring checklist wall
    time alongside **both** total acceptance-review passes and focused-recheck
    passes across Cycles 10–12 against the Cycle 7–8 baseline of `4.5` total
    passes / `3.5` focused rechecks per cycle).
  - *Rollback condition:* Simplify or drop the checklist if it averages $> 5$
    minutes per cycle without reducing focused-recheck passes below the `3.5`
    focused-recheck (`4.5` total-pass) Cycle 7–8 baseline, or if it duplicates
    independent review without catching discrepancies.
- **Portfolio and cadence retention (`I3` discriminating evaluation):** Retain
  the **provisional `K = 2` Core + Scout portfolio (`~80% / ~20%`)** and
  **`3`-cycle Strategy / `9`-cycle Process intervals**, enforcing protected
  Scout execution at `R_same >= 2` and keeping `Rung 2` benchmark progress
  separate from BBP's direct-`V` `R_same = 2` counter. Because optimal track
  weights remain unmeasured, record at Cycle 12 and Cycle 18: (a) protected
  Scout share actually executed, (b) which roadmap decisions Scout evidence
  changed, and (c) whether Scout work produced a surviving $\pi$-specific
  analytic obligation.
