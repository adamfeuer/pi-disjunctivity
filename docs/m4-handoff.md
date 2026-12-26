# M4 universal visitation handoff

<a id="m4-universal-visitation-handoff--2026-11-26"></a>

## Carbon and Astra transition — 2026-12-24

The [current prompt](proof-attempt-session-prompt.md) supersedes the Sol
experiment. Carbon supervises. Use [Astra assignments](proof-workflow.md#carbon-and-astra-assignments)
selectively and an uninvolved Astra reviewer for acceptance. Restore funding
limits separately by provider and carry the existing cycle count forward.
This documentation update ran no proof cycle and opened no new allowance.
At the next authorized strategy checkpoint compare provisional choices with
actual decisions. Evaluate the added cost and benefit at process review.
V, its indexing and all theorem contracts remain unchanged.

### Active M4 session checkpoint — 2026-12-25 / 2026-12-26 UTC (Research cycles 1–14 independently accepted; user-directed pause before Research cycle 15 for research-proving infrastructure upgrades)

#### Plain-English Frame Card (updated 2026-12-26 — Cycle 12 Strategy Review & Level 2.5 Basis-Point Audit checkpoint)

1. **Main Goal:** Prove that every finite string of base-16 digits appears arbitrarily far out in the base-16 expansion of pi.
2. **Main Approach (~80% provisional pilot):** Test on paper and with exact rational arithmetic whether having every successive difference between adjacent series terms follow the prescribed alternating sign pattern (`+, -, +, -, ...`) to all orders, together with the fixed rational formula generating pi's base-16 series terms, can force infinitely many large jumps away from whole numbers—after a new counterexample showed that matching any finite number of those alternating-difference inequalities and matching every prime factor of pi's denominators outside `3` still allows deliberate steering away from the middle range.
3. **What This Leaves Out About π:** Focusing on pi's base-16 series alone leaves out integral and continued-fraction approximations that connect pi to whole-number ratios in ways a single power series conceals.
4. **Backup Approach (~20% provisional pilot):** Test whether unusually accurate fraction approximations to pi clash with the restricted two-digit base-16 alphabet (where every late aligned pair of digits must be either `0F` or `F0`, varying aperiodically from pair to pair) that pi's late digits would be forced into if pi eventually stayed outside the middle range, comparing pi's fractions against matching fraction sequences for known avoiding numbers.
5. **Where We Might Be Fooling Ourselves:** Even if infinite-order alternating-difference smoothness rules out our artificial prime-`3` perturbations, proving that no modified series equals a fake number may simply recover pi's original series without bounding how far its scaled partial sums land from whole numbers—which is why our earlier direct attempt to steer pi's scaled series remainders into every target sub-interval stays frozen after two consecutive stalls and why we overturned a provisional denominator-growth Lean plan in favor of inexpensive paper and exact-arithmetic tests first on both active tracks.

- **Checkout & cycle count:** `m4/bbp-5adic` branched from `main` at `ce37b5a`
  (incorporating `feature/attempt-11` Cycles 1–6 at `512d71d`, `abab035`,
  `4fa7960`, `0cf1354`, `1cdb294`, `865e5ca` and `feature/attempt-11-parallel`
  meta-proving / non-BBP scout / briefing updates at `b56f6ff`, `03bcfc0`,
  `1e58c5c`, `35a4e30`, `992e08b`). Completed **Research cycles 1–11** (committed
  and pushed through `1c39dc2`, `51ba6c2`, `e240e83`, `3821a88`, and `b545b69`,
  including the scheduled **Cycle 3, Cycle 6, and Cycle 9 Strategy Reviews** and
  **Cycle 9 Basis-Point & 9-Cycle Process Review**), and completed
  **Research cycle 12** (scheduled fourth Strategy Review, second five-coordinate
  Level `2.5` Basis-Point Audit, frozen `cycle12_audit_probe_v3.py` exact-arithmetic
  screen, Plain-English Frame Card update, and 3-cycle `Cycles 10–12` evaluation
  of Carbon's 7-point Pre-Review Evidence Reconciliation Pass and `K = 2`
  portfolio, independently accepted across Initial Review `01a2b235` and Focused
  Rechecks 1–3 `01a2b245`, `01a2b24d`, `01a2b253`, committed and pushed at
  `9bb9a14`), and completed **Research cycle 13** (`Gate 0`–`Gate 1` `K = 2`
  all-order Hausdorff denominator-degree dichotomy, accelerated-shadow & `[m-1/m]`
  Padé scale barriers, and terminating exact `d_{C_256}(Q)` branch-and-bound
  solver & smoothness / adversarial-`lcm` screen on paper + finite checks in
  `cycle13_probe_v5.py`, independently accepted across Initial Review `01a2b28c`
  and Focused Rechecks 1–3 `01a2b2a7`, `01a2b2b3`, `01a2b2bb`, committed and
  pushed at `5bd5eb9`; `0` Lean files modified), and completed **Research cycle 14**
  (`Gate 0`–`Gate 2` `K = 2` 8-channel period-preserving Hermite–Padé interpolation
  vs. closed-form 4-channel Type II finite evaluations, complete rational carry
  classification & unconditional quasipolynomial recurrent-word complexity bound,
  `(S1-D)` guaranteed $0 < \sigma < \sigma_* \approx 0.068047$ / controlled $2$-adic
  $\{2^j, 2^j + 1\}$ reduction / finite $\sigma_n < 1/8$ samples, and dyadic-window
  prescribed-divisor `Gate 2` obstruction on paper + finite checks in
  `cycle14_probe_v5.py`, independently accepted across Initial Review `01a2b2fc`
  and Focused Rechecks 1–3 `01a2b325`, `01a2b337`, `01a2b341`; `0` Lean files
  modified) under the 2026-12-24 unified research process (with the 2026-12-25 Basis-Point
  Audit, framing-bias controls, `K = 2` `Gate 0`–`Gate 3` multi-basis funnel,
  symmetric route-stopping criteria, Plain-English Frame Card, and
  [m4-non-bbp-candidate-bases.md](m4-non-bbp-candidate-bases.md) active)
  ([Cycle 1 receipt](research-log.md#research-cycle-1--2026-12-25--dyadic-permitted-shift-equivalence-irrational-sum-countermodels-and-wall-c-anchor-rigidity),
  [owner](m4-fourier-windows.md#exact-sparse-window-equivalence-irrational-sum-countermodels-and-wall-c-dyadic-rigidity);
  [Cycle 2 receipt](research-log.md#research-cycle-2--2026-12-25--weyl-free-one-sided-bbp-disjunctivity-and-intermediate-block-transfer-test),
  [owner](m4-one-sided-disjunctivity.md);
  [Cycle 3 & Strategy Review receipt](research-log.md#research-cycle-3--scheduled-strategy-review--2026-12-25--multi-shift-bbp-non-collapse-gate-12-annihilation-and-accelerated-5-adic-shadow-strategy),
  [owner](m4-multishift-noncollapse.md);
  [Cycle 4 receipt](research-log.md#research-cycle-4--2026-12-25--accelerated-5-adic-bbp-shadows-unconditional-1--5k-grids-and-r--3-4-gate-collision-separation),
  [owner](m4-accelerated-5adic-shadows.md);
  [Cycle 5 receipt](research-log.md#research-cycle-5--2026-12-25--collision-to-visitation-bridge-top-octave-4-c-non-separation-eulerbeta-steps-and-52r-1-chord-slope-incidence),
  [owner](m4-collision-visitation-bridge.md);
  [Cycle 6 & Strategy Review receipt](research-log.md#research-cycle-6--scheduled-strategy-review--2026-12-25--uniform-o_i1-fourier-exceptional-direction-lists-projective-5-adic-arithmetic-lifts-and-25-decimation-strategy),
  [owner](m4-exceptional-direction-lifts.md);
  [Cycle 7 receipt](research-log.md#research-cycle-7--2026-12-25--weighted-a-4-c-52s-decimation-bounds-two-order-5-adic-height-rigidity-and-linear-precision-twist-obstruction),
  [owner](m4-two-order-height-rigidity.md);
  [Cycle 8 receipt](research-log.md#research-cycle-8--2026-12-26--cross-anchor-shiftorder-tautology-homogeneous-kernel-reconstruction-and-single-series-global-multi-anchor-block-steering-obstruction),
  [owner](m4-cross-anchor-obstruction.md);
  [Cycle 9 Strategy, Basis-Point & Process Review receipt](research-log.md#research-cycle-9--scheduled-strategy-basis-point-and-process-review--2026-12-26--s1-gate-1-period-integral-screen-sharp-irrational-thuemorse-threshold-and-single-return-furstenberg-hybrid),
  [scout owner](m4-non-bbp-candidate-bases.md#5-research-cycle-9-level-25-basis-point-audit-executed-s1-gate-1-probe-and-narrowed-s2--s3-queue-2026-12-26-utc),
  [retrospective](retrospectives/retrospective-2026-12-26-m4-cycle9.md);
  [Cycle 10 receipt](research-log.md#research-cycle-10--2026-12-26--sharp-universal-irrational-thuemorse-central-interval-threshold-quantified-critical-carry-block-contrapositives-and-s2--s1-d-single-return-gate-1-refutation),
  [owner](m4-thuemorse-threshold.md),
  [scout §6](m4-non-bbp-candidate-bases.md#6-research-cycle-10-s2--s1-d-single-return-gate-1-refutation-and-cycle-11-s3-subshift-scout-queue-2026-12-26-utc);
  [Cycle 11 receipt](research-log.md#research-cycle-11--2026-12-26--minimal-thuemorse-subshift-dynamics-one-sided-thresholds-supercritical-271--4352-depth-one-bbp-criteria-and-s3-gate-1-parking),
  [owner](m4-thuemorse-subshift.md),
  [scout §7](m4-non-bbp-candidate-bases.md#7-research-cycle-11-s3-thuemorse-subshift-closure-canonical-minimal-offset-decomposition-and-gate-1-parking-2026-12-26-utc);
  [Cycle 12 Strategy, Basis-Point & Reconciliation Review receipt](research-log.md#research-cycle-12--scheduled-strategy-basis-point-and-reconciliation-review--2026-12-26--z13-valuation-preserving-bbp-steering-obstruction-all-order-hausdorff-rigidity-and-c_256-restricted-digit-approximation-scout),
  [scout §8](m4-non-bbp-candidate-bases.md#8-research-cycle-12-level-25-basis-point-audit-denominator-preserving-bbp-steering-obstructions-and-c_256-restricted-digit-scout-contract-2026-12-26-utc),
  [retrospective](retrospectives/retrospective-2026-12-26-m4-cycle12.md);
  [Cycle 13 receipt](research-log.md#research-cycle-13--2026-12-26--all-order-hausdorff-denominator-degree-dichotomy-diagonal-pade-scale-barrier-and-terminating-c_256-cantor-proximity-solver),
  [scout §9](m4-non-bbp-candidate-bases.md#9-research-cycle-13-all-order-hausdorff-dichotomy-pade-scale-barrier-and-terminating-c_256-cantor-proximity-solver-2026-12-26-utc);
  [Cycle 14 receipt](research-log.md#research-cycle-14--2026-12-26--8-channel-hermite-pade-interpolation-quasipolynomial-carry-complexity-bound-s1-d-rigorous-exponent-and-dyadic-window-gate-2-obstruction),
  [scout §10](m4-non-bbp-candidate-bases.md#10-research-cycle-14-8-channel-hermite-pade-interpolation-quasipolynomial-carry-complexity-bound-s1-d-rigorous-exponent-and-dyadic-window-gate-2-obstruction-2026-12-26-utc)).
  Next scheduled Strategy Review and Level 2.5 Basis-Point Audit: **cycle 15**
  (**paused right after Cycle 14 acceptance & push per explicit user instruction
  to upgrade research-proving infrastructure before starting Research cycle 15**;
  on resumption, enter Cycle 15 Strategy Review, third five-coordinate Level `2.5`
  Basis-Point Audit, Plain-English Frame Card update, and
  `docs/retrospectives/retrospective-2026-12-26-m4-cycle15.md`; `R_same = 2`
  preserved on BBP direct-`V` phase selection); next scheduled 9-Cycle Process
  Review: **cycle 18**.
- **OpenAI usage baseline, expanded authorization & checkpoints (Carbon tracked separately):**
  Account `afdb1338-33ae-4d64-b876-e4d7ed91ce1a`, plan `prolite`, weekly window
  (`604800`s) `reset_at: 2026-12-27T00:55:01.000000Z`, credit balance
  `31793.4978140000` unchanged across all readings (`0` paid credit spend;
  schema 1, exit 0, nonstale):
  - Session start `2026-12-25T01:07:21.277381Z`: `38%` remaining (`62%` used).
  - Cycle 1 Astra exploration + acceptance reviews (`01a2aacd`, `01a2aad8`,
    `01a2aae0`, `01a2aae4`): `36%` remaining (`2` points charged conservatively).
  - Cycle 2 acceptance reviews (`01a2ab02`, `01a2ab0d`, `01a2ab17`), Cycle 3
    Strategy Review (`01a2ab2d`), and Cycle 3 acceptance reviews (`01a2ab3d`,
    `01a2ab4c`, `01a2ab56`, reading `2026-12-25T03:56:11.198151Z`): `35%`
    remaining (`65%` used; `3` points used from `38%` baseline).
  - **Expanded user authorization (2026-12-25 UTC / 2026-12-24T20:15-08:00):**
    User explicitly authorized using the **entire remaining `35%` ChatGPT weekly
    allowance window (`35% → 0%` remaining) until `2026-12-27T00:55:01Z`**,
    pausing (or requesting explicit confirmation before using a banked reset) if
    the weekly window reaches `0%`, while keeping paid spending-credit debits at
    `0` (`credit_balance = 31793.4978140000`).
  - Cycle 4 independent acceptance review (`01a2ab7a-195b-7be2-bf66-5b887fd967eb`,
    `01a2ab89-8ac0-7e70-9d0f-2833bd0976c6`, reading `2026-12-25T04:53:57.554473Z`):
    `33%` remaining (`67%` used; `5` points used from `38%` session baseline,
    `33%` authorized weekly allowance remaining).
  - Cycle 5 independent Astra exploration (`01a2ab92-9f32-7023-8aa7-adc07a03c270`,
    `33%` remaining) and independent acceptance review (`01a2ae17-94da-7523-931e-23576e3f17cb`,
    `01a2ae26-5e62-7753-9ff4-26d3b79de928`, `01a2ae2b-e08e-70f3-9531-63bd79c705ed`,
    reading `2026-12-25T17:08:38.895210Z`): `29%` remaining (`71%` used; `9` points
    used from `38%` session baseline, `29%` authorized weekly allowance remaining,
    `31793.4978140000` credits unchanged).
  - Scheduled Cycle 6 Strategy Review (`01a2ae32-9332-7b31-9d03-66f713e764e0`,
    reading `2026-12-25T17:24:46.100431Z`): `29%` remaining (`71%` used;
    `31793.4978140000` credits unchanged); Cycle 6 independent acceptance reviews
    (`01a2ae64`, `01a2ae75`, `01a2ae7c`, `01a2ae82`, `01a2ae85`, reading
    `2026-12-25T18:47:20.721867Z`): `24%` remaining (`76%` used; `14` points used
    from `38%` session baseline, `24%` authorized weekly allowance remaining,
    `31793.4978140000` credits unchanged; Cycle 6 accepted).
  - Meta-proving process update pre-review baseline (`2026-12-25T21:38:44.469190Z`
    and `2026-12-25T21:44:55.593080Z`, same account `afdb1338-33ae-4d64-b876-e4d7ed91ce1a`,
    `prolite`, `reset_at: 2026-12-27T00:55:01.000000Z`, `stale: false`): `21%`
    remaining (`79%` used, reflecting intervening account-wide usage charged
    conservatively; `credit_balance = 31793.4978140000` unchanged, `0` paid credit
    spend). Post-initial-review reading (`01a2af2a-6228-7bc3-aff0-6d5689bbc9fa`,
    `2026-12-25T21:48:00.796594Z`): `21%` remaining (`0` points drop). Pre-recheck-1
    (`2026-12-25T21:52:50.436079Z`) and post-recheck-1 (`01a2af31-989e-7b30-ab82-76f1424d16f3`,
    `2026-12-25T21:54:53.185645Z`): `20%` remaining (`1` point charged conservatively
    across the account window). Pre-recheck-2 (`2026-12-25T21:57:30.958153Z`) and
    post-recheck-2 (`01a2af35-cea8-7803-a92c-63da8a4dcd41`,
    `2026-12-25T21:59:23.788305Z`): `20%` remaining (`0` points drop). Pre-recheck-3
    (`2026-12-25T22:00:56.649240Z`) and post-recheck-3 (`01a2af39-038c-7f43-8205-37ffe1448ab2`,
    `2026-12-25T22:02:28.146272Z`): `20%` remaining (`0` points drop; `20%`
    authorized weekly allowance remaining, `credit_balance = 31793.4978140000`
    unchanged).
  - Non-BBP candidate-bases note (`docs/m4-non-bbp-candidate-bases.md`) pre-work
    baseline (`2026-12-25T22:11:45.974110Z` and `2026-12-25T22:15:30.752826Z`,
    same account/window `reset_at: 2026-12-27T00:55:01.000000Z`): `19%`
    remaining (`81%` used). Post-initial-review
    (`01a2af46-5fa7-7f72-8033-c07b725a13d7`, `2026-12-25T22:18:23.085960Z`),
    pre-recheck-1 (`2026-12-25T22:22:35.920707Z`), and post-recheck-1
    (`01a2af4c-db6c-7e93-adf5-352b4dccf0c7`, `2026-12-25T22:25:22.098694Z`): `19%`
    remaining. Pre-recheck-2 (`2026-12-25T22:31:27.677137Z`), post-recheck-2
    (`01a2af55-1bd4-7fb1-90dc-18e149e48c41`, `2026-12-25T22:34:36.389845Z`), and
    pre-recheck-3 (`2026-12-25T22:46:36.241937Z`, same `reset_at:
    2026-12-27T00:55:01.000000Z`): `18%` remaining (`1` point observed across the
    closed `2026-12-27T00:55:01Z` segment). Post-recheck-3 readings
    (`01a2af63-3d3c-7560-a7f7-44db51d02ad2`, `2026-12-25T22:49:34.182550Z` and
    `2026-12-25T22:49:52.251698Z`, `stale: false`): endpoint reported a new
    rolling `604800`s window (`reset_at: 2027-01-01T22:49:34Z` /
    `2027-01-01T22:49:52Z`, `remaining_percent: 100%`, `used_percent: 0%`, with
    `available_resets: 1`, `confirmed_reset_uses: 3`, and `credit_balance =
    31793.4978140000` unchanged—no banked reset redeemed and `0` paid credit
    spend; take a fresh baseline reading before any new OpenAI session).
  - `README.md` status & multi-gate filter summary independent acceptance reviews
    (`01a2af92-6071-7db1-92ba-e4a2567de9f1`, `01a2af97-b3f1-7ce0-a5e3-2d6b3cd33538`,
    `01a2af9c-572c-7741-8f8f-3bd5d7b0901c`, new window `reset_at:
    2027-01-01T22:58:06.000000Z`, `2026-12-25T23:37:04.858982Z` →
    `2026-12-25T23:51:52.555914Z`, `stale: false`): `98%` → `97%` remaining
    (`1` point observed across three review passes, `credit_balance =
    31793.4978140000` unchanged, `0` paid credit spend).
  - Standalone multi-gate filter & Basis-Point Audit briefing
    (`docs/multi-gate-filter-briefing.md`) independent acceptance reviews
    (`01a2afa8-8a95-7a90-8768-b65c7c3b692d`, `01a2afaf-d227-7100-9e6a-7e7a6c7a864d`,
    `01a2afb5-3d4a-7251-9d2d-f9201e05e119`, same window `reset_at:
    2027-01-01T22:58:06.000000Z`, `2026-12-25T23:57:46.975918Z` →
    `2026-12-26T00:18:35.748821Z`, `stale: false`): `97%` → `96%` remaining
    (`1` point observed across three review passes, `credit_balance =
    31793.4978140000` unchanged, `0` paid credit spend).
  - `m4/bbp-5adic` rollout & Research Cycle 7 resumption baseline
    (`2026-12-26T00:57:43.125941Z`, same account `afdb1338-33ae-4d64-b876-e4d7ed91ce1a`,
    `prolite`, `reset_at: 2027-01-01T22:58:06.000000Z`, `stale: false`,
    `available_resets: 1`, `confirmed_reset_uses: 3`, `credit_balance =
    31793.4978140000` unchanged): `95%` remaining (`5%` used; user authorized
    using the current weekly allowance window down to `0%` remaining while
    reserving capacity for final validation and independent Astra acceptance
    review, redeeming `0` banked resets, and keeping paid credit debits at `0`;
    earlier Cycle 7 independent Astra exploration `01a2ae8d-e06b-7ac1-95fc-d59c7dca2639`
    ran during the closed `2026-12-27T00:55:01Z` segment at ~`2026-12-25T18:54Z`–`18:59Z`).
    Pre-initial-review Cycle 7 reading (`2026-12-26T02:24:55.052397Z`): `95%` remaining;
    post-initial-review Cycle 7 reading (`01a2b02f-3abc-7ab0-8987-ceb1aafda024`,
    `2026-12-26T02:34:12.683716Z`): `94%` remaining (`1` point observed across initial
    Cycle 7 acceptance review). Pre-recheck-1 (`2026-12-26T02:47:19.049923Z`) and
    post-recheck-1 (`01a2b040-3cd6-7f42-b496-ccb27dfac166`,
    `2026-12-26T02:52:05.795105Z`): `93%` remaining (`7%` used). Pre-recheck-2
    (`2026-12-26T02:59:34.927874Z`): `93%` remaining; post-recheck-2
    (`01a2b04b-17f0-7230-94b2-7b3ed56888c2`, `2026-12-26T03:04:59.702101Z`): `92%`
    remaining (`8%` used). Pre-recheck-3 (`2026-12-26T03:09:38.346915Z`) and
    post-recheck-3 (`01a2b053-ef21-7df2-80b2-611d1cc88f3b`,
    `2026-12-26T03:13:09.371777Z`): `92%` remaining. Pre-recheck-4
    (`2026-12-26T03:15:01.297975Z`): `92%` remaining; post-recheck-4
    (`01a2b058-ff61-7831-83c1-b2b0891ea9d1`, `2026-12-26T03:17:28.032014Z`): `91%`
    remaining (`9%` used). Pre-recheck-5 (`2026-12-26T03:20:35.288935Z`) and
    post-recheck-5 (`01a2b05e-ab53-7af1-85c2-3a5c9605a73d`,
    `2026-12-26T03:24:06.479623Z`): `91%` remaining (`9%` used across initial
    review + 5 focused rechecks from the `95%` resumption baseline, `credit_balance =
    31793.4978140000` unchanged, `0` banked resets redeemed).
  - Research Cycle 8 pre-exploration reading (`2026-12-26T03:36:59.938571Z`, same
    account `afdb1338-33ae-4d64-b876-e4d7ed91ce1a`, `prolite`, `reset_at:
    2027-01-01T22:58:06.000000Z`, `stale: false`): `90%` remaining (`10%` used;
    `1` point observed between Cycle 7 commit/push and Cycle 8 start, charged
    conservatively). Post-exploration Cycle 8 reading (`01a2b06d-14ac-70f3-abd6-104a579361b2`,
    `2026-12-26T03:42:15.846872Z`, `stale: false`): `90%` remaining (`5` points
    observed across the closed `2027-01-01T22:58:06Z` segment from `95%` to `90%`,
    `credit_balance = 31793.4978140000` unchanged, `0` resets redeemed by supervisor).
  - External quota replenishment boundary & Cycle 8 acceptance-review baseline
    (`2026-12-26T04:29:27.017586Z`, after user resumed with renewed quota; same
    account `afdb1338-33ae-4d64-b876-e4d7ed91ce1a`, `prolite`, new rolling `604800`s
    window `reset_at: 2027-01-02T04:13:57.000000Z`, `stale: false`,
    `available_resets: 0`, `confirmed_reset_uses: 4` externally prior to reading,
    `credit_balance = 31793.4978140000` unchanged): `100%` remaining (`0%` used;
    prior `2027-01-01T22:58:06Z` segment closed explicitly per `ai-usage` rules).
    Post-initial-review Cycle 8 reading (`01a2b09d-57c9-7b72-947f-a24489758ea1`,
    `2026-12-26T04:38:14.288678Z`, `stale: false`): `100%` remaining (`0` points
    drop). Pre-recheck-1 (`2026-12-26T04:53:58.229118Z`): `100%` remaining;
    post-recheck-1 (`01a2b0b4-74f0-7c51-8399-88e810ab4daf`,
    `2026-12-26T05:02:10.135446Z` and `2026-12-26T05:12:24.418832Z`,
    `stale: false`): `99%` remaining (`1` point observed). Pre-recheck-2
    (`2026-12-26T05:22:22.604711Z`): `99%` remaining; post-recheck-2
    (`01a2b0cd-41cb-7760-a1e0-112cd49f0550`, `2026-12-26T05:29:04.610686Z`, `stale: false`):
    `98%` remaining (`2` points observed from `100%` baseline; Cycle 8 accepted
    and pushed as `51ba6c2`).
  - Research Cycle 9 pre-advisory reading (`2026-12-26T05:41:55.129528Z`, same
    window `reset_at: 2027-01-02T04:13:57.000000Z`, `stale: false`): `98%`
    remaining. Post-advisory Cycle 9 consultation reading
    (`01a2b0df-ae60-7e93-930f-dd0f95dc677c`, `2026-12-26T06:03:58.087121Z`,
    `stale: false`): `97%` remaining (`3%` used). Pre-initial-review Cycle 9
    reading (`2026-12-26T06:12:41.106825Z`) and post-initial-review reading
    (`01a2b0fb-49c9-75a1-987c-ea08840a9c06`, `2026-12-26T06:18:41.008130Z`,
    `stale: false`): `97%` remaining. Pre-recheck-1 (`2026-12-26T06:28:40.819205Z`)
    and post-recheck-1 (`01a2b10b-49b1-7bf1-9a89-d56241b3c052`,
    `2026-12-26T06:37:10.175643Z`, `stale: false`): `96%` remaining. Pre-recheck-2
    (`2026-12-26T06:51:05.296178Z`) and post-recheck-2
    (`01a2b11f-6cd7-73d2-b475-1cb55e064d6e`, `2026-12-26T06:56:56.191464Z`,
    `stale: false`): `96%` remaining. Pre-recheck-3 (`2026-12-26T07:00:23.921722Z`)
    and post-recheck-3 (`01a2b127-514c-7151-a9c0-25ee93d02c5c`,
    `2026-12-26T07:04:02.778426Z`, `stale: false`): `96%` remaining (`4` points
    observed from `100%` baseline on window `reset_at: 2027-01-02T04:13:57.000000Z`,
    `credit_balance = 31793.4978140000` unchanged, `0` banked resets redeemed by
    supervisor; Cycle 9 accepted and pushed as `e240e83`).
  - Research Cycle 10 Carbon-only implementation & acceptance-review readings
    (same account `afdb1338-33ae-4d64-b876-e4d7ed91ce1a`, `prolite`, `reset_at:
    2027-01-02T04:13:57.000000Z`, `stale: false`, `available_resets: 0`,
    `confirmed_reset_uses: 4`, `credit_balance = 31793.4978140000` unchanged):
    mid-cycle checkpoint (`2026-12-26T07:35:51.709445Z`): `95%` remaining (`5%`
    used; `0` advisory Astra calls in Cycle 10, `1` account-wide point observed
    between `07:04Z` and `07:35Z` charged conservatively); pre-initial-review
    delegation reading (`2026-12-26T07:52:52.327235Z`): `95%` remaining;
    post-initial-review reading (`01a2b157-35ea-7352-884a-8d82eeb47649`,
    `2026-12-26T07:58:26.026144Z`): `95%` remaining (`0` points drop);
    pre-recheck-1 reading (`2026-12-26T08:08:59.720530Z`) and post-recheck-1
    reading (`01a2b165-dd18-7730-8400-c167434629dd`,
    `2026-12-26T08:13:26.451661Z`): `95%` remaining; pre-recheck-2 reading
    (`2026-12-26T08:19:49.854647Z`) and post-recheck-2 reading
    (`01a2b16f-a1a1-7db2-a66a-f7ee5e346020`, `2026-12-26T08:23:54.745244Z`):
    `95%` remaining; pre-recheck-3 reading (`2026-12-26T08:30:44.542406Z`) and
    post-recheck-3 reading (`01a2b179-bbe5-7771-bfb2-b3de38b31b1a`,
    `2026-12-26T08:34:20.046847Z`): `94%` remaining (`1` account-wide point
    observed between `08:23Z` and `08:30Z` charged conservatively; `94%`
    authorized weekly allowance remaining, `credit_balance = 31793.4978140000`
    unchanged, `0` banked resets redeemed; Cycle 10 accepted and pushed as
    `3821a88`).
  - Research Cycle 11 Astra exploration & pre-review checkpoint readings
    (same account `afdb1338-33ae-4d64-b876-e4d7ed91ce1a`, `prolite`, `reset_at:
    2027-01-02T04:13:57.000000Z`, `stale: false`, `available_resets: 0`,
    `confirmed_reset_uses: 4`, `credit_balance = 31793.4978140000` unchanged):
    pre-exploration reading (`2026-12-26T08:46:51.096163Z`): `94%` remaining;
    post-exploration reading (`01a2b189-8ca7-77f3-a2aa-473d4e5815b4`,
    `2026-12-26T08:57:12.481718Z`): `94%` remaining (`0` points drop);
    post-Lean-build pre-review checkpoint reading (`2026-12-26T09:37:38.645639Z`)
    and pre-initial-review reading (`2026-12-26T09:53:02.577743Z`): `93%`
    remaining (`7%` used from the `100%` `2026-12-26T04:29:27Z` segment
    baseline; `1` account-wide point observed between `08:57Z` and `09:37Z`
    charged conservatively); post-initial-review reading
    (`01a2b1c5-5e16-77e0-a476-563e76e35354`, `2026-12-26T09:58:55.264174Z`):
    `93%` remaining (`0` points drop); pre-recheck-1 reading
    (`2026-12-26T10:18:33.620525Z`) and post-recheck-1 reading
    (`01a2b1de-0773-7551-9f0b-ec00087a6ffd`, `2026-12-26T10:27:30.289194Z`):
    `93%` remaining; pre-recheck-2 reading (`2026-12-26T10:36:42.854386Z`) and
    post-recheck-2 reading (`01a2b1ed-24ca-7e43-b1e9-866fd9007f65`,
    `2026-12-26T10:42:33.154023Z`): `93%` remaining; pre-recheck-3 reading
    (`2026-12-26T10:48:51.283533Z`): `93%` remaining; post-recheck-3 reading
    (`01a2b1f8-4dbc-7613-8ba5-73413e0bd093`, `2026-12-26T10:53:25.437952Z`):
    `92%` remaining (`8%` used from the `100%` `2026-12-26T04:29:27Z` segment
    baseline; `92%` authorized weekly allowance remaining, `credit_balance =
    31793.4978140000` unchanged, `0` banked resets redeemed; Cycle 11 committed
    and pushed as `b545b69`).
  - Research Cycle 12 Strategy & Level `2.5` Basis-Point Audit consultation
    readings (same account `afdb1338-33ae-4d64-b876-e4d7ed91ce1a`, `prolite`,
    `reset_at: 2027-01-02T04:13:57.000000Z`, `stale: false`,
    `available_resets: 0`, `confirmed_reset_uses: 4`, `credit_balance =
    31793.4978140000` unchanged): Cycle 12 start reading
    (`2026-12-26T11:00:35.916580Z`): `92%` remaining; pre-advisory-consultation
    reading (`2026-12-26T11:17:46.152865Z`): `92%` remaining;
    post-advisory-consultation reading (`01a2b213-12b4-7303-a3de-5923a18ca4b6`,
    `2026-12-26T11:27:37.661197Z`): `92%` remaining (`0` points drop across the
    Cycle 12 advisory strategist consultation); pre-initial-review reading
    (`2026-12-26T11:55:42.217373Z`): `92%` remaining; post-initial-review reading
    (`01a2b235-d6e9-78e1-a432-d060396a3162`, `2026-12-26T12:01:54.566881Z`):
    `92%` remaining (`0` points drop across initial Cycle 12 acceptance review);
    pre-recheck-1 reading (`2026-12-26T12:13:21.771344Z`): `92%` remaining;
    post-recheck-1 reading (`01a2b245-d13c-7772-8d34-6e4114f3ab96`,
    `2026-12-26T12:17:53.954106Z`): `92%` remaining (`0` points drop across
    Focused Recheck 1); pre-recheck-2 reading (`2026-12-26T12:21:51.903572Z`):
    `92%` remaining; post-recheck-2 reading (`01a2b24d-7104-7581-83d7-28a0be52c318`,
    `2026-12-26T12:25:20.538405Z`): `92%` remaining (`0` points drop across
    Focused Recheck 2); pre-recheck-3 reading (`2026-12-26T12:28:31.316955Z`):
    `92%` remaining; post-recheck-3 reading
    (`01a2b253-8cbf-77d3-aae9-0ea2f9348316`, `2026-12-26T12:31:14.901931Z`):
    `92%` remaining (`0` points drop across the entire Cycle 12 consultation and
    4-pass acceptance review; `92%` authorized weekly allowance remaining,
    `credit_balance = 31793.4978140000` unchanged, `0` banked resets redeemed;
    Cycle 12 committed and pushed as `9bb9a14`).
  - Research Cycle 13 Astra exploration & acceptance-review readings (same account
    `afdb1338-33ae-4d64-b876-e4d7ed91ce1a`, `prolite`, `reset_at:
    2027-01-02T04:13:57.000000Z`, `stale: false`, `available_resets: 0`,
    `confirmed_reset_uses: 4`, `credit_balance = 31793.4978140000` unchanged):
    Cycle 13 start readings (`2026-12-26T12:35:44.784046Z` and
    `2026-12-26T12:44:18.893463Z`): `92%` remaining; pre-exploration reading
    (`2026-12-26T13:02:33.734046Z`): `92%` remaining; post-exploration reading
    (`01a2b272-8fd5-71a0-a085-7a9c68ba8b0a`, `2026-12-26T13:11:01.405546Z`):
    `92%` remaining (`0` points drop across the Cycle 13 unprimed exploration
    consultation); pre-initial-review reading (`2026-12-26T13:30:52.629203Z`):
    `92%` remaining; post-initial-review reading
    (`01a2b28c-e679-7600-8649-9f0a779673ca`, `2026-12-26T13:36:54.480014Z`):
    `92%` remaining; pre-recheck-1 reading (`2026-12-26T13:50:39.496988Z`):
    `92%` remaining; post-recheck-1 reading
    (`01a2b2a7-b03b-7ef2-acde-7950b06440c5`, `2026-12-26T14:05:22.172479Z`):
    `92%` remaining (`0` points drop across Initial Review and Focused Recheck 1);
    pre-recheck-2 reading (`2026-12-26T14:12:53.019558Z`): `92%` remaining;
    post-recheck-2 reading (`01a2b2b3-0c5c-7ff0-9a2d-efaa73298d0b`,
    `2026-12-26T14:17:54.559988Z`): `91%` remaining (`1` percentage point drop
    across Focused Recheck 2); pre-recheck-3 reading
    (`2026-12-26T14:21:52.436880Z`): `91%` remaining; post-recheck-3 reading
    (`01a2b2bb-8733-76f1-b669-6c60e2616041`, `2026-12-26T14:25:25.788369Z`):
    `91%` remaining (`0` points drop across Focused Recheck 3; `92% → 91%` =
    `1` percentage point total drop across the entire Cycle 13 exploration and
    4-pass acceptance review; `91%` authorized weekly allowance remaining,
    `credit_balance = 31793.4978140000` unchanged, `0` banked resets redeemed;
    Cycle 13 committed and pushed as `5bd5eb9`).
  - Research Cycle 14 Astra exploration & pre-review readings (same account
    `afdb1338-33ae-4d64-b876-e4d7ed91ce1a`, `prolite`, `reset_at:
    2027-01-02T04:13:57.000000Z`, `stale: false`, `available_resets: 0`,
    `confirmed_reset_uses: 4`, `credit_balance = 31793.4978140000` unchanged):
    Cycle 14 start reading (`2026-12-26T14:29:38.007391Z`): `91%` remaining;
    pre-exploration reading (`2026-12-26T14:52:33.529800Z`): `91%` remaining;
    post-exploration reading (`01a2b2d7-1dc0-7bd0-91b1-bc4eaaca29e4`,
    `2026-12-26T15:06:57.948558Z`): `91%` remaining (`0` points drop across the
    Cycle 14 unprimed exploration consultation); pre-initial-review reading
    (`2026-12-26T15:31:03.257704Z`) and post-initial-review reading
    (`01a2b2fc-003d-7b41-9e85-18d3a501a56a`, `2026-12-26T15:40:04.969356Z`):
    `91%` remaining (`0` points drop across initial Cycle 14 acceptance review);
    pre-recheck-1 reading (`2026-12-26T16:16:12.669174Z`) and post-recheck-1
    reading (`01a2b325-035a-7421-a30c-e52ff0cffc6c`,
    `2026-12-26T16:23:45.929869Z`): `91%` remaining (`0` points drop across
    Focused Recheck 1); pre-recheck-2 reading (`2026-12-26T16:37:22.339071Z`)
    and post-recheck-2 reading (`01a2b337-569d-7a73-8160-b9e6aef2e411`,
    `2026-12-26T16:43:02.744283Z`): `91%` remaining (`0` points drop across
    Focused Recheck 2); pre-recheck-3 reading (`2026-12-26T16:48:23.788195Z`)
    and post-recheck-3 reading (`01a2b341-5184-7120-982e-feff538480ee`,
    `2026-12-26T16:53:28.913735Z`): `91%` remaining (`0` integer percentage
    points drop across all five Cycle 14 Astra invocations; **`91%` unused
    authorized weekly allowance preserved for resumption** on window
    `reset_at: 2027-01-02T04:13:57.000000Z`, `credit_balance = 31793.4978140000`
    unchanged, `0` banked resets redeemed; Cycle 14 independently accepted and
    session paused at user request prior to Research cycle 15).
- **Pre-repair / pre-synthesis vs. actual decisions across Cycles 1–14:**
  - *Cycle 1:* Pre-synthesis choice suspended narrow `J_s` placement searches on
    shared invariants; synthesizing Astra's rational-perturbation test produced
    Wall-C Dyadic-Anchor Rigidity, sharpening reopening triggers to global `ℚ(n)`.
  - *Cycle 2:* Pre-review draft over-generalized generic-shift `hblock` small-block
    failure; review repair (`D3, D7, D8, I2`) measured `0/14` small-block `[12/16, 13/16)`
    visits at `N = 36` (`1 ≤ t < 240`) and suspended unguided `(hcell, hblock)`
    searches in favor of multi-shift operators.
  - *Cycle 3 & Strategy Review:* Countermodel `(D, D - 4C)` retired cofinal
    positive *desert-index* (`n ≥ 1`) top-octave denominator coprimality without
    global `c_n ∈ ℚ(n)` or complementary `{1, 5}` vs. `{3, 7} mod 8` residue-class
    allocation before formalization; Astra's independent Strategy Review (`01a2ab2d`)
    caught `1/17 < 16/257 < τ_TM < 271/4352` and specialized Carbon's moment-cancelling
    Rank 1 to `R_{N,k} = (16/15)^k ∇^k S_N` (`N = (5^(2r)-1)/8, k = ⌊N/2⌋`),
    adopted with `b_N`-thickened cylinder avoidance transfer (`D4`).
  - *Cycle 4:* Reusing `FiveAdicNonCancellation.lean` eliminated duplicate 5-adic
    prefix valuation code and showed `16 - 1 = 15` + `p ≤ 5^(2r) + 4` gives an
    **Euler-cover-free** `< 1/5^k` complete-period grid for every `r ≥ 1` (while
    `p ≤ 5^(2r) + 8 < 2*5^(2r) + 1` gives the same `G^*_{N,k} ≥ 5^k` grid on
    `A_*(n)`, substantiating suspension of grid amplification); Cycle 4 review
    repair (`01a2ab7a`: `D1, D5, Q2`) sharpened the `V`-sufficiency target to
    `∀ ε > 0, ∀ r_0, ∃ r ≥ r_0, E_{N_r}(H_r) ≤ L_r^(1+ε)` and replaced the naive
    binomial top-octave pole test with `p ∤ F_{N-m_p}` (`24/24` surviving at
    `r = 2`, `414/414` at `r = 3`, general cofinal survival open for Cycle 5).
  - *Cycle 5:* Carbon recorded its provisional plan (`scratch/cycle5_carbon_provisional.md`,
    SHA-256 `faf5b081...`: formalizing `I5` + `I6` + Euler–Beta step cancellation +
    testing `{1,5}`–`{3,7}` cross-stratum dispersion) before consulting independent
    Astra exploration (`01a2ab92-9f32-7023-8aa7-adc07a03c270`). Synthesizing both
    retired pure `{1, 5} mod 8` top-octave survival (`4 C` local isomorphism +
    `20/21,625` sporadic half-order vanishings incl. `(33, 16, 257)` + finite-scale
    irrational twist `R_B(m)`) and converted the Priority 2 collision problem into
    a `5^(2r-1)` chord-slope incidence graph on `(ZMod (5^(2r-1)))^2`, where the
    slope-averaged first moment is unconditionally `O(L log L)` (`∑_c C(c) ≤ (2r-1) L^2`)
    and finite `r = 3` variance `V_1953 / L^2` observes `0.5595` on `A(n)` vs.
    `> 820.63` across the five tested controls.
  - *Cycle 6 & Scheduled Strategy Review:* Carbon recorded its pre-consultation
    provisional ranking (`scratch/cycle6_provisional_strategy_ranking.md`, SHA-256
    `6ab6c3b8...`: proving vertical shear invariance + complete-period coset
    realization, formalizing the Pochhammer closed form, suspending unconditioned
    single-anchor coset reparametrizations, and ranking multi-order Pochhammer/Padé
    Wronskians + dual-stratum `{1,5}`–`{3,7}` coupling). Independent Astra Strategy
    Review (`01a2ae32-9332-7b31-9d03-66f713e764e0`) converged on suspending
    unconditioned chord-slope moment escalation, exposed the sparse-zero normal-number
    strength mismatch on global collision variance, and contributed fixed-hole `O_I(1)`
    Fourier exceptional lists, denominator-cutoff projective `5`-adic compatibility
    `a_{r+1} ≡ a_r mod 5^(2r)`, the `7`-pole power-of-three twist
    `R~_B = 4C + 3^(-B)*(A - 4C)`, and joint `25`-decimation `101`-adic logarithmic
    prime-ideal separation; initial Cycle 6 acceptance review (`01a2ae64`, `I2`)
    then observed that at `j = 1` (`ρ = 1 - i`) both `A` (`16 - 16i`) and `4C` (`32`)
    have `(101, i - 10)`-unit logarithmic weights, narrowing Cycle 7 to pilot the
    weighted `(A, 4C)` inherited/complementary decimation identity (with finite-boundary
    terms) before expanding to a 5-model valuation matrix or any transcendence work.
  - *Cycle 7:* Carbon recorded its pre-consultation provisional assessment
    (`cycle7_carbon_provisional.md`, SHA-256 `66733c1b...`: proving the real-variable
    `(A, 4C)` `5^(2s)`-decimation split + finite-boundary cutoff bounds, suspending the
    5-model logarithmic valuation matrix and transcendence formalization upon
    logarithmic recombination + `R~_B` chiral persistence, and formalizing Pochhammer
    step-`0` sign separation) before consulting independent Astra exploration
    (`01a2ae8d-e06b-7ac1-95fc-d59c7dca2639`). Astra independently reached the same
    Priority 2 suspension verdict and contributed the window-accurate two-order
    `(k_-(r), k_+(r)) = (34, 35)*5^(2r - 4)` `5`-adic determinant (`v_5(Δ_r) = 1` via
    Lucas compression) together with the linear-precision growing-height twist
    `R~_{B_r}` (`B_r = 4*5^(2r - 1)`), synthesized with Carbon's actual-BBP inherited
    and complementary finite-boundary `5^(2s)`-decimation upper bounds into
    `TwoOrderHeightRigidity.lean` (`17` public theorems); Cycle 7 acceptance reviews
    (`01a2b02f-3abc-7ab0-8987-ceb1aafda024` `I1`/`Q1`,
    `01a2b040-3cd6-7f42-b496-ccb27dfac166` `D7`/`I5`, and
    `01a2b04b-17f0-7230-94b2-7b3ed56888c2` `D12`/`I7`–`I8`) then supplied the two-sided
    common prime-to-`5` denominator bound `D_(N_r, k)^(A) ∣ 3^k * U_(N_r)`
    (`log U_N = 6N + o(N)`) and both `I1` and the bounded nonzero difference-preserving
    translation `X_k = R_(N_r, k)^(A) + 5*t_r/U_(N_r)` (`5 ≤ 5*t_r/U_(N_r) < 10`, `I5`),
    narrowing Cycle 8 directly to initial-prefix pinning (`X_0 = S_(N_r)^(A)`) and
    cross-anchor shift coupling across outcomes (a)–(c).
  - *Cycle 8:* Carbon recorded its pre-consultation provisional analysis
    (`cycle8_carbon_provisional.md`, SHA-256 `3367d206...`: deriving the Pascal
    shift-to-order difference tautology + `1D` homogeneous kernel reconstruction for
    Outcome `(c)`, identifying pre-horizon `(8m + 5)` CRT block steering for Outcome `(b)`,
    and recommending suspending Priority 3 on `(b)`/`(c)`) before consulting a neutral
    independent `gpt-6.3-astra` exploration (`01a2b06d-14ac-70f3-abd6-104a579361b2`).
    Astra independently converged on Outcomes `(b)` & `(c)` and suspending Priority 3,
    and contributed the PNT-free disjoint-block `[L_r, 2*L_r]` (`2*L_r < N_r - k_r <
    N_r < 5*N_r = L_(r+1)`) recursive construction; Carbon synthesized this with an
    elementary arithmetic-progression partial-fraction proof of `B_L > max(145, 8*L)*16^L`
    (`L ≥ 15`) and fixed-degree `ℚ(m)` step-`0` rigidity into
    `CrossAnchorObstruction.lean` (`14` `@[expose]` defs + `18` public theorems,
    committed at `51ba6c2`).
  - *Cycle 9 (Strategy Review, Level 2.5 Basis-Point Audit, `(S1)` Scout & 9-Cycle
    Process Review):* Carbon recorded its pre-consultation assessment
    (`cycle9_carbon_provisional.md`, SHA-256 `45ec3a72...`) and executed
    `s1_gate1_probe.py` before consulting an unprimed read-only `gpt-6.3-astra`
    strategist/auditor (`01a2b0df-ae60-7e93-930f-dd0f95dc677c`, SHA-256 `13b0b08d...`).
    Both independently derived the sharp universal irrational central-interval
    threshold `δ < τ_TM ≈ 0.0622701682` (`Rung 2`); Astra added iterated
    `μ(0)=01, μ(1)=10` desubstitution carry-block constraints
    `A(x) ⟹ ∀ k ≥ 1, ∃ S_k, ∀ j ≥ 0, ‖(16^ℓ + 1) * 16^(S_k + j*2^k) * x‖ ≤ 16^(-ℓ)`
    and the single-return Furstenberg reduction `H(θ) ↔ liminf ‖(16^n - p)θ‖ = 0`
    joined to `(S1-D)` period denominators. Cycle 9 acceptance review passes
    (`01a2b0fb-49c9-75a1-987c-ea08840a9c06`, `01a2b10b-49b1-7bf1-9a89-d56241b3c052`,
    `01a2b11f-6cd7-73d2-b475-1cb55e064d6e`, and `01a2b127-514c-7151-a9c0-25ee93d02c5c`)
    caught `D1–D14`, `I1–I9`, and `Q1–Q3`—with
    arithmetic enclosures (`0.0622701682`, effective `P_48 + 4*λ*P_50` multi-weight scaling,
    `floor(16^220 * pi_lo)` check, and row-specific `IMP-2` assertions incl. `3905 / 3907 / 3909`
    exact 3-d.p. rounding bounds) reconciled in `s1_gate1_probe_v5.py` (`8e873207...`), and symbolic proof repairs
    (discarding unbounded initial runs + explicit `t_(4n+1) = t_(4n+2) = 1 - t_n` odd-index
    doublets), quantified `S_k` offsets, vanishing weighted-error hypotheses, Furstenberg
    1967 Theorem IV.1 / Hata 1993 citations, and `3.5` focused-recheck / `4.5` total-pass
    baseline metrics reconciled across [m4-non-bbp-candidate-bases.md](m4-non-bbp-candidate-bases.md),
    [retrospective-2026-12-26-m4-cycle9.md](retrospectives/retrospective-2026-12-26-m4-cycle9.md),
    and [m4-continuation-review.md](agy-reports/m4-continuation-review.md).
  - *Cycle 10 (`K = 2` Core `Rung 2` formalization & `#2` Scout `Gate 1` screen):*
    Because Cycle 9's Strategy & Basis-Point Review (`45ec3a72...` + `01a2b0df`
    `13b0b08d...`) already supplied the complete self-contained paper proof of
    the sharp irrational $\delta < \tau_{\mathrm{TM}}$ theorem, the quantified
    aligned carry-block implication, and the `(S2) + (S1-D)` single-return test
    contract, Carbon executed Cycle 10 directly (`0` advisory Astra spend, reserving
    OpenAI allowance for acceptance review and Cycle 11 discovery), kernel-checking
    `ThueMorseThreshold.lean` (`1,785` LOC, `4` `@[expose]` defs + `17` public
    theorems, `0` `WeylDifferencing` imports) together with the contrapositive
    rational BBP-prefix criterion `pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_all_classes_bbpPrefix_gt`,
    and freezing `cycle10_probe_v4.py` (`eb4587b8...`), which refuted two-denominator
    `(S2) + (S1-D)` single-return solvability across `1 ≤ n ≤ 23` (`0 / 1,480`
    triples via `g_1 = gcd(14, 3630) = 2` for `t ≥ 1` and `5 ∣ g_n` for `2 ≤ n ≤ 23`
    + `16 ≡ 1 mod 5` for `t ≥ 0`, with finite homogeneous lattice step
    $|\widetilde{W}_{23}| / g_{23} \in (10^{26}, 10^{27})$ recorded as a diagnostic)
    and parked that two-denominator sub-route at `Gate 1` on the decisive modular
    `gcd` trigger. Initial Cycle 10 acceptance review (`01a2b157-35ea-7352-884a-8d82eeb47649`),
    Focused Recheck 1 (`01a2b165-dd18-7730-8400-c167434629dd`), and Focused Recheck 2
    (`01a2b16f-a1a1-7db2-a66a-f7ee5e346020`) found `0` Lean proof or theorem-contract
    defects and surfaced `D1–D12`, `I1–I9`, and `Q1–Q4`, all resolved in
    `ThueMorseThreshold.lean` (`D12` unreachable-helper removal), `cycle10_probe_v4.py`
    (total zero-modulus `solve_prefix_lcm_lean` + literal `Nat.xgcdAux`), `Test.lean`,
    and the Cycle 10 documents (`3821a88`).
  - *Cycle 11 (`K = 2` Core `Ω_TM` / supercritical `271 / 4352` formalization &
    `#2` Scout `(S3)` `Gate 1` screen):* Carbon recorded its pre-consultation
    provisional Cycle 11 analysis (`scratch/cycle11_carbon_provisional.md`,
    `6,901` bytes, SHA-256 `f94ba706f3397f0bc822e7a8431b91de3ee18730ad1562fcdae11c736fc06c8d`:
    identifying the depth-`1` zero-`ε` forbidden gap `[17*τ_TM - 1, 17*(1 - 16*τ_TM)]`,
    balanced `{0, F}` pair-alternation + necessary `Ω_TM` `ω`-limit consequences, and
    the self-similar regime-*(iii)* witness `u = 00 μ(u)` with `S_k^min = 2(2^k - 1)`)
    before consulting an unprimed read-only `gpt-6.3-astra` exploration helper
    (`01a2b189-8ca7-77f3-a2aa-473d4e5815b4`, `/tmp/pi-m4-cycle11-astra-explore-20261226/response.md`,
    `20,566` bytes, SHA-256 `7a3ab7bcee50d2f556db82b66209d7a1e985583ef6917981c5c467a1736e0eeb`).
    Both independently constructed `u_*(m) = ∏_(k ≥ 0) (μ^k(0))^(m_k)` with
    `S_K^min = ∑_(k < K) m_k 2^k` and parked standalone `(S3)` at `Gate 1`;
    Astra additionally identified the **supercritical rational threshold
    `271 / 4352 = wordHexVal(0 1 1 (0 1)^∞)`** together with the **parity-free
    upper wall `17 * τ' / 16 < 271 / 4096`** (`222 / 247` certified BBP hits on
    `13 ≤ s ≤ 259`), sharp one-sided asymmetric thresholds, and the conditional
    `μ(π) < 8` positive-tail disjunction (while Astra's informal non-negative
    completely monotone dyadic perturbation sketch was retracted on initial review
    `01a2b1c5-5e16-77e0-a476-563e76e35354` `D2`, which found `0` defects in the
    `18` public Lean theorem contracts and reduced `ThueMorseSubshift.lean` from
    `2,806` to `2,657` LOC via `I1–I3`, and Focused Recheck 1
    `01a2b1de-0773-7551-9f0b-ec00087a6ffd` added the self-contained uniform
    `μ(H(u)) ≤ 6` upper bound across all `u ∈ Ω_TM` via `I6` while resolving
    `D13–D19`, `I8`, and `Q5`, and Focused Recheck 2
    `01a2b1ed-24ca-7e43-b1e9-866fd9007f65` verified `I6`/`I8` and added the
    self-contained `μ(H(u)) ≤ 5` bound across `2^(ℵ_0)` run-bounded regime-*(iii)*
    words via `I9` plus non-`2`-automaticity of `u_*(k + 2)` via `D20`, and
    Focused Recheck 3 `01a2b1f8-4dbc-7613-8ba5-73413e0bd093` recommended
    Cycle 11 acceptance with `0` remaining defects and `0` open questions).
  - *Cycle 12 (Strategy Review, Level 2.5 Basis-Point Audit & 3-Cycle Pre-Review
    Reconciliation Evaluation):* Carbon recorded its pre-consultation assessment
    (`scratch/cycle12_carbon_provisional.md`, `13,619` bytes, SHA-256
    `1ea7c111ca664d5561747a1f166bcd416f3bd4eda7aab9a099225293d51aba63`) and
    pre-executed `cycle12_audit_probe.py` (`21,107` bytes, SHA-256 `ded5a563...`:
    proving the `e · v = -u · v ∈ ℤ` homogeneous-kernel slab identity +
    `L_e(c) ≥ ‖M θ‖` inhomogeneous lower bound on `(S2) + (S1)`, demonstrating the
    `K = 1` `15 × CancellingDipole` mathematical replica avoiding both
    `[15/256, 1/16]` and `[271/4096, 1/2]` on `11663 ≤ s ≤ 11790`, and
    provisionally proposing a Cycle 13 Lean formalization of BBP's exponential
    odd-denominator growth as a separator alongside a `(2, 3)` Euler arctan Scout)
    before consulting an unprimed read-only `gpt-6.3-astra` strategist
    (`01a2b213-12b4-7303-a3de-5923a18ca4b6`, `28,804` bytes, SHA-256
    `725e9b6d...`). **Astra (`01a2b213`) overturned Carbon's provisional
    exponential-denominator-growth Lean proposal before any Lean spend** by
    constructing the smooth `ℤ[1/3]` prime-valuation-preserving perturbation
    `M_3(n) = A(n) + R_n - 16 R_(n-1)` matching `M_3(0) = 47/15`, finite-`K`
    monotonicity, strictly odd polynomial coefficient denominators, AND **exact
    reduced-denominator `p`-adic valuations `v_p(den)_(M_3) = v_p(den)_A` at
    every prime `p ≠ 3`** while summing to a critical avoider `X`, paired with
    the all-order finite-prime-support Hausdorff collapse theorem (`k = |S|*D + 1`),
    qualified Part A with the exact quotient image `u(ker_ℤ(q)) = (G/g) ℤ` and
    joint kernel `K_0 = ker_ℤ(q) ∩ ker_ℤ(u)` of rank `≥ m - 2`, and contributed
    the new cross-coordinate `#2` Scout join testing `(S1-B/C/D)` and `π/4`
    convergent odd denominators `Q_n` against the aligned base-`256` `{15, 240}`
    Cantor set `C_256` (`dim_H = 1/8`, sublinear exceptional-denominator Farey
    count `O(T^((9 - 7*σ)/8))` for `1/7 < σ ≤ 1`); Carbon verified and froze the
    three executable arithmetic checks (Part A finite `(S1-B/C/D)` quotient/slab
    consistency, Part B `K = 1` `15 × CancellingDipole` replica, and Part C
    finite `K = 2, L = 16` `M_3` instance) in `cycle12_audit_probe_v3.py`
    (`29,266` bytes, SHA-256 `0d8e5d3d...`, superseding `v2` `e97ae4c0...`),
    while recording the all-order Hausdorff finite-prime-support collapse proof
    and `C_256` reduction/Farey proofs on paper (`D7`).
  - *Cycle 13 (`K = 2` `Gate 0`–`Gate 1` Core + `#2` Scout; timed research split
    `32.04` min Core [`77.1%`] vs. `9.54` min `#2` Scout [`22.9%`]):* Carbon
    pre-executed `cycle13_probe_v1.py` (`31,638` bytes, SHA-256 `6cca5774...`,
    receipt `5a559657...`) and pre-recorded `scratch/cycle13_carbon_provisional.md`
    (`8,061` bytes, SHA-256 `f12ce7bd...`: constructing the explicit shifted-Jacobi
    all-order Hausdorff completely monotone irrational-sum critical avoider
    `M_CM(n)` in the unrestricted [no polynomial denominator bound] regime,
    observing finite `33 → 324`-bit floored lower-bound growth of
    `Q_{N, ⌊N/2⌋} |16^N π - R_{N, ⌊N/2⌋}^(A)|`
    on BBP shadows `N = 4..36`, validating the terminating exact `d_{C_256}(Q)`
    branch-and-bound solver with finite separation on `CF (π/4)` / `(S1-D)` vs.
    the `max(2^(4 M_1 + 2), 128)` ceilings on 4 avoiding controls, and
    provisionally queuing a Cycle 14 moving-prime polynomial-denominator
    Hausdorff rigidity test alongside a smooth-denominator `C_256` analytic
    lower-bound test) before consulting an unprimed read-only `gpt-6.3-astra`
    exploration helper (`01a2b272-8fd5-71a0-a085-7a9c68ba8b0a`, `14,391` bytes,
    SHA-256 `19decfda...`). **On paper, Astra (`01a2b272`) resolved the moving-prime
    polynomial-denominator Hausdorff rigidity question, proved diagonal `[m-1/m]`
    Padé divergence, partially resolved the fixed-`S`-smoothness question via
    exact-zero finiteness (leaving useful power-law positive-distance lower
    bounds `d_{C_256}(Q) ≫_S Q^(-κ)` for fixed-`S`-smooth `Q` open beyond the
    trivial `1 / (17 * 256^ord_Q(256))` finite-state floor, `D4`, `I6`), and
    refuted unrestricted `lcm` divisibility as a standalone sufficient condition**
    (`Q = H_m L`, `odd(lcm(1..m)) ∣ Q` with `d_{C_256}(Q) ≤ 1/R`): Carbon audited
    the general paper arguments (`0` new Lean declarations, `D10`—replacing the
    asymptotic Padé norm step with a self-contained trigonometric Parseval bound
    `> 1 / (1024 * 256^m)` giving
    `H_m 16^m |Q_m(1/16)π - R_m(1/16)| ≥ exp((6 - log 256 + o(1)) m)`, adding
    explicit `deg_Y P ≥ 1`, irreducible-factor, and `v_p`-order-excess
    justifications, and incorporating Initial Review `01a2b28c`'s general `D1`
    accelerated-shadow lower-bound proof
    `Q_{N, ⌊N/2⌋} |16^N π - R_{N, ⌊N/2⌋}^(A)| ≥ exp((1 + (1/2) log(32/135) + o(1)) N)`
    plus Recheck 1 `01a2b2a7` & Recheck 2 `01a2b2b3` refinements) and verified
    the corresponding finite instances in `cycle13_probe_v5.py` (`46,732` bytes,
    SHA-256 `3afcac6a...`, receipt `33469c19...`, superseding `v2` `58d9110d...`,
    `v3` `ef759c9e...`, and `v4` `66d7acb1...`), sharpening Cycle 14 to
    multi-shift / rational-moment carry-block tests on Core and an explicit `π/4`
    period-integral family (actual `(S1-D)` Cauchy-residue cofactor `A_n`, whose
    `σ ≈ +0.247` is currently empirical, or an alternative higher-`σ`
    Hata/Rhin–Viola family) requiring **on the same `Q_n → ∞` subsequence** (`I8`)
    **both** an independently established error exponent `σ > κ` (`I7`) **and**
    primitive (`gcd(P, Q_n) = 1`, `I1`) base-`256` carry exclusion (whereas
    prime-square order lifting alone gives only qualitative positivity and would
    need a further quantitative power-law estimate, `I8`) on `#2` Scout.
  - *Cycle 14 (`K = 2` `Gate 0`–`Gate 2` Core + `#2` Scout; timed research split
    `33.64` min Core [`73.1%`] vs. `12.40` min `#2` Scout [`26.9%`] across
    `46.04` min from `14:29:25Z` to `15:15:27Z`):* Carbon pre-executed
    `cycle14_probe_v1.py` (`24,642` bytes, SHA-256 `8195f2e6...`, receipt
    `9d600799...`) and pre-recorded `scratch/cycle14_carbon_provisional.md`
    (`7,158` bytes, SHA-256 `e064a527...`: proving exact rank `6` of the `6`
    non-`π` radix-`16` period constraints and dimension `2` of the formal
    pure-`π` subspace `span{K_A, K_B}`, closed-form 4-channel Type II Simultaneous
    Padé finite growth `d = 1..7`, the `M_dyad` vs. `M(0) = 47/15` rational-moment
    dichotomy, `(S1-D)` `2`-integrality + Frobenius prime-gap cancellation +
    finite `σ_n < 1/7, 1/8` samples at `n ≤ 65`, and `exact_min_prim_carry(Q, k)`)
    before consulting an unprimed read-only `gpt-6.3-astra` exploration helper
    (`01a2b2d7-1dc0-7bd0-91b1-bc4eaaca29e4`, `42,205` bytes, SHA-256
    `1a109cca...`). **Astra (`01a2b2d7`) overturned any conjecture of a universal
    ansatz-free multi-channel Hermite–Padé post-evaluation reduced-denominator
    barrier** via the period-preserving Cauchy interpolation `P(x) = a E(x) +
    (1 - x^8/16) T(x)` (`z^m L_P(z) = O(z^(9m - 1))`, `L_P(1/16) = a(π/4) + b`),
    completed the rational carry classification (`K(X) ⟺ X ∈ ℤ[1/2]` vs.
    periodic `{0, F}` critical avoiders `μ^s(0)^∞`) and `2`-adic `1 + 2^j → 1`
    odd-denominator rational telescoping exclusion under `0 < M(n) ≤ M(0) = 47/15`,
    contributed the **unconditional quasipolynomial recurrent-word complexity
    bound `p_rec(2^K; X) ≤ 2^K * 16^(K + 1) * 3^(K(K + 1))`** across all
    irrational solutions of `K(X)` (with zero offset-compatibility hypothesis),
    supplied the Vieta critical-value product `-512/729`, 2-segment contour
    concavity, and controlled `N = 2^j, 2^j + 1` `2`-adic valuation proof
    yielding `(S1-D)`'s guaranteed reduced exponent range `0 < σ < σ_* :=
    (b - c)/(a + c) ≈ 0.068047` (`D1`, e.g. `σ = 1/15`) and reducing higher
    exponents on favorable members `n_j ∈ {2^j, 2^j + 1}` to extra odd-gcd gain
    `δ_n`, and constructed the dyadic-window single-digit-flip counterexample
    `x_h = 1/17 + 225/256^h` defeating prescribed-divisor-only `Gate 2` carry
    bounds in `[T, 2T]` up to `M ≤ c_κ T^(1 - κ)`; Carbon audited every paper
    proof step (`0` new Lean declarations, incorporating Initial Review
    `01a2b2fc`'s `D1–D11` / `I1–I6`, Focused Recheck 1 `01a2b325`'s
    `D12–D17` / `I7–I10`, and Focused Recheck 2 `01a2b337`'s `D18–D20` / `I11–I13`
    repairs including the exact Hausdorff measure
    `(187/153) δ_0 + (1/64) t^(-7/8)(1-t)(16-t) dt`, `H_{4d} ∣ D_d / odd(d!)^4`,
    self-contained `t = x^8` polynomial Descartes root bound, acute-angle
    corner-saddle `D ≠ 0` with `𝔽_7` cubic irreducibility of `3t^3 + 6t^2 - t + 2`,
    and exponential `Q_{n_j}` lower bound) and froze the finite verifications in
    `cycle14_probe_v5.py` (`45,835` bytes, SHA-256 `bacb9895...`, receipt
    `2efe3a9d...`; superseding `v2` `b59f682d...`, `v3` `ede4dd0a...`, and `v4`
    `7f05622c...`).
- **Mathematical status (`V` / M4 remain open):**
  - *Cycle 1 (`DyadicComparison.lean`, `6` public theorems):* Sparse `2^s + J_s`
    equivalence (`↔`), irrational-sum Models I & II, Wall-C dyadic anchor rigidity.
  - *Cycle 2 (`OneSidedBBPDisjunctivity.lean`, `12` public theorems):* Weyl-free
    disjunctive non-normal `dipole17BBPConst`, strict quarter-interior `17`-cover
    prefix hits, joint `(hcell, hblock)` sufficiency on `π`, analytic `4 C` / `F`
    target-visit cancellation, and `N = 36` `0/6` & `0/14` diagnostic.
  - *Cycle 3 (`MultiShiftNonCollapse.lean`, `10` public theorems):* `↔` equivalence
    with `V` for all `M_u ≠ 0`, sufficient `δ < 1/17` irrational non-collapse,
    unconditional cofinal `(δ, 1 - δ)` visits via `irrational_pi`, and annihilation
    of `4 C(n)` (`n ≥ 1`) and `F(n)` (`n ≥ 15`) outside `(1/18, 17/18)`.
  - *Cycle 4 (`AcceleratedFiveAdicShadow.lean`, `20` public theorems, `343`
    repo-wide `#print axioms` guards in `Test.lean`):* Kernel-checks Borel–Laplace
    integral representation `bbpTail_eq_integral`, exponential linear-window shadow
    `abs(16^(N+t)*π - 16^t*R_{N,k}) ≤ 16^t*(4/15)^(k+1)` (`2k ≤ N+1`), Euler-cover-free
    factorization `den(R_{N,k}) = 5^(2r+k)*D` (`D.Coprime 10`, `(p-1).factorization 5 ≤ 2r-1`)
    and `< 1/5^k` complete-period discrepancy at `N = (5^(2r)-1)/8` (`r ≥ 1`),
    `A_*(n)` negative control, wrap-around `b`-thickened single-arc grid count
    `< m*((v-u)+2b)+1`, and Cauchy–Schwarz `L^2 ≤ card(image f)*(L + 2*strictCollisionCount L f)`,
    plus certified `r = 3` (`N = 1953, L = 390, H = 256`) `390` two-hex-digit
    cell assignments of `π` (`190 / 256` distinct cells occupied) and
    `E_π(256) = E_shadow(256) = 608` 4-Gate separation.
  - *Cycle 5 (`CollisionVisitationBridge.lean`, `7` `@[expose]` defs + `20` public
    theorems, `363` repo-wide `#print axioms` guards in `Test.lean`, discharging
    Cycle 4 `I5–I7`):* Kernel-checks base-`B` digit avoidance `(B - 1)^q`, padded
    sub-block bound, computable `ratHexNearCollisionCount`, explicit `|bbpTail n| +
    16^(L+m)*(4/15)^(k+1)` recurrence visit transfer (`I6`), and unconditional
    asymptotic collision-to-`V` sufficiency `bbpRecurrence_hitsOpenIntervals_late_of_subquadratic_collisions`;
    exact linear-form top-octave `{1, 5} mod 8` pole criterion `p ∣ den(R_{N,k}) ↔
    ¬ p ∣ F_k(N - p/8)` and half-order `(33, 16, 257)` cancellation witness;
    Gate-1 `4 C` top-octave `1 mod 4` local isomorphism + `|R_{N,k}^(4C)| ≤ (1/2)*(4/15)^k`
    `100%` collision collapse (`I5`, paired with paper irrational-sum twist `R_B(m)`);
    pole-cancelling Euler–Beta step `bbpAccelShadow_succ_sub_eq_integral` + strict
    alternating `π` brackets; and `ZMod M` neighbor-shift domination, injective
    `5`-adic chord abscissae `x_i = (16^i - 1)/5 mod 5^s`, and unconditional
    first-moment bound `∑_c chordSlopeCollisionCount s L b c ≤ s * L^2` (`I7`
    full exact tuple/dictionary/integer-variance assertions verified in
    `/tmp/pi-m4-cycle5-dispersion-20261225/checker_v3.py`, SHA-256 `ee84ddb5...`).
  - *Cycle 6 (`ExceptionalDirectionLift.lean`, `4` `@[expose]` defs + `15` public
    theorems, zero `WeylDifferencing` modules in its `14`-module transitive project
    closure, `378` repo-wide `#print axioms` guards in `Test.lean`):* Kernel-checks
    modulo-`5^(2r)` character-orthogonality mean-square bound
    `sum_norm_sq_fiveAdicWindowExpSum_le`, Jordan/Fejér fixed-hole bound
    `card_fiveAdicExceptionalDirections_le` (`≤ 4*(m - 1)^2*(5^(2r)/L + 5*(m - 1))`)
    and explicit `(r, Y)`-uniform constant `4*(m - 1)^2*(43 + 5*(m - 1))`
    (`exists_uniform_bound_fiveAdicExceptionalDirections`, `r ≥ 2`), denominator-cutoff
    prefix identity `bbpPartialSumRat_sub_bbpCutoffPrefixRat` (giving paper
    valuation `v_5(S_(N_r) - T_r) = -1` for all `r ≥ 1` via `8*N_r + 6 = 5*(5^(2r-1) + 1)`),
    `5`-integrality `not_five_dvd_mul_bbpCutoffPrefixRat_den`, projective step
    divisibility `five_pow_dvd_bbpCutoffPrefixRat_step_num`
    (`5^(2r + 1) ∣ num(q_(r+1)*T_(r+1) - q_r*T_r)`),
    compatible primary direction tower `bbpPrimaryDir_succ_mod` (`a_0 = 0, a_1 = 9`,
    `a_r % 5 = 4` for `r ≥ 1`, `¬ 5 ∣ den(T_r - a_r/5^(2r))`), conditional `V`
    sufficiency `bbpRecurrence_hitsOpenIntervals_late_of_cofinal_nonExceptional`
    (under the stated cofinal non-membership hypothesis; translation invariance shows
    bounded lists + compatibility alone do not exclude eventual membership), and `ℚ`
    Pochhammer closed form `bbpAccelShadowRat_succ_sub_eq_pochhammer`; paired with
    frozen exact rational checker `/tmp/pi-m4-cycle6-exceptional-20261225/checker_v3.py`
    (SHA-256 `0488ada2...`, confirming `v_5(S_(N_r) - T_r) = -1` at `r = 1, 2, 3`,
    `a_1..a_4` across `A, 4C, mirror, F, A_*`, `0 / 15,625` BBP exceptional
    directions across `(1/4, 1/2)`, `(3/4, 7/8)`, and all `16` raw + margin-shrunk
    hex intervals at `r = 3` vs. tested avoided-interval controls, `7`-pole
    `R~_200000` twist `[1659, 7909, 11034, 14159] ∋ 14159`, and `25`-decimation
    `101 ∣ (8191^2 + 1)` vs. `{2, 3, 5}` cleared undecimated norm support).
  - *Cycle 7 (`TwoOrderHeightRigidity.lean`, `4` `@[expose]` defs + `17` public
    theorems, zero `WeylDifferencing` modules in its `15`-module transitive project
    closure, `395` repo-wide `#print axioms` guards in `Test.lean`, plus discharging
    Cycle 6 `I8` via the concrete `r = 3, L = 390, (1/8, 7/8), m = 4` `card ≤ 1982`
    integer bound):* Kernel-checks the two-kernel real-calculus split
    `integral_sixteen_mul_nullBBPKernel_Icc` (`= 4*log((2 - y^2)/(y^2 - 2*y + 2))`) and
    `integral_bbpKernel_eq_half_nullBBPKernel_add_arctan`, anchor composition
    `bbpAnchor5_comp` (`N_r = 5^(2s)*N_(r-s) + N_s`), and actual-BBP (`A`) inherited +
    complementary finite-cutoff upper bounds `abs_bbpDecimatedCutoff_sub_integral_le` and
    `abs_bbpComplementaryCutoff_sub_pi_sub_integral_le` (paired with paper recombination
    and paper lower bound `2.79/5^(2r) < E_comp(r, s) < 4.54/5^(2r)`, suspending the
    5-model logarithmic valuation matrix and transcendence Lean work per the Priority 2
    gate); window-accurate orders `(34, 35)*5^(2r - 4)` (`bbpTwoOrder_window_bounds`),
    exact determinant valuation `v_5(Δ_r) = 1` (`not_five_dvd_twoOrderDet_div_five`,
    `Δ_r / 5 ∈ ℤ_(5)^×`), coefficient congruence
    `twoOrder_coeff_congruence_of_meas_congruence`, and conditional bounded-height
    uniqueness `twoOrder_eq_bbp_of_height_lt` (for `5`-integral `u, w` matching
    normalized `fiveAdicShadowMeas` of `A` mod `5^s` at both `k_-` and `k_+` with
    `2*H < 5^(s - 1)`, forcing `u = 1 ∧ w = 1` in `span{4C, A - 4C}`); and all-order
    `mod 5^(2r + 1)` normalized-measurement indistinguishability
    `growingTwist_shadowMeas_congruence` paired with `(-1/4, 1/4)` window collapse
    `growingTwist_window_not_mem_Ioo_quarter_threeQuarters` on
    `4C + 3^(-4*5^(2r-1))*(A - 4C)` plus `N ≥ 1` step-`0` sign separation
    `nullBBPAccelShadowRat_step_zero_neg`, paired with
    `/tmp/pi-m4-cycle7-rigidity-20261225/checker_v5.py` (SHA-256 `8cb3e1ed...`).
    Because `D_(N_r, k)^(A) ∣ 3^k * U_(N_r)` (`log U_N = 6N + o(N)`) and the bounded
    nonzero translation `X_k = R_(N_r, k)^(A) + 5*t_r/U_(N_r)` (`5 ≤ 5*t_r/U_(N_r) < 10`,
    `I5`/`D12`, strengthening `I1`) already preserves on paper every step `X_(k+1) - X_k`,
    all-order `mod 5^(2r + 1)` normalized congruence, exact `5`-exponent `2r + k`, and
    `D' ∣ 3^k * U_(N_r)` while violating `X_0 = S_(N_r)^(A)` + cross-anchor shifts and
    missing `[1/4, 3/4]` across `0 ≤ i < L_r`, **Cycle 8** tests whether initial-prefix
    pinning (`X_0 = S_(N_r)^(A)`) + cross-anchor shift coupling yield (a) a usable
    fractional-phase/Fourier estimate, (b) a CRT carry-freedom counterexample to a
    specified relaxation/projection, or (c) exact-reconstruction saturation (`I8`)
    (suspending Priority 3 ahead of Cycle 9's Strategy Review, Level 2.5 Basis-Point
    Audit & `(S1)` scout in [m4-non-bbp-candidate-bases.md](m4-non-bbp-candidate-bases.md),
    and Process Review).
  - *Cycle 8 (`CrossAnchorObstruction.lean`, `3,363` LOC, `14` `@[expose]` defs +
    `18` public theorems, zero `WeylDifferencing` modules in its `16`-module
    transitive project closure, `413` repo-wide `#print axioms` guards in
    `Test.lean`; kernel-checked and independently reviewed across three
    `gpt-6.3-astra` passes):* Kernel-checks **Outcome `(c)`**—(alongside paper order-`k_r`
    telescoping `X_(k_r) = R_(N_r, k_r)^(A)` under literal anchor-prefix pinning
    `X_0 = S_(N_r)^(A)` + steps `0 ≤ k < k_r`) Pascal shift-to-order tautology
    `seqAccelShadowRat_succ_sub_sixteen_mul`, step-`0` identity
    `seqAccelShadowRat_step_zero_eq`, `1D` homogeneous kernel equivalence
    `seqAccelShadowRat_steps_eq_iff_hom_shift`, global-initial-pinned BBP
    reconstruction `seqPrefix_eq_bbp_of_all_steps_and_init`, and fixed-degree
    `ℚ(m)` cofinal step-`0` uniqueness `ratFunc_eq_bbpCoeffRat_of_cofinal_step_zero`—together
    with `bbpAccelShadowRat_oddCofactor_dvd_commonLcm` (`no5(den(R_(N, k)^(A))) ∣ 3^k * U_N`),
    `bbpBlockFiveFiveLcm_dvd_commonLcm` (`B_L ∣ U_N` for `2*L ≤ N`), PNT-free partial-fraction
    block bounds `sixteen_pow_lt_two_mul_bbpBlockFiveFiveLcm` (`∀ L`) and
    `bbpBlockFiveFiveLcm_gt_window_scale` (`max(145, 8*L)*16^L < B_L` for `L ≥ 15`),
    and **Outcome `(b)` on the coherent single-series relaxation (`S'_0 = S_0^(A) = 47/15`,
    `S'_(n+1) = 16*S'_n + M(n + 1)`, `X_0 = S'_(N_r)` with `S'_(N_r) - S_(N_r)^(A) ≥
    5*16^(N_r - L_r) > 0`)**—one single global computable positive rational coefficient
    sequence `globalCrossAnchorCoeff` (with convergent sum `globalCrossAnchorReal`,
    `hasSum_globalCrossAnchorCoeff`) satisfying `M(0) = A(0) = 47/15`, `0 < M(m) < 14`,
    `N ≥ 1` step-`0` positivity, `M(L_r) ≥ A(L_r) + 5` (`∀ r ≥ 2`), exact BBP Pochhammer
    steps across `0 ≤ k < N_r - 2*L_r` (`globalCrossAnchor_pochhammer_steps_eq`, covering
    every `2*k ≤ N_r + 1` admissible for the shadow estimate), all-order `mod 5^(2r + 1)`
    measurement-difference congruences + identical `bbpPrimaryDir r`
    (`globalCrossAnchor_shadowMeas_congruence_and_primaryDir`), exact `5^(2r + k)*D'`
    denominator with `D' ∣ 3^k * U_(N_r)` (`globalCrossAnchor_den_decomposition5`),
    Fourier coherence `norm(A_h - 1) ≤ 7*abs(h)/(4350*L_r)`
    (`globalCrossAnchor_windowExpSum_sub_one_le`), and simultaneous `(1/16, 15/16)`
    avoidance across `0 ≤ i < L_r` at **every** `r ≥ 2` for both `R'_(N_r, k_r)`
    (`ratHexNearCollisionCount = L_r*(L_r - 1)/2`, `bbpPrimaryDir r` exceptional for
    `(1/4, 3/4)`, `globalCrossAnchor_shadow_window_avoidance_and_collisions`) and
    `globalCrossAnchorReal` (`globalCrossAnchorReal_window_not_mem_Ioo`; verified jointly
    across `r = 2, 3` with exact `Nat.xgcdAux` / `solvePrefixLcm` correspondence in
    `/tmp/pi-m4-cycle8-crossanchor-20261226/checker_v3.py`, SHA-256 `c09214c4...`).
    Suspends Priority 3 (`R_same = 2`) per its strategy gate (`51ba6c2`).
  - *Cycle 9 ([m4-non-bbp-candidate-bases.md §5](m4-non-bbp-candidate-bases.md#5-research-cycle-9-level-25-basis-point-audit-executed-s1-gate-1-probe-and-narrowed-s2--s3-queue-2026-12-26-utc),
    [retrospective-2026-12-26-m4-cycle9.md](retrospectives/retrospective-2026-12-26-m4-cycle9.md);
    zero Lean changes, independently accepted across 4 `gpt-6.3-astra` passes):* Completes the five-coordinate
    Level 2.5 Basis-Point Audit and Carbon-executed `(S1)` `Gate 0`–`Gate 1` probe
    (`/tmp/pi-m4-cycle9-s1-probe-20261226/s1_gate1_probe_v5.py`, SHA-256 `8e873207...`,
    parking standalone `(S1)` dispersion before `Gate 2`), freezes further BBP
    local-invariant relaxations at `R_same = 2` (retaining `ExceptionalDirectionLift.lean`
    as conditional consumer), refreshes the five-line Plain-English Frame Card,
    adopts Carbon's 7-point Pre-Review Evidence Reconciliation Pass against the
    `3.5` focused-recheck (`4.5` total-pass) Cycle 7–8 baseline (checked at Cycle 12)
    while retaining provisional `K = 2` (`~80% / ~20%`) and `3` / `9` cycle intervals,
    and selects Cycle 10's Core `Rung 2` target (`δ < τ_TM ≈ 0.0622701682` sharp
    irrational central-interval visits + quantified aligned carry-block test, distinct
    from `V`) alongside the `#2` Scout (`(S2)` + `(S1-D)` single-return
    period-denominator test).
  - *Cycle 10 (`ThueMorseThreshold.lean`, `1,785` LOC, `4` `@[expose]` defs + `17`
    public theorems + `9` private defs + `56` private lemmas, `0` unreachable private
    declarations under directed call-graph audit, zero `WeylDifferencing` or `Stoneham` modules in its `19`-module
    transitive project closure, `430` repo-wide `#print axioms` guards in
    `Test.lean`, independently accepted;
    [m4-thuemorse-threshold.md](m4-thuemorse-threshold.md),
    [m4-non-bbp-candidate-bases.md §6](m4-non-bbp-candidate-bases.md#6-research-cycle-10-s2--s1-d-single-return-gate-1-refutation-and-cycle-11-s3-subshift-scout-queue-2026-12-26-utc)):*
    Kernel-checks binary popcount parity `thueMorseBit` (`t_0 = 0`, `t_n ≤ 1`,
    `t_(2n) = t_n`, `t_(2n+1) = 1 - t_n`) and `thueMorseHexConst`
    (`hasSum_thueMorseHexTerm`), rational and 10-d.p. decimal brackets
    `1/17 < 255/4096 < 16/257 < thueMorseHexConst < 271/4352 < 1/16` and
    `6227016815 / 10^11 < thueMorseHexConst < 6227016825 / 10^11`, sharpness among
    irrationals (`irrational_thueMorseHexConst`, `thueMorseHexConst_orbit_not_mem_Ioo`),
    the sharp universal irrational threshold `irrational_cofinal_fract_mem_Ioo_thueMorse`
    (`∀ β, Irrational β → ∀ δ < thueMorseHexConst, ∀ N, ∃ n ≥ N, Int.fract (16^n * β) ∈ Ioo δ (1 - δ)`)
    with unconditional BBP transfers `bbpMultiShiftPrefix_cofinal_mem_Ioo_thueMorse`,
    `pi_orbit_cofinal_mem_Ioo_thueMorse`, and `bbpRecurrence_cofinal_mem_Ioo_thueMorse`
    (`Traction-Ladder Rung 2`, explicitly distinct from `V`; `R_same = 2` preserved
    on BBP direct-`V` phase selection), and `realCircleNorm`
    (`realCircleNorm_ratCast`) with the quantified critical carry-block bound
    `irrational_critical_avoidance_aligned_carry_le` (for `Irrational x`) and
    contrapositives `irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_all_classes_carry_gt`
    (for `Irrational x`) and `pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_all_classes_bbpPrefix_gt`.
    Frozen checker `/tmp/pi-m4-cycle10-probes-20261226/cycle10_probe_v4.py` (`27,705`
    bytes, SHA-256 `eb4587b8...`, receipt `4,068` bytes, SHA-256 `22fc8c28...`)
    certifies finite `π` carry-block violations in every residue class across
    `k ∈ {1, 2, 3, 4}` (`[118, 119]/130` on `0..259`, `[65, 65, 64, 65]/65` on
    `0..259`, `32/32` on `0..255`, `16/16` on `0..255`) vs. `0` in the aligned
    classes of `τ_TM` (`r = 0`) and `16 τ_TM` (`r = 2^k - 1`), `< 10^{-5}` integer
    proximity on `[78, 92]` and `0/14` carry violations on `[78, 91]` vs. `[57, 67]`
    finite parity violations across `[0, 159]` on `globalCrossAnchorReal` (literal
    `Nat.xgcdAux` replica verified on equal-input `(2, 2)` and all `16` `r = 2`
    entries against Lean `#eval`), `[108, 109]` (`k = 1`) and `[57, 62, 60, 61]`
    (`k = 2`) finite rational BBP-prefix hits `≥ 1/16^ℓ + 1/100` on `13 ≤ s ≤ 259`,
    and refutes two-denominator `(S2) + (S1-D)` single-return solvability across
    `1 ≤ n ≤ 23, 1 ≤ t ≤ T_max(n, 1/2)` (`25` approximants with `W_n ≠ 0` on
    `1 ≤ n ≤ 24`; `0 / 1,480` triples for `p ∈ {3, 5}` via `g_1 = gcd(14, 3630) = 2`
    for `t ≥ 1` and `5 ∣ g_n` for `2 ≤ n ≤ 23` + `16 ≡ 1 mod 5` for `t ≥ 0`; `0`
    solvable for `p ∈ {31, 241, 271}` on `4 ≤ n ≤ 23`; finite homogeneous step
    `|W̃_23|/g_23 ∈ (10^26, 10^27)` diagnostic vs. `IMP-2` exact minima satisfying
    `min_err ≥ (p - 1) τ_TM > (p - 1)(16/257)`, reported with certified outward
    6-d.p. decimal enclosures), parking two-denominator `(S2) + (S1-D)` at `Gate 1`
    on the decisive modular `gcd` trigger and queueing Cycle 11's balanced-pair /
    `Ω_TM` subshift Core + `(S3)` `Ω_TM` subshift-alignment (`S_k^min < 2^k` vs.
    excess `sup_k (S_k^min - 2^k)`) `#2` Scout (`3821a88`).
  - *Cycle 11 (`ThueMorseSubshift.lean`, `2,657` LOC, `3` `@[expose]` defs + `18`
    public theorems + `8` private defs + `61` private lemmas = `90` declarations,
    `0` unreachable private declarations under directed call-graph audit, zero
    `WeylDifferencing` or `Stoneham` modules in its `20`-module transitive project
    closure, `448` repo-wide `#print axioms` guards in `Test.lean`, independently
    accepted across `01a2b1c5`, `01a2b1de`, `01a2b1ed`, and `01a2b1f8`;
    [m4-thuemorse-subshift.md](m4-thuemorse-subshift.md),
    [m4-non-bbp-candidate-bases.md §7](m4-non-bbp-candidate-bases.md#7-research-cycle-11-s3-thuemorse-subshift-closure-canonical-minimal-offset-decomposition-and-gate-1-parking-2026-12-26-utc)):*
    Kernel-checks `isInTMSubshift`, `tmHexVal`, and `lacunaryHexZeroFConst`;
    `Ω_TM` shift/complement closure, irrationality `irrational_tmHexVal_of_isInTMSubshift`,
    critical avoidance `tmHexVal_orbit_not_mem_Ioo`, and injectivity
    `tmHexVal_injOn_tmSubshift`; under `Irrational x` and eventual critical
    avoidance, aligned opposite-half `{0, F}` pairs, `≤ 2` run bound across every
    `3` consecutive steps, and exact `L / L` occupancy
    (`irrational_critical_avoidance_pair_alternation_and_occupancy`), **necessary**
    forward `Ω_TM` `ω`-limit consequences (eventual `< 1/16` factor membership &
    cofinal clustering at every `tmHexVal w`, `irrational_critical_avoidance_omega_limit_tmSubshift`),
    vs. lacunary separation `lacunaryHexZeroFConst_avoid_one_sixteenth_and_visit_thueMorse`;
    sharp one-sided asymmetric thresholds `irrational_cofinal_fract_mem_Ioo_left_thueMorse`,
    `irrational_cofinal_fract_mem_Ioo_right_thueMorse` (proved cleanly via `Ω_TM`
    interior clustering `I1`), and
    `pi_orbit_and_bbpRecurrence_cofinal_asymmetric_thueMorse`; and exact depth-`1`
    identity `bbpPartialSumRat_succ_add_self` (`= 17*S_s^(A) + A(s + 1)`),
    supercritical `τ' < 271 / 4352` dichotomy
    `irrational_avoid_supercritical_seventeen_norm_dichotomy` + parity split
    `irrational_critical_avoidance_parity_norm_split`, zero-`ε` two-parity
    supercritical BBP criterion `bbp_supercritical_mem_Ioo_of_two_parity_ge_15_div_256`,
    and **parity-free** zero-`ε` supercritical BBP criterion
    `bbp_supercritical_mem_Ioo_of_parity_free_gap_or_upper_wall` (audited at
    supercritical `δ_* = 622701683 / 10^10 > thueMorseHexConst`). Frozen exact
    checker `/tmp/pi-m4-cycle11-probes-20261226/cycle11_probe_v2.py` (`21,377`
    bytes, SHA-256 `4bb552c0...`, receipt `receipt_v2.txt` `1,357` bytes, SHA-256
    `c2a88d5f...`) certifies `111 / 123` even & `115 / 124` odd `≥ 15 / 256` hits,
    `0 / 247` forbidden-gap `[15 / 256, 1 / 16]` hits, and **`222 / 247` (`89.9%`)**
    parity-free upper-wall `≥ 271 / 4096` hits on `13 ≤ s ≤ 259` (with exact
    `12`-step lookahead agreement and strict boundary separation against
    `realCircleNorm (17 * 16^s * Real.pi)`, `v_{17}` record-high running maxima
    `[(1, 1), (35, 2)]` and `17` consecutive-step increases on `1 ≤ s ≤ 259`) vs.
    `0` gap/upper-wall hits on `τ_TM`, `16 τ_TM`, `(01)^3 t`, and `u_*(2)`, checks
    finite-prefix `[S_1^min, ..., S_6^min]` across `u_*(1)`, `u_*(2)`, run-bounded
    `u_*(1, 2, 2, ...)` (avoiding `000`/`111` while containing `(01)^3` at `1..6`),
    `u_*(k + 2)` (`[K · 2^K]`), and `(01)^3 t`, and parks the tested standalone
    `(S3)` automaticity / `𝓜_2` / stammering / unrestricted-`μ(π)` /
    `S_k^min`-rigidity exclusions at `Gate 1` ahead of the scheduled **Cycle 12
    Strategy Review & Level `2.5` Basis-Point Audit** (`R_same = 2` preserved on
    BBP direct-`V` phase selection; `b545b69`).
  - *Cycle 12 ([m4-non-bbp-candidate-bases.md §8](m4-non-bbp-candidate-bases.md#8-research-cycle-12-level-25-basis-point-audit-denominator-preserving-bbp-steering-obstructions-and-c_256-restricted-digit-scout-contract-2026-12-26-utc),
    [retrospective-2026-12-26-m4-cycle12.md](retrospectives/retrospective-2026-12-26-m4-cycle12.md);
    `0` Lean files modified):* Completes the fourth Strategy Review, second
    five-coordinate Level `2.5` Basis-Point Audit, frozen exact-arithmetic audit
    probe `/tmp/pi-m4-cycle12-audit-probe-20261226/cycle12_audit_probe_v3.py`
    (`29,266` bytes, SHA-256 `0d8e5d3d...`, receipt `receipt_v3.txt` `800` bytes,
    SHA-256 `4f6e1af7...`, `0` floats, fail-closed on `python3 -W error` and
    `python3 -W error -O`), Plain-English Frame Card update, and completed
    3-cycle (`Cycles 10–12`) Pre-Review Evidence Reconciliation & `K = 2`
    portfolio evaluation (independently accepted across `01a2b235`, `01a2b245`,
    `01a2b24d`, and `01a2b253`): (1) proves on `(S2) + (S1)` (for at least two distinct
    fractions) that `u(ker_ℤ(q)) = (G/g) ℤ` (`g = gcd_j q_j > 0`,
    `G = gcd_(i<j) |q_i u_j - q_j u_i| > 0`), `L_e(v) ≥ |u · v| ≥ G/g ≥ 1`
    **for every `v ∈ ker_ℤ(q)` with `u · v ≠ 0`** (while `K_0 = ker_ℤ(q) ∩ ker_ℤ(u)`
    has rank `m - 2 ≥ 1` for `m ≥ 3` and admits `q = (4,5,9), u = (3,4,7), v = (1,1,-1) ∈ K_0`
    with `L_e(v) = 2(π - 3) < 1`), and `L_e(c) ≥ ‖M θ‖` for all `q · c = M`
    (`300` pair checks, `30` `m = 3` joint-kernel checks, `316` inhomogeneous
    checks across `(S1-B)` `1..20`, `(S1-C)` `1..18`, `(S1-D)` `1..24` where
    `5 ∣ q_n` on `2 ≤ n ≤ 24` and `p = 11` gives `22` solvable `(m, start, t)`
    window–exponent instances across `t ∈ {4, 8, 12}`); (2) proves `Odd(den(A(n)))`
    for all `n ≥ 0` and verifies both the `K = 1` `15 × CancellingDipole` replica
    (`11,792` forcing entries `0..11,791`, `0 / 128` gap/wall hits on `11,663..11,790`)
    and Astra `01a2b213`'s smooth `ℤ[1/3]` prime-valuation-preserving perturbation
    `M_3` (`K = 2, L = 16`, exact `strip3(den)` match across `0 ≤ s ≤ 879`
    reaching `8,610` non-`3` milli-bits/step, `0 / 128` gap/wall hits across
    `750 ≤ s ≤ 877`, paired on paper with `(4s+7, 8s+5]` `1 mod 4` prime survival
    giving `liminf s^(-1) log den ≥ 2` via PNT in APs mod `4` and the all-order
    Hausdorff finite-prime-support collapse theorem at `k = |S|*D + 1`, `D ∈ ℕ`);
    (3) retains `< 5`-min Pre-Review Evidence Reconciliation
    (observed `4.0` mean passes / `3.0` mean focused rechecks across Cycles 10–12
    with `r_12 = 3` vs. `4.5 / 3.5` across Cycles 7–8 without claiming causation,
    `2.90` min mean initial checklist with `12` catches, and `~3.5` min
    cumulative Cycle 12 delta-recheck time) with bounded-cost (`< 2`-min/recheck)
    delta-recheck literal-signature/receipt/attribution verification, and retains `K = 2`
    (`~80% / ~20%`, both Cycle 13 tracks starting at `Gate 0`–`Gate 1` with `0`
    unscreened Lean spend and recorded Core vs. Scout wall-clock minutes):
    **Cycle 13 Core** — test whether all-order Hausdorff complete monotonicity or
    global fixed-degree `A(n) ∈ ℚ(n)` yields a quantitative phase inequality on
    `D_s` beyond uniqueness (or whether an irrational-sum `X ∉ ℚ` all-order
    completely monotone moving-odd-denominator series avoids `(τ_TM, 1 - τ_TM)`,
    `I2`); **Cycle 13 `#2` Scout** — build a terminating exact branch-and-bound
    interval-tree solver for `d_(C_256)(Q)` (`I4`) on the aligned base-`256`
    `{15, 240}` Cantor set (`dim_H = 1/8`, sublinear exceptional-denominator Farey
    count `O(T^((9 - 7*σ)/8))` for `1/7 < σ ≤ 1`) and test `d_(C_256)(Q_n) / |e_n|`
    across `(S1-B/C/D)` and `π/4` convergents against avoiding controls (including
    delayed dipole `12/1`, `I1`).
  - *Cycle 13 ([m4-non-bbp-candidate-bases.md §9](m4-non-bbp-candidate-bases.md#9-research-cycle-13-all-order-hausdorff-dichotomy-pade-scale-barrier-and-terminating-c_256-cantor-proximity-solver-2026-12-26-utc);
    `0` Lean files modified; timed research wall-clock split `32.04` min Core
    [`77.1%`] vs. `9.54` min `#2` Scout [`22.9%`]):* Executes the pre-committed
    `Gate 0`–`Gate 1` `K = 2` portfolio on paper (`0` new Lean declarations,
    `D10`) and freezes finite exact-arithmetic verification in
    `/tmp/pi-m4-cycle13-probes-20261226/cycle13_probe_v5.py` (`46,732` bytes,
    SHA-256 `3afcac6a...`, receipt `receipt_v5.txt` `2,576` bytes, SHA-256
    `33469c19...`, `0` floats, byte-identical under `-W error` and `-W error -O`;
    superseding `v1` `6cca5774...`, `v2` `58d9110d...`, `v3` `ef759c9e...`, and
    `v4` `66d7acb1...`):
    (1) **Core (`~80%`):** in the unrestricted (no polynomial denominator bound)
    regime (`Q2`), constructs the shifted-Jacobi Rodrigues series
    `M_CM(n) = A(n) + ∑_{k=1}^n c_k C(n, k) / ∏_{j=0}^{k+2}(8n + 8j + 1)`
    (`c_k ∈ ℤ[1/3], |c_k| ≤ 7/6`, Cauchy–Schwarz ratio `I_1/I_2 ∈ (108, 109) ⟹
    γ_k/γ_{k+1} < 872(k+3)`), achieving all-order strict Hausdorff complete
    monotonicity (`W_{M_CM}(t) ≥ (55/3584) t^(-7/8)(1 - t)^2 > 0`), `M_CM(0) = 47/15`,
    `15/(64 n^2) + O(n^(-3))` decay, strictly odd denominators (`11,792`-bit
    coeff den at `n = 880`, `16,545`-bit / `18,822` milli-bits/step mixed-prefix
    den at `s = 879`), and irrational critical-avoiding sum
    `X = (⌊16^8 π⌋ + τ_TM)/16^8 ∉ ℚ` (`0 / 128` gap/wall hits on `750 ≤ s ≤ 877`,
    exact prefix `0..880` certified with zero series truncation at asserted
    separate `16^(-4600)` widths `pi: 4602, tau: 1, gamma_max: 1` using `64`
    binary guard bits, `D9`, `D12`); proves **on
    paper only** (Astra `01a2b272`, audited by Carbon; `D10`, `Q1`) that under
    **polynomially bounded denominators `den(M(n)) ≤ C(n + 1)^D`** (no
    finite-prime-support assumption) every rational signed Hausdorff moment
    sequence agrees on `n ≥ 1` with a single `U(n)/V(n) ∈ ℚ(n)` (`deg V ≤ D`,
    Lerch transcendent representation when `deg U < deg V`, `I4`); and proves on
    paper + checks on finite instances that both BBP accelerated shadows
    `R_{N, ⌊N/2⌋}^(A)` (`Q_{N, ⌊N/2⌋}|16^N π - R_{N, ⌊N/2⌋}^(A)| ≥
    exp((1 + (1/2) log(32/135) + o(1)) N) → ∞` via unique prime survival on
    `2N + 1 < p ≤ 4N + 1, p ≡ 1 (mod 4)` and `[1/3, 2/3]` integral lower bound
    `> (1/82944)(32/135)^⌊N/2⌋`; `37` prime checks, matching floored lower/upper
    certified integer bit-lengths `33 → 324` bits across `9/9` indices `N = 4..36`,
    `D1`, `D2`, `D11`, `D19`) and diagonal `[m-1/m]` Padé forms (`H_m 16^m |Q_m(1/16)π - R_m(1/16)|
    > H_m / (1024 * 256^m) ≥ exp((6 - log 256 + o(1)) m) → ∞`; `103` prime checks,
    `12 / 12` assertions `D_m > H_m`, `D_m|Q_m(1/16)π - R_m(1/16)| > 1`, and
    matching floored lower/upper certified integer bit-lengths across `1 ≤ m ≤ 12`
    reaching `1,257` bits at `m = 12`, `D5`, `D6`, `D19`) diverge
    exponentially at `z = 1/16`; (2) **`#2` Scout (`~20%`):** builds and validates
    `solve_d_c256(Q)` (`501 / 501` brute-force match on odd `1 ≤ Q ≤ 1001`,
    `151 / 151` independent depth-`3` hull oracle match on odd `1 ≤ Q ≤ 301` `I2`,
    post-transition cycle check catching `16/257` at `max_cycle_steps = 2` `I3`,
    unique zeros `{17, 257}`, Fermat zero `65537`, `d(51) = 211/256`,
    `d(255) = 31/256`, and separate end-to-end vs. unit `INCONCLUSIVE` checks `I2`),
    observing finite lower-ratio separation on `CF (π/4)` (`87` bits across `62`
    convergents up to `96`-bit `Q_n`) and `(S1-D)` (`21` bits at row `12` and
    `19` bits at `113`-bit row `14` across `14` exact rows, `10` rows `15..24` at
    `124..200` bits `INCONCLUSIVE` at `max_nodes = 16384`; evaluated `(S1-B)`
    rows `6..20` and `(S1-C)` rows `13..18`—including asserted unclosed rows
    `[16, 17, 18]` `D13`—certified at `d_hi / |e_n|_lo < 1`, `D7`, `D8`) against
    the `max(4 * 16^(M_1), 128) = max(2^(4 M_1 + 2), 128)` ceilings across all 5
    avoiding controls (`D3`, `D14`, `Q3`: `CTRL-1` `IMP-2` `M_1 = 0`, ceiling
    `128`, max `7` bits, `5` certified exact zeros; `CTRL-2` `{16 τ_TM}/4`
    `M_1 = 1`, ceiling `128`, max `6` bits, `7` certified exact zeros; `CTRL-3`
    delayed `K = 1` dipole `12/1` `M_1 = 11663`, ceiling `2^46654`, `46,654` bits;
    `CTRL-4a` `L = 8` delayed target `M_1 = 8`, ceiling `2^34`, `26` post-delay
    rows `33..95` bits all in `30..34` bits; `CTRL-4b` `L = 16` Cycle 12
    `M_3 / 4` target `M_1 = 16`, ceiling `2^66`, max `66` bits, `11` post-delay
    rows `≥ 65` bits all `≤ 66` bits), while proving on paper (+ finite probe
    instances, `D10`) fixed-`S`-smooth exact-zero finiteness (`p^2 ∣ Q ∧
    ord_Q(256) > ord_{Q/p}(256) ⟹ d_{C_256}(Q) > 0`, `77` checks, vs. period-`25`
    `v_5(Q) = 1` zero; beyond the trivial `1 / (17 * 256^ord_Q(256))` finite-state
    floor, useful power-law fixed-`S`-smooth lower bounds `≫_S Q^(-κ)` beating the
    approximation error remain open, `D4`, `I6`) and the adversarial `lcm`-cofactor
    construction `Q = H_m L` (`d_{C_256}(Q) ≤ 1/R < Q^(-4/5)` verified at
    `m = 17, r = 19`), queuing Cycle 14's multi-shift / rational-moment carry-block
    Core test and explicit `π/4` period-integral `#2` Scout `Gate 2` test
    requiring **along the same `Q_n → ∞` subsequence** (`I8`) **both** an
    independently established error exponent `σ > κ` (`I7`, whether on `(S1-D)`
    or a higher-`σ` Hata/Rhin–Viola family) **and** primitive (`gcd(P, Q_n) = 1`,
    `I1`) base-`256` carry exclusion (whereas prime-square order lifting alone
    gives only qualitative positivity and would need a separate quantitative
    power-law estimate before advancing, `I8`; `0` Scout solver Lean spend `I5`;
    `R_same = 2` preserved on BBP direct-`V` phase selection; `5bd5eb9`).
  - *Cycle 14 ([m4-non-bbp-candidate-bases.md §10](m4-non-bbp-candidate-bases.md#10-research-cycle-14-8-channel-hermite-pade-interpolation-quasipolynomial-carry-complexity-bound-s1-d-rigorous-exponent-and-dyadic-window-gate-2-obstruction-2026-12-26-utc);
    `0` Lean files modified; timed research wall-clock split `33.64` min Core
    [`73.1%`] vs. `12.40` min `#2` Scout [`26.9%`] across `46.04` min):* Executes
    the pre-committed `Gate 0`–`Gate 2` `K = 2` portfolio on paper (`0` new Lean
    declarations) and freezes finite exact-arithmetic verification in
    `/tmp/pi-m4-cycle14-probes-20261226/cycle14_probe_v5.py` (`45,835` bytes,
    SHA-256 `bacb9895...`, receipt `receipt_v5.txt` `1,923` bytes, SHA-256
    `2efe3a9d...`, `0` floats, byte-identical under `-W error` and `-W error -O`;
    superseding `v1` `8195f2e6...`, `v2` `b59f682d...`, `v3` `ede4dd0a...`, and
    `v4` `7f05622c...`):
    (1) **Core (`~80%`):** computes the exact $7 \times 8$ partial-fraction period
    matrix of $I_r = \Phi_{r+1}(1/16)$ ($0 \le r \le 7$), verifying rank `6` of
    the `6` non-`π` rows, exact dimension `2` of the formal pure-`π` subspace
    `span{K_A, K_B}` modulo `16 - x^8`, and `2 K_A + 2 K_B = (16 - x^8)/(x^2 - 2x + 2)`;
    certifies finite growth of `|Q_red π - P_red| > 1` with matching floored
    lower/upper integer bit-lengths (`D11`) across off-diagonal `[L/m]` Padé
    (`9/9`, `167 → 849` bits), 2-channel Type I on `(F_A, F_B)` (`m = 1..6`,
    `82 → 1,238` bits), and closed-form 4-channel Type II Simultaneous Padé
    `Q_d(z)` (`d = 1..7`, paper `log H_{4d} = O(d)` via `H_{4d} ∣ D_d / odd(d!)^4 <
    2^(29d)` plus `d = 84, j = 29, p = 73` `lcm` counterexample `D4`, self-contained
    `t = x^8` polynomial Descartes interior root bound `(15/16)^(4d) < Q_d(1/16) < 1`
    on `0 ≤ h < d` `D3`/`I8`, `38` verified eligible `(d, p)` degree–prime pairs
    covering `18` distinct primes through `d = 7` `D14`/`D19`, `26 → 206` bits), while proving
    on paper (+ `2/2` checks at `m = 1, 2` recovering `355/113`) Astra `01a2b2d7`
    §1.2's period-preserving 8-channel Type I interpolation `P(x) = a E(x) +
    (1 - x^8/16) T(x)` embedding any rational `u/q` into order `O(z^(9m - 1))`;
    proves on paper for rational `X ∈ ℚ` that `K(X) ⟺ X ∈ ℤ[1/2]` whereas
    rational eventual critical avoiders have periodic `{0, F}` tail a cyclic
    shift of `μ^s(0)^∞` (`D15`, `I1`/`Q1`, `510` period-`1..8` templates checked `D10`),
    verifies `M_dyad` (exact Hausdorff measure `(187/153) δ_0 +
    (1/64) t^(-7/8)(1-t)(16-t) dt` checked on `0..89` `D2`, exact telescoping
    sum `3 ∈ ℤ` `D10`) vs. `M_nondyad` (exact telescoping sum `2402/765`, all-shift
    `ord_765(16) = 6` exclusion at `k = 2..4` `D10`) alongside the `2`-adic
    `1 + 2^j → 1` proof excluding **all** odd-denominator rational telescoping
    series `M(n) = F(n) - F(n+1)/16` satisfying `0 < M(n) ≤ M(0) = 47/15` (`D5`),
    and proves on paper (+ `144` `τ_TM` & `2,304` exhaustive `ℓ = 2` subblock
    checks across `U + V ∈ {0, 254, 255, 256, 510}` `I2`/`D13` & `1,098` dyadic-shell
    `c_0 + ∑ d_k ≤ 2m + 1` checks `D9`/`I7`) the
    **unconditional quasipolynomial recurrent-word complexity bound
    `p_rec(2^K; X) ≤ 2^K * 16^(K + 1) * 3^(K(K + 1))`** (`p_rec(N; X) ≤
    exp((log 3 + o(1))(log_2 N)^2)`) for **every** irrational `X` satisfying
    `K(X)` (contrasted with the `< 8N` linear bound under actual critical
    avoidance `A(X)`, `I4`, `I5`); (2) **`#2` Scout (`~20%`):** proves on paper
    for `(S1-D)` that `lim n^(-1) log |A_n| = a ≈ 4.55634`, `limsup |Im J_n|^(1/n)
    = e^(-b)` (`b = (1/2)(a + log(729/512)) ≈ 2.45485`, via acute-angle
    corner-saddle `D = √π/((1+w)λ) ≠ 0` and `𝔽_7`-irreducibility Galois `β ∉ ℝ`,
    `D6`/`D12`), `Odd(den(B_n))`
    for all `n ≥ 1` (`65/65` checked), and `2^⌊n/2⌋ Ω_n ∣ gcd(|L_n A_n|, |L_n B_n|)`
    (`ω = 2 log 2 - (3/2) log 3 + π/(2√3) ≈ 0.64528`, `297` Frobenius prime-gap
    checks, `c = 3 - ω - (1/2) log 2 ≈ 2.00815`), yielding **unconditionally for
    all `n`** that `Q_n^σ |e_n| → 0` for all `0 < σ < σ_* := (b - c)/(a + c) ≈
    0.068047` (`D1`, e.g. `σ = 1/15`), proves `v_2(A_{2^j}) = 2^(j-1) + 2`
    (`j ≥ 3`) and `v_2(A_{2^j + 1}) = 2^(j-1) + 4` (`j ≥ 4`, `7` controlled
    `v_2(A_n)` checks + `6` reduced-denominator `v_2(q_n)` checks on
    `16, 17, 32, 33, 64, 65`, `I10`) and combines `v_2(q_n) = O(log n)` with consecutive-pair favorable
    selection `n_j ∈ {2^j, 2^j + 1}` to prove `Q_{n_j} ≥ exp(((b - c)/2 + o(1)) n_j)
    → ∞` and reduce `σ_{n_j}` to extra odd-gcd gain `δ_{n_j}` (`D7`), certifies
    `Q_n |e_n|^15 < 1` across all `10` milestones and finite `σ_n < 1/7` at
    `n ∈ {25, 30, 33, 50, 64, 65}` and `σ_n < 1/8` at `n ∈ {50, 64, 65}`
    (invalidating extrapolation of Cycle 13's `n ≤ 14` sample above `1/7` while
    preserving asymptotic `δ_n = o(1)` and permanent `σ_n < 1/8` as open, `D11`,
    `Q2`), and validates `exact_min_prim_carry(Q, k)` (`28/28` independent
    primitive-scan checks + independently scanned `Q = 1001, k = 4` exact minimum
    `447406503` & capped `"ENCLOSED"` test `I3`/`I9`, `13/14` `(S1-D)` rows
    `1..14` with unique failing row `[(2, 1815, 2, 368)]` `D10`) alongside Astra
    `01a2b2d7` §4.2's dyadic-window counterexample `x_h = 1/17 + 225/256^h`
    defeating divisor-only `Gate 2` carry bounds in `[T, 2T]` up to `M ≤ c_κ T^(1 - κ)`
    (`97`-bit witnesses verified across `κ ∈ {1/5, 3/20, 1/8}` for `M = 14,549,535`,
    `D8`), advancing next to the scheduled **Cycle 15 Strategy Review & third
    five-coordinate Level `2.5` Basis-Point Audit** (following the user-directed
    pre-Cycle-15 pause for research-infrastructure upgrades).
- **Deferred backlog / to-do (2026-12-25):** Write up the pre-compiled multi-gate
  barrier filter + Basis-Point Audit methodology and accompanying Lean wrapper
  into a rigorous paper (developed in-repo, frozen into a separate companion
  artifact repo at submission); see the interim reader-facing technical briefing
  [multi-gate-filter-briefing.md](multi-gate-filter-briefing.md) and
  [Deferred publication and companion artifact plan](standalone-paper-draft.md#deferred-publication-and-companion-artifact-plan).

## Research process transition — 2026-12-24

Use the [operating summary](meta-proof-plan.md#operating-summary) and
[current priorities](proof-plan.md#current-m4-priorities). At adoption the new
count starts with zero completed cycles. On resumption check the latest
[log](research-log.md) for subsequent cycles and pending reviews. The first
scheduled strategy and process reviews fall at cycles 3 and 9 respectively.
Earlier entries below are dated evidence. Do not rerun M4-P1 or reset any
allowance. This process change leaves V open and grants no research budget.

## M4-P1 status and post-trial restart pointer — 2026-12-23

**M4 and V remain open (0% of a proof of `PiHexadecimalDisjunctivity`).**
Steps 1–4 remain 100% complete and kernel-checked in Lean (`Test.lean` passes),
while Step 5 (`V`) still has no viable unconditional proof path.

All three cycles of the [M4-P1](proof-workflow.md#m4-process-experiment-m4-p1)
process trial are complete and evaluated ([Cycle 1](research-log.md#2026-12-22--m4-p1-cycle-1),
`4423888`; [Cycle 2](research-log.md#2026-12-22--m4-p1-cycle-2), `bbd3451`;
[Cycle 3](research-log.md#2026-12-22--m4-p1-cycle-3);
[evaluation](research-log.md#2026-12-22--m4-p1-three-cycle-process-evaluation) —
**retained provisionally**). Owning mathematical records:
- **Suspended shadow route (Cycles 1–2):**
  [m4-shared-residuals.md](m4-shared-residuals.md#across-scale-17-adic-coherence-rational-shadows-rational-units-and-all-scales-equidistribution-failure)
  and
  [exact 17-adic $K_\infty$ identity](m4-shared-residuals.md#exact-17-adic-identity-for-k_infty-and-fixed-lift-rarity-on-first-pole-anchors).
- **Closed standalone non-shadow & rational-proximity routes (Cycles 3–4):**
  [m4-non-shadow-obstructions.md](m4-non-shadow-obstructions.md)
  (Cycle 3: Diophantine/transcendence/complexity bounds on $K_w \subset X_w$,
  multi-base Furstenberg–Shmerkin–Wu, nonlinear pushforwards, Gaussian norm-5 /
  Eisenstein norm-13 BBP formulas, exact-forcing altered-seed countermodel
  $y_n^{(\alpha)}$, and Stoneham plateau-to-period collision; Cycle 4 §6:
  BBP denominator-to-base phase transition $\rho_{\mathrm{BBP}} = \lambda/\log|b|$
  with super-critical $2$-adic saturation for $\pi$ and rational-seed
  sub-critical avoiding countermodel for $\log(16/15)$, expected-count
  rational-approximation Cantor-proximity no-go theorem $\mu(\pi) \le 7.1032 \ll 42.96$,
  and dark-horse domain audit).
- **Completed Priority 1 — Multi-prime BBP dynamics & smooth-BBP normality (Cycle 5):**
  [m4-multiprime-bbp-dynamics.md](m4-multiprime-bbp-dynamics.md)
  (Track 1A: exact Fermat-collapse recurrence splitting
  $S_{>4n+3}(n) \equiv 16^n \alpha_{\mathrm{top}} + O(1/n) \pmod 1$,
  backward-control anti-phase-locking obstruction `|C(-1,-1)|=1.0000` refuting
  single-shell isolation, and additive real-part QR Gauss-sum bias; Track 1B:
  refutation of odd-prime backward zero identities; Track 1C: elementary
  **Theorems A & B** proving unconditional $b$-normality for all finite Stoneham
  sums $\sum_{r=1}^s \alpha_{b, c_r}$ with pairwise multiplicatively independent
  $c_r$ and all $S$-smooth BBP constants $\theta_{\mathrm{smooth}}(b; S)$, plus
  the exact 5-regime squarefree/$L=O(1)$ cliff blocking transfer to $\pi$).
- **Completed Priority 2 — $G$-function/period vs. $2$-Mahler separation (Cycle 6):**
  [m4-mahler-separation.md](m4-mahler-separation.md) (`13742de`;
  Track 2A: exact $2$-adic five-logarithm closed form and transcendence for
  $H(16) \in \mathbb{Z}_2^\times$, geometric identity $H_\infty(1/16) = -16 B(-1) = 0$,
  countermodel collapse at $z=16$ and $z \to 1^-$ via $K_{\mathrm{TM}}, K_g, K_{\mathrm{osc}}$,
  and operator non-commutation barrier $\theta \circ \sigma_2 = 2\,\sigma_2 \circ \theta$
  plus $\sigma(H) = e^6 \gg 16$; Track 2B: 0 carry discrepancies over $n < 594$,
  generic Hankel/Padé growth vs. $2$-automatic collapse, $\mathbb{F}_p$-certified
  non-$2$-Mahlerity through $r = 10$ at $M = 600$, and $2$-kernel size
  $|\mathrm{ker}_2(b)| \ge 254$ on $\pi$'s $0$-indexed fractional binary bits:
  $\ge 254$ LSB-first states, $\ge 8$ MSB-first states).
- **Completed Priority 3 — Rational-orbit non-autonomous rigidity (Cycle 7):**
  [m4-rational-orbit-rigidity.md](m4-rational-orbit-rigidity.md) (`c7c40f8`;
  Track 3A: knockout positive odd-denominator cancelling-dipole countermodel
  **Theorem 1.1** achieving $y_0 = 0$, strictly positive $K$-monotonicity for
  arbitrary $K \ge 1$, exact BBP decay $\frac{15}{64 n^2} + O(n^{-3})$, odd
  polynomial denominators $\operatorname{den}(c_n) = O(n^{2K+8})$ and
  $\operatorname{den}(y_n) = O(n^{2K+6})$ [$O(n^6)/O(n^5)$ buffered],
  transcendental $\theta \in 3 + K_{16,\{3,4\}}$ with $\mu(\theta) = 2$,
  optional $v_2(c_n - f_n) \to \infty$, and permanent avoidance
  $y_{n+1} \in [\frac{112}{585}, \frac{4}{15})$; Track 3B: literature closure
  of 1995–2026 non-autonomous/quenched rigidity and Wave-2 roadmap).
- **Completed Wave-2 Priority 1 — Collapse of Walls A & B onto Wall C (Cycle 8):**
  [m4-global-rigidity-collapse.md](m4-global-rigidity-collapse.md) (`d07ccf8`;
  Track 8A / Wall B: sharp phase transition — broken for all finite
  $C^r(\mathbb{Z}_2)$ down to $O(n^4)$ odd $3$-power denominators & super-poly
  $C^\infty(\mathbb{Z}_2)$ by exact $2$-adic isometries with $B(-1)=0$ and
  $\mu(\theta)=2$, collapsed onto Wall C at $C^{12 D + 3}(\mathbb{Z}_2)$ /
  $C^\infty(\mathbb{Z}_2)$ via piecewise rationality and at Tate-analytic
  $R=1, h=o(n)$ via global rationality; Track 8B / Wall A: $100\%$ collapse of
  $K=\infty$ complete monotonicity onto Wall C under all polynomial and
  subexponential denominators via Chebyshev–Hausdorff width, 10-line Leibniz
  collapse, and Siegel + Blaschke + HIT for $\rho \le e^{0.005}$ [opt.
  $1.0201$], sharp at exponential odd denominators $O(n^4 \cdot 16^n)$).
- **Completed Wave-2 Priority 2 — Wall C Global Adelic / Sylow Audit & Pivot (Cycle 9):**
  [m4-adelic-wall-c.md](m4-adelic-wall-c.md)
  (Track 9A: proved all-$n$ $p=5$ non-cancellation Theorem 1.1, proved avoiding
  Wall-C models $4 C(n)$ and $F(n)$ strictly beat $\pi$'s exponential height
  at $\log v_{n+1} = 8n + o(n)$ vs. $6n + o(n)$ Theorem 1.2, and established
  three-way adelic/Sylow non-separation; Track 9B: confirmed zero 2020–2026
  Hypothesis-A bypasses and audited Mathlib `v4.37.0-rc1` prerequisites for
  Wave-2 Priority 3).
- **Completed Wave-2 Priority 3 (Standalone Lean 4 + Mathlib Formalization):**
  Wave-2 stop/pivot rule executed cleanly after Cycle 9 (see
  [m4-adelic-wall-c.md §2.2](m4-adelic-wall-c.md#22-wave-2-pivot-triggered-ranked-lean-4--mathlib-v4370-rc1-formalization-blueprint)).
  Strictly separate from `PiDisjunctivity/Conjectures.lean` (`V` remains open
  at `0%`), zero external axioms (`[propext, Classical.choice, Quot.sound]`
  only), zero `sorry`, independently adversarially reviewed with 0 defects:
  - **Phase A (COMPLETE — `656ddf3`, 2,045 LOC, 0 defects):**
    `PiDisjunctivity/Moments/HausdorffChebyshev.lean` (Cycle 8 Thm 2.1),
    `PiDisjunctivity/Moments/HausdorffLeibnizCollapse.lean` (Cycle 8 Thm 2.2),
    `PiDisjunctivity/BBP/AlteredSeedCountermodel.lean` (Cycle 3 Thm 4.2 +
    uncountable injective Cantor family), and
    `PiDisjunctivity/BBP/FiveAdicNonCancellation.lean` (Cycle 9 Thm 1.1),
    all exported in `PiDisjunctivity.lean` and audited in `Test.lean`.
  - **Phase B + Refactor `I1` (COMPLETE — `a8b500a` + refactor, 8 modules, 6,836 LOC, 0 defects):**
    `PiDisjunctivity/Stoneham/` (`Normality.lean`, `DivisorBound.lean`,
    `WeylDifferencing.lean`, `SimultaneousLTE.lean`, `MultiPrimeExpSum.lean`,
    `PlateauHelpers.lean`, `SmoothBBPNormal.lean`, `MultiStonehamNormal.lean`)
    formalizing **Cycle 5 Theorems A & B** (with shared `eCircle`, interval-partition,
    and ultrametric rational-denominator helpers factored out in Refactor `I1`),
    all exported in `PiDisjunctivity.lean` and audited in `Test.lean` (`Wave2PhaseBAudit`).
  - **Phase C (COMPLETE — 3 modules, 5,752 LOC, 0 defects):**
    `PiDisjunctivity/BBP/WallCAvoidingModels.lean` (Cycle 9 Thm 1.2: avoiding
    Wall-C models $4 C(n)$ and $F(n)$, mirror forcing $-A^-(n)$, prime-compression
    non-vanishing, and unconditional top-octave primorial divisibility),
    `PiDisjunctivity/BBP/CancellingDipoleCountermodel.lean` (Cycle 7 Thm 1.1:
    positive odd-polynomial-denominator $K$-monotone cancelling-dipole countermodel
    avoiding $>92.4\%$), and
    `PiDisjunctivity/BBP/TwoAdicSmoothCountermodel.lean` (Cycle 8 Thm 1.1:
    global $C^r(\mathbb{Z}_2)$ exact $2$-adic isometry countermodel with odd
    $3$-power polynomial denominators $O(n^{r+K+3})$), all exported in
    `PiDisjunctivity.lean` and audited in `Test.lean` (`Wave2PhaseCAudit`, 30
    axiom guards, 20 concrete instantiations).
  - **Standalone Paper Manuscript (COMPLETE):**
    [standalone-paper-draft.md](standalone-paper-draft.md) packages all **15
    kernel-checked Lean 4 modules (14,641 LOC, 61 Wave-2 axiom guards / 263
    repo-wide, strictly `[propext, Classical.choice, Quot.sound]`, 0 `sorry`)**
    and the Cycles 1–9 structural obstruction map into a publication-ready draft.

## Process trial configured — 2026-11-29

The user authorized a process-improvement experiment following the completed
retrospective. Apply [M4-P1](proof-workflow.md#m4-process-experiment-m4-p1) on
the next authorized M4 continuation: three consecutive bounded cycles, or an
earlier block interruption, with early tests chosen by expected usefulness and total cost, plus compact receipts
in the existing research log. No prospective cycle has run. The workflow owns
the protocol and evaluation; this is a restart pointer, not a new status ledger.
Configuration does not resume research or alter the closed block's guard,
remaining allowance, mathematical contracts or required reviews below.

## New-session checkpoint — second block closed at resource guard

Publication receipt: research closeout `f77384444a923966fade7b67ac3a1d7d5c3e292f`
was pushed and remote-verified at2026-11-29T09:08:24UTC. Final meter
09:08:20.974232Z still72%, same account/window and unchanged credits:
24 additional points used,1 unused;28 original-trial points used,32 unused.
Docs95, working/staged whitespace and exact7-file staged-scope reconstruction
passed; the index was empty after commit. This follow-up records publication
metadata only. All required reviews are complete; no active workers or new research.

**M4 and V remain incomplete. Research stopped at the saved budget guard.**
No unconditional new π word occurrence or final visitation estimate was proved.
All mathematics, the final calibration and the retrospective have completed
required independent reviews and rechecks. No author or reviewer is active.

The guard reading was2026-11-29T09:02:18.843587Z, with72% remaining; the latest
09:05:14.256681Z reading still showed72%. Both were schema1, exit0, nonstale,
same accountcee2e59cde1858c5/prolite/reset2026-12-05T21:34:44Z, with credits
31793.4978140000 unchanged. Additional25-point baseline:96% at
2026-11-28T23:45:37.194261Z, so24 used and1 unused at this snapshot. Original
60-point baseline:100% at21:35:38.146768Z, so28 used and32 unused. Neither
ceiling is claimed exhausted. The remaining point covers finalization and
meter uncertainty; no new research began after the guard. Preserve baselines
and unused allowance. No reset, purchase, credits, PR or force push.

The [second-block retrospective](retrospectives/retrospective-2026-11-29-m4-sol-block-2.md)
records the outcome and corrected review scopes. Earlier arithmetic through
ff1c39ad04ea95405fbeac77e8c03bfc397aab6b was pushed and remote-verified at
08:53:35UTC. This closeout adds the reviewed precision calibration and final
records. Verify actual Git HEAD/remote; memory is not a publication store.

The strongest new source information is growing coherence of the initialized
first-pole17-primary numerators. Primitive lifts cannot remain tiny on a
positive density of the specified scales. This does not prove coverage:
sparse cofinal small scales remain possible under relaxed source data, and
large numerators plus fixed jets can still miss a whole shift block. The
single-scale countermodels omit full growing coherence and the actual drive.
The coherent exponential-conductor family lies outside the currently proved
uniform covering range, which reaches certain subexponential17 conductors.

Two obligations remain: derive model coverage from the full actual coherence
and row formula, beyond numerator size or fixed jets; and supply actual cofinal
signed complementary placements on compatible eligible scales. Retain other
prime components, every forward kick, strict interior margins, allL permitted
shifts and recurrence indexn+1. No complete proof line has been identified as
merely cut short by allowance. A bounded source screen did not identifyK∞ or
a usable Diophantine bound; `/tmp/pi-m4-k17-identification-screen.txt` contains
unadopted leads, not results.

The final calibration only concerns successful relaxed shadows withlogE=o(L):
assessedμ=8 forcesliminf i/L≥1/7, and the PNT-dependent actual denominator rate
givesliminf(logd)/L≥48/7 for the terminal odd complement. This is not a bound
on arbitrary visits or on auxiliary incoming-prefix cutoffs, and gives no hit.

Final calibration review patchf87156e06e4913c32a2df3e71a1e05633033bf11ef46fdeee5a9588654c3b992;
focuseda3a6d60972e51fde36a753d40bb48644b052d89f0889316e99ac6dad1683b2c1,
in `/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-anchor-height-integration-ir1rp7vn/`.
Retrospective patch8257041d3ec11672e85aa3e3bc7571bdf20714944f3c57e6f1ba5f0fc44075dc;
focused3bde6bff83d6106f3621bf387edbab3799567ea95f4db497444ace93524d8b61,
in `/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-second-block-closeout-zyycla35/`.
Full D/I/Q returns and dispositions are in the continuation review. Source
applications are paper-level, not full source-proof audits or Lean ports.
No Lean or pin changes followed29cf6fc (Git verified); its build/Test receipts
remain attributed there. Final docs, whitespace, new-file, staged-scope and
push checks must pass. Preserve unrelated prompt, config, Obsidian and pending
Frobenius work; stage only task-owned hunks.

## Reviewed initialized17 coherence checkpoint — 2026-11-29, 08:53 UTC

Actual17-coherence paper cycle passed separate Sol/Medium review and focused
rechecks. Baselined429fa51fc0e918a16dc8b911dddea93b40640a1, initial
83c7f88d3e058ef7091cece0c1897729c16ebbd7d1d242b3391e5a81f8c01ad1;
focusedfa627144bc3f3c365db6b5d2632a262dd8e2d882b9a712da9d6cd671166d8497;
final18b91c08b232575e85e40d04c7cfef01ead2d95c0d2e8d0aef4ad4f07e9d289c,
at `/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-higher17-integration-lz9jpby5/`.
Reviewercoherent17_phase_mixed_review readbothfullguides/fullfrozenpacket.
Nodefects; I1actuallimsuplower/modeloptimality, I2literalnext-digitdifference,
I3initializedmixedmodelvsπorbit allimplemented/rechecked. Q1actualcoherent
modelcoverageandQ2actualsignedcomplementaryplacementremainopen. Fullreturns/
dispositionsinreview. Earlierunrun208mod289I1nowproved/tested/separatelyreviewed.

First-poleKν obeyssharp17dilationcongruence andcoherentcanonicaldigits.
AtE_n least17power≥16^(3^n), primitiveliftsobeyB_(n+h)+3^hB_n≥E_n.
Badscalesbelowanyfixedsubexponentialthresholdhavedensityzero; actuallimsup
lower1/3isoptimalundercoherencealone, notanidentifiedactualexponent.
Syntheticunitscanmatchafiniteactualjetandsharpdifferencebutstillhavecofinal
sparsesmallscales. Aseparatesingle-scalemodelwithlargeB≥E/6andanyfixedjet
misses(1/2,3/4)throughallLshifts; itdoesnotretainfullacross-scalecoherence.
Noinferencefromomissionbyinitialized-kmodelstomanysmallB_n,andnoactual
signedplacementwithotherprimes/allforwardkicks. V/M4remainincomplete.

Frozen `/tmp/pi-higher17-uMWPA3/`, fullhashes/finitecounts/limitsinowner.
Parentfull-read/reconstructionandunchangedreplayexit0/emptystderr/identical.
Rootextension `/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-largeB-counter-ls5fjo9b/`
addsnext-digitdisagreementand4countermodelscales/allshiftsbound; exit0/empty,
originalcountlinesunchanged. NonewLean/sourceidentification/actualπdigitcensus.
Docs94/whitespacepass. Currentauthor/reviewerfinished; noactiveworkers.

Fresh08:50:18.925523Z73%, sameaccountcee2e59cde1858c5/prolite/reset
2026-12-05T21:34:44Z, nonstale/schema1/exit0, credits31793.4978140000 unchanged.
Additional25baseline96% at2026-11-28T23:45:37.194261Z:23used2unused;
original60baseline100% at2026-11-28T21:35:38.146768Z:27used33unused.
Guard72%stopsnewresearch, ceiling71%reservedfinalization. Continuewithin
allowance; preserveunrelatedprompt/config/pendingFrobenius. Publicationafter
checks; verifyvolatileHEAD/remote beforeresuming.

## Reviewed sourced phase checkpoint — 2026-11-29, 08:39 UTC

Mixed-modulus interval/source result passed separate Sol/Medium review.
Baseline7f3e9c8dfa75fc09e90c1da192b931940f14f8ee, exactfourfilepatch
58b876616f07b81ce573be030bed116b0fcb031497f88288dc81488816d4fa17,
at `/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-subexponential-phase-integration-i9ekm2y0/`.
Reviewer sourced_phase_mixed_review read both full guides, complete frozen
packet and visually checked applicable primary pages. No defects; I1 proposed
second17digit208mod289 is explicitly unrun and deferred to a separate
higher-stratum cycle, not assumed by accepted math. Q1 actual cofinal signed
complementary placement remains open. Full return/dispositions in review.
No substantive repair required; no focused recheck. No Lean change.

Two fixed finite differences apply Kerr–Mérai–Shparlinski Cor2.12 withunit
coefficient, γ>16,N=L≤E′, fixed17/base16/A1. Uniformmodelcovering allows
log(reducedE)≤(logL)^(3/2−ε), beyondanyfixedpolynomialwhenε<1/2. Actual
full17 denominator is EXACTLY greatest17power≤8i+6 at EVERYanchor, from the
nonzero16-entry top-stratum table. Explicit superpolynomial clocks qualify;
H=L²16^L full17conductors really lie beyondrange. An exponentialmodelwith
correctfirst-poleunit4mod17 stillavoids, butisnottheactualfullsourcephase.
Otherprimes/allforwardkicks andsignedprimitiveplacementremain. V/M4incomplete.

Frozen `/tmp/pi-subexp17-QSAmK2/`, hashes/counts/limits in owner. Parent
full-read/reconstruction, unchanged exact replay exit0/empty stderr/identical.
SourcePDFSHA2b21d7f63e84123f6556aa54430c263038c6fa654c2750804594ccd57593762f,
visual1904–05,1907,1919–20, local `/tmp/pi-m4-kms-source-20261129/`.
Contract/application audit only, not full sourceproofaudit/Leanport. Docs94/
whitespacepass. Noactualdigitcensus orπwordhit. Nextauthor maytestthe proposed
second/higherpole strata andbalancedqk_i moduloE_i, retainingactualsourceclock,
canonicalnumeratorandcofinalcondition; excludingonecountermodelisnotV.

Fresh08:38:36.598309Z73%, sameaccountcee2e59cde1858c5/prolite/reset
2026-12-05T21:34:44Z, nonstale/schema1/exit0, credits31793.4978140000 unchanged.
Additional25baseline96% at2026-11-28T23:45:37.194261Z:23used2unused;
original60baseline100% at2026-11-28T21:35:38.146768Z:27used33unused.
Guard72%, ceiling71%. Author/reviewer completed atthischeckpoint; continue
withinremainingallowance, preserveunrelatedprompt/config/pendingFrobenius.
Publicationfollowsrequiredchecks; verifyvolatileHEAD/remote beforeresuming.

## Reviewed polynomial phase checkpoint — 2026-11-29, 08:29 UTC

The polynomial prime-power phase paper extension passed separate Sol/Medium
review and focused recheck. Baselinebddab469e60e4fc5d1755aae4c51b1e0ab00b7f0;
initialbc4d5ce17ad24b0095a9eac2e59640b7698ae1bb728d7c35e61849f09329fed8;
finalfocused122d5c4e1ff8a3d816028e78de8214bc4aa7223c156d34694f71d9308bb48f66,
at `/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-primepower-phase-integration-_05jy09w/`.
Reviewer polynomial_phase_mixed_review read both full guides and complete
frozen packet. No defects; I1 predetermined metric anchors clarified in all
summaries and rechecked. Q1 actual signed complementary placement remains
open. Full returns/dispositions in continuation review. No Lean change.

Repeated finite differences tolerate every17-power conductor E≤L^C for fixedC,
and any fixed finite odd prime support excluding3. Full actual17 components
at polynomial clocks qualify, even at period≥4L. Every other prime component
and exact forward kick remains. The sufficient shadow-to-V transfer retains
strict margins, fixed/union lift tags, all L shifts, unbounded anchors and
indexn+1. No signed complementary primitive estimate or π hit is supplied.
An exponential17 family can spoil covering; generic short-window rarity
persists for predetermined subexponential-size anchor sets even with adaptive
E/lift. No large-window full-primary elision follows, and V is unrestricted.

Frozen `/tmp/pi-poly17-vj3Qus/`, hashes/counts/limits in owner. Parent full-read/
reconstruction and unchanged replay exit0, empty stderr, identical. Docs94/
whitespace pass. Exact next tests: for reducedS_(i+L)=P/D, fixedcanonicalk
requires distance ofqEP−qkMD modulo3EMD to EMD or2EMD <ED/4; unionlifts
usesqEP modulo3MD withcentersMD,2MD andsame strict tolerance. Neither is
proved cofinally or tested here as an actualπhitcensus. No external exponential-
sum theorem used for this accepted result. M4/V remain incomplete.

Fresh08:28:06.204199Z74%, sameaccountcee2e59cde1858c5/prolite/reset
2026-12-05T21:34:44Z, nonstale/schema1/exit0, credits31793.4978140000 unchanged.
Additional25baseline96% at2026-11-28T23:45:37.194261Z:22used3unused;
original60baseline100% at2026-11-28T21:35:38.146768Z:26used34unused.
Guard72%, ceiling71%. Both author/reviewer completed at this checkpoint;
continue within allowance, preserving unrelated prompt/config/pendingFrobenius.
Publication follows required checks; verify current HEAD/remote before resuming.

## Reviewed short-period shadow checkpoint — 2026-11-29, 08:19 UTC

The short-period consumer passed separate Sol/Medium review and focused
recheck. Baselinec15a81de9f48e9038a05732677a7e2ed78c286b6; initial
scopea09e886b7e159ca792b8836ccadfc5cba7a436b1b603dee205a80cd0e0be8808;
parent metric extension7ae0d7d3b89703afbc0987c442a92a610ba2d99732ec832b14a42423e0c48718;
final focused92b72d806c87d56829f7196df01e08847d1a0ba508e842ec563a5330f3609e15,
at `/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-initialized-remainder-integration-g_euqlz5/`.
Reviewer short_phase_mixed_review read both full guides and entire frozen
packet; no defects. I1 fixed/union-lift divisibility and sufficiency clarified,
rechecked. Q1 cofinal signed initialized complement placement remains open.
Full returns/dispositions in existing continuation review. No Lean change.

A primitive q=3L shadow tolerates arbitrary additive r-periodic phase when
r=oL, uniformly for the full L permitted shifts, even when r does not divideL.
Actual17-primary row elisions and an early growing full17-power component
fit the consumer. Every other prime component, later higher poles and forward
kick remain; logE=oL supplies no leading conductor reduction or actual hit.
An orderL coprime phase can spoil covering. Even adaptive choice among ALL
moduli of period≤R_s=oL cannot rescue subexponential-size anchor sets for
almost every period: total success probability≤C N_s R_s16^(R_s−L), summable.
No assertion about whether π is exceptional; no window is imposed on V.

Frozen `/tmp/pi-shortphase-fGk6h2/`, hashes/counts/finite limits in owner.
Parent full-read/reconstruction and unchanged replay exit0/empty stderr/
identical. Docs94/diffcheck pass. No actual digit census, new external source,
π word occurrence or V/M4 acceptance. Next possible discriminating test:
control actual reduced S_(i+L)=P/D in |qEP−zMD|<ED/4 with3∤z for unionlifts,
or find a different source estimate; finite fixtures are not a cofinal bound.
Both author/reviewer completed at this checkpoint. No research stop implied.

Fresh08:17:52.840057Z74%, sameaccountcee2e59cde1858c5/prolite/reset
2026-12-05T21:34:44Z, nonstale/schema1/exit0, credits31793.4978140000 unchanged.
Additional25 baseline96% at2026-11-28T23:45:37.194261Z:22used3unused;
original60 baseline100% at2026-11-28T21:35:38.146768Z:26used34unused.
Guard72%, ceiling71%. Preserve unrelated prompt/config/pendingFrobenius.
Publication follows required checks; verify volatile HEAD/remote before resuming.

## Reviewed consecutive-anchor checkpoint — 2026-11-29, 08:05 UTC

The consecutive-anchor/terminal-quotient paper cycle passed independent
Sol/Medium review and focused rechecks. Mathematical baseline6d8f896;
initial7c61ce416612875ab422cd9852df4bfe08c478b124e3174d541f9c91b918807f,
focusedb8cdf291584949e6ead1a002081d0baabd4a4e9a372b1ff8bbecec8afa474535,
finalf32d5d43e9a86abc69f07c40bef65e3e64dcd6d1e19b194998e59f5a6717e6e2,
at `/tmp/pi-m4-coarse-source-integration-w42ktz_z/`. Reviewer
coarse_quotient_mixed_review read both full guides, entire frozen packet,
checked independent mathematics and caller replay identity. No defects;
I1 metric wording, I2 same-anchor margins, I3 rate-source attribution,
I4 no-converse wording all fixed/rechecked. Q1 actual joint remainder
placement and Q2 prescribed matched escape remain open. Full returns and
dispositions in existing continuation review. No Lean change.

Broad coarse escape holds for every real seed at all but Oκ(L/log L)
linear-window anchors; the suffix cancels this forcing in the full target.
Almost every period misses cofinal hits at those short windows. H=L²16^L
is an almost-everywhere calibration, a sufficient test only, with no claimed
converse from V. The initialized integer quotient retains the exact least
real remainder. Size/gcd/exponentially small real bounds alone leave every
low-digit class available without the actual numerator congruence.
No actual primitive supply, matched escape, ordinary word hit or V/M4 acceptance.
Next discriminating question: constrain the initialized correction conditional
on the literal suffix strongly enough to exclude the translated exceptional
set, or find a different source-dependent route without prescribed windows.

Frozen `/tmp/pi-coarse-joint-B1bsvk/`, hashes/finite limits in owner. Parent
full read/reconstruction, unchanged replay exit0/empty stderr/identical;
16 exact synthetic correction controls also passed. Docs94 and diffcheck
pass. Paper asymptotics/metric proofs are not Lean declarations. Preserve
unrelated prompt/config/pendingFrobenius; no PR or dependency changes.

Fresh08:03:31.521468Z75%, same accountcee2e59cde1858c5/prolite/reset
2026-12-05T21:34:44Z, nonstale/schema1/exit0, credits31793.4978140000 unchanged.
Additional25 baseline96% at2026-11-28T23:45:37.194261Z:21used4unused.
Original60 baseline100% at2026-11-28T21:35:38.146768Z:25used35unused.
Guard72%, ceiling71%. Continue within the authorized allowance. No active
author or reviewer at this checkpoint; review completed. Publication follows
required checks; verify volatile branch/remote before resuming.

## Live second-block continuation — 2026-11-29, 07:45 UTC

PublicHEAD1f6e85e90053ffe897a8bddc90bef114a9c4b35c pushed07:12UTC and
remote resynchronized/verified07:36UTC. New primitive-source paper result
passed independent review and focused rechecks and is being published.
No author/reviewer active. Fresh Sol/Medium primitive_reservoir_mixed_review
read both full guides and source pp2–3. Initialscope12b45bb32f2c94406ae23024764df5010b81db3a75098647059fcc50ff9f9668;
focused73fb183c2385ece27915f0b7117dad4a1d0377d23b6a8d53c6d1cfb7199e4906;
final68437507d8ef84f1d58a945efe437ef741c27817f91b750a19dbd5ee9ace2102
at `/tmp/pi-m4-primitive-source-integration-oge31wb2/`. No defects. I1 direct
norm/product-cap/cofinal test, I2 modulo3 identity, I3 named/sufficient fixture
thresholds, I4 positive multiplier notation all implemented/rechecked. Q1
actual matched old-phase escape and full placement remain open. Full review
returns/dispositions in existing continuation review. No Lean changes.

Frozen `/tmp/pi-bbp-primitive-reservoir.GdsqPOtJ/`, hashes in owner. Parent
full packet reconstruction and unchanged replay exit0/empty stderr/identical.
New immutable fixture extensions align literal dyadic size and add5 sufficient
mass crossings; all prior counts unchanged, exit0/empty stderr. Bugeaud B′
arXiv2209.00275v1 Thms1.1/1.2 source pp2–3 visual/contract audit, not external
proof audit/Leanport. Nonzero/height/constant dependencies and exact-zero case
retained. Actual3tower/dilation and recoding tradeoffs do not place the full
numerator. Signed actual reservoir above tolerance is canceled by companion
rows. Explicit suffix dense modulo3 requires adding UNKNOWNsame-indexoldhead.
Conditional predecessor proxy bounds give no primitive hit. Normality does
not select the proposed sparse endpoints. Original lineardenrate6n, quadratic
rate32i distinct; earlier unverified8n suggestion was corrected before use.

Next exact screen: ||vW_s||>vL_s^(−κ) forallinteger1≤v≤exp(sqrt(s)), nearest-
integer norm. Pair certificates must cover productcap and both indicesgrow.
Matched escapes remain unproved; even passing them does not supply a joint
primitive hit. Next bounded investigation may compare broader consecutive
anchors, first testing whether local forcing proves generic escape for every
seed; such a generic result cannot distinguish π. Keep complete complements,
actual anchors, margins and recurrenceindexn+1. No bare prime mean/period swap.
V/M4 remain incomplete. Preserve unrelated prompt/config/pendingFrobenius.

Docs94 and whitespace pass after removing one copied blank-space line before
review. Latest07:41:54.797286Z76%, same accountcee2e59cde1858c5/prolite/reset
2026-12-05T21:34:44Z, credits31793.4978140000 unchanged. Additional25baseline96%
2026-11-28T23:45:37.194261Z:20used5unused. Original60baseline100%
2026-11-28T21:35:38.146768Z:24used36unused. Author77→76 includes parent;
review/finalization stayed76 so far. Guard72%, ceiling71%. Continue within
user allowance; no reset/purchase/credits, PR, π-word census or V acceptance.

## Live second-block continuation — 2026-11-29, 07:11 UTC

PublicHEADa907bf8f5b626902f42040d47fcde643e5d4851e pushed06:52UTC and
remote resynchronized/verified07:03UTC. New annulus paper result passed
independent review and focused rechecks and is being published. No author or
reviewer active. Fresh Sol/Medium annulus_shadow_mixed_review read both full
guides. Initialscope110f72624eda808eb7f5f014438ad6fcbae0e8168247e7e1f699ce57943f4ed6;
focusedee1c19870265ace19cb68ee1b1a0d2102a4d70c4637d7a875fce2026942d1920;
finalv28a2dd4db9387541c9155993e673a24a9b99ed1656ba1fd497cdc92410a1cbaeb
at `/tmp/pi-m4-annulus-integration-ne5syqpn/`. No defects. I1 strict margins
and unrestricted converse clarified, I2 exact equality fixtures added in a
new frozen extension, I3 control integerpart3 explicit, all rechecked. Q1
actual signed source estimate and Q2 numerator placement remain open. Full
returns and dispositions in existing continuation review. No Lean changes.

Frozen `/tmp/pi-exact-annulus-source.5fYNpeOq/`, hashes in owner. Parent
full read/reconstruction and unchanged exact replay exit0, empty stderr,
identical. Strict-boundary extension `/tmp/pi-m4-annulus-strict-boundary-1x5gyaee/`
adds±1/4,252predicatesvs180, all other counts unchanged, exit0/empty stderr.
Fixtures do not prove stationary-phase asymptotics or actual words. Exact
original2z annulus completion is alias-free atM16A², withΩ_(B,W)(sqrtA)
absolute cost on a stationary h/A band after inner cancellation. Fullodd
character hasperiodQ. All-h replacement T→A²π² costsO(f_i); no signed
joint lower follows. Bare Poisson and this triangle strategy are suspended.
A denominator-preserving altered-period comparison retains dyadic/leading
prime data and fulloddperiod while omitting1, but loses initializedforcing,
higherdata and the actual period; it is no counterexample toV.

Next source test: q3^r→∞, Lq/3, i≥q, true S_(i+L)=N/D reduced. Can qN
modulo3·16^L D lie within strictD/4 of16^L D or2·16^L D cofinally?
This gives |q16^iπ−a|<(1/2)16^(−L),3∤a, and full permitted mesh3/q.
The exact numerator placement remains wholly open. Big-O scale alone does
not give the strict predicate; unrestricted converse usesradius16^(−L)/(8q)
andtailqt<1/8. No prime-window anchors follow. Without extra physical
restrictions the criterion is V-equivalent. CompleteD/odd complement matter.
Next investigation must address actual placement, not re-prove the covering
conversion or infer it from a3-adic unit or complete period. V/M4 remain open.

Docs94 and whitespace pass. Latest07:08:49.212914Z78%, same account
cee2e59cde1858c5/prolite/reset2026-12-05T21:34:44Z,
credits31793.4978140000 unchanged. Additional25 baseline96% at
2026-11-28T23:45:37.194261Z:18used7unused. Original60 baseline100% at
2026-11-28T21:35:38.146768Z:22used38unused. Author/reviewmeasured78→78,
not zero actual usage or pure attribution. Guard72%, ceiling71%. Continue
research; no reset/purchase/credits, PR, π-word census or acceptance ofV.

## Live second-block continuation — 2026-11-29, 06:51 UTC

PublicHEAD7507cdf034111ade48d944e6fa08f421c3371783 pushed/verified06:37UTC.
New moving-prediction paper result passed independent review and focused
recheck and is being published. No author or reviewer active. Fresh
Sol/Medium moving_prediction_mixed_review read both full guides. Exact
four-file initialscopee63c7fb85c285be2a8dab245a5b3bae992e006893fa91d37f78a7d3af1925b72;
finalscope7e2edd4cdf3e2c8d97cdd4af534df3bd745e6c952ffa72830503b12c5b45d604
at `/tmp/pi-m4-moving-prediction-integration-wcw42dvc/`. No defects. I1
annulus error quantified, I2 seed-or-global-constraint scope clarified;
both focused-rechecked. Q1 actual match lower and Q2 usable exact annulus
estimate remain open. Full returns and dispositions in existing review.

Frozen `/tmp/pi-moving-linear.NIyp5Xpq/`, hashes in owner. Parent full
read/reconstruction and unchanged replay exit0/empty stderr/identical.
Sparse rational-target bound O(p^(2/3)+sqrt(pD)) uses existing reviewed pole
classification and handles resonant lags. Moving raw linear predictions
produce degreeO(h) targets; zero-carry scalar identity needs FULL pair.
At h=floor(log_16(p)/6), omission with exponent s<1 gives full raw-match
upperO_w(p^((2+s)/3)); no actual initialized matching lower. The quadratic
forcing cancels. Shorter windows already have sublinear fullmatches without
omission. Tiny changed linear seed suppresses finite-window matches while
retaining all T,Z,words,shortrows and arbitrarily accurate finite enclosures;
it loses exact initialization or equivalent global same-π decaying tail.

Next exact test is direct signed-annulus Fourier cost. Annulus and periodized
root observable differ by O_W(16^(−i)), with exponentially small summed error.
A new representation must supply an independently justified source estimate
after its full coefficient/completion cost, rather than only old lacunaryroot
moments. Shared-square comparison cancels the word; no auxiliary principal
unit lemma should be formalized without a nonautomatic consumer. Root side
screen in integration dir is unreviewed/notaccepted/notused. V/M4 remain open.

Docs94 and whitespace pass. No Lean/code changes, π-word census, new source
theorem, dependency/pin change, PR or resource stop. Latest06:50:42.762271Z78%,
same account cee2e59cde1858c5/prolite/reset2026-12-05T21:34:44Z,
credits31793.4978140000 unchanged. Additional25 baseline96% at
2026-11-28T23:45:37.194261Z:18used7unused. Original60baseline100% at
2026-11-28T21:35:38.146768Z:22used38unused. Astra79→78 includes parent work;
review/finalization stayed78. Guard72%, ceiling71%. Continue authorized work.
Worker known-defaultSQLite attempts denied; fresh supervisor approved private
meter was supplied throughout; no permission change or budget blocker.

## Live second-block continuation — 2026-11-29, 06:36 UTC

PublicHEAD29cf6fc1c0f2684033402b09edb3c651192422ba; remote resynchronized
and verified06:30UTC. New reviewed paper result is being finalized for
publication. No worker or reviewer active. Fresh Sol/Medium reviewer
regular_gap_pair_mixed_review completed both full guides and focused recheck.
Four-file initial scope355c2c4b7e387965e9c1ff0223839f17c2ed2d956313f82b1c7656ebaf6df1d1;
final scopee63ae0ca6c2261477e405078ec2dc41c8910ee898caff6d037cc88901d5d1789
at `/tmp/pi-m4-regular-gap-integration-pp3c0rzi/`. D1 pole-unit wording fixed,
I1 fixed/rescaled fibre parameters clarified, Q1 same-carry and zero-carry
identities split before the still-open match-count test. Full returns and
all dispositions in the existing continuation review. No Lean changes.

Frozen `/tmp/pi-regular-gap-pair.Zhi9xyYW/`, hashes in owner. Parent full
read/math reconstruction and unchanged replay exit0/empty stderr/identical.
Exact source forcing gives regular-label motion across two linear windows
and≤56h fixed-prime carry/scalar fibres on logarithmic windows. This holds
even for artificial avoiding trial carries; no ordinary word-count upper.
Unsigned-gap trials erase suffixes but lose the correct signed gap. All
principal pole data are blind to integer square edits; regular data detect
them without supplying a hit. A proposed fixed zero-pair lower is unproved,
and that pair is already sparse on average without word restrictions.
Two surveyed base-averaged Fermat-quotient contracts supply no fixed-base
transfer or word correlation. No exhaustive search or full source-proof audit.

Next actual test needs moving predictions from an independent real enclosure
and a charged shared-index nonidentity bound. Same-carry comparisons have the
eliminated scalar F identically even with different entering seeds; zero
carries also give Q=D identically. A match lower cannot count only these
cases. Test the actual linear BBP head dependence before asserting a small
rational-function degree. No ordinary word count, target hit, V/M4 acceptance,
new Lean assertion, dependency/pin change or PR. Preserve unrelated work.

Docs94 and whitespace pass. One docs command omitted the existing permitted
taskcache and defaultcache was denied; approved UV_CACHE_DIR rerun passed.
Latest06:36:15.130286Z79%, same account cee2e59cde1858c5/prolite/reset
2026-12-05T21:34:44Z, credits31793.4978140000 unchanged. Additional25block
baseline96%2026-11-28T23:45:37.194261Z:17used8unused. Original60trial
baseline100%2026-11-28T21:35:38.146768Z:21used39unused. Astra author interval
80→79 includes parent source/analysis; review/finalization stayed79.
Guard72%, ceiling71%. Continue authorized work without reset/purchase/credits.

## Live second-block continuation — 2026-11-29, 06:16 UTC

Public baseline a627d298c76163a6b799ab9fe122483219f3d106. The higher-digit
paper argument and generic Lean locking core passed independent mixed review
and focused recheck. Preparing task-only publication; no active author or
reviewer. Final8-file scope `/tmp/pi-m4-second-consumer-integration/final-scope.patch`,
SHA4a7e0556fb648653e5f79fc365743332c370d2fbe5553861d3ee2ef11b5231be.
I1 independent-guard scope and I2 uniformly O(1) error summary clarified and
rechecked, no defects. Q1 word-sensitive initialized zero-class selection
remains open. Full returned reviews and dispositions are in the existing
continuation review. Preserve unrelated work; no PR.

New RationalLock.lean exports THREE generic arithmetic theorems, with root
import, full-type and boundary instantiations, and3 standard-axiom guards.
Positive allowed denominators, divisibility, strict adjacent spacing bounds,
coprime endcaps and magnitude bound remain explicit premises. Early root
probe passed; full lake build7301jobs and lake env lean Test.lean passed.
No custom axiom, unsafe shortcut, dependency or pin change. Only the finite
arithmetic core is formalized: actual BBP pole/PNT/root-carry applications
remain independently reviewed paper mathematics. Docs94 and diffcheck pass;
new-file staged whitespace inspection is part of the publication gate.

Frozen `/tmp/pi-second-digit-consumer.JIvBAQua/`, hashes in owner/review.
Parent full read/reconstruction and unchanged replay: exit0, empty stderr,
identical receipt. Exact second pole digits include Fermat quotient and
rational carry, with no distribution assumption. Two pole bands lock a
common-period comparison with uniformly bounded squared error. Five pole
bands and full small-prime saturation lock positive bounded-carry roots;
coprime endcaps at O(n²) reconstruct actual heads on a long chain. A changed
incoming quadratic seed can nevertheless spell any prescribed coherent root
block on linear windows eta<(8/3)/log16−1/2, with selected digits and forcing
inside the window, and the same signed tail relative to its chosen period.
These periods may vary between windows; no fixed-entry V counterexample,
independent suffix guard, or linear rational-entry transfer is claimed.
Actual zero shift still passes under hypothetical avoidance. No target hit.

Next bounded test is a word-sensitive constraint across two adjacent guarded
windows with a FIXED incoming numerator and one fixed target word. Fixing a
head and exact forcing already identifies its future; do not present another
uniqueness argument as an escape estimate. Identify the extra premise that
would make actual zero-class avoidance impossible. V/M4 remain incomplete.

Latest06:15:46.593453Z80%, same account cee2e59cde1858c5/prolite/reset
2026-12-05T21:34:44Z, credits31793.4978140000 unchanged. Additional25block
baseline96%2026-11-28T23:45:37.194261Z:16used9unused. Original60trial
baseline100%2026-11-28T21:35:38.146768Z:20used40unused. Astra author interval
81→80 includes parent Lean work; review/finalization stayed80. Guard72%,
ceiling71%. Continue authorized research; no reset/purchase/credit use.

## Live second-block continuation — 2026-11-29, 05:54 UTC

Public baseline is3e260bc132c6f8291c33fa03a3da5063b7bdb3bd. The finite-
precision gap comparison and tag-cost paper screen passed independent review
and focused recheck; preparing task-only publication. No author or reviewer
is active. No Lean/code changes. Parent corrected replay: exit0, empty stderr,
identical receipt. Documentation94 and whitespace checks pass. Final review
scope `/tmp/pi-m4-gap-model-integration/final-scope.patch`,
SHAd7a982cade3955c8c2be31b8a137497d1cc0e9af776eb6f5baa10d0c51efe32a.
I1 exact-tail wording and I2 no-wrap/support scope clarified and rechecked;
no defects. Q1 actual source plus real consumer remains open. Q2 finite
alphabet certificate is deferred, with its trigger in the proof plan.

Frozen corrected packet `/tmp/pi-gap-complexity-sol.jBC3d5/`, hashes in owner
and review. ALL failed parity-state alphabet/phase claims remain retracted;
no r+3 or r+4 actual lower bound is accepted. Corrected8-state enumeration
is only finite candidate evidence. The user-facing draft update was corrected.
The accepted lower remainsr+1. A small exact obstruction excludes consecutive
equal even gap residues modulo16. Raw clock: T2n≡8+184n+16n² modulo256.

The altered rational model has actual quadratic q, all leading raw odd-prime
units, growing dyadic precision and favorable canonical-root error scale
relative to an irrational avoiding period. Its gap complexity is≤r+63 and
its gap modulo128 has period16, while bytes are aperiodic. It loses exact
forcing, next local digits, exact analytic graph and same-π real coupling.
It retains only asymptotic sign/scale, not the exact real tail. On actual
collisions, nested gap tags equal index congruences; the lower pays the same
modulus factor as the upper. No total count saving follows. Extra second
prime digits of weight>(16−8log2)n defeat only this steering mesh, not V.

Next bounded question: derive the actual second-prime-digit relations and
charge their conductor mass before testing a guarded real/root-word consumer.
Do not treat unique value identification or a coarse precision gate as a hit.
No full collision upper, unbounded actual complexity gain or V/M4 acceptance.
No PR or M5. Preserve unrelated edits and all unproved hypotheses.

Latest05:53:56.324434Z81%, same account cee2e59cde1858c5/prolite/reset
2026-12-05T21:34:44Z, credits31793.4978140000 unchanged. Additional25block
baseline96%2026-11-28T23:45:37.194261Z:15used10unused. Original60trial
baseline100%2026-11-28T21:35:38.146768Z:19used41unused. Sol author interval
82→81 includes parent; review/finalization stayed81. Guard72%, ceiling71%.
Continue authorized research; no reset, purchase or credit use.

## Live second-block continuation — 2026-11-29, 05:25 UTC

Public baselinef3eb3b1932ded131f09d24714bb74e50bce34009. Quadratic reflection/
selected-gap papercheckpoint fully reviewed, preparing task-onlypublication.
No activeauthor/reviewer. No Lean/code changes. Parent fullpacket/read/math
reconstruction and unchangedreplay exit0/empty stderr/identicalreceipt.
Docs94/diffcheckpass. Finalreviewfivefilepatch
`/tmp/pi-m4-square-gap-integration/final-scope.patch`,
SHAe878bc4092b06a65526a0987fb134583a6e555b4f6f8466e247322f75028bcc0.
D1 finitecounterexample scope corrected/rechecked; I1 flagendpoints andI2
linearcomplexitybaseline implemented/rechecked. Q1actualjointselectionopen.
Fullreturns/dispositions in existingreviewrecord. Preserveunrelatedwork.

Frozen `/tmp/pi-m4-actual-square-gap.1HtZ1UCq/`, hashes inowner/review.
ActualBrow reflectedzero inQ₂ byconvergentLi₂identityat1±i,2,torsionlogs0.
T_(2n)/8 exactanalyticisometry ofn, no transient. Equalrootblocks inno-wrap
primewindows forcev₂gapdifference=3+v₂lag; uppercontrolsONLYgap-congruence-
taggedsubset, nottotalpairs. CanonicalQ=T−Z²mod256 nonperiodic, recurring
complexity≥r+1. Fullgapbyteexponentialrate EQUIVALENT toordinaryπdigitentropy,
so remainsopen. PrescribedwordguardAPgapdivisibilitywouldgivewords; no late
supplyproved. n25onlyrefutesa weakerunqualifiedfinite mod256rawsquare rule,
notwordguardAP/lateclaim. Normdenexp64n givestinyspacing, notusefulwordupper.
Parentjointgraphnoalgebraicrelation usesU/S~1/(32n²), finiteQrowrankdescent;
usesnoπirrationality, suppliesnoword. Do notassumecontinuousgapbytes nowrefuted.

NexttestmustconstrainACTUALgaplabels conditionedonequalrootblocks orprove
latehighdivisibilityonwordguardAP, preservingnearest-squarerootselection.
Do notrenamethatfullentropyquestionasindependentprogress. V/M4incomplete.
NoM5/PR. Latest05:25:12.359799Z82%,sameaccountcee2e59cde1858c5/prolite/reset
2026-12-05T21:34:44Z,credits31793.4978140000 unchanged. Additional25block
baseline96%2026-11-28T23:45:37.194261Z:14used11unused. Original60trial
baseline100%2026-11-28T21:35:38.146768Z:18used42unused. Astra10authorinterval
83→82 includesparent; review/finalizationstayed82. Guard72%,ceiling71%.
Continueauthorizedresearch; noreset/purchase/credituse.

## Live second-block continuation — 2026-11-29, 05:00 UTC

Public baseline39bf3a0d901e95e5a187d3b65a7fed83e02508a2. Actual quadratic
word-scale comparison fully reviewed as PAPER conditional mathematics,
preparing task-only publication. No active author/reviewer. No Lean changes.
Parent full packet read/reconstruction/source page viewing/unchanged replay
exit0, empty stderr, identical receipt. Docs94/diffcheck pass. Exact final
review scope e1d3d0797ceedae3bf35f93c78634a08cf4456c6c55d9e3df8e3d3f3a14123c9;
I1/I2 applied/rechecked, optional I3 paragraph relocation applied verbatim,
no defects; Q1 actual root-block upper remains open. Full return/dispositions
in existing continuation review. Source theorem remains paper input.

Word omission forces ≫p^(2−s) matching NONZERO source differences at
H=floor(log_16 p), with actual Z_n=floor(sqrt(T_(2n))), Z−P∈{0,1} retained.
But the joint count is equivalent, within factor4 and O(p logp), to ordinary
true π block collision energy. Thus no new arithmetic saving. Cofinal primes
2·16^H<p<4·16^H remove wrap, leaving literal root-block repetitions. Source-
only Weil/local entropy/CRT precision do not estimate this count. Suspend
those as a solution to the count. Next changed investigation must supply
actual initialized selection input, rather than re-express word energy or
repeat zero-edit rejection. No V/M4 acceptance or M5 work. Preserve unrelated.

Immutable `/tmp/pi-m4-absolute-cofactors.RiTc6CHd/`, hashes in owner/review;
parent replay `/tmp/pi-m4-absolute-parent-replay.txt`. Fresh Sol/Medium review
actual_word_scale_review read both full guides and primary pp1–3. Author
Astra9 account interval84→83 includes parent; review/finalization stayed83.
Latest05:00:10.584618Z83%, same accountcee2e59cde1858c5/prolite/reset
2026-12-05T21:34:44Z,credits31793.4978140000 unchanged. Additional25block
baseline96% at2026-11-28T23:45:37.194261Z:13used12unused. Original60trial
baseline100% at2026-11-28T21:35:38.146768Z:17used43unused. Guard72%,
ceiling71%; no reset/purchase/credit use. Continue authorized research.

## Live second-block continuation — 2026-11-29, 04:28 UTC

Public b936f6fa16dab51e59b02f44968d9b7a97097d20, remote synchronized04:28UTC.
Apéry precision-bank and actual mixed-square paper work fully reviewed;
D1 H-sign scope corrected/rechecked, I1 reconstructed-period wording clarified,
Q1 actual zero-entry word placement retained. Parent full reports/checker
read/reconstruction and unchanged replay exit0, empty stderr, identical.
Source renders independently viewed, including Beukers translation (not an
English facsimile) and Wald definition/corollary. No Lean/code changes.
Docs94/whitespace pass. Preparing reviewed task-only publication; no active
worker/reviewer. Preserve unrelated edits. This is not M4 acceptance.

Owner is now docs/m4-shared-residuals.md last two sections; CRT links forward.
Full conductor Apéry predictor crosses Q*width<1/2. A finite bank rejects
every nonzero rational k/g edit by order<=C(1+N+log max(2,g,abs k)), C
absolute but numerically unspecified, with actual initialized rational
certification and all integer/error terms charged. ZERO edit passes even
under hypothetical avoidance. Do not infer a word or same-quadratic-tail
preservation from universal rational-entry visitation equivalence.
Actual mixed C=T2n−(S−H)^2/4−(S+H)^2/2 cancels a band of double poles;
remaining residue8q_p(2)−6sigma−2tau keeps actual incomplete endpoints.
Raw quadratic logden16R, mixed upper88n/3, lower16n pointwise and56n/3 in
lower-density sense; no exact mixed exponent/dyadic-density conclusion.
C~16^n*pi/(16n), so not a small real remainder or proved circular return.

Next bounded question must use ACTUAL zero-entry/word-conditioned absolute
readout (e.g. mixed incomplete-endpoint correlation), not another relative
edit rejection or uniqueness proof. No such implication has been supplied.
V/M4 incomplete. Source inputs Beukers/PNT/Wald remain paper-level; pinned
Mathlib search found irrational_pi and root hasSum_zeta_two, no located
pi-transcendence theorem. No custom axioms/source proof imports authorized.

Frozen `/tmp/pi-m4-beukers-shifts.kf0vJIcw/`, hashes in owner/review record;
final reviewed scope `/tmp/pi-m4-beukers-integration/final-scope.patch`,
SHAcecdeddaa8bc7644fd1526b8d51bf9ffd334bc4b4f7b50e8bde4084941a47eb3.
Latest04:28:01.410063Z84%, same accountcee2e59cde1858c5/prolite/reset
2026-12-05T21:34:44Z,credits31793.4978140000 unchanged. Additional25block
baseline96% at2026-11-28T23:45:37.194261Z:12used13unused. Original60trial
baseline100% at2026-11-28T21:35:38.146768Z:16used44unused. Astra8 author
86→85 includes parent; review/finalization85→84 also account-wide.
Reserveguard72%,ceiling71%; no reset/purchase/credit use. Continue authorized
work. No PR authorized. A reviewed checkpoint is not a stopping endpoint.

## Live second-block continuation — 2026-11-29, 04:04 UTC

Public f7357912e15c1bb67bb46e06038bda107948840e synchronized03:58:16UTC.
Independent Pschill-head paper checkpoint now fully reviewed, no defects;
I1 precise coincident ratios/asymptotic phase coverage applied/rechecked.
Q1 old quadratic sign-to-zero precision obstruction independently derived
and focused-reviewed. Parent full packet read/reconstruction and unchanged
replay exit0, empty stderr, byte-identical receipt. Source PDF independently
downloaded/hashmatched and both pages visually inspected; plus45 was a
parser artifact, not a printed typo. No Lean/code changes. Preparing
reviewed task-only publication; no active author/reviewer. Preserve unrelated.

Owner CRT finalsection contains source, exact exponent8/3, unequal gcds and
unit-preserving joint translation proof. Those alternatives lose actual
initialized numerators and reconstructed period; no pi alternatives or V
counterexample. m=15L notdyadic; existing dyadiccomparison only uses its
literal rescaling+ENTIREexacttail, no new amplifiederrorbound. Actual
initialized phase placement remains open. Next materially different test:
quadratic pi² precision gate, not scalar sqrt enclosure. Any sign-to-zero
interval makes Q2*width→infinity, so modular test excludes nothing. A sharper
actual quadratic predictor needs FULL reduced corrected denominator and
Q2*width<1/2 before any missing-word exclusion. Even uniqueness is not a hit.
See `/tmp/pi-m4-quadratic-next-test.md` for unreviewed parent triage note;
reviewed limited sign-to-zero obstruction now in owner and review record.

Packet `/tmp/pi-m4-pschill-coupling.5X3mduKT/`; all four frozen hashes and
full D/I/Q returns in existing review record/owner. Final exact three-doc
patch `/tmp/pi-m4-pschill-integration/final-scope.patch`, SHA256
6628b537d6c19285f49a35ab11ecf6705f192f1c45807671be310be54b9c20b9.
Latest usable04:00:45.893138Z86%, same accountcee2e59cde1858c5/prolite/reset
2026-12-05T21:34:44Z,credits31793.4978140000 unchanged. Additional25block
baseline96% at2026-11-28T23:45:37.194261Z:10used15unused. Original60trial
baseline100% at2026-11-28T21:35:38.146768Z:14used46unused. Sol discovery
launch87→end86 interval includes parent work. Reserveguard72%,ceiling71%;
no reset/purchase/credit use. V/M4 incomplete; continue authorized work.
No PR authorized. This is an internal review checkpoint, not a stop.

## Live second-block continuation — 2026-11-29, 03:42 UTC

Public f9e92a722e9390a10c215d4867547597b8963718, remote synchronized03:40:58.
New ordinary-kick/cofinal-four-pole paper checkpoint completed read-only
independent review, no defects. I1 packet reproduction and child-review
status clarified/rechecked. Full returns and exact hashes in existing review
record; all Q limits remain explicit. Parent unchanged replay exit0, empty
stderr, byte-identical receipt; docs94 and whitespace passed. No Lean/code
changes. Preparing reviewed task-only paper publication; no active agents.

The exact coarse forcing kick is known, but the guarded missing-word floor
test accepts every candidate endpoint integer at the SAME actual start.
Four actual raw poles freeze to a small signed displacement on a cofinal
subsequence; S_(m−2), four other poles and the old filter remain. The next
c6 centered modular-power limit is unproved; even success would not give
full initialized target placement. V/M4 incomplete. Further relative brackets
are not a substitute. Next bounded research should test that exact residual
or find a different global coupling, preserving all initialized inputs,
shift/interior margins, unbounded scales and recurrence index+1.

Latest03:42:38.674161Z87%, same accountcee2e59cde1858c5/prolite/reset
2026-12-05T21:34:44Z,credits31793.4978140000 unchanged. Additional25block
baseline96% at2026-11-28T23:45:37.194261Z:9used16unused. Original60trial
baseline100% at2026-11-28T21:35:38.146768Z:13used47unused. Astra7 interval
03:26:42Z87%→03:38:17Z87%, no measured whole-point drop (not zero
usage), includes parent. Reserveguard72%,ceiling71%; no reset/purchase/
credit use. Continue authorized research; this is not an acceptance or stop.
No PR authorized. Preserve unrelated user/prompt/Frobenius edits.

## Live second-block continuation — 2026-11-29, 03:26 UTC

Public aa51f6fa55aa28bd7be19cc871f430d8f3be6599, remote verified03:25UTC.
Quarter-anchor paper classifier has completed independent read-only review:
no defects, I1 representatives/quantifiers and I2 actual denominator source
applied/rechecked. Frozen report/checker/receipt and full returns are in
owner CRT note and existing review record. Parent replay exit0, byte-identical;
finite checks do not verify asymptotics. Preparing task-only documentation
publication; no production Lean changes. Preserve all unrelated edits.

Actual S_m at M=2^s=4m, s even, plus signed dyadic correction predicts the
later lift below the old lattice spacing. Exact short gaps bound ambiguous
v-columns byQ/8 for fixed(s,t), across all original h. This does NOT count
the signs of nonexceptional comparisons. Actual p_j plus high dyadic carry
still needs cofinal target-band placement; even exceptional-trigger existence
at unbounded scales is unproved. V/M4 incomplete. No full-period shortcut:
predictor dyadic denominator/preperiod is large and explicitly retained.
Next bounded investigation: ordinary nonexceptional carry transitions under
one missing word, retaining actual zero entry, original shifts and margins;
tiny-theta divisibility and rare-column exclusion alone do not force a sign.
User status answered cautiously, and authorized work continues. Sole active
Astra/Medium actual_ordinary_carry_astra started03:26:42Z87%, fresh20–30min
checkpoint on that changed question; no reviewer active.

Latest usable03:26:42.997665Z87%, same accountcee2e59cde1858c5/prolite/reset
2026-12-05T21:34:44Z,credits31793.4978140000 unchanged. Additional25block
baseline96% at2026-11-28T23:45:37.194261Z:9used16unused. Original60trial
baseline100% at2026-11-28T21:35:38.146768Z:13used47unused. Astra6 interval
02:53:55Z89%→03:16:56Z88%, one account-wide point including parent work;
review/finalization since then88→87. Reserveguard72%,ceiling71%; no reset,
purchase or credit use. No PR authorized. Continue until a real endpoint.

## Live second-block continuation — 2026-11-29, 02:52 UTC

Publica69a70863b1e2ddfbb1092602588daf26ac79a3f synchronized02:47. Actual
joint-prefix grid and matching-tail collapse now pass full build7299jobs,
Test and independent review. Six guarded axioms standard3. I1 analytic-status/
specific-endpoint wording clarified and rechecked. Preparing reviewed publication
of JointGridBounds/JointPrefixGrid/root/Test/status. No active author/reviewer.
After publication, next research returns to actual zero-entry canonical numerator/
carry estimates. Do not repeat Furstenberg/second-radix or substitute another
generic grid consequence for placement. Arbitrary grid-sample interval hits
differ from the specific half-block endpoint placement required by the checked
interval transfer. Matching-tail restoration gives the same actual phase.
No new actual placement or pair upper bound; V/M4 remain incomplete.

Source/receipt packet `/tmp/pi-m4-joint-prefix-review/` and immutable worker
`/tmp/pi-joint-grid-error.lu368g6W/` retain exact scopes/checks. The sharper
paper−3s/8+o(s) rate is not claimed formalized; checked uniformerrorQ^-1*2^-s/4.
A later Astra checkpoint20–30min is permitted for this precise remaining
actual-carry obstacle, with account-wide usage reported separately.

Latest usable02:48:26.908234Z89%, accountcee2e59cde1858c5/prolite/reset
2026-12-05T21:34:44Z,credits31793.4978140000 unchanged. Additional25block
baseline96% at2026-11-28T23:45:37.194261Z:7used18unused. Original60trial
baseline100% at2026-11-28T21:35:38.146768Z:11used49unused. Reserveguard72%,
ceiling71%; no reset/purchase/credit use. Continue authorized research.
No PR authorized. Preserve unrelated prompt/Frobenius/user edits.

## Live second-block continuation — 2026-11-29, 02:32 UTC

Public958c4e5de8fa40b4b92f1080dfe6e7009d7c0709 pushed/remote verified. Actual
moment dyadic residues and finite complete coverage now pass build7295jobs,
Test and independent review. Three standard3 axiom guards; I1 common output
versus slot-dependent amplification wording applied/rechecked. Preparing
reviewed publication of MomentDyadicResidues/MomentResidueGrid/root/Test/status.
No agent active. Next one-slot analytic composition in
`/tmp/pi-m4-joint-prefix/Residual.lean` already compiles, including final
moment over16^t, explicit SE error and exact collapse after restoring tail.
It is not integrated/reviewed yet. Next bounded task also needs the uniform
growing-grid error; canonical initialized placement remains open. V/M4 incomplete.

Latest02:29:09.652648Z90%, accountcee2e59cde1858c5/prolite/reset
2026-12-05T21:34:44Z,credits31793.4978140000 unchanged. Additional25block
baseline96% at2026-11-28T23:45:37.194261Z:6used19unused. Original60trial
baseline100% at2026-11-28T21:35:38.146768Z:10used50unused. Reserveguard72%,
ceiling71%; no reset/purchase/credit use. Continue authorized research.
No PR authorized. Preserve unrelated prompt/Frobenius/user edits.

## Live second-block continuation — 2026-11-29, 02:19 UTC

Public7b983b716082664d44831a14002c65f1de071440 pushed, remote equality verified.
Actual Taylor/Stirling/finite residue weights now pass full build7291jobs,
Test and separate review. Six standard3 axiom guards; I1 row reference and
I2 exact factorial-cutoff k=c=Q=2 consumer applied/rechecked. Preparing the
reviewed publication of MomentTaylorWeights/root/Test/status. It proves no
permutation/grid, canonical carry or phase placement. V/M4 incomplete.
No active author/reviewer. Next bounded question: binary residue lifting and
permutation from the actual finite weights, with all parity/cutoff bounds.
Parent preliminary odd-power lemma in `/tmp/pi-m4-grid-lift/OddPowers.lean`
compiles: odd x has x^(4*2^i)=1 mod16*2^i. It is not accepted/reviewed yet.

Latest usable02:15:40.672384Z90%, accountcee2e59cde1858c5/prolite/reset
2026-12-05T21:34:44Z,credits31793.4978140000 unchanged. Additional25block
baseline96% at2026-11-28T23:45:37.194261Z:6used19unused. Original60trial
baseline100% at2026-11-28T21:35:38.146768Z:10used50unused. Reserveguard72%,
ceiling71%; no reset/purchase/credit use. Continue authorized research.
No PR authorized. Preserve unrelated prompt/Frobenius/user edits.

## Live second-block continuation — 2026-11-29, 02:11 UTC

Publica417ef58137ee2f29edea40de4c476536e896f65 pushed, remote equality verified.
Actual finite suffix, refined one-third-margin endpoint bound and initialized
prefix bracket/output interval transfer now pass full build7265jobs and Test.
Seven standard3 axiom guards; separate review no D, I1/I2 applied and focused
recheck passed. Preparing this code/status publication. No actual older-prefix
placement, joint-grid permutation or V/M4 proof. No PR authorized.

Astra5 exact Taylor/Stirling/finite signed-weight packet is frozen in
`/private/tmp/momentbridge.5rXH3r7S/Weights.lean` (f6ff4d702dc624d887fc6da7a97de6c8541e578fe3449387046abd821faf2711),
probe e6972ce01b93f9fbf860dfabf8389d4b4a1e9b358054d8e0bb5b8fc642dd1d4d.
It is compiled but not accepted/reviewed. Parent production-shaped candidate
`/tmp/pi-m4-taylor-production/TaylorWeights.lean` compiles after explicit public
Mathlib imports/definition ordering. Next integrate via root early, audits,
full checks and independent review, then actual grid lifting. No active author;
no reviewer remains active.

Fresh02:08:16.100747Z90%, accountcee2e59cde1858c5/prolite/reset
2026-12-05T21:34:44Z,credits31793.4978140000 unchanged. Additional25block
baseline96% at2026-11-28T23:45:37.194261Z:6used19unused. Original60trial
baseline100% at2026-11-28T21:35:38.146768Z:10used50unused. Reserveguard72%,
ceiling71%; no reset/purchase/credit use. Continue authorized research.

## Live second-block continuation — 2026-11-29, 01:58 UTC

Public25a107fd454a3fe46d45e781db7d456fc1030a4e pushed, remote equality verified.
Signed shifted-tail endpoints and dyadic integral clearing/error decay now
pass full build7263jobs, Test and independent review. Six exact axiom guards
standard3. D1 positive-anchor prose premise and I1 odd-s equality endpoint
audit applied/rechecked. Preparing this reviewed commit; no agent active.
Next root scratch `/tmp/pi-m4-shifted-decay/Suffix.lean` has exact finite
suffix identity and a first modular suffix consumer under compilation.
It is not accepted yet. Joint grid and initialized-phase placement remain open;
V/M4 incomplete. No PR authorized.

Latest usable01:53:11.365151Z91%, accountcee2e59cde1858c5/prolite/reset
2026-12-05T21:34:44Z,credits31793.4978140000 unchanged. Additional25block
baseline96% at2026-11-28T23:45:37.194261Z:5used20unused. Original60trial
baseline100% at2026-11-28T21:35:38.146768Z:9used51unused. Reserveguard72%,
ceiling71%; no reset/purchase/credit use. Continue authorized research.

## Live second-block continuation — 2026-11-29, 01:46 UTC

Cofactor paper pushed8dfc305e9fd240290d15f46dd87d52d1cbd6c16b, remote equality
verified. Full shifted-tail expansion code now passes full build7259jobs and
Test, standard3 axioms; independent review complete. I1 shift-dependent
order-three root consumer and D1 explicit amplified status bound applied and
rechecked. Preparing reviewed commit of new module/root/Test/status records.
Next bounded task: signed endpoint remainders. No actual upper count or visit;
V/M4 incomplete. Separate cofactor paper remains paper-level.

Budget latest verified01:41:27.668610Z91%, sameaccountcee2e59cde1858c5/prolite/
reset2026-12-05T21:34:44Z/credits31793.4978140000. Additional25block96% at
2026-11-28T23:45:37.194261Z:5used20unused. Original60trial100% at
2026-11-28T21:35:38.146768Z:9used51unused. Reserveguard72%,ceiling71%.
No reset/purchase/credit use; continue authorized research, no PR authorized.

## Live second-block continuation — 2026-11-29, 01:42 UTC

Public baseline9d64eb156e5a0cf798f9afacd7c864ceb87c3c1f. New reviewed cofactor
paper ready for publication: finite-scale nonzero entry edits defeat entry-uniform
pair estimates; actual initialized upper count remains open. No active author.
One independent Sol/Medium shifted_expansion_review is active on exact new Lean
expansion/remainder code, root import and Test append. Full build7259jobs and
Test pass exit0; five guarded axiom dependencies standard three only. Signed
endpoint/bracket/grid and actual visits remain unproved in Lean; V/M4 open.

Fresh01:41:27.668610Z meter91%,schema1/exit0/nonstale, sameaccountcee2e59cde1858c5/
prolite/reset2026-12-05T21:34:44Z,credits31793.4978140000 unchanged.
Additional25block baseline96% at2026-11-28T23:45:37.194261Z:5used20unused.
Original60trial baseline100% at2026-11-28T21:35:38.146768Z:9used51unused.
Reserveguard72%,ceiling71%; no reset/purchase/credit use. Continue within scope,
including new bounded signed-endpoint investigation after pending review.
Preserve unrelated changes and earlier handoff content. No PR authorized.

## Second block checkpoint — 2026-11-29, 01:14 UTC

Shifted raw-moment prerequisite is kernel checked and independently reviewed:
all k:Nat,D:Int have the actual convergent four-pole geometric series, finite
binomial formula and integral value, with moments0,1,16D-23. Root export,
expanded source-form and negative-shift audits pass. The odd-order fixture
was added/rechecked from review I1. No defects or blocking questions.
Pinned full build7257jobs and Test exit0, standard three axioms only;
no pin/dependency/trust changes. Full shifted-tail expansion/remainder,
signed suffix/grid and pair-count bounds remain paper-level. V/M4 incomplete.

Sole fresh Astra/Medium actual_pair_bound_astra started01:13UTC on one
actual fixed-order near-return upper inequality,20–30minute checkpoint.
Its fresh interval baseline01:13:54.310762Z is93%,same original account/
prolite/reset2026-12-05T21:34:44Z,credits31793.4978140000 unchanged.
Additional25block baseline96%:3used22unused; original60trial100%:7used53unused.
Reserveguard72%,ceiling71%; preserve the original baselines across chats.
No reset/purchase/credit spending. Continue after this reviewed internal result.

## Second block checkpoint — 2026-11-29, 01:09 UTC

Reviewed signed rational near-return tests quantify a necessary consequence
of actual permanent avoidance: c_w*N^(2-d)/(log N)^2 close signed pairs at
each fixed order. Actual denominators exclude exact coincidences, not near
ones; the missing numerator upper count is explicit. The test is sandwiched
by true-phase return counts at1/N and3/N, not independent samples. A positive
CM rational-period repair passes cubic and fails quartic, losing actual6
exponent/four poles. No actual upper estimate or visit. Exact120tail-enclosure
replay matched; no defects; I1/I2 applied/rechecked, Q1 remains open.

Separate shifted-moment Lean implementation is under fresh independent review:
TailAsymptotics public HasSum helper, new ShiftedTailMoments, root export,
Test guards. Pinned full build7257jobs and Test passed; root expanded-offset
and negative-shift probes passed; only standard three axioms. Code review
is NOT yet accepted, and this paper publication excludes it. The signed
suffix bracket/grid and pair-count estimates remain paper-level. V/M4 open.

Fresh01:09:07.121037Z meter93%,schema1/exit0/nonstale, same original account/
prolite/reset2026-12-05T21:34:44Z,credits31793.4978140000. Additional25block
from96%:3used22unused. Original60trialfrom100%:7used53unused. Astra3
previous94%to93% interval charged1account-wide point including supervisor.
Reserveguard72%,ceiling71%; no reset/purchase/spending-credit use. Continue
within authorized scope after the pending Lean review; no further permission needed.

## Second block checkpoint — 2026-11-29, 00:49 UTC

The actual suffix result is independently reviewed: collective quarter
cancellation with positive small residual, opposite-sided initialized-prefix
bracket, boundary residues, and growing common-output older-prefix grids.
Those samples hit intervals, but restoring their matching tails sends them
ALL to one actual output. Unweighted cancellation does not transfer. The
unique upward comparison of paired canonical rational numerators locates
that output; no actual sign estimate or V is proved. Parent1308 checks
matched, no defects; I1 explicit fixed/growing-grid conditions rechecked.
Q1 signed canonical comparison remains open. No Lean/dependency changes.

Sole fresh Astra/Medium worker canonical_sign_discovery_astra started00:49,
20–30minute checkpoint to seek an actual A-specific signed inequality or a
new consequence of permanent avoidance, avoiding renamed grid/digit extraction.
Its fresh separate baseline00:49:35.174063Z is94%,schema1/exit0/nonstale,
same original account/prolite/reset2026-12-05T21:34:44Z,credits31793.4978140000.
Additional25block96%:2used/23unused; original60trial100%:6used/54unused.
Astra2 previous overlap95% to94% charged1account-wide point including root.
Reserve guard72%,ceiling71%; preserve all baselines. No reset/credit purchase/use.

Continue authorized research after internal checkpoints. Exact V still requires
all intervals and arbitrarily late actual recurrence visits at n+1; corrected
prefix averages or reviewed obstructions do not discharge it. V/M4 incomplete.

## Second block checkpoint — 2026-11-29, 00:34 UTC

The forcing-scale result is independently reviewed. Near-anchor one-edit
comparisons preserve positive O(M^-2) size and state/nearest data, steering
the full sparse window with log-height upper bound O(s^2/log s). A generic
all-phase lower bound matches order, not an actual BBP height lower bound.
Bounded integer changes on the natural raw poles are stable instead. The
actual aligned suffix is integer plus positive o(1), while an adjacent
actual single term has quarter resonance; block cancellation remains open.
Parent1072 checks matched, no defects; I1 height guarantee and I2 termwise
scope clarified/rechecked. Optional primitive witness construction declined
as unnecessary. No Lean change; V/M4 incomplete. Full evidence in review/log.

Sole active worker actual_suffix_aggregate_astra started00:34UTC, one allowed
Astra/Medium20–30minute checkpoint. It tests actual adjacent suffix aggregation
and any joint older-prefix consumer, preserving initialization. Do not accept
progress messages. Its separate fresh interval baseline00:34:25.073628Z is95%,
same account/prolite/reset2026-12-05T21:34:44Z,credits31793.4978140000.
Additional25-point block from96%:1charged/24unused. Original60-point trial
from100%:5charged/55unused. Prior Astra-overlap already charged1point
including supervisor; no pure model accounting. Reserve guard72%,ceiling71%.
No reset/purchase/credit spend. Continue within the authorized block.

## Second block checkpoint — 2026-11-29, 00:22 UTC

The Astra discovery checkpoint is independently reviewed. Actual first-nearest
losses exceeding epsilon*n logarithmically occur only O_epsilon(1) times per
dyadic shell; the simplified proof uses ambient lcm/Chebyshev, not PNT.
It permits infinitely many exceptions. Combined finite comparisons retain
all Q/e/eta and nearly all numerator components while changing the Gaussian
selected window; exactA, polynomial height and forcing-scale size were not
all retained. This is no actual hit or infinite avoiding model. Parent553
checks matched; no defects; I1 elementary rarity and I2 signed transfer/
fixed-target uniformity applied/rechecked. Q1 actual-scale polynomial-height
joint steering remains open. No Lean changes; V/M4 remain incomplete.

Astra/Medium overlap00:06:44Z96%–00:15:22Z95% charges1 account-wide point
including supervisor work. Fresh00:22:07.822793Z remains95%, same original
account/prolite/reset2026-12-05T21:34:44Z,credits31793.4978140000 unchanged.
Additional25-point block baseline96%:1charged/24unused. Original60-point
trial baseline100%:5charged/55unused. New-research reserve guard72%; ceiling
boundary71%. No reset, purchase or spending-credit use. Keep these baselines.

One fresh Sol/Medium worker forcing_scale_window_discovery tests a late edit
near the later dyadic anchor, enforcing O(M^-2) magnitude while steering the
whole sparse admissible set. Its proof/fixtures are pending; do not accept
progress messages as results. Then compare quasipolynomial height with a
properly quantified generic polynomial-height steering claim. Continue within
the authorized block; a generic measure bound would not decide actual phases.

## Second Sol checkpoint — 2026-11-29, 00:07 UTC

Reviewed nearest-loss packing now controls alternative next slots: shared
logarithmic losses are O(log^2 m) on a common close history, so selectable
slots use the prescribed nearest points while retaining the leading raw
shadow horizon. It does not control every externally fixed slot list.
An early split on a prescribed path under a hypothetical cut gap needs
linear cumulative earlier gcd loss. Exact old fixtures refute G=1/G<p,
not asymptotic sublinear loss. Parent replay1663 checks matched. No defects;
I1 common-history/span/envelope bounds clarified and final literal requested
m-1<=b<end<=M checked by parent. Q1 same-error mass remains open. No Lean
change; V/M4 remain incomplete. Full review in the existing review record.

A permitted single Astra/Medium checkpoint began00:06UTC to test actual
large-loss exception counts and an actual canonical-branch consumer. Worker
actual_loss_rigidity_astra owns scratch only;20–30minute reassessment.
Its fresh separate usage baseline00:06:44.539154Z is96%, same original
account/prolite/reset/credits31793.4978140000. Additional25-point block
baseline96% still has0measuredcharged/25unused; original100% trial has
4charged/56unused. Account-wide debit cannot be assigned precisely to a
model. Retain finalization reserve; no reset/purchase/credit spending.

## Second Sol checkpoint — 2026-11-28, 23:59 UTC

The first second-block result has completed independent review: actual quiet
cofactors follow the finite-part path, but the synchronized raw lift includes
an integer correction. Unbounded primes supply arbitrarily many return
indices through lag2m; their actual real placement remains open. Quantitative
one-edit comparisons match quiet p^s data and exact entry floor/denominator
while programming return arcs if sigma+alpha*log16<6. They lose exactA and
its polynomial forcing-height bound at one index; no actual avoidance or V.
See the owner/research-log and full return_lifts_review D/I/Q record. I1/I2
clarifications applied/rechecked, no defects. Parent exact replay7368 checks
matched;38process tests/docs94 passed. No Lean/dependency changes.

Latest fresh meter23:58:57.085020Z: schema1/exit0/nonstale, same original
account/prolite/reset,96% remaining,credits31793.4978140000 unchanged.
Additional25-point block charges0 measured points from96%,25unused;
original60-point trial charges4 from100%,56unused. Keep review reserve.
One active fresh Sol/Medium worker nearest_branch_discovery investigates the
prescribed nearest-entry rule; only scratch ownership, no production edits.
Next discriminator is actual nearest-numerator gcd loss or an early split,
not flexible unit-edit existence. V/M4 remain incomplete; continue research.

## Second Sol block authorized — 2026-11-28, 23:45 UTC

User authorized up to another25 percentage points, including reviews, following
the three ranked leads: actual complementary return phases first, prescribed
nearest-entry erasures second, Gaussian full-predictor placement third.
Fresh baseline2026-11-28T23:45:37.194261Z: schema1,exit0,nonstale,
same account fingerprint cee2e59cde1858c5/prolite/window reset
2026-12-05T21:34:44Z,96% remaining,credits31793.4978140000 unchanged.
Charge this additional block from96%; original trial baseline100% remains
in force (4points already charged,56trial unused). New block ceiling25;
retain at least1 measured point for uncertainty/review/finalization. No planned
credit spend, reset or purchase. Sol/Standard/Medium confirmation persists.
One worker or reviewer active at a time. Current HEAD41be5ae, index empty;
unrelated dirty work preserved. First bounded endpoint: a precise actual-shift
placement candidate, decisive exact counterexample or first unsupported step
for complementary phases at prime-return times. V/M4 remain incomplete.

## First Sol block closeout — 2026-11-28, 23:31 UTC

New research stopped at the23:27 conservative resource guard. All thirteen
paper screens and the first-block retrospective have completed their required
independent Codex review; corrections and D/I/Q dispositions are retained in
`docs/agy-reports/m4-continuation-review.md`. No Lean theorem or unconditional
visit was added. V/M4 remain incomplete. The strongest analytic gain is a
growing-order Gaussian rational predictor whose signed forward error tends
to zero; actual target placement with its required margin remains unproved.

Original fresh baseline:2026-11-28T21:35:38.146768Z, account fingerprint
cee2e59cde1858c5,prolite,weekly reset2026-12-05T21:34:44Z,100% remaining,
credits31793.4978140000. Fresh schema1/exit0/nonstale closeout reading
2026-11-28T23:31:59.372398Z: same account/plan/window,96% remaining and
unchanged credits. Charge4 measured account-wide points; retain1 first-block
point for whole-point uncertainty and finalization under the5-point ceiling.
The60-point trial has56 unused points. Neither ceiling is claimed exhausted;
no reset, purchase or spending-credit use was initiated. Preserve this
baseline across chats. Model/speed selection was user-confirmed; ask the user
when the setting cannot be read rather than infer it from tool visibility.

The thirteenth screen refutes a uniform-from73 three-return spacing claim
at p=73, not an eventual law or V. Parent replay matched101 exact checks.
The retrospective is `docs/retrospectives/retrospective-2026-11-28-m4-sol-block-1.md`.
Baseline pinned `lake build` and `lake env lean Test.lean` passed; no Lean,
pin or dependency changes were introduced. Final scoped publication includes
this closeout, the spacing screen, its log/review and the retrospective;
identify it with `git log -1 -- docs/retrospectives/retrospective-2026-11-28-m4-sol-block-1.md`.
Earlier twelve screens are published throughf9bf98e. Verify final HEAD against
the configured remote after pushing. Preserve unrelated working-tree edits.

Next bounded test: distinguish enough actual return indices from distribution
of their exact complementary phases; test a target-dependent placement claim
or canonical cut-branch constraint. Keep the actual initialization, unbounded
thresholds, interior margins and recurrence index n+1. Count alone does not
supply spacing or a hit. No known hit-producing argument was cut short.
This block ended for its resource reserve, not mathematical difficulty or
M4 acceptance. The trial remains incomplete with its saved unused budget.

## Current continuation — 2026-11-27

**V/M4 remain open.** B1–B3 and conditional B4/P3 remain the checked frontier;
the continuing paper investigations have supplied no new unconditional
visitation theorem. Even infinitely many odd actual carries remains open.
Research continues under the invoked [current prompt](session-prompts.md#current-prompt-m4-universal-visitation)
and [persistence protocol](meta-proof-plan.md#persistence-and-stopping-conditions).
Use Codex subagents for required reviews; Carbon remains stopped. Regular pushes
are authorized under the [standing cadence](../AGENTS.md#remote-publication-cadence).
M5, PRs, new dependencies, installations and permission changes remain outside scope.

Read the [fixed finite column proof](m4-fourier-windows.md#every-fixed-finite-column-sum-is-normal),
then the end of the [research log](research-log.md) and the actual checkout.
Every fixed actual T_M, M>=6, is now 16-normal at paper level. Global unit
survival and sparse late insertions supply a joint discrepancy bound; real
tail control and rational-affine invariance give unscaled normality. No Lean
proof or full classical source-dependency audit is claimed. The bound fails
to provide visits in the growing-M approximation window; that joint early
unscaled estimate remains open. The [prior-work search](m4-fourier-windows.md#prior-work-and-existing-lean-machinery-for-the-fixed-column-result)
found applicable general normality machinery and external Lean proof bodies,
but no exact T_M formalization; originality remains undetermined. Separate
Codex review is not external human peer review. Follow the meta-plan's
[early prior-work checkpoint](meta-proof-plan.md#prior-work-when-a-direction-changes)
when a direction changes. The [coherent profile test](m4-generating-functions.md#coherent-seeds-can-preserve-every-forward-denominator)
also retains every forward denominator for certain changed seeds. A
[common-hole finiteness theorem](m4-generating-functions.md#fixed-odd-prime-support-limits-a-common-hole-family)
would need an infinite bounded seed family in one fixed rationally scaled odd
localization that actual avoidance has not supplied. [Symbolic pumping](m4-generating-functions.md#symbolic-pumping-produces-the-wrong-arithmetic-witnesses)
gives rational phases requiring irrational BBP seeds; finite tail-preserving
edits give an infinite dyadic family not contained in any single fixed
rationally scaled odd localization. [Point counting](m4-generating-functions.md#definable-point-counting-does-not-exclude-the-actual-samples)
also leaves a precise height/domain gap. The [exact integer branch](m4-fourier-windows.md#the-zero-branch-and-what-the-scaled-projection-loses)
retains zero initialization but still lacks early target-cell visits. Complete
projected correlations lose that branch; dropping integral insertions or rounding
the forcing fails the specified tests. The [signed-tail comparison](m4-fourier-windows.md#signed-cutoff-tails-and-their-full-prefix-comparison)
gives a later circular window for selected cutoffs, but the full actual rational
prefix already reaches that scale at every anchor. Its fixed rational correction
reaches still farther. Selected geometric anchors also fail the tested small
linear-recurrence representation. Further approximation or profile refinement
requires a distinct real-visitation consumer. The [actual short-difference test](m4-crt-phase.md#short-ordinary-differences-retain-an-exponential-denominator)
retains exponentially large denominators even at the stated growing depths;
the exact prime-activation complement also cancels the leading local kicks.
An applicable signed character estimate for this coupled state remains missing.
The [Chang/Wu--Xi contract check](m4-crt-phase.md#two-smooth-modulus-source-contracts-do-not-supply-the-phase-estimate)
retains the actual finite-field zero-constant representation but finds specific
phase, conductor and length gaps in those direct source transfers.
The [selected actual-denominator grids](m4-prime-compression.md#explicit-actual-denominators-with-fine-complete-period-grids)
give arbitrarily fine complete-period covering at explicit actual anchors.
Their constructed traversal is too late for the ordinary or natural-correction
absolute shadow windows; the actual early numerator remains uncontrolled.
The [rational-affine visitation component](m4-generating-functions.md#lean-formalization-of-rational-affine-late-visitation)
is now kernel checked, independently reviewed and published. Its exact
all-interval/all-threshold equivalence includes negative rational multipliers;
the library-root audit also consumes the actual BBP pure entry phase
e+bbpTail N. The [forced-entry extension](m4-generating-functions.md#lean-transfer-for-exact-forced-entries)
is also kernel checked and independently reviewed, retaining the exact future
recurrence and both vanishing-error directions; publication evidence is in the log.
Neither component supplies a visitation premise or formalizes the full
fixed-column normality argument.
The [dyadic modular comparison](m4-fourier-windows.md#dyadic-anchors-give-later-modular-shadow-blocks)
is independently reviewed at paper level. Exact integer cancellation gives
separated comparison blocks at N=2^s, extending to shifts of order s^2/log(s),
with an explicit error tending to zero. The remaining consumer requires actual
frozen-prefix target hits inside those blocks. The separately reviewed
[nearby-anchor extension](m4-fourier-windows.md#compatible-fine-grids-at-nearby-dyadic-anchors)
gives arbitrarily large dyadic anchors with both fine complete grids and the
shadow blocks. Complete-period covering still does not locate a hit within
the blocks. The [arithmetic grid bridge](m4-fourier-windows.md#lean-formalization-of-the-nearby-dyadic-grid)
now has a kernel-checked implementation with root export and exact audits;
independent code review is complete. The
[actual analytic core](m4-fourier-windows.md#lean-formalization-of-the-actual-tail-expansion)
is kernel checked and reviewed. The [full comparison](m4-fourier-windows.md#lean-formalization-of-the-full-comparison)
is kernel checked with all original shadow estimates, nonvacuity, one common
grid anchor and the exact finite hit transfer; separate production review is
complete. No component supplies the explicitly retained selected-time hit.
The [existing rational comparison](m4-fourier-windows.md#both-resources-alone-do-not-supply-selected-target-hits)
shows that the combined resources alone do not supply the missing target hits.
The log owns bounds and outcomes;
this entry is not a second live status ledger.

For the immediate failure record, follow the relevant mathematical owner:

- [Rational forcing](m4-rational-forcing.md): changed-seed comparisons,
  exceptional fine returns, and the absent fixed divisible integer.
- [Generating functions](m4-generating-functions.md): natural boundaries,
  interpolation limits, finite-word entry freedom, and the absence of a
  parity-to-continuation implication; full forward profiles do not select zero,
  and symbolic edits do not supply the required bounded seed family in a fixed
  rationally scaled odd localization. The natural prefix exponentials and
  actual bounded carry tails also fail the tested Dwork/Dold integrality
  criteria; a different integral object would still need to retain the path.
- [Two-adic reflection](m4-two-adic-reflection.md): the exact raw graph and
  zero anchor have not supplied a real-cell visitation estimate. Prime time
  dilation does not supply the missing independent scalar action.
- [Logarithmic constraints](m4-logarithmic-constraints.md): the original
  pole-space uniqueness and p-adic period selectors give no real visit.
  [Bernoulli-convolution dimension](m4-logarithmic-constraints.md#a-solved-dimension-problem-does-not-transfer-to-the-fixed-orbit)
  at pi/4 does not control the orbit of pi; an explicit avoiding comparison
  already separates those objects. [Finite-state languages do not make the
  selected history automatic](m4-generating-functions.md#why-a-natural-boundary-does-not-supply-visits).
- [Language auxiliaries](m4-language-auxiliaries.md) and
  [positive certificates](m4-positive-certificates.md): local selectors and
  generic capacity estimates lose actual-history information.
- [Prime compression](m4-prime-compression.md): the real matching estimate
  needed by the qualitative density theorem remains unproved.
- [Arithmetic windows](m4-fourier-windows.md): normal prime-power columns
  can cancel in general, but actual joint unit survival proves fixed finite
  T_M normality. Bounded early orbit pieces and a growing inverse multiplier
  still obstruct the supplied estimates at the scale needed for pi. The zero
  branch recurrence, the 137-pole test and rounded-forcing tail failure identify
  information a stronger real-visitation argument must retain.
- [Transforms and periods](m4-transforms-and-periods.md): disk dissection
  cancels pi; fixed-frequency asymptotics do not control the remaining tail.
- [Approximation interfaces](m4-approximation-interfaces.md): AGM unit norms,
  improved degree/precision and exact sign identities still lack late visits;
  finite-window perturbations lose exact initialization and conjugate bounds.
  The [arctangent comparison](m4-approximation-interfaces.md#arctangent-convergents-and-a-partial-period-obstruction)
  proves superpolynomial full periods on a fixed index set meeting every
  sufficiently large adjacent pair, exceeding the linear shadow window there.
  It leaves early word locations and complementary indices unresolved.
- [Logarithmic determinant source](#carry-density-and-source-bridges--2026-11-27-utc):
  the September 2026 exponent-two preprint was already screened; its selected
  mechanism needs exceptional approximations not supplied by word avoidance.

Small-type interpolation was matched to archived failures before redevelopment;
the rational-entry paper bridge now has the scoped formal component above.
A new inquiry must identify its changed hypothesis or consumer. Do not
interpret a completed review, a partial local
commit, or the next individual cycle bound as M4 acceptance or a stopping point.

The dated sections below retain historical evidence and incoming links. Their
checkout counts and pending-review statements describe their dates, not the
current tree. The initial stopping proposals were superseded by the
[persistence follow-up](#persistence-follow-up--2026-11-26).

## Baseline and authorized endpoint

Started at `b7c3bca2af60c2ea8d2a8bf06c086709a79fd15f` on
`feature/attempt-09-b4`; created `feature/m4-universal-visitation` from that
checkout. The index was empty. Unrelated Obsidian workspace/hotkeys, notes and
papers are preserved. The invoked prompt authorizes all M4 research, necessary
formalization, reviews and local commits; it excludes M5 assembly, push and PR.

**M4 incomplete: the unconditional visitation theorem was not proved.**
The bounded stopping outcome is a reviewed obstruction, not milestone acceptance.
No production Lean, audit, pin, dependency, permission or tool configuration is
changed. The strongest new kernel result is a diagnostic counterexample to a
generic proposed mechanism, not a theorem about BBP visitation.

## Contracts and indexing

The [unchanged target and bounded sequence](proof-plan.md#m4-research-sequence--2026-11-26)
require all `0 ≤ a < b ≤ 1`, all natural `N`, and a visit of
`bbpRecurrence (n+1)` for some `n ≥ N`. Its initialization is zero. No
conditional, finite-search, density or normality assumption can discharge V.
The exact B2 bridge matches recurrence `n+1` with orbit `n`; the source's
one-based forcing `A(m-1)` instead represents `theta=pi/16`.

[The argument assessment](m4-visitation-obstruction.md) records the source
contracts, three avoidance candidates, two recovery candidates, exact models,
and first unsupported implications. The proof frontier for π remains B1–B3
and conditional B4/P3. Source theorem extraction and paper mathematics are
distinguished from local kernel checking.

## Acceptance evidence and limitations

This checklist tracks the authorized partial handoff; the first item blocks
M4 acceptance regardless of the documentation/review result.

- [ ] Unconditional V, export, axiom guard, boundary instantiations and its
  unconditional B4 consumer: unavailable because the central mathematics is open.
- [x] Baseline and final Lean `4.37.0-rc1`, `lake build` (7205 jobs),
  `lake env lean Test.lean`, and `git diff --check`: exit 0.
- [x] Source translation and exact countermodel probes: parent compilation
  exits 0; no warnings in final versions; only the three permitted axioms.
- [x] Offline process tests (38), documentation checker (68 tracked Markdown
  files), working/staged whitespace, and exact owned staging: exit 0 (initial
  ten-file review, eleven files after the minor entry-link improvement).
- [x] Carbon High criticism/full task-owned-diff review completed: no defects
  or open review questions; both nonblocking documentation improvements applied.
- [x] Local research commit and post-commit necessity inspection; no publication.

The source probe `/tmp/pi-m4-source-probe.lean`, SHA-256
`0e68e22a8857dbc1eec41618c03093ced766e5e3096770129a3137435e082c7e`, checks
`M4SourceProbe.coeff_rational_form`, `shifted_irrational`, and `orbit_index`.
The immutable model probe `/tmp/pi-m4-avoidance-probe-final.lean`, SHA-256
`1104b7bdde856a4fbfdf035d262dc7eb453e0dbcc41e1fbf51c8dc74bd74dc25`, checks
`M4AvoidanceProbe.initial`, `recurrence`, `avoids`, `forcing_pos`,
`t_tendsto`, `forcing_tendsto`, and `not_visitation`. The
[review report](agy-reports/m4-review.md#diagnostic-contract-inventory) retains
their exact definitions and principal signatures; the temporary packet retains
complete proof bodies. The model has forcing `16/(8*n+1)^2-1/(8*n+9)^2` and orbit
`1-1/(8*n+1)^2`; it permanently misses `(0,1/2)`.
Every printed axiom list is exactly `propext`, `Classical.choice`, `Quot.sound`.
These scratch probes are not production exports or additions to `Test.lean`.

One parent probe first used the wrong namespace `Real.irrational_pi`; pinned
source showed the root declaration `irrational_pi`, and the corrected probe
passed. One worker probe needed an explicit function shape under `Tendsto`.
Failed versions are discarded evidence, not proofs. Native search reported
an unavailable symbol index; source search and shell Lean supplied the fallback.
The adapted search/proof skills supported these checks. The argument/source
skills supplied same-session criticism, not independent certification.

[The Carbon report](agy-reports/m4-review.md) owns exact scope/hash, model,
conversation, guide coverage, captures/logs, findings and dispositions.
The single successful invocation took 831.263 seconds CLI runtime (856.972
seconds through the final caller capture); no retry or capture loss occurred.
The review reconstructed the mathematical arguments and inspected source/code;
kernel executions and external-source readings remained caller receipts.
Its two improvements retain exact diagnostic contracts/hashes and align the
second entry link. Neither changes a proof or mathematical claim. Final review
receipts and these minor documentation edits receive caller checks; no
substantive fix requires another Carbon invocation.
No substantial downstream proof block was implemented, so the full-diff
mathematical review also scrutinizes the central argument assessment.
Temporary `/tmp` probes/captures may disappear. Primary PDF text was read;
usable PDF screenshots were unavailable. No clean rebuild, remote CI,
exhaustive literature search or productivity comparison is claimed.

## Local commit and necessity inspection

Research commit: `7cc5bd38e45315348aa7580ee83f68011971f025`, local only on
`feature/m4-universal-visitation`. No push or PR was performed. This factual
handoff receipt is a separate documentation commit, identifiable with
`git log -1 --format=%H -- docs/m4-handoff.md`.

Inspected the committed eleven-file scope and matched every postimage to the
reviewed/checked working content. The assessment preserves failed arguments
and their precise separating examples; the plan owns the contract and bounds;
the blueprint owns dependency status; the log, retrospective, review and
handoff own their distinct evidence roles. Entry pages contain links, not a
second roadmap. No production helper, theorem wrapper, modular-sum machinery
or duplicate proof API was introduced. No justified substantive simplification
was found, so no proof follow-up or empty commit was made.

Final documentation (68 files), working/staged whitespace, exact owned scope,
and protected-source preservation checks passed. Archived prompts are unchanged.
The eleven unrelated files in the preservation snapshot remain unchanged;
the original Obsidian/notes/papers work stays unstaged. Final factual receipts
receive documentation and whitespace checks; unchanged Lean needs no further
build or substantive-fix review.

## Restart and remaining obligations

**First missing step:** exclude an infinite proper avoidance/limit set for
this particular rational-function BBP forcing, or prove its weak dichotomy.
The rational-or-dense dichotomy is not refuted by the rational countermodel;
the transcendental perturbation loses fixed rational-function forcing.
Maximal complexity and residue coverage restate the missing burden. The
Thue–Morse example prevents a generic rational-approximation argument.

B4 retains vanishing error and arbitrarily late visits; B3 supplies only the
former for `bbpTail`. P3 retains open-interval visits. V, Hπ, T and π
disjunctivity remain unproved. Source finite-limit arguments are not exported
as new Lean theorems, and no missing hypothesis is hidden in a wrapper.

Suspend the tested generic routes after bounded recovery. A useful restart
needs a concrete BBP-specific estimate or applicable theorem that survives
the recorded countermodels and changes the missing implication. No justified
such test emerged in this cycle; this is a limit of the attempt, not proof of
impossibility. The [retrospective](retrospectives/retrospective-2026-11-26-m4.md)
records the decision. No process-policy rewrite is warranted by these results.

Read the [current entry](proof-attempt-session-prompt.md),
[proof plan](proof-plan.md), [blueprint](proof-blueprint.md) and
[research log](research-log.md), then verify the actual checkout. The current
prompt remains M4 with this restart pointer; M5 has not begun.

## Persistence follow-up — 2026-11-26

The user reaffirmed continued M4 work and requested durable instructions against
premature stopping. The earlier decision to end after agent-selected cycle
bounds was not forced by permissions or an observed execution limit. It fell
short of that persistence instruction. The negative mathematical results stand;
they do not exhaust the authorized research.

The [current prompt](session-prompts.md#current-prompt-m4-universal-visitation)
and [persistence protocol](meta-proof-plan.md#persistence-and-stopping-conditions)
now require another bounded investigation or discovery cycle after an
unsuccessful route. A new estimate is something to seek, not a prerequisite
for resuming. At a real interruption, preserve the next investigable question
and actual stopping cause. M4 acceptance, theorem contracts, indices, trust
rules, tool retry limits and M5 exclusion are unchanged.

This process correction starts at `b20e1b34f08e73ce16389637ebcf52700b8f452a` on
`feature/m4-universal-visitation`, with unrelated Obsidian/notes/papers preserved.
The [process retrospective](retrospectives/retrospective-2026-11-26-m4-persistence.md)
records the lesson; the [review report](agy-reports/m4-persistence-review.md)
owns correction-scope validation and review receipts. No new V proof is claimed.

The correction is committed locally as
`dacbd3c0ce44313afe405d8efdccdcbbe6dfe2a9`; no push or PR was performed.
Post-commit necessity inspection found no unneeded proof/tool infrastructure or
substantive simplification. The report records complete subagent review, the
user-directed Carbon stop, checks and the separate factual receipt commit.
This checkpoint does not end M4 research.

## Continued research checkpoint — 2026-11-26

Baseline `050e025aa6d1b4f65fb268add815d388255abebc`; branch remains
`feature/m4-universal-visitation`. The user directed continued proof work while
away and replacement of Carbon with Codex reviewers. The process correction
was followed by further mathematical cycles, with failed approaches changed
at their checkpoints. This is a partial research checkpoint, not a stopping
decision or M4 acceptance.

The exact V statement, initialization and recurrence/orbit offset are unchanged.
B1–B3 and conditional B4/P3 remain the checked frontier. V and its unconditional
B4 consumer remain missing; Hπ, T and final-conjecture assembly are still open.
No production Lean, audit, dependency, pin, permission or tool configuration
changed. M5, push and PR remain outside the invoked scope.

New evidence is retained in three assessments:

- [Rational forcing](m4-rational-forcing.md): a stronger avoiding model defeats
  the proposed non-coboundary/simple-pole shortcut; null-series changes expose
  representation-dependent features. G-function source hypotheses and a
  separate repetition counterexample prevent an unsupported visitation inference.
- [Arithmetic windows](m4-fourier-windows.md): a concrete fixed-modulus theorem
  needs windows unavailable from the BBP freezing estimate. Every fixed rational
  tail correction retains a finite nonzero algebraic error; a source-dependent
  PNT argument gives exponential corrected odd denominators at every large anchor.
- [Auxiliary products](m4-auxiliary-products.md): a valid interval detector does
  not overcome the height cost of separate factors. Two-prefix resultants remove
  a scale but eliminate the pi-specific information as well.

The universal new claims in those notes are paper mathematics. The parent
inspected and reran their exact-rational checkers, all exit 0. The small pinned
Dirichlet specialization also compiled with only the three allowed axioms; it
does not formalize the PNT or denominator/asymptotic arguments. Baseline Lean
build and Test.lean audits passed on the unchanged production sources.
The [continuation review](agy-reports/m4-continuation-review.md) owns review
scope, dispositions, final documentation checks and the local checkpoint receipt.
Verify current Git state rather than treating this dated snapshot as live status.
Unrelated Obsidian configuration, notes and papers remain outside the work.

**Continuation question at this checkpoint:** investigate the generating
functions of the actual recurrence and integer carries. Derive their exact
identity, inspect a precise natural-boundary theorem, and test whether interval
avoidance adds any analytic restriction that rational BBP forcing can contradict.
Do not assume carries are ordinary digits, that a forbidden word makes a sequence
automatic, or that an analytic forcing makes the solution D-finite. The first
endpoint is the actual analytic consequence and a separating model or an exact
remaining bridge. This investigation is already authorized and underway;
the user need not supply a new estimate or renew permission. Consult the latest
research-log entry for subsequent findings before resuming.

Local research checkpoint: `052234d83834b898125f0a9f9223572975526576`, seven
documentation paths, with complete independent subagent review. The four
arithmetic checkers, scratch Dirichlet compilation, 38 offline tests, 74-file
documentation check and working/staged whitespace checks passed. Post-commit
necessity/scope inspection found no unneeded API or substantive simplification;
unrelated work remains preserved. The separate factual receipt is identified
in the review report. Nothing was pushed and no PR was opened. Research
continued immediately with the generating-function and carry-interface inquiry.

## Generating and phase checkpoint — 2026-11-26

After local receipt `7b73048`, the
[generating-function assessment](m4-generating-functions.md) records actual
carry/recurrence natural boundaries, a sharp generic phase-correction estimate,
and the failure of null-family horizon averaging to select a fixed visiting
orbit. A scratch Lean probe verifies the actual carry's finite alphabet and
weighted sum pi through the library root. The analytic and probability arguments
are paper mathematics; no new production export or V theorem exists.

The current investigations test the original four-pole rational nullspace and
a separate pi-specific arithmetic connection. Their bounds require reassessment,
not stopping. Consult the latest research-log entry and checkout for subsequent
results. Its separate independent subagent review completed with no findings;
the scratch compilation, exact checkers, 38 process tests, 75-file documentation
check and whitespace checks passed. The review report retains full scope and
evidence limitations. No Carbon, push or PR was performed.

## Arithmetic-cost checkpoint — 2026-11-26

From local baseline `9b6ca1b`, the
[logarithmic assessment](m4-logarithmic-constraints.md) determines the original
four-pole kernel and the full eight-pole kernel, showing uniqueness after
retaining O(n^-2) decay. Its first independent review found no defect; the
one source-notation clarification was applied. The
[approximation assessment](m4-approximation-interfaces.md) retains the precise
polynomial height/value costs, holonomy applicability failures, and the missing
independent radix action. The
[Fourier extension](m4-fourier-windows.md#growing-order-corrections-a-uniform-obstruction)
now handles every finite natural truncation order, even when growing with n:
its prime denominator product survives and its absolute real-shadowing window
is at most n+O(log n). No modular cancellation conclusion follows.

These universal results are paper mathematics with source dependencies and
exact arithmetic sanity checks; no new Lean export, axiom audit or V theorem
is claimed. Combined checkpoint review and its focused follow-up are complete;
all review recommendations are resolved. Documentation and whitespace checks
passed, alongside the 38 offline process tests. The review report owns their
receipts. Unrelated work is
preserved, and no Carbon, push or PR is authorized by this checkpoint.

The specified dihedral pullback test is complete: its mod-eight regrouping is
the earlier arctangent representation plus an endpoint correction, and its
primitive denominator retains an exponential odd cost. Continuation seeks a
pi-specific prefix coupling and an exact tail transform suggested by dyadic
coefficients; read subsequent research-log entries before repeating either.
The log states each finite endpoint. A failed test changes the next
inquiry; it does not end M4. The accepted frontier remains B1–B3 and conditional
B4/P3; V, Hpi, T and M5 assembly remain open under the unchanged contracts.

## Transform/period checkpoint — 2026-11-26

The arithmetic-cost checkpoint is committed locally as `b102ab3`; its exact
scope, validation, review and post-commit inspection are recorded in the
continuation review. No publication occurred. Subsequent work is in the
[transform/period assessment](m4-transforms-and-periods.md): exact tail
coefficients and poles, a separating avoiding model, a genuine Wallis
rational-period application with its short-prefix mismatch, and an elementary
full-three-phase countertest. The actual Wallis numerator is a power of two;
that global property plus its full local phase uniquely determines it. None
of these facts supplies the missing word-distribution estimate.

These new results are paper mathematics with parent-inspected exact checkers
and primary source pages. Initial independent review found one source-contract
endpoint defect, now repaired and cleared in focused follow-up. The fresh test of
reciprocal series is also complete: inversion retains an exponential odd denominator,
and its finer congruence controls a seed-period ending whose useful alignment
is unproved. Long's single-prime supercongruence applies, but its extracted
arithmetic alone fails the proposed period/initial-window consumer. The combined
prime-window test is also complete: its full precision plus known low bits
still admits all-five prefixes through the transfer ceiling. Current meta-plan
recovery seeks a positive lemma retaining exact dependence across approximation
anchors; consult the subsequent log before repeating a completed test. No production
Lean, axiom audit, dependency or pin changed. V/M4 remain incomplete, and this
internal checkpoint does not stop the authorized research.

## Positive-transform recovery — 2026-11-26

The transform/period checkpoint is committed locally as `5b431a3`; exact
four-path and protected-source post-commit checks passed. No push or PR.
Fresh-context recovery then produced the
[positive Catalan transform](m4-catalan-transforms.md), its exact block identity
and a rational enclosure consumer. The parent extended it to arbitrary order
and recognized the resulting family in Guillera's published WZ formulas.
Both the order-one and growing-order exact checkers passed.

The new uniform accuracy/height bound shows that growing cancellation order
still cannot transfer a complete-period occurrence guarantee through the
shared prefix. Its best exponential ratio matches the already assessed M=12
series. Independent review is complete with no mathematical defect; its one
navigation improvement was applied. No new Lean theorem or V is claimed.
Further acceleration alone is suspended as a mechanism. Continuation must
seek an estimate for actual modular positions or change the avoidance argument;
consult the latest research log rather than repeat the completed family test.

## Finite-data assessment — 2026-11-26

The positive-transform checkpoint is committed locally as `1bb8bff`, with
all four reviewed paths and unchanged protected sources verified after commit.
The later [rational-forcing additions](m4-rational-forcing.md) close the stated
G-function rescaling test and extend the fixed-multiplier separating bound.
A separate construction matches every prescribed finite BBP tail jet and the
actual first coefficient with a rational avoiding model. The latter loses
irrationality and the exact four-pole function; it does not refute V or weak
dichotomy. Parent exact checks passed and sketch review accepted the construction;
combined changed-file review is complete after a kernel-notation correction.
No new production Lean or V exists.

The active changed question asks whether an actual auxiliary integer residual
can use forbidden-word transitions, with coefficient height and analytic error
both accounted for. Read the subsequent log before repeating completed source,
period or tail-jet tests. This is ongoing discovery under the unchanged M4
acceptance boundary, with no Carbon, push or PR.

## Pade residual assessment — 2026-11-26

The finite-data checkpoint is committed locally as `1dba613`; its five-path
scope, empty index and unchanged protected sources were verified after commit.
The [Pade assessment](m4-pade-residues.md) now supplies an actual digit-sensitive
residual gain and quantifies why its chosen symmetric consumer fails. It also
proves the exact point-evaluation freedom and its height cost, keeping zero
interpolation residuals separate from valid nonzero witnesses. Parent exact
checks passed; independent changed-file review is complete, with its parameter
domain clarification applied. V remains open.

Evaluated cancellation and signed remainder dependence remain possible
questions, without an established estimate. A fresh-context recovery pass is
attempting a positive lemma using exact structure beyond the failed-route map;
its bound and precise output belong in the research log. Completing these
internal diagnostics does not end M4 or authorize M5 assembly.

## Signed-evaluation assessment — 2026-11-26

The Pade checkpoint is committed locally as `01ec415`; exact reviewed paths,
empty index and protected sources were verified after commit. The subsequent
[signed-evaluation assessment](m4-signed-evaluation.md) supplies a rigorous signed
interface, an exact rational derivative, primitive evaluation classification
and a height/denominator tradeoff. The original residue certificate remains
insufficient even with sign information when only the tail interval is used.
Parent exact checks passed; independent review is complete with no D/I/Q items. No Lean export,
unconditional visit or M4 acceptance exists.

The new inquiry uses backward 2-adic interpolation of the actual rational
coefficient. Its first paper invariant and an analytic avoiding-model test
are ongoing and outside this checkpoint's mathematical scope. The research log
owns their bounds and next questions. No Carbon, push or PR has occurred.

## 2-adic assessment — 2026-11-26

The signed-evaluation checkpoint is committed locally as `d53f350`; all five
reviewed paths, empty index and unchanged protected sources were verified.
The [new actual invariant](m4-two-adic-reflection.md) proves a zero reflected
anchor and exact residue permutations of rational BBP prefixes. The companion
[models](m4-two-adic-models.md) show why those properties alone still cannot
supply real interval visits, preserving the stronger analytic model's losses
of rational forcing, polynomial coefficient height and negative rational values.
Parent exact checks passed; independent changed-file review is complete after
restricting the binomial vanishing statement to nonnegative prior inputs.

The active question is a local/global character comparison using the actual
four-pole formula to control odd-denominator factors. Its estimate is not yet
available. V, Hpi, T and M4 remain open; no production Lean was changed and M5
is excluded. This checkpoint does not terminate the ongoing research.

## Forward-branch assessment — 2026-11-26

The initial 2-adic checkpoint is committed locally as `906eff1`, with exact
six-path scope, empty index and protected sources verified. The subsequent
extensions strengthen the countertest to all algebraic BBP tail terms and
derive exact local/global character factors. An actual negative-branch
calculation shows why a distribution transfer must use the forward direction.
The [model](m4-two-adic-models.md#one-analytic-model-matching-every-algebraic-bbp-tail-term)
and [character](m4-two-adic-reflection.md#7-exact-real-characters-and-the-missing-odd-correction)
extensions have successful parent exact checks; combined independent review
is complete with all three wording clarifications resolved. No production Lean
or unconditional V is added.

A fresh-context recovery is examining a finite-cylinder consumer using global
rational forcing and forward iteration. The completed diagnostics must not be
repeated as if they supplied that consumer. Research remains authorized and
ongoing, with V/Hpi/T/M4 open and no push, PR or M5 assembly.

## Forward arithmetic assessment — 2026-11-26

The previous extensions are committed locally as `823844e`, with exact reviewed
scope, empty index and protected sources verified after commit. The new
[joint polynomial note](m4-forward-polynomials.md) proves an arithmetic
restriction on nonconstant forward expressions and identifies the floor
inequalities as the information lost by polynomial carry equations. The
[prime-compression note](m4-prime-compression.md) proves the actual reduced
denominator asymptotic log q_n=6n+o(n) at paper level. Its primitive evaluation
corollary closes only the specified degree-two interval/modulus argument in
the stated height range, with nonconvex and joint information left open.

Parent exact runs, paper reconstruction and PNT source-page inspection passed;
combined independent review completed with the stale summary pointer corrected.
No production Lean, audit, pin or
dependency changed. The [review record](agy-reports/m4-continuation-review.md)
owns exact scope, hashes and dispositions. Unrelated Obsidian/notes/papers
remain preserved; no push or PR occurred.

The ongoing bounded inquiry tests whether two primitive signed residuals with
one shared omitted-digit tail provide a stronger joint constraint. It must
retain their correlations and coefficient costs. The research log owns the
bound and outcome. This is an internal checkpoint, not an interruption or
acceptance: the unconditional V theorem, Hpi, T and M4 remain open; M5 is excluded.

## Shared-tail assessment — 2026-11-26

The forward arithmetic checkpoint is committed locally as `1e079c1`; exact
six-path scope, empty index and unchanged protected sources were verified.
The [shared-tail note](m4-shared-residuals.md) proves the pair's common-factor
constraint and constructs a conditioned triple with primitive gcd one and
heights exp(2L+o(L)). This is a positive removal of the false-grid obstruction,
with actual numerator dependence and full prime-power precision retained.
It leaves uniform separation from the nonconvex forbidden tail unproved.

The [prime-compression extension](m4-prime-compression.md#the-actual-backward-branch-has-a-different-exponent)
shows that the concentrating negative branch has exponent 29/5 rather than 6,
caused by an exact cancellation strip. Scalar exponent 6 alone still admits
an analytic avoiding model; no distribution criterion follows from the exponent.
Parent exact runs and paper reconstruction passed; combined independent review
completed with no D/I/Q items. The existing review record owns exact scope and
evidence limits.

A fresh-context analytic sampling investigation is ongoing under the meta-plan;
its bound and actual output belong in the research log. The established failed
second-action and generating-function arguments must not be repeated unchanged.
No production Lean, audit, dependency, pin or trust change has occurred. V, Hpi,
T and M4 remain open, M5 is excluded, and no push or PR was made. This checkpoint
continues the authorized research rather than ending it.

## Sampling assessment — 2026-11-26

The shared-tail and negative-branch checkpoint is committed locally as
`bea51f5`; exact six-path scope, empty index and unchanged protected sources
were verified after commit. The subsequent
[sampling extension](m4-generating-functions.md#analytic-sampling-finite-differences-and-the-complementary-phase)
locates a strict interpolation-growth obstruction at the floor operation.
The exact Newton transform supplies no original-cylinder transfer, and prime
removal leaves the complementary expanding recurrence and its actual entry
phase intact. Parent reconstruction, exact checks and source-page inspection
passed; independent changed-file review completed with no D/I/Q items.

The entry countertest constructs a finite avoiding block preserving the actual
initial denominator and floor, complete prime component and high dyadic
precision. It changes the entry and loses global zero initialization, so it
does not refute V or describe the actual orbit. This follow-up is included in
the completed review. A separate bounded Mellin/Poisson connection tests
pi-specific real transforms and their phase dependence. The research log owns
the bound and outcome;
the review record owns scope, evidence and limitations. No production Lean,
audit, dependency or pin changed. V/Hpi/T/M4 remain open, M5 is excluded, and
all commits remain local with no push or PR. Research continues.

## Transform and conjugate-state assessment — 2026-11-26

The sampling/entry checkpoint is committed locally as `a155027`; its exact
five paths, empty index and unchanged protected sources were verified. The
separate [transform assessment](m4-transform-phases.md) identifies a concrete
finite-frequency bound sufficient for the exact V contract. The bound remains
unproved. Mellin reflection, with residues and boundary branches retained,
counts floor(pi*16^n) again. Gaussian inversion does not transfer full-lattice
cancellation to the selected powers of four, and its prefactor is offset by
the dual length. The follow-up tests finite Fourier extraction costs explicitly.

The [conjugate-state extension](m4-prime-compression.md#the-alternate-state-is-a-reflected-real-phase)
proves sum Ahat(n)/16^n=-pi and Shat_n=-S_n+U_n with
0<U_n<1/(16n+18). It retains exact local state swaps and endpoint corrections.
The two phases are asymptotically inverse; paired entry perturbations preserve
their null sum while losing individual global initialization. This closes a
candidate independence inference, not V. Parent reconstruction and both exact
checker replays passed; independent review completed after two domain repairs
and an endpoint clarification. The review record retains every disposition.

The fresh meta-plan pass tests whether a variable rational telescoper can
cancel selected anchor denominators at a useful real error and height cost,
while preserving the weighted constant and zero initialization. Its finite
bound and actual outcome belong in the log. This is a test, not an assumed
route to visits. No Lean, audits, dependencies, pins or trust assumptions changed.
V/Hpi/T/M4 remain open; M5 is excluded. No push or PR occurred. Work continues.

## Gauge and Gauss assessment — 2026-11-26

The transform/conjugate checkpoint is committed locally as `623d1bf`; exact
six-path scope, empty index and unchanged protected sources were verified.
The [rational correction assessment](m4-null-gauges.md) constructs arbitrary
finite rational blocks while preserving pi and zero initialization. It changes
the forcing and supplies no uniform real shadow. Even small circular shadowing
requires exponentially accurate approximation of the original initialized phase.
Root counting across consecutive states gives a degree/content tradeoff;
uniform fixed-scale prime survival strengthens the combined content-and-seed
cost to exponent 6 for sublinear denominator degree. Finite p=19 cancellation
shows why the eventual uniformity hypothesis matters.

The [Gauss extension](m4-transform-phases.md#absolute-gauss-completion-cannot-help-at-odd-squarefree-moduli)
proves that absolute completion costs at least the trivial bound for every
odd squarefree effective modulus, including aliased geometric masks. It
retains prime-power counterexamples, even-modulus exceptions and the weakening
of the irrationality-measure bound when block starts move. The
[antisymmetric extension](m4-prime-compression.md#the-antisymmetric-sign-does-not-determine-the-real-crt-phase)
identifies a pure arctangent kernel and its prime sign, while preserving the
full CRT phase and division-by-two ambiguity. Its same-kernel backward branch
still concentrates at zero; prime signs alone cannot give the needed estimate.

Parent reconstructions, all exact checker replays and source-page inspection
passed. The original evidence is retained with the integer-square-root and
degree-zero clarifications. Independent combined review completed with no
D/I/Q items. The next
bounded arithmetic test lifts compression to p^2 and asks whether the actual
regular cofactor shortens or keeps a full-length endpoint sum. A finite lift
at one prime would still not settle the real phase. The log owns its bound
and outcome. V/Hpi/T/M4 remain open, M5 is excluded, and no Lean, audit,
dependency, pin or trust change occurred. All commits are local; no push or PR.

## Prime-square assessment — 2026-11-26

The gauge/Gauss/antisymmetric checkpoint is committed locally as `804138d`;
exact seven-path scope, empty index and unchanged protected sources were
verified. The subsequent [prime-square calculation](m4-prime-square-lift.md)
has a positive complete-block result. Finite-log identities reduce regular
blocks to q_p(2); their correction cancels the lifted pole correction exactly.
For the four actual states c and p^2>8kp-1,
p*S^c_(kp-1)=16^(k(p-1))*S^(T_p c)_(k-1) modulo p^2.

Arbitrary endpoints retain an explicit incomplete-log term, which literally
contains the initialized prefix S_s when p>8s+7. Nonzero examples rule out
discarding it. The actual p=11 examples also rule out upgrading the same
formula uniformly to p^3. Fixed extra p-adic precision remains compatible
with the finite entry countertest; no real phase estimate follows. Parent
independent derivation, checker replays and evidence inspection passed;
changed-file review found no substantive defect. Its sole opening-domain
clarification was applied and verified in focused follow-up. The report is
preserved with precision and
partial-root-filter normalization addenda.

A fresh bounded source investigation tests whether pi's being the first
positive sine zero, with rational Taylor coefficients, gives a restriction
on missing-word approximation numerators beyond the rejected generic height
arguments. Its question is exact applicability and cost, not transcendence
alone. The log owns the bound and outcome. No new Lean or audit changed;
V/Hpi/T/M4 remain open, M5 is excluded, and no push or PR occurred.

## Initialized reconstruction and language tests — 2026-11-26

The prime-square checkpoint is committed locally as `ccb24d0`. Its five-path
scope, empty index and unchanged protected files were verified; the packet
retains the full review, resolved I1, final validation and post-commit receipt.
No push or PR occurred. The subsequent paper mathematics passed independent
changed-file review with no D/I/Q items; the record retains its exact scope
and evidence limits.

The [two-anchor reconstruction](m4-prime-square-lift.md#two-anchor-reconstruction-from-many-prime-endpoints)
is the strongest new arithmetic discriminator. For primes N<p<=6N, impose
the complete-block p^2 identity at p-1 on a candidate driven by the actual
forcing. Only 47/15 and -65/21 occur as anchors. With explicit clearing
integer L_N, P the selected prime product and G=gcd(P,L_N), the exact
difference lattice is (PG/L_N)Z. Its spacing is exp(3N+o(N)), eventually
larger than the natural height interval of width 4*16^N. Thus the finite
conditions uniquely recover S_N without knowing its floor or dyadic class.
The parent reconstructed the proof and replayed the full checker with a
byte-identical receipt; the asymptotic argument remains paper mathematics.

This defeats the previously free finite-entry perturbation after adding
many coupled identities. It does not prove visits. The actual null state D
has an analogous reconstruction while its real values tend to zero. The next
question is an A-specific bound locating the reconstructed state outside
each proper word-avoidance set; a fresh bounded consumer investigation is
deriving its exact CRT and Fourier/digit-cell interface.

The [language tests](m4-language-auxiliaries.md) found explicit limitations
for the sine-zero connection. Product smallness retains the node-polynomial
cost; positive transfer sums forget the selected path; signed and maximal
moment differences have exact but path-independent cancellation. A resolvent
detects membership but has uncancelled poles at every allowed prefix, and
cyclotomic deduplication retains large forced degree in the specified class.
Parent source-page inspection, checker replays and manifest checks passed.
None of these results excludes all possible auxiliary constructions.

No new Lean declaration or audit is included. V/Hpi/T/M4 remain open and
M5 is excluded. The log owns the current bounds and outcomes; this checkpoint
continues the authorized research and does not mark an interruption.

## Exact phase and unrestricted arithmetic checkpoint — 2026-11-26

The initialized-reconstruction/language checkpoint is local commit `2130035`.
Its packet retains the complete review, final validation and post-commit
inspection; exact scope, empty index and unchanged protected sources were
verified. No push or PR occurred. The next integration is documentation-only
paper mathematics and passed independent review with no D/I/Q items.

The [CRT consumer](m4-crt-phase.md) supplies an exact formula for actual
finite character sums. It retains the forcing tails, residual denominator,
height selection and canonical carry. The required signed estimate is still
unproved. Uniform residues conflict with the selected height interval, and
absolute completion loses the initialized class. A grid seed shadowing the
zero phase gives a precise obstruction for combined absolute certificates
on windows J<=(2/log16-eta)N; this says nothing negative about actual visits.

The [unrestricted lift](m4-prime-square-lift.md#unrestricted-differences-and-multiplicative-indices)
proves v_p(E_p^c(k))>=2 for all k>=1, p>=7 by cancelling differences before
reducing poles. It yields twisted Cauchy towers and a full four-corner
mixed-prime relation. The p=7 integrality restriction, essential middle terms,
raw precision limit and null-state discriminator are explicit. Stronger
k-dependent bounds have passed finite tests but remain conjectural.
The parent independently reconstructed both reports and replayed unchanged
checker copies with matching receipts, preserving all frozen originals.

Current continuation: test a proof/counterexample for the stronger precision,
and independently test whether mixed-prime relations constrain real word
avoidance after retaining every corner and height cost. Each cycle has a
20-minute reassessment bound. V/Hpi/T/M4 remain open, no Lean theorem or audit
has been added, and M5 remains excluded. A review or checkpoint commit does
not interrupt the ongoing authorized research.

## Boundary precision and positive certificates — 2026-11-27 UTC

The preceding exact-phase/unrestricted-lift checkpoint is local commit
`8a50efa27368f8052890b53fa7e06cc2b24716a5`. Its exact six-path scope, empty
index, protected-file preservation and necessity inspection were verified.
No push or PR occurred. The present work remains documentation-only paper
mathematics. Both the central-argument checkpoint and the complete seven-path
changed-file integration passed separate review with no D/I/Q items.

The [boundary calculation](m4-prime-defect-boundary.md) constructs the unique
continuous analytic solution Phi of the raw-defect recurrence. The actual
initialized defect is Phi(k)-16^(pk)*Phi(0), so the boundary constant cannot
be silently discarded. Newton generating functions and a source-mapped
Coleman comparison prove Phi_c(0)=0; a normalized dilogarithm reflection
identity also gives Phi_D'(0)=0. Consequently the valuations are at least
2+v_p(k) for A/Ahat/R and 3+2v_p(k) for D, for every p>=7 and k>=1.
The separate reviewer reconstructed the delicate one-annulus identity
principle and found no D/I/Q items. This is not a Lean certificate or V.

The [mixed-consumer assessment](m4-crt-phase.md#full-mixed-differences-retain-the-largest-denominator)
retains all corners and proves why the tested period-cancelling difference
does not become small enough for its divisibility to force zero. Its reduced
dyadic denominator is exact, and independent word-cell relaxation loses the
joint forcing. The [positive certificates](m4-positive-certificates.md) expose
two different costs: ordinary consecutive determinants fail a uniform-model
test for narrow gaps; the circle product passes that test but is unstable
under an exceptionally close pair. A scalar denominator cap and finite
character cancellation do not repair the latter. Actual reduced denominator
costs persist; the required canonical-gap numerator bound remains open.

Parent full-report/checker inspection, source-page reconstruction and
unchanged-copy replays passed; the detailed record retains their limits.
No actual A fractional-state search was used as evidence for universal claims.
The next two bounded questions are whether the stronger prime precision
constrains actual canonical gaps, and whether the nonsingular Bernoulli
circle energy gives a useful arithmetic sum. The log owns their outcomes.
V/Hpi/T/M4 remain open, B4/P3 retain their visit premises, and M5 is excluded.
Research continues; this checkpoint is not an interruption.

## Precision consumers and a bounded visit energy — 2026-11-27 UTC

The boundary/product checkpoint is local commit
`dd4476039dc0aa0677a5dae14d8bc3bce79b6e47`, with its seven paths and unchanged
protected/unrelated files verified after commit. No push or PR occurred.
The present documentation-only integration records five completed paper cycles.

The [precision consumers](m4-prime-defect-boundary.md#precision-consumers-retain-the-canonical-carry)
retain actual canonical floors. A shared-multiplier construction escapes one
height cost but fails the proposed valuation transfer on an infinite actual
subsequence. More odd congruences alone do not restrict the dyadic carry image.
The [bounded Bernoulli energy](m4-positive-certificates.md#a-bounded-energy-removes-the-close-pair-instability)
gives a sharp avoidance bound without a close-pair singularity. Its actual
sorted numerator lower bound remains missing. The
[short-sum source contracts](m4-transform-phases.md#short-sum-source-tests-retain-their-size-and-phase-hypotheses)
fail concrete size/phase hypotheses in their tested applications, and the
[polygon branch](m4-language-auxiliaries.md#an-isolated-algebraic-approximation-still-has-a-height-cost)
retains a decisive degree/height cost despite good root conditioning.

The parent reconstructed all five reports, inspected source pages and replayed
the four finite checkers in unchanged copies, preserving frozen originals.
The source-only packet requires no numerical check. Independent changed-file
review is complete with no D/I/Q items; requested supplemental source pages
confirmed the contract. Documentation and whitespace checks passed. The existing
review record owns exact scope and limitations. No finite check or subagent
agreement is a Lean proof. V/Hpi/T/M4 remain open; B4/P3 retain visitation premises.

Current work tests a real inequality using the positive BBP moment density,
and the additional height information supplied by its nonzero real period.
The log records the 20-minute reassessment bounds and countermodel obligations.
Further congruence stencils are suspended without a new real consumer. This
checkpoint does not end the authorized research; M5 remains excluded.

## Positive kernels and exact height distinctions — 2026-11-27 UTC

The consumer checkpoint is local commit
`c9f4fb7a310196a7f2dda949520883f86cf4a94f`. Its eight paths, empty index,
protected/unrelated preservation and necessity review were verified. No push
or PR occurred. The next integration is again paper mathematics only.

The [positive-filter assessment](m4-rational-forcing.md#positive-filters-and-uniformly-close-eight-pole-models)
retains every integer carry and identifies a sharp norm limit for the tested
range argument. Its uniformly close rational-period models preserve positive
moment signs but lose A's denominator growth. The
[actual null-state theorem](m4-prime-compression.md#the-actual-null-state-has-denominator-exponent-eight)
gives rate 8, and the
[shifted-pole classification](m4-logarithmic-constraints.md#rational-periods-in-every-fixed-finite-eighth-grid-pole-family)
proves rate 0 or 8 for rational periods throughout that fixed finite family.
This distinguishes A's rate 6 but does not exclude irrational avoiding orbits.
The [elliptic energy comparison](m4-positive-certificates.md#height-retains-a-local-selection-weight)
retains an essential field weight; a torsion example rejects deleting it.

The parent reconstructed all three reports/checkers/critic passes and relevant
source pages; unchanged-copy replays passed with originals preserved. Independent
integration review completed with no D/I/Q items; requested supplemental source
pages confirmed the contract. Documentation and whitespace checks passed. The
existing review record retains full scope and limitations. No Lean export or
audit is added; V/Hpi/T/M4 remain open and M5 is excluded.

Current investigation tests a precise fractal Fourier connection against the
exact forced multi-step evolution. It must preserve the selected initialized
state, rather than use a quantum/full-orbit result without a bridge. The log
owns the reassessment bound and outcomes. Generic positivity, unweighted height
averaging and further same-family rational-period classification are suspended.
This checkpoint does not interrupt the authorized research.

## Exact propagation and word-carry filters — 2026-11-27 UTC

The positivity/height checkpoint is local commit
`16f8735acd27bd0f0ebc774c0bdf012db4631536`. Its eight paths, empty index,
protected/unrelated preservation and necessity inspection were verified.
Nothing was pushed. The next integration contains two paper assessments.

The [exact hole operator](m4-crt-phase.md#exact-hole-propagation-is-not-a-quantum-fourier-operator)
has norm 1 whenever a seed survives, including with transition phases.
The tested quantum uncertainty theorem does not apply to its commuting
entry projections. A two-coordinate classical Cantor lift does not supply
the missing position/Fourier amplitude. The
[uniform polynomial test](m4-language-auxiliaries.md#uniform-carry-polynomials-retain-an-entire-avoiding-cantor-set)
contains exact-forcing avoiding Cantor seeds after relaxing initialization.
Its logarithmic integral gives a degree-independent exponential constant,
defeating the proposed rational-lattice certificate for every window. This
does not cover a domain restricted to the selected rational numerator.

Parent full reconstruction, source inspection and unchanged-copy replays
passed with originals preserved; the word-carry receipt differs only in UTC,
and the propagation receipt is identical. Independent integration review and
focused follow-up resolved two narrow defects and one nonblocking improvement;
the review record retains the full cycle and evidence limits. No new Lean
theorem/audit or V result exists.

The current question is rational-entry invariance of full late visitation and
whether it supports a valid new consumer. Its finite-versus-global quantifiers
must survive a rational-grid averaging countertest. The log owns the bound and
current outcome. V/Hpi/T/M4 remain open; B4/P3 retain visitation premises and
M5 remains excluded. Research continues beyond this internal checkpoint.

## Rational entries and fixed families — 2026-11-27 UTC

The preceding propagation/carry checkpoint is local commit
`c9a9c4646def554e5a5005534098fc496f6458dc`; its six paths, empty index,
protected/unrelated preservation and necessity inspection were verified.
No push or PR occurred. The new
[rational-entry argument](m4-generating-functions.md#rational-entries-preserve-universal-late-visitation)
shows that full late visitation under exact future A from any one fixed
rational entry is equivalent to V. One fixed finite family whose union has
that property also suffices. It does not transfer an individual interval visit.

Growing rational-grid averaging is suspended. Its quantifiers fail even when
one seed per target is chosen before every time threshold. Parent reconstruction
and an unchanged-copy replay passed; universal assertions remain paper proofs.
Independent integration review completed with no findings requiring changes;
the continuation review record retains exact scope and evidence limits.
No production Lean, dependency, audit or target contract changed.

Two bounded follow-ups test the usable arithmetic precision of changed entries
and the quantitative hole cost under rational translation. The log owns their
bounds, scratch paths and outcomes. V/Hpi/T/M4 remain open, B4/P3 retain their
visitation premises, and M5 is excluded. This checkpoint does not stop research.

## Entry precision and quantitative holes — 2026-11-27 UTC

The rational-entry equivalence is local commit
`358c9401e0e0a3d24050982613a92f9840bb904d`; exact five-path scope, empty
index, protected/unrelated preservation and necessity inspection passed.
Nothing was pushed. The next two paper assessments separate usable entry
freedom from changes of representation and target-dependent sampling.

The [precision test](m4-prime-defect-boundary.md#rational-entries-change-raw-precision-but-may-preserve-every-orbit-value)
retains every fixed-shift exception and shows that raw precision can change
while the canonical orbit remains identical. Finite repairs retain a coupled
height/denominator/matching-threshold cost. The
[hole test](m4-generating-functions.md#quantitative-hole-transport-and-varying-entry-times)
uses the actual rational-offset order and proves uniform derivative bounds,
but its variable-N visits do not supply a fixed-family consumer or control the
associated hole address. Both have explicit rational countertests.

Parent full reconstruction, immutable corrections and unchanged-copy replays
passed. Independent integration review and focused follow-up resolved one
production quantifier defect; the continuation review record owns the full
scope and dispositions. No Lean file, pin, dependency, audit
or V contract changed. A fresh-context quadrature investigation is testing an
exact-prefix visit consumer; the log owns its bound and outcome. V/Hpi/T/M4
remain open, B4/P3 retain visits as premises, and M5 remains excluded.

## Moment models and exact prefixes — 2026-11-27 UTC

The entry-cost checkpoint is local commit
`ae152090219c118fa8fe8a59813f64d43a1852a8`. Its six paths, empty index,
protected/unrelated preservation and necessity inspection were verified.
Nothing was pushed. New paper assessments are in the
[Gaussian prefix](m4-rational-forcing.md#gaussian-moment-models-match-an-exact-bbp-prefix)
and [analytic moment](m4-rational-forcing.md#analytic-moment-perturbations-can-have-an-irrational-nondense-period)
sections. The former supplies exact/controlled comparison windows but no hit;
the latter gives an irrational nondense period with the claimed analytic
properties while losing finite rational-function forcing and denominator control.
Neither is a counterexample to actual A or a proof of V.

Parent reconstruction, primary-source visual inspection and unchanged-copy
replays passed, with originals preserved. Independent integration review is
complete with no D/I/Q findings; the continuation review record owns the exact
scope, full-response receipt and evidence limits. No Lean, dependency, pin, audit or
target contract changed. The next bounded inquiry tests whether the latter
countermodel can retain a denominator upper rate arbitrarily close to 6,
explicitly distinguishing that from the exact A theorem and prime identities.
The log owns the bound and current result. V/Hpi/T/M4 remain open, B4/P3
retain visitation premises, and M5 remains excluded. Research continues.

## Arithmetic moment models — 2026-11-27 UTC

The Gaussian/analytic checkpoint is local commit
`9a4b896a96d8d00f5d8a7804d3a7479013ca2d48`, with exact scope, empty index,
preservation and necessity inspection complete. Nothing was pushed. The new
[moment-grid construction](m4-rational-forcing.md#exact-natural-denominators-still-allow-a-nondense-period)
retains exact natural denominators and a nondense irrational period. Its
[arithmetic extension](m4-prime-defect-boundary.md#moment-models-can-retain-the-pointwise-prime-defect-laws)
also retains the specified pointwise A/H/R laws and unchanged D, with both
denominator rates 6. It does not retain the exact rational forcing, actual
reduced denominator sequence, or the common p-adic analytic family.

The [full-family cost test](m4-prime-defect-boundary.md#full-analytic-constraints-exceed-the-uniform-moment-grid-budget)
identifies a stronger necessary Newton family that exceeds this uniform
construction's interval budget along primorial endpoints. That is not a
nonexistence or visitation theorem. Parent reconstruction and finite replays
passed; independent combined integration review is complete with no D/I/Q
findings. The continuation review record owns its exact scope, full response
and evidence limits. No Lean, pin, dependency, audit or target contract changed.

A fresh-context bounded inquiry now asks whether the full family and exact
finite rational forcing have an actual visitation consumer or a useful
neighboring-theorem bridge. The research log owns its bound and outcome.
V/Hpi/T/M4 remain open, B4/P3 retain visitation premises, and M5 is excluded.

## One-prime finite-family classification — 2026-11-27 UTC

The preceding arithmetic-model checkpoint is local commit
`868a092c7797065f90b5a73d5d0222d69d0f7a88`; its exact six-path scope, empty
index, preservation and necessity checks passed. Nothing was pushed. The new
[p=17 classification](m4-logarithmic-constraints.md#one-p-adic-continuous-defect-selects-the-normalized-eight-pole-forcing)
identifies A inside the fixed normalized eight-pole family but supplies no
distinct vector or logarithmic relation from actual word avoidance. It does
not classify infinite analytic moment models. Same-family classification and
formalization are suspended without a real-position consumer.

The parent inspected the original Brumer theorem image, reconstructed the
argument and replayed 825 exact checks with identical receipt and unchanged
originals. Independent integration review is complete with no defects or new
improvements; Q1–Q2 remain open and Q3 passed paper review. The continuation
review record owns its scope and limits. No Lean, pin, dependency, audit or target
contract changed. The next bounded inquiry tests an adelic rationality
criterion, beginning with a common function and its exact local hypotheses.
The log owns that investigation. V/Hpi/T/M4 remain open, B4/P3 retain visits,
and M5 is excluded; research continues.

## Analytic classes and global period covering — 2026-11-27 UTC

The fixed-family checkpoint is local commit
`9a9a0403686f235a1c862cd4743a61b12835e3e4`; its exact five-path scope, empty
index, preservation and necessity checks passed. Nothing was pushed. The new
[Dwork source test](m4-generating-functions.md#a-rationality-criterion-needs-the-same-canonical-carry-series)
isolates a missing continuation theorem for the same canonical carry series.
Its integrality is available, but neither word avoidance alone nor the
prime-dependent defect interpolants supplies that continuation.

The [fixed-prime model](m4-prime-defect-boundary.md#fixed-prime-analytic-classes-still-admit-nondense-moment-models)
retains selected Taylor valuation classes under an explicit budget inequality,
including {13,17}, and all the preceding pointwise/denominator properties,
while retaining a nondense irrational period. It changes exact forcing and
Taylor coefficients. The [global lattice](m4-prime-defect-boundary.md#the-global-analytic-lattice-has-volume-but-no-proved-period-covering)
has positive averaged volume, but a separate toy proves why that is insufficient
for a prescribed period or infinite nonzero continuation. The actual projected
covering question remains open.

Parent reconstruction, Dwork primary-page inspection and unchanged-copy
replays passed. Independent integration review found no defects or new
improvements; Q1–Q3 remain the disclosed continuation, covering and sieve
obligations. The continuation review record owns exact scope and limits. No Lean, pin,
dependency, audit or target contract changed. Two bounded follow-ups test the
actual lattice projection and a canonical-carry restriction from avoidance;
the log owns their bounds and outcomes. V/Hpi/T/M4 remain open, B4/P3 retain
visitation premises, and M5 is excluded. Research continues.

## Borrow transitions and actual lattice duals — 2026-11-27 UTC

The preceding analytic-class checkpoint is local commit
`088fa55b625b2c58d3bc5b8bd3017a359601e19e`; exact six-path scope, empty
index, preservation and necessity checks passed. Nothing was pushed.
The [actual dual estimates](m4-prime-defect-boundary.md#two-actual-lattice-duals-fail-even-after-period-alignment)
fail even with optimized period alignment. Only those two certificate families
are suspended; full bounded covering remains open.

The [borrow calculation](m4-generating-functions.md#canonical-borrow-transitions-are-sparse-but-whole-corrections-need-not-be)
retains actual indexing and floors, proves sparse carry-16 transitions, and
transfers omitted carry words using a nonzero sentinel. A changed-phase example
shows why whole corrections need not be sparse. The nonlinear word relation
uses Hadamard multiplication and has no proved analytic consumer.

Parent reconstruction and unchanged-copy replays passed. Independent
integration review found no defects or new improvements; the word-indicator
and full-lattice questions remain open. The continuation review record owns
exact scope and limitations. No Lean, dependency, pin, audit or target
contract changed. A bounded two-series inquiry tests a distinct exact
arctangent coupling; the log owns its bound and outcome. V/Hpi/T/M4 remain
open, B4/P3 retain visitation premises, and M5 is excluded. Research continues.

## Growing stencils and native carries — 2026-11-27 UTC

The borrow/dual checkpoint is local commit
`f7a2d22080a80f5dbd08068cc119079924005257`; exact six-path scope, empty
index, preservation and necessity checks passed. Nothing was pushed. The
[uniform stencil result](m4-prime-defect-boundary.md#growing-binomial-stencils-cannot-overcome-the-clearing-cost)
includes growing order and actual integer content. The
[single-prefix content result](m4-prime-defect-boundary.md#single-prefix-content-remains-subexponential-on-the-full-finite-lattice)
handles zero order separately. Both reject the specified full-box certificate,
while general row combinations and actual bounded feasibility remain open.

The [arctangent split](m4-approximation-interfaces.md#two-arctangent-series-retain-an-integer-carry-obstruction)
retains canonical native integer carries and shows why fractional marginal
information is insufficient. Its additive countertest loses the actual
arctangent formulas. None of these results supplies a visitation argument.

Parent reconstruction and unchanged-copy replays passed. Independent
integration review found no unresolved defects or required improvements,
including in the zero-order norm interface; Q1–Q2 retain bounded feasibility
and actual joint-carry estimates. The continuation review record owns scope
and limits. A proposed content lower bound was withdrawn
with an exact counterexample; only the upper theorem is retained. No Lean,
dependency, pin, audit or target contract changed. A fresh-context bounded
pass seeks an actual positive V consumer; the log owns its bound and outcome.
V/Hpi/T/M4 remain open, B4/P3 retain visits, and M5 is excluded. Research continues.

## Carry density and source bridges — 2026-11-27 UTC

The preceding checkpoint is local commit
`062667e49a715e9c3e89d42b3d7857fa62ec4698`; nothing was pushed.
The fresh-context positive-consumer pass supplied no positive argument.
An inspected logarithmic determinant needs exceptional rational approximations;
word omission supplies no replacement. The source's claimed irrationality
exponent theorem is not adopted or refuted by this application check.

The [borrow assessment](m4-generating-functions.md#canonical-borrow-transitions-are-sparse-but-whole-corrections-need-not-be)
now gives a badly approximable comparison phase with density-one corrections,
retaining exact BBP forcing but changing initialization. This rules out a
specific attempted repair, not actual visitation. Its source and all-prefix
estimate are paper mathematics; no Lean declarations changed. Independent
integration review found no defects or required improvements; Q1--Q2 retain
the actual initialization and missing determinant input. Scope and evidence
limits belong to the continuation review record.

A new bounded pass examines exact rationality of the initialized prefixes and
their particular rational-coefficient recurrence. It must produce a genuinely
different implication or an informative applicability check, rather than
rename Hypothesis A. V/Hpi/T/M4 remain open; B4/P3 retain visits and M5 remains
excluded. Research continues under the existing authorization.

## Sparse block identities and global constraints — 2026-11-27 UTC

The reviewed carry/source checkpoint is local commit
`0c666a0c335d84c25895c7565ea42dd6e4de7be4`; nothing was pushed. The
rational-prefix inquiry found no new restriction on the actual carry defect.
A determinant variation duplicated the existing positive-certificate analysis
and was dropped. Neither is new progress toward V.

The [research log](research-log.md) records a targeted source screen and a
reciprocal-Fermat comparison. That source constructs individual word locations
from controlled integer residues at sparse divisibility times. A coefficientwise
BBP transplant into one fixed coefficient lattice is impossible; a different
identity at the actual value is not excluded. No such identity was obtained.
Independent integration review found no mathematical defects, with one
navigation correction implemented and the missing actual-pi identity retained
as open. There are no new Lean declarations or discharged visitation hypotheses.

A bounded inquiry now tests general combinations of the all-prime Newton
constraints, beyond the failed prefix/binomial families. It must address
actual period covering or a period-aligned dual; volume surplus alone does
not do so. The log owns the effort bound and evidence. V/Hpi/T/M4 remain open,
B4/P3 retain visits, M5 remains excluded, and authorized research continues.

## Finite covering and a rational period functional — 2026-11-27 UTC

The preceding checkpoint is local commit
`b114f4bd2fd46cecf8bf26bdb81d7d0015c8c44f`; nothing was pushed. The
[finite certificate](m4-prime-defect-boundary.md#a-finite-bounded-covering-certificate)
gives bounded perturbation-lattice vectors for an entire positive target
interval at K=31,N=50,B=1/4096. Independent reconstruction and the parent's
output-path-only replay passed 2,680 exact checks with identical artifacts.
Approximate basis search was used only to propose an exactly checked integer
transformation. This is paper mathematics with exact finite evidence, not Lean.

The [general consumer](m4-prime-defect-boundary.md#a-single-rational-functional-suffices-for-future-covering-certificates)
uses one rational functional and preserves a fixed positive target interval.
It retains the unproved basis-width hypotheses at arbitrarily large cutoffs.
The next bounded inquiry tests controlled duals/witnesses at many-prime stages;
no larger finite basis campaign is planned. The review record owns integration
status and all findings. There is no infinite all-prime model or actual
visitation result. V/Hpi/T/M4 remain open, B4/P3 retain visits and M5 is excluded.
This checkpoint does not end the authorized research.

## Global arithmetic and integer sampling — 2026-11-27 UTC

The preceding finite-covering checkpoint is local commit
`8155234c34be6aed22d33b6f45e0392f64ec886a`; nothing was pushed. The user
considered a fresh session and then explicitly chose to continue here and
reassess tomorrow. No pause or reset was requested. The
[proof plan](proof-plan.md#5-prove-the-missing-universal-visitation-theorem)
links the new uniform-dual/local-content, sampling/Poisson and arcsine results.
They sharpen failures or conditional interfaces; none supplies V.

Parent reconstructions and exact-checker replays passed, with original evidence
preserved. Separate paper criticism covered each packet; the continuation
review record owns all dispositions and final integration status. No Lean,
pin, dependency, audit or theorem contract changed. Raw packets and review
captures remain under `/tmp`; their paths and hashes are evidence pointers,
not durable archives. The mathematical records here retain the arguments.

Current bounded inquiries test global dual support using small single-prefix
witnesses and seek an actual-initialization implication in a fresh-context
strategy pass. The research log owns their handles, bounds and latest outcomes;
read it and verify the checkout before continuing. Full local basis repairs,
derivative-only sampling, and valuation-only arcsine phase claims are suspended.
Global period covering, actual carry control and V remain unproved. Hpi/T/M4
remain open, B4/P3 retain visitation premises, M5 is excluded, and work continues.

## Discrete entries and sparse-support continuation — 2026-11-27 UTC

The global-arithmetic/sampling checkpoint is local commit
`0d8b849176116446acdd8edb320656256009ca4b`; its review, checks and
post-commit necessity inspection passed. Nothing was pushed. The subsequent
[discrete-grid test](m4-language-auxiliaries.md#the-actual-denominator-grid-still-admits-many-avoiding-entries)
retains exact future forcing, denominator and finite seed bits in many
replacement entries, showing why uniform low-degree certificates cannot
select the actual entry. The weaker actual odd-carry target is still open.
Independent criticism and parent replay passed; the character-pair scope
clarification is integrated. Final changed-file review remains pending.

A short source screen found no applicable Gauss-rigidity or restricted-rational
counting bridge; the research log records the exact hypothesis mismatches,
original source locations and evidence. The global-support worker continues
within its original bound. A distinct 25-minute sparse-support inquiry seeks
a sharp p-local conductor bound and a real-norm consumer, with explicit
global coordinate changes. Its scratch root is
`/tmp/pi-m4-sparse-newton-support-20261127/`; no result from it is claimed here.
Read the research log and verify live checkout/handles before resuming.
V/C_odd/global covering remain unproved, B4/P3 retain visits, and M4 continues.

## Global support and sparse conductors — 2026-11-27 UTC

The discrete/source checkpoint is local commit
`1d1410fd3e844d01f91ad2c6427bba6f6830e77a`; its review, checks and
post-commit necessity inspection passed. Nothing was pushed. The
[global support theorem](m4-prime-defect-boundary.md#global-support-vanishing-and-exceptional-combinations)
and [sharp sparse conductor](m4-prime-defect-boundary.md#sharp-local-conductors-exclude-globally-sparse-duals)
now restrict candidate dual obstructions. They do not control dense support,
prove global covering or supply actual visitation. The global report's two
domain corrections are integrated; sparse criticism completed with no defect.
Final changed-file review and focused repairs of CRT domains and chain
notation passed. Parent exact replays passed with originals preserved.

A separate actual-history inquiry uses the reflected zero and rational
negative-index prefixes, with a 30-minute bound and scratch ownership at
`/tmp/pi-m4-negative-anchor-consumer-20261127/`. No result from that inquiry
is accepted here. The log owns live handles, evidence and outcomes. No Lean,
pin, audit, dependency or trust change has occurred. V/C_odd/global covering
remain open, B4/P3 retain their premises, and authorized M4 research continues.

## Actual negative history and canonical selection — 2026-11-27 UTC

The global/sparse-support checkpoint is local commit
`7268e5525e60106246ebf2160ae4aa29049b9da4`; complete and focused reviews,
validation, exact staging and post-commit necessity/preservation checks passed.
Nothing was pushed. The
[negative-history result](m4-two-adic-reflection.md#9-the-full-negative-carry-history-cancels-at-the-zero-anchor)
now shows that the actual negative canonical tail cancels in its full 2-adic
convolution. Bounded noncanonical decompositions of the unchanged raw graph
retain all-even future carries, isolating the need for the exact positive
unit cell. They neither contradict nor prove actual C_odd or V.

Independent paper criticism and its offset clarification passed, as did the
parent's unchanged-copy replay with originals preserved. Final production
review completed with no defect. Two bounded follow-ups test earlier descendant witnesses
and a fresh actual-selection mechanism; the research log owns their handles,
bounds and outcomes. Read it and verify the checkout before resuming. No
Lean, pin, audit or dependency changed; M4 remains open and work continues.

## Descendant costs and relative forcing — 2026-11-27 UTC

The actual-history checkpoint is local commit
`974a8f17f0693156f027ade70552356a3b639626`; review, checks, exact staging
and post-commit necessity/preservation inspection passed. Nothing was pushed.
The [descendant test](m4-prime-defect-boundary.md#descendant-witnesses-require-nonzero-defects-to-stay-bounded)
rules out bounded completion by exact zero-defect repair while leaving the
nonzero-defect lattice open. The
[relative-field test](m4-language-auxiliaries.md#relative-forcing-fields-and-canonical-parity)
retains exact finite forcing phases but permits both canonical parities;
enough future phases collapse that conjugate freedom without proving a visit.

Parent reconstructions and unchanged-copy replays passed, with originals
preserved. Separate paper criticism and endpoint/wording clarifications passed;
final integration review and a focused counting-window clarification passed.
A 25-minute complete-grid escape test is
underway; its exact scope and handle are in the research log. No new result
from it is accepted here. V/C_odd/global covering and M4 remain open, B4/P3
retain their premises, no Lean or trust boundary changed, and research continues.

## Finite-grid escape and source limits — 2026-11-27 UTC

The descendant/relative-field checkpoint is local commit
`c25b65627b8757fc6b10bcef67177feb633fdfba`; review, checks, exact staging
and post-commit necessity/preservation inspection passed. A later read-only
`git ls-remote` check found the remote branch at that commit;
the local reflog records an update by push at 09:36 UTC. This research run
issued no push. Subsequent checkpoint edits remain local until separately verified.
The [completed grid inquiry](m4-language-auxiliaries.md#finite-canonical-escape-is-an-actual-threshold-covering-question)
gives exact finite escape times and an explicit arithmetic covering question.
Denominator growth preserves distinct states, and the generic interval error
cannot prove escape. C<5 fails for the proposed bound uniform at every N;
C=5 remains unproved and the partial N=3 search is inconclusive.

Parent unchanged-copy replays and separate paper criticism passed. The targeted
source screen also completed with no applicable escape theorem; outside-set,
rationality and full-period premises remain essential. Its explicit domain
clarification is integrated. Final review and focused correction of the
nondegenerate source domain passed; documentation/process/whitespace checks passed.
A 25-minute shifted-coefficient inquiry now tests whether rational identities
can connect the actual carry constraints with useful parity/error control;
the research log owns its handle and endpoint. No result from it is accepted
here. A separate 20-minute meta-plan pass seeks at most two materially different
candidates from unused exact structure, excluding the current gauge inquiry and
archived failures. V/C_odd/global covering and M4 remain open, B4/P3 retain their premises,
and no Lean, audit, pin, dependency or trust boundary changed. Work continues.

## Rational gauges and conditioned endpoints — 2026-11-27 UTC

The grid/source checkpoint is local commit
`890a4e0f2a390998c423c2235e0ee3287c24ea41`; full/focused reviews, checks,
exact staging and post-commit necessity/preservation inspection passed.
It was one commit ahead of the verified remote c25b656 at that inspection;
this run issued no push or PR. Verify the checkout for later publication changes.

The [completed gauge inquiry](m4-language-auxiliaries.md#rational-gauges-and-endpoint-conditioned-parity)
quantifies endpoint-label errors from rational approximations. A parent-led
refinement gives an exact correlation on surviving parity words, correcting
an initially overbroad limitation. Independent criticism resolved the nonzero
filter domain, beta specialization and missing matched-endpoint structure.
Parent exact replays passed with identical receipts and preserved originals.
Final exact changed-file review completed with no remaining finding;
documentation/process/whitespace and preservation checks passed.

The generic component error defeats its lower bound at every resonant lag;
this is a limitation of that estimate, not of all future methods or actual
visitation. Actual-seed selection and intermediate model-carry transfer remain
open. The separate meta-plan pass returned no completed packet and was absent
from the live-agent inventory at reassessment. A fresh 15-minute worker is
recovering that inquiry; no outcome is claimed. The log owns its scope. No Lean or trust
boundary changed. V/C_odd/global covering and M4 remain open; research continues.

## Progression conductors — 2026-11-27 UTC

The gauge/endpoint checkpoint is local commit
`390730c8b88922a55dd0306e1f49ce6e9b06029c`; its review, validation and
post-commit necessity/preservation checks passed. The branch was two ahead
of the remote-tracking reference at the next inspection. This run issued
no push or PR; verify live publication state before continuing.

The [progression-support result](m4-prime-defect-boundary.md#progression-support-gives-a-rescaled-conductor)
retains original free roots and all prime rows while sharpening the top
denominator. Its complete-norm consumer excludes more dense support families,
but explicit rows retain an unbounded rescaled primorial conductor. Their
failure to be short does not exclude arbitrary cancellations. Parent exact
replay passed with preserved originals; independent paper review passed with
the complete-norm and actual-selection obligations retained. Final production
review and focused repair passed, restoring the growing-top hypothesis in
the compressed liminf statement. Documentation/process/whitespace checks passed.

The recovered meta-plan screen completed without a surviving candidate.
A bounded logarithmic-value/missing-digit source check and a distinct
complete-norm polynomial inquiry are active; the research log owns their
scopes and outcomes. No unfinished result is accepted.
No Lean, audit, pin or trust boundary changed. C_odd, V, global covering and
M4 remain open, and the authorized research continues.

## Polynomial norms and logarithmic source limits — 2026-11-27 UTC

The progression checkpoint is local commit
`f18bcb21d09dbbfc3d14f32f7361d780749b3c9e`; review, validation, exact staging
and post-commit necessity/preservation checks passed. At that inspection the
branch was three ahead of its remote-tracking reference; this run issued no
push or PR. Verify volatile publication state before continuing.

The [complete-norm test](m4-prime-defect-boundary.md#a-quadratic-test-retains-the-complete-dual-error)
gives a rational quadratic lower bound with the full tail and target-phase
conditions intact. Its coupled arithmetic estimate remains unproved; neither
leading-only capacity nor small error alone supplies covering or actual V.
The [logarithmic source screen](m4-language-auxiliaries.md#logarithmic-values-do-not-yet-supply-pointwise-exclusion)
found no applicable pointwise exclusion theorem. Independent paper/source
reviews and their focused clarifications passed, with parent replay and
primary-page checks retained. Final production review and focused clarification
passed, with the roadmap's separating inequality explicit. Documentation,
process, whitespace and preservation checks passed.

A fresh bounded actual-seed reset is active; the research log owns its scope
and outcome. It has supplied no accepted new candidate. No Lean, audit, pin,
dependency or trust boundary changed. V/C_odd/global covering and M4 remain
open; continue the authorized research after this checkpoint.

## Ordered reciprocity and exact affine updates — 2026-11-27 UTC

The preceding checkpoint is local commit
`73dd5cae0f7799b35aa5c75bd7027b43360c899d`. Its complete/focused reviews,
checks and post-commit necessity/preservation inspection passed. The branch
was four ahead of its remote-tracking reference at the current inspection;
this run issued no push or PR. Verify volatile state before continuing.

The [ordered-sum inquiry](m4-language-auxiliaries.md#ordered-reciprocity-retains-an-unestimated-carry-correlation)
identifies exact collisions and derives the affine update's weighted carry
correlation, retaining gcd reduction and integer endpoint terms. The tested
compressed state does not determine the next statistic or carry parity.
This is a limitation of that proposed consumer, not every reciprocity method
or the actual initialized sequence. The required actual-history estimate is
still missing. Parent exact replays passed with preserved originals.
Independent paper and production review receipts are owned by the
[continuation review](agy-reports/m4-continuation-review.md#ordered-reciprocity-and-exact-affine-updates--2026-11-27-utc).
All required reviews for this diagnostic checkpoint completed; the initial
domain/scope repairs passed focused review. Documentation, process, whitespace
and preservation checks passed.

A fresh 20-minute exact-function recovery is active; the research log owns
its handle, bound and outcome. No unfinished result is accepted. No Lean,
audit, pin, dependency or trust boundary changed. C_odd, V, global covering
and M4 remain open; continue authorized research after this checkpoint.

## Finite algebraic and tail profiles — 2026-11-27 UTC

The ordered-reciprocity checkpoint is local commit
`f09cf5d382d16078118f97659d5cceb67ed872ef`. Complete/focused reviews,
checks, exact staging and post-commit necessity/preservation inspection passed.
At inspection the branch was five ahead of its remote-tracking reference,
with an empty index and clean task-owned tree. This run issued no push or PR.

The [finite-profile result](m4-language-auxiliaries.md#finite-algebraic-profiles-do-not-follow-from-a-restricted-language)
uses algebraic zero rigidity and exact poles to rule out finite state formulas.
A parent extension proves eventual nonvanishing for an algebraic function
plus a constant combination of the four tails, closing the sampled-edge gap
in that limited class. The full initialized orbit still admits no such finite
profile cover. Avoidance does not imply a cover; this is no visitation proof.
The archived F model has periodic carries but no finite algebraic profiles.
Parent synthetic replay and separate coefficient checks passed. Combined
paper review and focused remainder/source clarification completed; final
integration review is recorded in the continuation review report.
The full integration review passed with no new finding. Documentation,
process, whitespace and preservation checks passed.

A fresh 20-minute language-consumer recovery is active. The research log owns
its exact bound and outcome; no unfinished candidate is adopted. No Lean,
audit, pin, dependency or trust boundary changed. C_odd, V, global covering
and M4 remain open; continue the authorized research after this checkpoint.

## Polynomial telescopes and integer-path cuts — 2026-11-27 UTC

The finite-profile checkpoint is local commit
`7b7f83589bb3e9c85932a4a250460e1079b933b3`. Required reviews, validation,
exact staging and post-commit necessity/preservation checks passed. At the
latest inspection the branch was six ahead of its remote-tracking reference;
the new checkpoint changes are uncommitted. This run issued no push or PR.

The [direct-consumer diagnostic](m4-language-auxiliaries.md#polynomial-telescopes-and-exact-integer-path-cuts)
rules out uniform scalar polynomial telescopes for odd-carry parity. Its
linear specialization returns the known period, retaining the missing
nonlinear estimate. The subsequent integer-cell calculation shows that a
single primitive projection with coefficient mass at least 3 cannot
separate. Modularly resonant pairs escape exact seed-cancellation costs but
still require an unproved hit in an explicit open forcing-residue window.
Synthetic negative and positive fixtures delimit that family; neither uses
the actual initialized orbit as a counterexample or proves C_odd.

Parent replays passed 380 and 4,136 exact synthetic checks with identical
receipts and preserved originals. Separate paper reviews completed, including
the polynomial sign-factor/domain clarification. Full five-path integration
review passed with no new finding. Documentation, process, whitespace and
preservation checks passed, as recorded in the continuation review report.
No Lean, audit, pin, dependency or trust boundary changed.

A new 20-minute inquiry tests simultaneous rounded resonant constraints,
which the single-projection obstruction does not cover. The log owns its
exact bounds and outcome; no unfinished result is adopted. C_odd, V, global
covering and M4 remain open; continue research after this checkpoint.

## Coupled cycles and the failed order-scaled stencil — 2026-11-27 UTC

The polynomial/single-projection checkpoint is local commit
`ed9c0d96679cf1ee4c197e8ca12be6074fa7d8d8`. Required reviews, checks,
exact staging and post-commit necessity/preservation inspection passed.
At inspection the branch was seven ahead of its remote-tracking reference,
index empty and task-owned tree clean. Subsequent checkpoint edits are
uncommitted; this run issued no push or PR.

The [coupled-cycle diagnostic](m4-language-auxiliaries.md#coupled-resonant-cycles-retain-the-actual-lattice-placement)
explains the known finite N=1,q=15,h=5 escape by three inconsistent rounded
equations, although every individual pair passes. The signed-graph theorem
retains q>1 and distinguishes a real common interval from its actual integer
placement. The next-anchor test refutes one proposed order-scaled triangle:
at N=2,q=4095 the three intervals overlap. Its changed-entry witness satisfies
only the sampled cells, not omitted intermediate carries or actual initialization.
Other cycles and arbitrary-late separation remain open.

Parent unchanged-copy replays passed with identical receipts and preserved
originals, including 6,889 checks for the coupled packet. The coupled paper
review completed with no D/I finding and its late estimate retained open.
The extension paper review also passed, retaining other cycles and eventual
variants. Full five-path integration review passed with no new finding;
documentation, process, whitespace and preservation checks passed.
No Lean, audit, pin, dependency or trust boundary
changed; no new visit or M4 acceptance follows.

A distinct bounded source inquiry now tests reciprocal/exponential-sum
estimates against the initialized full BBP prefix. The log owns its bound
and outcome; no unfinished source claim is adopted. Continue M4 research.

## Finite-field conjugacy and its vanishing constant — 2026-11-27 UTC

The coupled-cycle checkpoint is local commit
`02efb999a5d24a8588cd120636590984d1f14079`. Its reviews, checks and
post-commit preservation/necessity inspection passed. At the latest checkout
inspection the branch was eight ahead of its remote-tracking reference;
this checkpoint's edits are uncommitted. This run issued no push or PR.

The [inverse-sum and finite-field assessment](m4-transform-phases.md#modular-inverses-retain-the-complete-initialized-prefix)
preserves the complete initialized phase under an exact auxiliary-prime
comparison. Its unique rational conjugacy has about 5p/8 poles; canonical
finite parts give a total representative of degree p-3. A separately
reviewed finite-logarithm argument proves C(0)=0 at every prime p>5,
p=1 mod4. This removes the initial factor on the relevant prefix, but the
inspected completion estimate gives no saving. Short-prefix cancellation
remains the first missing analytic implication.

Parent unchanged-copy replays passed: 3,612 checks for the inverse-sum
packet, 618 for the conjugacy, and the finite-log packet's exact algebra
and six declared-prime audits. All outputs matched and original evidence
was preserved. These finite checks do not prove the universal statements.
Separate paper reviews completed, with comparability, sign and evaluation
domain clarifications resolved. Full five-path integration review and its
focused source-bound clarification passed. Documentation, process tests,
whitespace and preservation checks passed; the continuation review owns
the complete scope and dispositions. No Lean, audit, pin or dependency changed.

A 20-minute consumer inquiry is testing whether this simplification yields
a usable representation on the selected short prefix, where the global
degree bounds do not apply automatically. The research log owns its bounds
and outcome. Continue research; V and M4 remain open.

## Restricted-prefix consumers and a fresh reset — 2026-11-27 UTC

The finite-field checkpoint is local commit
`8938b680031fcb878481d915871eec734e6760dd`. Its reviews, checks, exact
staging and post-commit inspection passed. At inspection the branch was
nine ahead of its remote-tracking reference, index empty and task-owned
tree clean. Subsequent edits are uncommitted; this run issued no push or PR.

The [short-prefix consumer](m4-transform-phases.md#restricted-prefix-interpolation-and-modular-taylor-error)
has local exact-degree lower bounds and a separate fixed-start approximation
obstruction. Its modular approximation corollary retains a uniform error
margin. The Taylor countertest uses an actual BBP pole, but excludes only
termwise smallness; collective cancellation remains open. Moving starts,
growing degree and approximate rational representations are not ruled out.

Parent replay passed 937 exact algebra checks with identical output and five
originals preserved. Separate paper review and the two wording clarifications
passed; full integration review found no new D/I item. Documentation, process,
whitespace and preservation checks passed. No Lean or trust boundary changed.
A fresh-context 20-minute reset now tests nonlinear period structure against
an actual costed consumer. The log owns its bound and outcome; no unfinished
claim is adopted. Continue M4, whose visitation estimate remains unproved.

## Quadratic-period enclosures and their cost — 2026-11-27 UTC

The restricted-prefix checkpoint is local commit
`fa00e24728bda3d391c16f8cf9dc6f4018e395ef`. Its reviews, checks, exact
staging and post-commit necessity/preservation inspection passed. At inspection
the branch was ten ahead of its remote-tracking reference, index empty and
task-owned tree clean. Subsequent edits are uncommitted; no push or PR was issued.

The [quadratic-period test](m4-shared-residuals.md#quadratic-periods-and-equal-cutoff-enclosures)
uses the archived dilogarithm identity as an actual scalar enclosure. The
pi-squared prefix provides an upper bound and the pi prefix a lower bound,
but equal-cutoff comparison removes the apparent exponential accuracy gain.
A mixed period cancels one leading tail term. Fresh squared-prime factors
remain in fixed-coefficient combinations, and a squared-period companion to
an avoiding model rejects the coarse inference alone. Its lost irrationality
and changed coefficients are explicit. No actual forbidden-set separation follows.

Parent exact-fraction replay passed with identical receipt and four preserved
original files. Separate paper review passed after index and Cauchy-square
wording clarifications. A separately reviewed follow-up proves the odd
coefficient divisor for varying primitive quadratics, including zero residual
and content removal. The normalized root error retains actual tail cancellation
and derivative conditioning. A reviewed projective calculation realizes every
rational point in the original enclosure as a selected positive root; density
does not give the missing cost or placement bound. Full production integration
review passed with no new D/I item; documentation, process, whitespace and
preservation checks passed. No Lean or trust boundary changed.

A new bounded qualitative-dynamics inquiry tests whether a prime transform
supplies additional invariance of the actual orbit limit set. The log owns its
bound and outcome; no unfinished source or transfer is adopted. Continue M4.

## Qualitative density and exact carry tests — 2026-11-27 UTC

The quadratic checkpoint is local commit
`fb800d8d599295c0cb76d3d865eab3516b47e894`. Its reviews, checks, exact
staging and post-commit necessity/preservation inspection passed. At inspection
the branch was eleven ahead of its remote-tracking reference, index empty and
task-owned tree clean. Subsequent edits are uncommitted; no push or PR was issued.

The [qualitative consumer](m4-prime-compression.md#a-qualitative-density-consumer-retains-the-real-matching-premise)
shows that the unproved inclusion 7K subset K union (-K) would imply V.
It explicitly handles rational-only omega-limit sets. The exact prime-7
extraction retains the intervening block, canonical floors and amplified
tail. A limsup obstruction excludes only the naive same-index match.
The missing estimate must match sevenfold actual prefixes to genuinely
late actual prefixes with real errors tending to zero and full quantifiers.

Parent replay passed 35 exact checks, with identical receipt and eleven
preserved originals. Independent paper review found no D/I item; Q1 retains
the real matching premise. The primary theorem's two relevant pages were
inspected as text and images; earlier source dependencies were not fully
audited. Combined integration review and repository checks passed, with the
floor-contribution wording clarified. No Lean, audit, dependency or pin
changed; V/M4 remain open.

The reviewed follow-up excludes uniform matching through a finite lag set
or through the compressed index k-1, including adaptive signs. It retains
return-conditioned fiber coverage as an unproved sufficient condition;
P={7} moment models show that valuation classes alone cannot imply it.
Its replay passed 43 checks with identical receipt and preserved originals;
paper review found no D/I item. The separate
[exact coefficient recurrence test](m4-rational-forcing.md#exact-coefficient-recurrence-retains-integer-rounding-cost)
retains the integer rounding error and its primitive degree-six scale.
Actual irrationality forces normalized residual spikes; the hoped-for
small-error consumer supplies no estimate. Its avoiding comparisons lose
the full fractional initialization and rational raw samples explicitly.
Parent replay passed 2,769 exact checks after removing a mislabeled actual
zero-seed fixture. Paper review resolved that evidence defect without
mathematical changes. Full combined integration review passed with that
historical defect resolved and no new mathematical defect. Documentation,
process, whitespace and preservation checks passed.
The next research question must use a different bridge from exact BBP
structure to actual placement; these failed uniform and small-residual
consumers should not be retried unchanged. Continue M4 research.

## Initialized boundary and uniform telescopes — 2026-11-27 UTC

The qualitative-density/exact-carry checkpoint is local commit
`d78b31e70a254bf90f192e676f14c79c0e713010`. Its reviews, checks, exact
staging and post-commit inspection passed; the branch was twelve ahead of
its remote-tracking reference with empty index and clean task-owned tree.
Subsequent changes are uncommitted; this run issued no push or PR.

The [recurrence source check](m4-rational-forcing.md#a-recurrence-source-gives-no-new-placement-estimate)
found no new placement contract. Its advertised prime-support output is
weaker than retained denominator consequences; only abstract and metadata
were available. Separate review found no D/I item, retaining numerator
placement as open. This is not a full theorem application or a literature-wide
negative conclusion.

The [automaton telescope test](m4-language-auxiliaries.md#rational-automaton-telescopes-lose-the-initialized-boundary)
shows that uniform rational edge identities lose phase dependence. The
precisely stated discounted enlargement adds only the known recurrence
telescope, with both endpoint terms and the C=0 case retained. Independent
paper and focused clarification reviews passed; parent unchanged-copy replay
matched the finite evidence and preserved the originals. These reviewed
paper obstructions supply no new Lean declaration or actual visit.

The next inquiry tests an inequality retaining the actual zero-entry boundary,
starting with the weaker C_odd question. Its log records the bound and exact
comparison test; no unfinished inequality is adopted. Full integration and
focused scalar-boundary clarification reviews passed. Documentation, process,
whitespace and preservation checks passed; unchanged Lean was not rebuilt.
Continue M4 with V and C_odd open.

## Zero-entry inequality and the next arithmetic test — 2026-11-27 UTC

The boundary/source checkpoint is local commit
`dace798dd2c1fd77a766f89b063629afb9125b7e`; exact staging and post-commit
inspection passed, with empty index and clean task-owned tree. At inspection
the branch was thirteen ahead of its remote-tracking reference. Subsequent
edits are uncommitted; this run issued no push or PR.

The [zero-entry quadratic test](m4-language-auxiliaries.md#a-zero-entry-quadratic-sign-fails-on-low-even-carries)
keeps the actual negative boundary, but its tilt increases along valid low
even branches. An exact-forcing comparison refutes monotonicity; a late
threshold also retains the uncontrolled finite past. A family of irrational
changed seeds approaching zero shares the negative boundary sign and has
even tails, while losing rational initialization. Suspend this tilt rather
than searching nearby coefficients. A useful next inequality would need
an actual arithmetic selector and a controlled late boundary.

Parent unchanged-copy replay passed with identical evidence and five
originals preserved. Independent paper review found no defect and resolved
the explicit N>=1 domain clarification. Full integration review is pending.
The separate fresh-context inquiry tests a growing determinant against its
exact arithmetic cost; its log owns bounds and outcomes. No unfinished
estimate or new Lean theorem is adopted. C_odd, V and M4 remain open.

The [phase Hankel test](m4-positive-certificates.md#phase-hankel-determinants-reduce-old-prime-cost-but-lose-generic-capacity-decay)
finds an arithmetic gain with fixed carries but rejects generic quadratic
decay under avoidance. Its exact-A finite comparisons retain rational entries
while losing the actual selected numerator and denominator. Parent replay
changed only the receipt destination, passed sixteen synthetic fixtures and
preserved all originals. Independent paper review resolved the fixed-carry
scope clarification. Both the actual-history decay and global subquadratic
denominator bound remain unproved. The bounded follow-up tests linear
horizons and the actual denominator grid; it remains excluded from adoption
until reviewed. Combined production integration is still pending.

The separately reviewed linear-horizon follow-up now retains m=N and exactly
the actual reduced denominator while changing a coprime numerator. Coprime
interval counting and the margin 6>log256 produce the comparison for every
sufficiently large N. Cell stability precedes the matrix perturbation, giving
the exponential determinant lower bound throughout an avoiding finite block.
This rejects that generic real-decay step, not the actual-history contract;
the full determinant denominator remains uncontrolled. Parent replay passed
thirteen synthetic fixtures with only the receipt destination changed and
all originals preserved. Paper review found no D/I item. Combined integration
review passed with the two historical clarifications resolved and no new D/I
item. Documentation, process, whitespace and preservation checks passed;
unchanged Lean was not rebuilt. A fresh inquiry seeks an actual-numerator
mechanism, with its bound and scope in the log. V/M4 remain open.

## Reset drift and source boundary — 2026-11-27 UTC

The inequality/Hankel checkpoint is local commit
`0a213cc0588dbd2fc0bf0eae28c13451e2286a12`. Exact staging and post-commit
inspection passed; the branch was fourteen ahead of its remote-tracking
reference, with empty index and clean task-owned tree. Subsequent edits are
uncommitted; this run issued no push or PR.

The [rational-reset calculation](m4-rational-forcing.md#rational-resets-require-exceptional-fine-returns-to-transfer)
has a precise actual-numerator transfer condition, but generic visitation
fails to imply its exceptional fine returns. It does not refute those returns
for pi. Moving-center rounding supplies no independent phase estimate.
Parent replay and independent paper review passed; the separate holonomic
source check found a linear-phase hypothesis excluding direct application.
Full integration review passed with no D/I item and the three mathematical
questions retained open. Documentation, process, whitespace and preservation
checks passed. No new Lean theorem or surviving unconditional visitation
argument was obtained. Continue discovery with V/M4 open.

## Initialized-history tests and a direct reset — 2026-11-27 UTC

The reset/source checkpoint is local commit
`13192550d5c9e6e47ce4bc412f396cb4473315e6`. Post-commit inspection passed
with empty index, clean task-owned tree and preserved unrelated work; the
branch was fifteen ahead of its remote-tracking reference. Later changes are
uncommitted; this run issued no push or PR.

The full-history product reduced to its endpoint. The
[rational-base source](m4-rational-forcing.md#a-rational-base-termination-proof-loses-its-fixed-integer)
needs a fixed divisible integer absent from the tested BBP transfer. The
[Euclidean matrix consumer](m4-language-auxiliaries.md#a-local-euclidean-matrix-factor-does-not-select-carry-parity)
loses carry parity even with its listed exact local data. Separate reviews
and parent replays passed with explicit comparison and source limits. Full
integration and the focused source-domain clarification review passed; all
mathematical questions remain open. Documentation, process, whitespace and
preservation checks passed. None advances actual visitation or changes Lean.
Fresh direct-pi discovery changes representation; its bounds and outcome
belong in the log. V/M4 remain open, and research continues.

## Direct disk-count test — 2026-11-27 UTC

The history/source/matrix checkpoint is local commit
`5d25c54657f24df90c5513f9966e095f91408158`. Post-commit inspection passed
with empty index, clean task-owned tree and preserved unrelated work; the
branch was sixteen ahead of its remote-tracking reference. Subsequent edits
are uncommitted; this run issued no push or PR.

The [disk-count dissection](m4-transforms-and-periods.md#disk-count-dissection-cancels-the-area-coefficient)
supplies a valid smoothed Poisson identity, but its proposed elimination
cancels pi. The fixed-frequency alternative lacks an absolute tail estimate
and control at lacunary radii. Parent source checks, unchanged replay and
independent paper criticism passed with those limits. Full integration review
also passed, with no D/I item and uncancelled phase control retained open.
Documentation, process, whitespace and preservation checks passed. No new Lean
theorem or actual visitation result was obtained.
The fresh arithmetic discovery and its bound are in the research log;
unreviewed work is excluded from adoption. V/M4 remain open.

## Concordance source boundary — 2026-11-27 UTC

The disk-count checkpoint is local commit
`ac9688f7bea43233bc45f7ee4bfc51474dd43750`. Post-commit inspection passed
with empty index, clean task-owned tree and preserved unrelated work; the
branch was seventeen ahead of its remote-tracking reference. Subsequent edits
are uncommitted; this run issued no push or PR.

The [concordance source assessment](m4-generating-functions.md#higher-order-concordance-needs-a-new-arithmetic-hypothesis)
rejects inheritance of integer congruences from rational forcing. The actual
floors cannot be eventually order-one concordant, and actual carry tails
cannot extend continuously to Z_2. These use irrationality and supply no
visitation estimate. Parent source/replay checks and separate criticism
passed, with two wording corrections resolved in the immutable addendum.
Full integration passed with both source wording corrections verified. The
opening navigation correction also passed focused review after two wording
and anchor improvements. Documentation, process, whitespace and preservation
checks passed. The contracted-rotation inquiry and its full-history follow-up
remain excluded from adoption pending their own reviews; bounds and outcomes
belong in the log. V/M4 remain open.

## Inverse selection and nearby seeds — 2026-11-27 UTC

The [contracted-inverse assessment](m4-language-auxiliaries.md#contracted-inverses-do-not-yet-select-the-actual-history)
separates a genuine rational finite-selector obstruction from the missing
construction of that selector along the actual history. Source rational
rotation does not mean ordinary periodicity at discontinuity endpoints.
The [full-history test](m4-language-auxiliaries.md#full-inverse-order-does-not-isolate-the-zero-seed)
retains the exact-A greedy failure and the unique odd-denominator inverse.
Conditional on V failure, a common-hole family approaches zero in the real
and every fixed prime-adic topology while retaining each fixed carry prefix.
It changes exact zero and exact denominators; each fixed competitor still
retains the actual asymptotic denominator growth rate. This is a diagnostic,
not a visitation result. Paper and integration review status is recorded in
the [review report](agy-reports/m4-continuation-review.md#inverse-selectors-and-nearby-rational-seeds--2026-11-27-utc).

Further pure inverse ordering is suspended. Fresh AGM/Landen discovery asks
whether exact algebraic initialization supplies a useful arithmetic estimate
after precision and conjugate costs. No unfinished claim is adopted; V/M4
and the checked frontier remain open and unchanged. Research continues.


### Elementary grid formalization started — 2026-11-27 UTC

The user asked when a sound finding would receive Lean verification. The reviewed
[actual-denominator grid theorem](m4-prime-compression.md#explicit-actual-denominators-with-fine-complete-period-grids)
has entered formalization. [RationalPrefix.lean](../PiDisjunctivity/BBP/RationalPrefix.lean)
connects its exact rational prefix to the existing real definition and recurrence,
and proves positivity, odd denominator/coprimality and bounded prime support.
Root build, type/axiom audits and independent changed-file review passed. The
[contract](proof-plan.md#elementary-actual-denominator-grid-formalization--2026-11-27)
requires selected valuation, Euler covering, global grid assembly, complete-period
counting and arbitrarily large anchors before calling the paper theorem formalized.
Separate scratch workers have compiled valuation and general arithmetic components;
parent replay, review and production integration remain necessary.

The [full17-coordinate discriminator](m4-prime-compression.md#the-full-17-component-still-does-not-select-an-early-visit)
is an archived-sieve specialization: retaining that whole component still permits
other numerators with long finite avoiding words. It supplies no infinite model
or actual digit information. Thus the eventual research consumer still needs the
actual complementary numerator or initialized history. V/M4 remain open; continue
past the intermediate formalization checkpoint. The research log owns publication
receipts and exact bounded-cycle chronology.


### Complete elementary grid in Lean — 2026-11-28 UTC

The [elementary grid contract](m4-prime-compression.md#lean-formalization-of-the-elementary-grid-theorem)
now composes in Lean. Its [actual consumers](../PiDisjunctivity/BBP/DenominatorGrid.lean)
prove grid witnesses inside a positive complete period, strict normalized interval
discrepancy for every unit numerator and for the actual rational prefix, and
infinitely many actual prefix indices containing every word of each fixed length.
The word length is chosen before the grid/anchor; no fixed rational is claimed
to contain every word length. The existing digits and trailing-zero convention
are unchanged. The prefix retains the inclusive index and original initialized
BBP definition. All arithmetic conditions are discharged at the chosen anchors.

The component reviews found no defect; exact trust/type/definition and boundary
checks are in [Test.lean](../Test.lean). Final changed-file review is complete; publication
receipts follow in the [review record](agy-reports/m4-continuation-review.md#elementary-grid-production-integration--2026-11-28-utc).
The research log owns check/publication receipts. The complete-period proof uses
finite translation invariance and double counting, so no unproved partition
assumption remains. Historical compiled-root inputs unavailable during concurrent
integration are explicitly distinguished from fresh successful replays.

V and M4 remain open. The separate timing comparison still blocks transferring
the guaranteed complete-period traversal through the available shadowing window.
Resume the meta-plan's search for an estimate retaining the actual initialized
numerator/complementary component; do not repeat generic-unit or 17-only phase
selection. This internal formalization checkpoint is not a stopping boundary.


### Mechanism tests after the grid formalization — 2026-11-28 UTC

The [all-grid timing lemma](m4-prime-compression.md#every-exact-additive-grid-retains-a-slow-return)
extends the slow-traversal result to every complete exact additive grid inside
the frozen rational orbit. It covers the natural corrections uniformly in
their finite order and allows a dyadic transient. Its conclusion concerns
positive returns to the same grid, leaving actual early visits in other cosets
and other approximation methods open.

The [finite-log cutoff test](m4-prime-square-lift.md#short-finite-logarithms-do-not-become-a-fixed-set-of-full-values)
shows why the examined full-value identities do not evaluate the actual short
prefix with a fixed set of arguments. The [solenoid computation](m4-two-adic-reflection.md#the-exact-solenoid-conjugacy-retains-the-original-real-phase)
preserves exact initialization but carries it to the original pi phase after
conjugacy. Its nondense boundary graph does not preserve that initial point.
Neither calculation supplies an actual visit or a new Lean result. Their
[review record](agy-reports/m4-continuation-review.md#post-grid-mechanism-discriminators--2026-11-28-utc)
retains the precise source limits and clarification history.

Continue with a mechanism controlling the actual initial orbit segment. The
[finite occupancy comparison](m4-fourier-windows.md#a-small-grid-occupancy-proof-does-not-transfer-to-the-growing-columns)
now isolates the small unscaled grid in the known Stoneham proof and the
exponential cost of the literal growing-column counting certificate. It gives
no actual first-hit lower bound; a sharper method must control the selected
unscaled subset. Separate normality of fixed truncations still does not transfer.
The [functional-structure test](m4-fourier-windows.md#exact-rescaling-equations-require-growing-polynomial-degree)
now gives an exact finite-column rescaling system and an elementary linear
lower bound on relation degree at fixed order, using the actual coefficient's
poles. It gives no visit-time bound. The
[accumulated-prefix comparison](m4-transform-phases.md#accumulated-prefix-estimates-retain-a-frequency-mismatch)
finds a fixed-frequency gap and tests the invalid unequal-frequency replacement.
A fresh backward investigation retains the actual four pole classes and
initialized period; merely excluding rational telescoping is already defeated
by an archived model. No consequence of actual avoidance is established. The
log owns bounds and outcomes. V/M4 remains open under the unchanged contract.

The backward pass found no new mechanism and remains unadopted. The
[prime-dilation test](m4-two-adic-reflection.md#prime-time-dilation-does-not-supply-a-second-scalar-action)
then separated time dilation from the unproved scalar action on the selected
real closure. It adds no visit or Lean result. A fresh-context discovery pass
is testing a changed mechanism against this accumulated failure map; the log
owns its bound and outcome. Repeating the logarithmic/missing-digit source
screen without changed hypotheses is suspended.
