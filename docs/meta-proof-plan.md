# Proof strategy, discovery and continuous improvement

This is the current strategy for choosing research, running a cycle and changing
course. The [proof plan](proof-plan.md) owns the mathematics and acceptance
contracts. The [workflow](proof-workflow.md) owns execution and checks. The
[blueprint](proof-blueprint.md) indexes declarations and open hypotheses.

## Operating summary

Next session: <!-- current-prompt --> [Current prompt](session-prompts.md#current-prompt-m4-with-carbon-and-astra).
Only an invoked task authorizes work. Preserve its scope, budget, worker limits
and [stopping conditions](#persistence-and-stopping-conditions).

For the current M4 prompt, **Gemini Carbon supervises**. Use **ChatGPT Astra**
selectively for [independent discovery and strategy](#cross-model-collaboration).
Reserve a fresh, uninvolved Astra reviewer for [acceptance](gemini-review.md#current-user-directed-reviewer-replacement).

1. **Restore the decision.** Check the branch, working tree, exact contract,
   declarations, audits, latest [log](research-log.md) and [handoff](m4-handoff.md).
   Resume the last question and review count. What evidence would change the next decision?
2. **Choose the test.** Name the first gap, consumer, open premises, alternatives,
   expected learning, total cost, uncertainty and bound. Predict what a positive,
   negative or inconclusive result would change. Check prior work on a new direction.
3. **Find a path.** [Work from both ends](#5-finding-a-path-through-intermediate-objects).
   Describe what each side supplies or needs. Search other fields for the missing
   operation. Test the weakest connection before building on it.
4. **Build, challenge, repair and combine.** [Retire false claims](#6-the-proving-cycle).
   Recheck each substantive replacement. Separate mathematical gaps from tool
   failures. Use conditional Lean probes to clarify what remains.
5. **Verify and decide.** Finish the same [short receipt](proof-workflow.md#cycle-procedure-and-compact-receipt).
   Record evidence, remaining obligations, decision, next test and any reopening
   condition. Obtain [independent review](gemini-review.md#current-user-directed-reviewer-replacement)
   at the required gates.
6. **Reassess, audit the basis, and continue.** Review the decision each cycle,
   the [strategy and shared basis point every three](#9-periodic-evaluation-and-strategy-revision)
   (sooner on a repeated same-wall stall or frame-level impostor seal) and the
   [process every nine](#10-improving-the-proving-process). Update the non-blocking
   [plain-English Frame Card](#asynchronous-human-outside-the-frame-check-ins) at
   strategy reviews and handoffs. These intervals are provisional. None ends an
   authorized milestone.

## 1. Mission and measures of progress

The target is [hexadecimal disjunctivity of π](../PiDisjunctivity/Conjectures.lean).
Every finite word, including leading zeros, must occur. Frequencies are unnecessary.
Keep **root objects** (`Real.pi`, hexadecimal word cylinders, `Int.fract (16^n * Real.pi)`,
and fixed rational-affine transforms `(r : ℝ) * Real.pi + (s : ℝ)` for fixed
`r s : ℚ` with `r ≠ 0` via [AffineOrbit.lean](../PiDisjunctivity/AffineOrbit.lean))
distinct from **frame-specific objects** (`bbpRecurrence`, `bbpPartialSum`, `R_{N,k}`).
The problem formulation and [OrbitCriteria.lean](../PiDisjunctivity/OrbitCriteria.lean)
do not depend on BBP. For the BBP-frame route, [M4 requires](proof-plan.md#5-prove-the-missing-universal-visitation-theorem)
the recurrence initialized at zero, every real interval with 0 ≤ a < b ≤ 1,
every natural threshold N and some n ≥ N with a < yₙ₊₁ < b (`V`). Because B2–B4
connect `V` and late open-interval visits of `Int.fract (16^n * Real.pi)`
bidirectionally, an unconditional non-BBP proof of late open-interval visits for
`Real.pi` (or for `(r : ℝ) * Real.pi + (s : ℝ)` with fixed `r s : ℚ`, `r ≠ 0`,
chosen outside the interval and threshold quantifiers) discharges `V` and
`H(Real.pi)` equally well. B3 supplies tail decay. B4 still needs late visits
and P3 needs open-interval visits. V, Hπ, T and π disjunctivity remain open.
M5 owns final conjecture assembly.

Report outcomes separately. State the evidence level and the before/after
obligation, including unchanged premises.

| Outcome | What warrants reporting it |
| --- | --- |
| π proof progress | A checked implication applies to the actual target and discharges or demonstrably weakens an open obligation. Show the consumer and the improvement. |
| Discovery | A counterexample, scoped elimination, necessary distinction, useful reduction or feasible new test changes a decision. State whether V advanced. |
| Standalone mathematics | A result for another constant, paper or library has its own value. Identify any outstanding transfer to π. |

Distinguish experiments, informal arguments, conditional results and kernel-checked
theorems. An equivalence can improve access while leaving both sides open.
Report explicit gaps instead of percentages of an unknown proof. Lines, guard
counts, rejected ideas and publication work measure other things.

## 2. Five levels of decision-making

| Level | Question | When to change level |
| --- | --- | --- |
| 0 · Verification | Does the claimed application check under the stated assumptions? | Repair elaboration locally. Escalate a semantic mismatch to the lemma. |
| 1 · Discovery | What would establish or refute this claim? | Repeated dependence on the same missing property calls for a different construction. |
| 2 · Proof architecture | Which chain of implications could reach the target? | When distinct chains need the same unsupported step, audit their shared basis point and reconsider the portfolio. |
| 2.5 · Basis point | Which early reduction or coordinate representation do all active chains share, and what structure of π did it discard? | When countermodels mimic everything visible in the current frame or `R_same ≥ 2`, launch a bounded orthogonal-basis scout without thrashing. |
| 3 · Portfolio | Which questions and basis tracks deserve the next block of effort? | Repeated selection of known dead ends or monoculture lock-in calls for process review. |
| 4 · Process | Which habit helped or hindered decisions? | Test one reversible change and use the evidence to guide later choices. |

## 3. Proof strategy and research portfolio

Work backward from the exact theorem. Sketch the shortest known route and an
alternative when useful. Label each implication with its hypotheses and evidence.
Compare the chance of decisive learning, magnitude of proof impact, distinctness
of the mechanism, uncertainty and total cost through review and integration.
A costlier affordable test can be the better choice. Avoid quotas and automatic
preference for cheap checks.

Reserve room for a different construction or a synthesis of suspended approaches
when the likely gain justifies it. Compare proposals by what makes the implication
true. Two presentations relying on the same missing estimate are one mechanism.
Keep [current route choices](proof-plan.md#current-m4-priorities) in the proof plan.

### Basis-point audits and bounded multi-basis exploration

Logical equivalence does not guarantee equal proof-search tractability. Even a
lossless `↔` reduction (such as `PiHexadecimalDisjunctivity ↔ V`) fixes one
coordinate frame and hides global properties of `π`. In an AI + Lean repository,
autoregressive context priming, existing module APIs, published literature
framing (such as 1D Bailey–Crandall rational forcing), and strict scope
compliance create strong **representation lock-in** and sunk-formalization bias.
Conversely, switching bases every time a lemma is hard causes unproductive
thrashing. Balance persistence and basis diversity with five rules:

1. **Five-coordinate defining menu of π.** At strategy reviews and basis audits,
   check whether active work sits inside a single characterization of `π` and
   whether another coordinate supplies the missing constraint (see
   [candidate non-BBP bases](m4-non-bbp-candidate-bases.md) for prioritized
   mechanisms, boundary exclusions, and `Gate 0`–`Gate 1` contracts):
   (i) radix series (BBP `∑ A(j) 16^(-j)`),
   (ii) exponential group kernel (`e^(iπ) + 1 = 0`),
   (iii) tunable multidimensional period integrals and Padé/Beukers families
   with nonvanishing Wronskians,
   (iv) Gaussian/cyclotomic and multi-radix Machin/Euler decompositions
   coupling `2`-adic and odd-prime scales, and
   (v) modular, theta, or continued-fraction representations.
2. **Bounded `K = 2` Core + Scout portfolio (provisional reversible pilot).** On
   a constrained budget (while preserving the one-active-helper/reviewer
   ceiling), avoid both `K = 1` monoculture and wide parallel swarms. Retained as a
   **provisional allocation after the [Cycle 9 process review](retrospectives/retrospective-2026-12-26-m4-cycle9.md)**
   (tracking protected Scout share, decisions changed, and surviving `π`-specific
   obligations at Cycles 12 and 18), maintain at most **`K = 2` active mathematical tracks** in steady
   state (~75–80% Primary track + ~20–25% Orthogonal-Basis Scout, time-sliced
   or via one bounded Astra scout; when run in a separate worktree, use
   `scout/<id>-<slug>` branches per
   [branch and worktree naming](proof-workflow.md#branch-and-worktree-naming)).
   Use `K = 3` only for a one-cycle
   `Gate 0`–`Gate 1` paper/exact-arithmetic scout tournament at a strategy
   review to pick the single `#2` scout; never run multiple unscreened Lean
   formalization tracks in parallel. Do not interrupt a high-`VoI` binary test
   already queued on the Primary track—finish that decisive check first, then
   run the scout at the review/stall trigger. At Cycle 9 (and subsequent process
   reviews), compare cumulative scout cost (including unsuccessful scouts),
   eliminated mechanisms, new constraints, and displaced primary work against
   single-primary execution.
3. **Four-stage cost-escalation funnel (`Gate 0`–`Gate 3`) before Lean spend.**
   Keep orthogonal-basis scouts out of Lean until they earn formalization budget,
   while **preserving every mandatory independent changed-file acceptance review
   gate** on any committed documentation, countermodel, or roadmap diff from any
   stage:
   - **Gate 0 (Paper Litmus Filter — single-pass check, ~2–5% of a cycle's cost,
     unmeasured order-of-magnitude estimate):** Black-box symbol-substitution
     check against pre-cached generic Cantor points (`ξ ∈ 3 + K_w`), frame
     countermodels (`4C`, `F`), and period analogues (such as `Π_q^(-1)` in
     `𝔽_q((T^(-1)))`). `Gate 0` receipts must explicitly distinguish:
     (i) *target-domain counterexamples* satisfying every premise of the claim,
     (ii) *frame-specific countermodels* defeating a restricted mechanism, and
     (iii) *cross-domain analogues* (such as positive-characteristic `Π_q^(-1)`)
     motivating closer scrutiny without automatically refuting a real-number
     theorem. Only (i) and (ii) warrant immediate rejection of their
     corresponding claims.
   - **Gate 1 (Exact-Arithmetic Scale & Slack Probe — paper/Python only, no Lean):**
     Test downstream-aligned dynamical invariants—such as Wronskian rank and, for
     reduced rational approximations `p_n / q_n` (`gcd(p_n, q_n) = 1`,
     `q_n = 2^(a_n) * q_{n,odd}` with `q_{n,odd}` odd), the multiplicative order
     `ord_{q_{n,odd}}(16)` (the least `t ≥ 1` with `16^t ≡ 1 (mod q_{n,odd})`)
     and `2`-adic preperiod `⌈a_n / 4⌉` compared against the usable shift window
     where `abs(16^t * (p_n / q_n - π))` stays within the target interval's
     explicit interior error margin—across scales against impostors, check
     simplified carry-free `𝔽_q((T^(-1)))` analogues where informative, and
     estimate asymptotic exponent slack `Δ = Gain - Loss`.
   - **Gate 2 (Adversarial Paper Bridge):** Reduce the candidate on paper to
     root interval hitting ([OrbitCriteria.lean](../PiDisjunctivity/OrbitCriteria.lean)
     / [AffineOrbit.lean](../PiDisjunctivity/AffineOrbit.lean))—or to a
     separately stated, strictly weaker open benchmark on `π` itself (kept
     explicitly distinct from a sufficient bridge to universal visitation)—and
     subject it to an exploratory adversarial critic pass (which **never**
     substitutes for independent changed-file acceptance review). Passing
     `Gate 2` requires surviving with **at most one** (including zero, when the
     paper proof is already complete) **non-conjunctive, non-reformulative**
     remaining analytic obligation that supplies an identifiable new source of
     leverage on `π` and a discriminating next test (`↔` reformulations of `V`
     or bundled conjunctions of old gaps do not pass).
   - **Gate 3 (Lean Formalization Investment):** Only `Gate 2` survivors earn
     Lean proof implementation investment; both `Gate 3` Lean changes and any
     committed `Gate 0`–`Gate 2` documentation/roadmap artifacts undergo normal
     independent changed-file acceptance review.
4. **Portfolio decision metrics (no fake completion percentages).** Compare
   tracks using: (a) expected Value of Information per total cost (`VoI / Cost`,
   retaining uncertainty), (b) **Same-Wall Recurrence Count (`R_same`)** —
   consecutive cycles reducing to the same underlying missing estimate in new
   notation, (c) **Frame-Artifact vs. True-Impostor diagnosis** — whether a
   blocking countermodel mimics `π` itself or only what the current frame kept
   (e.g., `4C(n)` sums to `0` and fools only local-pole frames), (d) asymptotic
   exponent slack `Δ`, and (e) **Traction-Ladder Rung** (`Rung 0`: `↔`
   reformulation; `Rung 1`: carry-free/restricted-prime analogue or new
   countermodel class eliminated; `Rung 2`: new unconditional theorem on `π`,
   such as pushing `(δ, 1 - δ)` visits past `δ < 1/17` or non-`2`-automaticity).
5. **Symmetric route-stopping and demotion criteria (no sunk-cost immunity).**
   Stopping a route freezes active cycle spend while retaining all checked Lean
   modules for reuse under normal build and audit validation. Incumbent BBP and
   Scout routes obey the **same four triggers**:
   - *Hard Asymptotic Refutation (`Δ < 0`):* Minimum method losses provably
     exceed maximum gain at target scale → **Retire permanently**.
   - *Representation Sufficiency Seal (Impostor Wall):* Every tractable
     invariant visible in the frame is shared by an avoiding/collapsing impostor,
     and separation requires an identity native to another basis → **Suspend
     immediately** (do not assign scout expenditure to a sealed route; promote an
     eligible unrefuted scout if available, or open a fresh bounded investigation
     in the basis housing that identity).
   - *Three-Cycle Premise-Renaming Stall (`R_same = 3`):* Three consecutive
     cycles yield only `↔` wrappers or repaired claims hitting the same open
     estimate, with zero new countermodel class cleared and zero Traction-Ladder
     advance → **Freeze / Demote from Primary** with an explicit Reopening
     Condition (promoting an eligible unrefuted scout if one is active, or
     selecting a new bounded investigation rather than promoting any rejected
     candidate).
   - *Portfolio Dominance Crossover:* An eligible Scout clears `Gate 1` +
     `Gate 2` with higher `VoI / Cost` while Primary stalls → **Carbon promotes
     the Scout to Primary within M4**, retaining the outgoing Primary in the
     Scout slot only if it remains unsealed/eligible for scout expenditure (and
     suspending it otherwise). Carbon records any such in-scope priority change
     in the log and proof plan and flags it prominently on the Frame Card for
     review at the next user check-in without halting unattended M4 work; any
     change extending beyond M4's root visitation target, M5 boundary, or
     budget/trust rules still requires prior user authorization.

### Framing-bias circuit breakers and clean-room scouts

Minimize autoregressive, API, and literature framing bias with three habits:

- **Clean-room scout prompts.** When consulting a fresh helper on an orthogonal
  basis, omit BBP files, `bbpRecurrence`, and 1D Bailey–Crandall framing from
  the initial prompt. Supply only the root goal (`closure (hexadecimalOrbit Real.pi) = [0,1]`
  and fixed rational-affine invariance `(r : ℝ) * Real.pi + (s : ℝ)` for fixed
  `r s : ℚ`, `r ≠ 0`), the representation-free `Gate 0` barrier sheet
  (distinguishing target-domain Cantor `3 + K_w` counterexamples, frame
  countermodels, and cross-domain period analogues), and a one-line exclusion
  noting that Track A already covers 1D BBP rational recurrences. Restore full
  repository history before substantive `Gate 2`–`Gate 3` investment.
- **Terminology hygiene.** Never label adapter-specific sequences (`y_n`, `S_n`,
  `H(z)`, `R_{N,k}`) "native problem objects"; call them `<Frame>-frame objects`
  and reserve `root objects` for `Real.pi`, digits, cylinders, and `hexadecimalOrbit`.
- **No in-frame defensiveness.** When the user or an independent reviewer
  questions a foundational basis or proposes an outside angle, do not
  reflexively defend the incumbent route from sunk formalization. Explicitly
  list what the incumbent frame discards, test the outside angle fairly at
  `Gate 0`, and compare both on expected `VoI / Cost`.

### Asynchronous human outside-the-frame check-ins

Human spot-checks from outside day-to-day tactic work are a high-leverage
antidote to framing bias, provided they **never block unattended autonomous
persistence** and **never bury the human in internal frame jargon**.

1. **Five-line plain-English Frame Card.** Maintain a five-line card at the top
   of the active handoff ([m4-handoff.md](m4-handoff.md), templated in
   [handoff-template.md](handoff-template.md)), updated at every strategy review
   and session/budget handoff in **everyday plain language (no project-defined
   Lean names, internal variable/label codes, or unexplained specialist terms)**:
   (1) *Main Goal*, (2) *Main Approach (~80% provisional pilot)*,
   (3) *What This Leaves Out About π*, (4) *Backup Approach (~20% provisional
   pilot)*, and (5) *Where We Might Be Fooling Ourselves* (one blunt sentence
   naming why the current main approach might be a mirage, plus any pending or
   executed change of the main approach). Keep technical details in the
   surrounding handoff below the card.
2. **Natural non-blocking touchpoints.** Pair human frame reviews with natural
   session boundaries—allowance/session resets, 9-cycle process reviews, and
   Primary-basis swap recommendations—never pausing mid-block inside an
   authorized run.
3. **Reusable outside-the-frame red-team questions.** At check-ins (or self-audits
   when operating unattended), test the portfolio against five plain-language prompts:
   - *Strip away project definitions: what exact properties of π does our current
     approach actually use, and could a non-π number share all of them?*
   - *What hidden coordinate assumption do all of our active priorities share?*
   - *Are we working here because it nears π, or because 30+ Lean files make
     this neighborhood convenient?*
   - *If our primary track fails 10 cycles from now, what killed it—and can we
     test that failure mode on paper today?*
   - *How would we state our exact bottleneck to a geometer or CS theorist who
     has never heard of BBP?*

### Cross-model collaboration

Carbon owns the research question, resource allocation, verification, integration
and final recommendation within the user's scope. Astra contributes another
line of reasoning. Different models may still share blind spots. Judge the
contribution by the evidence it adds to Carbon's provisional decision.

| Trigger | Assignment for Astra | Carbon's next decision |
| --- | --- | --- |
| A major connection is missing or the same premise recurs | Work independently from the other end of the proof. Propose intermediate objects, a first gain and a way to test it. | Compare dependencies, then test the most informative difference. |
| A construction fails on a countermodel | Invent a repair that preserves the useful part and explains what changes on that model. | Reapply the gates to the new claim or suspend it with a reopening condition. |
| Two paths stop at different gaps | Try joining them, possibly through a third object. Identify the exact connecting lemma and losses. | Test the join before extending either path. |
| A source or Lean interface blocks progress | Extract the decisive argument or reconstruct a narrowly scoped application from stated inputs. | Check the source or application independently and retain every missing premise. |
| A consequential argument survives | Challenge it with the full evidence, or reconstruct it independently from permitted inputs. | Resolve objections before investing further. Reserve separate acceptance review. |

Use the [assignment protocol](proof-workflow.md#carbon-and-astra-assignments).
Rotate who invents and who challenges. Sometimes give Astra the initial
construction and have Carbon seek counterexamples. For a valuable failed
candidate, compare independent repairs before sharing proposals. Routine
edits and repeated confirmations rarely justify another call.

### Resolving disagreements

State the smallest proposition or choice on which the recommendations diverge.
For a factual disagreement, check the primary statement and its hypotheses.
For correctness, seek a proof, exact counterexample or kernel check. For
applicability, test the proposed transfer at the stated scale. For competing
architectures, compare what each supplies and design a bounded test with
different predicted outcomes. For priorities, Carbon weighs impact, learning,
cost and uncertainty. For process disputes, plan a reversible comparison.

Record the evidence, decision, reason and residual uncertainty in the same
cycle entry. Agreement is no proof. A vote or supervisor preference cannot
resolve a mathematical objection. Keep unresolved premises visible and block
acceptance when they affect the claim.

## 4. Cross-field exploration and mathematical synthesis

Search by **what the proof needs to do**. For instance, avoidance may need to
impose a constraint, arithmetic to force an incompatible one, and a third
construction to let both constraints act on the same object. A list of fields
leaves the hard question unanswered.

For a promising source, inspect the primary technical argument. Record four
short lines in the existing investigation or log when useful.

- **Obstruction.** What could the original method not do?
- **Mechanism.** Which construction, identity or inequality supplied that ability?
- **Conditions.** Which hypotheses, scale, sign and losses made it work?
- **Transfer.** What would play each role here? State the first unproved connection and a test.

A theorem that fails as a direct input may still contain a useful construction.
Conversely, similar terminology supplies no translation. Check the actual maps,
quantifiers and pointwise hypotheses. Allow several connecting objects. Look for
a common representation in which one approach's conclusion satisfies another's
premise, including across branches that failed for different reasons.

### Prior work when a direction changes

For a materially new research direction or opening, do a bounded prior-work
search early, before substantial development. Search the exact mathematical
structure and nearby generalizations, not just the conjecture's name. Check
primary statements and relevant public Lean developments; distinguish an exact
prior result, an applicable general theorem, a related method, and a hypothesis
mismatch. Inspect actual definitions and theorem types before claiming a Lean
match, and distinguish source inspection from rebuilding and axiom auditing.

Before suggesting that an intermediate result is original, search its exact
statement and plausible alternative formulations again. Record the sources,
remaining bridge and search limits in the existing mathematical owner/log.
Use "new to this project" for a locally closed gap. No matching search result
leaves originality undetermined; it does not establish a new literature result.
Separate Codex review also does not mean external human peer review.

Reuse the existing source map for small refinements of an already assessed
route; repeat searches when the statement, mechanism or hypotheses change
materially. A search bound is a reassessment checkpoint, not a reason to stop
authorized research. Record unavailable evidence and continue useful independent
work without making unsupported priority or formalization claims.

## 5. Finding a path through intermediate objects

### What the Alpöge–Claude account suggests

[Alpöge's account, pp. 1–4](https://alpo.ge/remark.pdf) describes recognizing
a version of Stepanov's argument in work on Siegel zeros and identifying the
missing role of multiplicity. A finite-field Fourier argument suggested a
repeatable operation. An automorphic determinant gave a first gain from one
to two. Chaining theta lifts offered a way to repeat the gain. Alpöge credits
Claude with proposing about √X lifts for a sum of length X. A preliminary cost
estimate still left an exponent of 2/3, motivating further work on the losses.

The [outline of the shortened proof, steps 5–10](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf)
explains the eventual balance between divisibility and size. The announcement
gives a retrospective timeline, with explicit uncertainties. The exposition
explains why a construction works. Neither establishes how alternatives were
ranked. The following is our adaptation to test.

### How to choose the next object

1. **Find a solved analogue.** Include incomplete approaches to related problems.
   Identify a specific obstruction the analogue shares.
2. **Decompose its proof.** For each useful object, write down the operation it
   enables and the exact output used next.
3. **Locate the break.** Remove a hypothesis unavailable here. Which operation
   stops working? Which parts of the proof still survive?
4. **Seek substitutes.** Search by that operation in other fields. Reprove a
   solved toy case differently if it lets us remove the troublesome dependence.
   Specify the retained obstruction and the missing transfer back.
5. **Work from both ends.** Forward, derive properties of available objects.
   Backward, derive sufficient conditions for the target. Try an object on which
   both sets of constraints can be expressed. Neither side has to reach the other
   in one cycle.
6. **Test one nontrivial gain.** State the smallest case in which the proposed
   object supplies something the old construction lacked. Test against the
   strongest relevant countermodel. Record exactly what would fail there.
7. **Try to repeat it.** Identify what survives composition, which parameters
   drift and whether the next application still meets its hypotheses.
8. **Calculate the required strength.** Work back from the final estimate or
   quantifiers. Compare gain with all losses at the needed scale. Check
   uniformity, thresholds and endpoint cases before investing in iteration.
9. **Repair a specific deficit.** Seek another mechanism that addresses the
   measured loss or supplies the missing premise. Retest the modified connection.
10. **Preserve partial paths.** Record what each fragment takes and gives, its
    evidence and where to resume. At strategy review try joining fragments
    across routes. Keep valid fragments even when a proposed join fails.

Use the steps that resolve the current uncertainty. A productive next object
can expose a precise obstruction, supply a missing operation or make competing
mechanisms distinguishable. If a candidate merely renames the open condition,
look for a different operation.

### Worked decision for π

Take the [initialized comparison](proof-plan.md#current-m4-priorities).
Two [dyadic results](../PiDisjunctivity/BBP/DyadicComparison.lean) expose
a tempting connection.

**Forward.** At arbitrarily large dyadic anchors, the rational prefix gives
fine coverage over a complete period. The tail estimate controls certain
shifts at the same anchors.

**Backward.** To obtain a visit to (a, b), `dyadic_frozen_prefix_hit_transfer`
needs a prefix phase in `(a + dyadicShadowError s, b)` at a permitted shift
`j = h * (s + 3) + v` under its bounds on s, h and v. It yields a visit at
recurrence index `2 ^ s + j + 1`. For V this strategy seeks such witnesses
at arbitrarily large anchors for every interval.

**Test the join.** Does full-period coverage put a hit among those shifts?
The [paper comparison](m4-fourier-windows.md#both-resources-alone-do-not-supply-selected-target-hits)
preserves both resources while missing (3/4, 7/8) at the selected phases.
Retire that inference. Keep the transfer. Ask which property of the actual
initialized prefix controls placement on the permitted shifts. First check
whether the comparison shares it, then ask how to establish the property
and the placement implication independently. A single finite hit leaves
the late-visit requirement open.

**Check other paths before reusing the idea.** The [altered-seed theorem](../PiDisjunctivity/BBP/AlteredSeedCountermodel.lean)
keeps the BBP coefficients but changes the initial real seed and misses
(0, 1/18) at every positive step. This rules out forcing alone for all seeds.
The [rational-entry equivalence](../PiDisjunctivity/BBP/RationalEntry.lean)
uses a fixed rational entry after an anchor. An independent proof of late
visits there would suffice. Choosing the entry alone leaves V open.

## 6. The proving cycle

### Review the plan at each bounded endpoint

**Before work**, open one [cycle receipt](proof-workflow.md#cycle-procedure-and-compact-receipt).
Run a short stop-doing check. What activity would look productive while leaving
this uncertainty untouched? Compare with actual failures. Replace that activity
with a test that could change the decision. A discovery question is sufficient
when no candidate lemma exists.

**During discovery**, separate these roles in time or, when authorized, across
researchers. One researcher can run all four passes. Independent acceptance
review remains separate.

| Role | Deliverable |
| --- | --- |
| Builder | Give the strongest candidate and its first fragile step. Where useful, develop an alternative from a different mechanism before criticism. |
| Adversary | Test for false quantifiers, circular assumptions, omitted losses and countermodels. Give a specific failure or the surviving gap. |
| Patcher | Retire a refuted claim immediately. When informative, try one or two bounded repairs. State the changed assumption or construction, why the counterexample may fail and a new test. |
| Synthesizer | Match what one fragment supplies to what another lacks. Give the connecting lemma, including parameter ranges, or explain the mismatch. |

Apply the [four gates](m4-cross-field-discovery-program.md#2-mandatory-4-gate-countermodel-filter)
to every candidate in that program, including repairs, before deep development
or Lean work. Keep its [handoff checks](m4-cross-field-discovery-program.md#discovery-handoff).
A failed gate stops development of that candidate. Record whether the claim
was refuted or a premise merely lacks evidence. Skip empty repair rounds. Suspend a
mechanism with a reopening condition when continued repairs offer no new test.
A timeout leaves a question unresolved.

**At the bound**, compare the outcome and cost with expectations. What changed,
what remains open and what could the next test resolve? Continue, narrow,
combine, replace or suspend the route. Record the reason and continue within
scope under the [persistence protocol](#persistence-and-stopping-conditions).

## 7. Mathematical invention and recovery

### When mathematical progress stalls

#### Recognizing stuckness

Slow discovery can still change decisions. Reassess early when attempts keep
returning to the same premise, only notation changes, or the next test has no
distinguishable outcomes. If the evidence, assessment and next question remain
unchanged, identify the smallest obstruction and change the source of ideas.
Use the [workflow](proof-workflow.md#handling-a-failed-attempt) for compiler,
library or environment failures.

#### Recovery protocol

| Difficulty | Change to try | Evidence to seek |
| --- | --- | --- |
| The direct claim seems too strong | Work backward or assume permanent avoidance | A weaker sufficient condition or forced consequence |
| A solved example uses unavailable structure | Change the proof of the toy example | A construction independent of the missing feature |
| A counterexample survives every proposed statistic | Isolate the structure it lacks | A testable distinction independently available for π |
| Each route supplies only part of an estimate | Compare inputs and outputs across fields | A joint object and a first connecting lemma |
| A numerical separation looks promising | State a falsifiable claim and challenge boundary cases | An exact counterexample or a named proof obligation |
| Repeated attempts share the same assumptions | Reconstruct independently from the contract and failure record | A genuinely different mechanism or sharper obstruction |

Use [countermodels and controlled extensions](https://terrytao.wordpress.com/career-advice/be-sceptical-of-your-own-work/)
and [competing hypotheses](https://worthylab.org/wp-content/uploads/2019/05/platt1964.pdf)
as discovery aids. Keep speculation in Markdown. A change of perspective can
be a separate backward pass by the same researcher.

### TRIZ for generating and improving approaches

Adapt [inventive TRIZ](https://aitriz.org/pages/triz) to mathematical tensions.
Name two requirements that obstruct each other within a method. Inventory
available resources and the desired result under the unchanged contract.
Try separating scales or cases, reversing the argument, adding an intermediate
object, removing an unnecessary component or turning a liability into an
advantage. Convert the change into an exact claim and a discriminating test.
A design tension alone proves no contradiction. The [process exercise](#10-improving-the-proving-process)
addresses habits separately.

## 8. Verification and knowledge retention

Use Lean in both directions. After applicable discovery gates, probe a fragile
interface through the library root early. Prove a conditional implication with
the missing premise as an explicit parameter. Try weaker hypotheses and inspect
what the proof consumes. Return the revised sufficient condition to discovery.
Typechecking alone cannot establish logical minimality or supply that premise.

Follow the [verification sequence](proof-workflow.md#minimal-working-feedback-loop),
[trust rules](dependencies-and-trust.md) and [independent Astra review](gemini-review.md#current-user-directed-reviewer-replacement).
Instantiate the claimed interface in boundary checks. Separate exact or certified
counterexamples from numerical hints. Disclose all evidence limits.

Keep one decision with its evidence in the [existing records](proof-workflow.md#records-and-project-memory).
Link the contract, alternatives, decisive observation and next test. For a
partial path, include the available output, needed input, missing implication
and reopening trigger. A fresh researcher should be able to choose the next
test without rediscovering a known failure.

## 9. Periodic evaluation and strategy revision

The supervisor counts completed bounded research cycles in the log across
sessions, starting at one on the first authorized cycle after adoption. A cycle
is one question with a recorded decision, including an inconclusive one.
Parallel workers, repairs and verification passes within it share the same
count. Record interrupted work and resume its count without double-counting.
Old M4-P1 entries stay historical.

| When | Decision |
| --- | --- |
| Each cycle | Assess what the test taught us. Name the next test. |
| Every third cycle | Review the portfolio and update the mathematical plan wherever choices change. |
| Every ninth cycle | Also evaluate the process and the review intervals themselves. |
| Earlier | Revisit strategy immediately on a changed premise, counterexample affecting the plan or altered interface. Review the process at a milestone or persistent systemic stall. |

Early reviews do not reset scheduled counts. Combine coincident reviews in one
receipt. At a resource stop preserve any pending review in the handoff. Never
extend the budget to reach a scheduled review.

### Strategy review

At each scheduled strategy review Carbon first records its provisional ranking.
Within the authorized budget, ask a fresh Astra context to assess the same
evidence without that ranking. Request the bottleneck, an overlooked join or
prematurely suspended path, and up to three ranked investigations with costs,
uncertainties and reversal conditions. Reconcile the lists using the
[disagreement procedure](#resolving-disagreements). If consultation is unavailable,
record the limit and complete the strategy review locally.

1. Reconstruct the shortest credible chain to the exact target. Compare open
   premises with the previous review. Which obstacles recur across routes (`R_same`)?
2. **Run the Basis-Point Audit.** Name the coordinate frame or early reduction
   shared by active tracks, check the five-coordinate defining menu of `π` for
   discarded structure, test whether blocking countermodels are frame artifacts,
   and check all active tracks (including BBP) against the four symmetric
   stopping/demotion criteria. If `R_same ≥ 2`, a frame-level impostor sealed
   the previous statistic, or no orthogonal scout is active, run or advance a
   bounded `Gate 0`–`Gate 1` clean-room scout under the `K = 2` portfolio rule.
3. Inspect partial paths for new joins (including whether an orthogonal scout
   supplies a missing premise for a checked conditional bridge). Consider a
   synthesis cycle if joining fragments has high value.
4. Rank the next questions by likely learning (`VoI / Cost`), impact, cost,
   uncertainty, Traction-Ladder potential, and basis diversity. Decide what to
   retain, reorder, combine, replace or suspend and what would reopen it.
   Explain an unchanged strategy or monoculture retention explicitly.
5. Record the decision once in the log and refresh the five-line plain-English
   Frame Card at the top of the handoff. Change [route priorities](proof-plan.md#current-m4-priorities)
   and contracts in the proof plan within authorization, dependencies and open
   hypotheses in the blueprint, execution changes in the workflow and strategy
   rules here. Link evidence in the handoff. Flag any in-scope Primary/Scout
   basis swap prominently on the Frame Card for user review at the next
   check-in, and escalate changes outside authorized scope to the user. Never
   weaken the target.

## 10. Improving the proving process

Use [Creative Destruction](https://www.liberatingstructures.com/creative-destruction)
at process review. Imagine how to spend a block learning nothing. Compare
that list with actual decisions, missed hypotheses, duplicated effort, premature
closures, review findings and costs. Distinguish observed patterns from risks.
Choose one evidenced habit to stop or retain the current policy with reasons.
For a change, name the owner, replacement, review point and rollback condition.

### Evaluating cross-model work

At the ninth cycle and each scheduled process review thereafter, ask Astra to
audit Carbon's allocations, repeated assumptions, premature closures, neglected
paths and review burden, including the cost of using Astra. Carbon compares this
assessment with its own and records a decision. Use the same fallback as for
strategy review. Combine both questions in one advisory assignment when due
together. Keep changed-file review separate.

For the first nine research cycles after adoption, compare Carbon's recorded
next step before an optional consultation with the actual decision afterwards.
Look for a distinct mechanism, usable join, repaired claim, material defect or
well-supported change of priority. Track later reuse, duplicated work, failed
calls and preparation, review and integration effort. Preserve the difference
between a changed decision and progress on V. Report missing cost data.

Retain a type of optional consultation if a concrete benefit justifies its cost.
Narrow or drop repetitive calls, or defer judgment with a test if evidence is
thin. A before/after account cannot establish a causal model advantage. For a
stronger test use comparable independent tasks under the controls below.
Never vary mandatory acceptance review as an experiment.

### Lightweight evaluation

Use the existing receipt and [retrospective convention](../AGENTS.md#bounded-proof-research).
Test a change against the current fallback with comparable tasks, starting
revision, model, acceptance criteria and total budget. Include failures, timeouts,
retrieval, preparation, review and repairs. Record elapsed time and usage only
where measurable. Report raw outcomes and denominators. Account-wide readings
cannot identify worker costs. A small unmatched sample cannot establish speedup.

Start by asking whether a repair or synthesis led to a useful test that the
initial criticism missed. At the first strategy review, compare the actual
examples with their pre-repair decisions. At the first process review, weigh
later reuse and reporting burden. Simplify the added recording or adjust the
intervals if their cost exceeds the evidence gained. Preserve the existing
early test, compact receipt, budget, trust, persistence and review gates.

Other trials need a specific problem and an adoption criterion set in advance.

- **Exploration.** Compare shared versus initially independent proposals. Supply
  the contract, essential failures and countermodels to both. Withhold only
  strategic conclusions initially. Restore full history before investing.
  Measure duplicate work as well as distinct viable mechanisms.
- **Learning across sessions.** On fresh comparable tasks with outcomes hidden,
  compare ordinary search with curated decisions. Exclude answer-bearing files
  and downstream imports from both arms. Vary order and report wins, losses,
  ties and timeouts. Check whether lessons transfer to a different task family.
- **Formalization.** Preselect meaningful obligations. Count distinct independently
  accepted obligations once per arm against comparable recorded cost. Evaluate
  discovery separately by decisions changed and remaining assumptions.

Adopt, revise, defer with a trigger or drop the change. Preserve evidence in the
log and link any dated retrospective. Test optional tooling only against a
demonstrated recurring cost, including setup, maintenance, a failure case and a
working fallback. Start with Markdown and existing tools. [Proof Ledger](tools/Proof-Ledger.md)
remains a proposal. The [archived briefs](meta/README.md) provide background only.

## Persistence and stopping conditions

Within an invoked research milestone, keep pursuing its objective through
unsuccessful approaches. A finite bound chosen by the agent controls one
experiment or cycle; reaching it requires reassessment and selection of the
next cycle, not renewed user authorization or a final incomplete answer.
User-imposed budgets and tool/host limits remain binding. Never silently prolong
the same uninformative experiment: record its outcome, change the question,
method or evidence sought, and state the next bound.

When no promising candidate is available, make discovery the next task. Ask
what structure the failed methods ignored, what a countermodel fails to retain,
or which smaller claim would distinguish two mechanisms. A justified research
question needs a connection to the target and a way to learn; it need not come
with a plausible proof already in hand. Use the [recovery protocol](#recovery-protocol) to
generate such questions. Keep conjectures explicit and retain informative
failures. There is no fixed quota of failed candidates that exhausts a milestone.

When proposing a BBP-specific invariant, identify which relevant recorded
countermodel lacks it, or make testing that distinction the next inquiry. If
consecutive cycles reach the same unsupported implication without new learning,
change the source of ideas: use a bounded fresh-context critique/ideation pass
when delegation is already authorized and available, supplying the exact target
and compact failure record. Otherwise reconstruct the argument from those facts
in a separate backward or model-problem pass. Do not count renamed claims as
new approaches. Keep refinements to this protocol here and link from other records.

Suspend a route when evidence warrants it; do not equate that with abandoning
the objective. A stop is appropriate at the accepted endpoint, an explicit user
pause/stop or scope change, an applicable user/host resource limit, or a genuine
external blocker after useful authorized alternatives are exhausted. Difficulty,
an open lemma, or the agent's inability to think of a next step is a discovery
problem, not an external blocker. Tool failures still obey their own bounded
recovery rules. An incomplete required review stops acceptance; continue useful
independent work if available without bypassing that review.

For an actual interruption, record its cause and a concrete continuation
question in the existing log/handoff, even if the next task is exploratory.
Do not present the interruption as completion or demand a new estimate before
research can resume. On continuation, restore the unchanged contract, failed
approaches and pending question before choosing the next bounded investigation.
Progress reports explain learning and the next inquiry; they are not substitutes
for that inquiry. This policy grants no new scope, tools, spend or permissions,
and makes no claim that more effort must solve the problem.

## Maintained decisions and evidence

The two-milestone observation requested by
[Carbon Q2](agy-reports/carbon-review-improvements-review.md#items-and-dispositions)
is now available in the [B2 evaluation review](agy-reports/b2-improvements-review.md#cost-and-usefulness-observations)
and [B3 review](agy-reports/b3-review.md). They support focused reporting:
B3's reviews produced two useful audit improvements, while repeated inventories
added bulk. Retain required reviews and concise D/I/Q dispositions. Different
scopes prevent a causal speed or detection-rate claim. Continue ordinary review
receipts; no additional benchmark reviews or permanent reporting trial is needed.
Use the [compact receipt](gemini-review.md#evidence-utilities-and-retention);
raw telemetry is captured and inspected without routine Markdown transcription.

The [B3 adoption handoff](b3-process-improvements-handoff.md) maps retrospective
lessons to the workflow and review procedure. The [tool evaluation](b2-tool-evaluation.md#persistent-installation-and-native-host-follow-up)
owns actual capabilities and remaining limits; the [workflow](proof-workflow.md#source-adaptations)
records source adaptations. Evaluate benefits on subsequent work, without
repeating completed pilots or obsolete installation proposals.

<!-- Preserve historical incoming anchors without restoring old execution plans. -->
<a id="b1-completion-and-next-bounded-task"></a>
<a id="b1-process-adoption--2026-11-25"></a>

The [B1 process handoff](process-improvements-handoff.md) records early root
probes, exact audits, record ownership and capture checks.

<a id="carbon-review-guidance-adoption--2026-11-25"></a>

The [Carbon guidance handoff](carbon-review-improvements-handoff.md) records
adversarial guides and whole-cycle dispositions. The
[current procedure](gemini-review.md) owns their operational requirements.

The [M4 Cycle 9 retrospective](retrospectives/retrospective-2026-12-26-m4-cycle9.md)
evaluates the first nine unified Carbon + Astra cycles (`K = 2` Core + Scout
portfolio, five-coordinate Level 2.5 Basis-Point Audit, selective Astra
consultations, and acceptance-review reporting friction). It retains the
provisional `K = 2` (`~80% / ~20%`) funnel and `3` / `9` cycle review intervals
(enforcing protected Scout execution at `R_same ≥ 2` without resetting direct-`V`
stall counts on weaker `Rung 2` benchmarks, and recording protected Scout time,
changed decisions, and new `π`-specific obligations at Cycles 12 and 18) and
adopts Carbon's pre-review evidence reconciliation pass against the Cycle 7–8
baseline of `4.5` total review passes (`3.5` focused rechecks) per cycle.

The [M4 Cycle 12 retrospective](retrospectives/retrospective-2026-12-26-m4-cycle12.md)
completes the scheduled three-cycle (`Cycles 10–12`) evaluation of Carbon's
7-point Pre-Review Evidence Reconciliation Pass and `K = 2` portfolio alongside
the second five-coordinate Level 2.5 Basis-Point Audit. Across Cycles 10–12,
observed mean total passes were `4.0` (`3.0` focused rechecks, with $r_{10} = r_{11} = r_{12} = 3$)
vs. `4.5` (`3.5` focused rechecks) across Cycles 7–8 (without claiming causation
across heterogeneous cycle scopes), while initial checklist wall time averaged
`2.90` min (`< 5` min ceiling, `12` total pre-review catches, `0` Lean
contract/proof defects across `35` public theorems, and `~3.5` min cumulative
delta-recheck time across Cycle 12's three focused rechecks); the pass is
retained through Cycle 18 with one bounded-cost (`< 2` min per focused recheck,
tracked separately) delta-recheck sharpening before every focused recheck
(copying literal Lean signatures, literal `receipt.txt` `KEY=VALUE` fields, and
exact per-file owner-vs.-summary attributions verbatim in caller dispositions,
while distinguishing mechanical discrepancies from mathematically generative
review findings), and `K = 2` (`~80% / ~20%`) is retained for Cycles 13–15 with
both tracks starting at `Gate 0`–`Gate 1` paper/exact-arithmetic and Core vs.
Scout wall-clock minutes recorded explicitly per cycle.

Deferred to-do (2026-12-25): write up the pre-compiled multi-gate barrier filter,
Basis-Point Audit methodology (questioning representation lock-in under bounded
compute without thrashing), and accompanying Lean barrier-wrapper code as a
rigorous paper with an extracted frozen companion artifact repo at submission;
tracked in [standalone-paper-draft.md](standalone-paper-draft.md#deferred-publication-and-companion-artifact-plan).
