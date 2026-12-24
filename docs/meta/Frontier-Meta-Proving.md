# Archived — How a small agent team can pursue a frontier proof

> **Historical source · 24 December 2026.** This brief preserves proposals and
> examples from that date. Do not execute its assignments, pilots or tooling
> instructions. Follow the [current meta-plan](../meta-proof-plan.md#operating-summary)
> and [workflow](../proof-workflow.md). See the [archive index](README.md).

**Research strategy brief · 24 December 2026 · π disjunctivity**

Give each research round one decision to change. For example, would a proposed proof of universal visitation still work if we changed only the initial value of the recurrence? A checked counterexample can rule out an entire class of arguments. A surviving proposal should identify the property of the actual orbit that does the work.

This brief complements the [meta-plan](../meta-proof-plan.md). The [proof plan](../proof-plan.md) owns the mathematical roadmap and the [workflow](../proof-workflow.md) governs execution. The experiments below ask whether a small team can make better mathematical decisions within the same budget. They grant no research, delegation or spending authority. The existing records and Lean suffice to try the methods. [Proof Ledger](../tools/Proof-Ledger.md) proposes optional search support.

## 1. Start at the open implication

The [formal target](../../PiDisjunctivity/Conjectures.lean) is `PiHexadecimalDisjunctivity`, defined as `IsDisjunctive 16 Real.pi`. Every finite hexadecimal word, including those with leading zeros, must occur contiguously after the radix point. The [digit convention](../problem-formulation.md) uses floors and starts at offset zero. For a word of length k and value m, the cell is [m/16ᵏ, (m+1)/16ᵏ). Keep k alongside m. The empty word is automatic. No frequency estimate is required.

The [blueprint](../proof-blueprint.md) indexes the checked word, cell and orbit-closure equivalences, the Bailey–Borwein–Plouffe (BBP) identity, the recurrence bridge and the vanishing tail. Reuse those results. For the current BBP route, write

    tₙ = fract(16ⁿ π)
    y₀ = 0
    yₙ₊₁ = fract(16 yₙ + bbpCoeff n)
    tₙ = fract(yₙ₊₁ + bbpTail n)

The open [M4 obligation V](../proof-plan.md#5-prove-the-missing-universal-visitation-theorem) is precise. For every real pair 0 ≤ a < b ≤ 1 and every natural threshold N, find n ≥ N with a < yₙ₊₁ < b. The index shift matters. The checked transfer uses late visits to absorb the tail. Tail decay alone supplies no visit. Final assembly belongs to M5.

Before choosing work, check the live declarations, [root audits](../../Test.lean), recent [research log](../research-log.md) and [M4 handoff](../m4-handoff.md). Distinguish checked results about other constants from evidence that discharges a premise for π.

## 2. Five levels of decision-making

This hierarchy is a proposed division of responsibilities. A technique can operate at several levels. Classify it by the decision it changes.

| Level | Decision | Methods | Output and cadence |
|---|---|---|---|
| 4 · Research process | Which habits or policies should change? | Liberating Structures TRIZ, controlled comparisons, retrospective review | One reversible rule change per review |
| 3 · Portfolio | Which questions deserve the next scarce model call? | Schoenfeld-style monitoring, independent exploration, staged sharing, stopping and reopening | Ranked questions, budgets and stopping conditions per round |
| 2 · Proof architecture | What chain of implications could reach the target? | Work backward, build intermediate goals, transfer from toy models, combine tools across fields | Diagram of implications with missing assumptions and alternative routes |
| 1 · Discovery and criticism | Which local claim is plausible and what could break it? | Pólya-style analogy, inversion, experiments, Lakatos-style criticism, adversarial review | Precise lemma, counterexample, revised hypothesis or scoped obstacle |
| 0 · Verification | Exactly what follows from which assumptions? | Direct proof, contradiction, construction, Lean checking, independent statement review | Reproducible artifact, dependencies and remaining obligations |

The flow goes both ways. A failed check at level 0 can expose a missing endpoint at level 1. A counterexample at level 1 can invalidate a proposed level 2 implication. Level 3 reallocates the next session. When several branches repeat the mistake, level 4 changes how agents select work. A typo rarely warrants a portfolio change.

## 3. Run one research round

Use the [M4-P1 procedure](../proof-workflow.md#m4-process-experiment-m4-p1), provisionally retained after its [three-cycle evaluation](../research-log.md#2026-12-22--m4-p1-three-cycle-process-evaluation). Keep its compact receipt in the existing research log. One researcher can explore alternatives sequentially. Required independent review remains a separate step.

1. **Select a bottleneck.** State the exact implication, known inputs, downstream use and bounded endpoint. Compare the expected learning or proof impact, total cost and uncertainty of tests. Prefer a costlier test when the additional learning warrants it within budget. For a new direction, do the [prior-work check](../meta-proof-plan.md#prior-work-when-a-direction-changes) early.
2. **Generate alternatives.** When delegation is authorized, try two different mathematical mechanisms. Give both builders the contract, definitions and essential counterexamples. As an experiment, withhold previous strategic conclusions from one builder initially. Preserve both proposals and check them against the full failure record before investing further.
3. **Challenge the first fragile step.** Ask for a counterexample, hidden quantifier change, circular premise or misuse of a theorem. Apply the [four-gate countermodel filter](../m4-cross-field-discovery-program.md#2-mandatory-4-gate-countermodel-filter) to candidates in that program. Distinguish mathematical failure from a missing library lemma or compiler error.
4. **Share selectively.** Exchange the claim, evidence and unresolved assumption. Have each builder identify one idea from the other route that could discharge its own missing premise. Two rewrites of the same mechanism count as one approach.
5. **Verify the consequential fragment.** Probe fragile interfaces through the library root early. Check a key implication before long formalization. Follow the [verification sequence](../proof-workflow.md#minimal-working-feedback-loop) and [independent review procedure](../gemini-review.md#current-user-directed-reviewer-replacement). Simplify while preserving the statement, dependencies and audits.
6. **Reassess.** Record what changed and the next test. Suspend refuted routes and specify what would justify reopening them. At a self-chosen bound, change the question or method and continue the authorized milestone. At a genuine interruption, save the obstruction and next inquiry under the [persistence protocol](../meta-proof-plan.md#persistence-and-stopping-conditions).

One possible trial over ten comparable sessions allocates four to the strongest route, two to alternatives, two to criticism and verification, one to synthesis and one to process experiments. Adjust to the actual budget. Every round still needs checks.

## 4. Worked round on the π problem

**Question.** Does the exact BBP forcing sequence guarantee universal visitation for every initial seed in [0,1)?

**Challenge the quantifier.** Keep every coefficient and replace y₀ = 0 by y₀ = α. The checked theorem [`exists_altered_seed_avoiding_bbpRecurrence`](../../PiDisjunctivity/BBP/AlteredSeedCountermodel.lean) gives a real α in [0,1) for which every positive iterate lies in (1/18, 14/15). Even the interval (0, 1/18) is missed at every positive step. This refutes the all-seeds claim. The original recurrence starts at zero and V remains open.

**Try a narrower transfer.** After a fixed coefficient index N, set a raw entry to e and advance by multiplying by 16 and adding the successive coefficients starting at `bbpCoeff (N + 1)`. For each fixed rational e, [`bbpRawEntry_hitsOpenIntervals_late_iff`](../../PiDisjunctivity/BBP/RationalEntry.lean) says that arbitrarily late visits by the fractional parts of these entries are equivalent to V. This interface uses a rational entry after an anchor. The counterexample allows a real seed before the first coefficient. The equivalence proves neither side.

**Decision.** Retire the argument that forcing alone suffices. For a new candidate, ask which step uses initialization, why it fails on the avoiding orbit and what independent evidence establishes it for the actual orbit. An unconditional proof for even one fixed rational entry would transfer. Merely choosing that entry leaves the visitation obligation intact.

Use this round as a regression test for retrieval and criticism. A finite search can challenge a proposed finite bound. An almost-everywhere result still needs a reason it applies to π, and an additive orbit theorem still needs a bridge to the multiplicative iterate.

## 5. Use TRIZ to change the research process

Here TRIZ means a retrospective on counterproductive habits. The [meta-plan’s inventive problem-solving TRIZ](../meta-proof-plan.md#triz-for-generating-and-improving-approaches) addresses tensions in mathematical approaches. The two exercises serve different decisions.

The [Liberating Structures exercise](https://www.liberatingstructures.com/creative-destruction) asks a group to imagine deliberately producing a disastrous result, recognize its own contributions and choose behaviors to stop. Here is a shortened adaptation for agents. Run it after several rounds or when progress stalls. Generate each list independently before combining it.

1. **Design failure.** How could we use the entire monthly allowance while learning nothing about the unresolved implication?
2. **Compare against evidence.** For each behavior, cite actual attempts, token records or diffs. Keep speculative risks separate from observed ones.
3. **Stop one behavior.** Assign an owner, a replacement practice, a review date and a condition for reversing the change.

| Failure recipe | Evidence to look for | Change to try | Check for unintended harm |
|---|---|---|---|
| Give every agent the same attractive sketch | Independent proposals use identical premises | Withhold strategy history in one session | Measure duplicate work as well as new approaches |
| Keep proving convenient side lemmas | No downstream obligation cites them | Require a named consumer before long formalization | Preserve a small exploratory allowance |
| Declare a field exhausted after a timeout | Closed branches cite only resource limits | Require a precise obstacle and reopening trigger | Watch for repeated unchanged retries |
| Send the entire notebook on every call | Retrieval consumes most input tokens | Send statements first and expand on demand | Audit missed hypotheses and omitted counterexamples |

TRIZ can reveal a policy worth testing. Its effectiveness here is an empirical question. Preserve a previous policy so a change that harms progress can be reversed.

## 6. Teach a team of frozen models to improve

Use the [existing project records](../proof-workflow.md#records-and-project-memory) for four kinds of experience. Mathematical records contain checked statements and dependencies. Research records contain arguments, examples and unresolved gaps. Strategy records describe when a procedure applies and what would defeat it. Experiment records connect each procedure version to costs, outcomes and later reuse.

The teaching unit is a **decision with evidence**. Capture the observable choice, alternatives, decisive observation and next test. Then give a fresh agent a related problem with the result hidden. Ask it to choose a method and identify when to switch. Compare its choice with the recorded outcome. Repeating this on different problems tests whether the lesson transfers.

A candidate strategy can come from comparing two failed attempts. If both applied a theorem to the wrong iterate, propose “compare the iterated maps and quantifiers before retrieving proof bodies.” Version the rule. Test it on unseen examples including cases where the maps really are conjugate. Keep it only if it saves effort without suppressing valid transfers. The accumulated improvement lives in records, procedures and tools and can survive a model change.

### A compact assignment for the next agent

> State the exact implication you will investigate and the downstream goal it serves. Choose an early test that could change your recommendation. Explain its expected value, cost and uncertainty. Work within the assigned budget. Return a checkable artifact or a scoped obstacle, the assumptions used, what changed, and one next decision. Label any unverified claim. If you recommend retrying an old approach, identify the changed condition.

## 7. Measure progress without rewarding busywork

**Formalization.** Preselect meaningful obligations. Compare distinct independently accepted obligations per million reported input plus output tokens, pooled across runs. Count each once per arm. Include planning, retrieval, failures, review and repairs. Show raw counts, costs, elapsed time and model mix. Record cached usage separately. Use comparable quota windows or bounded sessions when counts are unavailable and label the denominator.

**Discovery.** Record verified counterexamples, precisely scoped eliminations, newly feasible approaches and any reduction in the remaining hypotheses. State what decision each changed, its evidence level and whether V advanced. Track later reuse, duplicate work and review cost separately. The M4-P1 evaluation documented useful eliminations while V stayed open. It had no matched cost comparison. Neither rejection counts nor a growing library establish progress on V.

**First experiment.** Freeze a set of independent project tasks with known acceptance tests. Compare ordinary Lean and source search against the same tools plus curated memory. Keep the model, budget and starting revision equal. Randomize order, isolate workspaces and exclude answers, downstream imports and later notes from both arms. Report paired wins, losses, ties and timeouts. Repeat on new task families before expanding the policy. Then compare shared versus initially blind exploration. Small samples guide the next trial and cannot establish a frontier success probability.

## 8. Optional support from Proof Ledger

[Proof Ledger](../tools/Proof-Ledger.md) proposes a searchable view of the existing evidence. Its value depends on a comparison with the current workflow.

| When the agent needs to… | Use the system to… | Main safeguard |
|---|---|---|
| Choose a missing lemma | Trace dependencies and open obligations | Separate actual Lean references from proposed implications |
| Transfer an idea | Search by type, operation, hypotheses and aliases | Inspect the exact instantiated statement |
| Avoid duplicate failures | Retrieve attempts with matching premises | Show scope and reopening trigger |
| Explore independently | Start from a restricted snapshot | Withhold previous conclusions and answer-bearing files |
| Review a strategy | Compare runs, budgets, accepted outputs and reuse | Include failures and record missing usage |

Start with the existing Markdown records. The first useful automation is a bounded answer to “what has already been tried under these assumptions, and what would change the outcome?”

## 9. Evidence and reading guide

- Pólya, *Mathematics and Plausible Reasoning* and *Mathematical Discovery*, offer practice generating conjectures. Schoenfeld, *Mathematical Problem Solving* (1985), develops the distinction between knowing methods and directing their use. Lakatos, *Proofs and Refutations*, illustrates criticism that changes definitions and lemmas. Use these as sources of candidate procedures.
- [MIT's mathematical problem-solving seminar](https://ocw.mit.edu/courses/18-a34-mathematical-problem-solving-putnam-seminar-fall-2018/) supplies practice material. For transfer tests, reserve unfamiliar project tasks too.
- [Michael Rubinstein's account of the Alpöge–Claude work](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/) distinguishes the original and shortened formalizations for RH and GRH for Dirichlet L-functions, verification and ongoing exposition. This motivates separate discovery, checking, simplification and explanation passes. It supplies no concurrency estimate here.
- [OpenAI's Navier–Stokes account](https://openai.com/index/navier-stokes-solution/) describes diverse groups, later sharing and a separate formalization phase at very large scale. The transferable hypothesis is that delayed sharing may preserve diversity. The account does not isolate its effect from compute or model changes.

These examples motivate experiments. None establishes that a small team can recover the effect of frontier-scale inference. The practical test is whether the next agent can make a better mathematical decision with less repeated work.
