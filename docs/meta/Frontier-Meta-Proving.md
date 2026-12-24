# How a small agent team can pursue a frontier proof

**Research strategy brief · 24 December 2026 · π disjunctivity**

Give each research session one decision to change. For example, can a proposed lemma distinguish the decimal orbit of π from an orbit that misses a digit? If the answer is no, a short counterexample can save weeks of formalization. If the answer is yes, name the exact property of π the proof still needs.

The long-term objective is a checked proof or disproof of the intended theorem. The immediate experiment is whether a few agents can **increase useful, verified progress per token** across many sessions. The strategy below works with a notebook and Lean. [Proof Ledger](Proof-Ledger.md) makes it searchable and measurable.

## 1. Fix the target before allocating effort

The project's November handoff specifies every finite decimal word, including leading zeros, occurring contiguously after the decimal point of π. The working convention takes digits by floors, starting at offset zero. For a general base b ≥ 2 and x ≥ 0, put

    yₙ = fractionalPart(bⁿ x)
    digit(n) = floor(b yₙ)
    C(w) = [a/bᵏ, (a+1)/bᵏ)

Here k is the word length and a its base-b value. Keep k alongside a. The words 007 and 7 have different intervals. Terminating expansions use trailing zeros. The empty word is automatic.

The useful bridge is that w occurs at n exactly when yₙ belongs to C(w). Thus occurrence of all words is equivalent to the closure of the orbit in ℝ being [0,1]. Every open interval inside (0,1) contains an entire sufficiently fine base-b cell. Conversely, every nonempty word cell contains an open interval, so density gives a hit. The endpoints enter by closure. Requiring uniform frequencies would strengthen the target to normality and increase the burden.

**Start from the checkout.** Inspect the current definitions, theorem signatures, axiom reports, active branches and recent notes. Map the example above to existing declarations and mark completed work for reuse. The handoff establishes intent only. This brief makes no claims about the current build. If the bridge is complete, use it as a regression test and move directly to the first unresolved implication.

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

One person or model can perform the roles sequentially. Reserve independent contexts for decisions where shared history is most likely to bias the result.

1. **Select a bottleneck.** The coordinator writes the exact target, current strongest result, unresolved implication, available assumptions and a cheap test that could reverse the decision. Prefer a question that affects several branches. Keep a small allowance for a genuinely different representation even when its immediate payoff is uncertain.
2. **Generate two independent approaches.** Give one builder the relevant verified lemmas and prior attempts. Give a second the same problem and underlying definitions with prior strategic conclusions withheld. Ask for different mathematical mechanisms. Two agents rewriting the same proof sketch count as one approach.
3. **Challenge the first fragile step.** A critic gets the proposed implication. Ask for a minimal counterexample, hidden quantifier change, circular premise or misuse of a generic theorem. Distinguish a mathematical objection from a missing library lemma.
4. **Share selectively.** Exchange a short statement, evidence and unresolved assumption. Have each builder identify one idea from the other route that could discharge its own missing premise. Preserve the initial independent proposals for comparison.
5. **Verify the consequential fragment.** Check fragile definitions and interfaces early. Formalize a long argument once its key implication survives criticism. Rebuild from pinned sources, inspect transitive axioms and have a separate reviewer compare the formal statement with the intended claim.
6. **Decide and hand off.** Continue if a new fact changes the next experiment. Pause if the same unresolved premise survives the budget. Reopen when an identified assumption, theorem, tool or representation changes. After verification, simplify the proof and extract reusable lemmas while preserving the statement and axiom policy.

A reasonable first allocation for ten comparable sessions is four on the strongest route, two on independent alternatives, two on criticism and verification, one on synthesis and one on process experiments. Adjust for the actual quota. These are trial settings. A check belongs in every round even when there is no dedicated verifier session.

## 4. Worked round on the π problem

**Question.** Can irrationality alone force the decimal orbit to be dense?

- **Work backward.** Fix a word w. It suffices to prove the orbit enters its cell. Ask what estimate would give even one hit. A positive lower bound on the number of hits by some finite N(w) suffices. An asymptotic frequency theorem would do far more work.
- **Invert the question.** Describe the set of x whose orbit avoids the cell forever. This gives a concrete family to test against any proposed sufficient condition.
- **Use contradiction carefully.** Assume there exists one fixed word avoided at every offset. Deduce a consequence incompatible with a proved property of π. The logical reversal alone supplies no such property.
- **Attack a toy claim.** Consider x = Σ over j ≥ 1 of 10 raised to −j². Its decimal expansion has ones at square positions and zeros elsewhere. It misses 2. The gaps between ones grow without bound, yet ones recur infinitely often, ruling out eventual periodicity. Hence x is irrational. This is an informal counterexample to the proposed general implication, ready for independent checking.
- **Revise the route.** The critic has ruled out irrationality as the sole premise. Preserve the orbit formulation. Ask the builder to name an additional property, show exactly where it excludes this example, and identify separate evidence that π satisfies it. If the new property merely restates density, record the equivalence and avoid counting it as a reduction in difficulty.

**Transfer and recombination.** A constructed decimal stream containing successive enumerations of all words supplies explicit witnesses. A symbolic-dynamics argument may turn witnesses into orbit hits. Combine these by specifying the interface “given w, produce an offset.” The enumeration supplies that interface by construction. The missing input for π remains a way to produce or guarantee witnesses. This example isolates which part transfers.

A second trap is the distinction between the additive orbit of n times an irrational and the multiplicative orbit of 10ⁿ times that irrational. Check the iterate in every retrieved theorem. Similarly, a result holding for almost every x leaves open whether π lies in the exceptional set. A finite computation can refute a proposed finite bound with certified digits. Any finite prefix still admits tails that permanently omit some sufficiently long word.

**Decision.** Retire the universal irrationality implication. Keep the interval bridge. Allocate the next exploratory session to a π-specific premise with an explicit falsification test. Do not spend another session proving that irrational numbers have nonrepeating expansions unless a named dependency needs it.

## 5. Use TRIZ to change the research process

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

Store four kinds of experience. Mathematical records contain checked statements and dependencies. Research records contain arguments, examples and unresolved gaps. Strategy records describe when a procedure applies and what would defeat it. Experiment records connect each procedure version to costs, outcomes and later reuse.

The teaching unit is a **decision with evidence**. Capture the observable choice, alternatives, decisive observation and next test. Then give a fresh agent a related problem with the result hidden. Ask it to choose a method and identify when to switch. Compare its choice with the recorded outcome. Repeating this on different problems tests whether the lesson transfers.

A candidate strategy can come from comparing two failed attempts. If both applied a theorem to the wrong iterate, propose “compare the iterated maps and quantifiers before retrieving proof bodies.” Version the rule. Test it on unseen examples including cases where the maps really are conjugate. Keep it only if it saves effort without suppressing valid transfers. The accumulated improvement lives in records, procedures and tools and can survive a model change.

### A compact assignment for the next agent

> State the exact implication you will investigate and the downstream goal it serves. Identify the cheapest observation that would change your recommendation. Work within the assigned budget. Return a checkable artifact or a scoped obstacle, the assumptions used, what changed, and one next decision. Label any unverified claim. If you recommend retrying an old approach, identify the changed condition.

## 7. Measure progress without rewarding busywork

Preselect meaningful obligations before the run. The primary comparison is the number of distinct preselected obligations discharged and independently accepted per million reported input plus output tokens, pooled across runs. Count each obligation once per arm. Include planning, retrieval context, failed attempts, review and repairs. Show raw counts, costs, elapsed time and model mix. Record cached usage separately according to provider semantics. Where usage is unavailable, compare matched quota windows or bounded sessions and label the denominator.

Track verified counterexamples, later reuse, duplicate attempts, reviewer time and new feasible approaches separately. A proof that eliminates an entire route matters even when the primary metric stays flat. Review the hardest remaining implication weekly. A rising score alongside an unchanged bottleneck is a reason to inspect the task selection.

**First experiment.** Freeze a set of independent project tasks with known acceptance tests. Compare ordinary Lean and source search against the same tools plus curated memory. Keep the model, budget and starting revision equal. Randomize order, isolate workspaces and exclude answers, downstream imports and later notes from both arms. Report paired wins, losses, ties and timeouts. Repeat on new task families before expanding the policy. Then compare shared versus initially blind exploration. Small samples guide the next trial and cannot establish a frontier success probability.

## 8. Optional support from Proof Ledger

[Proof Ledger](Proof-Ledger.md) implements the workflow without requiring agents to adopt a particular proof strategy.

| When the agent needs to… | Use the system to… | Main safeguard |
|---|---|---|
| Choose a missing lemma | Trace dependencies and open obligations | Separate actual Lean references from proposed implications |
| Transfer an idea | Search by type, operation, hypotheses and aliases | Inspect the exact instantiated statement |
| Avoid duplicate failures | Retrieve attempts with matching premises | Show scope and reopening trigger |
| Explore independently | Start from a restricted snapshot | Withhold previous conclusions and answer-bearing files |
| Review a strategy | Compare runs, budgets, accepted outputs and reuse | Include failures and record missing usage |

Begin with plain Markdown records if necessary. The first useful automation is a bounded answer to “what has already been tried under these assumptions, and what would change the outcome?”

## 9. Evidence and reading guide

- Pólya, *Mathematics and Plausible Reasoning* and *Mathematical Discovery*, offer practice generating conjectures. Schoenfeld, *Mathematical Problem Solving* (1985), develops the distinction between knowing methods and directing their use. Lakatos, *Proofs and Refutations*, illustrates criticism that changes definitions and lemmas. Use these as sources of candidate procedures.
- [MIT's mathematical problem-solving seminar](https://ocw.mit.edu/courses/18-a34-mathematical-problem-solving-putnam-seminar-fall-2018/) supplies practice material. For transfer tests, reserve unfamiliar project tasks too.
- [Michael Rubinstein's account of the Alpöge–Claude work](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/) distinguishes the original and shortened formalizations for RH and GRH for Dirichlet L-functions, verification and ongoing exposition. This motivates separate discovery, checking, simplification and explanation passes. It supplies no concurrency estimate here.
- [OpenAI's Navier–Stokes account](https://openai.com/index/navier-stokes-solution/) describes diverse groups, later sharing and a separate formalization phase at very large scale. The transferable hypothesis is that delayed sharing may preserve diversity. The account does not isolate its effect from compute or model changes.

These examples motivate experiments. None establishes that a small team can recover the effect of frontier-scale inference. The practical test is whether the next agent can make a better mathematical decision with less repeated work.
