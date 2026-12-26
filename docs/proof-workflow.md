# Bounded proof research workflow

Established 2026-11-24 by executing [the meta-plan](meta-proof-plan.md).
The mathematical roadmap remains [proof-plan.md](proof-plan.md); the
[blueprint](proof-blueprint.md) indexes its dependencies and the
[research log](research-log.md) records actual attempts and validation.
This workflow authorizes no additional research, services, or workers.
For M4, follow the [independent Astra review procedure](gemini-review.md#current-user-directed-reviewer-replacement).
This review exception grants no broader delegation authority.

Use the [meta-plan](meta-proof-plan.md) to evaluate and revise the mathematical
route and this workflow at bounded endpoints. Completed process trials and tool
capabilities are recorded in their [handoff](b2-improvements-handoff.md), with
the [B3 process adoption](b3-process-improvements-handoff.md) recording later changes.

## Source adaptations

The original sources below were read on 2026-11-24. Repository revisions are
the `main` commit IDs returned during that inspection. Only methods were
adapted; no external code, prompts, Lean declarations, or packages were copied
into the project.

| Source and inspected version | Adopted here | Omitted or changed |
| --- | --- | --- |
| [A Minimal Agent for Automated Theorem Proving, v1](https://arxiv.org/html/2602.24273v1), §3 and §4.1 | Small proof proposals, compiler feedback, concise memory of outcomes, and a separate statement review. | No proposer/reviewer services, external search service, or automated retry loop. Its benchmark ablations support iterative refinement in that setup, not a guarantee for this conjecture or each instruction here. |
| [mini-Lean-agent, v1](https://arxiv.org/html/2610.17331v1), §2 | Shell/file access, local library search, scratch experiments, pinned compilation, and checking the submitted statement separately from proof generation. | No framework installation or Comparator dependency. Existing explicit type checks, definition checks, exact axiom guards, and source diff review are our local acceptance checks; they are not a reproduction of the paper's independent clean-environment evaluator. |
| [Goedel-Architect, v1](https://arxiv.org/html/2606.06468v1), §2; [repository README at `300d69e`](https://github.com/goedelarchitect/goedel-architect/blob/300d69e97c91a2a498091c898e736af69f391960/README.md) | A dependency/status graph, explicit hypotheses, and recording false claims separately from difficult proofs. Revise a failed proposed route while retaining checked statements. | A Markdown index replaces LeanArchitect and unproved Lean skeletons. No extra Lean library, `sorry_using`, server, model API, or parallel agents. No change to our toolchain to match the framework's example project. |
| [Aletheia, v2](https://arxiv.org/html/2602.10177v2), §2.2–2.3 | Review the statement, candidate argument, and sources as a separate task; admit unresolved gaps and then revise. | One session performs distinct generation and criticism passes. This is not an independent reviewer or fresh context, and natural-language approval never replaces kernel checking. System-level results do not establish a measured gain from this local review instruction. |
| [lean4-skills at `3f913c6`](https://github.com/cameronfreer/lean4-skills/blob/3f913c66251b8712bb58e6ce83a453fa96e3f94f/plugins/lean4/skills/lean4/SKILL.md), core principles, capabilities, file handling, and blocked-work guidance | Search before proving; preserve statement contracts; compile incrementally; inspect actual signatures and axioms; record the exact obstruction. | Selected guidance only, not an installed skill or slash-command suite. Shell search replaces LSP-first and helper-script instructions. Our source headers, import conventions, and strict no-placeholder policy take precedence over its templates. |
| [lean-lsp-mcp README at `7932203`](https://github.com/oOo0oOo/lean-lsp-mcp/blob/7932203d79db213852db215835bd79c943bb99b0/README.md), features, setup, and REPL setup | Consider live goals/diagnostics if a demonstrated bottleneck warrants them; retain shell fallback. | No Lean MCP tools were exposed in this session. Nothing installed or configured; compatibility with `v4.37.0-rc1` was not tested. The optional REPL recipe adds a direct Lean dependency and must not be followed under this project's policy. |

The papers provide evidence about their tested systems and benchmarks. This
pilot verifies that the selected workflow works for an elementary reduction;
it measures neither comparative proving performance nor progress on the open
visitation argument.

## Records and project memory

| Record | Responsibility |
| --- | --- |
| [Meta-plan](meta-proof-plan.md) | Strategy for monitoring, evaluating and revising the proof plan and proving process. |
| [Proof plan](proof-plan.md) | Sole mathematical roadmap and exact milestone contracts. |
| [Blueprint](proof-blueprint.md) | Declaration/dependency/status index retaining every unproved hypothesis. |
| This workflow | Operational implementation and verification sequence. |
| [Research log](research-log.md) | Concise dated outcomes linked to validation/review evidence. |
| [Handoffs](handoff-template.md) | Restart baseline, contracts, pitfalls, and acceptance evidence as dated snapshots. |
| Review reports (or a handoff's review section) | Exact review scope, evidence limits and every finding's disposition. |
| [Retrospectives](retrospectives/) | Dated lessons and proposed improvements; adoption is recorded separately. |
| Progress updates (`docs/progress-updates/`) | User-requested dated progress snapshots (`progress-update-for-cycle-XXXX-YYYY-MM-DDTHH:MM.md`); non-competing orientation records subordinate to [proof-plan.md](proof-plan.md) and [research-log.md](research-log.md). |
| [README](../README.md) and [session entry point](proof-attempt-session-prompt.md) | Short orientation and authoritative links. |
| [Session prompts](session-prompts.md) | One current execution prompt; archived prompts remain historical. |

Use the existing log and handoffs as project memory; do not create a competing
status ledger. Any agent-managed memory should hold stable preferences and
pointers only. Verify branch state, audit counts, and next tasks from the actual
checkout. Memory never overrides explicit user instructions. No global memory
or configuration is changed by this convention.

Keep dated snapshots intact, including their then-current next-task proposals.
Update authoritative records when facts change, and link from orientation pages
instead of repeating mutable status prose. Retain all hypotheses when shortening
conditional-result summaries. New handoffs use the linked template; process-only
milestones explicitly say that theorem contracts and indices are unchanged.
Keep any prompt-required `PROGRESS.md` to a short pointer to those records.
Do not copy their inventories, review findings or acceptance receipts into it.

Before a context handoff or actual interruption, record the exact open target,
the latest learning, failed approaches with reasons, the next investigable
question and its proposed bounded check, and any pending tool/review handle.
State why work is interrupted; an exhausted agent-chosen cycle is a checkpoint,
not a session stopping condition. After compaction or resumption, read these
pointers and the live checkout, then continue the already authorized objective.
Do not treat a status question, correction or process improvement as cancellation
unless the user says so. Historical stopping proposals yield to current user
instructions and the [persistence protocol](meta-proof-plan.md#persistence-and-stopping-conditions).

Keep lightweight continuation notes during the work. If a real interruption or
exhausted review recovery prevents validation/review, leave those notes
uncommitted in the working tree and report their unreviewed state; resume the
required checks before committing. A desire to finalize a clean partial handoff
is not itself a reason to terminate research early. This permits preserving
work, not accepting or committing unreviewed results.

## M4 process experiment M4-P1

The original three-cycle trial is [complete and evaluated](research-log.md#2026-12-22--m4-p1-three-cycle-process-evaluation).
It helped eliminate routes. V remained open and comparative efficiency was
unmeasured. Retain its early separating test and short receipt. Use the
[meta-plan](meta-proof-plan.md#operating-summary) for decisions and the new
review intervals. Do not restart the old trial or renew its budget.

### Cycle procedure and compact receipt

Use one short [research log](research-log.md) entry per bounded research
question. Carry the [cycle number](meta-proof-plan.md#9-periodic-evaluation-and-strategy-revision)
across sessions. Aim for 6–12 lines and link full statements and evidence.
Do not omit hypotheses to meet a length target. Copy only the relevant lines.

```text
Research cycle <number> · <date> · <question and intended consumer>
Before — known output → missing implication → sufficient condition, open premises
Choice — alternatives, expected learning, total cost, uncertainty and bound
Test — decisive check and possible decisions for pass / fail / inconclusive
After — evidence and limits, π obligation before and after, other outcomes
Repair or synthesis — provisional decision before repair, change, test result and remaining gap
If consulted — Carbon's prior choice, Astra's contribution, disagreement, evidence and cost
Decision — reason, cost if known, next bounded question or reopening condition (track R_same & Traction-Ladder rung)
Review when due — strategy/basis-point or process decision, Frame Card update, changed record, next review
```

Before substantive development, record:

- **Question and use:** the first unsupported implication, proposed lemma or
  discovery question, its downstream consumer and all still-open premises.
- **Test choice and expected value:** estimate the useful learning or proof
  impact, likelihood of a decision-changing result, and uncertainty alongside
  total cost: preparation, execution, validation, review and integration. Compare
  plausible alternatives when the tradeoff matters; qualitative estimates or
  ranges with reasons suffice. The user prefers a more expensive test when its
  substantially greater expected usefulness justifies the cost within the
  authorized budget. Do not minimize cost or mechanically maximize a benefit/
  cost ratio when a cheap test offers negligible absolute gain.
- **Decision and bound:** choose relevant initialization/countermodel, signed
  complement, scale/shift or anchor-rarity checks, not a fixed quota. Explain
  an inapplicable screen. State positive, negative and inconclusive result
  interpretations and why the selected test's expected benefit warrants its
  cost, plus its effort bound within the active budget.

Before a repair or synthesis, record the decision you would make without it.
Perform the chosen test before downstream development that relies on its
result. If the test itself needs substantial setup, include that setup and its
validation in the usefulness/cost decision and build only what the test needs.
For formalization, name the justified consumer and probe the interface
through the library root early. Sound diagnostic or reusable infrastructure
may still be worthwhile: state that role rather than calling it a visit.

At the ordinary checkpoint, finish the same entry with:

- **Outcome and evidence:** what was proved, refuted, clarified or inconclusive;
  which obligation changed or remained open; checks/review pointers and limits.
- **Decision and cost context:** continue, narrow, change the question or suspend
  this route, with a reason and the next bounded test. Compare the expected
  learning with what occurred; compare cost estimates with observations where
  possible. Record reporting burden, timestamps and allowance checkpoints when
  available; otherwise say not measured. Account-wide rounded usage cannot
  identify route/model costs.

If the same unsupported premise remains without new learning, change the next
question or evidence source; do not merely rename or extend the same claim.
This suspends a route, not the authorized milestone. Preserve required reviews,
failed attempts and meaningful negative results. No theorem/report count is a
success score, and no new dashboard, service or trial-only reviewer is needed.
Progress updates lead with established learning, the open step and the next test.

### Evaluation, adoption and rollback

At [strategy review](meta-proof-plan.md#strategy-review), compare the current
partial paths and note any change in priorities or its absence. At
[process review](meta-proof-plan.md#10-improving-the-proving-process), assess
the decisions gained, missed failures, repeated work and reporting burden.
Use the same entry and link any retrospective. Record the last completed cycle
and any unfinished review in the handoff. Suspend or simplify an unhelpful
experiment while retaining the base workflow and required checks. A strategy
review cannot replace independent changed-file review.

## Read and coordinate by dependency

Locate relevant headings with `rg` before reading long documents. Read bounded
sections to answer the next question, plus the required instructions and review
guides in full. Retrieve only the tool signature needed next. If output is
truncated, narrow the read; do not repeatedly request the same broad dump.
Keep one compact acceptance checklist with evidence pointers in the task notes
or handoff, rather than creating another status document.

When delegated work produces files, assign distinct scratch-file ownership and ask
each worker to deliver a final immutable path, exact declaration names/types,
verification command and result, and an explicit completion signal. The parent
integrates only after that signal and checks the result through the intended
interface. A worker needing a later revision delivers a new path and receipt;
it must not rename or edit a delivered file while the parent consumes it.
The parent owns production edits. This protocol grants no delegation authority.

### Carbon and Astra assignments

For the [current M4 prompt](proof-attempt-session-prompt.md) Carbon supervises
and owns production changes. Use the available authorized channel for Astra.
Check actual model, permissions, usage limits and capacity for required review
before each handoff. Run at most one helper or reviewer at a time under this
prompt. Reuse the same research cycle number across passes. No nested delegation.

1. **Choose a decision.** Use the [trigger table](meta-proof-plan.md#cross-model-collaboration).
   Record Carbon's provisional next step and what would change it before
   consultation. Keep it outside the initial packet for independent work.
2. **Choose a mode.** Start a fresh context without inherited discussion for
   independent work. Give access only to the relevant authorized inputs.
   If prior conclusions are visible, label the pass informed. Never withhold
   constraints, known failures, countermodels or material evidence to claim
   independence. Restore the relevant history before substantive investment.
3. **Send a bounded assignment.** Use the template below for research or
   advice. A helper returns evidence and stops at its assigned bound. Keep
   discovery read-only on Lean sources. Any implementation needs explicit
   scratch ownership and the applicable [handoff gates](m4-cross-field-discovery-program.md#discovery-handoff).
4. **Integrate.** Inspect the actual result and independently verify decisive
   claims. Compare mechanisms and test joins. [Resolve disagreements](meta-proof-plan.md#resolving-disagreements)
   and finish the cycle receipt. Log actual model and role, context limits,
   timeouts, costs where measurable and what changed. Preserve failed or
   partial returns as such.

| Mode | Material to supply | Expected return |
| --- | --- | --- |
| Independent exploration | Exact problem, established facts, essential failures and constraints. Omit preferred strategy and proposed solution initially. | A candidate path and its first unsupported step |
| Clean-room orthogonal-basis scout | Root goal (`closure (hexadecimalOrbit Real.pi) = [0,1]` + fixed rational-affine invariance `(r : ℝ) * Real.pi + (s : ℝ)` for fixed `r s : ℚ`, `r ≠ 0`), representation-free `Gate 0` barriers (distinguishing target-domain Cantor `3 + K_w` counterexamples, frame countermodels, and cross-domain period analogues), and one-line exclusion of the incumbent frame (`bbpRecurrence` / 1D Bailey–Crandall forcing). Omit BBP files/definitions initially; restore full history before `Gate 2`–`Gate 3` investment. | A non-BBP candidate basis, its `Gate 0` survival classification, and a `Gate 1` exact-arithmetic scale/slack check |
| Collaborative synthesis | Both proposals, full relevant history, inputs, outputs and losses | A connecting lemma or demonstrated mismatch |
| Adversarial examination | Complete argument, relevant sources, assumptions and evidence | Strongest objection, surviving gap and distinguishing test |
| Independent reconstruction | Exact claim and permitted inputs with the derivation withheld | Independently derived steps or the point reconstruction fails |

```text
Assignment — role, mode, exact objective, consumer and revision
Inputs — definitions, established facts, open premises, constraints, countermodels
Context — relevant files, prior failures, what is initially withheld
Limits — permitted tools and sources, ownership, budget and bounded endpoint
Return — objects and functions, implications, first gap, countermodel assessment
Evidence — verification status, limits, possible repair or refutation, next test
```

If an optional helper is unavailable, skip the call and use a separate local
pass within scope. Never label this independent cross-model evidence.
[Acceptance review](gemini-review.md#current-user-directed-reviewer-replacement)
requires a separate, uninvolved reviewer and the full review packet. An
advisory response, including a critique or reconstruction, cannot fill that role.

#### Operation-first retrieval and two-step re-grounding

When running a clean-room orthogonal-basis scout or cross-field discovery query
([research-multipliers-plan.md](research-multipliers-plan.md#6-multiplier-4-pi-blind-operation-first-retrieval-protocol)),
prevent autoregressive lock-in to Bailey–Crandall / base-16 BBP folklore by
issuing an initial **$\pi$-blind, operation-first** retrieval prompt before
re-introducing $\pi$:

1. **Strip $\pi$ and incumbent-frame names from the initial query.** Omit
   `Real.pi`, $\pi$, `BBP`, `bbpRecurrence`, `Bailey–Crandall`, `hexadecimal`,
   and "normality of $\pi$." When pasting negative-knowledge context into the
   initial constant-blind prompt, use `--pi-blind` (reserving
   `--exclude-basis bbp` for $\pi$-aware clean-room scouts and Step 1
   re-grounding below):

   ```sh
   uv run --locked --offline python tools/query_obstructions.py --pi-blind
   ```

   This projects the non-BBP entries of
   [obstructions-index.json](obstructions-index.json) into `< 40` lines of
   constant-blind (`theta`, `base b = 2^k`) summaries with an automated lexical
   guard against $\pi$/hexadecimal, camelCase `Pi`/`Hex`, and BBP-frame tokens.
   Manual semantic inspection of the final prompt remains mandatory, since
   lexical guards cannot rule out indirect semantic framing leakage.

2. **Use the operation-first prompt template:**

   ```text
   Problem class (constant-blind, operation-first):
   - Available objects: Let b = 2^k (k >= 1) and let theta in R \ Q be a fixed
     transcendental constant specified by <abstract structure, e.g., a family of
     exact linear forms A_n * theta - B_n = I_n from rational-kernel integrals
     with nonvanishing consecutive determinants W_n = A_n B_{n+1} - A_{n+1} B_n != 0
     and reduced denominators q_n = 2^(a_n) * q_{n,odd}, OR a compact infinite
     forward (x b)-invariant circle accumulation set Omega_b(theta) subset R/Z>.
   - Missing operation needed: Force topological orbit density
     closure({b^n * theta mod 1 : n in N}) = [0, 1] (late visits to every
     nonempty open interval (u, v) subset [0, 1]) WITHOUT proving uniform
     frequency equidistribution or two-sided exponential-sum decay.
   - Known representation-free obstructions (must survive all):
     (1) Uncountable missing-word Cantor sets K subset [0, 1] omitting a base-b
         digit block of sufficiently large length m >= m_0(b, eps) (at b = 2,
         omitting a single digit collapses to {0, 1}, whereas omitting longer
         binary blocks m >= 3, m -> infinity achieves Hausdorff dimension
         > 1 - eps) carry full-measure points xi with optimal irrationality
         exponent mu(xi) = 2, Mahler S-number exponents w_d(xi) = d for all
         d >= 1, normality in every integer base multiplicatively independent
         of b, and all-base normality of xi^2.
     (2) 2-automatic (equivalently b-automatic) series achieve transcendence
         with optimal irrationality exponent mu = 2 while having linear base-b
         subword complexity p_b(m) = O(m) (omitting base-b blocks at every
         sufficiently large length m, and for b >= 4 using only two base-b digits).
     (3) Nonvanishing 2x2 determinants W_n != 0 allow integer-form cancellation
         gcd(A_n, B_n) | |W_n| when A_n, B_n in Z (or denominator-cleared row
         GCDs dividing the cleared integer determinant) and projective
         convergence B_n / A_n -> c without modulo-1 dispersion, and sparse
         periodic rationals 1/(b^m - 1) achieve unbounded multiplicative
         order ord_q(b) = m while omitting fixed open intervals (such as
         (3/5, 1) for all b >= 2 and m >= 3).
   - Request: Propose 3-5 concrete mathematical mechanisms from distinct
     subfields (ergodic/topological dynamics, Mahler/automata rigidity,
     p-adic/non-Archimedean analysis, additive combinatorics, Diophantine or
     simultaneous Pade approximation). For each mechanism, state:
     (a) the exact auxiliary functional or identity required of theta,
     (b) the theorem/inequality supplying the modulo-1 topological push, and
     (c) the first sharp hypothesis or scale inequality where it can fail.
   ```

3. **Execute mandatory two-step re-grounding before any write-up:**
   - **Step 1 (Re-introduce $\pi$ / fixed rational-affine $\theta$):** Specialize
     $\theta = (r : \mathbb{R})\pi + (s : \mathbb{R})$ (fixed $r, s \in \mathbb{Q}$,
     $r \neq 0$) and verify whether $\pi$ actually satisfies premise `(a)` via a
     known period, exponential, or functional identity, while cross-checking
     `uv run --locked --offline python tools/query_obstructions.py --exclude-basis bbp`
     (and full mode once history is restored) to ensure the specialized
     mechanism was not already retired.
   - **Step 2 (Immediate executable `Gate 0` / `Gate 1` falsification):** Run
     each specialized candidate through `tools/gate_harness` (`Gate 0` countermodel
     gallery and, when rational approximants or shadow windows are involved,
     `Gate 1` window/slack diagnostics) before writing a full paper bridge or
     touching Lean. Record failed re-groundings concisely; never promote an
     unscreened $\pi$-blind mechanism to `Gate 2` or `Gate 3`.

## Minimal working feedback loop

Locate and enter the repository root containing both `lakefile.toml` and
`lean-toolchain`; it may be a subdirectory of a multi-directory workspace.
Elan selects the toolchain before Lake processes `--dir`, so that option alone
does not protect against a parent directory's different default. Stop before
building unless `lean --version` reports `4.37.0-rc1`.
Existing Elan, Lake, Lean, and `rg` suffice:

```sh
export PATH="$HOME/.elan/bin:$PATH"
test -f lakefile.toml && test -f lean-toolchain || exit 1
git status --short
lean --version | rg '^Lean \(version 4\.37\.0-rc1,' || exit 1
lake --version
lake build
lake env lean Test.lean
```

1. Inspect branch, HEAD, index, and working tree; preserve unrelated work.
   State the complete authorized endpoint, exclusions, exact contracts, and
   dependencies before implementation. Complete that milestone through internal
   checkpoints without asking again between authorized steps. Scope extensions
   need authorization. Read current declarations, not remembered names. Follow
   any prompt requirement to update the proof plan before implementation.
2. Choose the proof-feedback route before probing: use native goals/diagnostics
   for project files when available; use `lake env lean` from the repository
   root for `/tmp` probes, which lack the project ancestry required by the LSP.
   Use the shell fallback immediately when that limitation is predictable.
   Corroborate suspicious declaration results with hover and pinned source.
   A warming index, empty result or failed lookup is limited search evidence,
   never proof of theorem nonexistence.

   Search the project, then the pinned Mathlib checkout. For example:

   ```sh
   rg -n 'blockValue_lt|exists_blockValue_eq|block_iff_mem_interval' PiDisjunctivity
   rg -n 'disjunctiv|hexadecimalOrbit|block_iff_mem_interval' .lake/packages/mathlib/Mathlib
   ```

   Inspect complete local signatures, implicit arguments, and side conditions
   with `#check @name` before composing applications. For generated declarations,
   trace the `@[to_additive]` source or use a tested local symbol index. Make
   natural-index equalities explicit before field/ring normalization; check
   subtraction orientation against the actual inequality premise.

   A search exit status of 1 means no matches; it is not a compiler failure or
   proof that no related result exists under another name.
3. Sketch the argument and review it separately for quantifiers, hypotheses,
   boundary cases, circularity, and whether it supplies any new π-specific fact.
   Record conclusions and objections, not a transcript of internal reasoning.
   Before substantial Step 5 formalization, a fresh-session criticism pass is
   recommended, using the statement, candidate proof, and cited sources. This
   is advisory and does not gate exploratory work. It is distinct from the
   required changed-file reviews below and authorizes no additional agents or
   services. The mechanism suggested by Aletheia is not a measured guarantee
   for this project's review process.
4. Use a uniquely named scratch `.lean` file under `/tmp` when an isolated
   experiment helps. Import built project modules; use `#check` for signatures,
   `#print` for declarations, and `trace_state` inside a proof for the actual
   goal/context. Optionally try `exact?`, `apply?`, or `rw?` as local,
   type-directed complements to `rg`; these need no new dependency. Replace
   successful suggestions with explicit proof steps and close every goal
   without placeholders. Run:

   ```sh
   lake env lean /tmp/pi-disjunctivity-interval-pilot.lean
   ```

   This pilot exercised all three prerequisites with `#check` and displayed
   the reverse implication's goal with `trace_state`. The scratch file is a
   disposable experiment, not a required artifact; the checked proof lives in
   [OrbitCriteria.lean](../PiDisjunctivity/OrbitCriteria.lean).
5. Probe the intended downstream interface through `import PiDisjunctivity`
   early, including definition bodies/equations and full quantified theorem
   types. Build the export chain before the probe; fix visibility or elaboration
   before building dependent layers. Boundary checks must explicitly instantiate
   the theorem being tested; a simplification that bypasses it is not evidence
   for that contract. Prefer explicit types and targeted normalization before
   increasing tactic resource limits.
   Compile an edited module with `lake env lean PiDisjunctivity/OrbitCriteria.lean`.
   A direct Lean invocation checks that file but does not rebuild its imported
   dependencies. Use `lake build PiDisjunctivity.OrbitCriteria` after changing
   prerequisites, and `lake build` before auditing through the root import.
6. Remove diagnostic commands from production proofs. Export the result, add
   an exact type check, inspect `#print axioms`, and then guard its actual list
   in `Test.lean`. Never change an expected list merely to make an audit pass.
   Add examples in `Examples.lean` when they provide useful semantic or boundary
   regression checks, rather than requiring an example for every module or
   freezing the file. Universal proofs, exported-type checks, axiom guards,
   and mathematical statement review remain the core validation.
   Where relevant, add a consequence stated in established mathematical objects
   and a downstream application sensitive to index/offset errors. B3's
   `|Real.pi - 47/15| ≤ 8/135` check and B4 probe at recurrence index `n+1`
   are examples in `Test.lean`. Explicitly consume the reviewed theorem and
   retain every unproved premise; a bare type check against an arbitrary
   sequence cannot protect a recurrence-to-orbit offset.
7. For Lean changes, finish with `lake build` and `lake env lean Test.lean`.
   Run `uv run --locked --offline python -m unittest discover -s tests -v` and
   `uv run --locked --offline python tools/check_docs.py` for process-tool or
   documentation changes. Check `git diff --check`, then selected newly added
   files and staged whitespace (`git diff --cached --check`). The documentation
   checker uses tracked files, including staged additions; stage only owned
   paths before the final check. Inspect exit codes: stop finalization on any
   required failure or incomplete review, repair within scope, then rerun
   affected checks.
   When relying on a saved Git command rule, run Git mutations as standalone
   execution calls. Mixing Git and another program in one shell command may
   prevent the approved path from matching. On denial, inspect the applicable
   repository and host rules before concluding permissions changed; do not
   broaden them. Run validation separately and check each result.
   Review definition/signature preservation and dependency/import diffs
   separately. Before committing, inspect the pinned files and reviewed
   definitions explicitly:

   ```sh
   git diff HEAD -- lean-toolchain lakefile.toml lake-manifest.json \
     PiDisjunctivity/Definitions.lean PiDisjunctivity/Conjectures.lean
   ```

   Also review changed theorem signatures and imports outside this file list.
   Before review, read the active README overview, relevant proof-plan status,
   blueprint row, and current prompt together. Reconcile completed versus
   proposed work, recurrence/orbit offsets, and every remaining hypothesis.
   Link to `Test.lean` for the executable inventory instead of copying live
   counts. Valid links do not establish current mathematical status.
   Read bounded source sections and display summaries; retain full review
   captures under the mandatory procedure.
   Obtain the required independent review of the task-owned milestone
   diff, triage its findings, and rerun affected checks after fixes, following
   the review procedure below.
   Record concise actual outcomes and evidence links in the log, declaration
   status/hypotheses in the blueprint, and restart/acceptance evidence in a
   handoff. Commit only task-owned paths. Inspect the committed result for
   necessity and duplication; validate and review substantive fixes before a
   follow-up commit. Report completed substeps, remaining obligations, commit
   IDs, and publication state. Stop at the authorized endpoint.

Compiler errors and `trace_state` supply file-based feedback. Native LSP tools
have also been tested; the [capability record](b2-tool-evaluation.md#persistent-installation-and-native-host-follow-up)
owns their availability and remaining limits. Preserve the shell fallback.
CI retains the Lean build and axiom audit alongside offline process checks.

### Pre-Lean Gate 0 and Gate 1 falsification and search checks

Before spending a research cycle on paper-bridge elaboration (`Gate 2`) or Lean
formalization (`Gate 3`), screen candidate invariants and parametric
constructions offline using the pre-Lean discovery tools
([research-multipliers-plan.md](research-multipliers-plan.md)):

1. **Executable `Gate 0` / `Gate 1` countermodel harness (`tools/gate_harness/`):**
   Run built-in countermodel screens or a disposable candidate probe script
   defining `gate0_predicate(spec)` or `gate1_pair(scale_n)`:

   ```sh
   uv run --locked --offline python -m tools.gate_harness --probe list-models
   uv run --locked --offline python -m tools.gate_harness --probe gate0-diophantine-mu2
   uv run --locked --offline python -m tools.gate_harness --probe gate0-top-octave-poles
   uv run --locked --offline python -m tools.gate_harness --probe gate1-approximant-dispersion --scales 1,2,3,4 --output-json /tmp/pi-gate1-dispersion.json
   uv run --locked --offline python -m tools.gate_harness --script /tmp/pi-candidate-probe.py
   ```

   `Gate 0` receipts preserve four-valued property statuses (`established_true`,
   `established_false`, `open_conjectured`, `inapplicable` — compose custom
   predicates with the De Morgan-consistent `prop_and`, `prop_or`, and
   `prop_not` helpers from `tools.gate_harness` rather than Python `and`/`or`,
   and note that Dirichlet irrationality-exponent keys `optimal_mu_le_7_11`
   via Zeilberger–Zudilin 2020 $\mu(\pi) \le 7.103206 < 7.11$ and `mu_equals_2`
   are scoped strictly to archimedean irrational reals $\mathbb{R} \setminus \mathbb{Q}$
   and marked `inapplicable` on rationals and positive-characteristic Laurent
   series) across a complete 17-property gallery schema so unproved or
   unclassified premises on $\pi$ are never asserted as established facts or
   silently defaulted to `inapplicable`, independently validate
   `target_conclusion_status`, symmetric `math_domain` separation
   (`archimedean_real` vs. `positive_characteristic_laurent`, so cross-domain
   models in either direction emit scrutiny warnings without auto-rejecting the
   other domain's theorems), target-relative counterexample classification
   (so selecting a non-reference target still allows same-domain reference
   models with an established contradiction to refute the implication), and
   target/basis-scope compatibility (requiring
   `positive_characteristic_laurent` under `carlitz` scope while screening all
   14 `archimedean_real` gallery members under representation-free `root`,
   `mahler`, and `multiradix` scopes) so an inapplicable target conclusion never
   receives `PASS`, separate the
   existential measure-theoretic model `cantor_typical_existence` from the
   explicit periodic rational fixture `cantor_periodic_fixture`, and follow the
   three-way classification in
   [meta-proof-plan.md](meta-proof-plan.md#basis-point-audits-and-bounded-multi-basis-exploration):
   target-domain counterexamples (`cantor_typical_existence`,
   `cantor_periodic_fixture`, `thue_morse_avoiding`, `rational_sparse_block`)
   and in-scope frame countermodels (`null_4C`, `wall_F`, `tele_star`,
   `twist_RB`, `twist_pow3`, `altered_seed_bbp`, `decaying_dipole_D`,
   `collapsing_wronskian_impostor`) automatically reject an implication
   `Premise => Conclusion` only when `Premise == established_true` and
   `Conclusion == established_false` under an explicitly specified conclusion
   contract (for `uniform_single_anchor_dispersion`, exposing the fixed
   $H = 16$ anchor collision geometry `single_anchor_geometry`, validating
   target and countermodel coefficient-height applicability against reduced
   partial-fraction naive rational height
   $H_{\mathrm{pf}}(f) = \max_j \max(|p_j|, q_j)$ of $f(m) = \sum_j c_j / (8m + j)$,
   rejecting combinatorially impossible fixed-resolution thresholds below the
   inclusive circular-distance Turán floor $1/(H - 1) = 1/15$ (dominating the
   same-cell pigeonhole floor $1/H = 1/16$) as well as universal all-anchor
   thresholds refuted by exact finite-anchor witnesses across all six Wall-C
   models such as `10/105 = 2/21` at $r = 2$ and `9787/75855` at $r = 3$ on
   `actual_pi_bbp`, plus asymptotic lower-limit certificates such as $1/3$ on
   the rational $3$-cycle control `wall_F` under both universal and cofinal
   quantifiers, and distinguishing
   eventual-all-anchor, cofinal-subsequence, and finite-range collapse
   certificates, while separating `supporting_conclusion_models` from
   `unresolved_conclusion_models` and `inapplicable_conclusion_models`), whereas
   cross-domain analogues (`carlitz_fq_laurent`) emit a scrutiny warning without
   automatically refuting a real-number theorem. Note that `--script` compiles
   and executes trusted local Python source bytes directly in memory with
   `dont_inherit=True` (honoring PEP 263 source-encoding cookies without leaking
   host `__future__` flags, bypassing `__pycache__` bytecode reuse, and
   recording the executed byte SHA-256); use
   `tools.evo_search.evaluate_script_candidate_isolated` (which transports a
   JSON configuration header line followed by raw hashed source bytes over
   nonblocking `stdin` to avoid OS argument-size limits, converts subprocess
   launch `OSError` failures into structured infrastructure outcomes, compiles
   with `dont_inherit=True`, shares 2-tuple `(A_n, B_n)` and receipt-bearing
   3-tuple `(A_n, B_n, receipt)` extraction for `gate1_pair` / `candidate_pair`,
   serializes `TARGET_R`, `TARGET_S`, and `eta` via `format_exact_rational`, and
   checks the parent deadline through final payload deserialization) when
   process-group timeout and output isolation are required.
2. **CAS / exact-arithmetic / SMT receipt hygiene (`tools/gate_harness/oracles.py`):**
   Use exact Python rationals, SymPy (`sympy`), certified rational / `mpmath.iv`
   enclosures, and the optional local `gp` (Pari/GP) or `z3` adapters (which
   validate returned orders/witnesses and fall back cleanly to pure Python/SymPy
   when absent or malformed; live `gp`/`z3` compatibility remains qualified as
   optional until verified on a host with those binaries installed). Every
   `Gate 1` report citing an oracle calculation must retain complete canonical
   replayable inputs, exactness/interval mode, active backend (`fallback_used`),
   script path, and output (note that `--format markdown` displays a compact
   summary table for human inspection, so pass
   `--output-json /tmp/pi-<slug>-gate1.json` or `--format json` to retain the
   full `OracleReceipt` records)—never treating finite-scale numerical or SMT
   checks as an all-scales proof.
3. **Bounded evolutionary construction search (`tools/evo_search/`):**
   When exploring large multi-parameter families (such as Scout `(S1)` period
   integrals where bounded grid/random enumeration becomes sparse), run a
   deterministic, generation-capped offline MAP-Elites search wired to the
   non-scalarized eligibility + `Gate 1` fitness vector (with sentinel-scale
   error contraction, separate infrastructure-failure accounting, and a
   matched-budget random-sampling comparator):

   ```sh
   uv run --locked --offline python -m tools.evo_search --seed 20261225 --generations 4 --offspring 6 --archive-out /tmp/pi-evo-archive.json
   ```

4. **Negative-knowledge upkeep (`docs/obstructions-index.json`):**
   Query [obstructions-index.json](obstructions-index.json) via
   `tools/query_obstructions.py` at cycle start (`--exclude-basis bbp` for
   $\pi$-aware non-BBP scouts, `--pi-blind` for constant-blind retrieval); add
   or update at most one concise single-line entry (with mandatory `#anchor`
   citation) per cycle when a mechanism is retired or suspended (adding the
   matching constant-blind entry to `PI_BLIND_PROJECTIONS` in
   `tools/query_obstructions.py` whenever a new non-BBP entry is introduced),
   and validate links and projections with
   `uv run --locked --offline python tools/query_obstructions.py --validate`.

### Reverse-mathematics and hypothesis-weakening scratch probes in Lean

Whenever a conditional bridge `H → V` or `H → H(Real.pi)` (or to a fixed nonzero
rational-affine transform `(r : ℝ) * Real.pi + (s : ℝ)`) is proposed or already
checked in `PiDisjunctivity/`, use Lean as a reverse-mathematics instrument in
`/tmp` before investing a discovery cycle in proving `H`
([research-multipliers-plan.md](research-multipliers-plan.md#9-multiplier-6-reverse-mathematics--hypothesis-weakening-probes-in-lean)):

1. **Isolate weaker sufficient premises in `/tmp`:** Create a disposable scratch
   file `/tmp/pi-weaken-<slug>.lean` importing `PiDisjunctivity` (after
   `lake build`). Obey the unchanged `v4.37.0-rc1` pins, Mathlib-facing imports,
   and strict zero-placeholder rules (no `sorry`, `admit`, custom `axiom`, or
   `native_decide`). Drop or weaken **one conjunct or quantifier at a time**—for
   example, replacing all-anchor bounds with cofinal `∀ r_0, ∃ r ≥ r_0`, uniform
   equidistribution with fixed-interval hitting, all-pairs subquadratic
   collisions with fixed-hole Fourier avoidance, or all odd primes with an
   anchor residue class—and check from the repository root:

   ```sh
   export PATH="$HOME/.elan/bin:$PATH"
   lake env lean /tmp/pi-weaken-<slug>.lean
   ```

   Explicitly compare the full quantified propositions `H` and `H'`, list every
   retained hypothesis, instantiate the weakened bridge on a concrete downstream
   application or witness to verify that `H'` did not become vacuous (`#print axioms`
   verifies that axiom dependencies stay within
   `[propext, Classical.choice, Quot.sound]`, *not* non-vacuity), and inspect
   `#check` on the exported statement. A compiling implication `H' → V`
   establishes a *demonstrated sufficiency boundary* within the tested
   conjuncts, never global logical minimality on its own.
2. **Pair every weakened `H'` with an immediate `Gate 0` Cantor / impostor screen:**
   Test each compiling `H'` immediately against the theorem-backed existential
   Cantor model `cantor_typical_existence` ($\mu_w$-typical $\xi \in 3 + K_w$),
   explicit irrational $2$-automatic `thue_morse_avoiding`, and in-scope frame
   countermodels via
   `uv run --locked --offline python -m tools.gate_harness --script /tmp/pi-weaken-<slug>-probe.py`
   (defining `gate0_predicate(spec)` for `H'` and verifying mathematical
   applicability rather than substituting the rational
   `cantor_periodic_fixture` for a transcendental Cantor point):
   - If an avoiding real counterexample $\xi \in 3 + K_w$ provably satisfies
     `H'`, then `H'` cannot universally imply open-interval visitation—exposing
     a hidden $\pi$-specific assumption or quantifier defect before wasted proof
     search.
   - When `H'_suff` closes the Lean bridge and survives `Gate 0`, while dropping
     one further tested conjunct yields `H'_weaker` satisfied by an avoiding
     countermodel `M`, record that demonstrated sufficiency boundary
     `(H'_suff, M)` in [obstructions-index.json](obstructions-index.json) (and
     update [proof-blueprint.md](proof-blueprint.md) during an authorized
     roadmap/Lean milestone).
3. **Keep production modules clean:** Leave exploratory weakening probes in
   disposable `/tmp` files. Only genuinely sharper conditional bridges with a
   named downstream consumer enter `PiDisjunctivity/`, subject to `lake build`,
   `lake env lean Test.lean` guards, and mandatory independent acceptance review.

## Branch and worktree naming

Stay on the currently checked-out branch during a session unless the user
explicitly asks to create or switch branches. Do not create a new branch per
research cycle: record individual cycles as reviewed commits along the active
multi-cycle branch. Keep historical `feature/attempt-*` references intact as
dated snapshots; use this two-tier naming scheme prospectively when creating
new branches or parallel worktrees:

- **`m4/<basis-slug>`** (or `m<N>/<basis-slug>` for later milestones) —
  long-lived primary proof-campaign trunk across multiple cycles (for example,
  `m4/bbp-5adic` or `m4/pade-wronskian`), merged into `main` via pull request
  at milestone or major review boundaries (such as Cycle 9).
- **`scout/<id>-<slug>`** — isolated parallel-worktree branch for bounded
  `Gate 0`–`Gate 2` orthogonal-basis scouts (for example,
  `scout/s1-pade-wronskian` or `scout/s2-multiradix-circle`).
- **`meta/<slug>`** — process, handbook, or offline-tooling updates in a
  parallel worktree (for example, `meta/basis-point-audits`).
- **`paper/<slug>`** — standalone paper or companion-artifact work (for
  example, `paper/barrier-filter`).

When integrating a parallel worktree branch (`scout/*` or `meta/*`) back into
the active `m4/*` trunk, merge the latest `m4/*` trunk into the parallel branch
locally first, reconcile shared tracking records, run the required local checks
(`tools/check_docs.py`, process unit tests, `git diff --check`, and
`lake build` + `lake env lean Test.lean` when `.lean` files changed), push the
parallel branch, and open a conflict-free pull request targeting `m4/*`.

## Regular remote publication

The user's standing instruction in [AGENTS.md](../AGENTS.md#remote-publication-cadence)
authorizes pushes during active work at least every 15 minutes and whenever a
milestone or result is recorded or a new research direction starts. At each
trigger, push all ready, reviewed task-owned commits on the current branch to
its verified configured remote. Do not wait for M4 completion or ask again.
If there are no new commits, verify that the branch is synchronized; do not
create an empty commit. This cadence applies while an agent is actively working,
not as an unattended background service after a session ends.

Preserve the existing validation and review gates before committing. If new
work is still under review at a trigger, push any already reviewed commits,
retain the pending work and publish it promptly once its checks pass. Do not
mark partial research complete in order to publish it. Run Git mutations as
standalone commands, use ordinary non-force pushes, and verify the remote branch
hash after success. Record the verification time and commit in the existing
research log or handoff. After a restart or compaction, check those receipts,
the current clock and actual local/remote state before continuing the cadence.
On a failed or rejected push, retain the commits locally, report the actual
cause and continue useful authorized work without bypassing host rules.

## Milestone and intermediate changed-file reviews

The [proof-plan policy](proof-plan.md#changed-file-reviews-with-gemini-carbon)
defines milestone/intermediate review cadence and post-commit necessity review.
Follow the mandatory [review procedure](gemini-review.md) for preparation,
adversarial guides, evidence, result inspection and bounded recovery. Its
[Astra review protocol](gemini-review.md#current-user-directed-reviewer-replacement)
governs M4. Leave Carbon reviewer commands dormant. Ask for defects, nonblocking improvements,
and open questions, rather than correctness failures alone. Record the
[disposition of every item](gemini-review.md#response-categories-and-caller-disposition),
including suggestions outside the findings section; report earlier fixes as
well as remaining items. Unresolved acceptance-blocking issues prevent
finalization; useful later work can be explicitly deferred. Use
[process tools](process-tools.md) to prepare evidence and detect incomplete runs;
they do not invoke `agy`, retry, assess mathematical correctness, or replace
human findings triage. Reviewer feedback supplements Lean and statement checks.

## Focused skill compatibility

When adopted, selected external skills supplement this workflow; they do
not replace its contracts or reviews. A failed search, even under two strategies,
is evidence about that search only. Preserve approved conditional B4/P3 results
with their explicit premises. Do not reinterpret them as failed formalizations
of an unconditional theorem. Frozen-manifest approvals, placeholder drafts,
companion installation, remote search, and source-statement changes are not
adopted. The repository headers, pins, trust rules, complete authorized scope,
root probes, checks, and independent reviews prevail over skill guidance. Pins, Mathlib-facing imports,
and the no-placeholder/trust prohibitions apply to disposable scratch files too;
these probes do not require production headers, root exports, or Git-staged review.
Use Mathlib-facing imports rather than direct imports of its transitive packages.

Inspect complete skill resources and resolve cross-skill links before activation.
An omitted companion is a documented boundary, not permission to install it.
Preserve upstream notices in external installations and label local adaptations.
Installation or copying alone does not establish discovery or successful use by
the actual host. Record those separately, with exact rollback and a tested shell
fallback in the milestone handoff. Original argument/source skills return scoped
criticism or contracts, never proof certificates or independent review.

## Handling a failed attempt

| Failure class | Required response |
| --- | --- |
| False statement or counterexample | Record the witness and revise the proposed route; preserve reviewed definitions and theorem contracts. |
| Missing mathematics | Name the exact unproved implication and its hypotheses. Reassess that route at its bound, then pursue another bounded investigation under the persistence protocol; tactics cannot supply a missing argument. |
| Missing library infrastructure | Record the searches and smallest supporting lemma needed before implementing a larger API. |
| Syntax, elaboration, type, or tactic error | Inspect the compiler's actual context, check local signatures and imports, and make a focused repair. |
| Resource or environment limit | Record the failing command and limit; do not classify it as mathematical evidence. |

Repetition without new evidence calls for a recorded obstruction and a change
of approach within the authorized milestone. Use a handoff when actually
interrupted; do not end research merely because a cycle was unsuccessful.
Unproved claims stay in Markdown, never as Lean axioms
or placeholder proofs. Almost-everywhere density, finite digit checks, BBP
extraction, and shrinking errors cannot be promoted to π-specific visitation.
Conditional claims keep their hypotheses in the graph.
For missing mathematics, use the [meta-plan's recovery protocol](meta-proof-plan.md#when-mathematical-progress-stalls)
to seek new representations, model problems and precise connections within the
authorized research scope. It does not turn an infrastructure failure into a
reason to change the mathematical target.

## Automation decision after the pilot — 2026-11-24 snapshot

Local search found the complete supporting API and one scratch compilation
closed the reduction. No diagnostic or search bottleneck justified optional
tooling. Keep this manual loop. Reconsider LSP only for a concrete live-goal
need, and verify it on the unchanged project pins before relying on it.
This pilot did not execute BBP work or Step 5 research. Future work needs its
own bounded scope; the meta-plan's completion does not extend this session.

The [2026-11-25 adoption](meta-proof-plan.md#b1-process-adoption--2026-11-25)
adds only offline checks and evidence utilities for observed documentation and
capture failures. It does not add proof orchestration or change the Lean loop.
