# Research log

Record substantive attempts and checked outcomes here. The mathematical
roadmap is [proof-plan.md](proof-plan.md); current dependencies and statuses are
in [proof-blueprint.md](proof-blueprint.md). Operational instructions and
source adaptations are in [proof-workflow.md](proof-workflow.md).

## 2026-11-24 — Meta-plan execution and bounded interval pilot

### Authorization and baseline

The user authorized execution of [meta-proof-plan.md](meta-proof-plan.md) and
one smallest useful unfinished milestone supporting the proof plan. They
excluded paid external services, sub-agents, and an indefinite π proof attempt.
Selected and announced endpoint: Step 2's explicit interval-hitting reduction,
including a general equivalence and a conditional π specialization. The
suggested implementation-order row also mentions a margin transfer theorem;
that separate Step 4 result was deliberately left for another bounded task.

Initial checkout: `feature/attempt-02`, HEAD
`990cd1316c678517419c2981a08ad9794f78ffe9`. The proof plan's older
`feature/attempt-01` commit is a historical planning baseline, not this run's
checkout. Read `AGENTS.md`, the formulation, dependency/trust policy,
consolidated review, follow-up, proof plan, and current Lean source/audit before
implementation. Formulation milestones A–C were complete; there were fifteen
audited theorems and no `OrbitCriteria.lean`.

Initial unrelated work: modified `docs/.obsidian/workspace.json`, untracked
`docs/.obsidian/hotkeys.json`, and untracked `docs/notes/`. Left untouched.
No dependencies, toolchain pins, existing mathematical definitions, or prior
proofs were changed.

With `export PATH="$HOME/.elan/bin:$PATH"`:

| Command/inspection | Actual baseline result |
| --- | --- |
| `command -v lake lean rg` | Existing executables found; no installation required. |
| `lake --version` | Lake `5.0.0-src+0b77e12`, Lean `4.37.0-rc1`. |
| `lean --version` | Lean `4.37.0-rc1`, `arm64-apple-darwin24.6.0`, commit `0b77e12952ad39077d80d8bd6b66d601f225c321`. |
| `lake build` | Passed: 6653 jobs, no warnings. |
| `lake env lean Test.lean` | Passed silently: fifteen theorem type/axiom guards and two expanded-definition checks. |
| `git diff --check` | Passed. |
| Available tool catalog | No Lean LSP/MCP tools exposed. Shell fallback used throughout; optional compatibility not tested. |

### Source inspection and adaptation

Read original method sections in arXiv `2602.24273v1`, `2610.17331v1`,
`2606.06468v1`, and `2602.10177v2`, plus Goedel-Architect's README,
lean4-skills' `SKILL.md`, and lean-lsp-mcp's README. Exact links, inspected
repository revisions, adoption decisions, and omissions are recorded in
[the adaptation table](proof-workflow.md#source-adaptations).

The useful components were local search, real compiler feedback, explicit
dependency records, and separate criticism of a proposed argument. No source
framework was installed or run. No benchmark was reproduced. The review was
performed sequentially in this session, not by an independent agent.

### Specify, search, and sketch

For `x ≥ 0`, prove exactly

```text
IsDisjunctive 16 x ↔
  ∀ k m : ℕ, m < 16^k → ∃ n : ℕ,
    fract(16^n*x) ∈ [m/16^k, (m+1)/16^k).
```

Then specialize the reverse direction to `Real.pi`, leaving the displayed
interval-hitting property as an explicit parameter. This needs no new
π-specific fact beyond the already available positivity theorem.

Project search with
`rg -n 'blockValue_lt|exists_blockValue_eq|block_iff_mem_interval' PiDisjunctivity`
located the full required API. Searching pinned Mathlib for
`disjunctiv|hexadecimalOrbit|block_iff_mem_interval` returned no matches (exit 1),
consistent with these being project-specific declarations. It was not a claim
to exhaust all related library mathematics. `#check` in the scratch file
confirmed the three exact signatures.

Forward sketch: given a cell value `m < 16^k`, obtain a length-`k` word from
`exists_blockValue_eq`, use disjunctivity once for that word, and apply
`block_iff_mem_interval`. Reverse sketch: for a given word, its value is below
`16^k` by `blockValue_lt`; the assumed visit and the reverse correspondence
give every digit at a single position `n`.

### Separate statement and argument criticism

Reviewed the displayed statement, short argument, and prerequisite signatures
as a distinct pass before formalization; checked the final proof again after
compilation. No fresh context or independent review is claimed.

- Natural `k,m,n` include zero and make the lower index bounds implicit.
  At `k = 0`, `m < 1` forces `m = 0`, so the cell is `[0,1)` and the word is
  empty. Existing range and correspondence proofs include this case.
- `k` remains independent of `m`: `00A` uses `k = 3, m = 10`, not the one-digit
  interval for `A`. All words retain their length and digit bounds.
- `Set.Ico` includes the left boundary and excludes the right boundary. The
  final cell has upper endpoint 1, which a fractional part never attains.
- `∀ k m, ∃ n` lets the position depend on the entire word. The reverse proof
  uses that same `n` for every `i : Fin k`; it does not choose positions per digit.
- Nonnegativity is retained for the `Nat.floor` digit interpretation; π uses
  `Real.pi_pos.le`. There is no extension to arbitrary signed inputs.
- Neither direction creates independent visitation evidence. The forward
  direction assumes disjunctivity and must not be used circularly to supply the
  π wrapper's premise. No normality, almost-everywhere theorem, finite digit
  experiment, BBP identity, or approximation estimate enters this proof.

No mathematical gap or counterexample was found in the reduction. The missing
unconditional π interval-hitting claim is exactly the original conjecture in
another form, as the checked equivalence makes explicit.

### Formalization and feedback

`lake env lean /tmp/pi-disjunctivity-interval-pilot.lean` passed on the first
candidate. It used the two project imports now in `OrbitCriteria.lean`, the
three `#check` commands, the complete proofs, `trace_state` before closing the
reverse implication, and unguarded `#print axioms` for the two additions.
The actual goal after obtaining the cell visit was:

```text
hn : fract(16^n*x) ∈ Ico (blockValue k s / 16^k) ((blockValue k s + 1) / 16^k)
⊢ ∃ n, ∀ i : Fin k, baseDigit 16 x (n + i.val) = (s i).val
```

This is a readable transcription; Lean's printed context additionally included
`x`, `hx`, the universal hitting hypothesis, `k`, `s`, and `n`, with casts.
The final line applies the existing correspondence at that `n`.
Both actual axiom lists were exactly `[propext, Classical.choice, Quot.sound]`.
No failed tactic repairs, resource-limit failures, or mathematical route changes
were needed; none are invented as evidence of iteration.

Production proofs are in [OrbitCriteria.lean](../PiDisjunctivity/OrbitCriteria.lean):
`isDisjunctive_iff_hitsHexadecimalIntervals` and
`piHexadecimalDisjunctivity_of_hitsHexadecimalIntervals`. The root exports the
module. `Test.lean` adds both explicit type checks and exact axiom guards while
retaining the earlier checks. The temporary diagnostics are absent from the
production module. Each proof step uses one of the three searched prerequisites
or π positivity; no extra supporting API was needed.

### Final validation and outcome

| Command/inspection | Result |
| --- | --- |
| `lake env lean PiDisjunctivity/OrbitCriteria.lean` | Passed silently. |
| `lake build` | Passed: 6655 jobs, no build or linter warnings. Builds the new module and root export. |
| `lake env lean Test.lean` | Passed silently: seventeen theorem-type/axiom checks plus the two original expanded-definition checks. |
| Scratch `#print axioms` for both new declarations | Each reports exactly `propext`, `Classical.choice`, `Quot.sound`; these observed lists are guarded in the integrated audit. |
| Byte comparison with `git show HEAD:<path>` | Every pre-existing Lean module is unchanged. Root and `Test.lean` have insertions only; all old proof, example, type-check, and guard lines are retained. |
| Dependency/configuration inspection | `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, and CI are byte-identical to HEAD. One direct Mathlib dependency, locked to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`; no new imports outside Mathlib/project modules. |
| Project source scan | No placeholder proofs, new axiom declarations, `native_decide`, or unsafe shortcuts. Seventeen exact axiom guards counted. |
| Documentation review | Local link targets and heading anchors in task-edited Markdown checked by a temporary Python inspection; status counts reconciled in the roadmap, formulation status, trust document, and README. |
| `git diff --check` | Passed. |

The preservation/import/link inspection used standard Python library code in
the shell, not an installed tool or a new project dependency. No remote CI,
clean-environment rebuild, or independent audit of all imported Mathlib
artifacts is claimed. The checks use the existing local dependency artifacts.
Changes were uncommitted at the pilot handoff; no publication was requested
or performed. The subsequent commit request is recorded below.

### Workflow assessment and handoff

The pilot completed Step 2, not the combined interval/transfer suggestion or
the BBP route. Local signature search avoided duplicating foundational theory;
the compiler displayed the needed goal without an LSP service; the type and
axiom audit checked the exported result. The blueprint makes the still-open
premise explicit. Source review and status reconciliation took more work than
this elementary proof; no additional orchestration would have helped it.

Remaining exact obstruction: for the fixed BBP recurrence, no independent proof
of visits to every interior interval beyond every threshold is supplied (node
V). BBP convergence/identity and the orbit/tail bridge also remain unformalized.
The next recommended bounded task is the generic interior-margin transfer
lemma and open-interval-to-cell conversion, keeping late visitation as a
hypothesis. Stop this session after the present pilot and documentation.

## 2026-11-24 — Record the next bounded task and prepare the requested commit

The user asked whether the conditional interior-margin transfer task was in
both plans, requested any missing addition, and authorized a commit. It was
already outlined in proof-plan Step 4 and its implementation-order table, but
was not explicitly named as the next task in the meta-plan.

Added a linked next-task entry to the meta-plan and a precise bounded-task
subsection to the proof plan: general sequences, vanishing error, arbitrarily
late visitation as a hypothesis, the interior-margin conclusion, conversion
to hexadecimal-cell visits, and the required validation. This records the
next task without starting it. The commit includes the completed pilot and
its documentation; unrelated Obsidian and notes changes are excluded.

## 2026-11-24 — Independent review triage and approved documentation follow-up

Independently assessed the [external review](agy-reports/meta-proof-plan-review-report.md)
at `0a59212` on `feature/attempt-02`. The user first authorized read-only triage,
then approved the targeted documentation patch, commit, and push, followed by
a pause. No proof milestone, tooling installation, or delegation was authorized.

The preceding triage located the nested repository root, read the cited source
and documentation, and checked the original papers and three pinned GitHub
documents. With `$HOME/.elan/bin` on `PATH`, Lean reported `4.37.0-rc1`;
`lake build` passed with 6655 jobs and no warnings, `lake env lean Test.lean`
passed silently with seventeen type/axiom audits, and `git diff --check` passed.
All nine dependency checkouts matched the manifests and were clean. Elan's
parent-directory selection was `4.36.0`; the reported wrong-toolchain cache
overwrite was not reproduced. Disposable `/tmp` probes, with the exact
`lakefile.toml` options passed to Lean, confirmed an `unusedVariables` warning
for an unused named `Prop` hypothesis and availability of the three search
tactics. No B4 or cell-conversion proof was implemented.

Adopted D1–D3 and R2: remove B4's redundant range premise, track independent
cell conversion as P3, correct the status summaries, and add root/version and
preservation-diff checks. The margin argument works at both boundary endpoints
and for signed errors: with `δ = (b-a)/4`, a late visit to `(a+δ,b-δ)` and
`|r n| < δ` keep the perturbed value in `(a,b) ⊆ (0,1)`. B2's range fact
remains valid independently.
Recurrence indexing, cell boundaries including `k = 0`, and both tail constants
were also checked mathematically; visitation V remains open.

Adapted R1, R3, and R4: retain the user-owned Viewpoint policies and requested
next-task entries in both plans; distinguish implementation milestones M1–M5
from roadmap Steps 1–7; use `Set.Ioo` consistently for B4/P3; and recommend
optional scratch tactic search and advisory fresh-session criticism. Aletheia's
suggested reasoning-trace mechanism is not a demonstrated guarantee here.
The report's Lean-size estimate is unverified, its source count should be eleven
files including `Test.lean`, and negative inputs need not have nontrivial
fractional-part orbits (for example, `x = -1`). D1 strengthens a valid statement;
it does not repair a false theorem.

For OQ1, examples remain selective semantic/boundary checks, supplementing
universal proofs and audits. For OQ2, weighted-series/tail summability and B3
could precede B1, but changing that order awaits a separate user decision.
The existing order and commit cadence are preserved. Late-output strengthening
and an extra composition theorem are deferred. B4 and P3 remain unformalized;
Hπ and T remain blocked. The external report and historical log entries are
preserved, as are unrelated Obsidian and notes files.

Documentation validation: `git diff --check` and relative Markdown file/heading
link checks passed. File hashes confirmed that only the seven approved Markdown
files changed; Viewpoint policy text was also compared directly with HEAD.
The preservation diff for all project Lean sources and dependency pins was empty.
The Lean build/audit results above are from the preceding triage; no rerun was
needed for this documentation-only change. Stop after the requested commit and
push, before beginning B4/P3.


## 2026-11-25 — B4 conditional transfer and P3 cell conversion

### Scope, checkout, and baseline

Executed `docs/proof-attempt-session-prompt.md` at the user's request. The
endpoint was exactly B4 and P3, their exports and audits, a retrospective,
plan/status reconciliation, local milestone commits and post-commit review,
and a committed handoff followed by a pause. No later milestone was authorized.

The repository root is the nested `pi-disjunctivity/` directory containing
both `lakefile.toml` and `lean-toolchain`, alongside another Lean project.
Initial branch: `feature/attempt-02`; HEAD:
`04ac826016f51cb190e44f8ba43dd9b4cc9a5a2a`. Existing user changes in
`docs/proof-attempt-session-prompt.md`, `docs/.obsidian/`, and `docs/notes/`
were preserved and excluded from staging. The prompt's working-copy addition
requests a committed Markdown handoff; it was followed without staging the
user's edit itself.

Read the required repository instructions, plans, workflow, blueprint, log,
formulation/trust records, current modules and audits, and dependency files.
With `$HOME/.elan/bin` on `PATH` and all Lean commands run from that root,
`lean --version` reported `4.37.0-rc1` (commit `0b77e12952ad39077d80d8bd6b66d601f225c321`).
Baseline `lake build` passed (6655 jobs, no warnings), `lake env lean Test.lean`
passed silently (seventeen theorem audits and both definition checks), and
`git diff --check` passed.

### Search, argument, and separate criticism

Project search located the cell endpoint arithmetic in `OrbitEquivalence.lean`.
Pinned Mathlib search and scratch `#check` confirmed `Metric.tendsto_atTop`,
`Int.fract_eq_self`, `Real.dist_eq`, `div_lt_div_iff_of_pos_right`, and
`div_le_iff₀`. These supply the entire required API; no new helper declaration
or external source adaptation was needed.

B4: for `u r : ℕ → ℝ`, assume only `r → 0` at infinity and visits of `u` to
every `Set.Ioo a b` with `0 ≤ a < b ≤ 1` beyond every natural threshold.
Set `δ = (b-a)/4 > 0`, choose `N` such that `n ≥ N` gives `|r n| < δ`, then
choose a visit to `(a+δ,b-δ)` at such an `n`. The signed error bounds give
`a < u n + r n < b`. Thus the perturbed value is in `[0,1)` and its fractional
part equals itself. The conclusion asserts one visit for each target interval.

P3: for arbitrary `t : ℕ → ℝ`, assume one visit to every such open interval.
For `k m : ℕ`, `m < 16^k`, the denominator `(16 : ℝ)^k` is positive, the lower
cell endpoint is nonnegative, the endpoints are strictly ordered, and the upper
endpoint is at most 1 by casting `m+1 ≤ 16^k`. Apply the hypothesis to that open
interior and weaken only its lower strict inequality to obtain `Set.Ico`.

Reviewed the statements and arguments in a distinct pass before formalization
and checked the resulting source again after compilation. This was sequential
self-review, not an independent agent or fresh-context audit.

- In B4 the convergence threshold is chosen before the late visit, and the
  occurrence can depend on the whole target interval. Single visits of `u`
  alone would not justify this choice.
- At `a = 0` and/or `b = 1`, the quarter-width margin still yields strict
  perturbed bounds inside `(0,1)`. Splitting `abs_lt` covers errors of either
  sign. No global range bound on `u` or Lipschitz assertion about `Int.fract`
  enters the proof.
- In P3, `k = 0` forces `m = 0`, with open interior `(0,1)` and output cell
  `[0,1)`. For any `k`, the first cell has lower endpoint 0, and the last cell
  `m = 16^k-1` has upper endpoint 1 because `16^k > 0`. The strict upper
  inequality is retained. There is no assumption that all values of `t`
  lie in `[0,1)`.
- P3 does not depend on B4 or any BBP fact. Neither lemma proves the input
  visitation hypothesis, and neither adds a π-specific analytic identity.

### Formalization and validation

The disposable `/tmp/pi-disjunctivity-b4-p3.lean` contained the signature probes,
both complete candidate proofs, and unguarded axiom reports. It compiled on the
first attempt. Each actual axiom list was exactly
`[propext, Classical.choice, Quot.sound]`; the integrated guards use those lists.
No compiler, library, mathematical, or environment obstruction occurred.

Added only two public theorems to `OrbitCriteria.lean`:

- `hitsOpenIntervals_fract_add_of_tendsto_zero` (B4).
- `hitsHexadecimalIntervals_of_hitsOpenIntervals` (P3).

The existing `public import PiDisjunctivity.OrbitCriteria` in the library root
already exports both results; the root needed no edit. `Test.lean` checks both
complete types through that root and guards their axioms, retaining all earlier
seventeen theorem audits and both expanded conjecture-definition checks.
The only added import is `Mathlib.Tactic`, following the neighboring module's
convention. Production proofs contain no scratch diagnostics. No helpers,
late-output strengthening, composition theorem, or `Examples.lean` additions
were needed; the complete type checks and universal proofs cover the specified
boundary cases without duplicating them as examples.

| Command/inspection | Actual result |
| --- | --- |
| `lake env lean /tmp/pi-disjunctivity-b4-p3.lean` | Passed; printed the exact library signatures and permitted axiom lists. |
| `lake env lean PiDisjunctivity/OrbitCriteria.lean` | Passed silently. |
| `lake build` | Passed: 6655 jobs, no compiler/linter warnings. |
| `lake env lean Test.lean` | Passed silently: nineteen complete theorem-type/axiom audits and both definition checks. |
| `git diff --check` | Passed after integration. |
| `git diff HEAD -- lean-toolchain lakefile.toml lake-manifest.json PiDisjunctivity/Definitions.lean PiDisjunctivity/Conjectures.lean` | Empty: pins, dependencies, and reviewed definitions unchanged. |
| Preservation/source inspection | All earlier Lean proofs and root exports are byte-identical to baseline; every prior `Test.lean` line remains in order. Nineteen guards and twenty-one type/definition examples counted. No forbidden proof constructs; Viewpoint policy unchanged. |
| Documentation inspection | Relative Markdown file/heading links in edited documents passed, including the preserved session-prompt anchor; historical audit counts retained. |

Validation used existing local dependency artifacts; no clean-environment
rebuild, remote CI, or independent audit of all Mathlib artifacts is claimed.

### Retrospective and plan adjustment

The mathematical endpoint is met without extra hypotheses. Local library search
and the scratch/compiler loop sufficed; no optional tooling or automation
bottleneck appeared. The proof design needed no revision. The work confirms
that the manual loop handles these elementary lemmas, without measuring its
comparative performance or testing a solution of universal visitation.

Updated the blueprint to mark B4/P3 checked, and reconciled the current audit
count to nineteen in the proof plan, README, formulation, foundations, and trust
summaries. Historical validation counts are preserved. Reviewed both plans:
M1 is complete; B1–B3 and V remain unfinished. The next-task entries now propose
a bounded B1 source and proof review, ending with the argument, source/license
assessment, pinned-library map, and smallest implementation slice. No source
review for that next milestone was begun here. The mathematical route, B1/B3
order, Viewpoint commit cadence, and operational workflow are retained; the
cycle supplied no evidence warranting a process rewrite. Tail/summability work
and B3 before B1 remain a separate user-owned option, not an adopted reorder.

Remaining obstruction to the target: V, arbitrarily late visitation of the fixed
BBP recurrence, has no independent proof; B1's identity, B2's orbit bridge, and
B3's tail control are unformalized. Hπ and T remain unproved. Completing B4/P3
supplies conditional infrastructure only. Stop after local commits, the required
post-commit proof-necessity review, and the final committed handoff; do not begin
the proposed next task.


### Post-commit proof-necessity review and final handoff

Milestone code, audits, plans, and status documentation were committed locally
as `203e16c56c120072dba04301ef975b76ee342300`. Reviewed the committed proof
pieces after that commit, following Viewpoint. B4's margin, convergence
threshold, late visit, signed bounds, and fractional-part identity each serve
the required implication. P3's denominator positivity and three endpoint
conditions are exactly the inputs needed to apply open visitation. Both lemmas
are needed in the planned chain; neither needs a new helper or composition
result. The existing P1/P2 proofs remain relevant and unchanged.

Simplified B4's final bounds to explicit order transitivity, replacing two
`linarith` calls, and used `div_le_one` for P3's upper endpoint, removing the
extra `one_mul` rewrite. The statements, imports, and axiom guards are unchanged.
After these actual follow-up changes, reran
`lake env lean PiDisjunctivity/OrbitCriteria.lean`, `lake build` (6655 jobs),
`lake env lean Test.lean`, and `git diff --check`; all passed without warnings.
The preservation diff against initial `04ac826` for pins and reviewed definitions
was empty. No further proof simplification was warranted.

The [final handoff](b4-p3-handoff.md) records the exact results, changed files,
validation, remaining gaps, and proposed next bounded task. It accompanies the
simplification commit; its introducing commit records that follow-up without
an empty commit or history rewrite. Nothing was pushed. Pause here for the
user's questions and next-milestone decision.


## 2026-11-25 — Review policy and next-session prompt preparation

The user requested the B4/P3 completion information in the proof plan,
Gemini Carbon High code reviews through `agy` at milestones and useful
intermediate points, and a current next-session prompt before an explicitly
inactive archive. This is a documentation follow-up, not execution of B1.

Starting checkout: `feature/attempt-02`, HEAD `76f6e40`. Read the current
`AGENTS.md`, including the user-added `agy` instructions, and retained that
file unchanged. The proof plan already marked B4/P3 checked; added the exact
implementation/follow-up commit references and linked the active B1 prompt.
Added the required review policy to Viewpoint and aligned the meta-plan and
workflow, retaining the existing post-commit necessity review and B1/B3 order.
The completed B4/P3 cycle is not retroactively labeled externally reviewed.

`docs/session-prompts.md` now starts with the bounded B1 source-and-proof-review
prompt. Both the B4/P3 and formulation-review prompts are retained under
`Old prompts - do not use`, unchanged apart from heading depth.
`docs/proof-attempt-session-prompt.md` redirects to the current prompt, and the
README points to the current prompt/archive arrangement. Invocation in a future
session authorizes the B1 review and local milestone commits, followed by a pause;
it does not authorize BBP implementation or universal-visitation work.

Local validation: changed Markdown file/heading links and `git diff --check`
passed; direct comparisons confirmed both archived prompts were preserved.
SHA-256 comparisons confirmed that `AGENTS.md`, all project Lean source and
`Test.lean`, and all three dependency/pin files were untouched. No Lean build
was rerun for this documentation-only change; the B4/P3 validation remains
recorded above. Unrelated Obsidian and notes changes were left untouched.


Gemini review used `agy --model gemini-4-carbon-high --mode plan` and explicit
conversation `4a903f42-ee6d-4555-9609-9b6a401614bd`, scoped to the six plan/prompt/
README files against baseline `76f6e40`, excluding Obsidian and notes. The host
sandbox initially blocked runtime log writes and localhost binding; the approved
scoped retry ran without a permission-bypass flag. Its first result exited zero
with `status: SUCCESS`, an empty `response`, and a denied Bash action. That result
was treated as incomplete. A follow-up restricted to read-only file tools
returned a substantive `SUCCESS` response and one Medium finding: the new review
instructions needed explicit empty-success/denied-action handling and a supplied
diff to avoid headless shell denial.

Accepted that finding after comparison with the actual returned JSON. Updated
the proof plan, workflow, and active prompt to require substantive findings or
an explicit no-findings response, inspect `denied_actions`, and record unresolved
coverage. Headless reviewers should use file tools, with the exact task-owned
diff supplied by the caller. Host execution approval is explicitly distinct
from permissions of the reviewer's internal tools. Gemini reported no other
actionable issues. Its broad pass inspected current files and surrounding
repository context, not the Git baseline diff; local diff, archival, and link
checks were performed separately. The reviewer did not run Lean checks, verify
external BBP sources, or begin B1 work.


A final focused follow-up in the same Gemini Carbon High conversation reviewed
the supplied fix diff without tools and returned `status: SUCCESS` with a
substantive response: resolved, with no remaining actionable issues. This was
a supplied-patch recheck, not a fresh repository/build audit. Final preservation,
archive, Markdown link/anchor, and whitespace checks passed. The documentation
follow-up is committed locally; no next-milestone work or push is included.


## 2026-11-25 — Persist unattended `agy` invocation guidance

At the user's request, updated `AGENTS.md` and linked its persistent-approval
procedure from the proof workflow. Future sessions should invoke the literal
`agy --model gemini-4-carbon-high --mode plan` prefix directly, capture output
through the execution tool, and save it separately. Shell redirects, wrappers,
substitutions, and inline environment assignments can prevent the saved prefix
rule from matching. The guidance distinguishes host rules from Gemini's internal
permissions, records startup/restart behavior, and retains file-tool-only review,
explicit diff input, and incomplete-result handling. No permission rule or global
approval setting was changed.

Validation: the saved host rule was inspected; `codex execpolicy check` returned
`decision: allow` for the direct prefix. Markdown links/anchors and
`git diff --check` passed. The diff for Lean source, audits, pins, and CI is empty,
so no Lean build was rerun. Unrelated Obsidian and notes work is excluded.

A bounded Gemini Carbon High review of the supplied two-file diff was attempted
through direct `agy` invocation, with no shell redirection or reviewer tools.
Conversation: `65b42fe3-3019-4a94-bcb0-e4075583afb3`. It reached the three-minute
CLI deadline and exited 3 with `status: ERROR`, an empty response, and
`finished_reason: print_timeout`. This is an **incomplete external review**;
there are no returned findings or review approval to claim. The requested
documentation commit proceeds with the local checks and this explicit limitation.
No proof milestone or B1 work was started.


## 2026-11-25 — Bound and observe `agy` review waits

The user requested the timeout fix in the agent instructions and appropriate
docs, with the live trial deferred to the next session. `AGENTS.md` now defaults
both initial reviews and explicit-conversation follow-ups to streaming JSON and
a twenty-minute CLI deadline. The proof plan, workflow, and current B1 prompt
link the same progress and bounded-retry procedure. Capture meaningful event
changes and per-invocation timestamps, distinguish permission/service errors
from an unexplained deadline, inspect logs before at most one focused recovery
attempt, and avoid overlapping runs. Unlimited unattended waits are not the
default. No host permission rule, effort level, or model was changed.

The diagnosis used existing results and CLI logs: the substantive review in
conversation `4a903f42-ee6d-4555-9609-9b6a401614bd` took about eight minutes twenty
seconds (00:28:20 to 00:36:40 in the log), and its focused recheck took about one
minute. The resumed conversation's reported duration was cumulative, not the
recheck's wall time. In conversation `65b42fe3-3019-4a94-bcb0-e4075583afb3`, the
log recorded a generation RPC at 00:48:48 and the three-minute CLI timeout at
00:51:40, without a substantive response. This establishes deadline expiry;
it does not distinguish slow reasoning or service waiting from a hung request.
Twenty minutes is a pragmatic starting limit, not an empirically verified cure.

No new `agy` run was launched: the user explicitly deferred that trial to the
next session. External review of this documentation follow-up is therefore
deferred, not passed. Local validation passed: all 48 local Markdown links/anchors
in the changed files, `git diff --check`, archive preservation, and preservation
of Lean source, audits, dependency pins, CI, and the agent trust/scope policies.
No Lean build was rerun for these documentation-only edits. No B1 work
or next proof milestone was started.


## 2026-11-25 — B1 source and proof review

### Authorized endpoint and baseline

Executed only **Current prompt: B1 source and proof review**, ignoring the
archived prompts. Initial checkout: `feature/attempt-02`,
`a3feb6bf02cea0aafdba29331e551d9e8173477d`. Announced a documentation-only
endpoint: source/license assessment, mathematical argument, pinned-Mathlib map,
smallest implementation slice, validation, Gemini Carbon High review, local
commits, retrospective and handoff, then pause. No BBP declaration, external
code adaptation, B2/B3 implementation, or V attempt was authorized or made.
Unrelated Obsidian and notes changes are preserved and excluded from staging.

Read the repository instructions, both plans, workflow, blueprint/log, B4/P3
handoff, literature report, formulation/trust records, relevant current Lean
source/root/audits, and dependency files. From the correct root with Elan on
`PATH`, Lean reported `4.37.0-rc1`; `lake build` passed (6655 jobs, no warnings),
`lake env lean Test.lean` passed silently (nineteen theorem audits and both
definition checks), and `git diff --check` passed.

### Source assessment, mathematical review, and API feedback

[The complete B1 review](b1-source-proof-review.md) records exact source URLs,
the external commit `e5376424f932afdbf529c696f985e516836e6601`, the original PDF
hash, inspected proof bodies/imports/configuration, and the scope of inspection.
The original Theorem 1 page was rendered and visually checked. The external
identity uses the same real coefficients and `Real.pi`; its source constructs
`HasSum` before exporting a `tsum` equality. No external project was rebuilt or
axiom-audited. Its referenced H04 planning document returned 404. The PDF shell
download initially hit sandbox DNS restrictions; the scoped approved retry
succeeded. Existing macOS PDFKit supplied rendering; nothing was installed.

The external code is Apache 2.0, with applicable third-party notice requirements;
the external paper text is CC BY 4.0. These notices cannot be replaced with the
project's Adam-Feuer-only MIT header. Recommend independent local proof scripts,
with scholarly source references, rather than code adaptation. This is a
project-policy constraint, not a claim that Apache 2.0 and MIT are inherently
incompatible. No external library or copied source entered the checkout.

Reviewed the scaled-kernel argument on `[0,1]`, its termwise integral, geometric
ratio bound, summable domination, almost-everywhere measurability, positive
denominators, rational identity, log/arctangent derivative, FTC, and endpoints.
Retain `HasSum` directly from dominated convergence; no preliminary tail layer
is necessary. The report explicitly retains every local proof obligation.
This is established mathematics awaiting local formalization, with no visit or
distribution hypothesis discharged.

Pinned-source searches and an imports/`#check`-only `/tmp` probe confirmed the
needed API on Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
Initial probes failed for the guessed `intervalIntegral.integral_pow` and
`HasSum.congr`/`hasSum_congr` names. Corrected to root `integral_pow` and ordinary
rewriting; the final probe passed. These are lookup/compiler diagnostics, not
missing mathematics. No BBP definitions or proofs were made even in scratch.

Both plans and the blueprint now propose the same **B1a coefficient and
one-term integral** slice. Its exact definition, sole public theorem,
prerequisites, checks, and stop condition are in the report. B1 is not marked
checked; B1-before-B3 and Viewpoint's commit cadence are unchanged. No optional
tooling or process expansion is justified by this cycle.

### Review and final validation record

Gemini Carbon High completed a supplied-evidence review of the exact seven-file
diff against `a3feb6b`, with explicit **no findings**. Conversation:
`a8f04fb2-eee8-4285-873b-cfcda7b64149`. The
[detailed record](agy-reports/b1-source-proof-review.md) preserves both terminal
payloads, progress observations, response, and independent assessment. The
initial attempt had an internal read-file denial, empty response, and nominal
`SUCCESS`; it was treated as incomplete. Stream/stderr and the CLI log confirmed
cancellation/shutdown. One recovery retained the conversation and supplied the
full diff, AGENTS, and source excerpts inline, requesting no tools. It finished
with exit 0, `SUCCESS`, a substantive response, and no error/denial fields.
The recovery took 5 min 47 s by caller observations. Both invocations used the
required twenty-minute deadline, direct approved prefix, and bounded waits;
neither timed out, and no overlapping invocation or permission bypass occurred.

No substantive fixes were requested. The caller independently rechecked the
argument and API mapping. Gemini did not perform fresh source retrieval,
compile proposed BBP statements, or reproduce builds/audits; omitted external
files and unchanged context were outside its independent inspection. The
complete changed-file diff was still supplied. Baseline checks and the successful
signature probe remain local validation; they do not prove B1.

Pre-review checks passed for 112 local Markdown links/anchors, byte preservation
of 18 protected Lean/config/CI/instruction files, all nineteen axiom guards,
archive preservation, and whitespace. Final staging and post-commit necessity
review are recorded with the handoff. No Lean-related input changed, so a
second Lean build/audit is unnecessary for these documentation edits.

During the external review, an unrelated `.codex/config.toml` appeared already
staged. A global `git diff --cached --check` flags a trailing blank line there;
it was left untouched. Task-scoped staged whitespace checks are used alongside
`git diff --check`, and commits select explicit task paths to preserve that
unrelated staged work. This is a user-file validation limitation, not a B1 or
Lean failure.

### Post-commit necessity review and handoff

Committed the reviewed milestone and finalized review record locally as
`2b7a74529c47df66c7beb4f0218cbb1f0e3cb0a2`, selecting the eight task-owned
documentation paths explicitly. The unrelated staged config was excluded and
its index blob preserved. An untracked `papers/` directory also appeared during
the session and is left untouched.

After that commit, reread the committed mathematical outline and proposed proof
pieces. The coefficient fixes the intended terms; the one-term integral links
them to the kernel; the geometric bound and measurability justify interchange;
the rational identity, derivative, FTC, and endpoints identify `Real.pi`.
Each is needed. The direct `HasSum` route already avoids a preliminary tail
layer and separate summability theorem. B1a needs no public monomial helper,
separate summand definition, or new general analytic API. No further substantive
simplification or fix was justified, hence no focused-fix Gemini follow-up or
empty implementation commit is needed. The handoff/log update is actual
follow-up documentation, with no changed mathematical proposal.

Pre-milestone-commit validation passed for 115 local links/anchors and all
preservation checks; a trailing blank line in the new saved reviewer report was
caught by the staged check, removed, and the task-scoped check rerun successfully.
The global cached check's unrelated config finding remains explicitly excluded.
The [final handoff](b1-review-handoff.md) records results, remaining obligations,
validation, review limits, process lessons, commits, and the B1a proposal. Final
handoff links, preservation, and scoped whitespace are checked again before its
commit, then the handoff is printed. No push, new Lean declaration, B2/B3 work,
or visitation attempt follows. Pause for the user's decision.


## 2026-11-25 — B1a coefficient and single-term integral

### Authorized endpoint, baseline, and proof

The user explicitly authorized only B1a, following the completed B1 source/proof
review at `2b7a745` and `ab43f71`. Verified actual HEAD:
`ab43f71285be84d92952765c4b67990866fed6f0`, branch `feature/attempt-02`.
Read `AGENTS.md` and `b1-review-handoff.md` first, then the current plans,
blueprint, log, workflow, session instructions, and relevant sources. Ignored
archived prompts as instructions; their bytes are preserved. Did not repeat
the completed source review or retrieve/copy/translate external proof scripts.

Announced endpoint before editing: independent `bbpCoeff`, unconditional
`integral_bbpTerm (j : ℕ)`, root export, guarded audit, coefficient/sign/index
checks, validation, required review, local commits, necessity review, and handoff.
Excluded infinite interchange, π integral evaluation, B2/B3, and V.

The fresh-session saved-rule check returned `decision: allow` for the exact
Gemini Carbon High plan-mode prefix. The active profile restricts filesystem
writes to workspace/temporary roots and provides no escalation; permission
settings were left unchanged. Baseline `lean --version` was `4.37.0-rc1`;
`lake build` passed (6655 jobs), `lake env lean Test.lean` passed with nineteen
audits and two definition checks, and `git diff --check` passed.
A temporary hash snapshot records sixteen unrelated files and the staged
config blob `f26b0af1c41298dc2e43bd7637febe853ecfa800` for preservation checks.

Pinned Mathlib search confirmed `integral_pow`, interval-integral subtraction,
constant multiplication/division, and continuity-based interval integrability.
The independent proof expands powers to four monomials, pulls out `16^j`, uses
linearity and the power integral, and normalizes casts/algebra. A local `hp`
fact avoids repeating monomial integrability; no public helper was introduced.
The module compiled on its first attempt. The first root-import audit then
failed because the definition body was not exposed. Existing definitions use
`@[expose]`; adding it to `bbpCoeff` fixed the export. This was a visibility
compiler failure, not a failed mathematical claim or missing mathematics.

The rebuilt library passed with 7201 jobs and no warnings. The root audit
passes with twenty exact theorem type/axiom checks, both previous π definition
checks, the coefficient expansion, and the exact `j = 0` value `47/15`.
A separate actual `#print axioms` probe reported exactly `propext`,
`Classical.choice`, `Quot.sound` for the theorem and coefficient; the theorem
list is now guarded. `git diff --check` passes. No pin, dependency, old theorem,
problem definition, linter, CI, or instruction change was needed.

### Status, review, and stopping point

Only B1a/T1 is checked. Full B1 still needs pointwise summation,
domination/measurability, interchange, rational algebra, derivative,
integrability, endpoint evaluation, and final `HasSum ... Real.pi` assembly.
B2/B3 and V are untouched; V, Hπ, T, and the π conjecture remain unproved.
B4 retains vanishing error and arbitrarily late visits; P3 retains open-interval
visits. The updated plans and blueprint propose B1b (pointwise geometric sum
and majorant) only for separate authorization; nothing in that slice is begun.
Keep the integral route, direct `HasSum`, B1-before-B3 order, and existing
workflow. The ordinary compiler loop sufficed; optional tooling is unwarranted.

### Gemini review and final validation

Gemini Carbon High completed the exact thirteen-file supplied-diff review with
**no actionable correctness findings**. Conversation:
`97aef234-10e0-4246-a752-904553cb1ce9`. The
[review record](agy-reports/b1a-review.md) preserves the diff hash, terminal fields,
full response, progress observations, persistence limitations, and independent
triage. One invocation used the required literal prefix, plan mode, stream JSON,
and twenty-minute deadline. It finished in about 6 min 46 s, exit 0, `SUCCESS`,
nonempty response, no terminal error/finished-reason/denied-action fields.
No recovery attempt or substantive-fix follow-up was required.

The CLI could not persist its own log/conversation/artifact/cache files under
the active sandbox. It nevertheless authenticated, received the complete
supplied review, and returned its full response. The caller saved combined
stdout/stderr chunks separately. A shutdown diagnostic interleaved into the
terminal JSON was removed solely for parsing; the parsed response exactly
matches concatenated agent-response text deltas. CLI-storage continuation is
unverified; no permissions were changed or bypassed. This limits runtime
persistence, not the supplied-diff review coverage. The reviewer ran no tools,
builds, or independent source retrieval.

The reviewer requested two nonblocking finalization checks. A concurrent user
commit had advanced HEAD from the initial `ab43f71` observation to
`855bb40f340ce7f70946975d2e017016291aa293` before the snapshot/review packet.
It contains only the existing `.codex` permissions configuration. The prompt
intro cited `ab43f71`, while the packet cited `855bb40`; exact task-owned diff
equality against both was verified. The user commit and configuration bytes
are preserved. A historical link in `proof-attempt-session-prompt.md` uses the
former current-prompt anchor; retaining that anchor in `session-prompts.md`
keeps it working without changing archived prompt bytes or milestone scope.

Preservation passed for sixteen unrelated files, the original config index blob,
sixteen protected source/configuration files, and all nineteen earlier axiom
guards. Pre-review local Markdown links/anchors passed (156); task-scoped staged
whitespace also passed. The reviewed Lean source has not changed after the
successful build/audit, so those checks remain valid. Final link/preservation
and staged-diff checks include the review report and outcome records.
The [durable B1a handoff](b1a-handoff.md) records the milestone. The local commit
and post-commit necessity review follow; no push or next milestone follows.


### Post-commit necessity review and final handoff

Committed the reviewed B1a milestone locally as
`b60656d6498d30a887a2d2101b0662844701e0ef`, selecting the fourteen task-owned
paths explicitly with `git commit --only`. Its parent is the preserved user
permissions commit `855bb40`. The remaining working-tree changes are unrelated
Obsidian/notes and papers. No push or history rewrite occurred.

Then reread the committed `BBP/Series.lean`, root export, and new audits.
The coefficient fixes the intended term; the local `hp` fact is reused by the
subtraction premises; `hexpand` rewrites the scaled integrand into monomials;
linearity and `integral_pow` evaluate them; cast/algebra normalization identifies
the exact coefficient. The exposed definition and root export enable the required
importer checks, and the guarded audit preserves the trust boundary. Each piece
is needed for the statement, proof, or acceptance checks. No additional public
API or removable proof layer was found. No substantive simplification or fix
arose, so no focused Gemini follow-up or empty code commit was warranted.

Pre-milestone-commit validation passed for 163 local Markdown links/anchors,
task-scoped staged whitespace, `git diff --check`, preservation of sixteen
unrelated files and sixteen protected files, the config blob, archived prompts,
and all nineteen earlier axiom guards. Final handoff/log edits are factual
records only; the reviewed Lean inputs are unchanged after their successful
build and twenty-theorem audit. Their final links, whitespace, preservation,
and two-file staged scope are checked again before the handoff commit.

The [final B1a handoff](b1a-handoff.md) records results, review/runtime limitations,
commits, the necessity check, remaining obligations, and B1b as a proposal only.
The final documentation commit contains this actual retrospective and handoff;
its own ID is printed after committing. No infinite-sum interchange, π evaluation,
B2/B3, or visitation work follows. Pause for the user's decision.

## 2026-11-25 — B1b pointwise series and domination

### Authorized endpoint and actual checkout

Executed only the first Current prompt in `session-prompts.md`, after reading
`AGENTS.md` and the B1a handoff, current plans, blueprint/log, workflow, source,
audits, and trust/formulation records. Ignored archived instructions and did
not repeat the completed B1 source review or B1a. Announced the bounded endpoint
before editing: exactly the pointwise `HasSum` and uniform geometric norm bound,
root-import checks, guarded audits, validation/review, local commits, necessity
review, and handoff; stop before interchange, π evaluation, B2/B3, or V.

Actual starting HEAD was `32e0974ea7389e38f28758a60cbeaad3b1794f2d` on the prepared
`feature/attempt03`. Live `git ls-remote` found remote main at
`9148792313151ac712f4caabe039b7b162690691`, matching local main/origin/main and
an ancestor of HEAD, recording merged PR #2. Preserved the saved prompt and
all unrelated Obsidian/notes/papers work. The saved `agy` prefix rule check
returned `decision: allow`; active workspace/temporary write restrictions and
no escalation were retained. No permission settings changed.

### Independent proof and compiler feedback

Pinned Mathlib source search confirmed `hasSum_geometric_of_lt_one`,
`HasSum.mul_right`, `pow_le_one₀`, and `pow_le_pow_left₀`. The two new public
theorems in `BBP/Series.lean` are `hasSum_bbpTerm` and `norm_bbpTerm_le`.
Both assume exactly `x ∈ Set.Icc (0 : ℝ) 1`; the norm bound quantifies every
`j : ℕ`. The proofs explicitly bound the ratio by `1/16`; the sum proof obtains
positive `1-q`. Geometric summation and multiplication identify `P/(1-q)`.
Power monotonicity and the polynomial absolute bound give `8*(1/16)^j`.
All helper facts stay local; there is no new definition or public helper.

The first sum proof's broad `simp` using commutativity produced mismatched
multiplication orders inside the polynomial. `convert` followed by `ring`
closed the exact intended target. Linter feedback removed redundant tactic
sequencing and ensured endpoint tests used the exported theorems. These were
compiler/linter issues, not missing mathematics. No external proof scripts,
extra libraries, placeholders, or proof bypasses were used.

From the correct root, Lean reported `4.37.0-rc1`; baseline and integrated
`lake build` passed with 7201 jobs, and final source validation had no warnings.
The root-import `Test.lean` passes with twenty-two exact type/axiom guards,
preserving all twenty earlier audits and definition/value checks. Both actual
new axiom lists were inspected before guarding them: exactly `propext`,
`Classical.choice`, `Quot.sound`. Checked both `x = 0` and `x = 1` for the sum
and bound, and `j = 0` for all admissible `x`. `git diff --check` passes.

Separate mathematical review confirmed the quantifiers, signs, real division,
closed endpoints, denominator positivity, and majorant independent of `x`.
The only added import is pinned Mathlib's `Analysis.SpecificLimits.Basic`;
B1a definitions/proof, the earlier statements, pins, manifest, CI, and policies
are preserved. No clean-environment build or remote CI result is asserted.

### Status and review preparation

Only B1a/T1, B1b/T2, and T3's pointwise bound are checked. T3's remaining
measurability, summability/integrability instances and interchange, T4,
antiderivative/FTC conditions, integral endpoint evaluation, and final B1
assembly remain open. B2/B3/V/Hπ/T and π disjunctivity remain unproved;
B4 retains vanishing errors and arbitrarily late visits, and P3 retains
open-interval visits. Both plans and the blueprint propose B1c only for new
authorization. No further milestone has begun. Keep the direct `HasSum`
integral route and B1-before-B3 order; the local workflow needed no new tooling.

The [B1b handoff](b1b-handoff.md) records the exact results and scope. Required
Gemini review, final preservation checks, local commits, and the post-commit
necessity assessment are recorded below when completed.


### Gemini review and final validation

Gemini Carbon High completed the thirteen-file exact supplied-diff review with
**no actionable correctness, policy, or documentation-consistency findings**.
Conversation: `374e74bf-0499-402c-bc1d-c413278a6a00`. The
[saved report](agy-reports/b1b-review.md) includes scope/diff hash, complete
response, terminal fields, observed progress, and limitations. One invocation
completed in 212.730 seconds: exit 0, `SUCCESS`, substantive nonempty response,
no terminal error/finished-reason/denied-action fields. It used five read-only
file calls and no observed shell/write tools. No recovery or substantive-fix
follow-up was needed. The finalization reminder is to record actual commits
and the post-commit necessity review, not a correctness finding.

Sandbox restrictions prevented CLI-owned log/conversation/cache persistence,
while authentication and the full review succeeded. The last tool return
truncated some intermediate text events at its output budget; the complete
terminal JSON/response and process exit were retained. The report explicitly
records that capture limitation. Available chunks/result/timestamps are saved
separately under `/tmp`; future polls should use a larger output budget as
response deltas begin. No permission setting or effort/model changed.

Before review, preservation passed for 24 unrelated/protected hashes, B1a's
unchanged declarations, all twenty earlier guard blocks and all original
checks, and archived prompt bytes. All 171 local Markdown links/anchors passed.
The post-review report and outcome records receive final preservation/link and
whitespace checks before staging/commit. No substantive code changed after
the passing build and twenty-two-theorem audit; no additional Lean rerun is
needed solely for factual review/commit records.


### Post-commit necessity review and final handoff

Committed the reviewed milestone locally as
`0f5d5da16c51e805294f32aec8f633ee462d1582` on `feature/attempt03`, with parent
`32e0974`. `git commit --only` selected fourteen task-owned files; the remaining
working-tree changes are the preserved Obsidian, notes, and papers. No push or
PR was made. Pre-commit checks passed for 206 local Markdown links/anchors,
24 unrelated/protected hashes, B1a declarations, all twenty earlier audits
and original checks, archived prompts, and staged/global whitespace.

Then reread the committed module, root export, and audit additions. The local
ratio facts supply the geometric premises, denominator positivity, norm signs,
and exponent bound. The polynomial bound and multiplication inequality supply
the requested uniform majorant, with exact algebra normalizing the final
expressions. The existing public root import, full type and axiom checks, and
boundary examples provide the required importer/trust/semantic coverage.
Each piece serves the authorized statement, proof, or acceptance checks; no
extra API or removable proof layer was found. No substantive simplification
or fix was warranted, so no focused Gemini follow-up or empty code commit
was made.

The final two-file documentation commit records this actual retrospective and
[handoff](b1b-handoff.md), with fresh whitespace/link/preservation checks.
The reviewed source and audits are unchanged after their successful validation.
Its commit ID is reported after committing. Stop at B1b: no interchange,
integral evaluation, full BBP identity, B2/B3, or universal visitation proof
has been begun. Pause for the user's next decision.


## 2026-11-25 — B1c sum/integral interchange

### Authorized endpoint and checkout

Executed only the first Current prompt, after `AGENTS.md`, the B1b handoff,
current plans, blueprint, workflow, source, audits, and trust/status records.
Announced the endpoint before editing: one unconditional coefficient-series
`HasSum` to the unevaluated rational integral, its export/audit, validation,
required review, local commit/necessity review, and durable handoff. Archived
prompts were not executed; completed B1 source review/B1a/B1b were not repeated.

Actual HEAD was `57a0b0a6f6fbd078bc90073e627de37b26eef63d` on prepared branch
`feature/attempt-04`; remote main was `4eb973b0c3521a962a90f3d0aacafc2a4d5d7d50`,
matching local main/origin/main and HEAD's parent (merged PR #3). Preserved
unrelated Obsidian, notes, and papers work. The exact saved `agy` prefix check
returned `decision: allow`; workspace/temporary write limits and no escalation
remain in effect, without permission changes.

### Checked argument, compiler feedback, and validation

Pinned source inspection found the requested interval dominated-convergence
`HasSum` API at `Mathlib/MeasureTheory/Integral/DominatedConvergence.lean:218`.
The measurable-term premise uses restricted volume; the bound, summability,
and limit premises use almost-everywhere implications under unrestricted
volume. The local inclusion `uIoc 0 1 ⊆ Icc 0 1` and `ae_of_all` match these
precisely. Polynomial continuity, B1b domination/pointwise sum, geometric
summability, and constant interval integrability discharge all five premises.
B1a then rewrites each term integral, preserving `HasSum` directly.

`hasSum_bbpCoeff_integral` has exactly the requested unconditional statement;
its existing public root import suffices. The proof compiled on its first
module check, with no compiler/library/mathematical failure. No external code,
extra library, proof bypass, public helper, or tail layer was used. Meaning
review confirmed volume, forward interval orientation, both endpoints,
zero-based natural indices, real division, and no hidden analytic hypotheses.

Lean is `4.37.0-rc1`; baseline and integrated `lake build` pass (7201 jobs).
The root-import audit passes with twenty-three full type/axiom guards and all
previous definition/value/boundary checks. The new actual axiom list was
inspected before guarding it: `propext`, `Classical.choice`, `Quot.sound`.
`git diff --check` passes; pins, manifest, reviewed definitions, and existing
root imports are unchanged. The only added import is Mathlib dominated
convergence. No clean-environment or remote CI result is claimed.

### Status, retrospective, and review preparation

B1a/T1, B1b/T2, and B1c/T3 are checked. T4, antiderivative/FTC conditions,
integral evaluation, and final B1 assembly remain unproved. B2/B3, V, Hπ, T,
and π disjunctivity stay open; B4 retains vanishing error and arbitrarily late
visits, and P3 retains open-interval visits. No later milestone was begun.
Both plans and the blueprint now propose B1d rational kernel decomposition
only for separate authorization; session instructions pause after B1c.

The pinned API and local compiler loop sufficed without new infrastructure.
Retain the direct `HasSum` integral route, B1-before-B3 order, and existing
review/commit cadence. The [B1c handoff](b1c-handoff.md) records the full result,
validation, and stopping point. Required Gemini review and commit/necessity
outcomes follow when actually completed.


### Gemini review and final validation

Gemini Carbon High returned **explicit no findings** on the complete twelve-file
supplied diff against `57a0b0a`. Conversation:
`4a662fa5-c864-445d-bd2c-9e10168f1c93`. The [saved report](agy-reports/b1c-review.md)
records the full response, diff hash, timestamps, both attempts, and limitations.

The initial invocation (13.070 seconds) ended with exit zero / `SUCCESS`,
empty response, and denied temporary-input `read_file`: incomplete. Captured
events/stderr and the CLI log identified the internal headless file permission
failure and terminal stream exit. The process-list check was sandbox-denied,
but execution completion and recovery's `active=false` established no overlap.
The single focused recovery supplied the full diff inline, prohibited retrying
the denied read, and retained the explicit conversation and all twelve files.
It completed in 209.461 seconds, exit zero, `SUCCESS`, nonempty no-findings
response, and absent terminal error/finished-reason/denied-action fields.
No scope was omitted, permissions changed, or substantive follow-up needed.

All observed reviewer tool calls were read-only file reads. Gemini did not
rerun Lean or inspect the Mathlib checkout/manifest; those depend on the caller's
validation. Recovery CLI persistence was sandbox-denied, but review completed.
Each execution chunk was captured with 50,000 tokens and saved separately before
summarization; none was truncated. A combined-event diagnostic display was
abbreviated, and the terminal response was then separately read in full.

Preservation passed for 25 unrelated/protected hashes, existing B1a/B1b code,
all twenty-two prior guards and other checks, old prompt bytes, and earlier log
entries. Manifest/dependency pins, project imports, and trust tokens passed;
pre-review local links/anchors passed (184). Final factual review records and
staging receive fresh preservation/link/whitespace checks before committing.
The passing Lean proof/audits are unchanged. No later milestone was begun.


### Post-commit necessity review and final handoff

Committed the reviewed B1c milestone as
`f4184d8d5ccb112f9449e6e9148d8cbcc50b35e9` on `feature/attempt-04`, parent
`57a0b0a`, using `git commit --only` for thirteen task-owned files. Staged
whitespace, 235 local Markdown links/anchors, and preservation checks passed.
Only the unrelated Obsidian, notes, and papers work remained. No push, PR,
history rewrite, or permission change occurred.

Then reread the committed `Series.lean`, root import, and audit additions.
The shared interval inclusion supplies B1b's domain in two premises. The
explicit term-integral `HasSum` selects the required API and kernel; continuity,
domination, geometric summability, constant integrability, and pointwise sum
each discharge a necessary premise. The final B1a rewrite gives the exact
coefficient sequence. The root import and full type/axiom guards meet export
and trust requirements. No proof layer or helper was removable with a justified
simplification; no substantive fix, focused review, or empty code commit was
needed.

The final two-file documentation commit records this retrospective and the
[completed B1c handoff](b1c-handoff.md), after fresh whitespace/link/preservation
checks. The reviewed proof and audits are unchanged after successful Lean
validation. Its ID is reported after committing. B1d is proposed only; stop
before rational kernel algebra, antiderivative/FTC, integral evaluation,
full B1, B2/B3, or V. All open obligations and conditional premises are retained.


## 2026-11-25 — Complete B1 after the checked B1c bridge

### Authorization, endpoint, and actual checkout

The user asked to keep going and complete B1 after discussing B1d and the
primitive/FTC stages. Interpreted the explicit full-B1 objective as authorization
for rational decomposition, derivative, integral evaluation, and assembly,
reusing completed B1c unchanged. Announced that bounded endpoint before editing,
including exports/audits, validation/review, local commit/necessity review, and
handoff. Stop before B2/B3 or universal visitation; no archived prompt was invoked.

Starting HEAD was `0584737a5cba74ad4acc1754457c260e2ea468b8` on `feature/attempt-04`.
Live remote main remained `4eb973b0c3521a962a90f3d0aacafc2a4d5d7d50`, matching
local main/origin/main and an ancestor of HEAD. Preserved unrelated Obsidian,
notes, and papers work and saved 25 protected/unrelated file hashes. No branch
recreation, permission change, dependency change, or history rewrite occurred.
Read repository instructions, current source/audits, plans/blueprint, prior
handoff, and assessed argument. The existing workflow/trust policy governs;
the earlier source review and B1a/B1b/B1c proofs were not repeated.

### Independent proof and compiler feedback

Read actual pinned `HasDerivAt.log`, `HasDerivAt.arctan`, polynomial derivative,
`ContinuousOn.intervalIntegrable_of_Icc`, and
`intervalIntegral.integral_eq_sub_of_hasDerivAt` signatures. Existing public
Mathlib imports already expose these APIs; no new import was necessary.

`bbpKernel_eq_partialFractions` proves T4 on `Icc 0 1`, using local denominator
bounds and field/ring algebra. `hasDerivAt_bbpPrimitive` proves the ordinary
derivative, including endpoints, of the assessed logarithm/arctangent primitive.
`integral_bbpKernel` supplies kernel continuity/integrability, invokes FTC on
`uIcc 0 1 = Icc 0 1`, and evaluates `F(1)-F(0) = π`. `hasSum_bbpCoeff`
rewrites the unchanged B1c bridge and proves the full unconditional BBP series.
No primitive/kernel definition, unused helper API, preliminary tails, extra
library, external proof translation, or proof bypass was introduced.

Scratch failures were compiler/tactic issues: default field normalization did
not discharge rearranged denominators; `convert` exposed a function equality;
an untyped continuity-division application made `fun_prop` unfold reals and
hit the default heartbeat limit; endpoint normalization left a ring identity.
Local positivity plus `linarith`, `rfl`, explicitly typed continuity facts,
and `norm_num`/`ring` resolved them. Linters removed redundant sequencing.
No statement, limit, or linter setting was weakened.

### Validation, mathematical meaning, and status

Lean reports `4.37.0-rc1`; baseline build/audit passed with 7201 jobs and 23
existing guards. Production module and integrated `lake build` pass without
warnings. The actual four new axiom lists were inspected before guarding:
exactly `propext`, `Classical.choice`, `Quot.sound`. `Test.lean` passes 27 full
root-import type/axiom audits and all earlier definition/value/boundary checks.
`git diff --check` passes; pins, manifest, reviewed definitions, root imports,
source conventions, and CI are unchanged. No clean-environment/remote CI claim.

Separate meaning review confirms real division, natural zero-based series,
nonzero kernel denominators and positive log arguments on both endpoints,
ordinary derivatives, volume measure, forward `0..1` orientation, correct FTC
integrability premises, and exact Mathlib π through `arctan_one`. The final
`HasSum (fun j : ℕ => bbpCoeff j / (16 : ℝ)^j) Real.pi` has no hypotheses.
All eight BBP theorems and 27 total audited results are now checked.

Both plans and the blueprint mark Step 3/M2 checked. B2/B3, V, Hπ, T, and π
disjunctivity remain open; B4 retains vanishing error and arbitrarily late
visits, and P3 retains open-interval visits. The next proposal is B2a's
finite-prefix/convergent-tail split, only with separate authorization.
The [B1 handoff](b1-handoff.md) records precise claims and remaining work.
Local source search and typed compiler feedback sufficed; retain the planned
order and Gemini/Viewpoint cadence without optional tooling or a process rewrite.

### Review preparation

The required Gemini review will receive the exact task-owned diff against
`0584737` inline, avoiding B1c's demonstrated temporary-file permission obstacle.
Keep the literal approved Carbon High/plan prefix, read-only repository file
tools, no shell/Bash/modifications, twenty-minute deadline, bounded polling,
and separately saved execution capture. Final review/commit/necessity outcomes
are recorded below only when completed.


### Gemini review and final validation

Gemini Carbon High returned **explicit no findings** on the exact twelve-file
B1-completion diff against `0584737`. Conversation:
`a5edb71a-c1be-402f-b627-8c8e1939edd2`. The [saved review](agy-reports/b1-review.md)
records the full response, scope/diff hash, progress, terminal fields, capture,
and limitations. One invocation took 259.935 seconds, exit 0, `SUCCESS`,
nonempty response, and absent terminal error/finished-reason/denied-action fields.
No retry or substantive fix/follow-up was needed.

The saved exact prefix rule was rechecked: `decision: allow`. Inline review
input avoided B1c's temporary-file read permission obstacle without changing
permissions. The reviewer completed 26 read-only repository-file reads; no
shell/mutating tool was used. Its review included manifest and CI inspection,
but actual Lean/axiom/Git/hash checks and the pinned Mathlib source signatures
remain caller validation. CLI persistence was sandbox-denied while existing
login and review succeeded. No clean-environment or remote CI claim is made.

All five execution chunks were saved separately, using 50,000 tokens at startup
and 60,000 per poll; none was truncated. A step-summary display was abbreviated
after saving the complete capture, and the terminal result was separately read
in full. The review report normalizes file links and corrects one erroneous
response-only path; no source change was required.

Pre-review preservation passed for 25 unrelated/protected hashes, all B1a/B1b/B1c
declarations, all 23 earlier audits and other checks, archived prompt bytes,
and earlier log entries. Manifest/package revisions and imports/trust checks
passed. Local Markdown links/anchors passed (192); final records and staging
receive fresh link/preservation/whitespace checks. The passing Lean source and
audits remain unchanged. No B2/B3 or visitation proof work was begun.


### Post-commit necessity review and final handoff

Committed the full B1 milestone locally as
`5cbbd14fbf7e42392b314a553090d34ef22a93a8` on `feature/attempt-04`, parent
`0584737`. `git commit --only` selected the thirteen task-owned paths. Staged
whitespace, 240 local Markdown links/anchors, and preservation checks passed;
only the original Obsidian, notes, and papers work remained. No push, PR,
history rewrite, or permission change occurred.

Then reread the committed additions, root export, and audits. Local positivity
and power bounds discharge field denominators. Polynomial derivatives and log
nonzero facts justify the chain rules; the denominator identity and partial
fractions match the kernel. Kernel continuity supplies interval integrability;
the FTC application uses the derivative at every point of the closed interval,
and exact endpoint arithmetic yields Mathlib's π. The final rewrite preserves
B1c's coefficients and `HasSum`. Each new theorem has a direct consumer or is
the requested endpoint; the root import/type/axiom guards provide the required
export and trust evidence. No unnecessary layer or substantive simplification
was justified, so no follow-up fix review or empty code commit was made.

The final two-file documentation commit records this retrospective and the
[completed B1 handoff](b1-handoff.md), with fresh link/whitespace/preservation
checks. The reviewed source/audits remain unchanged after passing validation.
Its ID is reported after committing. Step 3/M2 is complete; stop before B2a,
B2/B3, or V. No visitation or disjunctivity hypothesis has been discharged.

## 2026-11-25 — Prepare the complete B2 session

The user reported PR #4 merged and requested preparation of a new branch and
a step-by-step prompt for all of B2, without beginning proof work. GitHub
confirmed the merge at `53ae688f3c56becdb3ca562d75e6eb3c95fe9dd7`.
Switched to `main`, ran `git pull --ff-only origin main`, and created/switched
to `feature/attempt-05-b2` from that commit. Unrelated local work was retained.

The first current section of [session-prompts.md](session-prompts.md#current-prompt-b2-complete-orbit-bridge)
now specifies the convergent B2a split, independently defined recurrence and
range, finite-sum identity, exact π-orbit bridge, audits, review, local commits,
necessity review, and handoff. It ends before B3, optional modular computation,
or visitation. The previous paused-after-B1 instructions were moved to the old
section with their anchor retained; the older archive was preserved. Entry-point
and next-task references in both plans and the blueprint agree with the new scope.

This is prompt preparation only. B2/B3, V, Hπ, T, and π disjunctivity remain
unproved; B4/P3 retain every hypothesis. No Lean source, test, dependency, or
pin changed, so no new Lean build/audit is claimed. Whitespace, all 11 unrelated
file hashes, exact previous-prompt/archive preservation, and 115 local links
in the review scope passed; final records receive the same checks.

Gemini Carbon High returned explicit no findings for the six-file preparation
diff against merged main. Conversation: `da7f8d40-3204-4276-b930-9ed1c7da2421`.
Exit zero, nonempty `SUCCESS` response, no terminal error or denied actions;
the single invocation took 309.920 seconds by caller timestamps. See the
[review record](agy-reports/b2-prompt-review.md) for capture, progress, findings,
and limitations. No proof change or substantive prompt fix was needed.
The preparation is finalized in a local documentation commit; no push or PR
is part of this request. The next session must invoke the first Current prompt
to begin B2, then stop at its specified endpoint.

## 2026-11-25 — Adopt B1 process improvements

Authorized as one process-only milestone from `563ffed` on the existing
`feature/attempt-05-b2`, preserving unrelated work and both existing local
commits. Consolidated durable rules and mandatory Gemini operations, established
record ownership and handoff conventions, added offline documentation/review
evidence tools and CI checks, and shortened the current B2 prompt by linking
procedures. Its exact mathematical contracts and archive remain unchanged; B2
was not executed. The original retrospective remains a dated proposal record.

The [meta-plan adoption](meta-proof-plan.md#b1-process-adoption--2026-11-25)
connects decisions to evidence and specifies future measurements without
inventing historical gains. The [process handoff](process-improvements-handoff.md)
records checks, required review, limitations, finalization, and restart details.
B2/B3, V, Hπ, T, and π disjunctivity remain unproved; B4/P3 retain their hypotheses.

Initial Carbon High review completed with explicit no findings. A caller-found
path-traversal edge in the historical-link exception was tightened and sent for
focused follow-up. The apparent Git blocker was resolved by using the existing
Git allow rule with a standalone command, without permission/configuration changes.
See the [review record](agy-reports/process-improvements-review.md) for outcomes.

Full and focused Carbon High reviews both returned explicit no findings; both
captures are complete. Final validation passes 23 utility/CI tests, 41 Markdown
files, whitespace, exact staged scope, and preservation checks. No Lean check
was rerun because no Lean source or dependency changed. Review limitations and
per-invocation elapsed times are in the linked report. Local finalization follows.

Committed the 24 owned paths locally as `3ef470c6aced848edd7675e28fc9b5f99d92f3c0`
on the original branch, preserving its prior commits and unrelated work.
Post-commit inspection found each tool/check and consolidated guidance layer
necessary; no further substantive simplification was justified. A final handoff/
log receipt records completion with fresh link, whitespace, scope, and preservation
checks. No push, PR, permission change, Lean change, or B2 execution occurred.

## 2026-11-25 — Documentation alignment and publication follow-up

After the process milestone, the user authorized deleting the unused untracked
`src/` scaffold and opening the original PR #5
([merge commit](https://github.com/adamfeuer/pi-disjunctivity/commit/b166703786600953b292b19b96ddf08e989d21b5)).
The PR includes B2 prompt preparation, the retrospective, and its process
improvements; it does not implement B2. Build and process CI passed at `4e5bc2f`.

A follow-up audit found a historical nineteen-theorem count still labeled
current in the foundations overview. Corrected that framing, directed subsequent
research from AGENTS to the proof plan, and replaced duplicated mutable audit
inventories with links to `Test.lean` and the blueprint. The formulation retains
its dated B1 snapshot. No theorem contract, proof, pin, current/archived prompt,
or unproved hypothesis changed. See the
[handoff follow-up](process-improvements-handoff.md#documentation-alignment-and-publication-follow-up--2026-11-25)
and [review record](agy-reports/process-improvements-review.md) for acceptance
evidence and limitations. B2/B3, V, Hπ, T, and π disjunctivity remain unproved;
B4/P3 retain their hypotheses.

Documentation follow-up acceptance: 23 tests and the 41-file documentation
check passed, with whitespace and preservation checks. Carbon High returned
explicit no findings in one invocation (284.916 seconds by caller timestamps),
with complete capture; see the linked report for limitations. Final factual
receipts are caller checked before committing and updating PR #5.

## 2026-11-25 — B2 implementation: convergent split checkpoint

Verified PR #5 merged at `c3b3bd1dff4f975a93a1530e4daeaf9273a0176d` and
created `feature/attempt-07-b2-orbit` from updated `main`. Existing branches and
unrelated Obsidian, notes, and papers work are preserved. The invoked current
prompt authorizes all B2, with regular pushes and no PR; updated the proof plan
before implementation. B3 and visitation remain outside scope.

Baseline Lean `4.37.0-rc1`, `lake build` (7201 jobs), all 27 prior audits, and
whitespace passed. Added exposed prefix/tail/recursive definitions in
`BBP/Orbit.lean`; early root-import equation probes passed. Pinned Mathlib's
`hasSum_nat_add_iff'`, `HasSum.mul_left`, and `pow_sub₀` supply the convergent
split. Prefix normalization first proves `j ≤ n`; tail normalization preserves
the `n+r+1` coefficient and `r+1` denominator. The defined tail's `HasSum` and
scaled π equality follow without convergence hypotheses.

Integrated build (7203 jobs), 30 full type/axiom guards, definition and zero-index
checks, and 23 offline utility tests pass. All three new axiom lists are exactly
`propext`, `Classical.choice`, `Quot.sound`. Scratch repairs concerned an API
argument and exponent normalization; a boundary simplification needed explicit
`Nat.zero_add`. No mathematical gap or changed contract was involved. B2a is
checked; checkpoint review/commit and recurrence/range/orbit work follow within
the same authorization. B3, V, Hπ, T, and π disjunctivity remain unproved;
B4 retains vanishing error and late visits, P3 retains open-interval visits.

Carbon High completed the exact six-file B2a review: no proof/audit/trust
findings, one low-severity stale Step 4 status and audit-count finding in the
proof-plan overview. Corrected the status and replaced the duplicated count
with the executable inventory link. These are factual documentation repairs;
no mathematical statement or code changed. The complete B2 review will include
them. [Review evidence](agy-reports/b2-review.md) records full capture, terminal
fields, coverage, and limitations. Checkpoint commit/push follows validation.

## 2026-11-25 — B2 recurrence and exact orbit bridge

Committed and pushed the reviewed B2a checkpoint as
`d4135bea00cd5fdb47468f09301dc269abfd8b93` on `feature/attempt-07-b2-orbit`.
Post-commit inspection found the split theorem, tail `HasSum`, scaled identity,
exposed definitions, root export, and guards necessary for the specified B2
contracts and next proof layer; no substantive simplification was justified.
No empty follow-up commit was made.

Added private prefix zero/successor lemmas and the three public results
`bbpRecurrence_mem_Ico`, `bbpRecurrence_succ_eq_fract_bbpPartialSum`, and
`fract_pow_mul_pi_eq_bbpRecurrence_add_bbpTail`. The recurrence proof explicitly
uses the integer witness `-16 * ⌊bbpPartialSum n⌋`; the final bridge combines
that identity with the scaled split and `Int.fract_fract_add`. No convergence,
range, density, or visitation hypotheses enter the final theorem. B3 has not
begun. The original B1 proofs and all earlier audits remain unchanged.

Full root-import types and actual axiom lists passed; all three lists contain
only `propext`, `Classical.choice`, `Quot.sound`. Boundary probes explicitly
instantiate recurrence/orbit theorems at zero and the orbit theorem at one;
definition arithmetic also checks `y(1)=2/15` and the two-term prefix. Scratch
feedback corrected a natural-subtraction rewrite; a production line-length
warning was fixed without changing linters. No missing mathematics was found.

All B2 mathematical obligations are checked. Complete milestone review,
validation, commit/push, post-commit necessity review, and final handoff
acceptance are recorded in [the B2 handoff](b2-handoff.md) and
[review report](agy-reports/b2-review.md). B3, V, Hπ, T, and π disjunctivity
remain open; B4 retains vanishing error and late visits, P3 retains
open-interval visits. The current session entry now records the B2 stopping
point, and B3 is proposed only.

## 2026-11-25 — B2 accepted, pushed, and reviewed for necessity

Complete Carbon High review returned explicit no actionable findings, including
resolution of the B2a documentation issue; both captures are complete. See
[the review report](agy-reports/b2-review.md) for scope, timing, conversation
persistence limitation, and caller-versus-reviewer checks. Final validation
passes pinned build (7203 jobs), 33 guards, 23 offline tests, 44 Markdown files,
whitespace, exact owned staging, and preservation. No remote CI or clean rebuild
is claimed. No proof changes followed passing validation/review.

Committed and pushed the complete bridge as
`a7f31bc63e00082c14f8579a3c3e17ca6b523ddf`, following pushed B2a `d4135be`.
Post-commit review found all definitions, two private prefix lemmas, six public
contracts, exports, and audits necessary for the specified endpoint or proof
chain. No substantive simplification or empty code commit was warranted.
The [durable handoff](b2-handoff.md) contains exact contracts, both implementation
commit IDs, acceptance/necessity evidence, and a command identifying its own
final receipt commit. That factual receipt receives preservation/link/whitespace
checks and is pushed separately. No PR was opened; unrelated work is preserved.

B2 is complete; M3/Step 4 is not. B3 tail bounds/decay, V, Hπ, T, and π
disjunctivity remain open. B4 retains vanishing error and arbitrarily late
visits; P3 retains open-interval visits. Stop before the proposed B3 task or
visitation research. The current prompt records this boundary.


## 2026-11-25 — Replacement B2 process and tool plan

Saved the [tooling recommendations](lean-tooling-recommendations.md), then
reviewed the expanded B2 retrospective, meta-plan, and previous tooling prompt.
The [replacement plan](b2-process-tool-improvement-plan.md) specifies process
improvements, completed-B2 LSP replays, selective skill evaluations, acceptance
criteria, and explicit deferrals. The prior prompt is archived and all active
entry links select its replacement. The meta-plan records a proposal, not adoption.

This is plan-writing only. Future improvement implementation precedes B3;
B2 proof development is out of scope and completed B2 is test material only.
No tool installation, skill activation, configuration, Lean change, or new
mathematical result is claimed. See the
[planning handoff](b2-improvement-planning-handoff.md) and
[review report](agy-reports/b2-improvement-planning-review.md) for actual
validation, review, concurrent-commit handling, and local publication evidence.


## 2026-11-25 — Carbon adversarial review guidance

The user authorized adopting the review-guidance subset of the B2 improvement
plan. The Carbon procedure now routes Lean proof reviews to the proof guide,
tooling/meta-plan reviews to the strategy guide, and substantive mixed work to
both. The two guides retain their scrutiny while respecting Carbon's read-only
execution boundary. Reviews separately report defects, nonblocking improvements,
and open questions; every item receives a reasoned disposition and cycle-wide
reporting preserves earlier fixes and suggestions.

See the [review-guidance handoff](carbon-review-improvements-handoff.md) and
[review report](agy-reports/carbon-review-improvements-review.md) for actual
validation, items/dispositions, and local publication evidence. The remaining
improvement implementation and all open mathematical obligations are unchanged.
No installed-tool evaluation or gain in reviewer effectiveness is claimed.

## 2026-11-25 — B2 process and tool improvement evaluation

Invoked P0–P5 on the user-prepared improvement branch at `e83580e`.
Implemented signature/index discipline, manual semantic review, bounded reads,
and I6 diagnostic-log retention, reconciling the prior Carbon guidance subset.
The P1 checkpoint returned no defects and four implemented improvements;
full-cycle review/acceptance is in the [handoff](b2-improvements-handoff.md)
and [review report](agy-reports/b2-improvements-review.md).

The [evaluation](b2-tool-evaluation.md) records pinned temporary LSP protocol
success, blocked persistent installation/configuration, selected-skill
compatibility checks, original seeded skill evaluations, and explicit decisions.
Shell remains default; host adoption is deferred. No production Lean, audit,
pin, manifest, or mathematical contract changed. B3/V/Hπ/T remain open;
B4/P3 retain their premises. The user later authorized branch pushes, no PR.

## 2026-11-25 — B2 tooling installation follow-up

The user completed persistent installation. After correcting an overstrict
config comparison and repairing an empty generated launcher, app restart made
all five MCP tools available and tested in this conversation; the four installed
skills were visible and exercised. The requested [repeatable installer](b2-tool-installation.md)
uses the tested Python module entry point, validates packages/protocol before
configuration, and reuses matching components. A fresh isolated installation
passed with its console wrapper deliberately emptied. See the
[evaluation follow-up](b2-tool-evaluation.md#persistent-installation-and-native-host-follow-up)
and [review report](agy-reports/b2-improvements-review.md#repeatable-installation-follow-up).
Clean descendant shutdown and app disable/restore remain pending; known-case
skill checks do not measure broader usefulness. No Lean contract or proof changed.


## 2026-11-25 — B3 authorized baseline and argument criticism

Invoked the current B3 prompt on the prepared `feature/attempt-08-b3` branch
at `ae4a0e3`. Recorded the full implementation/acceptance sequence in the
proof plan before proof work. The index was empty; unrelated Obsidian settings,
notes and papers are preserved. Pinned Lean `4.37.0-rc1`, baseline `lake build`
(7203 jobs) and `lake env lean Test.lean` pass with exit 0.

Applied the adapted search/proof skills and `pi-argument-critic` to the proposed
estimate: all four coefficient denominators are positive, their reciprocals
are bounded by that at `8*j+1`, and `4+2+1+1=8`. Tail coefficients start at
`n+1`; geometric weights start at `1/16` and sum to `1/15`. The resulting
`8/(15*(8*n+9))` tends to zero. No missing mathematical premise was found in
this same-session criticism; denominator order, casts and convergent-sum
comparison still require Lean proofs. It supplies no visits and cannot remove
B4's arbitrarily-late-visitation premise or P3's open-interval-visitation premise.

All five native LSP tools are exposed and exercised against unchanged B2:
diagnostics pass, source extraction locates the generated additive split
lemma's multiplicative source, hover exposes `pow_sub₀` with its nonzero and
index-order premises, and goal inspection shows the tail reindexing equality.
Search first reported an unavailable index and later a warming index with the
generated declaration found; neither state is used as a negative theorem test.
The configured project root, disabled REPL and Python module command match
the user's successful migration receipt. No installation/configuration change.
The prompt-requested isolated proof workers use scratch files only; the caller
owns integration and final checks. The compact root `PROGRESS.md` points here
and to the mathematical plan, as required by the invoked prompt.


## 2026-11-25 — B3 proofs and intermediate review checked

`BBP/Tail.lean` exports `abs_bbpCoeff_le`, `abs_bbpTail_le`, and
`tendsto_bbpTail` with the exact unconditional B3 contracts. The coefficient
root probe passed before tail composition; B2's `hasSum_bbpTail` and a local
geometric `HasSum` give the norm bound. Denominator growth and squeeze give
decay. No private/public helper API, definition change or new hypothesis.
Pinned build (7205 jobs), root/audit checks, actual three-axiom guards and
integrated native diagnostics pass without warnings. Scratch/compiler repairs
were elaboration/normalization issues, not missing mathematics.

Intermediate Carbon High review completed with no defects/questions and two
nonblocking audit improvements, both implemented: the definition-free zero-index
π error bound and B4 compatibility at the actual `n+1` recurrence offset with
its complete late-visitation premise retained. See [the report](agy-reports/b3-review.md)
for exact diff, terminal/capture/log inspection, cost and periodic-update limits.
The full milestone review and commit/necessity/push steps remain pending.
The [handoff](b3-handoff.md) and [retrospective](retrospectives/retrospective-2026-11-25-b3.md)
record those boundaries. V, Hπ, T and π disjunctivity remain open; P3 still
requires open-interval visits. No visitation research or final assembly begun.


## 2026-11-25 — B3 complete precommit review

Full Carbon High review accepted all three unconditional contracts and the
14-file scope, rechecked intermediate I1/I2, and found no defects, new
improvements or blocking questions. Both captures/logs were inspected; see
[the report](agy-reports/b3-review.md) for exact hashes, conversations, timing,
progress-update gaps and retention limits. The active entry now records the B3
stopping boundary; its executed prompt and older archive are preserved.
Only factual acceptance receipts change after the reviewed Lean/audit snapshot.
Commit, post-commit necessity inspection and verified push follow; no new
mathematical work or research is authorized.


## 2026-11-25 — B3 accepted, pushed and reviewed for necessity

Implementation commit `06d15b74c96369870615de526bee8bf621956704` contains exactly the
14 owned files and is pushed to `origin/feature/attempt-08-b3`; `git ls-remote`
verified equality. Post-commit inspection of the actual source and audits found
all three contracts, local majorant/comparison facts, export and checks needed
for the endpoint or proof chain. No substantive simplification or empty code
commit was warranted. The [handoff](b3-handoff.md) records that inspection and
identifies its final factual receipt commit via Git; that receipt receives
documentation/whitespace/scope checks and a separate push. Reviewed Lean/audit
bytes remain identical. No PR was opened; unrelated work remains untouched.

Whole review cycle: two completed Carbon High runs, no failures/retries, no
defects, two nonblocking improvements implemented and rechecked, no blocking
questions. See [the report](agy-reports/b3-review.md) for timings/captures and
periodic-update limits. B3 supplies vanishing error only. V, Hπ, T and π
disjunctivity remain open; B4 retains late visits and P3 open-interval visits.
Stop at accepted B3; no further research or final assembly is authorized.

## 2026-11-25 — Adopt B3 process lessons and rewrite the meta-plan

The user authorized implementing the expanded B3 retrospective's improvements
and replacing the accumulated meta-plan with a concise strategy for evaluating
and revising the proving process. The [adoption handoff](b3-process-improvements-handoff.md)
owns the recommendation mapping, checks, Carbon review and publication evidence.
Execution rules live in the workflow/review procedure; the meta-plan now focuses
on uncertainties, bounded tests, decision signals and plan revision. Historical
records retain their evidence. No Lean contract, proof, audit or pin changes,
and no visitation research or new proof milestone is started.
During review, the user requested a stronger strategy for mathematical impasses.
The meta-plan now adds model problems, alternative representations, counterexample
search, precise source bridges and bounded tests, with fresh-context criticism
and explicit stopping/reopening conditions. The handoff records methodological
sources, review refinements and their limits.
The user also requested TRIZ and possible differentiated subagent/Carbon roles;
these are included as a bounded heuristic adaptation, not a proof mechanism or
authorization to start a research campaign.

## 2026-11-26 — Define and recognize mathematical stuckness

At the user's request, added the [definition and checkpoint rule](meta-proof-plan.md#recognizing-stuckness)
from the discussion, with observable signs, the distinction from slow progress
and tooling failures, and consistent parent/worker handoff requirements.
Baseline: `352eb674d04ee7c6c7586d7e8b598ffe4ff9db1c` on `feature/attempt-08-b3`.
The user explicitly requested self-review instead of Carbon for this change.
Self-review checked repeated unsupported steps, useful negative results and
environment failures against the rule; effort bounds remain binding, with no
fixed failure quota or inference of impossibility. All 38 offline process tests,
the 64-file documentation check and whitespace checks passed using the documented
`uv --no-cache run --locked --offline` prefix. No Lean files, mathematical
contracts or open hypotheses changed; no research milestone was started.

## 2026-11-26 — Prepare the full M4 Universal Visitation prompt

Prepared the [current M4 prompt](session-prompts.md#current-prompt-m4-universal-visitation)
from baseline `6d53f9d`, moving the B3 stopping point into the archive with its
old anchor and body preserved. Older archives are unchanged. Aligned active
entry links and the compact continuation pointer. This prepares authorization
on invocation; it does not start M4 or discharge V, Hπ, T or π disjunctivity.

The prompt retains the exact late-visit contract at recurrence index `n+1`,
all thresholds and interval bounds, bounded research/recovery, stuckness/TRIZ,
worker delivery rules, kernel audits, required Carbon reviews, local acceptance
and an honest incomplete endpoint if the mathematical gap persists. M5 is separate.
Self-reviewed this documentation preparation in line with the session's requested
review approach; actual M4 reviews remain mandatory. Compared the contract with
the blueprint, recurrence and existing B4 input audit. All 38 offline process
tests, the 64-file documentation check, archive-preservation checks and whitespace
checks passed. No Lean source, audit, pin or mathematical contract changed.

## 2026-11-26 — M4 bounded visitation research, incomplete

Invoked the current M4 prompt at `b7c3bca` on `feature/attempt-09-b4`, with an
empty index and unrelated Obsidian/notes/papers changes; created
`feature/m4-universal-visitation`. Baseline Lean `4.37.0-rc1`, `lake build`,
`lake env lean Test.lean` and whitespace checks passed. Recorded the finite
source/avoidance/recovery sequence in the proof plan before substantial work.

[The argument assessment](m4-visitation-obstruction.md) owns the results:
Lagarias's weak dichotomy is conditional; its identical one-based recurrence
represents `pi/16`. A root-import probe checked coefficient algebra,
irrationality after scaling and the orbit offset. A separate diagnostic model
with positive rational-function forcing and zero initialization permanently
misses an interval; parent and worker compilation passed with exactly the
permitted axioms. Its BBP-matching leading asymptotic is paper algebra.
An exact transcendental perturbation drops fixed rational-function structure.
Actual-BBP denominator clearing left residue coverage unproved.

Two bounded recovery tests also isolated gaps: maximal language entropy merely
reformulates disjunctivity, and the Thue–Morse–Mahler source supplies a nondense
number of irrationality exponent 2. No source or candidate supplied the needed
BBP-specific exclusion of an infinite proper limit set. The source/argument
skills supported separate same-session assessments; two authorized workers
returned immutable evidence and no production edits. Compiler repairs (wrong
irrationality namespace and explicit function shape) were distinct from the
mathematical obstruction. The native symbol index was unavailable; pinned
source and shell Lean worked. No new tooling was justified.

**Checkpoint:** learned exact limitations of generic decay/expansion,
irrationality, complexity and approximation routes; narrowed the missing
arithmetic mechanism but did not move the π proof frontier. No justified new
test emerged after the stated cycles. Suspend those routes and require a
concrete BBP-specific estimate/source connection before reopening them.
The meta-plan recovery loop remains appropriate; no process-policy change is
supported by this attempt. A bounded failure is not proof of impossibility.

M4/V, Hπ, T and π disjunctivity remain open. B4 retains late visits and vanishing
error; B3 supplies only the latter. P3 retains open-interval visits. Production
Lean, audits, pins and protected definitions are unchanged. The current prompt
now points to the precise restart obligation; M5 is not started.
The [handoff](m4-handoff.md), [retrospective](retrospectives/retrospective-2026-11-26-m4.md)
and [Carbon report](agy-reports/m4-review.md) own final checks, review dispositions,
local commit and post-commit necessity evidence.

Finalization: Carbon High completed with no defects or open review questions;
both nonblocking documentation recommendations were implemented. Complete
capture/log inspection passed, with source/kernel checks distinguished from
reviewer inspection. Final build/audit, 38 process tests, 68-file documentation
check, whitespace and owned-scope checks passed. Local research commit
`7cc5bd38e45315348aa7580ee83f68011971f025` contains eleven documentation paths.
Post-commit necessity inspection found no substantive simplification or unused
proof API. The handoff records the separate factual receipt commit by lookup
command. No push, PR, production Lean change or M5 work occurred. M4 remains
incomplete; the reviewed obstruction is not acceptance of V.

## 2026-11-26 — M4 persistence instruction correction

The user reaffirmed sustained work and requested durable instructions against
premature stopping. The initial attempt's small, agent-chosen research bounds
were incorrectly treated as an endpoint despite the instruction to persevere.
Its countermodels and source gaps remain valid; no external execution limit
forced the decision to finalize.

The [persistence protocol](meta-proof-plan.md#persistence-and-stopping-conditions)
now separates local experiment bounds from continued milestone authorization.
AGENTS, workflow, the current prompt, proof plan and restart pointers require a
changed inquiry after failure and allow discovery before a new estimate exists.
Historical snapshots remain identified as such; current instructions supersede
their stopping proposals. Trust, review/retry rules, exact V, M5 exclusion and
external resource/permission limits remain intact. No mathematical progress or
behavioral effectiveness is claimed for these instruction edits.

The [follow-up handoff](m4-handoff.md#persistence-follow-up--2026-11-26),
[retrospective](retrospectives/retrospective-2026-11-26-m4-persistence.md) and
[review report](agy-reports/m4-persistence-review.md) own the correction and its
acceptance evidence. Process tests (38), documentation (70 files), and whitespace
checks passed; the final subagent review completed without defects, additional
improvements or acceptance-blocking questions. Initial Carbon recommendations
and their dispositions are retained in the report; its interrupted follow-up
is not treated as a completed review.

While the focused Carbon follow-up was running, the user directed an immediate
stop, replacement by a Codex subagent reviewer, and continued proof research
during their absence. The invocation was interrupted (exit 1); its partial
response is not accepted as a completed review. The current override in AGENTS,
the review procedure and M4 prompt preserves review gates and forbids further
Carbon calls unless the user changes that instruction. The subagent review
covered the final sixteen-file correction; M4 research remains authorized.

## 2026-11-26 — M4 continuation: rational forcing structure

Research resumes after local process checkpoints `dacbd3c` and `050e025`, under
the user's instruction to keep working during their absence and to use Codex
subagents instead of Carbon for review. Lean `4.37.0-rc1`, cached `lake build`
(7205 jobs), and `lake env lean Test.lean` passed. The exact V contract and all
trust/scope constraints remain unchanged.

**Next bounded inquiry:** compare the actual BBP rational forcing with the
telescoping avoidance model at the level of pole locations, residues and
rational difference equations. The first reassessment point is an explicit
structural comparison plus a test of whether the resulting condition says
anything beyond irrationality/nonperiodicity already known. Do not formalize
a new API unless an exact visitation consumer appears. A condition that merely
rules out the old rational model is insufficient; attempt a stronger separating
example or identify a specific missing implication before changing direction.
In parallel, seek a precise primary-source connection for that structural gap,
with source hypotheses intact. This cycle's endpoint is a reassessment, not
permission to end M4. Findings and the next inquiry will be appended here.

**Checkpoint:** [the rational-forcing assessment](m4-rational-forcing.md) gives
an explicit positive completely monotone, simple-pole non-coboundary model with
the same leading asymptotic and uniform avoidance. Its rational weighted value
keeps it outside a proposed irrational-or-dense conclusion. A null BBP series
also changes the actual pi representation to a pure arctangent kernel, changing
the coefficient decay order without changing the represented constant.
The parent inspected and reran the exact-rational checker successfully; analytic
arguments remain paper proofs. Independent subagent criticism of the frozen
assessment is in progress, with both guides and no Carbon invocation.

The source-contract pass found G-function approximation/repetition theorems,
but did not verify their large-base hypotheses at the actual value. A separate
Thue–Morse argument shows that even zero normalized repetition growth does not
imply visits. This changes the next decision: do not build a G-function or
rational-telescoping Lean API for an inference already separated from V.

**Next bounded inquiry:** inspect a finite-frequency cancellation mechanism
after the null-series representation change. The first check is whether the
pure-arctangent/Gaussian factorization actually controls the phases
`exp(2*pi*i*h*16^n*pi)`, rather than just evaluating the original integral.
End this check at an exact phase identity or the first unjustified operation;
compare it with the rational model at h=21 before proposing estimates. In
parallel, one worker tests the fixed-modulus exponential sums used in a solved
Stoneham model against BBP's prefix/tail scales. These are discovery questions;
no cancellation premise is added to V and no positive answer is presumed.

**Second checkpoint:** [the arithmetic-window assessment](m4-fourier-windows.md)
extracts an unconditional fixed-modulus theorem and its finite-frequency
consumer, then tests both window length and denominator hypotheses. A fixed
rational tail correction cannot repair this comparison: its error has a finite
nonzero algebraic leading term, while a source-dependent PNT argument shows
exponential corrected odd-denominator growth at every sufficiently large
anchor. The parent and worker inspected the PNT statement at fixed modulus 4;
this is not a Lean theorem. The smaller Dirichlet specialization compiled in
both sessions with only the three permitted axioms. Exact rational checks passed.
This rejects that repair of that sufficient bound, not actual cancellation or V.

The pure arctangent identity alone evaluates the integral; it supplies no bound
on `exp(2*pi*i*h*16^n*pi)`. Exponentiating an integral and replacing it by an
integral of exponentials would be an unjustified operation. Positivity or a
Gaussian factorization cannot silently supply that step. More fixed-order
correction computations would repeat the now-resolved scale mismatch, so that
route is suspended while M4 continues.

**Changed discovery question:** a fresh-context worker constructed a positive
polynomial detector for the central hole `(1/4,3/4)` and tested whether its
radix pullback could enter pi's Gaussian-logarithm auxiliary arithmetic.
The detector is valid, but independent products incur quadratic logarithmic
height; an exact all-1 digit model defeats the proposed automatic content
cancellation. The parent inspected and reran its rational checker successfully.
The next bounded test couples two consecutive prefixes using
`p_(j+1)=16*p_j+d`: derive the actual resultant/Bézout scaling, check all digit
cases, and identify whether eliminating the height has also eliminated pi from
the arithmetic identity. Its endpoint is that identity and its precise consumer
or missing bridge, not another unquantified request for a better bound.

The first independent subagent review of the rational-forcing assessment found
no defects or unresolved diagnostic questions. Both improvements were applied:
H's nonrational-function premise is discharged using its irrational special
value, and the exact exponential sum and finite-frequency scope are now stated.
The full frozen response is retained in
`/tmp/pi-m4-rational-forcing-review-20261126/review.md`; final combined-diff
review and local checkpoint validation are still pending. No Carbon was used.

**Third checkpoint:** [the auxiliary-product assessment](m4-auxiliary-products.md)
retains the exact detector and the two-prefix test. The resultant scales as
`a^16*R_d`, with no vanishing digit cases. A Bézout representation removes a
from its constant but is an identity for every argument, including the all-1
avoiding model. Rewriting at `log(i)` yields zero upon subtraction at the
rational approximant, not a nonzero auxiliary remainder. Parent exact checker
execution passed. The independent-product and this elimination route are
suspended; they supply no pi-specific average estimate.

**Next bounded inquiry:** derive the generating functions of the actual
recurrence and carries, inspect the precise analytic-continuation/natural-boundary
connection, and test whether avoidance gives an additional restriction. The
endpoint is the actual implication and its first missing bridge or separating
example. Neither rational forcing nor a missing cylinder permits assuming the
carry word is holonomic or automatic. A worker is investigating this while
the combined partial checkpoint undergoes review; M4 remains active.

Combined checkpoint review completed with no defects, additional improvements
or unresolved diagnostic questions; the initial two improvements were verified.
All 38 offline process tests, the 74-file documentation check, working/staged
whitespace and protected-source preservation checks passed. The
[review report](agy-reports/m4-continuation-review.md) retains exact scope and
complete-response pointers. This accepts the diagnostic checkpoint only;
V remains unproved and the generating-function inquiry continues.

## 2026-11-26 — M4 continuation: generating functions and phases

The previous seven-path checkpoint is committed locally as `052234d`, with
factual receipt `7b73048`; no push or PR. The next cycle supplied an actual
analytic consequence for the BBP sequence, not visitation: its carry series K
and recurrence series Y have natural boundaries, although the forcing series H
has analytic continuation across the rest of the unit circle. Their exact
identity exhibits cancellation of those boundaries. A restricted-digit model
shows why the natural-boundary conclusion does not imply V. The
[assessment](m4-generating-functions.md) retains the source contract and gap.

To verify the critical indexing, the parent used the Lean search/proof-pattern
skills for a bounded scratch interface. Through `import PiDisjunctivity`, it
proved the carry decomposition, initial carry 3, a sufficient finite integer
range, summability of the weighted recurrence, and `HasSum (carry n/16^n) pi`.
The final immutable probe compiled with only the three permitted axioms.
No production API was added; the complex-analytic consequences remain paper
mathematics awaiting independent review.

**Next bounded inquiry:** test the exact phase-weighted correction G_h at high
frequencies, retaining its dependence on the actual orbit. First determine
whether the generic `O(sqrt(abs h))` bound is sharp on the earlier avoiding
model at frequencies divisible by 21. The endpoint is an exact identity and
an improper-integral limit, or a counterexample to that proposed calculation,
with all endpoint estimates justified. Then isolate the specific improvement
the pi phases would need. Fixed-frequency summability alone is not a new
visitation mechanism. This test is underway while the accepted frontier and
all V quantifiers remain unchanged.

**Phase checkpoint:** the generic square-root estimate is sharp along frequencies
divisible by 21 for the earlier rational avoiding model. The exact scaling
limit has nonzero real part; integrable domination controls both endpoints.
For actual BBP, `G_h(1)=e(h*pi)-1+T_h-T_(16h)` retains the unresolved orbit
phases. Fixed-frequency summability gives invariance only. An explicit diffuse
restricted-digit invariant measure also defeats an inference from averaged
frequency decay to decay along powers of 16. These are paper arguments, not
new kernel results or a disproof of a pi-specific estimate.

**Representation checkpoint:** the null family with `t(n)=n/(n+1)^4` preserves
pi, the leading coefficient and full late visitation for each fixed parameter.
Its uniform horizon laws, however, escape to infinity. A zero-base model has
the same uniform marginals and no visiting fixed orbit; every fixed probability
law gives vanishing circle offsets. Even all-index positivity bounds the
allowable parameter using the first two coefficients. The parent inspected
and reran the 240-case exact checker successfully. The assessment retains the
circle/representative distinction and missing joint-event estimate.

**Next bounded inquiries:** a 30-minute structural pass determines the rational
nullspace inside the original four simple poles, retaining O(n^-2) decay; a
separate 35-minute fresh-context pass seeks one pi-specific arithmetic mechanism
or precise neighboring-theorem test not already refuted by these examples.
Each must return an exact relation or first missing bridge, not a renamed V
premise. The parent prepares independent review of the generating, phase and
null-family checkpoint while those investigations run. Cycle bounds remain
reassessment points; M4 continues with all original quantifiers and trust rules.

The independent `/root/generating_review` review completed with no D/I/Q findings.
The exact four-path packet and full response are retained under
`/tmp/pi-m4-generating-review-20261126/`. Scratch and arithmetic checks, 38
process tests, the 75-file documentation check and whitespace checks passed.
This accepts the diagnostic checkpoint only; the two changed inquiries continue
and no V premise has been removed or silently assumed.

## 2026-11-26 — M4 continuation: logarithmic constraints

The generating/phase checkpoint is committed locally as
`9b6ca1b63f21be4f57ff195a36effa09255384c0`. Post-commit inspection verified
exactly four documentation paths, unchanged production/pins/audits, and
preservation of unrelated Obsidian, notes and papers. The note retains distinct
diagnostics without new proof infrastructure; no substantive simplification
was found. No push or PR occurred, and research continued.

The [logarithmic assessment](m4-logarithmic-constraints.md) records a positive
structural result: Baker's theorem and exact endpoint algebra give Q-rank 4
for the original four weighted pole sums, with no rational null direction.
All nonzero rational combinations are transcendental. This excludes the
rational-value model inside that precise pole space, but gives no orbit estimate.
The parent inspected the proof, reran its exact field checker, and used the
PDF skill plus installed macOS PDFKit to visually verify Baker's primary
statement on printed p.20. No installation or dependency change was needed.

A fresh-context neighboring-theorem test found a separate exact mismatch:
dimension one for the Bernoulli convolution at pi/4 does not control the
hexadecimal orbit of pi. A rational affine Thue–Morse example retains dimension
one, transcendence and irrationality exponent 2 while avoiding a fixed interval.
The parent verified the cited theorem pages and reran the finite exact checker.

The next 30-minute cycles test an allowed-prefix auxiliary construction against
the quantitative polynomial-value bound actually available for pi, and a
different identity exploiting the original pole pattern. These checks must
compare real costs or supply a discriminating identity; renamed cancellation
premises are not progress. The new assessment still requires independent
review. V, Hpi, T and final assembly remain open, with M4 research active.

**Parent extension, bounded to 20 minutes:** test whether the four-pole
uniqueness reflects its sparsity or extends to all eight simple poles
`-r/8`, r=1,...,8, after imposing coefficient sum zero. Preliminary field
components suggest a one-dimensional full nullspace generated by the earlier
zero-series polynomial C, whose coefficient sum is nonzero. The endpoint is
an exact kernel calculation with the missing angle relation justified, plus
an exact arithmetic check; no visitation implication will be inferred from
uniqueness. This would distinguish a four-pole accident from a full residue-
period constraint and explain why the known null change alters the decay order.

**Extension outcome:** the full eight-pole kernel is exactly the line generated
by the previous C=(1,-1,-1/2,-1,-1/4,-1/4,1/8,0). Its sum is -15/8, so no
nonzero null direction retains O(n^-2) decay. The paper proof uses Baker
component separation, prime factorization for log(2), log(3), log(5), and an
explicit angle-independence argument: (4+3i)/5 cannot be a root of unity since
its trace 8/5 is a nonintegral rational algebraic-integer candidate. The exact
eight-pole checker passed on its first run; the calculation finished within
the 20-minute bound. The result clarifies a representation invariant, not V.

## 2026-11-26 — M4 continuation: arithmetic costs and growing-order tails

The initial logarithmic assessment received independent subagent review with
no defects and one source-notation improvement, now applied. The combined
checkpoint review remains pending. The
[approximation-interface assessment](m4-approximation-interfaces.md) records
three changed tests: the actual polynomial-value threshold for pi and an
all-allowed-prefix interpolation barrier; arithmetic holonomy's simultaneous
continuation/rational-coefficient/denominator requirements; and the missing
second radix action after finite BBP blocking. Each test identifies a precise
failure of the proposed transfer, not a general impossibility of the method.
The parent inspected the primary theorem pages and reran the exact checkers.
A visual source check corrected a non-strict transcendence lower bound and
its corresponding strict contradiction target; all downstream comparisons
remain valid. Versioned worker artifacts preserve the correction.

The [growing-order tail extension](m4-fourier-windows.md#growing-order-corrections-a-uniform-obstruction)
answers a stronger question than the earlier fixed-rational result. For every
anchor n>=1 and every finite order K, a positive integral representation and
an exact finite remainder identity give
`abs(E(n)-R_K(n))>=15*16^(-n)/(16n+6)^2`. The coefficient denominators contain
only primes 2,3,5, so every prime in the earlier exponential product survives
in the corrected seed. Thus arbitrary K(n) still permits only n+O(log n)
absolute real-shadowing windows, whereas the tested fixed-modulus Fourier
bound needs an exponential scale. Direct orbit, raw-prefix and corrected-prefix
comparisons have different exact errors, all retained. Circular coincidences,
actual phase cancellation and other approximants remain unexcluded. The
parent reran the 30-order, 245-pair exact checker successfully; the universal
argument and PNT input are paper mathematics, with independent review pending.

**Reassessment:** increasing natural truncation order is now suspended for
this real-shadowing comparison. The next bounded inquiries change the input:
a specified dihedral rational pullback tests whether a radix-aligned rational
approximation preserves its claimed denominator advantage; a 30-minute source
pass seeks a pi-specific prefix coupling using the exponential relation; and
a 20-minute transform calculation tests why all sampled tail coefficients
are actually dyadic and whether resummation exposes a different usable identity.
These are discriminating questions, not promised proofs or stopping conditions.
V and M4 remain incomplete, and production Lean, audits and pins are unchanged.

**Dihedral outcome:** the substitutions produce the asserted rational/pi
coefficient ratios. Exact even-index valuations give primitive aligned
denominator `16^m*D_(8m)/4`, with an odd factor whose log is at least
4m+o(m). The primitive integer linear form therefore grows, despite the
ratio's geometric convergence. Modulo-eight grouping is exactly A-2C plus
the endpoint correction 4/(8m-1); its shifted pole prevents misuse of the
eight-pole uniqueness claim. The parent inspected the paper proof and reran
the exact composition/valuation checker successfully. This closes the specific
pullback test and directs continuation to the other changed inquiries.

The combined six-path independent review and focused clarification follow-up
are complete. No defect or blocking question was found. Its I1 verified the
prior zero-polynomial clarification; I2 made explicit that the rational finite
empirical transforms use actual BBP recurrence samples, and I3 removed the
completed dihedral test from the active handoff list. All are resolved. The
complete responses and exact diff hashes are retained in the continuation
review record. The 38 offline process tests, 77-file documentation check and
working/staged whitespace checks passed. This accepts only the diagnostic
checkpoint; distinct scratch inquiries continue and V remains unproved.

## 2026-11-26 — M4 continuation: transforms and rational periods

The arithmetic-cost checkpoint is committed locally as
`b102ab3dde2820203e1c064f43f38f459a885a32`. Post-commit inspection verified
its exact six documentation paths, empty index, unchanged production/pins/audits
and preserved unrelated work. No unneeded API, tooling or substantive
simplification was found. No push or PR occurred; research continued.

The [transform/period assessment](m4-transforms-and-periods.md) records two
changed tests. The tail's explicit transform proves exact dyadic coefficient
denominators, identifies all poles and residues, and separates contour loops
from the decaying solution. The avoiding model shares the coarse singularity
pattern, so those features alone cannot imply visitation. Pole subtraction
gives a different exact integral but no rational or modular consumer.

A precise Stoneham theorem genuinely applies to an explicit Wallis subsequence
in base16. Its full period is at least quadratic in n, while even the actual
prefix shared with pi/4 has length at most logarithmic in n. The same-denominator
numerator-one test shows that the source hypotheses alone do not locate a word
in that prefix. Parent primary-page inspection and both exact checkers passed;
universal claims remain paper mathematics and independent review is pending.

The next 20-minute arithmetic test retains the full numerator phase modulo
the controlled power of three and asks what its actual global shape contributes.
A separate fresh-context 30-minute pass changes representation to a modular or
theta construction, retaining arithmetic costs before proposing a visitation
consumer. These cycles continue the unchanged M4 objective; no V premise,
production proof or acceptance result has been added.

**Full-phase outcome:** the actual Wallis reduced numerator is exactly
`2^(4n+1-popcount(n)-popcount(n+1))`. Elementary inclusion–exclusion supplies
a small coprime replacement in every unit class modulo its full three-power
factor, for every s>=2, without PNT. Such replacements can have a zero prefix
through the possible transfer window. But the full phase together with the
global power-of-two constraint uniquely identifies the actual numerator;
the replacements cannot retain both. The exact shift of 2^h/q_n near position
n is retained, with no unsupported distribution conclusion. Parent inspection
and exact tests passed, including all unit residues through s=4. The structural
test is complete; independent review is pending and the fresh modular/theta
inquiry continues. No renamed early-hitting premise is counted as a proof step.

**Next arithmetic source test, bounded to 30 minutes:** the fresh representation
inquiry is deriving dyadic truncated Ramanujan series for 1/pi and exact
denominators after inversion to approximate pi/4. Inspect one primary
supercongruence for an actual family, retaining truncation length, normalization
and exceptional primes. Test whether its odd-prime valuation or phase gives
anything usable by the rational-period or short-window consumer. The endpoint
is an exact applicability check and smallest discriminating calculation, not
an inference from p-adic divisibility alone to visits. This is authorized
discovery while the preceding diagnostics await independent review.

**Reciprocal-series outcome:** two fixed Ramanujan identities give geometric
approximation and exact valuation v_2(A_n)=3*popcount(n). After inversion,
the reduced odd denominator is exponential; the actual shared-prefix ceiling
is linear and smaller than the elementary minimum full-period scale. At
n=2^s an exact denominator congruence controls the end of a seed repetend.
Its shifted location in the actual period is before a trailing zero block;
parent inspection explicitly retains possible leading padding and the missing
alignment/coverage arguments. Primary-page inspection and the exact checker
passed. This resolves that representation test without a V implication;
the distinct odd-prime supercongruence inquiry continues.

**Supercongruence outcome:** Long's proved theorem applies exactly at p>3,
n=(p-1)/2 and yields v_p(q_n)=1 plus a normalized unit congruence modulo p^3.
It does not give a p^4 denominator factor or Type A excess. A same-numerator,
comparable-height congruence-class construction approaches 1/3 with long
initial strings of fives; it explicitly loses the actual hypergeometric
recurrence and pi limit. Parent theorem-page inspection and exact checks passed.
The source's p=3 exception and p=5 squarefree-period example remain finite
diagnostics, not asymptotic claims. This test is complete and awaits review.

**Next changed test, bounded to 25 minutes:** use the actual extra central-
binomial summands to extend the half-truncation congruence to every prime
n<p<=2n+1. Test the simultaneous modulus and its compatibility with the
existing low-two-bit information. The proposed endpoint is an exact prime-
window statement and a comparison of its total modulus with the numerator
and shared-prefix scales. This uses more of the actual coefficient recurrence;
it must still distinguish constraints on extracted arithmetic from a theorem
about the real leading digits. The unchanged V objective continues throughout.

**Combined-prime outcome:** every prime n<p<=2n+1, p>3, has denominator
valuation one and the extended congruence modulo p^3; a prime endpoint retains
p^4. Combining these with the known exact low-bit datum still allows
same-numerator fractions with all-five prefixes through the entire possible
transfer ceiling. The ordinary PNT proves the needed modulus/height comparison
eventually at every anchor. The parent inspected and ran the exact checker,
including 5,903 prime-window pairs and 244 model prefixes. This closes the
extracted-congruence consumer, not the actual recurrence or real pi enclosure.

**Meta-plan recovery, bounded to 30 minutes:** several arithmetic tests now
reach the same missing real-position implication. A fresh-context agent is
attempting a positive intermediate lemma with a concrete visitation consumer,
retaining the exact dependence across anchors that the countertests discard.
The endpoint is a proved candidate or its first unsupported implication and
a genuinely changed next question; it is not a new label for V or a reason
to end the authorized research.

**Intermediate review:** the independent reviewer found one endpoint-convention
defect in the Stoneham source contract. The parent reproduced its q=81 example
and repaired the strict bound to use half-open intervals, preserving the
hexadecimal-cell application. The original report is preserved with a versioned
correction and erratum. Focused review of this repair and the combined-prime
addition is complete: D1 resolved, no further D/I/Q findings. M4 remains
incomplete; no production Lean or trust policy changed.

**Changed positive test, bounded to 25 minutes:** the recovery worker found an
exact positive Catalan-coefficient transform of the actual Ramanujan series.
The parent derived an arbitrary-order extension with integer super-Catalan
coefficients. Test its telescoping identity, primitive valuation and positive
tail enclosure, allowing the cancellation order to grow with the truncation.
The discriminating consumer compares the enlarged possible shared-prefix
window with the actual denominator/period scale. This differs from the earlier
BBP Stieltjes truncations and must be checked on its own; acceleration alone
is not visitation. The preceding four-path diagnostic checkpoint is committed
locally as `5b431a35e07427503e85f03c2a7ccdb33666863f`; post-commit scope and
protected-source checks passed, with no push or PR.

**Positive-transform outcome:** the exact Catalan block identity gives positive
integer coefficients and explicit BBP margin enclosures. Its arbitrary-order
extension preserves two exact integer recurrences and has primitive valuation
`s(N)+2s(N+r)`. The parent found the same family in Guillera's 2011 paper and
visually checked the normalization; no novelty is claimed. A uniform elementary
lower error bound proves that every possible common-prefix length is at most
half the denominator's base-16 logarithm, up to logarithmic terms, even with
growing order. The balanced diagonal attains that exponential ratio but matches
the existing M=12 benchmark. This closes acceleration alone as the proposed
complete-period transfer mechanism. Exact finite checkers passed; the new
[assessment](m4-catalan-transforms.md) passed independent review, with its sole
navigation improvement applied and no mathematical finding. V remains open.

**Next connection test, bounded to 25 minutes:** seek one precise primary-source
theorem about digit restrictions of G-function values or logarithms of algebraic
numbers. The consumer must constrain the actual pi orbit without relying on
complete rational periods, almost-everywhere assertions, or insufficient
complexity/irrationality bounds. A fresh-context worker has the failed bridges
and the exact target. The endpoint is a fully mapped theorem and discriminating
applicability check, or an explicit missing bridge with a changed next question.
This is targeted discovery within the ongoing milestone, not a claim that such
a theorem exists or that a bounded search can exclude all possible connections.

**Parallel strategy test, bounded to 20 minutes:** determine whether positive,
completely monotone rational forcing can match an arbitrary finite endpoint
Taylor jet of the actual BBP moment kernel while its weighted constant is
dyadic rational. Such a construction would delimit all finite-order tail
arguments at once, rather than test another coefficient order. The planned
test uses a positive polynomial cutoff preserving the chosen endpoint jet
and a rational integral adjustment; it must retain initialization and exhibit
actual eventual interval avoidance. This is a diagnostic of finite local
information, not a counterexample to the fixed BBP recurrence or a V proof.

**Source-connection outcome:** the best theorem was already assessed;
the new calculation proves that its published sufficient constants fail for
every pure BBP radix dilation and the tested joint dyadic Machin identity.
The existing cube-free separating word also satisfies a full fixed-multiplier
denominator bound. This sharpens two recorded gaps without supplying a new
visitation mechanism. Parent source-page inspection and the exact checker
passed; the universal argument awaits integration review.

**Finite-jet outcome:** for each K>=1 a separate rational positive completely
monotone forcing matches the actual tail through O(n^(-K-2)), preserves
g(0)=47/15 and y_0=0, yet has weighted value 51/16 and avoids (1/4,3/4).
The positive polynomial cutoff and two moment corrections were proved on
paper and checked exactly for K=1,...,8. Independent sketch review found no
defect. Irrationality and the exact four-pole function are explicitly lost;
the result does not refute a method using those additional inputs. Integration
review remains pending. The positive-transform checkpoint is committed locally
as `1bb8bffc41a6f00f0047eaeb55dc66f2ff821b4d`, with exact post-commit scope,
unchanged protected sources and no push or PR.

**Next distinct test, bounded to 30 minutes:** inspect the actual cleared
integer residual in a non-diagonal Pade construction for BBP or a pi
logarithmic identity. Attempt one way for a forbidden-word automaton to force
a larger divisor or absolute lower bound, while preserving the analytic
remainder and coefficient-height budget. The worker must retain dependence
between the actual auxiliary coefficients; prescribing arbitrary residues for
free is not an argument. The endpoint is a nontrivial proved gain and consumer,
or the first unsupported step with its concrete cost. No finite pi-word search
or renamed prefix-exclusion premise counts as a result.

**Combined review outcome:** the five-path finite-data checkpoint passed after
one integration repair: the actual kernel is P_A, whereas the older note's P
denotes a null-series polynomial. The focused correction restores the already
reviewed construction. All D/I/Q items are resolved. The source-threshold and
fixed-multiplier arguments were independently reconstructed with their exact
limits; no kernel theorem or M4 acceptance is implied. The next Pade test is
outside that reviewed mathematical scope and continues independently.

**Numerator-sensitive outcome:** an actual degree-two BBP Pade kernel permits
arbitrary residual residues modulo powers of two and gives a nonzero lower
bound 16^m/32 for every m-digit suffix omitting F. This is a positive arithmetic
gain with coupled coefficients. Its selected congruence also forces
abs(alpha)>=16^m-1, so the symmetric error estimate cannot exploit the gain.
The exact signed identity remains intact; coefficient clearing, evaluated
cancellation and primitive residual reduction are kept distinct.

The point-evaluation determinant is strictly positive by the actual BBP moment
kernel. It shows that every rational approximant can be encoded in this small
family; an explicit inverse and numerator-independent interpolation height cost
quantify why mere coefficient existence is insufficient. Exact interpolation
has zero residual and is expressly excluded as a source witness. Parent
inspection and the replayable exact checker passed, including 63 prescriptions
and 54,225 allowed-prefix residue cases. The new
[assessment](m4-pade-residues.md) passed independent review; no pi digits were
searched, production theorem added or V proved.

**Fresh recovery, bounded to 30 minutes:** the residual test sharpened the cost
but has not supplied an actual visit. A fresh-context worker has the exact
target and failed-route map and is attempting one positive intermediate lemma
using unused exact pi/BBP structure. It must name a concrete consumer, retain
all hypotheses and distinguish any arithmetic gain from a renamed density
assumption. This is a deliberate reset under the meta-plan, alongside review
of the completed residual test. The finite-data checkpoint is committed locally
as `1dba613b5b9ba39143ca419db59b3a198be3c5a3`, with post-commit scope and
protected-source checks passed. No Carbon, push or PR occurred.

**Pade review outcome:** no blocking defect or additional open question was
found. I1 requested explicit integer and positivity domains for the general
residual interface; these are now stated. The actual family already fixed B=1.
Both adversarial guides were applied, with the full response and exact scope
retained. The signed-remainder recovery remains separate ongoing research;
review of a diagnostic is not acceptance of M4.

**Signed-remainder recovery outcome:** the actual moment kernel gives an exact
signed formula with rational sign enclosures. Combining it with point evaluation
simplifies the derivative to a rational function and shows the safe slope cone
represents every rational in its explicit image interval. A new prime argument
bounds the product of coefficient height and the actual primitive evaluated
denominator; it does not substitute coefficient clearing for evaluation.
The original residue certificate also fails with any signed interval containing
the full omitted-digit tail hull. These facts and their precise exclusions are
in the [signed-evaluation assessment](m4-signed-evaluation.md). Parent exact
checkers passed; independent changed-file review completed with no D/I/Q items.
No V follows.

**Changed representation, bounded to 30 minutes:** investigate the full tower
of actual BBP congruences via B(x)=sum_(j>=0)16^j A(x-j) in Z_2. The question is
whether coherent interpolation, beyond freely prescribed residues, constrains
permanent real interval avoidance. The worker must prove the exact invariant,
retain the real-fractional-part bridge, and challenge it with an avoiding model.

**Parent discriminating follow-up, bounded to 20 minutes:** the worker has a
paper proof of B(-1)=0 and isometry, hence exact prefix valuations. Before
using them as a visitation mechanism, test whether analytic interpolation can
preserve those properties, irrationality and exponential rational-prefix height
while producing an avoiding real orbit. The proposed Newton-binomial model
drops the exact rational forcing function; its role is to isolate that remaining
input, not to refute the BBP target. This investigation continues while the
completed signed calculation is reviewed.

**2-adic outcome:** the actual reflected sum vanishes in Q_2, proved by an
explicit convergent formal log/arctangent identity. Thus B(n)=S_n exactly;
v_2(S_m-S_n)=v_2(m-n), v_2(S_n)=v_2(n+1), and every residue block is a
permutation modulo each power of two. The parent reconstructed the proof,
visually checked Cohen's supporting logarithm lemma and reran the exact checker.
The [assessment](m4-two-adic-reflection.md) retains the missing real bridge.

**Analytic countertest outcome:** a Newton-binomial interpolation preserves
the zero reflected anchor, analytic isometry, irrational weighted real sum,
initial forcing, leading decay and exponential rational-prefix heights, while
all recurrence values avoid (4/5,9/10). It loses the exact rational function,
polynomial height of individual forcing values, real complete monotonicity and
rationality at negative integers. The simpler rational/CM model preserves the
isometry but loses the zero anchor and irrationality. Both proofs and exact
checks are in the [model assessment](m4-two-adic-models.md); independent review
of the combined checkpoint is complete after one domain correction: the
binomial basis vanishes at nonnegative prior inputs, with -1 treated separately.
No V or new Lean theorem is claimed.

**Next cycle, bounded to 30 minutes:** work backward from e(h*S_n) or an omitted
hexadecimal cylinder. Derive an actual local/global character relation retaining
the odd denominators, and test whether the full rational four-pole structure
controls their contribution. The worker must identify a nontrivial consumer
estimate or precise missing bridge, distinguish the analytic countermodel, and
avoid repeating complete-period or free-numerator arguments. The new positive
invariant survives; its insufficiency alone calls for a changed question.

**Local/global character outcome:** an exact CRT identity separates the
2-adic permutation from an odd correction whose conductor survives dyadic
rescaling. At integer real frequency the 2-adic character is trivial. The
four-pole formula supplies explicit fresh-prime factors; their joint correlation
is still uncontrolled. A stronger stress test uses the actual negative branch:
complete local cycles and exponential fresh odd denominators coexist with real
values tending to zero. The [extended assessment](m4-two-adic-reflection.md#7-exact-real-characters-and-the-missing-odd-correction)
retains the distinction from the target's forward evolution and gives a precise
weighted comparison, without asserting its missing variation estimate.

**All-jets enhancement, bounded to 20 minutes, completed:** replacing the
analytic model's rounding target by the actual BBP tail preserves every
algebraic tail term at once, with exponentially small forcing error. Fixed-tie
rounding avoids an unjustified claim that xi-pi is irrational. A 7-adic witness
proves no rational function represents its forcing even eventually, and forces
exponential denominators on an infinite progression. This makes the lost
polynomial-height input precise. Parent inspection and both new exact checkers
passed; combined independent review completed with three wording clarifications
resolved: scaling of the rounding target, the height proof's extra ingredients,
and growth of the prime product rather than its count. No Lean theorem or V is claimed.

**Fresh recovery, bounded to 30 minutes:** after the character barrier, a
fresh-context worker receives the exact target and failed-route map. It is to
formulate materially different mechanisms using the global rational forcing
and forward iteration, then investigate one discriminating small claim. The
consumer should be no stronger than needed for an arbitrary cylinder visit
unless a stronger estimate has a concrete advantage. A forbidden-language
automaton must not be mistaken for a finite-state actual carry process. This
is a change of source of ideas under the meta-plan, not another permission gate.

**Joint forward outcome:** exact old-prime valuations survive polynomial
restriction to a short forward block, with original coefficient height and
leading-term cancellation accounted for. Hankel determinants supply nonzero
affine dependence and strict signs, but finite carry-language polynomial
equations are constant on that same forward line. The missing information is
the inequalities selecting the actual floors. The
[assessment](m4-forward-polynomials.md) records the scope; parent reconstruction
and the immutable exact checker passed. No V consumer or production Lean follows.

**Changed arithmetic test, bounded to 25 minutes:** after that obstruction,
test whether multiple original poles at a prime combine into a usable exact
state relation. The endpoint is an identity retaining incomplete blocks, a
proved survival bound or a concrete cancellation, and a specific consumer with
its normalization costs. This uses the actual rational four-pole forcing rather
than a freely chosen residue system.

**Prime-compression outcome:** the two sign states give eventual survival on
every fixed linear prime scale. Together with the support upper bound and
fixed-progression PNT, they prove log den(S_n)=6n+o(n) at paper level. The actual
cancellation n=9,p=19 prevents a false square-root-scale claim. Exact evaluated
divisibility q_L | alpha'*D_bc*V strengthens the primitive Pade height tradeoff
and rules out the specified convex-hull interval/modulus certificate, retaining
its degree and height restrictions. Parent reconstruction, source-page inspection
and 40,774 exact compression cases passed. The [assessment](m4-prime-compression.md)
and forward note passed combined independent review. No normality, V or new
kernel theorem is asserted.

**Next discriminating test, bounded to 25 minutes:** keep two signed residuals
and the same nonconvex omitted-digit tail, rather than independent tail intervals.
First classify their exact joint lattice after primitive normalization and ask
whether it provides information beyond one scalar enclosure. Start with one
explicit forbidden word as a test, retaining the full arbitrary-word V target.
Compare with a genuinely nonlinear residual only if the shared-tail calculation
identifies a concrete advantage. The worker must retain coefficient costs,
correlations and the first missing bridge; no finite pi digit search or carry
equation already shown constant counts as a new consumer.

**Arithmetic review outcome:** no defects or additional open questions were
found. I1 repaired the handoff's latest-continuation pointer; the reviewer
inspected its exact one-line delta and resolved it. Both guides, full source
reports/checkers and all hashes were inspected; successful executions remain
caller evidence. The full response and six-path scope are retained in the
review packet. These are reviewed paper diagnostics, not M4 acceptance.

**Shared-tail outcome:** an exact moment identity reduces the two remainders
to one correlated scalar. Under the stated height budget their primitive
denominators share an exponentially large gcd. Dropping the individual
congruences therefore creates false fractional integer parts; keeping a full
Cantor tail alone does not exclude these relaxed witnesses at fixed moment
order. The full lattice and higher-order enclosures remain outside that
obstruction. The [assessment](m4-shared-residuals.md) retains the exact limit.

**Positive triple extension within that bound:** partitioning the actual
denominator's whole prime powers and selecting congruences through 256*q_i
constructs three conditioned actual Pade vectors with primitive denominator
gcd one. Nearest-point selection in their safe evaluation interval costs only
a polynomial factor; total coefficient height is exp(2L+o(L)). Three is the
first possible number at the stated height budget. This removes the pair's
false grid, but a costed uniform exclusion from the actual forbidden-tail set
is still missing. Parent reconstruction and both exact checkers passed. The
source report's ambiguous "interior point" wording was corrected to an allowed
point inside the hull; the Cantor set itself has empty interior.

**Opposite-direction test, bounded to 15 minutes, completed:** test whether
the positive denominator exponent distinguishes the actual negative branch
already known to concentrate in the reals. The increasing-weight compression
has an exact zero state on two prime strips of combined weighted mass m/5.
It gives log den(X_m)=(29/5)m+o(m), with full dyadic cancellation retained.
The real-positive rational state m=20,p=13 still cancels modulo p, so fixed-scale
quantifiers remain essential. A finer mesh also lets the analytic avoiding
model match scalar exponent 6; it still loses exact rational forcing. Parent
reconstruction and the 40,557-case checker passed. This extension and the
shared-tail/triple note passed combined independent review with no D/I/Q items.

**Fresh source of ideas, bounded to 30 minutes:** the arithmetic now removes
a concrete lattice obstruction but still does not control real position.
A fresh-context worker has the exact target and compact failure map and is
testing an analytic sampling/interpolation bridge. It must distinguish this
from the already failed ordinary generating-function natural-boundary inference
and the missing second-base closure premise. The endpoint is a proved small
claim with an actual cylinder consumer or a newly identified precise obstruction,
not another denominator estimate. No change to V or authorization is requested.

**Shared-tail review outcome:** the independent reviewer reconstructed the
full triple construction and its restricted lattice consumer, pair limits,
negative exponent and mesh adjustment. No defects, improvements or additional
open questions were reported. Both guides, full reports/checkers and all hashes
were inspected; successful executions remain caller evidence. No V or new
Lean theorem follows. The ongoing analytic investigation is outside this scope.

**Analytic sampling outcome:** the actual complex interpolation has bounded
imaginary growth, but no floor or fractional-part interpolator can satisfy the
specified uniform bound C*exp(a*x+b*abs(y)) with b<pi. A contour continuation
argument and the inspected finite-alphabet theorem prove that obstruction.
It applies generically to bounded nonperiodic carries and supplies no
four-pole visitation estimate. The period-two model makes the threshold sharp
for the attempted hole-to-growth inference. This inheritance route is suspended.

The exact Newton transform changes 16^n to 16^n*15^k with a signed moment
tail; finite blocks are unimodular changes of the earlier forward data, with
no cylinder-transfer theorem. Splitting off a prime also leaves a complement
that follows the same expanding forced phase recurrence between pole entries.
Its exact entry value has not become slowly varying or independent. The
[extension](m4-generating-functions.md#analytic-sampling-finite-differences-and-the-complementary-phase)
retains all three limits. Parent paper reconstruction, source-page inspection
and the revised exact checker passed. The checker now uses integer square
roots; frozen earlier evidence is preserved with an erratum. Independent review
completed with no D/I/Q items; no new Lean proof or V is claimed.

**Entry-phase countertest, bounded to 15 minutes:** take a large prime N=p,
the actual q_N=p*Q, and alternative entries S_N+16^N*t/Q. Test whether their
actual initial floor, exact denominator, p-principal component and dyadic
residue modulo 16^N can all be retained while the exact forward forcing avoids
(4/5,9/10) for N steps. The proposed lattice interval has exponential length
because 6>2*log16, while an elementary sieve for its exact denominator costs
only exp(o(N)). The endpoint is a proof or a failed bound, preserving that the
changed entry is not the globally zero-initialized orbit. This tests the
specific input needed by a prime-block consumer rather than assuming one.

**Entry-phase outcome:** the construction works for every sufficiently large
prime N. An open-interval sieve preserves the actual initial denominator and
floor while a nonzero perturbation retains the entire p-principal sequence
and dyadic congruences modulo 16^(N+j) throughout N+1 states. Those states all
lie in (18/100,21/100). It changes the global zero initialization and need not
preserve future reduced denominators or infinite avoidance. This rules out
only a block guarantee based uniformly on the retained summaries. Parent
reconstruction and exact checks passed; the combined sampling/entry extension
passed independent review with no D/I/Q items. No assertion about an actual
missing pi word follows.

**Changed real-analytic connection, bounded to 25 minutes:** test a precise
Mellin/Poisson or Gamma-functional identity for a periodic interval detector
sampled at pi*16^n. The uncertainty is whether the pi scale supplies any
actual cancellation, or merely returns the same coupled phase (or a statement
about 1/pi). Keep contours, regularization, endpoint terms and uniformity
explicit. The worker must prove or refute one proposed gain with a cylinder
consumer, not present another transform identity alone as a visitation result.

**Mellin/Poisson outcome:** the frozen report supplies a smooth finite-mode
minorant with an exact one-block sufficient estimate, retaining the strict
interval margins and B3 transfer. The estimate remains unproved. Zeta reflection
crosses the explicit -Log z and z/2 residues; its boundary branches count
floor(pi*16^n) exactly. The original phase is still present. Gaussian inversion
has an unresolved sparse-selection step and a quantified growing dual length.
Parent reconstruction, official DLMF formula inspection and exact checker replay
passed. The [assessment](m4-transform-phases.md) preserves these paper limits.

**Conjugate state, bounded to 20 minutes, completed:** test whether the second
prime-compression state has a usable global real relation. Its coefficient sum
with A is four times the existing null kernel. Integration proves weighted
constant -pi and a positive null prefix U_n<1/(16n+18), with two explicit
asymptotic coefficients. The local transform swaps the two states for primes
3 modulo 4 and fixes their sum, retaining distinct endpoint terms. Thus their
real characters are asymptotically conjugate, not independent. Opposite entry
perturbations preserve the entire null-prefix sequence and both actual forcings,
but lose individual initialization. The
[extension](m4-prime-compression.md#the-alternate-state-is-a-reflected-real-phase)
and full exact checker were reconstructed and rerun by the parent. Its observed
finite valuation pattern is not a theorem. Both new extensions passed independent
review after restricting the compression coefficient domain, requiring a
positive minorant exponent and clarifying coincident circle endpoints.

**Extraction follow-up, bounded to 20 minutes:** quantify the finite Fourier
completion norm of the powers-of-four mask against a quadratic Gauss sum.
Retain aliases, even-modulus active frequencies, reduction after factoring the
start index, and the distinction between fixed and adaptive starts. The test
seeks a proved obstruction or a genuinely useful bound, not another invocation
of a full-period estimate. A finite irrationality measure alone must not be
claimed to control every adaptive block.

**Fresh meta-plan pass, bounded to 25 minutes:** the exact arithmetic and
analytic identities still leave the actual phase unestimated. A fresh context
received the failure map and is testing variable rational telescopers that
preserve both the BBP constant and zero initialization. For the chosen sign
D(n)=16*r(n)-r(n+1), the weighted sum is 16*r(0), and the prefix correction is
16^(n+1)*r(0)-r(n+1); r(0)=0 is essential. The proposed discriminating question
is whether variable order permits useful denominator cancellation with a
costed real cylinder margin. Fixed corrections or unrestricted interpolation
alone would repeat earlier failures. No successful cancellation is assumed.

**Extraction outcome:** absolute Gauss completion costs at least L for an
L-term powers-of-four mask at every odd squarefree effective modulus. The
quadratic-character duality proof includes aliases. The nonsquarefree loss,
q=27 counterexample, active even-frequency exceptions, exact replacement error
and modulus reduction remain explicit. A finite irrationality exponent rules
out the stated fixed-start long-block certificate, but not every adaptive
start. Retaining the Gauss chirp exactly returns the original sparse sum.
Parent reconstruction, exact checker replay and visual source inspection
passed. The [extension](m4-transform-phases.md#absolute-gauss-completion-cannot-help-at-odd-squarefree-moduli)
does not claim impossibility of every phase-sensitive estimate.

**Variable-correction outcome:** finite rational interpolation programs an
arbitrary rational orbit block while preserving pi, zero initialization,
simple negative poles in the original four shift orbits and any prescribed
finite asymptotic order. It changes the actual forcing and need not shadow
the original orbit. Even a uniform circular margin at most 1/34 forces the
same exponentially accurate initialized-phase approximation. Old-prime root
counting gives a degree/content occupation bound. The
[assessment](m4-null-gauges.md) retains all domains and missing real estimates.
Parent read/replayed both original exact checkers. The positive-degree
sharpness construction now has a separate degree-zero case.

**Uniform-survival extension, bounded to 10 minutes, completed:** apply the
existing fixed-H theorem uniformly on a proportional forward interval before
root counting. If the denominator degree is o(n), cancelling the first d+1
states into one rational orbit forces combined denominator content and seed
denominator exponent at least 6. For degree at most theta*n the exact cutoff
mass is ((8-theta)_+ +(4-theta)_+)/2. Limits are taken at fixed cutoff first.
The actual n=8,p=19 cancellation supplies a finite countercondition to an
all-index version. Parent reconstruction and the 537,253-comparison checker
passed. The revised root checker uses math.isqrt with unchanged counts;
the original is preserved, together with the explicit sharpness clarification.

**Antisymmetric state, bounded to 15 minutes, completed:** diagonalize the
two-state transform and test whether chi_4 signs yield a prime-average
consumer. Its exact kernel reduces to 8/((z-1)^2+1), with constant 2*pi.
The complete CRT expression retains the actual endpoint numerators, all
prime powers and local division by two. Quadratic Gauss data loses additive
numerator information. The same actual kernel run backward retains the
eigen-sign but has real prefix bounded by 5/(2m), so a directional hypothesis
cannot be dropped. Parent reconstruction and exact checker replay passed.
The [extension](m4-prime-compression.md#the-antisymmetric-sign-does-not-determine-the-real-crt-phase)
does not supply a forward character bound. All three extensions passed
combined independent review with no D/I/Q items. Full reports/checkers, source
pages and hashes were inspected; execution results remain caller evidence.

**Changed cofactor question, bounded to 20 minutes:** lift p*S_n modulo p^2
and retain the regular terms killed by principal-part reduction. Test whether
the actual null/arctangent kernels collapse complete blocks to short Fermat
quotient or finite-logarithm expressions, or retain a full-length endpoint
sum. This is a closure test before any density inference. Even a successful
single-prime lift would leave the entry-sieve and coupled real-phase gap;
finite extra p-adic precision is not presumed to imply V.

**Prime-square outcome:** complete regular blocks really do close. The root
filter reduces them to two finite-log pair evaluations at (1+/-i)/2 and
+/-1/sqrt(2), giving a Fermat quotient of 2. The pole-power correction cancels
the complete regular contribution, yielding an initialized congruence modulo
p^2 and a short complete-endpoint supercongruence. Parent independently
derived the pair evaluations and cancellation, then reconstructed the full
report and replayed both exact checkers. The
[assessment](m4-prime-square-lift.md) retains all four states and p-unit domains.

The endpoint term remains an incomplete finite logarithm; before the first
pole it is exactly the initialized prefix at the remainder index. At p=17,
two endpoints with the same coarse pole/block data give different values.
The parent's exact p=11 test also shows that the same complete-block formula
fails modulo p^3 for A and R; the worker independently reproduced it. No
higher-order claim about D follows. A separate clarification states the
partial root-filter normalization explicitly; complete-block geometric
prefactors are not carried into partial windows. All frozen originals remain.

This is positive arithmetic closure with an unproved real consumer. The
entry sieve can retain any fixed number of additional digits at one prime
at only polynomial cost, so the initialized joint phase still needs a new
estimate. Independent changed-file review found no substantive defect or
blocking question. Its sole improvement made primality explicit at the opening
definition; the fix passed focused follow-up. This is not kernel verification.

**Changed source connection, bounded to 25 minutes:** a fresh context is
testing pi as the first positive zero of the rational-coefficient E-function
sin z. Under missing-word avoidance, dyadic approximation numerators lie in
a proper finite-type language. The test asks whether quantitative E-function
values or simultaneous auxiliary expressions exploit that restriction with
a better cost than the previously rejected generic polynomial/G-function
bounds. It must retain shared arguments, numerator sets, degree/height/error
and source hypotheses; irrationality or transcendence alone is not a bridge.
No finite digit search, generic complexity assumption or successful estimate
is presumed. The parent continues integration and review in parallel.

**Sine-zero outcome:** the actual product over permitted prefixes is within
exp(O(M)) of the old node polynomial at pi. Exact primitive-content removal
leaves log-height M*log q+O(M). Roy's fully explicit theorem applies to the
moving argument i/q, but its degree/height cost is far larger than the
avoidance gain. Fixed-rational E-function value bounds do not cover pi as
a transcendental argument of a zero. Parent source-page inspection, exact
checker replay and manifest verification passed. The
[assessment](m4-language-auxiliaries.md) retains source hypotheses and costs.

**Changed investigations, each bounded to 25 minutes:** one fresh context
tested recursive language auxiliaries that avoid the product cost; another
tested coupled congruences across indices while retaining actual low anchors.
The first derived both tensor and maximal-moment signed sums: substantial
cancellation occurs without using pi's membership. A positive resolvent does
detect membership but has exactly one uncancelled double pole per allowed
prefix. Cyclotomic deduplication still forces degree at least M*sqrt(3Q) in
the stated root-detector class. The parent reconstructed these arguments,
inspected the primary theorem pages and replayed the checker with a matching
receipt, preserving all frozen originals.

The arithmetic investigation produced a positive
[two-anchor reconstruction](m4-prime-square-lift.md#two-anchor-reconstruction-from-many-prime-endpoints).
The parent proposed increasing the endpoint range to remove the floor and
dyadic assumptions; the worker simplified this to primes N<p<=6N and just
the zeroth A/Ahat anchors. Its exact difference lattice has spacing PG/L_N,
with logarithm 3N+o(N), exceeding the natural real height scale. The actual
prefix is therefore uniquely characterized eventually. The parent read the
full report/checker, reconstructed the lcm and valuation/PNT argument, and
replayed an unchanged checker copy: byte-identical receipt, 10,626 A lifts,
53,130 lattice checks, 9,440 coherent-pair identities and 1,405 D lifts.
An actual null-state analogue reconstructs a sequence tending to zero, so
uniqueness alone does not supply V. Independent changed-file review of all six
paths found no D/I/Q items. The reviewer inspected the full reports/checkers,
source theorem images, manifests and replay differences, reconstructing the
arguments independently; executions remain caller evidence. No Lean certificate
or visitation estimate follows from this review.

The prior prime-square checkpoint is local commit `ccb24d0`, with five-path
scope, empty index, unchanged protected sources and necessity inspection
verified. It has no new Lean code and no remote publication. Current paper
integration does not change V/Hpi/T/M4 status.

**Changed consumer test, bounded to 20 minutes:** derive the explicit CRT
class for L_N*S_N from the two-anchor conditions, retaining the full future
forcing sums. Test a forbidden-word count or the finite Fourier minorant
against its actual canonical representative and natural-height interval.
The endpoint is a valid estimate or a precise cost/quantifier obstruction;
neither a random-residue assumption nor averaging over different starting
values is allowed. The null state is a required discriminator. This work
continues while the parent obtains independent integration review.

**CRT consumer outcome:** the [exact formula](m4-crt-phase.md) preserves the
future forcing, canonical CRT carry and residual denominator D with
log D=2N+o(N). It expresses the actual orbit sum through a finite Fourier
correlation. The height interval occupies only exp(-(3-log16)N+o(N)) of
the modulus, so an independent-uniform-residue approximation already fails
at frequency zero. Taking absolute values term by term costs at least J.
Even after combining the J terms, an explicit alternative grid seed gives
a certificate at least (1-o(1))J for J<=(2/log16-eta)N, fixed eta>0.
This bounds the certificate, not the actual initialized sum. Longer windows
and signed estimates remain open. Parent full-report reconstruction and
unchanged checker replay passed with an identical receipt; finite synthetic
shadow checks are not measurements of pi's phases.

**Changed arithmetic question, bounded to 20 minutes:** the parent derived
a divided-binomial identity that may remove the square restriction even when
the two raw terms have p-power poles. The worker independently reconstructed
it and established the [unrestricted difference](m4-prime-square-lift.md#unrestricted-differences-and-multiplicative-indices)
for every k>=1 and p>=7. Complete regular terms cancel the pole correction
after subtraction. The integral restatement scales both terms and modulus;
it does not silently treat nonintegral terms as residues. Twisted normalized
prime-power prefixes are Cauchy in Z_p for p>=11, with the p=7 distinction
retained. The full mixed-prime four-corner relation has valuation at least
two at both primes; dropping its middle terms fails in an exact p=11,q=13
example. The null state has all these properties while tending to zero in
the real absolute value, so no real visitation inference follows.

The parent read the full unrestricted report/checker, reconstructed its
arguments and replayed an unchanged copy in a separate directory. It exited
0 with a byte-identical receipt: 3,072 raw and 3,072 scaled lifts, 2,817
nonintegral raw pairs, 200 mixed differences, 60 tower steps and 468 longer
precision diagnostics, with 140 exact/modular overlap checks. All frozen
hashes remained unchanged. Finite tests suggest additional powers of k in
the valuation; these remain explicitly unproved. Separate adversarial review
of the six-path integration completed with no D/I/Q items. The reviewer
independently reconstructed both arguments, inspected both full reports and
checker sources, and verified all scoped hashes and replay equivalence.
Executions remain caller evidence. No Lean declaration is introduced.

The initialized-reconstruction/language checkpoint is local commit `2130035`;
its exact six paths, empty index and protected-source preservation were verified.
No push or PR occurred. The current two-report integration is against that
baseline and does not alter V/Hpi/T/M4 status.

**Next investigations, each bounded to 20 minutes:** the arithmetic worker
tests a general proof or counterexample for the stronger k-dependent
precision, including nontrivial unit cofactors. A separate consumer worker
tests signed mixed-index differences against word restrictions while retaining
all intermediate states, denominator growth and the actual null-state
comparison. A successful p-adic refinement is not assumed to supply the real
consumer. The parent continues independent reconstruction and review; these
cycle bounds are reassessment points, not an end to authorized M4 research.

## 2026-11-27 UTC — boundary precision and positive certificates

The preceding CRT/unrestricted-lift checkpoint is local commit `8a50efa`.
Its exact six-path scope, empty index and unchanged protected/unrelated files
were verified; no push or PR occurred. The following work keeps V/M4 open.

**Arithmetic outcome:** [canonical interpolation](m4-prime-defect-boundary.md)
first reduced the stronger all-k valuations to two exact boundary zeros.
The analytic forcing alone did not establish them: an essential homogeneous
term retained the actual initialization. A changed 20-minute cycle identified
the boundaries through Newton generating functions and normalized Coleman
primitives. The constant comparison uses the ordinary-disc identity principle;
the derivative comparison derives single-annulus uniqueness from Besser's
finite horizontal-kernel construction and natural fiber-functor transport.
The sourced de Jeu reflection identity then gives the required derivative
zero. This proves the stronger precision at paper level, including arbitrary
unit cofactors and the explicit p=7 integrality limitation. The parent
reconstructed the argument, inspected source pages, and replayed the exact
checks. Independent central-argument review found no D/I/Q items. Production
integration and kernel checking are distinct; no Lean result was added.

**Mixed-consumer outcome:** the [complete-corner calculation](m4-crt-phase.md#full-mixed-differences-retain-the-largest-denominator)
proves an exact dyadic denominator for adjacent period-cancelling differences.
Their real smallness is insufficient relative to the available prime-square
lattice, even after reduction. Separate word-cell relaxation likewise leaves
scalar lattice points and drops the coupling. The parent reconstructed the
paper proof and replayed the checker with an identical receipt. This limits
the specified constructions, not every use of the stronger precision.

**Direct avoidance cycles, each bounded to 20 minutes:** a determinant
certificate made the missing numerator estimate explicit. A rational rotation
improved its threshold, and elementary order filtering extended actual
denominator survival to m=o(sqrt N). Prime-length blocks retain an uncontrolled
floor-dependent collision sum. Testing an equidistributed model then exposed
a geometric limitation for narrow gaps, motivating a circle kernel instead.
The [circle-product calculation](m4-positive-certificates.md) proves a fully
finite avoidance bound with explicit smoothing and diagonal errors. Uniform
grids pass, but a weakly uniform configuration with one very close pair fails,
even within a BBP-sized scalar denominator cap. This additional anti-clustering
requirement makes the product no demonstrated improvement over the earlier
finite-frequency consumer. Actual denominator costs double; the actual A
numerator estimate remains absent. Parent unchanged-copy replays for all three
packets exited 0 with identical receipts and preserved frozen originals.
Finite synthetic checks are not evidence of pi's distribution.

**Next changed questions, 20 minutes each before reassessment:** test the new
prime-power precision on actual canonical gaps at structured indices, retaining
all floors; independently test a bounded Bernoulli circle energy, which removes
the exceptional-pair instability and lowers the denominator exponent. The
endpoint is an actual new estimate or a precise reason it returns to the
missing signed information. The parent is integrating the completed work for
required changed-file review while these investigations continue. No cycle
limit, partial proof, review or commit is treated as ending the authorized M4
effort. B4 still needs arbitrarily late visits and P3 still needs interval visits.

The complete seven-path integration subsequently passed independent review
with no D/I/Q items. The reviewer reconstructed the boundary comparison,
mixed-consumer costs and both positive-certificate arguments, verified every
scoped hash, and inspected the full new reports/checkers and receipts. All
executions remain caller evidence. Documentation (93 tracked Markdown files)
and working/staged whitespace checks exited 0. The exact review packet and
limitations are retained in the [review record](agy-reports/m4-continuation-review.md).
Newer precision-consumer and Bernoulli-consumer work is outside that review.

**Continuation after local commit `dd44760`:**
the seven-path boundary/product checkpoint was committed and inspected with
an empty index, unchanged protected/unrelated files and no remote publication.
Research continues. The following immutable scratch packets supplied the next
integration:

- `/tmp/pi-m4-precision-consumer-20261127/`: normalized divided differences,
  a balanced four-edge valuation, exact single-prime coefficient cost, and
  actual prime-power canonical-gap valuations. The latter put the tested
  prime entirely in the circle-product denominator; the null state retains
  the same pattern while clustering. Parent full report/checker reconstruction
  and replay passed; receipts differ only in UTC timestamp.
- `/tmp/pi-m4-bernoulli-consumer-20261127/`: the nonsingular energy has sharp
  avoidance gap `(b-a)^3/6` and an exact sorted-numerator formula. Its actual
  quadratic pole survives on windows `m=o(N/log N)` without an order
  hypothesis. Transfer, complete-seed reciprocity and a localized tent test
  retain the missing ranks/carries. Parent reconstruction, primary-source-page
  inspection and unchanged-copy replay passed with an identical receipt.
- `/tmp/pi-m4-short-sums-20261127/`: a parent source-contract/critic pass
  found concrete failures in direct applications of Bourgain's almost-subgroup
  bound and the Fouvry–Kowalski–Michel multiplicative sliding-sum bound.
  Full-modulus nonconcentration already fails by cardinality for the tested
  short segments; freezing the actual forcing by raw small-error control
  allows only logarithmic windows. Single-prime or complete-orbit replacement
  loses the actual coupled phase. Primary PDFs and inspected pages are retained.

The repeated return to actual canonical selection triggered a meta-plan reset.
The fresh-context Archimedes investigation retained the isolated algebraic
branch and good derivative conditioning, but its degree/amplification cost
still defeated bare integral separation. The source's full Galois average
does not select that coherent branch. The shared-multiplier investigation
escaped the single-prime coefficient-height barrier, but proved a pole on
the actual infinite subsequence k=13^r for both A and D. Further odd linear
congruences alone leave the dyadic carry image unchanged. More stencil
refinement is suspended unless it identifies a real consumer. These frozen
packets are `/tmp/pi-m4-fresh-phase-20261127/` and
`/tmp/pi-m4-balanced-multiprime-20261127/` (authoritative manifest v2).
Parent reconstruction, source-page inspection and unchanged-copy replays
passed, preserving originals; the multiprime receipt differs only in UTC.

**Next changed questions, 20 minutes each:** exploit the actual coefficient's
positive moment density in an avoidance-dependent signed inequality, testing
nearby rational-period forcing before crediting positivity; independently test
whether the nonzero real period's height contribution can give the missing
Bernoulli numerator lower bound. The latter must distinguish full Galois
averages and ordinary height from the actual circle state, and challenge any
candidate on D and rational-period models. The endpoint is a new estimate or
an exact scaling/countermodel failure, followed by another changed inquiry.
No numerical pi/actual fractional-state search is proposed. The completed
five packets were integrated into four existing mathematical notes plus the
existing plan, log, handoff and review record. Separate changed-file review
is complete with no D/I/Q items; it reconstructed the arguments and verified
all scoped hashes. A requested supplemental source-definition inspection
confirmed the contract without a correction. Documentation and whitespace
checks passed. None supplies V, and no new Lean result is claimed. The
positive-kernel and height investigations remain outside that reviewed scope.

**Continuation after local commit `c9f4fb7`:**
the eight-path consumer checkpoint was committed and inspected with an empty
index and unchanged protected/unrelated files; no remote publication occurred.
The completed positive-kernel packet is
`/tmp/pi-m4-positive-kernel-20261127/`. Its exact integer-filter norm prevents
the tested positivity certificate from reaching arbitrary small holes. An
eight-pole family preserves all moment/Hankel signs with uniform relative
bounds, but has rational periods and eventually avoiding orbits; its fixed
members lose A's denominator rate. The completed height packet is
`/tmp/pi-m4-adelic-height-20261127/`: actual D has rate 8, A has rate 6, and
canonical reduction removes A's extra raw-height contribution. A precise
elliptic Bernoulli connection retains an essential selected-place weight,
with a torsion countertest. Parent full reconstruction, source-page inspection
and unchanged-copy replays passed; positive-kernel receipt differs only in UTC,
height receipt is identical. The positive replay harness first expected a
file instead of stdout JSON; corrected capture and one repeat retained exit 0.
Originals are preserved. These are paper results, not V or Lean proofs.

**Changed questions, each bounded to 20 minutes before reassessment:** classify
whether a single rational-period forcing in the fixed finite simple eighth-grid
pole family can have forward denominator rate 6, using the already proved
eight-pole logarithmic kernel rather than repeating its derivation; separately,
test whether full multi-index BBP forcing yields the simultaneous support
hypotheses of a precise missing-digit/fractal Fourier theorem. A singleton CRT
class has flat Fourier modulus, so naive sparse-support uncertainty is already
excluded. Any surviving proposal must retain the actual carry and selected
class. Endpoint outcomes are a new estimate or a precise discriminating failure,
followed by a changed inquiry. More generic positivity or unweighted Galois
averaging is suspended. The classification cycle completed in
`/tmp/pi-m4-rational-period-classification-20261127/`: every rational-period
member of the specified fixed pole family is lambda*D plus a rational
coboundary, with denominator rate 0 or 8. The older positive thirteen-pole
model is exactly the rate-8 alternative. Parent reconstruction and unchanged-copy
replay passed, differing only in UTC and preserving originals. Committed input
copies separate the pre-existing Baker/kernel and F model from concurrent draft
integration. This answers the scoped countermodel question but supplies no
missing-word implication. Further same-family classification is suspended;
off-grid classification was not launched without a real consumer. The parent
integrated the three completed packets while the distinct fractal Fourier
investigation continued. Independent changed-file review completed with no
D/I/Q items, reconstructing the arguments and checking every scoped hash.
Requested supplemental source pages confirmed discrepancy nonnegativity and
the Tate retraction without a correction. Documentation and whitespace checks
passed. The newer fractal and word-carry work remains outside that review;
M4 remains open.

**Reviewed continuation after local commit `16f8735`:**
the eight-path positivity/height/classification checkpoint passed its separate
review, exact staged checks and post-commit necessity/preservation inspection.
Only task-owned documentation was committed; no remote publication occurred.
The frozen `/tmp/pi-m4-fractal-phase-20261127/` packet proves that exact forced
hole propagation remains a partial permutation even with transition phases;
its operator norm is 1 whenever any entry survives. A genuine two-coordinate
classical Cantor lift still supplies no position/Fourier-localized wavefunction.
The parent reconstructed the complete report/checker/critic, visually inspected
the primary theorem/matrix pages and replayed an unchanged copy: exit 0,
identical receipt and originals preserved. This connection is suspended at the
missing amplitude/frequency constraint, not treated as a visitation result.

The next 20-minute cycle worked directly on word-dependent carry constraints
for the exact rational forcing. Its initial uniform-polynomial test exposed a
denominator/window cost. A parent-proposed strengthening constructs an entire
translated two-symbol Cantor set inside every relaxed avoidance entry set;
the worker reconstructed a uniform logarithmic-potential bound that defeats
this certificate for all degrees and windows. The construction keeps actual
future forcing and can keep an admissible past-language state, but relaxes the
exact initialized phase. A discrete denominator-grid restriction is outside
the conclusion and must not be silently discarded. The frozen packet is
`/tmp/pi-m4-word-carry-20261127/`. The parent read its complete report/checker,
input contract and separate criticism and replayed an unchanged copy: exit 0,
receipt differing only in UTC, originals preserved. No actual A phase was
evaluated. Separate integration review found two narrow definition/domain
defects and one coefficient-clearing improvement. All three were repaired and
accepted by focused review; the main operator and Cantor conclusions are
unchanged. Full captures and dispositions are in the continuation review
record. No Lean theorem or V acceptance follows from this paper checkpoint.

**Next changed question, 20 minutes before reassessment:** test rational affine
invariance of late base-16 orbit density and its exact transfer to arbitrary
rational entries under the same future A-forcing. If valid, this could broaden
the consumer while preserving the ultimate V contract. Finite rational-grid
averages can look uniform even for an irrational nowhere-dense orbit, so the
test must retain the distinction between one globally visiting rational entry
and changing entries for finite targets/windows. The active scratch path is
`/tmp/pi-m4-rational-entry-20261127/`. Further support-only or uniform real-entry
polynomial refinement is suspended. This checkpoint does not stop M4 research.

**Next continuation, after local commit `c9a9c46`:** the six-path propagation
and word-carry checkpoint passed review, focused corrections, documentation
and working/staged whitespace checks. Exact post-commit scope, empty index,
17 protected and 11 unrelated file hashes were verified. Nothing was pushed.
The rational-entry worker then delivered its immutable packet. The parent
read the full argument, input contract, critic and checker, reconstructed the
finite-cover and omega-limit proofs, and replayed an unchanged copy: exit 0,
5,369 checks, identical receipt, original hashes preserved. It establishes a
paper equivalence with V for any fixed rational entry, and for a fixed finite
family with universally visiting union. Independent integration review completed
with no defects, requested improvements or additional evidence gaps. Full scope,
capture and evidence limits are retained in the continuation review record;
there is no new Lean theorem or proof of the consumer premise.

Growing-grid averaging is suspended: even one rational seed per target with
infinitely many visits exists for every base phase, including an explicit
irrational nondense model. The quantifier failure is therefore stronger than
merely switching seeds at each finite horizon. **Two distinct 20-minute
reassessment questions** now test whether the new freedom is usable: a fixed
rational entry's compatibility with the prime-square/stronger defect identities,
and the quantitative missing-hole cost of rational translation versus analytic
variation of the exact tail across entry times. Scratch paths are
`/tmp/pi-m4-entry-precision-20261127/` and
`/tmp/pi-m4-entry-entropy-20261127/`. Neither cycle assumes a new visitation
estimate or treats a finite changing family as the fixed-family consumer.

**After local commit `358c940`:** the five-path rational-entry equivalence
checkpoint passed independent review with no findings, documentation and
working/staged whitespace checks, exact scope and post-commit necessity and
preservation inspection. No publication occurred. Both follow-up packets are
now complete and parent-reconstructed. Independent integration review found one
production quantifier defect: unbounded k does not imply unbounded v_p(k).
The repaired condition requires all sufficiently large admissible k; focused
review accepted it. No additional findings remain. The continuation review
record retains the full cycle and evidence limits.

`/tmp/pi-m4-entry-precision-20261127/` classifies the exact rational shift of
the prime defect. Its main limitation is deliberately about raw representatives:
integer shifts already preserve every canonical value while destroying raw
precision. Finite precision can be restored by dyadic gauges; a nonzero repair
with h<=N and normalized height B requires M<=B*q*16^N. This closes one
specific height-budget question, not the canonical carry problem. Parent
inspection corrected a signed-floor linearity sentence and clarified normalized
entry bounds in immutable v2; the parent-proposed budget corollary was worker
reconstructed in v3. The original checker replay passed 1,507 checks, exit 0,
identical receipt, all originals preserved; no code changed for those supplements.

`/tmp/pi-m4-entry-entropy-20261127/` gives exact rational-offset count
L_N=ord_(q_N)(16), log L_N<=2N+o(N), an explicit transported-hole guarantee,
dimension invariance, and differentiated tail bounds. It proves variable-N
diagonal visits but separates them from the fixed-family consumer with a
positive rational coboundary. The particular hole guarantee is below the
sampling mesh and finite-time tail error; its changing address is uncontrolled.
The parent corrected the rational-entry quantifier and the checker's floating
square-root endpoint in immutable v2. Unchanged-copy v2 replay passed 3,791
checks, exit 0, UTC-only receipt difference, originals preserved. No actual
initialized A fractional state or pi digit was searched.

**Meta-plan reset, 20 minutes before reassessment:** both cycles again require
an actual phase estimate. A fresh-context worker now tests positive Gaussian
quadrature and an exact-prefix consumer in
`/tmp/pi-m4-fresh-mechanism-reset-20261127/`. A visit inside a model's segment
of exact A agreement would transfer directly, unlike a target-dependent change
of rational entry. Whether the spectral model provides an independent estimate
within that segment is the discriminating question. The finite-family and
post-prefix limits must remain explicit. This is new discovery within M4,
not authorization to install tools or formalize a missing premise.

**After local commit `ae15209`:** the six-path entry-cost checkpoint passed
independent review, D1's focused quantifier repair, documentation and staged
checks, exact post-commit scope/necessity and preservation inspection. No push
or PR occurred. The fresh quadrature packet is complete. An order-m positive
Gaussian model has rational moments, exact agreement through 2m-1 and a
rational full period. Its comparison remains exponentially small through
floor(11m/4), but no early-window visit estimate was found. Fixed-model
nondensity does not refute the valid growing-order consumer. The parent read
and reconstructed the complete packet, inspected Allen et al.'s rendered
Theorem 1 pages 65–66, and replayed 444 exact checks: exit 0, identical JSON,
originals preserved. This resolves the worker's source-image evidence limit.

A subsequent 20-minute countertest in
`/tmp/pi-m4-analytic-moment-model-20261127/` reconstructed a parent-proposed
analytic relative perturbation of the actual positive measure. Orthogonality
makes each modified moment a finite rational sum while rational greedy choices
encode any period in a small interval. It yields an irrational nondense period,
any prescribed exact prefix, all positive moment comparisons, and the same
15/64 and 1/64 asymptotic constants. Finite rational polynomial perturbations
still have period a+b*pi; the infinite construction loses rational-function
forcing and denominator bounds. The parent read and reconstructed the full
argument/critic/checker, then replayed 150 checks: exit 0, identical JSON,
originals preserved. Infinite coefficient choices are paper mathematics.
Independent integration review of both packets is complete with no D/I/Q
findings. The reviewer verified the exact five-path diff and 34 evidence
hashes, reconstructed both arguments and inspected the primary theorem images.
The [continuation review](agy-reports/m4-continuation-review.md#gaussian-prefixes-and-irrational-analytic-moment-models--2026-11-27-utc)
owns the full-response receipt and evidence limits. No V or Lean result follows.

**Next changed question, 20 minutes before reassessment:** test the uncontrolled
height explicitly in `/tmp/pi-m4-controlled-moment-model-20261127/`. A standard
Jacobi basis with integer polynomial coefficients may permit rational grids
whose common denominator gives upper exponent 6+eta, for each eta>0. Required
checks include nonvanishing period coefficients, a fixed analytic neighborhood,
greedy selection on discrete grids, natural odd-lcm inclusion and all changed
scope limits. An upper bound near 6 is not exact rate 6, nor the strong prime
defect information. This inquiry tests a missing hypothesis of the countermodel;
it does not assume an early-window visit or stop M4 research.

**Controlled-height outcome and changed question — 2026-11-27 UTC:** the
frozen Jacobi packet establishes the claimed upper ceiling and a lower
liminf bound 4, leaving exact rate 6 and strong prime defects absent. Parent
reconstruction and official DLMF hypothesis inspection passed; unchanged-copy
replay passed 42,823 finite checks, exit 0, identical JSON and preserved
originals. This remains paper mathematics pending independent integration
review. The previous Gaussian/analytic checkpoint is local commit `9a4b896`;
its exact five-path scope, empty index and preservation/necessity checks passed.

**Two distinct 20-minute tests before reassessment:**
`/tmp/pi-m4-exact-envelope-model-20261127/` tests direct moment grids against
the natural odd clearing denominator, using triangular orthogonality rather
than bounding coefficient denominators. The endpoint is a proof or obstruction
to exact eventual denominator equality while retaining an analytic positive
model with a nondense irrational period. Separately,
`/tmp/pi-m4-congruence-moment-model-20261127/` tests whether stagewise CRT
can retain the reviewed strong prime defects for A/H while fixing D, using
their common clearing envelope. Its endpoint is exact compatibility and
height/noncancellation bounds, with analytic existence supplied only if the
first worker proves the required grid estimates. These are unproved parent
proposals; neither assumes that a finite check realizes an infinite model.
Success would isolate the exact rational-function forcing more sharply;
failure could identify a genuinely restrictive arithmetic condition. M4
research continues with its unchanged unconditional target.

**Additional parent test, 20 minutes before reassessment:** the CRT worker
has identified a scope distinction: its construction concerns the displayed
pointwise prime-defect laws, not the common analytic interpolants or all
normalized divided differences. The parent will derive the necessary Newton
difference congruences from the already reviewed Taylor bounds and compare
their combined modulus at indices n+1 having many prime factors against the
moment-grid freedom. The endpoint is an explicit cost inequality or its
failure, not a claim that excess modulus disproves existence. This tests
whether the stronger analytic family escapes the inexpensive pointwise CRT
construction; no real visitation consequence is assumed.

**Outcomes of these tests — 2026-11-27 UTC:** direct moment-grid selection
succeeds, with eventual reduced denominator exactly L_A,n, while retaining
an irrational nondense period and the previous analytic properties. The
separate arithmetic packet proves a triangular CRT and two-residue sieve on
the common A/H envelope. Parent reconstruction of the universal-history
interface supplies the combined model with the specified pointwise laws,
unchanged D and denominator rate 6 for both companions. Full Taylor/Newton,
normalized divided differences and original incomplete-block compression are
explicitly excluded. Unchanged-copy replays passed 28,412 analytic and 10,757
arithmetic checks, exit 0; receipts are identical except the latter's UTC,
and frozen originals are preserved. These are finite diagnostics, not an
instantiation of the infinite model. Two reads initially used the wrong
contract/critic filename; corrected reads completed, with no mutation or
mathematical failure.

The parent cost packet `/tmp/pi-m4-analytic-congruence-cost-20261127/`
derives necessary Newton precision b_p(k)+v_p(k!), between k-floor(log_p k)
and k+1. The simultaneous modulus has log M_n/n tending to infinity along
primorial n+1, exceeding the uniform exponential moment intervals. This
invalidates that universal counting guarantee, not existence of aligned or
correlated choices. It supplies no canonical numerator estimate. Two exact
checker runs passed 24,118 finite checks, exit 0, identical receipts. Parent
self-criticism and worker agreement are not independent review. The subsequent
combined independent review is complete with no D/I/Q findings; it verified
the exact six-path diff and 57 evidence hashes and reconstructed the critical
analytic/arithmetic interfaces. The continuation review record owns its full
response and evidence limits. No V or Lean theorem follows.

**Fresh-context recovery, 20 minutes before reassessment:**
`/tmp/pi-m4-analytic-family-consumer-20261127/` seeks an actual V consumer
from the full analytic family and finite rational forcing, or a precise
neighboring-theorem connection with its first missing bridge. The worker must
check the unchanged D model, actual earlier-prefix dependence and integer
floors, and distinguish identifying A from proving a real visit. This changes
the source of ideas after the comparison-model sequence. No broad literature
campaign, source-free independence claim, digit enumeration or premature
formalization is authorized by this inquiry. Research continues.

**Arithmetic checkpoint and fresh-context outcome — 2026-11-27 UTC:** local
commit `868a092c7797065f90b5a73d5d0222d69d0f7a88` contains the reviewed six-path
comparison-model/analytic-cost assessment. Exact scope, empty index, preserved
protected/unrelated files and post-commit necessity were verified. No push or
PR occurred. The fresh consumer packet gives a paper classification instead
of a visit: continuous initialized p=17 defect selects span_Q{A,D} in the
fixed unshifted eight-pole space; the BBP asymptotic normalization selects A.
It proves no reconstruction of a distinct vector from an avoiding actual
carry sequence. More same-family classification is suspended without that
independent consumer.

The worker and parent inspected Brumer's original Theorem 1 on the publisher's
p.121 image, including its definitions and hypotheses; the full proof was
not accessed. Parent reconstruction covered the p-adic logarithm kernel,
generic constant-boundary extension, initialization and asymptotic restrictions.
Unchanged-copy replay passed 825 exact field/rank/pole checks, exit 0,
identical receipt and preserved originals. Brumer and Coleman arguments are
paper inputs, not certified by those checks. The production clarification
retains the earlier fact that integer seed changes preserve canonical orbit
values even while destroying raw p-adic continuity. Independent integration
review is complete: no defects or new improvements; Q1–Q2 remain open, and
Q3's generic boundary extension passed paper reconstruction. All five scoped
file hashes and 28 evidence hashes matched. The continuation review record
owns the complete response and limits; no V or Lean theorem follows.

**Changed question, 20 minutes before reassessment:**
`/tmp/pi-m4-adelic-rationality-test-20261127/` tests one precise adelic
rationality or analytic-continuation criterion for the missing reconstruction
step. The first check is whether there is a common function at every place;
the known Phi_p are prime-dependent. The source contract must retain all
coefficient, radius, domain and integrality hypotheses, and test the actual
logarithmic A generating function as a sanity case. No finite-state language
is assumed to imply analytic continuation, and no generic Dwork-congruence
converse is assumed. The endpoint is a concrete applicable bridge or a
precise failed hypothesis that changes the next decision. M4 continues.

**One-prime checkpoint and changed tests — 2026-11-27 UTC:** local commit
`9a9a0403686f235a1c862cd4743a61b12835e3e4` records the reviewed classification.
Exact five-path scope, empty index, preservation and necessity checks passed;
no push or PR occurred. The adelic source packet is frozen. Dwork's actual
integral-coefficient/one-prime meromorphic-entire criterion has been inspected
on original printed pp.41–42. The actual moment series is nonrational with
radius 1 at every place and infinitely many denominator primes; it cannot
be the rationality target. The canonical carry series has the right integrality
and value pi at 1/16, but its exact defect identity retains the fractional-state
series. An avoidance-dependent continuation theorem for that same carry
series is missing. Parent reconstruction and primary-image inspection passed;
unchanged-copy replay passed 1,181 exact checks, exit 0, identical receipt and
preserved originals. Independent integration review remains pending.

**Two new 20-minute bounds:**
`/tmp/pi-m4-fixed-prime-analytic-model-20261127/` tests whether the moment
model can retain the full Taylor valuation class at p=17, rather than only
pointwise laws. The proposed Newton precision k+2+v_p(k!) would produce an
analytic perturbation on |x|_p<p; the total interpolant retains only the
common actual radius. A limited finite-prime extension requires its explicit
cost inequality. Exact coefficients, original finite-pole forcing and the
all-prime analytic family are not being assumed preserved.

Separately `/tmp/pi-m4-global-analytic-lattice-20261127/` tests the finite-block
lattice determinant and total cost of all those stronger constraints. A small
average cost might survive even though rare individual stages exceed the
greedy budget. Its endpoint includes a test of the critical logical gap:
positive lattice volume alone need not give fixed-target covering or a
nonzero compatible infinite model. The parent supplied a triangular toy
system with large finite volume but only the zero infinite solution for
verification. No volume count will be reported as visitation or a completed
countermodel. These are changed discriminating questions within M4.

**Fixed-prime and global-lattice outcomes — 2026-11-27 UTC:** both packets are
frozen. The fixed-prime construction succeeds under the explicit budget
sum_(p in P)log(p)/(p-1)<4+log(15/128), including P={17} and {13,17}.
It retains the Taylor valuation class at those primes by a sufficient Newton
condition, while keeping the earlier pointwise laws, both denominator rates
6 and an irrational nondense period. The perturbation's analytic disk p is
distinguished from the total interpolant's smaller guaranteed disk. Exact
coefficients, finite-pole forcing and an all-prime extension remain excluded.
Parent reconstruction and unchanged-copy replay passed, including 1,202
synthetic CRT stages and 16 nonintegral raw-side cases, exit 0, UTC-only
receipt difference and preserved originals.

The global calculation proves log index=(C/2)N^2+O(N log^2 N), C<1, and
the exact orthogonal-coordinate determinant product L_n*h_n. The resulting
positive normalized volume gives finite nonzero vectors. The supplied toy
has the same qualitative volume surplus but only the zero infinite bounded
solution, with every finite weighted period projection tending to zero.
Thus a prescribed period covering estimate, not more volume, is the next
missing condition. Parent reconstruction and unchanged-copy replay passed
12,890 finite checks, exit 0, identical receipt and preserved originals.
No infinite all-prime model or actual visitation conclusion is inferred.
Independent combined integration review of these and the Dwork source test
is complete: no defects or new improvements, with Q1–Q3 retaining carry
continuation, actual period covering and the omitted global denominator sieve.
All six production hashes and 41 evidence hashes matched; the continuation
review record owns the full response and limits. Universal results remain
paper mathematics.

**Changed 20-minute questions:**
`/tmp/pi-m4-actual-period-projection-20261127/` tests an explicit projection
or dual estimate using the actual lattice's off-diagonal coefficients. Its
endpoint must distinguish covering from the toy's collapse, rather than
repeat the determinant calculation or rename the missing estimate.
`/tmp/pi-m4-canonical-carry-reset-20261127/` separately works backward from
actual avoidance to a restriction on canonical carries usable with the
rational forcing equation. It must retain floors and reject the already
unsupported finite-language-to-rational-path implication. Each worker owns
scratch only and a separate criticism pass; the parent owns integration.
The user received a status update distinguishing these diagnostic advances
from a promising proof mechanism. V/M4 remain open; research continues.

**Reviewed checkpoint and changed discovery source — 2026-11-27 UTC:** local
commit `088fa55b625b2c58d3bc5b8bd3017a359601e19e` contains the six-path
analytic-class/rationality/lattice assessment. Exact scope, empty index,
preservation and necessity checks passed; nothing was pushed. The canonical
carry worker has frozen a new transition/sentinel calculation, pending parent
integration and independent review. It explicitly does not turn rare borrow
endings into rare whole corrections or a visitation theorem.

**Next distinct inquiry, 20 minutes before reassessment:**
`/tmp/pi-m4-two-series-coupling-20261127/` tests the actual identity
pi/4=arctan(1/2)+arctan(1/3), with component series using scales 4 and 9.
The endpoint is an exact initialized coupling and one discriminating test of
whether it constrains a hypothetical proper base-16 omega set. A base-9 series
does not by itself make that set invariant under multiplication by 9; neither
component's density is assumed. A mere scalar period reexpression will be
reported as such. This changes the source of ideas toward unused exact
identities; it is not evidence yet that the approach is promising. The parent
continues checking the preceding frozen results while this scratch inquiry runs.

**Borrow and actual-dual checkpoint — 2026-11-27 UTC:** the two preceding
packets are frozen and reconstructed. The actual-dual packet proves optimized
box errors Theta(L_(p-1)/p^6) for the first Newton row and
Theta(L_(n+1)/n^4) for an adjacent-prefix stencil. The exact orthogonal
Wronskian gives the nonzero determinant needed for the lower bounds; a natural
choice of period multiplier alone would not suffice. Primitive witnesses
exclude hidden row rescaling in the stated cases. These two estimates are
suspended, while general combinations and feasible-subset bounds remain open.
Unchanged-copy replay passed 613 symbolic/rational checks, exit 0, identical
receipt and preserved originals.

The canonical packet proves the exact borrow transition table, O(N/log N)
carry-16 count and a right-sentinel word transfer. Its lacunary changed-phase
example retains actual future forcing but shows that the full correction can
have upper density one. It is not the selected initialized pi orbit. The
word-indicator relation is Hadamard, not ordinary polynomial multiplication;
canonical range inequalities remain explicit. Unchanged-copy replay passed
31,883 synthetic checks, exit 0, identical receipt and preserved originals.
A read initially used an incorrect contract filename; the corrected full read
completed. No actual phase or pi digit was computed by either checker.
Independent integration review is complete: no defects or new improvements;
Q1–Q2 retain the word-indicator and full-lattice gaps. All six production
hashes and 25 evidence hashes matched; the continuation review record owns
the full response and evidence limits. These paper diagnostics clarify failed
bridges but do not move the V proof frontier; M4 research continues.

**Borrow/dual checkpoint and growing-support test — 2026-11-27 UTC:** local
commit `f7a2d22080a80f5dbd08068cc119079924005257` contains the reviewed
six-path result. Exact scope, empty index, preservation and necessity checks
passed; nothing was pushed. The two-series worker is completing its separate
criticism; no result from that packet is yet accepted here.

**Changed test, 20 minutes before reassessment:**
`/tmp/pi-m4-growing-stencil-test-20261127/` allows the finite-difference
order d to grow with the cutoff m=n+d, testing
L_m*sum_(j<=d)(-1)^(d-j)*binom(d,j)*V_(n+j). Its residual kernel gains
(1-t)^d, so the fixed-order asymptotics cannot decide it. The worker must
compare that possible exponential cancellation with denominator cost, optimize
period alignment uniformly including interior concentration points, and account
for the actual integer content before treating the row as primitive. A raw
large norm alone would not rule out division by a large common factor.
General Newton-row combinations and feasible-subset norms remain separate.
This is a distinct scale test, not a retry of the fixed adjacent stencil.

**Separate content question, 15 minutes before reassessment:** the parent
proposed a construction for the d=0 prefix functional's integer content on
the full finite Newton lattice with fixed zero prefix K. The candidate is
log(content(a_m))=O_K(log^2(m+2)) for m>=K, despite the rare large newest-stage
moduli. For each active prime, a scaled integral polynomial defect would
vanish on the required initial indices and selected low p-chain nodes;
its finite differences supply the strong Newton bounds, and distinct remaining
chain valuations would prevent cancellation. Multiplication by a p-unit can
then clear other primes' finite rows. The worker in
`/tmp/pi-m4-prefix-content-test-20261127/` must verify or refute this construction,
including integrality, zero initialization, threshold choices and uniform
valuation bounds. It is not yet a proved content result or a bounded-box
witness. The d>=1 growing-stencil packet remains separately scoped.

**Fresh-context positive-consumer reset, 20 minutes before reassessment:**
`/tmp/pi-m4-positive-consumer-reset-20261127/` starts from the exact V contract
and a compact failure map. The source of ideas changes again: seek one actual
visitation consumer using unused exact forcing structure, or one precise
neighboring-theorem bridge with a discriminating check. Further finite-pole
classification, generic countermodels, full-entropy reformulations and marginal
density claims are not sufficient endpoints. The worker must identify the
first unsupported implication and why the relevant comparison models lack
its proposed input, then criticize the candidate separately.

This checkpoint distinguishes learning from proof progress. The preceding
tests have clarified failures of carry, radix and lattice shortcuts; none has
yet supplied a surviving positive argument for V. Their negative conclusions
do not establish impossibility. The fresh pass and the ongoing content check
continue within the same authorized M4 objective, with no promise of a proof.

**Three completed paper tests — 2026-11-27 UTC:** the two-series packet derives
the exact native and common-base recurrences. It identifies the actual integer
carry residue lost by marginal-circle shortcuts and gives a Baire countertest
to dense-independent-marginals implying a dense sum. The full native trajectory
still reconstructs its carries; the pointwise lift grid is not an alternative
actual trajectory. Parent reconstruction and unchanged-copy replay passed
2,078 exact checks, exit 0, UTC-only receipt difference, originals preserved.

The growing-stencil packet proves actual content divides the positive order,
then uses three-coordinate separation and uniform beta concentration to handle
all orders and all endpoint/interior regimes. The primitive optimized error
retains exponential rate at least 4-log2. Parent reconstruction and unchanged-
copy replay passed 16,660 checks, exit 0, identical receipt and preserved
originals, including genuine nonprimitive finite examples. The whole positive-
order binomial family is now suspended for that full-box certificate.

The parent-generated single-prefix candidate survived separate worker
verification: its finite-lattice content has log size O_K(log^2(m+2)).
The p-local polynomial construction covers both chain regimes and other-prime
clearing. A proposed universal lower bound omitted a free bottom chain state;
it was withdrawn and an exact counterexample retained. No witness-height bound
is claimed. Parent combination with the earlier raw prefix-tail/determinant
norm gives primitive zero-order logarithmic error rate 4. Unchanged-copy replay
passed 134 synthetic cases and 32,679 checks, exit 0, UTC-only receipt difference
and preserved originals. Independent combined integration review is complete:
no unresolved defects or required improvements; Q1–Q2 retain the bounded
feasible-lattice and actual joint-carry gaps. It independently reconstructed
the new zero-order norm interface and verified all six production hashes and
32 evidence hashes. The continuation review record owns the full response
and limits. No actual pi phases or new Lean results occur in this checkpoint; the fresh
positive-consumer pass continues separately.

**Uniform-certificate checkpoint and targeted source question — 2026-11-27 UTC:**
local commit `062667e49a715e9c3e89d42b3d7857fa62ec4698` records the reviewed
six-path result. Exact scope, empty index, preservation and necessity checks
passed; nothing was pushed. The fresh worker's first proposed automaton-moment
closure was directed back to the existing language assessments before counting
it as new; a generic continuum-of-entries obstruction is already known.

**Parent source check, 15 minutes before reassessment:** seek one precise
primary-source theorem connecting logarithmic periods or values of differential
equations to restricted digit sequences, with a possible consumer for the
actual canonical carries. Preserve distinctions between a missing word,
automaticity, algebraicity, normality and almost-everywhere statements.
The endpoint is an exact applicable implication or a specific failed hypothesis
that changes the next test. No broad survey or unsupported period-versus-Mahler
independence claim is authorized by this bounded question. Research continues.

**Fresh-pass result and source triage — 2026-11-27 UTC:** the fresh worker
returned no positive V consumer. Its finite-state proposal repeats the existing
language/path gap. The parent read its complete scratch report
`/tmp/pi-m4-positive-consumer-reset-20261127/report.md`
(SHA-256 `f7059df16c7791e8989a95081c5320cb33c8a85fe39f166f0d60f8c8afd90cec`).
Its logarithm-lift proposal lacks a coherent lift of the canonical floors;
the optional rescaling diagnosis is not integrated as a reviewed result.
The worker's finite checks have not been replayed by the parent. This pass
did not move V or identify a distinct positive continuation question.

The parent source triage found no applicable visitation theorem. Adamczewski
and Faverjon, [2012.08283v1, Theorem 1.1](https://arxiv.org/html/2012.08283v1),
requires Mahler functions and multiplicative independence of their arguments
or their transformation bases. Neither a Mahler equation for the canonical
carry series nor a second such representation of pi has been obtained.
The existing factorial-word and language/path countertests already prevent
deducing that equation from word avoidance. Theorem 1.1 and the introductory
definitions were read; its proof and appendices were not assessed. Subsequent
web searches within that page timed out and supply no additional evidence.
Fischler--Rivoal's G-function digit theorem was rediscovered, then matched to
the existing assessment in `m4-rational-forcing.md`; it is not new progress.
The Mahler 1953 publisher abstract was screened, without extracting or using
an uninspected approximation theorem.

The search also surfaced an unassessed September 2026 preprint claiming
irrationality exponent two for pi. Its
[introduction and proof outline](https://github.com/openai/math/blob/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/build/main.tex)
were read through the GitHub connector (blob
`fe28ac589090c44a8877aa326b60e753c863fa24`). The headline conclusion would
still not imply V. A separate **20-minute source-bridge test** now examines
its proposed center-uniform logarithmic jet interpolation and determinant
mechanism: does word avoidance supply any replacement for the exceptional
rational approximations used by that mechanism? Restricted digit entropy is
not reduced rational height. The endpoint is an exact new consumer or a
specific failed input, not acceptance of the preprint or a broad source audit.
The source search ends at this reassessment; authorized M4 research continues.

**Parent carry-density test, 15 minutes before reassessment:** test whether
bounded partial quotients (stronger than irrationality exponent two) force
the canonical borrow corrections to have density zero when the exact future
BBP forcing is retained. The prior factorial-phase countermodel has no finite
irrationality exponent. The new candidate phase is the base-16 Kempner sum
`alpha=sum_(j>=0)16^(-2^j)` with the same actual E_n. Its geometric zero
blocks may yield density-one corrections while its continued fraction remains
bounded. Verify the original Shallit theorem's base and indexing and the
all-prefix density estimate. An example would exclude this proposed repair
of carry sparsity, not be a counterexample to the actual initialized V.

**Source-bridge outcome:** the worker's complete assessment at
`/tmp/pi-m4-logarithmic-determinant-bridge-20261127/assessment.md`
(SHA-256 `1d4d913693983e7679b3548b7f9b50adbfbf0bb1d561b840e65a612bf9c235ac`)
identifies the missing input: approximations with exponent greater than two.
Actual raw BBP approximants miss that scale; ordinary truncations supply only
their usual O(1/q) guarantee. The determinant counts transverse Taylor indices,
not allowed numerator words. Rescaling weights by digit entropy also rescales
denominator clearing. The parent read the assessment/critic, checked the
source's approximation and gap statements, and verified all four source Git
blob identities. No geometric theorem or headline irrationality claim is
accepted, and no new V estimate results.

**Carry-density outcome:** the separate worker reconstructed the parent
candidate without finding a defect. Its frozen report is
`/tmp/pi-m4-bounded-quotient-borrows-check-20261127/report-v1.md`
(SHA-256 `6b2bdad4f53ebd329e1825d7563287c5da008ff95167678062470d0018cb3cd1`).
The exceptional count is O(log^2 N) for every prefix, not just a subsequence.
The continued-fraction bound 18 also yields the explicit approximation lower
bound 1/(76q^2). The parent read the complete report, source contract, critic
and checker, reconstructed the estimates, and replayed an unchanged checker
copy: 5,692 exact checks passed, exit 0; receipts agree after removing UTC and
all seven frozen files are unchanged. No actual pi phase or tail was computed.
The optional relaxed-model application is retained in scratch, not added to
the production claim. Independent integration review remains pending.

The preceding discovery pass did not find a positive consumer. A different
**20-minute fresh-context inquiry** now tests exact rationality of all BBP
prefixes and their particular rational-coefficient recurrence against word
omission, looking for a precise rigidity implication or a solved-neighbor
bridge. A restatement of Hypothesis A or another generic rounding obstruction
does not count as a new mechanism. V/Hpi/T/M4 remain open and research continues.

Independent five-path integration review is complete: no defects or required
improvements; Q1--Q2 retain the original initialization and missing determinant
input. The reviewer reconstructed the mathematical claims, visually checked
the Shallit pages and verified all scope/evidence hashes. The continuation
review record owns the full response and limits. The rational-prefix inquiry
continues separately; no V theorem or M4 acceptance is claimed.

**Rational-prefix outcome and source reset — 2026-11-27 UTC:** the reviewed
carry/source checkpoint is local commit
`0c666a0c335d84c25895c7565ea42dd6e4de7be4`; nothing was pushed. The rational-prefix
worker returned no distinct positive consumer. Its complete note at
`/tmp/pi-m4-rational-prefix-recovery-20261127/note.md` reconstructs the
order-two equation and the remaining integer carry defect. Neither rational
prefixes nor minimal recurrence order constrains that defect using word
omission. No checker or Lean result was produced. The parent read the note.

The parent determinant reassessment also returned to an existing obstruction:
`m4-positive-certificates.md` already treats both short-block denominator cost
and long-block collision valuations. No new determinant theorem is claimed.
That variation is suspended rather than counted as a new approach.

A ten-minute, at-most-three-relevant-source screen found no applicable V
theorem. Nieuwveld--Ouaknine's
[prodisjunctivity theorem](https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/html/LIPIcs.MFCS.2025.80/LIPIcs.MFCS.2025.80.html),
Definition 3/Theorem 4, concerns sorted positive values of simple integer
linear recurrences with two dominant roots, not BBP carries. An unaudited
normality research archive was screened only for ideas; none of its claims
was adopted. A search-result arXiv identifier associated with Stoneham work
actually resolved to an unrelated consecutive-gap paper and was discarded.
This is not an exhaustive literature or nonexistence claim.

The useful source comparison was
[*Binary Words in the Reciprocal Fermat Constant*](https://github.com/CaptainSude/reciprocal-Fermat-constant-Nonnormal/blob/334679abee4f13d0b9e3761e221fc0df60b3fd62/fermat-reciprocal-disjunctivity.pdf),
Theorem 2, pp.2--3. Its integer Lambert coefficients give explicit block
residues at sparse divisibility times; a polynomial residue mesh supplies
visits without requiring normality. The parent read all four pages' extracted
text and visually inspected pp.1--3. A separate 15-minute worker bridge test
finished without an actual-BBP identity. Its immutable report is
`/tmp/pi-m4-fermat-bridge-20261127/report-v1.md`, SHA-256
`e1c05ea211b85d6b29ef8f50345157b39d12c963da6b14b283d50c467c3909aa`.
The parent read it completely. No external Lean archive was inspected.

The coefficientwise transplant has a simple obstruction: a Lambert series
whose coefficients lie in one fixed lattice D^(-1)Z has every Taylor
coefficient in that lattice. Actual A(n)>0 tends to zero, so the BBP generating
function cannot be that series plus a polynomial. This does not exclude a
different identity at 1/16 or a null-series transformation. Literal prefix
returns repeat the existing shadowing-time obstruction and leave possible
modular cancellation uncontrolled. The missing bridge is still an actual-pi
identity controlling integer block residues with a vanishing remainder.
Independent integration review found no mathematical defects. Its one
nonblocking navigation correction was implemented; Q1 retains the missing
actual-pi identity. The continuation review record owns scope and limits.

**Changed global-lattice inquiry, 20 minutes before reassessment:** examine
general combinations of the actual all-prime Newton rows, beyond the already
failed prefix and binomial-stencil families. The endpoint is a precise
period-aligned dual or covering estimate with its actual hypotheses checked,
or a distinct obstruction. Positive volume is not covering; no generic
lattice theorem will be applied without its missing bounds. The worker owns
scratch `/tmp/pi-m4-global-dual-recovery-20261127/`; production remains with
the parent. V/Hpi/T/M4 remain open, B4/P3 retain visits, M5 is excluded, and
research continues.

**Global-lattice reassessment — 2026-11-27 UTC:** the sparse-source checkpoint
is local commit `b114f4bd2fd46cecf8bf26bdb81d7d0015c8c44f`; exact scope,
empty index and preservation checks passed, with no push. The new worker
tested the finite rational-period slice, not another prefix stencil. Its
report `/tmp/pi-m4-global-dual-recovery-20261127/report-v1.md` has SHA-256
`f7551487bdedc9d85eee8bf36c004b3312e42ca8827965c8ddad03a77d7d75a6`.
It derives a sufficient bounded-lift criterion and exact slice-spacing and
covolume formulas. At six tested cutoffs the rational period grid is too
coarse for its all-center certificate. These are finite results; small slice
volume is not emptiness, and no eventual failure is claimed. The parent read
the complete report, criticism and checker, then replayed an unchanged copy:
2,547 exact checks, exit 0, identical receipt, all six frozen files unchanged.

The parent's **15-minute thin-strip test** relaxes that exact-zero slice.
Its frozen report `/tmp/pi-m4-thin-strip-20261127/report-v1.md` has SHA-256
`5ea680e350ab87487d99b81f360ddc6e5df97efb92fd41c7f627c226d7e56fdc`.
Exact two-dimensional basis reduction certifies unrestricted projected
coverage at the same six cutoffs; 2,460 assertions passed, exit 0. It supplies
no bounded preimages, asymptotic estimate or infinite model. A separate real
hyperplane calculation is scratch-only. Both packets await independent
review and are not new Lean or accepted visitation results.

A **20-minute follow-up** now tests bounded preimages in the full coefficient
space. An exact early-coordinate obstruction rejects the proposed full-basis
certificate with K=1, while leaving actual feasible-set coverage unresolved.
The worker is removing the coefficients forced to zero and screening a later
finite cutoff. One targeted basis-reduction trial may run with a three-minute
execution cap after that screen; no tools are installed. Neither volume nor
an unbounded projected image is treated as bounded covering. The unchanged
M4 objective continues; any diagnostic model would still differ from actual A.

**Bounded covering checkpoint — 2026-11-27 UTC:** the K=1 full-basis test
fails for an exact early-coordinate reason, while bounded points can remain
in a lower-rank section. A later N=48 exact-rational reduction trial reached
its 180-second cap during initial Gram--Schmidt; no mathematical failure was
inferred. Changing the search representation produced a K=31,N=50,B=1/4096
basis in 8.8 seconds. Approximation chose the integer transformation only.
The independent original-data verifier and parent output-path-only replay
both passed 2,680 exact checks; JSON and certificate bytes match, and all
frozen inputs remain unchanged. The verified result is a finite all-target
bounded-covering certificate, now stated in the
[prime-defect assessment](m4-prime-defect-boundary.md#a-finite-bounded-covering-certificate).

The parent's separate 15-minute calculation found a
[single-functional consumer](m4-prime-defect-boundary.md#a-single-rational-functional-suffices-for-future-covering-certificates)
with a fixed positive target interval and an absolute error bounded by the
remaining period tail. Independent Codex criticism found two minor ambiguities
(rational B and determinant sign), both corrected, and an explicit zero-prefix
clarification was adopted. It found no remaining defect in the conditional
implication. Suitable basis widths at arbitrarily large cutoffs remain unproved.
The N50 certificate is not claimed to satisfy this different coordinate frame.

A distinct **20-minute uniform-dual inquiry**, begun at 06:48 UTC, tests
controlled witnesses or dual support at rare many-prime stages. Another finite
cutoff would not settle the issue, so larger basis searches are suspended.
Scratch ownership is `/tmp/pi-m4-uniform-dual-20261127/`; the parent integrates
the completed finite results separately. This diagnostic route could identify
which arithmetic data remain compatible with perturbations; even an infinite
model would not retain exact A or prove V. No Lean theorem, unconditional visit,
infinite all-prime model or M4 acceptance is claimed. Research continues.

**Continuation and context decision — 2026-11-27 UTC:** the finite covering
checkpoint is local commit `8155234c34be6aed22d33b6f45e0392f64ec886a`;
its exact five-path scope, empty index, protected/unrelated preservation and
post-commit necessity checks passed. Nothing was pushed. After discussing
a fresh-session handoff, the user explicitly chose to keep working in this
session and reassess tomorrow. No pause or reset was requested.

The uniform-dual cycle completed with four paper claims in
`/tmp/pi-m4-uniform-dual-20261127/report-v1.md`: an ordinary-stage lower
bound including the full tail, arbitrarily long exceptional CRT blocks,
simultaneous polynomial-prefix witnesses with controlled exponential height,
and a p=7 obstruction forcing bounded nonzero raw-prefix polynomials to
degree greater than N/200 eventually. Parent reconstruction and unchanged-copy
replay passed 1,477 exact checks, exit 0, identical receipt and six preserved
artifacts. Independent paper criticism found no defect and suggested making
the uniform error constant explicit. Production integration review is pending;
these are not a uniform covering result or actual V.

The separate actual-forcing cycle gives exponentially small continuous
Fourier integrals but an exact-A changed-initialization model whose integer
averages tend to one. A rational four-pole coboundary additionally retains zero
initialization and the first/leading coefficients, while losing exact A and
the irrational period. Parent unchanged-copy replay passed 1,137 exact checks,
exit 0, identical receipt and three preserved artifacts. Independent paper
criticism found no defect and requested explicit integer frequency/window
domains. Its packet is `/tmp/pi-m4-actual-forcing-recovery-20261127/`;
production integration remains pending.

Next bounded questions are distinct: a 20-minute adaptive logarithmic-window
test for the Newton constraints, a 15-minute test of nonzero Poisson sampling
terms retaining the actual tail, and a 15-minute actual arcsine-prefix
comparison using central binomial coefficients. Each must identify a new
quantitative consumer or a specific failure, not relabel the existing gap.
Their scratch roots are respectively `/tmp/pi-m4-adaptive-window-20261127/`,
`/tmp/pi-m4-poisson-aliases-20261127/` and
`/tmp/pi-m4-arcsin-prefix-20261127/`. No results from those ongoing inquiries
are accepted here. V/Hpi/T/M4 remain open; M5 remains excluded.

**Global arithmetic and sampling reassessment — 2026-11-27 UTC:** all three
follow-ups above completed. The adaptive-window packet proves an exact local
content formula: sublinear frozen-history windows have a superexponential
full-basis/all-center obstruction at primorial endpoints, even with positive
volume surplus. This concerns the local lattice, not global fixed-K or
period-line covering. Parent replay passed 3,288 original prime/order checks,
exit 0, identical receipt and six preserved files. Independent criticism found
no defect; its integer-square-root cleanup was made in a new frozen version
with an identical passing receipt, leaving the original packet intact.

The Poisson packet retains the actual tail and proves a uniform transformed
formula with summable error, but reconstructs the sampled phases. Its exact
cross-scale convolution changes frequency and does not furnish the required
scalar cancellation. Parent source inspection included Tao's original pp.6--8;
unchanged-copy replay passed 2,589 exact normalization checks, exit 0, identical
receipt and four preserved files. Independent criticism found no defect or
required improvement. No analytic estimate is inferred from those checks.

The arcsine packet gives actual-time approximants, a vanishing tail, exact
dyadic denominator and a local binomial residue formula. The actual odd-division
remainder remains coupled to the real phase. Parent DLMF inspection and
unchanged-copy replay passed 36,484 coefficient/synthetic checks, exit 0,
identical receipt and six preserved files. Independent criticism found no
defect; its direct-to-V error/offset clarification is included in the assessment.
No actual prefix or pi phase was computed. Final integration status for these
paper results is recorded separately in the continuation review record.

A **40-minute global-support inquiry** now tests the parent's proposed small
single-prefix witnesses and their consequences for integer-valued duals.
Its scratch root is `/tmp/pi-m4-global-support-20261127/`. A separate
**30-minute fresh-context recovery pass**, `/tmp/pi-m4-strategy-reset-20261127/`,
seeks an actual-initialization/avoidance implication, rejecting ideas already
covered in the archive. Both endpoints require a new precise bound or an
informative failure, not renamed visitation. No outcome is claimed here.
The user-directed continuation remains active; V/Hpi/T/M4 remain open.

**Discrete entries and source applicability — 2026-11-27 UTC:** the preceding
seven-file checkpoint is local commit
`0d8b849176116446acdd8edb320656256009ca4b`. Its full review, exact staged
scope, 93-file documentation check, 38 process tests, whitespace checks and
17 protected/11 unrelated preservation checks passed. Post-commit scope,
parent, diff hash, empty index and necessity inspection passed; no follow-up
change was warranted. Nothing was pushed.

The 30-minute fresh-context pass completed the
[discrete grid test](m4-language-auxiliaries.md#the-actual-denominator-grid-still-admits-many-avoiding-entries).
Under a quantified linear horizon/seed-precision budget, exponentially many
reduced entries retain the actual denominator, prescribed numerator bits and
exact future A while avoiding a word. Uniform strict integer-evaluation
certificates must pay for all those roots. A weaker actual target, infinitely
many odd canonical carries, remains open; a finite character pair only shows
non-determination among replacements. Parent reconstruction and byte-unchanged
replay passed with identical receipt and all four originals preserved.
Independent criticism found no blocking defect; its replacement-only
quantifier clarification is implemented in production. Final integration
review remains pending. No actual canonical numerator or pi digit was evaluated.

A separate **20-minute source-applicability screen** sought a rigidity or
population theorem with an actual-entry consumer. The parent inspected
[Beukers--Houben--Straub, Theorem 8.1, p.18](https://arminstraub.com/downloads/pub/gausscongruences.pdf#page=18):
the generating function must already be rational, and the Gauss property
requires coefficient integrality at almost all primes. The existing actual
moment series fails both requirements; separate prime-dependent interpolants
do not repair them. This classification supplies no new rigidity bridge.

[Chow--Varju--Yu, Theorem 1.2, pp.2--3](https://wrap.warwick.ac.uk/id/eprint/195877/7/1-s2.0-S0001870826000290-main.pdf#page=3)
bounds the population of rational members of one fixed infinite missing-digit
set. Blocking a forbidden word fits the one-omitted-digit alphabet, but
finite shadowing does not place rational BBP prefixes in that set. No large
enough collection of distinct rational members was constructed. This result
also supplies no actual-numerator selection. Both sources were read in their
original context, with relevant pages visually inspected by parent and critic;
neither full source proof was independently audited. The frozen assessment is
`/tmp/pi-m4-rigidity-source-screen-20261127/assessment-v1.md`, SHA-256
`924ec16e4d2710dbf5f82b0a565d7cdbd8cca98d618d9fd388dcae31cd214d84`.
Independent criticism found no defect or required improvement, retaining the
two missing application bridges. These are informative applicability failures,
not new theorem exports or a literature-exhaustion claim.

The global-support inquiry continues within its original 40-minute bound.
Its next test concerns the real norm of duals surviving the ordinary-support
zeros. A proposed sparse-support interpolation bound is exploratory and not
yet an accepted global theorem. No larger finite basis campaign is underway.
V, C_odd, global covering, Hpi/T/M4 remain open; M5 remains excluded.

A **25-minute sparse-support inquiry**, begun at 08:10 UTC, now tests the
sharp p-local conductor of arbitrary finite Newton-support sets and its
consumer for the complete real dual norm. Worker `/root/m4_strategy_reset`
owns `/tmp/pi-m4-sparse-newton-support-20261127/`. The current global worker
already has an elementary interpolation/interface calculation; the new pass
must go beyond that calculation, not duplicate it. p-power ancestor mixing,
zero-prefix conditions and p-unit globalization remain explicit. Its endpoint
is an exact sharper bound with a tested consumer, an attained obstruction,
or an informative failure. No global covering or actual visitation result
is assumed. The parent continues independent work and integration.

**Global support and sparse conductors — 2026-11-27 UTC:** the discrete/source
checkpoint is local commit `1d1410fd3e844d01f91ad2c6427bba6f6830e77a`.
Its full review and focused navigation correction, documentation/process and
whitespace checks, exact staged scope, and post-commit necessity/preservation
checks passed. Nothing was pushed; no Lean file changed.

The 40-minute global-support inquiry completed. Small global singleton
witnesses force ordinary q-coordinates to vanish in a logarithmic window at
the actual support horizon. A primitive exceptional-supported CRT family
has superexponential top denominators, so support alone does not bound them.
An exposed earlier coefficient nevertheless proves that this family cannot
be short. Parent reconstruction and unchanged-copy replay passed 7,047 checks,
exit 0, identical receipt and eight preserved originals. Independent criticism
found a missing i>=K hypothesis in the exact singleton statement and a prime
range clarification in the content proof. Both are corrected in a new v3
report, with originals preserved; the eventual support theorem is unchanged.
A separate integer-square-root checker cleanup passed the same receipt.

The 25-minute follow-up completed a sharp local conductor theorem, its full
root/ancestor interface and a complete-norm consumer for arbitrary sparse
global duals. Short sequences with top index j tending to infinity must have
liminf r*log^2(j+2)/j >= (4-log8)*log7, for fixed K,B and a-support size r.
The local bound is attained by divided differences; this does not imply
attainment for a prescribed global support. The exceptional set contains a
positive-density progression, so its support restriction supplies no required
sparsity. Parent reconstruction and byte-unchanged replay passed, with identical
receipt and all four originals preserved. The checks include independent
minors, root tests, p-unit globalization and the complete-tail minimization;
the universal and asymptotic claims remain paper arguments. Independent
criticism completed with no defect or required improvement; dense cancellation,
fixed-global-support attainment and actual visitation remain open. Final
production review found two compression defects: omitted CRT family domains
and reuse of b for both a chain coefficient and the positive budget. Both
were repaired and passed focused review; the full cycle is retained in the
continuation review record. Documentation/process/whitespace checks passed.

The next actual-sequence question has a separate **30-minute bound**. Worker
`/root/actual_negative_anchor` owns
`/tmp/pi-m4-negative-anchor-consumer-20261127/`. It tests whether the exact
two-sided rational prefix graph and reflected zero can constrain canonical
carries, first separating consequences already forced by backward recurrence.
The opening was the negative rationality lost by earlier comparison models;
neither 2-adic analyticity of B nor a hypothetical continuation of floors is
taken as a real-word theorem. Its report and criticism are not yet accepted.
The auxiliary lattice analysis remains directed at the comparison-model
boundary; it is not substituted for the unchanged actual V obligation.
V/C_odd/global covering remain open, B4/P3 retain visits, and M4 work continues.

**Actual negative history and canonical selection — 2026-11-27 UTC:** the
global/sparse checkpoint is local commit
`7268e5525e60106246ebf2160ae4aa29049b9da4`. Full and focused review,
documentation/process/whitespace checks, exact staged scope and post-commit
necessity inspection passed. All 17 protected and 11 unrelated files were
preserved; no push, PR or Lean change occurred.

The 30-minute actual-history inquiry completed with a precise failed consumer.
Exact A and the raw zero anchor already determine rational negative prefixes.
Their canonical carries are 15 for n<=-3, 16 at -2 and 3 at -1; the entire
portion before -1 cancels in Q_2, leaving only the known forward initialization.
Two bounded even-carry decompositions keep the actual B everywhere, negative
canonical history and initial state while relaxing the positive remainder
cell. Thus those relaxed assumptions cannot select canonical parity. The
actual negative samples also give an explicit floor-continuity failure.
The unit-cell question remains open; no actual avoiding trajectory is supplied.

Parent reconstruction and byte-unchanged replay passed with identical receipt
and five preserved originals. Independent reviewer `/root/m4_strategy_reset`
found no defect and requested an explicit recurrence offset/C_odd contract;
a new immutable report v2 adds that clarification and passed focused review.
The continuation review record owns captures and dispositions. Final production
review completed with no defect or new recommendation; documentation (93),
process tests (38), whitespace and preservation checks passed. Universal
identities retain their paper status.

The next two questions each have a **25-minute reassessment bound**. Worker
`/root/global_dual_recovery` owns `/tmp/pi-m4-descendant-witness-20261127/`:
construct earlier-root witnesses with required descendants, retaining all
original rows, and quantify their full real norm or identify its obstruction.
Worker `/root/canonical_selection_recovery` owns
`/tmp/pi-m4-canonical-selection-recovery-20261127/`: a fresh-context meta-plan
pass must propose a concrete actual-selection mechanism and discriminating
test, using the exact positive unit cell and checking the failure archive.
No finished result from either is accepted here. The direct reflected-carry
consumer is suspended, while V/C_odd/global covering remain open and M4 continues.

**Descendant costs and relative forcing — 2026-11-27 UTC:** the actual-history
checkpoint is local commit `974a8f17f0693156f027ade70552356a3b639626`.
Review, documentation/process/whitespace checks, exact staging and post-commit
necessity/preservation inspection passed; nothing was pushed or changed in Lean.

The descendant inquiry completed within its 25-minute bound. It constructs a
full all-prime witness for any root with sufficient scaling, then proves that
any completion with a nonzero integral root and both G_7(r)=G_11(r)=0 costs
an exponentially growing budget norm. One prime's identically zero defect
subspace has vanishing bounded period image and only the zero infinite vector.
A necessary normalized difference identifies what nonzero admissible defects
must supply; the full lattice remains open. Parent replay passed 1,144 exact
checks, identical receipt, six preserved originals. Parent criticism repaired
the strict certificate at the zero witness. Independent criticism accepted
the result and clarified the integer threshold; immutable v3 retains both.

The fresh actual-selection inquiry also completed. Its finite cyclotomic
orbit fixes i and actual future forcing phases, retains primitive orders,
and includes both canonical parity branches. A fresh-prime suborbit gives
many such branches through h<=N/2; all conjugate freedom disappears within
8N+5 future constraints. Neither statement selects the actual initialized
phase. The automorphisms fix rational S_n; replacement real lifts are not
their images. Parent replay passed 8,076 checks with identical receipt and
four preserved originals. Independent criticism and this wording clarification
passed. Pinned Mathlib power-action declarations and archived prime inputs
were inspected; all applications remain paper arguments. No optional smaller
collapse constant was adopted. Final production review passed after a focused
counting-window clarification; no mathematical formula changed. Documentation
(93), process tests (38), whitespace and preservation checks passed.

Next, `/root/actual_negative_anchor` owns
`/tmp/pi-m4-finite-grid-escape-20261127/` under a **25-minute bound**. It tests
a candidate linear escape horizon from all-even carries for all entries of
small complete q_N grids under exact future A. The endpoint is an exact
survivor recurrence, exhaustive finite diagnostics and a precise assessment
of the missing uniform estimate, including a changed-forcing comparison.
Partial samples cannot be reported as exhaustive; a finite result is not
C_odd or V. No output from this new inquiry is accepted here. The zero-defect
repair and relative norm/trace positivity inference are suspended; research
continues toward the unchanged M4 target.

**Finite-grid escape and source limits — 2026-11-27 UTC:** the
descendant/relative-field checkpoint is local commit
`c25b65627b8757fc6b10bcef67177feb633fdfba`. Exact staging, post-commit
necessity and preservation checks passed; no PR or Lean change occurred.
This run issued no push. A later read-only `git ls-remote` check
verified the remote branch at c25b656; the local remote-tracking reflog records
an update by push at 09:36 UTC. The publication state changed outside this run's
actions; subsequent checkpoint edits remain local until separately verified.

The 25-minute grid inquiry completed. Two exact algorithms exhaust the
q_0=15, q_1=4095 and q_2=765765 grids, giving all-seed escape times 5,9,15
and reduced times 4,9,15. A reduced nonactual N=2 witness rejects C<5 for
the proposed horizon C(N+1) uniform in every N. A separately capped N=3
search covers only 5,000,000 of 111,035,925 seeds; its lack of a 20-step
survivor is inconclusive. No constant was refitted. The exact survivor
intersection uses permuted half-intervals; all unfiltered states stay distinct
even after forcing-field collapse. Continuum measure 2^-h and component
counts give a lower-survival range but cannot certify emptiness.

Parent byte-unchanged replay in
`/tmp/pi-m4-finite-grid-parent-replay-20261127/` passed both scripts, with
matching mathematical JSON results after excluding elapsed-time fields and
six preserved originals. Independent critic `/root/generating_review`
reconstructed the identities and found no defect or required improvement.
The actual-threshold covering estimate and the incomplete N=3 case remain
open; neither is a validation requirement for this explicitly finite report.

A targeted **20-minute source screen** completed for Schleischitz's rational
Cantor separation/exit bounds, Shparlinski's rational-membership/full-period
restrictions, and Gilson's corrected v3 separation preprint. Primary versions,
exact contracts, source hashes and application limits are retained in the
[language assessment](m4-language-auxiliaries.md#source-limits-for-escape-and-separation).
The first source assumes outside membership; removing actual forcing introduces
an irrational translated seed. The second does not transfer full rational
periods to actual A. The third withdraws the earlier exit claim. None closes
the grid-cover gap. This is a statement screen, not full proof verification.

Existing PDFKit rendered four theorem pages, all visually inspected. Its
initial default-cache attempts exited 1; specifying a writable /tmp module
cache recovered with exit 0, without installation or permission changes.
Independent reviewer `/root/m4_strategy_reset` found no defect and requested
explicit source domains. Immutable report v2 adds them; the original packet
is preserved. Final integration review requested the p.1 missing-digit domain
2<=|W|<b and a positive-dimension restriction for the local separation contract.
The parent inspected that extra primary page and retained immutable v3; focused
review of this repair passed with no remaining finding. Documentation (93),
process tests (38), whitespace and preservation checks passed. No Lean theorem
or proof-frontier advance is claimed from these paper/finite results.

Next, `/root/actual_negative_anchor` has a **25-minute bound**, starting about
09:37 UTC, to test rational shift/coboundary relations of exact A. The endpoint
is a relation with a justified parity/error consumer, or an exact obstruction
to that mechanism, after checking archived finite-filter/gauge failures.
It must pivot if the initial question is already settled, and use only scratch
files; no new census or constant fitting is requested. This changes the test
from ambient denominator size to correlated forcing constraints. No output
from the new inquiry is accepted here. V/C_odd/global covering remain open;
the user requested a status update, which was answered without stopping work.

At about 09:47 UTC, `/root/m4_strategy_reset` began a distinct **20-minute
meta-plan recovery pass**. It must use the failure archive, exclude the active
gauge inquiry, and return at most two materially different exact candidates,
each with a concrete consumer and discriminating test, or a precise account
of the missing resource. New notation for an already failed mechanism is not
a new candidate. This is bounded ideation, not review or authorization to stop;
no output from it is accepted in this checkpoint.

**Rational gauges and conditioned endpoints — 2026-11-27 UTC:** the
grid/source checkpoint is local commit `890a4e0f2a390998c423c2235e0ee3287c24ea41`.
Full/focused reviews, documentation/process checks, exact staged content and
post-commit necessity/preservation checks passed. All 17 protected and 11
unrelated files were preserved. The new commit was local, one ahead of the
verified remote c25b656; this run issued no push or PR.

The 25-minute shifted-coefficient inquiry recognized the archived telescoping
and finite-filter obstructions and pivoted to a new parity-label consumer.
Fixed rational lag gauges have a nonzero proper residual, bounded below
modulo two by a power of N. Whole-grid mismatch counts and a truncated-gauge
depth cost follow. Parent replay passed 1,971 exact cases, byte-identical
receipt and three preserved original artifacts. These are synthetic checks,
not actual-grid or digit searches.

Parent reconstruction then found an exact matched-endpoint correlation missed
by the initial broad survivor limitation. A **15-minute focused extension**,
started about 09:57 UTC and completed within its bound, proved that every
specified parity word pushes restricted Lebesgue measure to 2^-h times uniform
terminal measure. Endpoint mismatch is a single interval in that terminal
state. The resulting reduced-grid error is 2^omega(q)*m_h; growing truncated
gauges have main/error gap 6N-m*log16+o(N). At every resonant lag q|16^h-1,
the particular component-error lower bound is strictly negative, independent
of truncation. No true-count or visitation conclusion follows from that failure.

Independent critic `/root/global_dual_recovery` found three initial defects:
the ancillary norm bound needed W nonzero, truncation formulas needed beta=0,
and the blanket absence of survivor correlation was too broad. The authoritative
extension/correction map and parent's signed-error clarification resolved all
three in focused review. Parent replay of two exact constructions agreed on
1,400 complete synthetic qualifying sets, with byte-identical receipt and
all original packets preserved. The continuation review record owns the full
captures and dispositions; final production integration review completed with
no remaining finding. Documentation (93), process tests (38), whitespace and
preservation checks passed.

The changed understanding is a precise short-horizon survivor estimate and
its failure to reach resonance, not just an absence of any correlation. It
still leaves actual-seed selection, longer-horizon arithmetic and intermediate
model-carry transfer open. The separate 20-minute meta-plan pass was asked
to close at its reassessment point; no unfinished result from it is adopted
here. These remain paper results, with no Lean/audit/dependency change and
no claim of C_odd, universal grid escape, V or M4 acceptance. Work continues.

The earlier meta-plan worker subsequently had no completed packet and no
entry in the live-agent inventory. Its research outcome is unavailable, not
negative or completed; no cause is inferred. After a status/closure message,
the parent started `/root/unused_structure_reset` as a fresh **15-minute**
recovery, scratch root `/tmp/pi-m4-unused-structure-reset-20261127/`.
It must return at most two genuinely different exact candidates or a precise
inconclusive outcome, using the failure archive and excluding the completed
gauge lane. It has no production/Git/service/delegation authority. This
operational recovery does not alter the mathematical conclusion or end M4.

**Progression conductors and recovered ideation — 2026-11-27 UTC:** the
gauge/endpoint checkpoint is local commit
`390730c8b88922a55dd0306e1f49ce6e9b06029c`. Its full review, checks, exact
staging and post-commit necessity/preservation inspection passed. At this
inspection the branch is two commits ahead of its remote-tracking reference;
the run has issued no push or PR. All 17 protected and 11 unrelated hashes
still match the preceding preservation snapshot.

The fresh 15-minute meta recovery completed at 10:18:35 UTC with no surviving
candidate. The raw second-order recurrence retains the archived floor/carry
gap. The exact identity (240n+151)^2-241=480*(120n^2+151n+47) does not make
A(n) a quadratic norm: A(1)=106/819 has odd 7-valuation, while 241 is a
nonsquare modulo 7. Parent symbolic expansion and this single counterfixture
passed; the worker's unstored finite checks were not replayed. The report at
`/tmp/pi-m4-unused-structure-reset-20261127/report-v1.md` retains the limits.
This is a completed negative screen, not an exhaustion result.

At 10:21:46 UTC, `/root/global_dual_recovery` began a **25-minute** inquiry
into comparison duals supported where Q divides i+1, with Q fixed. It completed
before the bound with the [rescaled conductor](m4-prime-defect-boundary.md#progression-support-gives-a-rescaled-conductor).
Explicit original-root adjustment improves the ambient ancestor estimate;
primes dividing Q alone cannot appear in the top denominator. Genuine global
rows attain the leading scale, and the finite-prefix surcharge is only
polynomial. The full-tail bound excludes further dense support families,
while rescaled primorial tops and arbitrary cancellation remain open.
The particular CRT constructions still fail shortness after normalization.

Parent reconstruction and unchanged-copy replay passed 8,430 checks with an
identical receipt and six preserved originals. These include 2,968 original
uncleared Newton rows, not just a replaced sampled module. Independent paper
review by `/root/generating_review` passed with no defect, including the
negative meta screen. The optional exact finite-prefix conductor refinement
is deferred; complete-norm cancellation and actual selection remain open.
Final production review and its focused repair passed: the compressed liminf
statement now explicitly retains growing actual tops, and the handoff's
latest-continuation link is updated. Documentation (93), process tests (38)
and whitespace checks passed. There is no Lean change or actual visitation claim.

A separate **20-minute** source inquiry by `/root/unused_structure_reset`,
started 10:42:24 UTC, tests logarithmic values against missing-digit membership
theorems. Its
scratch root is `/tmp/pi-m4-logarithmic-fractal-screen-20261127/`. It must
retain complex branch and algebraic-multiplier conditions for pi=log(-1)/i,
and distinguish whole-set exclusion from approximation or low-complexity
results. At most two primary results will be assessed; no unfinished source
claim is adopted here.

At 10:45:46 UTC, `/root/global_dual_recovery` began a distinct **20-minute**
follow-up at `/tmp/pi-m4-dual-polynomial-capacity-20261127/`. It must derive
the exact polynomial representation of a general dual with theta and the
infinite tail, then test whether a product-formula or polynomial-norm method
controls coupled coefficients beyond the already insufficient leading
denominator. The endpoint is a precise inequality and discriminating check,
or the exact missing bridge. No unfinished output is accepted. V/C_odd/global
covering and M4 remain open; work continues.

**Complete norms and logarithmic source limits — 2026-11-27 UTC:** the
progression checkpoint is local commit
`f18bcb21d09dbbfc3d14f32f7361d780749b3c9e`. Complete/focused reviews,
documentation/process/whitespace, exact staging and post-commit necessity
and preservation checks passed. The index was empty, task-owned tree clean,
and branch three ahead of its remote-tracking reference at inspection.
No push or PR was issued by this run; protected and unrelated work is intact.

The 20-minute polynomial inquiry begun at 10:45:46 UTC completed and froze
by 11:01 UTC. The [quadratic test](m4-prime-defect-boundary.md#a-quadratic-test-retains-the-complete-dual-error)
represents the full error exactly, including the infinite tail, and removes
theta using a period-zero polynomial test. It retains mixed-coefficient
information that the leading bound loses. The homogeneous leading-only
analytic factor cannot improve the 8^(-j) scale; explicit CRT denominators
show why that scalar is insufficient. A fixed early short dual also rules
out unqualified all-dual norm coercivity. The target-phase mismatch must be
retained; absence of a certificate is not a covering theorem.

Parent reconstruction and unchanged-copy replay passed 353 rational checks,
with an identical receipt and six original artifacts preserved. The three-prime
fixture cancels two orthogonal moments, but its large integer weights imply
no primitive/optimal/uniform claim. Independent critic `/root/generating_review`
found no defect in the inequality; its retained-row domain clarification was
implemented in immutable v2 and passed focused review. Complete arithmetic
control of the quadratic ratio and a target-sensitive consumer remain open.

The separate logarithmic source screen completed at 10:49:40 UTC within its
20-minute bound. The [two source contracts](m4-language-auxiliaries.md#logarithmic-values-do-not-yet-supply-pointwise-exclusion)
do not exclude the required point. Parent and `/root/logarithmic_source_review`
inspected six rendered primary pages, the local declarations and retained
publisher statement. The 18 original artifact hashes match. Focused review
passed explicit positive block-length/late-start domains and the reverse
transfer margin argument. No full source-proof or exhaustive literature audit
is claimed, and no external theorem was added to Lean. Final production
integration review and its focused clarification passed: the roadmap now
states the exact separating inequality. Documentation (93), process tests
(38), whitespace and preservation checks passed.

At 11:05:24 UTC a fresh `/root/actual_seed_research_reset` began a **20-minute**
meta-plan investigation, scratch `/tmp/pi-m4-actual-seed-reset-20261127/`.
It must reassess the comparison route's relevance to V and test at most one
materially different claim using the initialized seed, identifying exactly
which archived countermodel lacks its proposed resource. Its endpoint is a
discriminating claim/test or a precise negative outcome and changed next
question, not another name for actual selection. No unfinished result is
accepted. V/C_odd/global covering and M4 remain open; work continues.

**Ordered reciprocity and exact affine updates — 2026-11-27 UTC:** the
polynomial/source checkpoint is local commit
`73dd5cae0f7799b35aa5c75bd7027b43360c899d`. Its full/focused reviews,
checks and post-commit necessity/preservation inspection passed. At inspection
the branch was four ahead of its remote-tracking reference, index empty and
task-owned tree clean; this run issued no push or PR. All 17 protected and
11 unrelated hashes still matched the preservation snapshot.

The 20-minute reset begun at 11:05:24 UTC completed by 11:21:27 UTC with
no surviving actual-seed claim. Its ordered-sum inversion collision and
failed half-shift sign rule are retained in the
[mathematical assessment](m4-language-auxiliaries.md#ordered-reciprocity-retains-an-unestimated-carry-correlation).
Parent replay passed 160 exact checks. Independent `/root/generating_review`
found two missing domains: define the finite sum beyond coprime pairs, and
require canonical inverse units at odd q. Both were repaired in immutable v2;
the requested pairwise-versus-actual-statistic clarification was also applied.
Focused review passed with actual-history selection and richer consumers open.

At 11:23:57 UTC the same research worker began a distinct **15-minute**
one-step affine-update test, completing at 11:32:59 UTC in
`/tmp/pi-m4-affine-reciprocity-test-20261127/`. It derives the exact weighted
carry remainder, including reduction and endpoint terms. A synthetic pair
using actual A(1), with matching old/scaled sums and denominator reduction,
has different output sums and opposite floor parity. Arbitrary finite raw
2-adic agreement is possible, without a uniform height bound. No actual past
is retained by that pair. Classical reciprocity moves the missing information
to a numerator-dependent sum or selected lift; no telescoping consumer follows.
Parent unchanged-copy replay passed 78 exact checks, with an identical receipt
and all seven originals preserved. The primary classical formula was inspected
in text and its rendered page; no full source-proof audit is claimed.
Independent affine paper review by `/root/generating_review` completed with
no defect or improvement; its actual-history estimate remains explicitly open.
Final five-path integration review by `/root/logarithmic_source_review`
completed with no new finding; earlier domain/scope repairs remain integrated.
Documentation (93), process tests (38), whitespace and preservation checks
passed. No Lean, audit, pin or dependency changed.

At 11:33:11 UTC a fresh-context `/root/exact_function_recovery` began a
**20-minute** meta-plan inquiry, deadline 11:53:11 UTC, scratch
`/tmp/pi-m4-exact-function-recovery-20261127/`. It tests at most two precise
implications using the exact finite rational function or logarithmic period
against an entire eventually restricted carry language. It must distinguish
the archived raw homogenization, natural-boundary and source-complexity
failures. The endpoint is a discriminating claim/test or a precise changed
question, not a renamed selection hypothesis. No unfinished result is adopted.
C_odd, V, global covering and M4 remain open; work continues.

**Finite algebraic and tail profiles — 2026-11-27 UTC:** the
ordered-reciprocity checkpoint is local commit
`f09cf5d382d16078118f97659d5cceb67ed872ef`. Reviews, validation, exact
staging and post-commit necessity/preservation checks passed. At inspection
the branch was five ahead of its remote-tracking reference, index empty and
task-owned tree clean; this run issued no push or PR.

The 20-minute exact-function reset begun at 11:33:11 UTC completed at
11:48:35 UTC. It proves the [finite algebraic-family obstruction](m4-language-auxiliaries.md#finite-algebraic-profiles-do-not-follow-from-a-restricted-language)
and the periodic-carry F countertest. Its constant-tail extension deliberately
retains an edge-identity hypothesis: infinitely many samples alone do not
give an identity for a transcendental expression. Parent unchanged-copy
replay passed 492 exact synthetic checks with an identical receipt and all
five original artifacts preserved. No actual digit or phase was computed.

At 11:46:36 UTC the parent began a separate **10-minute** repair of that
sampled-tail gap, freezing the packet at 11:51:34 UTC. The full Laplace
remainder and an uncancelled complex pole force divergent tail coefficients;
convergent algebraic Puiseux coefficients cannot match them to every order.
This proves eventual nonvanishing and supplies the previously missing edge
identities for the specified finite profiles. The 136 exact coefficient
checks verify normalization only; the universal argument is a paper proof.
The primary Puiseux statement was read, including its finite negative-power
convention. Its full classical proof was not audited or formalized.

Independent `/root/generating_review` reviewed both packets and the focused
repair. D1 corrected the consumer's algebraic remainder to include its
rational tail term; I1 retained the missing source paragraph in a supplement.
Both are resolved in immutable v2. The language-to-profile implication is
still unsupported, and further profile classification without a consumer is
suspended. The result supplies no C_odd/V or M4 acceptance.
Final five-path integration review by `/root/logarithmic_source_review`
completed with no new finding and the language-to-profile gap retained.
Documentation (93), process tests (38), whitespace and preservation checks
passed; no Lean build was repeated for unchanged Lean files.

At 11:59:04 UTC a fresh-context `/root/language_consumer_recovery` began a
**20-minute** inquiry, deadline 12:19:04 UTC, scratch
`/tmp/pi-m4-language-consumer-recovery-20261127/`. It seeks at most two exact
positive consumers of eventual language restriction using the initialized
BBP period, with a discriminating test against the archives. The first
question tests a path-sensitive integral/auxiliary inequality; no finite
state-profile assumption or unfinished result is adopted. No new Lean or
trust boundary changed. C_odd, V, global covering and M4 remain open.

**Polynomial telescopes and integer-path inquiry — 2026-11-27 UTC:** the
finite-profile checkpoint is local commit
`7b7f83589bb3e9c85932a4a250460e1079b933b3`. Required reviews, checks,
exact staging and post-commit necessity/preservation inspection passed.
At inspection the index was empty, task-owned tree clean and branch six
ahead of its remote-tracking reference. This run issued no push or PR.

The language-consumer recovery begun at 11:59:04 UTC completed at 12:15:52
UTC, within its 20-minute bound. It found no positive visitation consumer.
The one new diagnostic rules out a uniform scalar polynomial telescope of
the odd-carry indicator; the surviving linear weights return the known period.
Parent replay passed 380 synthetic checks with identical receipt and five
preserved originals. Independent paper review and focused D1/I1 repair passed:
the even-carry sign factor equals 1, and the prospective integer-path contract
starts at N>=1. Authoritative scratch report is
`/tmp/pi-m4-language-consumer-clarification-20261127/report-v2.md`.
This completed diagnostic awaits combined production integration; no new
visitation claim or unfinished integer-cut result is adopted.

At 12:17:58 UTC the worker began a distinct **15-minute** inquiry, deadline
12:32:58 UTC, scratch `/tmp/pi-m4-integer-path-cut-test-20261127/`.
The endpoint is one explicit symbolic integer cut retaining the actual
numerator with a proved separating sign, or a precisely scoped obstruction
to the tested cut family. Merely reformulating the path as an integer program
does not qualify. The inquiry retains coordinate rounding, redundant carry
increments, and the distinction between exact and modular seed cancellation;
it does no actual phase/digit census. C_odd, V and M4 remain open.

That inquiry completed at 12:28:29 UTC, within its bound. It proves a limited
single-projection obstruction and retains modularly resonant pairs as a
genuine exception, with exact open residual windows. An exact-A changed-entry
family defeats all non-coordinate single projections; a changed-forcing
positive fixture confirms that pair cuts can separate. No actual initialized
sign was obtained. Parent unchanged-copy replay passed 4,136 synthetic checks,
with identical receipt and all five originals preserved. Independent paper
review by `/root/generating_review` completed with no D/I item; Q1 retains
the actual residual-window estimate. Combined five-path production review by
`/root/logarithmic_source_review` completed with no new D/I item and that
estimate retained open. Documentation (93), process tests (38), whitespace
and preservation checks passed. No new kernel result or M4 acceptance is
claimed; unchanged Lean files did not require a repeated build.

At 12:34:56 UTC the same worker began a distinct **20-minute** inquiry,
deadline 12:54:56 UTC, scratch
`/tmp/pi-m4-coupled-resonant-cuts-20261127/`. It tests simultaneous rounded
resonant pairs, explicitly outside the preceding single-projection family.
The endpoint is an actual initialized incompatibility certificate, or an
exact characterization and a discriminating countertest identifying what
coupling adds and still lacks. It tests at most two hypotheses, preserves
the actual numerator in the target, and does no phase/digit census or generic
solver expansion. No unfinished claim is adopted. C_odd, V and M4 remain open.

**Coupled-cycle extension inquiry — 2026-11-27 UTC:** the polynomial and
single-projection checkpoint is local commit
`ed9c0d96679cf1ee4c197e8ca12be6074fa7d8d8`. Required reviews, checks,
exact staging and post-commit necessity/preservation inspection passed.
At inspection the branch was seven ahead of its remote-tracking reference,
index empty and task-owned tree clean; this run issued no push or PR.

At 12:45:45 UTC a fresh-context `/root/actual_cycle_recovery` began a
**20-minute** inquiry, deadline 13:05:45 UTC, scratch
`/tmp/pi-m4-actual-cycle-recovery-20261127/`. It tests at most two explicit
extensions of the coupled mechanism, beginning with an order-scaled version
of the candidate finite triangle at the single next archived anchor. The
coupled report remains unreviewed input until its separate criticism is
complete; no unfinished conclusion is adopted. The endpoint is a symbolic
actual-A family with a proved separating sign, a refuted concrete extension,
or a worked new question with its exact missing bridge. No actual numerator,
initialized states or digit census is evaluated. C_odd, V and M4 remain open.

The coupled inquiry completed at 12:48:25 UTC, within its bound. Its signed
graph argument retains the actual lattice lift after real interval
intersection. At the single authorized forcing-only recurrence anchor N=1,
q=15, h=5, all pairs pass but one triangle has circulation -1, explaining
the already known finite escape. A supplied modulus check shows the method
has no pair at the known h=15 escape for q=765765. Parent unchanged-copy
replay passed 6,889 exact checks, identical receipt and six preserved
originals. Independent paper review completed with no D/I finding; Q1 retains
arbitrarily late incompatibility or prescribed lattice exclusion.

The extension inquiry completed at 12:52:35 UTC, within its bound. One
explicit proposed universal stencil, (1,1+3*tau_N,1+4*tau_N), fails at
actual N=2,q=4095,tau=3: all three pair projections pass with zero circulation.
An exact overlap and reduced changed-entry sampled-cell witness explain the
failure. No other triangle or omitted intermediate carries were evaluated.
Parent unchanged-copy replay passed with identical receipt and all eight
originals preserved. Separate paper review by `/root/generating_review`
completed with no D/I item; Q1 retains other cycles, actual lattice placement
and an eventual variant allowing exceptional anchors. Full five-path
integration review by `/root/logarithmic_source_review` completed with no
new D/I item and that late estimate retained open. Documentation (93),
process tests (38), whitespace and preservation checks passed. These are
not new arbitrary-late or kernel results; unchanged Lean was not rebuilt.

At 12:50:18 UTC a fresh-context `/root/bbp_sum_source_recovery` began a
**20-minute** primary-source/mechanism inquiry, deadline 13:10:18 UTC,
scratch `/tmp/pi-m4-bbp-sum-source-recovery-20261127/`. It examines at most
two precise estimates for reciprocal/exponential sums and maps their objects,
averaging variables and ranges to the initialized full BBP prefix. The
endpoint is an applicable source/consumer or a worked failed transfer and
changed question, not a generic bibliography or seed-averaged estimate.
No unfinished source claim is adopted. C_odd, V and M4 remain open.

**Reciprocal sums and a finite-ring inquiry — 2026-11-27 UTC:** the
coupled-cycle checkpoint is local commit
`02efb999a5d24a8588cd120636590984d1f14079`. Required reviews, checks,
exact staging and post-commit necessity/preservation inspection passed.
At inspection the branch was eight ahead of its remote-tracking reference,
index empty and task-owned tree clean. This run issued no push or PR.

The two-source inquiry completed at 12:57:04 UTC, within its bound.
Denominator clearing does not yield modular inverses; an exact auxiliary
modulus repairs that algebra but preserves the full cumulative BBP phase.
Its individual inverse phases instead align at each fixed frequency, with
an explicit harmonic error bound. The inspected source estimate has the
wrong averaging statistic and an unavailable length range. The second source
gives existential bad moduli, not control of the selected BBP sequence.
Parent replay passed 3,612 exact checks with identical output and 15 original
evidence files preserved; the unrelated Swift rendering cache is excluded.
Both primary PDFs were opened and all five retained source pages visually
inspected. Neither full external proof was independently audited.
Separate review and focused D1 repair completed: source comparability is
written as comparability, not asymptotic equivalence. Q1 retains the missing
time-prefix cancellation estimate. Authoritative v2 is
`/tmp/pi-m4-bbp-sum-source-clarification-20261127/report-v2.md`.
This completed assessment awaits production integration; no V result follows.

At 13:02:24 UTC `/root/bbp_sum_source_recovery` began a distinct
**20-minute** finite-ring inquiry, deadline 13:22:24 UTC, scratch
`/tmp/pi-m4-finite-ring-cocycle-20261127/`. It tests whether the actual
rational skew recurrence admits a rational conjugacy of uniformly bounded
degree usable on the initialized short prefix. The endpoint is such a
consumer or a proved complexity/pole obstruction, with function-field
identities distinguished from evaluation at poles and from total finite-ring
maps. At most two claims and six declared primes are tested; no actual
digits or phases are evaluated. No unfinished claim is adopted. V/M4 remain open.

The finite-ring inquiry completed at 13:16:08 UTC, within its bound. The
unique rational conjugacy has exact pole counts asymptotic to 5p/8. Canonical
finite parts solve the evaluation issue with a polynomial of degree p-3.
Split-prime prefixes are regular, but residue r_0=0 alone does not imply
finite part C(0)=0. The inspected completion/conductor bound is vacuous.
Parent replay passed 618 exact checks with identical output and 15 evidence
files preserved; both primary PDFs and all four retained source page images
were inspected. Deep Fourier/ramification proofs were not audited in full.
Separate review found no defect; I1 (real-comparison sign) and I2 (finite-part
domain) were resolved in immutable v2 and focused review. Q1 retains the
selected short-prefix estimate; the original Q2 constant question was then
addressed separately, not retroactively treated as proved in that packet.

At 13:13:30 UTC `/root/finite_log_constant` began a **12-minute** question,
deadline 13:25:30 UTC: prove or refute C(0)=0 for all split primes p>5,
using the finite-log reduction. It completed at 13:20:23 UTC with a paper
proof. The exact root filter and finite-log four-term identity prove the
vanishing without a p-adic infinite-series substitution. Parent replay
passed the supplied exact algebra and only the six already declared primes,
with identical output and all five original files preserved. Independent
`/root/finite_log_independent_review` completed at 13:25:58 UTC with no D/I
finding; its Q1 retains short-prefix cancellation. The result is paper
mathematics, not a new Lean theorem or visitation estimate. Its sealed
packet is `/tmp/pi-m4-finite-log-constant-20261127/`.

At 13:25:31 UTC `/root/bbp_sum_source_recovery` began a new **20-minute**
consumer inquiry, deadline 13:45:31 UTC, scratch
`/tmp/pi-m4-split-prefix-consumer-20261127/`. It tests at most two exact
uses of the vanishing constant and residue geometry for the selected short
prefix, first a low-complexity restricted representation with quantified
degree/error. Global bounds cannot be applied to that prefix without a
separate argument. The endpoint is an applicable estimate or worked failed
transfer and changed question. No new prime sampling, actual digit/phase
census or unfinished claim is adopted. V/M4 remain open.

Full five-path integration review completed at 13:33:13 UTC with no defect;
its one source-discrepancy clarification passed focused review at 13:34:34
UTC. The actual selected-prefix estimate remains open. Documentation (93),
process tests (38), whitespace and protected/unrelated preservation checks
passed. This checkpoint records paper results only; unchanged Lean was not
rebuilt. Research continues through the separate consumer inquiry.

**Restricted-prefix consumers and a fresh reset — 2026-11-27 UTC:** the
finite-field checkpoint is local commit
`8938b680031fcb878481d915871eec734e6760dd`. Its reviews, checks, exact
staging and post-commit necessity/preservation inspection passed. The index
was empty and task-owned tree clean; the branch was nine ahead of its
remote-tracking reference. This run issued no push or PR.

The short-prefix inquiry completed at 13:35:46 UTC, within its bound.
Its two tested mechanisms retain exact/approximate representations as
different questions and distinguish termwise Taylor error from collective
cancellation. Parent read the complete paper/checker and replayed 937 exact
algebra checks, with identical receipt and all five original files preserved.
Separate paper review completed at 13:39:50 UTC, with no defect. I1--I2
were resolved in immutable v3: the modular approximation needs a uniform
margin as T grows, and a field representative changes by a multiple of p.
Q1 retains the selected-prefix estimate, including moving starts and collective
cancellation outside these obstructions. No new visitation claim is adopted.

At 13:32:35 UTC a fresh-context `/root/m4_unused_structure_reset` began a
**20-minute** meta-plan discovery pass, deadline 13:52:35 UTC, scratch
`/tmp/pi-m4-unused-structure-reset-20261127/`. It seeks at most two materially
different uses of BBP-specific structure with an actual pointwise consumer,
starting with an exact test of a possible nonlinear period constraint.
The failure inventory explicitly excludes another linear alternate state,
null gauge, generic completion or unconsumed classification. The endpoint is
a worked candidate or failed transfer with its first missing implication.
No actual digit/phase census or unfinished candidate is adopted. V/M4 remain open.

The restricted-prefix checkpoint's full integration review completed at
13:45:26 UTC with no new D/I item. Its actual selected time-sum estimate
remains open. Documentation (93), process tests (38), whitespace and
preservation checks passed. No Lean change or rebuild; the ongoing
nonlinear-period inquiry remains outside this reviewed result.

**Quadratic-period enclosure and primitive cost — 2026-11-27 UTC:** the
restricted-prefix checkpoint is local commit
`fa00e24728bda3d391c16f8cf9dc6f4018e395ef`. Its reviews, checks, exact
staging and post-commit scope/blob/preservation inspection passed. The index
was empty and task-owned tree clean; the branch was ten ahead of its
remote-tracking reference. This run issued no push or PR.

The fresh reset completed at 13:46:21 UTC, within its bound. It tested a
separate pi-squared BBP series as a costed scalar enclosure and a mixed
quadratic period's leading-tail cancellation. Same-cutoff comparison,
canonical-floor terms and the avoiding model's lost hypotheses remain explicit.
Parent read the report/checker and replayed the exact-fraction checks with
identical receipt and all four original files preserved. Independent paper
review completed at 13:54:39 UTC with no defect. I1--I2 were resolved in v2:
use theta_n=y_(n+1) in the floor paragraph and distinguish the Cauchy square
from termwise squaring. Q1 retains actual placement; Q2 retains varying
quadratic costs and possible factorization. No visitation conclusion follows.

At 13:51:32 UTC `/root/m4_unused_structure_reset` began a **20-minute**
follow-up, deadline 14:11:32 UTC, scratch
`/tmp/pi-m4-primitive-quadratic-cost-20261127/`. Its one question is whether
varying primitive integer combinations of the actual linear and quadratic
prefixes can reduce the cost of the same-cutoff enclosure. It tests an exact
prime-product divisor of the displayed primitive quadratic's leading
coefficient, then charges the actual scale and inverse-branch derivative.
Primitive content and possible factorization are separate issues. The
endpoint is a proved cost statement with its actual consumer limits, or a
counterexample; no height bound alone is treated as phase separation. The
preceding packet completed separate paper review; this follow-up supplies no
adopted result before its own completion and review. V/M4 remain open.

The primitive-cost inquiry completed at 14:01:33 UTC within its bound.
Its exact odd divisor survives varying primitive coefficients, zero residual
and content removal; complete height, factorization and normalized root error
remain separate. Parent replay passed with identical receipt and four preserved
originals. Independent paper review completed at 14:06:20 UTC with no defect;
I1 was resolved in immutable v2 by distinguishing scaled and normalized branch
coordinates. Q1 retains coupled accuracy/height; Q2 retains actual placement.

Using the observed clock baseline 14:02:38 UTC, the parent undertook a
**10-minute** rational-root consumer test, deadline 14:12:38 UTC, scratch
`/tmp/pi-m4-quadratic-root-consumer-20261127/`. It completed at 14:04:32 UTC.
An exact parametrization puts every rational point of the actual two-sided
enclosure on the selected positive branch of some primitive quadratic. Its
residual still contains the unknown distance to that point. Exact checks
passed on 96 rational stand-ins, including 32 positive-branch and 16 zero
boundary cases. Separate `/root/finite_log_independent_review` criticism
completed at 14:06:23 UTC with no D/I item; Q1 retains joint height and
placement control. No universal root-cost impossibility or visit is inferred.

At its first clock reading, 14:09:46 UTC, fresh-context
`/root/m4_higher_rank_consumer` began a **20-minute** qualitative-dynamics
consumer inquiry, deadline 14:29:46 UTC, scratch
`/tmp/pi-m4-higher-rank-consumer-20261127/`. It assesses at most one primary
closed-set/nonlacunary-semigroup theorem and one actual prime-7 transfer.
The test asks whether an additional multiplicative invariance of the actual
omega-limit set follows, retaining floors, initialization and real defects.
An irrational initial point does not automatically put an irrational point
in its omega-limit set; the source consumer must handle that distinction.
No p-adic congruence is treated as a real matching estimate. The endpoint
is an applicable qualitative bridge or a worked failed transfer with the
exact remaining premise. No unfinished result is adopted; V/M4 remain open.

The combined quadratic-family integration review completed at 14:17:20 UTC
with no new D/I item. Coupled complete height/accuracy and actual forbidden-set
placement remain open. Documentation (93), process tests (38), whitespace and
preservation checks passed. Unchanged Lean was not rebuilt. The qualitative
prime-transfer inquiry is excluded from this reviewed mathematical result.

The quadratic-family checkpoint is local commit
`fb800d8d599295c0cb76d3d865eab3516b47e894`, parent `fa00e247`.
Exact staged scope/diff/blobs, working/staged whitespace and post-commit
necessity/preservation inspection passed. The index was empty and task-owned
tree clean; the branch was eleven ahead of its remote-tracking reference.
This run issued no push or PR. The checkpoint leaves V/M4 open.

The qualitative-dynamics inquiry completed at 14:20:18 UTC within its bound.
Its sealed report is `/tmp/pi-m4-higher-rank-consumer-20261127/report-v1.md`.
Parent read its full argument/checker, inspected the primary theorem's printed
pages 47--48 as text and rendered images, and replayed the unchanged checker:
35 exact checks, identical receipt, eleven original packet files preserved.
Independent paper review is pending; no new mathematical conclusion is adopted
before that review. Its remaining proposed premise is arbitrary late-index
real matching, not a p-adic congruence.

At 14:25:12 UTC the same generator began a **20-minute** follow-up, deadline
14:45:12 UTC, scratch `/tmp/pi-m4-off-index-matching-20261127/`. It tests all
fixed finite lag choices, including negative lags and adaptive signs, then
at most one unbounded index rule supplied by the extraction. The endpoint is
a rigorously allowed/excluded class with the actual initialized block/tail
terms retained, or a surviving precise estimate; finite tests cannot supply V.
The original sealed packet remains unchanged and under separate criticism.

Independent `/root/generating_review` completed the qualitative-consumer
paper review at 14:27:37 UTC, within its 15-minute bound. No D/I item was
found; Q1 retains the complete arbitrary late-index real matching premise.
It reconstructed the rational-only and finite-limit-set cases, source
contract, quantifier equivalence, exact block/tail identities and limsup
obstruction. Source dependencies earlier than the two inspected pages were
not fully audited. Production integration is pending; V/M4 remain open.

At 14:27:45 UTC `/root/m4_exact_structure_reset` began a **20-minute**
fresh-context discovery pass, deadline 14:47:45 UTC, scratch
`/tmp/pi-m4-exact-structure-reset-20261127/`. Its question is whether the
exact low-degree rational forcing or initialized period has a useful
feature lost by the recorded nondense countermodels. It must choose one
candidate and perform a discriminating calculation, retaining the first
unproved bridge. It excludes the current index-matching work, repeated
Borel/monodromy, quadratic and finite-field classifications, and numerical
digit/prime censuses. No unfinished result is adopted.

The index-rule inquiry completed at 14:35:15 UTC within its bound. The
finite-lag and compressed-index exclusions retain adaptive signs, negative
lags and positive limsup bounds. Return-conditioned fiber coverage is a
separate unproved sufficient condition, not refuted by those bounds. The
fixed-prime moment model applies at P={7}, distinguishing valuation classes
from the exact defect values and finite-pole forcing. Parent replay passed
43 checks, identical receipt and five preserved originals. Independent
paper review completed at 14:40:42 UTC, with no D/I item; Q1 retains the
real estimate at selected returns. Production integration remains pending.

The exact-structure reset completed at 14:38:59 UTC. It uses the exact
rational coefficient ratio to eliminate the homogeneous mode, retaining an
integer rounding defect with primitive coefficients of order n^6. Its
Bezout certificate bounds content independently of n; actual irrationality
forces normalized residual spikes. The two avoiding comparisons keep exact
A but lose the zero fractional seed and rational raw samples. Suspend the
proposed local small-error consumer: no actual avoidance estimate follows.

Parent found an evidence-label error in the sealed checker: zero was among
its purported synthetic seeds, so it computed actual initialized floors
for n<24. The immutable repair completed at 14:41:26 UTC within a five-minute
bound, removing only that seed and recording the historical error. Parent
unchanged-copy replay passed 2,769 checks, identical receipt, and preserved
all five original plus six repaired files. Independent paper review completed
at 14:44:32 UTC, resolving D1 with no new defect or improvement. Q1 retains
the missing avoidance-to-small-residual implication; the mathematical claims
were unchanged. Full combined integration and repository checks are pending.

Full six-path integration review completed at 14:52:34 UTC. Historical D1
remains resolved. I1 was resolved by calling the canonical-floor terms an
integer contribution, not floor(R_sigma); the remaining fractional-part
combination need not lie in [0,1). Q1 retains real matching/return selection,
and Q2 retains the missing avoidance-to-small-residual implication.
Documentation (93), process tests (38), whitespace and preservation checks
passed. Unchanged Lean was not rebuilt. Later source research is excluded
from this checkpoint, which leaves V/M4 open.

The qualitative-density/exact-carry checkpoint is local commit
`d78b31e70a254bf90f192e676f14c79c0e713010`, parent `fb800d8d`.
Exact staging and post-commit scope/blob/necessity/preservation inspection
passed. The index was empty and task-owned tree clean; the branch was twelve
ahead of its remote-tracking reference. This run issued no push or PR.

From 14:48:26 to 14:52:51 UTC, within a **20-minute** bound ending 15:08:26,
`/root/m4_recurrence_source_consumer` tested one direct arithmetic source for
the exact rational recurrence. Scratch report:
`/tmp/pi-m4-recurrence-source-consumer-20261127/report.md`. No applicable
visitation contract was found. Luca's publisher abstract concerns prime
support; the full theorem/PDF was unavailable, so no full theorem application
is asserted. Elementary comparison with the already reviewed denominator
rate shows that the advertised output supplies no new placement information.
Independent review completed at 14:58:56 UTC with no D/I item; Q1 retains
actual numerator placement. Parent checked the complete report and all four
manifest-bound hashes. No numerical or Lean checker was required. The
unsuccessful bounded search is not a literature-wide impossibility claim.

At 15:00:53 UTC `/root/m4_nonlocal_avoidance_reset` began a **20-minute**
fresh-context backward investigation, deadline 15:20:53 UTC, scratch
`/tmp/pi-m4-nonlocal-avoidance-reset-20261127/`. It starts from permanent
omission of a fixed word/interval and seeks one nonlocal consequence using
both exact rational forcing and the actual rational zero initialization.
The discriminating test must separate the known changed-seed and analytic
moment models, retain the first unsupported step, and avoid another scalar
height/divisibility reformulation. No unfinished result is adopted.

That inquiry completed at 15:15:29 UTC. It found no new initialized
avoidance consequence. Its explicit uniform rational automaton telescope
class loses phase dependence; the displayed discounted enlargement returns
only the known period and state endpoints. Parent unchanged-copy replay
passed with identical evidence and five preserved originals. Independent
paper review completed at 15:21:31 UTC; I1 requested the full endpoint sum
and separate C=0 case. An immutable clarification completed at 15:21:18 UTC,
and focused review at 15:22:31 resolved I1. Q1 retains a new restriction
on the actual selected path. These are paper arguments, not Lean proofs.
Full production integration remains pending.

At 15:32:01 UTC `/root/m4_nonlocal_avoidance_reset` began a **20-minute**
inequality inquiry, deadline 15:52:01 UTC, scratch
`/tmp/pi-m4-zero-entry-inequality-20261127/`. It tests one discounted
quadratic distance from an exact-forcing even-carry comparison, preserving
the actual zero-entry difference. The discriminator is whether an even-branch
sign inequality can accumulate from that known boundary. Eventual even carries
are only a weaker test: C_odd and V remain open. A changed-seed comparison
must retain its lost hypotheses explicitly. No unfinished claim is adopted.

The source/automaton six-path integration review ran 15:39:55--15:42:38 UTC
within twelve minutes, with no defects. I1's endpoint correction remains
resolved. I2 clarified that freely chosen scalar boundaries may contain A;
the classification removes phase/entry dependence, not every appearance of
A. The immutable paper v3 and production delta passed focused review at
15:44:01 UTC within six minutes. Q1 retains an actual selected-path
restriction; Q2 retains numerator placement. All 62 revised-manifest files
matched. Documentation (93), process tests (38), whitespace and preservation
checks passed; unchanged Lean was not rebuilt. The unfinished inequality
inquiry was excluded. This checkpoint leaves V, C_odd and M4 open.

The boundary/source checkpoint is local commit
`dace798dd2c1fd77a766f89b063629afb9125b7e`, parent `d78b31e7`.
Exact staging and post-commit scope/blob/necessity/preservation inspection
passed. The index was empty and task-owned tree clean; the branch was
thirteen ahead of its remote-tracking reference. This run issued no push or PR.

At 15:40:47 UTC `/root/m4_joint_structure_discovery` began a **20-minute**
fresh-context meta-plan pass, deadline 16:00:47 UTC, scratch
`/tmp/pi-m4-joint-structure-discovery-20261127/`. It seeks one mechanism
using both rational initialization and exact finite-pole forcing. Its chosen
test compares the real capacity gain of a long avoiding block against the
arithmetic cost of growing multitime determinants, retaining all floor terms.
This tests whether joint cancellation changes the scale, rather than repeating
fixed-order signs or scalar potentials. No unfinished claim is adopted.

The zero-entry inequality inquiry completed at 15:44:58 UTC within its bound.
The un-tilted square has valid even-branch nonincrease but no negative boundary;
the fixed tilt has the actual negative boundary but a positive increment
239/245760 in an exact-A changed-seed even-tail model. The arbitrary-threshold
identity retains the full finite past. Near-zero irrational comparison seeds
also retain the boundary sign while losing rational initialization. Suspend
this tilt; a new actual low-even contribution bound and late boundary remain
unproved. Parent unchanged-copy replay passed with identical evidence and five
preserved originals, without actual orbit or ceiling evaluation.

Independent paper review ran 15:46:29--15:48:57 UTC within ten minutes.
No defect was found; I1's explicit N>=1 domain was resolved in a separately
inspected immutable clarification. Q1 retains the actual late boundary and
low-even contribution. Full production integration remains pending; these
paper diagnostics do not discharge C_odd or V.

The determinant discovery completed at 15:56:53 UTC within its bound.
Parent read its complete report and checker and replayed a copy changing
only the receipt destination. All sixteen synthetic fixtures passed with
identical receipt and five original files preserved. Its proposed arithmetic
gain and capacity countertest are under independent review; no unfinished
claim is adopted here.

At 16:00:00 UTC the same worker began one **15-minute** follow-up,
deadline 16:15:00 UTC, scratch
`/tmp/pi-m4-hankel-linear-horizon-20261127/`. The question is whether the
original countertest's very late start leaves a viable linear-horizon case.
The proposed discriminator shifts the periodic pulse away from the endpoints,
controls its least singular value, and approximates an exact-forcing comparison
by a coprime numerator on the actual denominator grid. It must prove canonical
cell stability and distinguish exact denominator from the actual numerator.
This is a test of the remaining scale issue, not a new visitation claim.

Independent Hankel paper review ran 15:58:13--16:01:06 UTC within ten
minutes, found no defects, and resolved I1 by explicitly fixing the carry
block in the affine-state identity. Q1 retains nonvanishing and global
subquadratic denominator growth; Q2 retains actual-history decay. The critic
reconstructed both the rank-one arithmetic bound and finite-block countertest,
including its large-start restriction and lost actual entry/denominator.
The linear-horizon follow-up was excluded. Full production integration remains
pending; no conditional estimate was promoted to a visitation result.

The linear-horizon follow-up completed at 16:06:08 UTC within its bound.
It retains the exact actual reduced entry denominator and m=N, but chooses
a different coprime numerator. A shifted pulse and operator norm estimates
give avoiding canonical cells and determinant magnitude >34^(-N). The
finite threshold follows from the retained denominator rate 6N+o(N), an
elementary coprime-interval count and log256<6. The actual selected numerator
and full determinant-denominator estimate remain absent. Parent replay
changed only the receipt destination, passed thirteen synthetic fixtures
with identical receipt, and preserved five originals. No actual denominators
or phases were evaluated.

Independent paper review ran 16:07:05--16:09:24 UTC within ten minutes,
with no D/I item. Q1 retains actual-history decay, Q2 the complete arithmetic
contract. The prior denominator theorem remains a paper input, not a fresh
source-proof or Lean audit. Combined production integration is pending.

Full six-path integration review ran 16:12:10--16:15:24 UTC within fifteen
minutes. The quadratic-domain and fixed-carry clarifications remain resolved;
there were no new D/I items. Q1 retains the late boundary/low-even contribution,
Q2 the complete determinant arithmetic, and Q3 actual-history decay. All 79
manifest-bound files matched. Documentation (93), process tests (38), whitespace
and preservation checks passed; unchanged Lean was not rebuilt. The unfinished
selected-numerator inquiry was excluded; C_odd/V/M4 remain open.

At 16:09:14 UTC `/root/m4_selected_numerator_discovery` began a **20-minute**
fresh-context inquiry, deadline 16:29:14 UTC, scratch
`/tmp/pi-m4-selected-numerator-discovery-20261127/`. Its initial discriminator
tests backward exact recurrence with earlier odd-denominator grids, asking
whether arithmetic ancestry supplies a real-position estimate beyond unique
reconstruction of the zero-initialized point. Reversible CRT or a renamed
initial condition alone would not advance the target. No unfinished claim
is adopted; this research continues beyond the reviewed checkpoint. During
the cycle it moved to a quantitative coefficient-function perturbation test,
subject to the archived null-gauge and finite-prefix limitations.

The inequality/Hankel checkpoint is local commit
`0a213cc0588dbd2fc0bf0eae28c13451e2286a12`, parent `dace798d`.
Exact staging and post-commit scope/blob/necessity/preservation inspection
passed. The index was empty and task-owned tree clean; the branch was
fourteen ahead of its remote-tracking reference. This run issued no push or PR.

The selected-numerator discovery completed at 16:26:43 UTC within its bound.
Ancestry and coefficient perturbation returned archived reconstruction/transport
gaps and were not adopted as new results. The distinct reset-limit test yields
an explicit R sufficient for V, but requires exceptional N^(-2) returns to 1/3
with scale coverage. A direct measure argument gives generic exact-A visiting
comparisons failing R, without refuting it for pi. Moving centers leave only
the original phase identity. Parent unchanged-copy replay passed 80 synthetic
checks, identical receipt and five preserved originals. Independent review ran
16:28:12--16:30:20 UTC within ten minutes with no D/I item; actual fine returns
and moving-center residual placement remain open.

After a preliminary three-query source screen, a five-minute assessment ran
16:22:09--16:25:04 UTC, deadline 16:27:09. The Fuchsian holonomic paper's
discrete density passage has a linear-largest-phase hypothesis, excluding
direct application to the exponential phase here. Both relevant PDF pages
were inspected as text and images using the existing Swift renderer after
unavailable Poppler/default-Python tools; nothing was installed. Independent
review ran 16:25:47--16:27:21 UTC within six minutes with no D/I item. The
full source proof was not audited. Both bounded outcomes leave V/M4 open;
full production integration is pending.

Full integration review ran 16:40:24--16:42:46 UTC within twelve minutes,
with no D/I item and all three mathematical questions retained open. The
frozen five-path scope and complete capture are in
`/tmp/pi-m4-reset-source-review-20261127/`. Documentation (93), process
tests (38), whitespace and preservation checks passed; no Lean changed.

**Next discovery cycle, twenty minutes from the worker's first clock:**
fresh-context `/root/m4_history_interaction_reset` owns scratch
`/tmp/pi-m4-history-interaction-reset-20261127/`. It seeks one interaction
between exact rational-function forcing and the full initialized history
that the changed-numerator countermodels lose. The endpoint is a concrete
discriminating claim/test or an honest failed bridge, not a list of methods
or another denominator-only classification. The parent continues the pending
reset/source integration independently; no unfinished candidate is adopted.

The reset/source checkpoint is local commit
`13192550d5c9e6e47ce4bc412f396cb4473315e6`, parent `0a213cc0`.
Exact staging and post-commit scope/blob/necessity inspection passed at
16:45:02 UTC, with empty index, clean task-owned tree and all protected and
unrelated hashes preserved. The branch was fifteen ahead of its remote-tracking
reference; this run issued no push or PR. The fresh discovery started at
16:39:12 UTC with deadline 16:59:12. Its first history annihilator reduced to
the known telescope and was suspended; the changed test concerns a
multiplicative history identity and its zero-start boundary. No claim is adopted.

The fresh history inquiry completed at 16:54:07 UTC. Its product factors
exactly into the final phase difference divided by e(A(0))-1, on the stated
nonzero-intermediate domain; the initial zero contributes no further term.
The pi-phase lift exposes the unknown carry sign, which absolute values
discard. This is failure of one proposed mechanism, not a general product
obstruction or a new sufficient visitation estimate. Parent unchanged-copy
replay matched all synthetic evidence and preserved four originals. Separate
paper review ran 16:55:09--16:56:35 UTC within six minutes, with no D/I item
and actual signed history control retained open. Full packet:
`/tmp/pi-m4-history-interaction-reset-20261127/`; the
[review receipt](agy-reports/m4-continuation-review.md#initialized-multiplicative-history-test--2026-11-27-utc)
owns evidence limits. No actual future phases or new Lean results were obtained.

**Changed source-led question, 16:54:25--17:14:25 UTC:**
`/root/m4_rational_base_connection` owns
`/tmp/pi-m4-rational-base-connection-20261127/`. Seek a proved rational-base
orbit-exclusion mechanism using rational initialization, then test whether its
integer-divisibility argument survives exact BBP denominator clearing and a
multiple-branch forbidden-word language. The endpoint is one exact source
contract and discriminating transfer check, not a broad survey or an assumed
analogy. No source result is adopted while this inquiry is running.

The rational-base assessment completed at 17:02:24 UTC. Its singleton-residue
termination proof requires a fixed positive integer divisible by every q^n;
the changing BBP forcing and carry branches supply no such invariant.
Moreover floor(lambda) is integral for every real lambda, so this mechanism
does not exploit rationality of the raw seed. Parent unchanged-copy replay
passed 31 checks and preserved 23 top-level originals. The original packet
has no saved stdout receipt; no byte-identity comparison is claimed. Parent
read the selected primary source statement/proof as text; its PDF could not
be inspected visually. The [transfer assessment](m4-rational-forcing.md#a-rational-base-termination-proof-loses-its-fixed-integer)
retains the exact failure and source limits. Independent review is pending.

Independent source/paper review ran 17:07:28--17:08:38 UTC within six
minutes, with no D/I item. The actual branch/divisibility implication and
rational-seed distinction remain open. It verified the source contract,
BBP index offset and all retained originals; full integration is pending.

**Next changed representation, 17:07:39--17:27:39 UTC:**
fresh-context `/root/m4_euclidean_history_discovery` owns
`/tmp/pi-m4-euclidean-history-discovery-20261127/`. Seek one Euclidean or
matrix update retaining the actual canonical numerator and supplying a sign
or interval constraint. A complete encoding of the unknown numerator, the
archived Dedekind scalar correlation, or ordinary Padé/period shadowing is
not a sufficient endpoint. Reject such recodings early; no candidate is adopted.

The Euclidean inquiry stopped its candidate early, completing at 17:14:07 UTC.
Its [exact matrix update](m4-language-auxiliaries.md#a-local-euclidean-matrix-factor-does-not-select-carry-parity)
admits a synthetic collision: identical local triangular factor, denominator
and input matrix modulo 16, with opposite carry parity. This rejects only that
local consumer; the actual history and its denominator are not preserved.
Parent unchanged-copy replay matched 10,030 synthetic updates and two fixtures,
preserving six originals. The worker corrected one pre-delivery notation typo;
independent review ran 17:15:13--17:16:57 UTC within six minutes, verified the
correction and found no remaining D/I item. Actual-history selection stays open.

The next fresh inquiry, 17:14:18--17:34:18 UTC,
`/root/m4_direct_pi_discovery`, changes
from BBP numerators to a direct characterization of pi and the ordinary
hexadecimal orbit. Scratch ownership is
`/tmp/pi-m4-direct-pi-discovery-20261127/`.
It tests one geometric or trigonometric mechanism against exact modulo-one
precision and the selected lacunary indices. No unfinished claim is adopted.

Full five-path integration review ran 17:19:54--17:21:26 UTC within twelve
minutes, with no D/I item. A parent clarification explicitly retaining the
source's conditional Z-number hypotheses passed focused review at
17:23:07--17:23:10 UTC. All four mathematical questions remain open.
Frozen scope, complete captures and delta are in
`/tmp/pi-m4-history-source-matrix-review-20261127/`. Documentation (93),
process tests (38), whitespace and preservation checks passed; no Lean changed.

The history/source/matrix checkpoint is local commit
`5d25c54657f24df90c5513f9966e095f91408158`, parent `13192550`.
Post-commit scope/blob/necessity inspection passed at 17:26:16 UTC with
empty index, clean task-owned tree and all 28 preservation hashes matched.
The branch was sixteen ahead of its remote-tracking reference; no push or PR.

The direct-pi inquiry completed at 17:22:44 UTC. Its
[disk-count dissection](m4-transforms-and-periods.md#disk-count-dissection-cancels-the-area-coefficient)
cancels the area coefficient exactly. Fixed-shell asymptotics retain an
uncontrolled absolute tail and selected lacunary phases. This rejects the
tested consumer, not every geometric method. Parent source verification ran
17:26:49--17:32:38 UTC within six minutes; unchanged-copy replay passed with
identical output and three preserved originals. Independent paper/source
review ran 17:32:58--17:35:52 UTC within six minutes, with no D/I item and
uncancelled phase control retained open. Full integration remains pending.
No new Lean result or visitation premise is supplied.

**Next discovery bound, 17:34:30--17:59:30 UTC:** fresh-context
`/root/m4_initialized_arithmetic_reset` owns only
`/tmp/pi-m4-initialized-arithmetic-reset-20261127/`. Test whether exact
rational forcing together with prescribed rational initialization gives
a new arithmetic constraint on long avoiding carry histories. Rational-seed
equivalence and small-type interpolation were matched to archived failures
and suspended before redevelopment. The remaining discovery question concerns
congruence-preserving integer-valued functions; inheritance by canonical
floors is an unproved premise, not an available theorem. No unfinished claim
is adopted. V/M4 remain open and research continues.

Disk-count full integration review ran 17:40:24--17:41:54 UTC within ten
minutes, with no D/I item and uncancelled phase control retained open. The
frozen four-path scope and complete capture are in
`/tmp/pi-m4-disk-integration-review-20261127/`. Documentation (93), process
tests (38), whitespace and all preservation checks passed; no Lean changed.

The disk-count checkpoint is local commit
`ac9688f7bea43233bc45f7ee4bfc51474dd43750`, parent `5d25c546`.
Post-commit scope/blob/necessity inspection passed at 17:44:08 UTC, with
empty index, clean task-owned tree and all 28 preservation hashes matched.
The branch was seventeen ahead of its remote-tracking reference; no push or PR.

The arithmetic-reset discovery completed early at 17:47:21 UTC. Its
[higher-order concordance source](m4-generating-functions.md#higher-order-concordance-needs-a-new-arithmetic-hypothesis)
allows greater analytic growth but requires new integer congruences. Even
eventual first-order concordance of actual floors would force constant
carries; a continuous carry-tail extension to Z_2 would force periodicity.
Neither restriction follows from word avoidance. A synthetic rational-zero
comparison loses exact A and the reflected-zero anchor. Parent source and
algebra verification ran 17:48:37--17:49:46 UTC within five minutes; the
unchanged checker replay matched its output and preserved seven originals.

Independent paper/source review ran 17:50:05--17:53:54 UTC within six
minutes, including focused clarification inspection. No defect was found;
two wording improvements were implemented in an immutable addendum: the
checker certifies only the threshold comparison with 22/7, and odd denominators
are asserted at integer arguments. The new arithmetic implication from
actual avoidance remains open. Full production integration is pending; no
new Lean or visitation result is supplied.

**Changed source-led discovery, 17:51:37--18:16:37 UTC:**
`/root/m4_contracted_rotation_connection` owns
`/tmp/pi-m4-contracted-rotation-connection-20261127/`. Compare a proved
algebraic-parameter contracted-rotation theorem with exact reversed BBP
branches, preserving time dependence, branch selection and initialization.
The parent and worker are testing an autonomous inverse selector, including
its rational-partition special case. No unfinished source application or
selector theorem is adopted. V/M4 remain open and research continues.

Concordance full integration review ran 18:00:11--18:02:02 UTC within ten
minutes, with no defect, both source wording items resolved and the actual
avoidance implication retained open. A parent correction to the handoff's
stale opening pointer passed focused review at 18:03:45--18:07:14 UTC; its
two wording/anchor improvements were implemented and verified. The full
captures and deltas are in `/tmp/pi-m4-concordance-integration-review-20261127/`.
Documentation (93), process tests (38), whitespace and preservation checks
passed; no Lean changed.

The contracted-rotation worker completed at 18:03:59 UTC before its bound.
Its frozen packet awaits parent replay/source assessment and independent
review; no mathematical claim is adopted yet. A thirty-minute follow-up from
its own first clock, `/root/m4_global_inverse_history`, owns only
`/tmp/pi-m4-global-inverse-history-20261127/`. It investigates full inverse
history ordering with exact A and the zero root, with reassessment by fifteen
minutes. A translated survivor set or a different selected history is not a
visitation estimate. This is ongoing discovery, not M4 acceptance.

The concordance/navigation checkpoint is local commit
`ff5a5dbc7e63fa234062420abd3957f05afe9668`, parent `ac9688f7`.
Post-commit scope/blob/necessity inspection passed at 18:09:26 UTC, with
empty index, clean task-owned tree and all 28 preservation hashes matched.
The branch was eighteen ahead; no push or PR.

The [contracted-inverse assessment](m4-language-auxiliaries.md#contracted-inverses-do-not-yet-select-the-actual-history)
passed parent verification at 18:09:38--18:15:20 UTC within eight minutes.
Unchanged replay matched output and preserved sixteen originals. Independent
paper/source review ran 18:15:40--18:18:42 UTC within six minutes; no defect,
one finite-breakpoint wording improvement, and two selection/consumer questions
retained open. The immutable clarification passed focused review at
18:20:22--18:20:28 UTC. No source application to actual avoidance was obtained.

The [global inverse-history inquiry](m4-language-auxiliaries.md#full-inverse-order-does-not-isolate-the-zero-seed)
ran 18:08:04--18:26:02 UTC within thirty minutes, with reassessment at
18:10:15. It found an exact-A greedy failure, the essential odd-denominator
uniqueness filter, and conditional common-hole rational competitors matching
finite local data. Parent verification ran 18:26:29--18:27:52 within eight
minutes; unchanged replay matched 4,848 assertions and preserved 31 originals.
One worker real-bound failure was corrected and retained separately. Parent
clarification preserves asymptotic denominator growth for each fixed seed;
only exact profiles and uniform-in-family bounds are lost. Independent paper
review ran 18:28:15--18:31:18 UTC within six minutes, with no defect and two
wording improvements: identify the times in the finite count, and distinguish
unwrapped from normalized states. Both are implemented in an immutable
clarification and the production scope. Actual-history regularity remains
open; no new Lean or visitation result is claimed.

**Changed mechanism, 18:19:16--18:44:16 UTC:** fresh-context
`/root/m4_fresh_mechanism_reset` owns only
`/tmp/pi-m4-fresh-mechanism-reset-20261127/`. It tests AGM/Landen approximants
with exact algebraic initialization, accounting for degree, height and
conjugates before any digit-avoidance inference. Reassessment at 18:30:02
changed the test from a crude full norm to successive relative traces.
Unfinished claims are excluded from adoption; this is continued discovery,
not M4 acceptance.

Inverse-assessment full integration review ran 18:34:41--18:38:28 UTC
within ten minutes; no defect, all prior wording items verified, and the
selection/consumer obligations retained open. Its sole new improvement,
explicit circle sums and differences, passed focused review at
18:39:34--18:39:44 UTC. Exact scope and complete captures are retained in
`/tmp/pi-m4-inverse-integration-review-20261127/`. Documentation (93),
process tests (38), whitespace and preservation checks passed; no Lean changed.

The inverse-assessment checkpoint is local commit
`116f072de39aa7c291749e6f9b8bc2bfb053705b`, parent `ff5a5dbc`.
Post-commit scope/blob/necessity inspection passed at 18:43:27 UTC, with
empty index, clean task-owned tree and all 28 preservation hashes matched.
The branch was nineteen ahead; no push or PR.

The AGM discovery completed at 18:40:21 UTC within its 18:44:16 bound.
Its immutable final packet uses `agm-` filenames in
`/tmp/pi-m4-fresh-mechanism-reset-20261127/`. The assigned directory had
contained a historical Gaussian packet; two overwritten scratch files were
recovered exactly, and all seven original manifest hashes independently
matched after restoration. Old evidence is excluded from the AGM packet.
No repository file was affected by that collision. Future scratch ownership
must use a verified new path, not assume a date-based name is unused.

Parent source/arithmetic verification ran 18:37:33--18:44:37 UTC within ten
minutes. The unchanged checker replay matched 773 finite exact checks with
empty stderr and the final inventory preserved. An immutable correction
makes the initial D/U ratio comparison non-strict at m=1; its final strict
bound and trace conclusions are unchanged. Independent paper/source review
by `/root/agm_unit_review` began at 18:45:54 UTC, with a ten-minute bound.
No new Lean or visitation estimate is claimed; production integration awaits
that review. The compensated-double-trace follow-up uses a separate verified
new scratch directory and remains excluded from adoption.

The first AGM paper review completed at 18:49:48 UTC within its bound.
One earlier ratio defect was verified corrected; one residual-domain
clarification was implemented. Actual window visits and the full analytic
source audit remain open. A broader restoration check at 19:10:46 verified
all 28 scratch hashes from the historical integration inventory; its sole
nonmatching evidence entry was a production document changed by subsequent
reviewed work. No additional scratch loss was found in those inventories.

The compensated-F inquiry ran 18:46:07--18:57:24 UTC within fifteen minutes,
reassessed at 18:53:15. Parent verification completed at 19:04:51 within its
eight-minute bound; unchanged replay passed 132 exact checks with eleven
originals preserved. Independent paper review ran 19:05:10--19:08:10 within
eight minutes: no new defect or improvement, with interval placement and
source dependencies retained open. The smaller-field correction improves
precision by a polynomial factor but loses the former full window.

The exact-relative-norm Newton inquiry ran 18:59:02--19:07:40 UTC within
twelve minutes, reassessed at 19:04:02. It repairs that window loss, reduces
the ambient degree and has an explicit O(m) absolute Weil-height bound.
Parent verification began 19:10:27 with an eight-minute bound; unchanged
replay at 19:10:46 passed 200 checks and preserved seven originals. Independent
review ran 19:10:16--19:13:24 within the assigned 19:20:00 deadline; no defect
or improvement. Nonzero norm residuals, source limits and interval placement
remain explicit. No further approximation iteration was authorized by this
worker scope or adopted as the next research direction.

The selected-root inquiry ran 18:56:53--19:12:10 UTC within twenty minutes,
reassessed at 19:05:49. It proves at paper level that the tower has two real
embeddings and gives an exact norm-sign interval count. Its coefficient
recursions hold for arbitrary candidate words; the needed positive count is
unproved. The algebraic seed perturbation realizes arbitrary individual
finite windows while losing exact initialization and possibly conjugate
bounds; no fixed nondense model is obtained. Parent replay at 19:15:19 passed
143 exact checks and preserved seven originals. Independent review ran
19:13:12--19:16:22 within ten minutes, with no new defect or improvement and
the sign-count/source obligations retained open. The
[mathematical owner](m4-approximation-interfaces.md#agm-units-smaller-fields-and-the-missing-interval-estimate)
and [review evidence](agy-reports/m4-continuation-review.md#agm-approximations-and-selected-root-signs--2026-11-27-utc)
retain the exact distinctions; changed-file integration review is pending.

Fresh discovery continues in `/tmp/pi-m4-post-agm-discovery-20261127-1914/`,
with a twenty-minute bound from the worker's first clock and reassessment
within ten minutes. It seeks a different implication from actual permanent
avoidance, retaining initialized BBP structure lost by existing models.
Approximation acceleration without a visitation consumer is suspended.
V/M4 and even infinitely many odd actual carries remain open.

AGM full integration review ran 19:21:52--19:26:20 UTC within twelve
minutes, reassessed at 19:25:54. No new defect or improvement; the earlier
ratio correction and residual domains were verified in production. Actual
sign counts, conditional nonzero residuals and source-audit limits remain
explicit. The exact four-path diff and all 81 bound files matched; all 28
protected/unrelated hashes matched. Documentation (93), process tests (38)
and whitespace checks passed. No Lean changed. Complete evidence is in
`/tmp/pi-m4-agm-integration-review-20261127-1922/`.

The AGM checkpoint is local commit
`70666670dc9a017fad0fb77f0c13a8c6981340dc`, parent `116f072d`.
Post-commit scope/blob/necessity inspection passed at 19:29:22 UTC; index
empty, task-owned tree clean and all 28 preservation hashes matched. The
upstream tracking ref had moved to `116f072d` at 19:27:44, with reflog reason
"update by push"; this agent did not perform that push. The new AGM commit
is one ahead and remains local. No PR was opened.

The fresh discovery worker's actual bound is 19:14:55--19:34:55 UTC;
reassessment at 19:23:28 found no surviving new implication. A proposed
finite-entry test was matched to the existing generating-functions owner;
only genuinely changed word/quantifier consequences remain under inspection.
The parity-to-rigidity implication is still unproved. A separate parent
source screen from 19:22:25, bounded by 19:32:25, matched the exact Bourgain
short-sum application already recorded in the transform-phase owner and
stopped that duplicate. It supplies no new result.

A distinct fresh-context backward discovery pass,
`/root/m4_backward_structure_reset`, owns only
`/tmp/pi-m4-backward-structure-reset-20261127-1929/`, with twenty minutes
from its first clock and reassessment within ten. It excludes the active
carry-congruence branch and seeks a new exact-period constraint from permanent
avoidance. Unfinished claims are excluded from adoption. Research continues;
none of these checkpoints is M4 acceptance or a stopping condition.

The post-AGM worker completed at 19:31:51 UTC within its bound. Its retained
result is a word/quantifier extension of the old finite-entry sieve, together
with the elementary radius-one obstruction to the parity shortcut; no new
sufficient visitation implication survived. Parent replay at 19:33:19 passed
2,586 synthetic exact assertions and preserved six originals. Independent
review ran 19:33:13--19:34:58 within six minutes: no defect, one implemented
open-cylinder clarification, and the same-numerator/continuation obligations
retained open. The [owner extension](m4-generating-functions.md#every-finite-word-can-retain-the-dyadic-entry-precision)
is pending full changed-file review.

The fresh backward worker began at 19:27:48 UTC, with deadline 19:47:48 and
reassessment at 19:36:48. Its prime-power column decomposition and normality
source application are unfinished and excluded from adoption. The parent
recent-source screen ran 19:35:04--19:37:28 within ten minutes. It matched
the September 2026 logarithmic determinant to the exact previously assessed
commit and all four source blobs; no changed hypothesis or new consumer was
found. The preprint's theorem and external Lean scope remain unadopted here.
A handoff navigation pointer now makes that prior source assessment easier
to locate. Research continues under the unchanged V contract.

The column report froze at 19:42:01 UTC within its twenty-minute bound;
the worker's final unchanged replay finished at 19:43:27. Parent replay at
19:45:00 passed 1,208 exact synthetic checks, with five originals preserved.
Source pages and paper algebra were independently inspected by the parent
by 19:51 within eight minutes. Separate paper review completed at 19:48:53,
reassessed at 19:48:30; its initial clock was lost in compaction and only
the first recovered 19:47:02 and conservative 19:54 target are certified.
No defects or required improvements were found. Actual correlations,
uniform early visits and the insertion test's missing consumer remain open.
The [column assessment](m4-fourier-windows.md#normal-prime-power-columns-do-not-supply-a-sum-estimate)
and [review record](agy-reports/m4-continuation-review.md#prime-power-column-source-test--2026-11-27-utc)
retain the source and evidence limits. Neither this nor the finite-word
extension moves the checked proof frontier. Full integration is pending.

Two distinct follow-ups were assigned before integration: an eighteen-minute
uniform-window cost test, reassessing within nine minutes, and a twenty-two
minute fresh initialized-history investigation, reassessing within eleven.
Their bounds run from each worker's first clock. The former must test the
usable growing cutoff, not merely fixed-sum normality; the latter seeks a
constraint linking the same actual numerator across indices. Both own only
new scratch directories and their unfinished claims are excluded from adoption.
The parent continues M4; no local research bound is a stopping condition.

Full integration review of the finite-word and column checkpoint ran
19:54:16--19:56:41 UTC within twelve minutes, reassessed at 19:56:24.
No new defect or improvement; the prior open-cylinder clarification was
verified in production. The exact five-path diff, all 52 bound files and
28 preservation hashes matched. All same-history, analytic-continuation,
correlation and uniform-visit obligations remain open. Documentation (93),
process tests (38), and whitespace checks passed; no Lean changed.
Complete scope, validation and review capture are retained in
`/tmp/pi-m4-word-column-integration-20261127-1957/`. Research continues.

The finite-word/column checkpoint is local commit
`b98f4a458b4aa871301b09990b364a4997e32640`, parent `70666670`.
Post-commit scope/blob/necessity inspection at 19:59:46 UTC passed: exactly
five owned paths, empty index, owned tree clean and all 28 preservation
hashes matched. At that inspection it was two ahead of upstream `116f072d`.
This agent did not push or open a PR.

The uniform-column worker ran 19:50:29--20:03:07 UTC within eighteen
minutes, reassessing at 19:59:17. Its exact top-17 unit test succeeds for
all cutoffs and indices in the stated domains, but scaled orbit pieces
remain at most seven terms and denominator clearing loses the selected
unscaled branch. Parent replay passed 87,596 exact checks at 20:05:42;
paper reconstruction completed at 20:06:44 within nine minutes. Independent
review ran 20:07:10--20:10:04, reassessed 20:09:28, with no D/I and joint
visits/inverse-branch questions retained. The
[owner](m4-fourier-windows.md#the-unit-test-succeeds-but-the-available-orbit-pieces-stay-short)
states the partition-bound limit without claiming an actual discrepancy bound.

A parent source screen ran 19:55:31--20:01 within nine minutes after a
preliminary search. It inspected the September 2026 two-Stoneham-sum and
localized-logarithm claims and Vandehey's original short-sum statement.
Their fixed-parameter and sparse-insertion conditions do not supply the
actual uniform transfer. Review ran 20:03:03--20:06:17 within nine minutes;
no mathematical defect, one implemented serialization clarification, and
signed-sum/uniformity questions remain. Exact source bytes were preserved
separately during review; no external Lean proof was built or imported.

The initialized-history worker ran 19:50:47--20:06:59 within twenty-two
minutes, reassessed at 20:01:15. Its exact five-valuation permits two coherent
changed seeds preserving every forward denominator, while losing zero and
floors. A new source consequence makes each bounded fixed-support, fixed-hole,
fixed-threshold seed family finite. Actual avoidance has not supplied an
infinite such family. Parent replay passed 41,747 exact checks at 20:09:49;
reconstruction finished 20:11:15 within ten minutes. Review ran
20:11:34--20:15:02, reassessed 20:14:39, with no D/I. The
[profile](m4-generating-functions.md#coherent-seeds-can-preserve-every-forward-denominator)
and [common-hole](m4-generating-functions.md#fixed-odd-prime-support-limits-a-common-hole-family)
sections retain separate hypotheses. Full integration remains pending;
[review evidence](agy-reports/m4-continuation-review.md#column-unit-survival-and-profile-rigidity--2026-11-27-utc)
owns all dispositions and source limits.

Fresh-context `/root/post_profile_mechanism_reset` was assigned a twenty-minute
discovery bound from its first clock, reassessing within ten. It seeks a
different actual-period or initialized-history implication, with an archive
screen and a discriminating test, excluding more profile/approximation
refinements without a real-visitation consumer. Its unfinished claims are
excluded from adoption. No checked theorem or acceptance status has changed;
the parent continues the authorized M4 investigation.

The full unit/profile integration review ran 20:20:35--20:26:34 UTC within
twelve minutes, reassessing at 20:25:29. It caught one summary quantifier
defect: common-hole finiteness needs a bounded seed family, since integer
translates otherwise give a counterexample. It also requested an explicit
nonempty interval. Both repairs passed focused review at 20:28:45--20:29:31
within six minutes, reassessed at 20:29:21; no new findings. The prior source
serialization clarification remains verified. Exact initial scope, repair,
91-entry manifest and complete captures are retained in
`/tmp/pi-m4-unit-profile-integration-20261127-2020/`; all 28 preservation
hashes matched. Documentation (93), process tests (38), and whitespace passed,
with affected documentation/whitespace rerun after repair. No Lean changed.
All visit, branch, bounded-family and uniformity obligations remain open.

## M4 continuation: period division and point counting — 2026-11-27 UTC

The column-unit/profile checkpoint is local commit
`3f354d516832eb5970402696a61607cd193bb5c5`. Post-commit scope and blob checks
passed, with empty index, clean owned paths and all 17 protected plus 11
unrelated hashes preserved. The branch was three ahead of upstream
`116f072de39aa7c291749e6f9b8bc2bfb053705b` at inspection. This run made no
push or PR. The checkpoint does not complete M4.

Fresh discovery ran 20:12:20--20:28:41 UTC with a 20:32:20 deadline and
20:21:40 reassessment. [Period division and point counting](m4-generating-functions.md#period-division-does-not-create-a-common-hole)
supplied two scoped negative discriminators. Division does not propagate
avoidance to a suitable common-hole family. The actual rational BBP samples
have only logarithmic density in arithmetic height, compatible with the
Pila--Wilkie bound; retaining the fractional graph violates o-minimality,
while freeing the integer coordinate removes the transcendental remainder.
No positive visitation mechanism survived. A finite fixture initially missed
H(1/4,2)=4; the repaired result and failure are retained.

Parent assessment ran 20:36:33--20:37:55 within nine minutes. The unchanged
checker passed 257,126 exact tests with identical stdout and empty stderr;
all nine worker artifacts and thirteen inputs matched. Parent and separate
reviewer visually inspected original source pages 2--5. Paper review ran
20:38:15--20:42:49 within ten minutes, reassessing at 20:41:58: no defect or
actionable improvement; witness construction, raw-graph applicability and
pi-specific division propagation remain open. Full evidence/dispositions are
in the [review record](agy-reports/m4-continuation-review.md#period-division-and-point-counting--2026-11-27-utc).
No source proof or new Lean result is certified by these checks.

The next fresh-context pass seeks genuinely new arithmetic witnesses from
actual word avoidance, with a 22-minute bound from its first clock. A distinct
18-minute inquiry tests fixed-cutoff normality using the newly proved unit
property and sparse late insertions. This can remove a limited conditional
rung only; uniform visits before the approximation cutoff remain necessary.
Unfinished worker claims are excluded from adoption. Research continues.

## M4 continuation: fixed finite column normality — 2026-11-27 UTC

A distinct 18-minute inquiry ran 20:39:33--20:52:37 UTC, reassessing at
20:47:49 before its midpoint. The [fixed finite column argument](m4-fourier-windows.md#every-fixed-finite-column-sum-is-normal)
now proves on paper that every fixed actual T_M, M>=6, is 16-normal.
Global unit survival gives at most s_M homogeneous pieces per conductor
level; their weighted discrepancy costs sum geometrically. The resulting
bound tends to zero for fixed M. Real tail control and rational-affine
normality preservation transfer it to the actual finite signed sum without
assuming normality is additive. No new Lean theorem is claimed.

Parent read/reconstructed the proof and source displays, then replayed the
103,494 exact structural checks unchanged: exit zero, identical stdout,
empty stderr, all 18 worker artifacts preserved. Parent assessment completed
20:54:20 within its nine-minute bound starting 20:53:46. Independent paper
review ran 20:54:42--21:00:57 within twelve minutes, reassessing at 21:00:02;
no defect or corrective improvement. The [review record](agy-reports/m4-continuation-review.md#fixed-finite-column-normality--2026-11-27-utc)
retains every source/evidence limit and the two open questions.

This closes a limited paper rung, not V. The same estimate grows when the
cutoff and averaging horizon are comparable, while the guaranteed pi-transfer
window has that scale. Uniform early unscaled visits and inverse-branch
control remain missing. Fresh-context research now tests the exact connections
between short pieces rather than summing their errors independently, with a
20-minute bound from its first clock. Unfinished results remain excluded from
adoption; M4 and odd-carry infinitude remain open.

## M4 continuation: symbolic witness domains — 2026-11-27 UTC

Fresh-context discovery ran 20:35:42--20:51:09 UTC within 22 minutes,
reassessing at 20:46:15. It dropped fixed-window algebraic amplification as
already covered, then [tested symbolic pumping and finite tail edits](m4-generating-functions.md#symbolic-pumping-produces-the-wrong-arithmetic-witnesses).
A hypothetical nonperiodic missing-word path does produce new rational
periodic phases, but realizing them as BBP seeds requires irrational values.
Their repunit denominators also escape every fixed finite prime set. Finite
legal swaps retaining the actual tail instead produce infinitely many bounded
dyadic seeds with a common hole, conditional on V failure. Their unbounded
powers-of-two denominators defeat every single fixed rationally scaled odd
localization. No infinite admissible edit with the required arithmetic was
constructed; no positive V mechanism survived.

Parent replay at 20:53:00 passed 9,268 exact synthetic checks unchanged.
Assessment completed 20:57:23 within nine minutes. One fractional-prefix
versus full-period domain ambiguity was clarified in a separate immutable
addendum, preserving the original report and checker. Independent review ran
20:57:43--21:02:44 within ten minutes, reassessing at 21:01:50: earlier
all-15/coset defects and the domain repair verified; one fixed-slope family
clarification implemented, awaiting integration review. The [full dispositions](agy-reports/m4-continuation-review.md#symbolic-pumping-and-seed-domains--2026-11-27-utc)
retain the distinction between same-session criticism and independent review.
No actual pi phases or new Lean declarations were computed. The missing
infinite-edit construction, V/M4 and odd-carry infinitude remain open.

## M4 continuation: finite-normality integration review — 2026-11-27 UTC

The exact five-path integration received complete independent Codex review
21:07:58--21:15:36 UTC, reassessing at 21:12:15 within twelve minutes.
No new blocking defect was found. The pumping family clarification was
verified; one handoff clarification made the fixed odd support and family
quantifier explicit. Focused review 21:18:26--21:18:58 within six minutes
verified that repair with no new findings. All original mathematical
questions remain open. The [complete dispositions](agy-reports/m4-continuation-review.md#finite-normality-witnesses-and-point-count-integration--2026-11-27-utc)
retain immutable captures, manifests, preserved inputs and evidence limits.
Documentation (93) and whitespace passed after the repair; process (38)
remains the earlier unchanged-code result. No Lean or dependency changed.
The user-requested provenance search and separate joint-branch investigation
are excluded from this review. These internal checkpoints do not accept M4.

## M4 continuation: fixed-column provenance search — 2026-11-27 UTC

At the user's request, an independent literature lane ran 21:24:26--21:35:48
UTC within fifteen minutes, reporting at 21:30. It recorded 30 web queries,
five GitHub searches and primary-source inspections; the parent separately
searched the pinned Mathlib and inspected public Lean statements, definitions
and proof bodies. The [comparison](m4-fourier-windows.md#prior-work-and-existing-lean-machinery-for-the-fixed-column-result)
found no exact earlier T_M statement or Lean specialization. This is not an
originality determination. The argument developed here applies established
methods; a gap closed in this project is not thereby a literature open problem.

Anderson's general certificate theorem gives the qualitative conclusion after
our BBP-specific denominator proof. Its general Lean criterion, orbit estimate
and dilation theorem are source-visible; their external dependency chain was
not rebuilt or audited. Closely related signed same-prime and distinct-prime
BBP results have different hypotheses. Classical Bailey--Crandall estimates
remain the original argument's inputs. Parent inspected the certificate's two
theorem pages and signed-sum theorem page visually. A separate Codex source
review ran 21:32:47--21:38:50 within eight minutes, reassessing at 21:36:01:
no defect; missing normality definitions supplied and checked; one Kano base
hypothesis clarification implemented. The [complete record](agy-reports/m4-continuation-review.md#fixed-column-provenance-and-lean-search--2026-11-27-utc)
retains all evidence limits and dispositions. No external human review or
project Lean proof is claimed. The user received the search reports and links.

The user identified that checking classical ingredients had not included an
early search for this exact result and nearby generalizations. The
[meta-plan checkpoint](meta-proof-plan.md#prior-work-when-a-direction-changes)
now requires bounded early prior-work searches for materially new directions,
and exact-statement checks before originality language. Small refinements can
reuse an existing source map. The user approved retaining this for future use.
Fixed-M formalization has no assigned date; the early-visit bridge remains
the central mathematical gap. V/M4 remains open and research continues.

## M4 continuation: projected histories and the zero branch — 2026-11-27 UTC

The 20-minute inquiry begun 21:02:01 froze at 21:16:53, reassessing at 21:10:46.
It supplied the [exact integer branch and three restricted tests](m4-fourier-windows.md#the-zero-branch-and-what-the-scaled-projection-loses).
Complete projected histories admit changed rational seeds with arbitrarily
long early avoidance, although every fixed comparison period is normal. The
actual zero branch has a finite integer recurrence, but its target-cell
existence inequality remains unproved. A unique 137-pole prevents deletion of
the scaled-integral part of a 17-step block. Rounded forcing shadows the early
window but does not tend to zero; its static-period tail fails to vanish.
These tests do not refute V or rule out early visits of the actual branch.

Parent read the full report/checker and replayed it unchanged at 21:33:27:
exit zero, identical stdout, empty stderr, 53,682 structural checks with no
actual pi phase or initialized-prefix census. Assessment finished within nine
minutes. A literal raw-state closeness error was repaired by a separate
integer-centering addendum, preserving the original artifacts. Independent
review ran 21:35:38--21:38:36 within ten minutes, reassessing at completion:
that defect verified resolved; the distinction between raw lattice and
fractional finite grid is implemented for integration verification. The
[full review](agy-reports/m4-continuation-review.md#integer-branch-and-projection-tests--2026-11-27-utc)
retains every premise and open consumer. No Lean declaration changed. A new
bounded inquiry is testing structure that retains the full forcing and zero
anchor; unfinished results remain outside adoption.


### Provenance/branch integration review completed — 2026-11-27 UTC

The exact five-path production review completed at 21:59:45 UTC with no new
defect or improvement. Earlier centering, grid and Kano clarifications were
verified; all 91 evidence identities matched. The full cycle, retained early-visit,
source/Lean and originality limits, receipt clarification and read-only Git
procedure deviation are recorded in the [continuation review](agy-reports/m4-continuation-review.md#provenance-branch-and-prior-work-checkpoint-integration--2026-11-27-utc).
The meta-plan now retains the user's early prior-work checkpoint. This local
intermediate checkpoint does not complete M4; the signed-tail comparison and
actual visit investigation continue separately.


### Signed-tail windows and the simpler-prefix test — 2026-11-27 UTC

The bounded actual-tail investigation ran21:39:37–21:50:37 UTC, before its
21:57:37 endpoint. It proved a nonzero periodic leading coefficient for
16^L*(pi-T_(8L+6)), a sharp ordinary horizon on that family, and selected
integer-centered circular windows ending near L+(2-epsilon)log_16 L.
The exact forcing and zero entry were preserved; no visit was inferred.
The parent read the complete proof/checker, reconstructed the infinite bounds
and replayed148027 structural checks unchanged. Separate Codex review completed
21:57:48 with no D/I; Q1 retained the moving-window visit gap, and Q2 asked
whether the new window improved the full rational-prefix alternative.

The comparison cycle ran21:54:41–22:01:39, before22:06:41. Its exact centered
identity resolves Q2 for the present proposal: cutoff, full-prefix, pi and
driven phases have the same selected-window limit sets and fixed finite-frequency
averages. Existing ordinary prefix shadowing already reaches that scale at every
anchor, and its first rational correction reaches3log_16 L. The selected anchors
are exactly affine-geometric after fixing k modulo34, but their actual rational
phases cannot satisfy a fixed-order linear recurrence rational in the geometric
index: cumulative recurrence denominators grow logarithmically as O(t^2), while
the archived odd-prime denominator bound grows as a positive multiple of16^(34t).
The existing PNT dependency remains explicit. Parent replay passed5983 structural
checks; separate review completed22:07:38, no D/I, retaining actual phase placement.

The [mathematical owner](m4-fourier-windows.md#signed-cutoff-tails-and-their-full-prefix-comparison)
and [review record](agy-reports/m4-continuation-review.md#signed-tail-and-full-prefix-comparison--2026-11-27-utc)
retain proofs, packet identities and limits. Pure tail-window refinement is
suspended until a distinct visit consumer is supplied. A brief five-query
logarithmic/missing-digit source screen found no changed bridge beyond the
archived pointwise/whole-embedding gap; it is not counted as mathematical
progress. Its exact limits are in `/tmp/pi-m4-log-missing-digit-screen-20261127-2158/`.
A fresh-context critique now tests actual phase consumers and the strongest
simpler alternatives. M4, actual odd-carry infinitude and V remain open.


### Regular remote publication authorized — 2026-11-27 UTC

The user requested pushes every15 minutes during active work and at milestones,
results or new research directions. This is now a standing repository instruction,
with execution details in the [publication workflow](proof-workflow.md#regular-remote-publication);
the current prompt and handoff supersede their old no-push wording. Existing
review and validation gates remain, and pending research is not marked complete.
The five reviewed commits through `10cf104d9ece5467a0b49aa91885fa9a361e4957`
were pushed normally to `origin/feature/m4-universal-visitation`; the remote hash
was verified with `git ls-remote` (push result b08788, verification80fb88).
No PR was opened and unrelated working-tree material remained local.

Both the tail-comparison integration and prospective publication policy passed
separate exact-scope reviews. The applied composition passed93-document,
38-process-test and whitespace checks at22:19:07 UTC. Final publication receipts
follow in the same records; no Lean declarations or dependencies changed.
The next mathematical probe tests whether fixed-depth short differences retain
an exponential denominator in the actual initialized recurrence, including all
new forcing terms. A fresh critic supplied a candidate argument; it is not yet
independently checked or adopted as a theorem.


Publication receipt,2026-11-27 22:20:58 UTC: ordinary push completed and
`git ls-remote` verified `b5a6f2c1705102942e7c46b68a61ffb05bb9ac16` on
`origin/feature/m4-universal-visitation` (push b7a0ab, verification c48f7e).
The seven-path commit includes the reviewed tail comparison and durable regular
publication instruction. Post-commit scope/blobs, empty index, owned clean tree,
17 protected files and11 unrelated-file hashes were verified; necessity inspection
found no required simplification. No PR was opened. This receipt is an operational
record for the next checkpoint; confirm live state after restart.

### Actual short differences and prime activation — 2026-11-27 UTC

The fresh-context critique supplied an elementary gcd estimate and a fixed-depth
test for ordinary differencing. The parent reconstructed it and proved a uniform
extension to depth at most n^(1/2-eta), with total positive shift at most delta*n,
for fixed 0<eta<1/2 and 0<delta<1. The actual reduced denominator still has
logarithm at least 2(1-delta)n-o(n). The common large-prime interval keeps every
new forcing term integral at the surviving old poles. The existing PNT in the
progression 1 modulo 4 remains a paper input. This is a denominator bound, not
a character-sum or visitation bound; the stated operator regime is essential.

The cycle began 22:22:49 and froze 22:26:22, before its 22:34:49 endpoint.
Its unchanged structural replay passed 83,923 checks, with identical output and
empty stderr. No actual prefix, pi value, digit or carry was computed. The
parent also repaired the critic's singleton activation identity: two primes
can enter at once, so the exact complement subtracts their sum. Centered CRT
coefficients need not individually be large; the full joint conductor remains.
Separate Codex review completed 22:30:16: the repair was verified, no new defect
was found, and a fixed-frequency corollary was accepted for integration.
The [mathematical owner](m4-crt-phase.md#short-ordinary-differences-retain-an-exponential-denominator)
and [full review record](agy-reports/m4-continuation-review.md#actual-short-difference-paper-review--2026-11-27-utc)
retain the exact statement, proof, evidence identities and limitations.

The preliminary smooth-modulus source screen did not identify an estimate for
the coupled activated-prime product at the actual initialized numerator. It is
not an exhaustive audit or a proof input. The next source-fit question is whether
an available incomplete-sum theorem can handle both the surviving exponential
denominator and its dependent complement. V, odd-carry infinitude and M4 remain
open; no Lean declarations changed.

Remote synchronization was verified at 22:27:20 and again after compaction at
22:37 UTC: the branch still matched `b5a6f2c1705102942e7c46b68a61ffb05bb9ac16`
(latest verification result 21de24). There were no new ready commits; this
write-up was still awaiting integration review. The post-compaction check was
later than the 22:35:58 check target. This records the actual cadence miss rather
than backdating it; publication remains due promptly after the required review.

The exact four-path integration review completed at 22:43:05 UTC. No new D/I
was found; the simultaneous-activation repair and both arithmetic clarifications
were verified in production, with Q1--Q3 explicitly retained. All evidence and
preservation identities matched. Documentation (93), process tests (38) and
whitespace checks passed before review; outcome-only appends receive final
documentation and whitespace checks before the checkpoint is committed and pushed.
The [complete cycle](agy-reports/m4-continuation-review.md#short-difference-integration-review--2026-11-27-utc)
does not complete M4. A separate bounded source-contract inquiry is continuing.

Publication receipt, 2026-11-27 22:46:05 UTC: ordinary push completed and
`git ls-remote` verified `29eea2b5e71c3d52569c2afa174e2b7338641803` on
`origin/feature/m4-universal-visitation` (push 24a326, verification ef3442).
The four-path checkpoint passed final documentation and working/staged whitespace
checks. Post-commit parent/scope/blobs, empty index, owned clean files and all
preservation hashes matched; necessity inspection found no required repair.
No PR was opened. The next active cadence check is due by 23:01:05 UTC, or at
an earlier result/direction event; this timestamp is a receipt, not live state.

Continuation note, 22:48 UTC: the Chang/Wu--Xi source-contract inquiry has a
12-minute bound from its first clock at 22:40:45, with midpoint reassessment.
It tests exact phase, conductor and length hypotheses against both the actual
activated product and the archived finite-field zero-constant representation.
A fresh-context discovery pass was also launched with a 20-minute bound from
its own first clock. Its question is which unused actual BBP structure could
supply a signed phase or interval-exclusion estimate, rather than another size
bound. It must compare the archive, use early prior-work checks for new routes,
and identify the first unproved bridge. Both outputs remain pending assessment;
no new result is adopted by this note. At the direction event, remote verification
c3ce74 again matched `29eea2b5e71c3d52569c2afa174e2b7338641803` at 22:48:10 UTC;
no new reviewed commit was waiting.

### Chang and Wu--Xi source contracts — 2026-11-27 UTC

The source inquiry ran 22:40:45--22:50:04 UTC within its 12-minute bound, with
midpoint reassessment. Primary theorem pages and framework definitions give
precise failed direct transfers: Chang requires primitive multiplicative
characters, polynomial twists and much longer intervals; Wu--Xi requires
controlled local conductors and retains an ineffective fixed-pair cost at the
proposed logarithmic length. The strongest archived actual conjugacy, including
C(0)=0, was retained. A proposed rational-interpolation test was matched to the
existing stronger actual-prefix argument and excluded as new work.

The parent read the full report, inspected Chang pages 2/38 and Wu--Xi pages
19/23/32 visually, compared the remaining cited primary text, and verified all
50 artifact and 16 input identities. The source-contract mapping and actual
consumer are now recorded in the [owner](m4-crt-phase.md#two-smooth-modulus-source-contracts-do-not-supply-the-phase-estimate).
No source theorem, new Lean result or visitation estimate is adopted. The
parent's 10-minute assessment began at 22:50:32; exact-scope source/integration
review follows. The fresh discovery pass remains separate and unadopted.

Parent assessment froze at 22:53:29, before its 23:00:32 endpoint. Independent
source/integration review completed at 22:58:42 with no blocking defect. One
precision improvement was implemented and verified: distinguish positive
squarefree moduli in the general framework from Theorem 4.3's smooth family,
and state the natural lcm's additional coprime-factor/remainder obligations.
The actual source-class and signed-estimate bridge remains open. Full evidence
and all dispositions are in the [continuation review](agy-reports/m4-continuation-review.md#chang-and-wu--xi-contract-assessment--2026-11-27-utc).
Post-repair documentation and whitespace checks passed; final outcome records
are checked before publishing this checkpoint. No Lean or dependency changed.

Publication receipt, 2026-11-27 23:01:11 UTC: ordinary push and remote verification
completed for `dbba18d2cd3649bfb00392d26ac595b793fdc636` on
`origin/feature/m4-universal-visitation` (push aa71fe, verification 97f6a2).
Final documentation (93), working/staged whitespace, exact staged and committed
scope/blobs, parent, empty index, owned clean tree and all preservation hashes
passed. The earlier 38 process tests cover unchanged process code. Post-commit
necessity inspection found no required repair. The next active cadence check
is due by 23:16:11 UTC or at an earlier result/direction event; no PR was opened.

Continuation note, 23:14 UTC: the fresh discovery report froze at 23:06:35,
within its 22:48:12--23:08:12 bound. It proposes explicit actual-denominator
anchors whose complete rational periods are unions of fine grids. The parent
reconstructed the elementary Euler/LTE/CRT argument and replayed all three
synthetic checkers unchanged; receipts matched byte-for-byte. A separate parent
comparison, bounded 23:10:10--23:20:10 and frozen at 23:10:56, tests whether
natural inverse-power corrections make the grid traversal usable. Both paper
arguments are under independent review and are not adopted by this note.
At 23:14:31, remote verification 509ac6 still matched
`dbba18d2cd3649bfb00392d26ac595b793fdc636`; no new reviewed commit was waiting.

### Actual-denominator grids and their timing — 2026-11-27 UTC

The sharper radical-order question changed the discovery outcome: an explicit
Euler covering progression excludes high 17-parts of other prime orders while
the actual terminal pole retains the full 17-power denominator. The parent's
elementary subgroup argument then gives complete rational orbits made of
17^(-d) grids at infinitely many explicit actual anchors, uniformly in every
unit numerator. The [owner](m4-prime-compression.md#explicit-actual-denominators-with-fine-complete-period-grids)
states the fixed-d and fixed-word quantifiers. The main proof needs no external
digit-distribution theorem. The source screen is not an originality determination.

The parent read both complete arguments and all checkers. Three unchanged-copy
replays passed and matched their original receipts: 128 leading-zero fixtures,
four prime-power descriptions, one product counterexample, 253 coarse fixtures,
two exponent-covering constructions, 12 pole/order fixtures, 18 blocked-base
fixtures and 52 synthetic CRT grids. No actual prefix or denominator was evaluated.
The separate comparison retains high-prime logarithmic mass at least 5N+o(N)
under every finite natural tail correction. Its grid step exceeds the uniform
absolute-shadow horizon. It uses the archived PNT-dependent denominator result;
finite tests do not prove either universal argument.

Independent paper review ran 23:09:14--23:16:06, reassessing at 23:14:38 before
the 23:21:14 deadline. No defect was found. Three clarifications are implemented
for integration review: complete-period normalized counts and quantifier order,
source deleted-digit domain, and moving-set dynamics explicitly on R/Z. Actual
early selection and other transfer mechanisms remain open. The [full cycle](agy-reports/m4-continuation-review.md#actual-denominator-grid-and-correction-paper-review--2026-11-27-utc)
retains immutable packets, all dispositions and evidence limits. This intermediate
result is paper mathematics, not a Lean theorem or M4 acceptance.

Integration review completed at 23:27:07 UTC with no defect. All prior
clarifications were verified; one additional source-domain condition, p not
dividing the base m, was added and verified. The [review record](agy-reports/m4-continuation-review.md#actual-denominator-grid-integration-review--2026-11-27-utc)
retains exact scope, hashes and all dispositions. Final affected documentation
and whitespace validation follow before publication. At the 23:23 UTC event,
remote verification 81139b still matched dbba18d2cd3649bfb00392d26ac595b793fdc636;
no reviewed commit was waiting. V and M4 remain open.

Publication receipt, 2026-11-27 23:29:33 UTC: ordinary push 8770c2 and remote
verification a17f67 confirm `a5aaf53d59c081bf6da27ff7cce062dd3ab45ccd` on
`origin/feature/m4-universal-visitation`. Final documentation (93), working and
staged whitespace, exact staged/committed four-path blobs, parent, empty index,
owned clean files and all preservation identities passed. Post-commit necessity
inspection required no repair. No PR was opened. The next active cadence check
is due by 23:44:33 UTC or at an earlier result/direction event.

The user asked when sound findings would be formalized. The elementary grid
result now enters Lean formalization; its complete paper statement remains
unverified by the kernel until all parts compose. The first 20-minute parent
probe starts from the library root and tests an exact rational-prefix cast
bridge; a separate 12-minute local-library inquiry maps Euler/LTE/CRT and orbit
interfaces. No claim is made that these preliminary interfaces prove the grid
theorem or V. The separate timing estimates retain their paper PNT dependencies.


### From the reviewed grid argument to Lean — 2026-11-27 UTC

The parent began a20-minute interface cycle at23:30:23, bounded to23:50:23.
The exact rational coefficient/prefix cast and recurrence offset compiled first;
positivity, common denominator, oddness, coprimality with16 and prime bound8n+5
then compiled through the root. Initial cast and denominator-interface errors
were repaired; all accepted outputs list only the permitted axioms. Independent
contract/boundary review completed23:39:23 with no defect and two verified
quantifier/index clarifications. Production integration began23:39 UTC with a
25-minute reassessment bound, preserving unrelated files. Root build and expanded
Test audit passed; the exact changed-file review follows.

The full17-coordinate discriminator completed23:21:46 within its10-minute bound,
was independently reviewed23:25:27--23:27:35, and is summarized by reference to
archived sieve proofs. Both precision recommendations are implemented; no new
mechanism or infinite avoiding history is claimed. The parent replay passed
120 synthetic fixtures without evaluating an actual prefix or denominator.

A separate discovery cycle,23:24:40--23:35:19 within15minutes, retained an exact
initialized logarithmic-derivative identity but found no phase estimate from
integer winding. Its scratch report remains exploratory and unadopted; it is
not a reason for a Lean detour. Effort moved to the elementary grid proof.
General principal-unit/Carmichael components and the selected actual17-valuation
have since compiled in separate scratch packets; parent replays and independent
review precede their production adoption. Complete-period counting remains an
explicit unfinished obligation. V/M4 are unchanged and open.

At23:42 UTC, remote verification91c009 still matched
`a5aaf53d59c081bf6da27ff7cce062dd3ab45ccd`. New Lean work was awaiting integration
review, with no ready commit to push. The next cadence check is due by23:57 UTC
or at an earlier result/direction event; completed reviewed work will be pushed
promptly rather than waiting for the whole grid theorem.


The first rational-prefix production review completed at 23:50:48 UTC with no
defect. Its one evidence improvement, exact command bindings for existing
receipts, was supplied and verified. All previous paper/contract precision
changes were confirmed. The [integration record](agy-reports/m4-continuation-review.md#rational-prefix-production-integration--2026-11-27-utc)
retains the full cycle. Final outcome-only documentation and whitespace checks
precede publication. The initial 20-minute interface endpoint completed at
23:48:16; a new 20-minute composition cycle now joins the reviewed selected
exponent, principal units and CRT. This is not a new stopping boundary for M4.


Publication receipt, 2026-11-27 23:54:30 UTC: ordinary push f8c8e5 and remote
verification 77e9b7 confirm `a0597c124329e3a25b5c4c0b628c05da5187100e` on
`origin/feature/m4-universal-visitation`. The nine-path rational-prefix checkpoint
passed full build, Test, documentation, process and working/staged whitespace
checks. Exact committed paths/blobs, parent, empty index, owned clean files,
15 unchanged protected and 11 unrelated identities matched; the reviewed root
and Test changes were intentional. Post-commit necessity inspection found no
required repair. The next active cadence check is due by 00:09:30 UTC or at an
earlier result/direction event. No PR was opened. The complete grid and V remain open.


### Completing the elementary grid layers — 2026-11-28 UTC

The 23:48:16 composition cycle reached its endpoint at 00:04:41, before
00:08:16: exact LTE, selected Carmichael exponent, principal units, CRT and
real fractional-part grid translations all compiled. Separate actual denominator
decomposition and exact shifted-grid counting also compiled. Independent
component review, 00:05:43–00:09:19, found no defect or added improvement; its
remaining full-period consumer is retained. Euler covering had already received
its complete independent review at 23:56:42.

Production integration began 00:06:44 with a 00:31:44 reassessment bound. The
first root build exposed missing public imports and tactic availability; these
were repaired. No failed build is acceptance evidence. The first six modules
then passed root build and 32 exact public type/axiom probes. Actual BBP numerator
and denominator substitution compiled at 00:09 UTC. Finite-set averaging and
period/cardinality interfaces passed parent replays; their independent review
completed 00:14:04 with no defect. The historical root compiled artifact was not
retained; the exact intermediate source was reconstructed and hash-matched, and
fresh replays supply the new compilation evidence. A literal coset partition is
unnecessary: finite translation invariance and double counting give the same
complete-period count. The final actual consumer and word consequences still
require composition, checks and changed-file review before publication.

Remote verification 8531de at 00:15 UTC still matched
`a0597c124329e3a25b5c4c0b628c05da5187100e`. No reviewed unpublished commit was
waiting; the new modules remain in integration. Next active cadence check is
due by 00:30 UTC or an earlier result/direction event. V and M4 remain open.


At 00:20:57 UTC, the assembled actual-denominator discrepancy, actual-prefix
discrepancy, fixed-word consumer, arbitrary-anchor consequence and explicit
infinitely-many-prefix theorem all compiled cleanly (5b9776), using only the
permitted axioms. The positive-period/grid-witness consumer had compiled at
00:17 UTC (191689). The generic full-period composition was independently
reviewed to completion at 00:22:33, and the fixed-word branch at 00:19:58;
neither review found a defect or added improvement. Prior missing-composition
questions are now discharged by these compiled consumers, subject to the final
integration review. Root build 1875bd passed with 7237 jobs. The first expanded
Test run caught a generated type-check fragment truncated at a let-binding;
that test syntax was repaired and is being rerun. This was not a mathematical
proof failure. V/M4 remain open.


Expanded Test rerun09c694 passed cleanly; all49 new public axiom lists match the
permitted three in a separate root audit a82e3c. Documentation6c12a1, process
tests820c57, working/staged whitespace0a50e4/50dfe5 and pin/definition preservation
de0392 passed. The final exact16-path integration packet now enters independent
review. No acceptance or publication is inferred from the component reviews alone.


Final integration review completed00:32:00 UTC with no defect. Its sole
improvement—a stale “No Lean proof” clause—was repaired and independently
verified00:33:38. The [review record](agy-reports/m4-continuation-review.md#elementary-grid-production-integration--2026-11-28-utc)
retains every disposition and full captures. The25-minute integration cycle was
reassessed at00:30:45 while review continued; it was not used to stop the task.
All mathematics and root audits were already complete. Final outcome-only docs
and whitespace checks follow before commit/push; no Lean source changed after
the accepted review. The elementary grid is formalized, while V/M4 remain open.


Publication receipt, 2026-11-28 00:35:35 UTC: ordinary push dac9a6 and remote
verification ba6af2 confirm `be618abf67b774a26dfedf84bfd162ace3f2c67a` on
`origin/feature/m4-universal-visitation`. Final affected documentation373b73,
working/staged whitespace4fa77b/d3e3fb and exact16-path staged validationf5dfc9
passed. Commit67eeff and post-commit inspection824d29 verified the exact
committed blobs/parent, empty index, clean owned files,16 protected and11
unrelated identities. No repair or PR was needed. All Lean sources remained
byte-identical to the reviewed, built and audited versions. The elementary
actual-denominator grid formalization is complete and published; V/M4 remain
open. Next active cadence check is due by00:50:35 UTC or at an earlier event.

Parallel research resumed at00:29:16 with a20-minute bound to00:49:16, following
the meta-plan and early source screen. The initial fixed-unit finite-log question
was already covered by the archived prime-square-lift identities; the worker
therefore narrowed the inquiry to special-cutoff evaluations versus the actual
short-prefix range and precision costs. This is exploratory and unadopted,
with no new theorem or visitation claim. The initialized numerator/early-hit
obligation remains the target after the completed formalization checkpoint.

At 00:47:34 UTC, remote check096d45 still matched published `be618ab`; no
reviewed unpublished commit was ready. Next active cadence check is due by
01:02:34 UTC or at an earlier result/direction event. The 00:39:03–00:49:03
all-additive-grid discriminator froze at00:46:42, and the finite-log cutoff
packet froze at00:41:04. Independent review began00:47:17 with midpoint00:54:47
and deadline01:02:17. Both are unadopted paper arguments pending that review;
neither claims an actual early visit or a new Lean result.

A separate 00:38:37–00:58:37 discovery reset completed00:50:03. Its selected
solenoid calculation retains the actual initialization but transfers it to
the original pi phase, leaving a proposed rigidity bridge unsupported. This
is unreviewed scratch evidence, not a visitation theorem. The next source
comparison began00:49:44 with a20-minute bound: inspect a solved explicit
normality mechanism for a genuinely different way of controlling the growing
actual prefix. Separate normality of fixed truncations is insufficient.

Independent paper review of the all-grid and finite-log packets completed
00:55:41, before01:02:17. No defect remained; the sole finite-log domain
clarification was applied and verified. The solenoid review completed01:01:03,
before01:06:55, with no defect and two verified precision improvements: the
affine map is the conjugated one, and a proposed additional scalar action must
be multiplicatively independent of16. The
[full review dispositions](agy-reports/m4-continuation-review.md#post-grid-mechanism-discriminators--2026-11-28-utc)
retain all source/input limitations. These results exclude the specified
transfers; they supply no new actual visit or Lean declaration.

Remote checkcd296e at01:00:25 still matched `be618ab`; no reviewed unpublished
commit was ready. Next active cadence check is due by01:15:25 or an earlier
ready result. The seven-path documentation integration enters its separate
changed-file review. Initial documentationd9ef99 (93 files), process testscceb39
(38 tests), whitespace9ba592 and unchanged pin/definition diff4b2ab0 passed.
Only later factual review receipts have changed since those checks; affected
documentation and whitespace are checked again before publication. The exact
protected-source and unrelated-file snapshot remains unchanged (09f2ff).


The final seven-path changed-file review completed01:08:33 UTC, with no defect
and three verified clarifications. The detailed dispositions are in the review
record. The initial validation receipts remain valid for unchanged process and
Lean sources; final affected documentation and working/staged whitespace checks
now gate publication. The checkpoint records three limited paper findings;
actual early visitation and V/M4 remain open.


Publication receipt, 2026-11-28 01:11:39 UTC: pushcfd8d7 and remote check33286b
confirm `210de58f5a1e407dc2329652e251f4de706f3888` on the existing M4 branch.
Final documentation7d73de, working/staged whitespace5fd565/dcece5 and exact
stagingbb1a0b passed. Post-commit253a59 matched the seven committed paths/blobs,
parent, empty index,27 protected and11 unrelated identities; no repair was
needed. No Lean source or PR changed. Next active cadence check is due by
01:26:39 UTC or an earlier ready result/direction event. V/M4 remains open.

The 00:49:44–01:09:44 normality-source investigation froze01:03:39 and
verified01:03:52. It isolated Stoneham's small unscaled grid and bounded
multiplicity, proved a finite word-location implication, and quantified why
this literal counting bound does not transfer within the growing-column
approximation window. Independent paper review ran01:05:59–01:10:42 and
found no defect; its finite-prefix-cylinder clarification was applied and
verified. These are bounds on the method, not actual first-hit lower bounds.
The five-path documentation integration has a01:27 UTC reassessment endpoint.

A changed discovery question began01:07:03, with midpoint01:17:03 and
deadline01:27:03: inspect digit results that use differential/recurrence
structure of G-functions or rational-in-index forcing. Existing non-D-finite
carry arguments, repetition bounds and local recurrence failures were screened
out before new source work. No new positive mechanism is yet claimed.


The finite-occupancy five-path integration review completed01:17:58 UTC,
with no defect or new improvement and the prior cylinder clarification intact.
Documentation7f9ef3,38 process testsa4f95b and whitespace6ac694 passed before
the factual outcome additions. Final affected checks follow before publication.
No Lean or actual-visitation claim was added; the recurrence-source discovery
continues independently under its01:27:03 bound.


Publication receipt, 2026-11-28 01:20:31 UTC: push7c5bc1 and remote0e17dc
confirm `5bbd0989e5baf49fc3251bccd740992b5c0835eb`. Final documentationf1dd56,
working/staged whitespace14a90c/7b7dad and exact staging81bc06 passed. Commit
5702b6 and post-commitc32bdc verified the five exact paths/blobs, parent, empty
index and27 protected/11 unrelated identities; no repair was needed. The
finite-occupancy checkpoint is published. No Lean or PR changed. Next active
cadence check is due by01:35:31 UTC or an earlier ready event. V/M4 remains open.

The recurrence-source cycle reassessed01:18:11, slightly after its midpoint.
The selected opening is an exact base17 functional system for finite columns
and the D-finite/Mahler source contract for the actual coefficient series.
A quantitative finite-prefix refinement is being checked: bounded-order
functional relations would require polynomial degree growing with the cutoff.
This is exploratory paper work pending independent review; no actual word
visit, normality transfer or new Lean result is claimed.


The functional-structure packet froze01:23:06; a separate elementary pole
supplement and simplification completed01:24:33, before01:27:03. Independent
review completed01:32:31, before01:40:53, with no defect or required improvement.
It confirms an elementary base17 nonrelation and finite-prefix degree bound,
while the all-base result retains the cited external theorem. Neither gives
a digit/occupation or timing estimate. The exact five-path integration has a
01:50 UTC reassessment endpoint and remains unpublished pending its own review.

Remote check7f4ba9 at01:32:27 still matched `5bbd098`; no reviewed unpublished
commit was ready. Next active cadence check is due by01:47:27 or an earlier
ready event. A separate five-minute source follow-up began01:30:18 and
completed01:33:51. It found a potentially sharper differential-system zero
estimate, with an unspecified additive constant; its source/bridge review is
pending and no production bound is adopted yet.

The meta-plan's fresh-context discovery pass began01:28:00, with midpoint
01:38 and endpoint01:48. It receives the exact forcing, zero seed and archived
failures, and excludes repeating the current rescaling/occupancy routes. Its
purpose is a different mechanism or an exact new discriminator, not another
conditional wrapper. V/M4 remains open throughout these internal checkpoints.


The zero-estimate source bridge review completed01:38:38, before01:43:13.
It accepted the Q=4d+5 rational-system application and retained the unspecified
C_d. The sole d=0 coefficient-comparison clarification was applied and
verified. The source bound now accompanies the independent elementary bound
in the owner; both remain paper results without a digit or timing consequence.
The combined five-path integration proceeds to its exact changed-file review.

The integration review completed at 01:49:02 UTC with no defect and one
verified precision repair: the rational-function span has dimension at most
five. Full dispositions are in the review record. Final affected documentation
and working/staged whitespace checks now gate publication. The 01:50 root
checkpoint was reassessed at 01:52:52 after context restoration; the remaining
work is final checks and publication, not further mathematical revision.
Remote check ccd8bf still matched `5bbd098`; the 01:47:27 cadence checkpoint
was late, and no reviewed unpublished commit was ready. Next active check is
due by 02:07:52 UTC or an earlier ready result/direction event.

The fresh-context discovery pass completed at 01:45:28, before its 01:48 bound.
It found no surviving new mechanism and recommends no production theorem or
Lean work. Its unadopted source-screen report is retained in
`/tmp/pi-m4-nonlinear-decay-reset-20261128/`; the parent is checking its receipt.
The earliest gap is still deterministic selection of the actual initialized
orbit. Secondary generic curvature calculations are not promoted as new pi
progress. The next inquiry will examine the actual finite-sum numerator rather
than extend that metric argument. V/M4 remain open.

Publication receipt, 2026-11-28 01:55:01 UTC: commit 67d881, push f8dfb3
and remote 5a2ffd confirm `fac00f2d16844ce7bdc7bd5c68d60175d7faa534`.
Final documentation 0f6d73, working/staged whitespace 88b392/2bb717 and exact
staging d208e8 passed. Post-commit 102287 matched the five paths/blobs, parent,
empty index and 27 protected/11 unrelated identities; no repair was necessary.
The preceding review's final-check question is discharged. Parent b8473f also
verified all three entries in the unadopted fresh-discovery packet. No Lean
source or PR changed. Remote e3c6b2 at 02:10:19 still matched this head, with
no ready unpublished commit; that cadence check was 18 seconds late. Next
active check is due by 02:25:19 or an earlier ready result/direction event.

The prescribed-numerator source screen ran 01:56:12–02:12:14, reassessing
02:07:50 before its midpoint and ending before 02:21:12. It identified a
deterministic accumulated-harmonic-prefix method whose common-frequency factor
does not survive the BBP affine skew. Its rational/clock source contracts and
bounded-degree coordinate test are in separate independent review. Parent
989b40 verified all 69 frozen entries. No source theorem supplies V.

The parent separately tested the unequal-frequency repair from 02:02:47 to
02:06:25, before the 02:18 bound. The exact Cauchy statistic and an archived
zero-seed rational comparison separate those correlations from ordinary Weyl
cancellation. Independent paper review ran 02:06:49–02:08:42, with no defect
or required improvement; its sole question retains the actual fixed-frequency
consumer. No numerical actual-sequence check or Lean work was needed. The
five-path documentation integration began 02:12:06 with reassessment at 02:35;
source review and final changed-file review/checks gate publication.

A fresh-context backward proof attempt began 02:11:45, with midpoint 02:26:45
and endpoint 02:41:45. Its first archive check rejected generic non-coboundarity
as a distinguishing premise: an existing positive rational comparison already
has it and a nondense rational period. The narrowed inquiry retains the actual
four distinct pole classes and initialized period, and asks for a justified
consequence of permanent word avoidance. That consequence is not assumed.

The prescribed-prefix source review completed 02:15:18 UTC with no defect or
required improvement. Its fixed-frequency/short-window question remains open;
the detailed source, version and evidence limits are retained in the review
record. The combined five-path integration now enters its changed-file review.
Initial documentation e25da6, 38 process tests 771dca and whitespace 601b06
passed. No Lean source changed; final affected documentation and whitespace
checks follow the factual outcome edits before any commit.

The final integration review completed 02:20:28 UTC with no defect and one
verified precision clarification, retaining the source orbit's least period.
Final affected checks now gate publication. The preservation check noticed a
changed Obsidian layout at 02:15:14; its inspected current contents were kept
outside the five owned paths. The exact paper/source limits and all review
dispositions are retained. The backward proof investigation continues under
its original bound, with no new mathematical result adopted.

Publication receipt, 2026-11-28 02:23:41 UTC: commit c4ea10, post-commit
02017e, push 6209de and remote 5688fa confirm
`4f3108c58d49640879a797dae8d5e4ce982bd61f`. Final documentation aae556,
working/staged whitespace ab08a6/876d51, integrity 4eb4d9 and exact staging
b8daf9 passed. The five committed paths/blobs, parent, empty index, 27 protected
and 11 currently recorded unrelated identities matched; no repair was needed.
The Obsidian change described above was preserved, not restored. Remote
768100 at 02:52:51 still matched this head; no reviewed unpublished commit
was ready. No Lean source or PR changed.

The fresh backward pass finished within its 30-minute bound with **no new
mechanism**. Its forbidden-word polynomial did not put the actual carries in
a finite algebraic profile; its symbolic lifts repeated the archived gap
between the exact raw arithmetic and bounded canonical real states. The packet
`/tmp/pi-m4-zero-seed-reset-20261128T021145Z/` remains unadopted: report-v2
hash `87354fb9a68a93578ca9922f3e2abc31f6d35a8db683a8c2573cf89fbc4b645e`,
manifest `7a550ac060ed35bf7ee1dc83808213a11d828b6a0d99165c7799a15007d0d954`.
Parent 05bb59 verified all four entries; its synthetic checker was not replayed
and no new mathematical claim or Lean work is adopted from that packet.

## 2026-11-28 — Prime dilation and a fresh discovery reset

The action test ran 02:47:12–02:56:39 UTC, reassessing early at 02:55:12
before its 03:07:12 endpoint. The parent centered the exact defect from
02:51:02 to the observed 02:53:23 clock, before its 03:03:02 bound.
The [owning calculation](m4-two-adic-reflection.md#prime-time-dilation-does-not-supply-a-second-scalar-action)
retains the original pi phase and distinguishes index dilation from scalar17
preservation of the selected real closure. The latter remains unproved.
Neither the inspected automorphism theorem nor the different circle-semigroup
theorem supplies a visit from this identity. Parent cec362 verified all18+3
packet payloads. No actual-sequence census or numerical checker was needed.

Independent paper review by `/root/finite_log_independent_review` ran
02:57:21–03:00:21, before its 03:07:21 bound. It found no defect or required
improvement; both real-selection questions remain open. The
[review record](agy-reports/m4-continuation-review.md#prime-dilation-action-test--2026-11-28-utc)
retains full scope, source limits and dispositions. Five-path documentation
integration began 02:59:16 with reassessment at03:10 and endpoint03:20;
changed-file review and affected checks still gate publication.

**Discovery bottleneck:** these attempts still do not select the initialized
real orbit. The proposed logarithmic/missing-digit source search was matched
to repeated archived screens before another campaign began; it is not a new
direction. Under the meta-plan, fresh-context
`/root/m4_new_mechanism_reset_0259` began at02:59:16, with midpoint03:14:16
and endpoint03:29:16. Its task is one materially different mechanism and a
minimal discriminator, or an honest no-new-mechanism outcome with a changed
discovery question. It must retain the exact forcing/seed and compare the
existing failures before development. No result is presumed, and V/M4 remain
open. This is a reassessment cycle, not an M4 stopping boundary.

The five-path integration review finished at03:05:53 UTC with no defect or
material improvement. It retained both real-selection questions and verified
the frozen/live scope and protected/unrelated identities. Initial affected
documentation77a6a8 and whitespace922e77 passed. Final affected checks now
gate publication; the fresh discovery pass continues under its original bound.

Publication receipt, 2026-11-28 03:07:48 UTC: commit73baa0, post-commit1541ed,
push e2dd1f and remote fa2543 confirm
`c16b2c7fa3518ace0d32f77f3f1e3e929cbec694`. Final documentation fbf13a,
working/staged whitespace90d5a1/eb2ba5, preservation be4e62 and exact staging
801c5e passed. The five committed paths/blobs, parent, empty index and
27 protected/11 unrelated identities matched; no repair was needed. No Lean
source or PR changed. The next active remote check is due by03:22:48 or an
earlier ready result/direction event.

## 2026-11-28 — Test exponential integrality before using the prime defect

The parent tested a different use of the known prime defect from03:05:27
to03:12:32 UTC, resolving the endpoint before its03:12:57 midpoint and
03:20:27 bound. The [first-pole argument](m4-generating-functions.md#prime-defect-regularity-is-not-exponential-integrality)
rejects exponential integrality of three natural initialized-prefix series,
including integer-subtracted versions. A separate classical bounded-Dold
argument rejects global Euler-exponential integrality of every actual carry
tail. These are limits on two proposed constructions, not on all integral
objects and not a visitation advance. Neither argument evaluates actual
prefixes or carries.

Early prior-work checks identified the precise additive Dwork criterion and
bounded-Dold theorem. The inspected public Lean catalogue exposed no proof
body used here; narrow pinned-library searches found no matching statement.
No verified external Lean proof, dependency audit or originality claim follows.
The source and retrieval limits are retained in the
[review record](agy-reports/m4-continuation-review.md#prime-defect-and-exponential-integrality--2026-11-28-utc).
Independent paper review ran03:13:01–03:14:27, before its midpoint, with no
defect or required improvement. Its sole question retains the need for a
different integral object preserving the same selected carry path. Parent
d9bd89 and the reviewer verified all16 packet entries. No numerical checker
was needed. Three-path documentation integration began03:16:20, with
reassessment03:25 and endpoint03:35; changed-file review and final affected
checks gate publication. The separate continued-fraction discovery pass
retains its original03:29:16 bound, with no new mechanism accepted. V/M4
remain open.

Integration review completed03:20:39 UTC with no defect or material improvement;
its replacement-object question remains open. Final affected checks now gate
publication. The fresh continued-fraction pass ended early with no surviving
mechanism. Its unadopted packet is
`/tmp/pi-m4-source-reset-20261128-025916/`, report
`c986db45215bd564fd0536bad3237d3b5d01db98a3ff57e38911a299633a8d85`,
manifest `c8ff952f84518cb214a6f45922e296598c3283c916727dc8b7416478e5d4f560`.
Parent cc1287 verified its three entries; the symbolic checker was not replayed
and none of that packet's mathematics is adopted. A12-minute source-fit
follow-up began03:20:57, midpoint03:26:57, endpoint03:32:57, seeking one
specified disjunctive constant from a rational polynomial-coefficient linear
recurrence with an actual digit-transfer argument. Finding no matching source
would not prove nonexistence. This discovery continues under the unchanged V.

Publication receipt, 2026-11-28 03:23:06 UTC: commit9d1f6b, post-commit
afd962, push2e40e8 and remote669ddb confirm
`b400d754d9117cb7e4b651e337fc8bbec10f9fe7`. Final documentation61cd41,
working/staged whitespace2cb719/869c91, preservation410fc8 and exact
staging55472e passed. The three committed paths/blobs, parent, empty index
and29 protected/11 unrelated identities matched. This check was18 seconds
after the preceding03:22:48 deadline while final checks completed; the receipt
does not conceal that overrun. Later synchronization59e334 at03:27:03 and
9bd16f at03:42:53 matched the same head, with no unpublished task commit.
The latter check was50 seconds after its03:42:03 deadline. No Lean source
or PR changed.

## 2026-11-28 — Arctangent primitive arithmetic and its timing consumer

The general holonomic source-fit pass ended03:28:14 UTC without a qualifying
solved neighbor; the irrational nondisjunctive countermodel screen ended
03:37:34 without a qualifying example. These are bounded search outcomes,
not nonexistence results. The unadopted packets are respectively
`/tmp/pi-m4-holonomic-neighbor-20261128-032057/` (report-v2
`63c750777aa475e963f9ed4333315902ab1485aacb01bb57b6b3c4a419cd04b5`)
and `/tmp/pi-m4-holonomic-countermodel-20261128-033016/` (report-v2
`b83fac2ea3f67c310aab73516cbb73ad9e21bfc1bc29b2083c1ab9e966dcc3df`).
Parent d972f8 and451f93 verified their3 and4 manifest entries. Their
mathematical examples are not adopted. Generic minimality and value-class
questions are suspended without a new actual-specific consumer.

The exact Gauss arctangent family supplied a different, discriminating
question: how does its reduced denominator compare with its real shadow
window? The first inquiry ran03:26:57–03:40:03, reassessing03:34:16 and
03:36:42 before its03:46:57 endpoint. Its
[owning calculation](m4-approximation-interfaces.md#arctangent-convergents-and-a-partial-period-obstruction)
proves the two-sided error, exact primitive pair and an input limitation for
the crude radical-size method. It did not settle timing. Parent451f93
verified all46 entries. No actual convergent, prefix, digit, carry or orbit
census was performed.

Separate paper review ran03:43:35–03:47:44. It found a prime2 boundary
defect and requested an explicit circle-orbit domain; both were repaired
and independently rechecked before the midpoint. The original packet stays
frozen; the repaired report is separate. The review's remaining question
concerns primitive arithmetic sufficient for timing. Three-path documentation
integration began03:48:27, with reassessment04:00 and endpoint04:10;
changed-file review and final affected checks gate publication. The
[review record](agy-reports/m4-continuation-review.md#arctangent-primitive-timing--2026-11-28-utc)
retains exact scope and dispositions. V/M4 remain open.

A changed follow-up began03:44:40, with midpoint03:52:10 and endpoint
03:59:40: test which small primes survive the lcm factor, rather than infer
primitive height from factorial growth. Its midpoint reassessment was
03:52:29. An adjacent-index survival calculation exposed a possible consumer
of the already reviewed gcd/order bound in the CRT owner. That generic
lemma is reused, not claimed as new. The follow-up and its independent
review must finish before any resulting timing claim is adopted.

The follow-up froze03:54:36, before its03:59:40 endpoint. It proves exact
small-prime survival and an adjacent-index support inequality. With explicit
PNT, one fixed set G meets every sufficiently large adjacent pair. The
archived order bound then forces eventual periods to exceed every fixed
power of the index on G, while the real shadow horizon is linear. This
closes a subsequence full-period comparison without proving late first hits
or the earlier radical-size criterion. Parent d06e9e verified all20 entries.
Independent paper review ran03:55:10–03:57:33, before its midpoint, with no
defect or required improvement. Its questions retain first-word location,
complementary indices and the crude radical criterion. The three-path
integration and final checks remain pending; no Lean theorem is claimed.

Remote481491 at03:55:30 confirmed the published b400d75 head while the new
result was under review. The changed initial-segment source-fit inquiry
began03:56:45, with midpoint04:02:45 and endpoint04:08:45. It seeks a
prescribed-numerator estimate in the actual linear shadow window; complete
periods, average numerators and generic holonomic values do not satisfy
that contract. No positive visit is presumed. Research continues under V.

The three-path integration review completed04:00:57 UTC, before its
midpoint, with no new defect or material improvement. Both earlier repairs
were verified in production; first-word location, complementary indices
and the crude radical criterion remain open. The04:00 integration
reassessment therefore retained publication after final affected checks.
Initial documentation5734d3, whitespacee4e60a and preservation194517 passed.

Under the meta-plan, a fresh-context positive-mechanism reset was assigned
04:01:00, with midpoint04:11 and endpoint04:21. It receives the exact target,
failure record and early-phase obstruction, and must identify one changed
mechanism or an honest no-new-mechanism outcome. It does not duplicate the
ongoing prescribed-numerator source-fit inquiry or presume a breakthrough.
Neither cycle boundary is an M4 stopping point.

Publication receipt, 2026-11-28 04:03:24 UTC: commit7814e7, post-commit
ba7b5c, push325df5 and remote4e53eb confirm
`746fef9aa33e928322acf4da688422220e0b39fd`. Final documentation2a1c20,
working/staged whitespacebd8d35/34d76f, preservationac3551 and exact
stagingc8221c passed. The three committed paths/blobs, parent, empty index,
30 protected/11 unrelated identities and unchanged mathematical postimage
matched. No repair, Lean change or PR was needed. Synchronization0fdf2b
at04:17:27 still matched, before the04:18:24 cadence deadline.

## 2026-11-28 — Discovery reset outcomes and compact source-map repair

The prescribed-numerator source-fit inquiry ended04:03:54 UTC, before
04:08:45, with no applicable early-hit source. The parent read the complete
unadopted report and0b6e5d verified its seven-entry final manifest:
`/tmp/pi-m4-cf-early-sourcefit-20261128T035645Z/report-v2.md`, hash
`999daaf1db0e9206c1873f5b389c96a4f42adfa6039a2aef5304c10e7513a9ff`;
manifest-v3 `d6f18821111236ff750e760a739c9195a43d2aa98bb74364ab40bb3ff42f067d`.
This remains a bounded no-match outcome. Its residue observation and
finite-frequency consumer are not adopted as new mathematics. The parent
also checked the primary Vandehey statement's notation; this added no
matching theorem or new source mechanism.

The fresh positive-mechanism reset ended early at04:14, before04:21, with
**no new mechanism**. Finite-state histories, solenoid minimality and
Bernoulli-convolution dimension were exact archive matches. Its short
unadopted report is `/tmp/pi-m4-positive-reset-20261128T040100Z/report.md`,
hash `5f199a1fcebb5f7e622bf4e5667160ec734ae8da83adfcaef356cd5dd59d6247`.
Parent809968 verified that identity and read the whole report. No source-body
manifest was supplied; its URLs are not newly certified source contracts.
The automaticity remark is expressly a historical problem and no resolution
found in that search, not a claim about current literature status.

The compact handoff lacked a direct logarithmic-constraints pointer,
including the exact Bernoulli comparison rediscovered by the reset. A small
memory repair began04:17:53, reassessment04:23, endpoint04:28: add that
pointer and the already reviewed Dwork/dilation/arctangent boundaries in
the existing owner map. This adds no new theorem, workflow rule or second
status ledger. Adoption requires accurate links and faithful summaries of
the reviewed owners; it makes no measured search-efficiency claim. A
separate changed-file review and affected checks gate publication.

The changed model inquiry began04:16:10, with midpoint04:22:10 and endpoint
04:28:10. It tests the zero-seeded one-pole log2 recurrence for a single
late escape interval, against a rational coboundary comparator retaining
the same leading forcing decay. This is a model-problem investigation,
not a claimed easier theorem, a visitation advance or a weakening of V.
No actual-sequence census is authorized by it. M4 research continues.

The source-map review completed04:21:22 UTC, before its midpoint. It found
no defect and one useful pointer correction: link automaticity directly to
the explicit counterexample in the generating-functions owner. The repair
was independently verified. No new open question or efficiency claim was
introduced. The04:23 reassessment retains final checks/publication; the
model inquiry continues under its separate04:28:10 bound.

## 2026-11-28 — Rational-affine visitation enters Lean

Publication of the preceding navigation repair was verified at04:25:06 UTC:
`b441c397ca9120cb760b852d332b121104d3bb9c`, push b12311, remote7fb7cc.
Final documentation dc1315, whitespace286686, preservation4d1638, staged
whitespace a79e04 and exact staging8d3e20 passed. Later remote263504,
between the observed04:53:11 and04:53:53 clocks, still matched that head.
No unpublished reviewed commit or PR was present.

The one-pole model inquiry ended04:25:16, before04:28:10, without a late
escape proof. Parent fca532/297a91 read and verified its unadopted report
`/tmp/pi-m4-one-pole-20261128T041610Z/report.md`, hash
`c4820c42907b41d90441a4262916efe1a7c28efd999ee7539dee9b8fd7c1313d`.
The changed constructive-placement pass ended04:42:38, before04:53:30,
without a surviving word-placement mechanism. Its report is
`/tmp/pi-m4-constructive-placement-20261128T043330Z/report.md`, hash
`4cc5cea35b5a4dba572b724ea83bf537bcf26e9ac3950200a12023cf45a67c5e`.
The backward-selection pass ended04:51:56, before04:53, without a new
constraint on the actual initialized orbit. Its report is
`/tmp/pi-m4-backward-selection-20261128-0433/report.md`, hash
`c43327045e466d8592f363738f2b75fec28e648b2123f311638b04ab5e7e3ca7`.
Parent8d5e30 verified the latter two identities and read their reports.
These are factual discovery outcomes only: no new mathematics, source proof,
checker result or provisional countermodel refinement is adopted here.
The original four-pole, zero-seeded visitation question remains open.

A separate formalization inquiry changed the question to a reviewed component
with a concrete consumer: rational-affine invariance of universal late
visitation. Preparatory reads began04:38:33; the assigned window was04:39–04:59,
with a04:49 midpoint. The worker completed04:54:29. All interval/threshold
quantifiers and negative nonzero rational scales are retained. This is
visitation invariance, not the stronger normality-preservation statement.
Its explicit BBP consumer compares the phase e+bbpTail N with pi using the
existing inclusive rational prefix. It does not supply visits of either phase
or formalize the separate forced-recurrence error transfer.

The frozen candidate is
`/tmp/pi-m4-rational-affine-lean-20261128/FullAffine-v1.lean`, hash
`44a0926f9c3c0e0f54151e05ea7365ba008b9b63fa8d855244d8e67dc47d85c5`.
Parent e049eb verified all nine manifest entries; the manifest hash is
`b4ad225c47594d78fd758fee5b0799e920212ae19520115d72654e1aa46bc2a7`.
Independent parent scratch replay defe89/21b24f exited0 under verified
Lean4.37.0-rc1. This replay is distinct from the required subagent review.

Parent integration began04:53:11, with reassessment05:00 and endpoint05:14,
using `/tmp/pi-m4-affine-integration-20261128T0453Z/`. Eight owned paths,
135 other tracked paths and11 unrelated files are recorded. Production edits
began after the worker's explicit completion signal. The new general module
imports Mathlib directly, avoiding a library-root cycle. The early root-chain
build874186/968e53 and root consumer/actual-axiom probe fc967a/b0cb5c passed.
All14 new public theorems use exactly the three permitted axioms. The first
full Test run passed with unused proposition-binder warnings in the new type
audits; prefixing those binder names retained every premise and all linters.
The repaired Test run c39343/779874 passed without warnings.

At the05:00 reassessment the full consumer is feasible and integrated, so
continue through full build, documentation/scope checks, independent exact-diff
review and publication. V/M4 remain open; the integration checkpoint is not
an acceptance of V or a stopping point for the authorized research.

Independent exact-diff review completed before05:04:37 UTC, ahead of the
05:11 bound, with no defects, requested improvements or blocking questions.
All22 frozen entries, eight postimages,135 protected and11 unrelated
identities matched. Full build864ff9/6f5010, documentation3388aa, staged
whitespace580bdd and pin/formulation diff826f8b passed. Only factual review
completion is added after that review; final affected checks gate publication.
The supported equivalence is accepted mathematically and kernel checked;
it supplies no visitation premise and leaves the original M4 task active.

## 2026-11-28 — Published affine support and continued discovery

The affine support commit is `aa4dc115b1cd1feda40d37357fd99f06f13521a9`,
parent b441c39. Commit40979a, post-commit b8c90a, push7b0a42/d74f0f and
remote1daeff confirm publication at05:07:47 UTC. All eight committed blobs
matched exact staged scope; the index was empty, and135 protected plus11 unrelated
identities were preserved. Final documentation d71584, working/staged
whitespace416d25/e02776 and exact staging726eea passed. No repair or PR.
The receipt remains in `/tmp/pi-m4-affine-integration-20261128T0453Z/publication.json`.
Remote a594ca and checkout485e0c at05:21:49 still matched, before the05:22:47
cadence deadline, with only the preserved unrelated work present.

A narrow provenance screen for the new formal component ended05:14, before
its05:15 reassessment and05:18 endpoint. The bound was set after initial
queries, at05:11:42; no earlier bound is retroactively claimed. Bugeaud's
2012 book pages92,96,97 were read and viewed. The limited search located
related richness/density and normality results, but no exact prior
visitation-affine statement. This is not an originality or exhaustive
literature claim, and no original source proof was adopted. The report is
`/tmp/pi-m4-affine-priorwork-20261128T0510Z/report.md`, hash
`718e66089140ab84c8047a42b9e1b3fa585dfea04fae98d6b929cb796ed73fc6`;
ten-entry manifest `df7ab039bc7888995acf5384ffa4cb01ea761ccdeae24ea1a1dfd7ae4e5ad2b8`.

The coefficient-height discovery pass began05:08:43, reached a decisive
source mismatch05:13:25 and froze05:14:29, before its05:18/05:28 bounds.
It found no new positive visitation mechanism. Its unadopted report is
`/tmp/pi-m4-coefficient-height-reset-20261128-0508/report.md`, hash
`d3a3ec68d9eb1db5b98f953b70d797c362f4f69cc748159c5711c7efefa90406`.
Parent8f3688 read it. Its source-fit/pole-height mathematics has not received
independent review or production adoption. No new countermodel was developed.

A fresh-context positive-route reset began near05:17, with midpoint05:27
and endpoint05:37. It receives the expanded failure map and the completed
formal bridge, and seeks a changed positive mechanism with an actual-seed
consumer. A parent normalized17-adic numerator idea immediately collided
with the archived full17-component sieve at05:19:58. No complementary-coordinate
consumer was found and no limit was calculated. That unadopted outcome is
`/tmp/pi-m4-prime17-limit-screen-20261128T0520Z/report.md`, hash
`cfad5bc5738b996ca3b6bbde788d9892034eff7a8998e763191d5810eb0c74e9`.
No actual prefix, denominator, digit, carry, orbit or convergent census occurred.

The compact restart pointer is being refreshed at05:22, with reassessment
05:27 and endpoint05:32, to include the accepted affine support theorem.
This changes navigation and factual outcomes only, not mathematics or the
research policy. Separate review and affected documentation/scope checks gate
publication. V/M4 remains open, and the positive-route investigation continues.

The three-path restart review completed05:25:18 UTC with no defects,
requested improvements or blocking questions. The accepted mathematical owner
and Lean proofs were unchanged. All140 protected and11 unrelated identities
matched; only factual review completion follows the frozen diff. The05:27
reassessment retains final affected checks/publication, while the separate
positive-route research remains active under its05:37 bound.

## 2026-11-28 — Exact entry transfer and source boundaries

The restart-pointer commit is `278e35543d537fa6f873211240ee5a41b050aefd`,
parent aa4dc11. Post-commit6787a2, push5b96a0/d7a82d and remote406e28
verified publication at05:27:25 UTC. Final documentation1c2bbe,
working/staged whitespace dc1b9e/5c1d7d and exact staging4d11ac passed;
140 protected and11 unrelated identities were preserved. No PR or repair.
Its receipt is `/tmp/pi-m4-affine-handoff-20261128T0522Z/publication.json`.
Remote bcc424 at05:39:48 still matched; there were no unpublished commits.

The positive-route worker froze05:27:48, before its05:37 bound. Its entropy
source comparison found no arithmetic support for the required actual-remainder
entropy premise, so that route is suspended. Report
`/tmp/pi-m4-positive-route-reset-20261128-0517/report.md`, hash
`24f08381958a58d0186502a9bcdca6527aa76fa1b38997ab5bdd1f06be679b94`,
was read by parent65fd21/a6593a and hash-checked1929db. This records a factual
discovery outcome only, not mathematical adoption or an independent source audit.
A subsequent small logarithm-parameter check collided with the already assessed
[linear-complexity source boundary](m4-language-auxiliaries.md#logarithmic-values-do-not-yet-supply-pointwise-exclusion).
No pi identity or stronger digit conclusion was obtained.

A fresh-context exact-logarithmic-value inquiry began near05:35, with05:44
midpoint and05:53 endpoint. Archive checking rejected the previously assessed
exponential-product construction immediately. It is testing only genuinely
different analytic-image source contracts; a metric result is not pointwise
exclusion. Its outcome remains unadopted pending the completed report.

The separate Lean worker began near05:39 with05:49 midpoint and05:59 endpoint.
Its bounded target is the remaining forced-entry part of the reviewed
rational-entry equivalence, not a new route supplying visits. The initial
library-root probe passed; candidate compilation is in progress. Parent
integration preparation began05:42:10, with05:52 reassessment and06:02 endpoint,
in `/tmp/pi-m4-forced-entry-integration-20261128T0542Z/`. Ten owned paths,
134 protected and11 unrelated identities are recorded. Production Lean edits
await the worker's explicit immutable completion. V/M4 stays open, and research
continues through these internal checkpoints under the existing authorization.

The exact-value worker completed05:43:16, before its midpoint, with no new
visitation candidate. Report `/tmp/pi-m4-exact-exp-reset-20261128-0535/report.md`,
hash `9b440cfe3ca290341f78614a8c0de82c5383f14926533013fbdb01d06a3852eb`,
was read in54bf45; parent5dede7 verified all18 manifest entries. Its nonlinear
image and manifold source comparisons did not give fixed-point exclusion.
These source-fit arguments remain unadopted; only the completed inquiry's
outcome is recorded. No actual phase or digit census was performed.

The Lean worker delivered its immutable candidate before the05:45:08 parent
clock. All five entries of manifest
`92be4f19f321947da37068688277a690cf1a0cee34c7873f1f42ca71fa6f02e7`
matched in a80493. Candidate `ForcedEntry.lean`, hash
`4fbbd8a9c8f16bb6ef7ceb7ac91e92ce3a6e8115680a899be2614b434fe7711a`,
is under `/tmp/pi-m4-forced-entry-lean-20261128T0539Z/`. Only after completion,
parent integrated two general transfer lemmas and the seven BBP theorems with
one genuine raw-entry definition. Existing definitions and theorem statements
are unchanged. The root export-chain build f4f514/287409 and early root probe
697c04/fc7f81 passed. All nine public theorem axiom lists are exactly the three
permitted axioms. Native diagnostics returned success with no items.

Full build07baa3/582567 and38 offline process tests f56a7b passed. The first
Test run4700e9/c9a50f found an audit-generation name-prefix error at line1708;
correcting its full rational-entry contract left proof sources unchanged.
The repaired Test run7de247/0daba9 passed without warnings. Documentation805f82,
pin/formulation diff362dd9 and preservation5dede7 passed. Separate exact-diff
review and final affected checks gate publication. No visitation premise has
been discharged; the next research question must add actual-orbit information,
not another generic metric-to-point inference.

Separate review completed05:50:57 UTC, before its midpoint, with no defects,
requested improvements or open questions. All23 packet entries, ten postimages,
134 protected and11 unrelated identities matched independently. At the05:53
parent reassessment, after the planned05:52 checkpoint, retain final affected
checks and publication within the06:02 bound. Post-review edits change factual
completion status only. The accepted equivalence remains support for an open V,
and the authorized research continues.

## 2026-11-28 — Actual column dependence

The forced-entry support commit is
`4fa0f76c19d40f40ce6fc9f0b384777f3466f9a5`, parent278e355. Commit8c558d,
post-commit bd552a, push860385/0da57a and remote35346f verified publication
at05:55:27 UTC. All ten blobs matched exact staged scope, the index was empty,
and134 protected plus11 unrelated identities were preserved. Final
documentation e78f94, working/staged whitespace be7c2f/451480 and scope3af08c
passed. No repair or PR. Publication receipt:
`/tmp/pi-m4-forced-entry-integration-20261128T0542Z/publication.json`.

A changed inquiry tested joint equidistribution of the actual columns as a
possible resource for the infinite sum. The bounded discriminator was one exact
pair, cofactors1 and9; archive/source searches began by05:49:49, reassessment
was05:55, and the report froze05:55:26. It found an exact dependence:
C_1+9*C_9 is not16-normal, with proved long blocks near integers and first-cell
upper frequency at least8/17. This refutes joint equidistribution of that pair,
not visitation of pi or normality of the complete fixed T_M. The
[owner](m4-fourier-windows.md#an-actual-column-pair-is-not-jointly-equidistributed)
contains the symbolic argument; no actual digit or orbit census was used.

Report `/tmp/pi-m4-column-resonance-20261128T0549Z/report-v1.md`, hash
`63368b09b2983be53ce4bab804a4425febb09818b999d6ebf51b21ad4d50fcd2`,
was independently reviewed05:56:25–05:58:12 with no D/I/Q items. The early
source comparison reused the nearby finite cyclotomic criterion, without
claiming a direct source application or originality. This is a reviewed
paper obstruction, not a Lean result or a positive M4 step.

Production integration began06:00:57 with06:06 reassessment and06:12 endpoint,
using `/tmp/pi-m4-column-resonance-integration-20261128T0600Z/`: three owned,
141 protected and11 unrelated identities. Exact-diff review and affected
checks still gate publication. A separate weaker-correlation inquiry began
near05:59, with06:05 midpoint and06:10 endpoint. It tests whether the exact
dependence can help while retaining integer parts modulo each cofactor;
dropping them or assuming a small real tail is small in orbit average would
repeat the archived gap. V/M4 remains open and research continues.

The separate production integration review completed06:04:27 with no D/I/Q
items. It independently matched all nine frozen entries, three live postimages,
141 protected and11 unrelated identities, the accepted sketch/capture and
publication facts. At06:05 reassessment, before the planned06:06 checkpoint,
retain final affected checks and publication. The mathematical owner is unchanged
after review; only factual completion status follows. The weaker-correlation
inquiry retained its separate06:10 bound; no result from it is adopted here.

## 2026-11-28 — Actual modular comparison at dyadic anchors

The actual-column dependence commit is
`61837e1db23bf9911e365fed338354ee927e7882`, parent4fa0f76. Commit838055,
post-commit b123e6, push721d44/32266c and remote414ff3 verified publication
at06:07:43 UTC. All three owned blobs matched, the index was empty, and
141 protected plus11 unrelated identities were preserved. Final documentation
7f2db2, working/staged whitespace fbaaa2/21280f and scope666b66 passed.
No PR or repair. Receipt:
`/tmp/pi-m4-column-resonance-integration-20261128T0600Z/publication.json`.
Remote431fcd, checked before the06:21:32 clock, still matched; there were
no unpublished commits.

The weaker-correlation inquiry completed06:05:26, before its06:10 endpoint.
Report `/tmp/pi-m4-resonance-remainder-20261128-0600/report.md`, hash
`10a7fadf1d84c0ed9d06ef03139198546a9b8e610eb7ce78f250fec51edb816d`,
was read bcc776 and hash-checked87dce5. It found no new positive input:
the proposed square-summability estimate still loses integer parts modulo
the cofactors. This records its completed discovery outcome only; its
unreviewed mathematical formulation is not adopted.

A new modular-comparison cycle began near06:09, with06:16 midpoint and06:23
endpoint. Parent redirected the question before06:14:36 to exact dyadic
coefficient cancellation in the actual tail. The worker froze06:19:09 in
`/tmp/pi-m4-modular-shadow-20261128-0609/`. Report hash
`99e7056e00299d572eb4f91fdd62c30bb16e2b8c0acc7c683a47093222f54a89`;
manifest `797f536951fdb04d9e71a9854c9c2a868ce1a44d8f5d615b2034d6e5901c8902`.
All four entries matched in7b424d. Parent checker0d6868 passed32 symbolic
remainder identities,32 moment/coefficient checks and797 parameter bounds;
no actual phase, prefix, denominator, digit or orbit census was performed.

The [owner](m4-fourier-windows.md#dyadic-anchors-give-later-modular-shadow-blocks)
records the new actual-tail estimate and exact remaining target-placement
premise. Separate argument review completed06:23:41 with no D/I/Q items.
Early primary-source inspection found related Gregory-tail radix cancellation;
root's subsequent bounded public Lean queries found no exact candidate.
Source formulas are contextual, not imported into the proof, and originality
remains undetermined. The new result is paper mathematics, not kernel checked.

Production integration began06:22:46, with06:31 reassessment and06:40 endpoint,
in `/tmp/pi-m4-dyadic-shadow-integration-20261128T0622Z/`. Six owned,
138 protected and11 unrelated identities were recorded before edits. Exact-diff
review and affected checks gate publication. A separate follow-up started
near06:21, with06:31 midpoint and06:39 endpoint, testing whether the actual
grid construction extends to nearby dyadic anchors. Its candidate remains
unadopted pending a frozen report and separate review. No target placement
or V/M4 acceptance has been obtained; authorized research continues.

At06:31:30 reassessment524eaf, all138 protected and11 unrelated identities
still matched. Documentation42bd0d and whitespace7d0109 had passed. The
compatible-anchor worker had completed06:28:32, before its midpoint, and
separate criticism was underway. Its report
`/tmp/pi-m4-dyadic-grid-compatibility-20261128-0622/report-v1.md`, hash
`57134a94c5a024ba5d6608fd534980f43e0077d19e8d0da643931c466d334ef6`,
was read7dbdd3; all three manifest entries matched abe9a1. Parent e79413
reran its synthetic cutoff/odd-part checker successfully. Separate review
completed06:31:45 with no D/I/Q items. The accepted extension moves the
anchor forward while preserving the unique high17 pole, then consumes the
existing sieve at depth d+1. This establishes common anchors; it supplies
no selected-time hit. Both reviewed paper results belong in the same owner
and six-path integration; the06:40 publication checkpoint is retained.

A fresh target-placement inquiry began near06:30, with06:40 midpoint and06:49
endpoint. It tests whether freedom among the compatible anchors supplies a
new actual-numerator estimate, rejecting complete-period and generic-numerator
shortcuts already known to fail. After paper review completed, a separate
Lean cycle began near06:32, with06:44 midpoint and06:55 endpoint, to formalize
the nearby-anchor valuation, generic-grid application and unbounded dyadic
family. It owns scratch files only; production Lean adoption awaits explicit
immutable completion, root-interface checks and separate review. Neither cycle
changes the open selected-time intersection or V/M4 status at this checkpoint.

At06:40:02 reassessment8816a6, the full production review return had not yet
arrived, so its completion checkpoint was explicitly extended to06:46 rather
than bypassing review. The subsequently received return records recoverable
inspection clocks06:37:59–06:39:38; it had completed before the original bound.
All17 frozen entries, six live postimages,138 protected and11 unrelated
identities matched independently. No D/I/Q items were raised. The initial
broad read was truncated and the reviewer restored full guide/diff coverage
with narrow reads; no unavailable earlier clock is claimed. The mathematical
owner is unchanged after review. Only factual review-completion records and
final affected checks remain before publication; scratch Lean and actual
target-placement work continue under their separate bounds.

## 2026-11-28 — Checked nearby-dyadic grid component

The paired paper results were committed as
`7923f1badbe76d0c293659525eaa5daaa692b6e2`, parent61837e1. Commit d0019a,
post-commit2f3bf8, push853ac9/bf529d and remote65544a verified publication
at06:42:11 UTC. All six owned blobs matched; the index was empty and
138 protected plus11 unrelated identities were preserved. Final documentation
065bc4, working/staged whitespace661cdf/56ff02 and exact-stage2e4053 passed.
No repair or PR. Receipt:
`/tmp/pi-m4-dyadic-shadow-integration-20261128T0622Z/publication.json`.

The Lean worker's first clock was06:32:42, with06:44 midpoint and06:55 endpoint.
It froze06:43:07 after all eleven declarations, guarded audits and replay
passed, before the midpoint. Packet
`/tmp/pi-m4-nearby-anchor-lean-20261128-0632/`, ten-entry manifest
`6e8101d0a869b93f48701cdd2d1fd39d1484697cd92539a068497d77f5cf6780`,
matched completely in d8f6b2. Candidate hash
`8917e301b35c7d90e4a96367ce9a2f6c368365f3a059c2a7475ed51d31fc32cc`
was integrated unchanged as BBP/DyadicGrid.lean after explicit completion.
Compiler repairs in scratch were local-instance naming, nonzero sums, casts
and r+d versus d+r normalization; there was no missing mathematical step.

Parent integration began06:43:04, with06:52 reassessment and07:03 endpoint,
in `/tmp/pi-m4-dyadic-grid-lean-integration-20261128T0643Z/`: nine owned,
136 protected and11 unrelated identities. The early library-root build
8633db/0c31ad and root-only probe005141/77b160 passed. Native diagnostics
returned success, partial=false and no items. The exact audit adds eleven
complete types, eleven guarded axiom lists and six explicit boundary consumers.
Every new theorem uses exactly the three permitted axioms. Full build
6867e8/d0744b passed7243 jobs; Test0e8cb7/7db5e0 and38 process tests37b1c6
passed. Pin/formulation diff1d2634 was empty and protection94fc2b passed.
Independent production review and final affected checks gate acceptance.

The separate target-placement inquiry completed06:42:53, before its06:49
bound. Its report `/tmp/pi-m4-dyadic-anchor-placement-20261128-0630/report-v1.md`,
hash `0a4f85ccda3dce5b977045431c58e52eb3177957c988141dbb8dc4b9c37da8b4`,
was read d31191 and checked94fc2b. It found no new actual target-hit estimate;
the fixed-modulus source comparison did not control the varying actual phases.
Only that factual outcome is recorded; its mathematical observations and
source analysis remain unadopted. A changed comparison-model inquiry began
near06:45 with06:54 midpoint and07:04 endpoint, testing the new combined
resources against an existing avoiding forcing without rebuilding that model.

An independent analytic-contract/Lean inquiry began near06:44, with06:52
midpoint and07:02 endpoint. It is mapping the reviewed modular-shadow proof
to actual existing declarations and testing a first stronger BBP tail bound.
Its scratch results are unadopted. The grid formalization does not formalize
the analytic remainder or supply selected-time target hits. V/M4 remains open,
and these independent inquiries continue within the authorized milestone.

The06:52 checkpoint was assessed early at06:51:21 in6d726b: all21 frozen
entries, nine live postimages,136 protected and11 unrelated identities still
matched. Required executable checks were complete and review was finishing.
The subsequently received independent review records06:49:21–06:51:56 and
no D/I/Q items. It matched the production/worker sources, full audit contracts
and every packet entry, and retained caller execution/preservation receipts
as such. The code and audits are unchanged after review; only factual status
updates and final affected checks follow. The07:03 endpoint is retained for
publication while both independent scratch inquiries continue.

## 2026-11-28 — Testing the combined resources against the existing model

The nearby-dyadic Lean grid component was committed and pushed as
`0049319b74fa28e9afda81ed9ca7288094b76a06`, parent7923f1b. Commit91e5c2,
post-commit91251e, pushd4e995/fd4087 and remote9b5b2e verified publication
at06:54:38 UTC. Nine owned blobs matched;136 protected and11 unrelated
identities were preserved, with an empty index. Final documentationeb6b76,
working/staged whitespacea6f410/4826ae and exact-stage6575e0 passed.
No repair or PR. The publication receipt remains in the0643 integration packet.
Remote1b797a reverified0049319 at the next cadence; no ready commit was withheld.

The changed comparison test began06:45:17, reassessed06:54:06 and froze
06:59:06 before its07:04 endpoint. It proved the existing13-pole F retains
both original shadow blocks and common-anchor fine grids, while its selected
frozen phases all miss(3/4,7/8). The [owning argument](m4-fourier-windows.md#both-resources-alone-do-not-supply-selected-target-hits)
preserves the rational constant32/21, which pi's irrationality excludes.
This separates the two resources from the missing placement implication;
it does not refute actual V or identify a sufficient additional hypothesis.

Frozen report hashc5be0b1372c287d7189d1df6de96487213863a7c2020fff024ec5c79dc6592f0
is in `/tmp/pi-m4-combined-resource-test-20261128-0645/`.
The receipt's five hashes matched665fb8; caller checkerb61fb3 passed with
exit0 after source inspection. It checks universal polynomial identities,
the finite all-order integrality certificate, density tables and pole residues;
it computes no actual state. Separate paper review07:01:02–07:03:29 found
no D/I/Q items. The whole sketch cycle required no repair.

Documentation integration began07:10 UTC in
`/tmp/pi-m4-combined-resource-integration-20261128T0709Z/`, with07:16
reassessment and07:24 endpoint. Three owned paths,142 protected and11
unrelated identities were frozen3fc674. The exact source map is reused for
this extension of the same comparison; no new source theorem or priority claim.
Production-diff review and affected checks remain required before publication.

The independent analytic Lean worker froze its first packet07:00:12:
`/tmp/pi-m4-shadow-contract-20261128T0644Z/manifest-v1.sha256`, hash
`ce39c493b0800dd1557c22210807908cc4deb4b0f9cd8539577220aa870be458`.
It reports checked actual quadratic tail bounds, integral representation and
all-order numerator integrality. The successor inquiry, with07:12 midpoint
and07:22 endpoint, reports actual moment and signed factorial-remainder proofs
compiling in scratch. These are worker receipts, not adopted production or
independent code-review claims. The final modular-shadow theorem and selected
target visits remain outside the checked production result.

A changed actual-A inquiry tests the exact odd numerator residues just before
the integer-clearing times, asking whether they supply useful translated
comparisons or only another target-placement reformulation. Its07:24 midpoint
and07:34 endpoint require a justified use or a precise failure, not a further
countermodel taxonomy. No actual-state census is authorized. V/M4 stays open.

The07:16 integration checkpoint completed early: independent exact-diff review
ran07:13:37–07:14:57 and found no D/I/Q items. All nine frozen entries and
three live postimages matched; executable and protected-file receipts were
correctly retained as caller evidence. Documentationdcd696, whitespace77a2b3
and freeze/preservation53ba4e passed. No substantive repair followed; final
edits record review completion only. The mathematical owner is unchanged.
Final affected checks and publication complete this checkpoint, not M4.

## 2026-11-28 — Formalizing the actual finite tail expansion

The combined-resource comparison was committed and pushed as
`cb4a184b34cd4f9c81356930e3c0c479addead20`, parent0049319. Commit45ba40,
post-commit7e8b3b, pushf7e9b6/4e698b and remote6c8d40 verified publication.
All three owned blobs,142 protected and11 unrelated identities matched;
the index was empty. Final documentation62ac97, whitespace129786/31b211
and exact-stage7b4ef2 passed. No repair or PR; publication receipt is in the
0709 integration packet. The comparison limits a generic inference, not V.

The analytic worker's successor ran07:03:17–07:16:17, completing before its
07:22 endpoint. Its eight-entry manifest
`bf10a911b177948efa102e53c9f5206038903954d31fac39bc17e67de0b0d9a8`
in `/tmp/pi-m4-shadow-core-20261128T0703Z/` matched197687. Source
`a74bd1fb2b5d4817422e50dd7a719b661063e4a3c6f3ba22db14d05ac86bb5b8`
proves actual coefficient integrality, moment positivity/factorial bounds and
the signed remainder for all finite K at N>0. Parent read the complete source,
separate importing probe and report. These instantiate the previously reviewed
paper argument, using a finite integer recurrence rather than differentiating
an infinite transform. No new source theorem or originality claim is involved.

Production integration began07:18 UTC, with07:29 reassessment and07:40
endpoint, in `/tmp/pi-m4-tail-asymptotics-integration-20261128T0718Z/`.
Scope385af7 records nine owned,137 protected and11 unrelated identities.
The new BBP/TailAsymptotics module uses the actual existing Tail module;
nineteen public theorems and nine exposed definitions have concrete consumers.
Twenty-six helpers are private. The production namespace is BBPAsymptotics;
scratch diagnostics moved to Test.lean. No existing definition or proof changed.

The early root buildcb5508/19f365 succeeded but enabled style linters found
long lines and two `show` uses. Wrapping lines and using `change` cleared them:
a2c3f6/f19df3 passed7247 jobs without warnings, and native diagnostics returned
success with partial=false and no items. Root probe5afb5a/428f40 passed with
unused binder-name warnings; underscore names repaired those, and b3d3b7/ed38ea
passed silently. These were compiler/style repairs, not missing mathematics.

Full build30cf15/a6ad01 and38 process testscf1c81 passed. Initial full Test
1246ec/ef2759 failed because the new audit section opened only the inner
namespace; adding PiDisjunctivity locally repairs lookup of the actual tail
and coefficient. The theorem source and contracts were unchanged. The required
Test rerun and independent exact-diff review gate acceptance. Pina958d7 is
4.37.0-rc1; pin/formulation/old-tail diffa439c8 is empty.

The next arithmetic inquiry has07:28 midpoint and07:40 endpoint, using only
the immutable core in scratch. It reports integer clearing and the complete
original shadow bound compiling, pending a frozen packet and independent
review. This is not an adopted production result. The separate actual-residue
inquiry retains its07:24/07:34 bounds and the joint target-placement obstacle.
The analytic core closes concrete proof obligations; selected visits and M4
remain open.

The corrected full Test73cfba/f5f956 passed silently. Documentationa7c9b7,
whitespace1caecf and protectiondf723d passed; all137 protected and11 unrelated
identities match. The35 new examples are19 exact types,13 explicit theorem
consumers and3 definition consumers. All19 axiom guards passed. These checks
prepare the frozen production review; they do not replace it.

The07:29 checkpoint was assessed early at07:27:18 in076124: all23 frozen
entries, nine live postimages,137 protected and11 unrelated identities matched.
Independent review ran07:24:49–07:29:47 and found no D/I/Q items. It inspected
all716 source lines and the complete1187-line diff, exact audits and consumers,
and matched the worker/integration inventories. Execution and protected-file
checks remained caller evidence. No substantive repair was required; final
edits record factual acceptance only, followed by affected checks/publication.

The full-shadow worker separately froze v3 at07:26:37 and completed the
general s>=128 nonvacuity successor. Parent read v3 and verified all seven
entriesef9661. These packets remain unadopted pending their own integration
and review. The next worker slice checks the same-anchor combined statement
and exact finite target-transfer consumer, with07:43/07:55 bounds. It must
retain actual selected-time target hits as an explicit missing input. This
does not enlarge the accepted analytic-core scope or close V.

## 2026-11-28 — Full dyadic comparison and the retained phase obligation

The analytic core was committed and pushed as
`ae02a7a2b012935bbccc8b14acf460d434dab34c`, parentcb4a184. Commitbf6f71,
post-commitcb3d91, pushbe2fe6/180145 and remote1a3118 verified publication
at07:33:14 UTC. All nine owned blobs,137 protected and11 unrelated identities
matched; the index was empty. Final documentationc3a83d, whitespace8b58ba/da9d99
and exact-stage607b02 passed. No repair or PR; publication receipt remains
in the0718 analytic integration packet. Next cadence07:48:14 UTC.

Three immutable successor packets close the reviewed paper shadow/consumer
contracts in scratch. Parent read their full sources, reports and import probes:

- `/tmp/pi-m4-shadow-cancellation-20261128T0718Z/`: v3 froze07:26:37,
  seven-entry manifest3104f5c3fdcb8c03b0867e20a51d420480ed3536c743297ca88d869d4df8d7f9,
  matchedef9661. It checks finite integer clearing, the sign, all original
  floor/logarithm/real-power bounds, and the full v block.
- `/tmp/pi-m4-shadow-nonvacuity-20261128T0726Z/`: v3a froze07:29:35,
  six-entry manifestb964c7aa7b042a0971bb68f40da509393bbbc67961e7e7a9ebd4631e9c93fce8,
  matched7e701d. It proves h=1 admissible at every s>=128 and the first-block
  actual-tail consumer. Its proof uses elementary logarithm inequalities.
- `/tmp/pi-m4-shadow-consumer-20261128T0730Z/`: v4 ran07:30:49–07:37:27,
  before07:43/07:55 bounds. Seven-entry manifest
  63963c793d3120673b5954acc8cb68b5c03fe862c141a3d4d902766013873df2 matched90990a.
  It supplies one arbitrarily large common anchor and the exact finite target
  transfer with the actual prefix-hit premise and N+j+1 retained.

Parent integration began07:33 UTC in
`/tmp/pi-m4-dyadic-comparison-integration-20261128T0733Z/`, with07:44
reassessment and07:57 endpoint. Scope7e701d has ten owned,138 protected and11
unrelated identities. Two modules retain eight public theorems, three private
numerical helpers and one concrete error definition. Root/Test audits cover
every type and exact allowed-three axiom set, nine explicit theorem consumers
and the error body, including a conditional endpoint target(0,1).

Early shadow build32c69f/530430 passed with three long-line warnings; wrapping
those lines gave17efe2/c359ca clean7253 jobs. Shadow root probe01fe04/0bbb90
passed. Comparison root build0e7810/12739a passed7255 jobs, and its root probe
f2119d/a0ce12 passed. Both native diagnostic calls returned success,
partial=false and no items. Full build3e461b/b3ce86, Test61d31f/1dfd96 and
38 process tests4cc33d passed. No theorem or hypothesis changed in integration;
production review subsequently completed as recorded below.

The separate actual-coefficient inquiry ran07:12:31–07:24:49, with midpoint
07:23:53 before its07:34 endpoint. Its [paper result](m4-fourier-windows.md#translated-tail-comparisons-before-the-blocks)
proves exact pre-block residues and their fixed-t grid image, but does not
control the actual prefix floor branch. Reportcb47ad179f9373c41c275819a59fdc6be17cfd43515d2da909f9cbcf2994d26d
is in `/tmp/pi-m4-preblock-parity-20261128-0712/`; caller checker06f777 passed
and all three inventory hashes matchedd28567. An initial checker representative
assertion was repaired without changing the universal proof. Independent
review07:26:07–07:29:23 found no defects or improvements and retained Q1:
actual corrected-phase hits. Q1 remains unresolved and blocks V, not this
residue result. An estimated progress time was explicitly corrected; the
review's start/completion are actual observed clocks.

A supplemental prior-work check found Anashin's2006 p-adic dynamics abstract
and public Mathlib Mahler-basis documentation. Pinned source278262 confirms
the basis definition and natural-binomial identity; neither gives the actual
real floor-branch estimate. This is contextual source inspection, not an
imported theorem, a novelty conclusion or a new Lean proof of the residue grid.
The same elementary asymptotic source map still supplies the mathematical input.

A fresh-context recovery inquiry began near07:36 with07:46/07:58 bounds.
It is testing fixed-order rational tail approximations and exact radix clearing,
while retaining the distinction between failed integer clearing and possible
small nonzero modular residues. Its mathematics is unadopted. This changes
the approximation mechanism rather than relabelling the missing beta-phase
distribution. The full comparison formalization does not close that missing
mathematics; selected-time hits and V/M4 remain open.

Production review completed07:47:43 UTC after full inspection from07:45:20,
before the assigned07:51/07:55 bounds. The30-entry manifest is
255c382f9453d6855bd2a6e90f3a263d01fcb0fabdf8fc059b7cbfb70c88e99a;
the905-line diff is feaa1954668048beb6ff449254de662aced6d441eca3d28a37feb5da86aeaa0f.
Both guides and all original contracts were covered. No defects, improvements
or new questions; inherited pre-block Q1 remains unresolved and blocks V/M4.
The full return is captured outside the immutable inventory as
`review-full.md`, hash89691379f9d11c7840ae9711d6f1baef3d87e0aacf624d002bbb4143cab8bcb0.
All30 integration entries,20 worker entries and ten live postimages matched
for the reviewer. Execution and preservation receipts remain caller evidence.
Caller088d65 reverified138 protected and11 unrelated identities; remote1d3371
reverified ae02a7a at07:46:34, with no ready reviewed commit withheld.
Factual completion updates now prepare the accepted intermediate result for
publication; no Lean proof or mathematical contract changed after review.

The separate rational-tail inquiry completed its bounded test and froze at
07:48:15, before07:58; its actual midpoint was07:46:46. The scratch report
`/tmp/pi-m4-tail-rational-clearing-20261128-0736/report-v1.md` has hash
e44140f50e4160ca2bbcad1d9dbf0693f7cb1dfa9540584ed2dfeb3eee2a673a.
Parent read the complete report and receipt7c274b. Its proposed fixed-order
clearing obstruction remains unadopted pending separate mathematical review;
growing order, small nonzero modular residues and target placement remain open.

## 2026-11-28 — Rational tail clearing test and continued comparison search

The full dyadic comparison was committed and pushed as
`db3baef2ccd65dc437dcb3b1385813abacd5962a`, parent ae02a7a. Commit 9412b3,
post-commit ef9664, push 30851e/7c8eb5 and remote 78a62e verified publication;
receipt c43503 recorded it at 07:55:02 UTC. All ten committed blobs matched,
the index was empty and 138 protected plus 11 unrelated files were preserved.
Final documentation 9b3e4d, working/staged whitespace 07133d/f0792f and exact
stage 22a4f0 passed. No repair or PR. The publication receipt is in the 0733
integration packet. V/M4 remains open.

The rational-tail paper review ran 07:54:19–07:57:53, before its 08:01/08:07
bounds. It found no defects or blocking questions and one nonblocking I1:
derive the uniform factorial error bound from the existing moments. Parent
reconstructed that argument and included it in the
[mathematical owner](m4-fourier-windows.md#rational-tail-quadrature-and-exact-radix-clearing).
The first moments give a rational Gaussian correction, but every fixed-order
correction retains an odd denominator at sufficiently large dyadic anchors.
This excludes exact clearing only. Growing order, small nonzero residues and
actual target placement remain open. No Lean infrastructure was added.

Parent read the full report/receipt 7c274b and checker 59d7dd, reran the unchanged
checker 37881c with exit 0 and matched all three hashes c43503. Both primary
source pages 65–66 were visually inspected by parent as well as worker/reviewer.
The checker covers only universal formal-coefficient and one-node polynomial
identities; the all-order analytic and evaluated-gcd proofs remain paper work.

The three-document integration began 07:59:37 UTC, with 08:07 reassessment
and 08:13 endpoint, in `/tmp/pi-m4-tail-clearing-integration-20261128T0800Z/`.
Scope 3982d1 has three owned, 145 protected and 11 unrelated files. The complete
paper return is `paper-review-full.md`, hash
fc8f674237e2a2dcc66be0952fe048ce65ae6ed75a7087c36486ebdefb287126.
I1 is implemented and verified by the completed production review below;
final affected checks gate publication.

The next bounded comparison search has 08:08 midpoint and 08:18 endpoint.
It tests exact transformations of the actual rational exponential tail kernel,
asking whether a dual remainder can improve modular control or merely return
the unknown original phase. At most two candidates are allowed in that cycle;
new source connections require early primary/public-Lean checks. Symbolic
identities are allowed, actual-state censuses are not. This changes the failed
fixed-order clearing question without claiming a new visitation mechanism.

Exact production review ran 08:04:25–08:05:39 UTC, before its 08:08/08:11
bounds. The 202-line diff has hash
1a1b628d07006f59c6f28e16731621bc434a84b321f9f96a8e7ed652934a7b2d;
the ten-entry manifest is
d53272e7badb246aedf5ed9d9c591ff2ba3141c1c7b98f31b964b4cdd3259a48.
No defects, new improvements or blocking questions; I1 is implemented and
verified. Full return `review-full.md` in the 0800 packet has hash
f8cc4f5a0c29ad08fb6d4bbcafb3f3f5f4c74fb3bfb9f302d692ef8d8ba140ab.
All frozen entries and owned postimages matched independently; execution and
protected-file preservation remain caller evidence. Caller 9ef506 assessed
the midpoint at 08:06:58, verifying all ten entries, three owned files,
145 protected and 11 unrelated identities. Only factual completion records
changed after review; no mathematical claim or proof changed.

## 2026-11-28 — A second anchor family and the compatibility prior-work search

The rational-tail clearing record was committed and pushed as
`657bd34ac3a7193e9027c7bf9247e56e7b2d03dc`, parent db3baef. Commit e5f80a,
post-commit 735188, push 7d8a08/f8e655 and remote 851eb4 verified publication
by 08:09:03 UTC; receipt c23707 saved it in the 0800 integration packet.
All three committed blobs matched, the index was empty and 145 protected
plus 11 unrelated files were preserved. Final docs b79adb, whitespace
8abc49/587640 and stage 17e3f9 passed. No repair, new Lean changes or PR.

The parent tested an actual odd-factor anchor family. Its first external
clock was 08:03:32, following the algebraic candidate; the 08:12 endpoint
was met by freeze 08:10:55. The
[paper result](m4-fourier-windows.md#moving-the-first-block-to-five-times-a-dyadic-anchor)
uses one universal polynomial certificate to move the first signed block to
N=5*2^s, s=5 mod100. Classical irrational rotation then selects arbitrarily
large anchors in this family satisfying the existing nearby-grid conditions.
It supplies neither all original h blocks nor actual target placement.

Report `1f2db990324b5cb245bc6824d451d73da2df416ba9b938fc1b95bf70c9c08667`,
checker `24bd0657519fe8e96cad7b529fbc9bf8b6bbb9b9ce4f7d262191602158afbc86`
and receipt `d2602424b4c072641aa20e5749683e5e895843270ffeeae3bb79de63173360a3`
are in `/tmp/pi-m4-five-dyadic-anchors-20261128T0803Z/`. Checker bb37b9
passed without actual-state evaluation. Pinned source 8c6b35/a164dc supplies
an integer-multiple density declaration; the natural late-time bridge remains
explicit paper reasoning. Independent criticism ran 08:11:17–08:12:36, before
its 08:15/08:18 bounds, with no D/I/Q findings. Full return hash
`0bc03a4484ee0b2fc8b2bc23be796e478407d758674e747cb2bce425981ab987`
is captured in the current 0818 integration packet.

The user asked whether the already formalized compatibility theorem is original.
A separate targeted search ran within 08:05–08:18 and froze at 08:15:07.
It found close published analytic work and public Lean approximation/denominator
proofs, but no exact conjunction or stronger inspected theorem implying it.
The [owner's comparison](m4-fourier-windows.md#prior-work-and-originality-of-the-compatibility-statement)
now credits Chen–Zhang's actual BBP expansion, the public corrected-shadow
results, and the Gregory/Wallis method precedents. Originality remains unknown.
Search report `7f161bc00bd2c922811aadecd1cf2dbbf786dfa8e58db6ac46f4cf71b236e243`
is in `/tmp/pi-compatibility-originality-20261128-0805/`; parent read it fully
in 9df819 and visually inspected the two Chen–Zhang theorem pages at 08:13:45.
Public theorem signatures, corrected-prefix definition and date provenance
were inspected in 91e820. No external Lean build or axiom replay was performed.
One guessed local filename failed in 87d0b8; the actual saved public-prefixed
paths were found and read in b390f8/91e820. No mathematical evidence was lost.

Three-document integration began 08:18:08, with 08:27 reassessment and 08:38
endpoint, in `/tmp/pi-m4-anchor-literature-integration-20261128T0818Z/`.
Scope 5edb97 protects 145 tracked and 11 unrelated files. Exact production
review is complete as recorded below; final affected checks gate publication. No new Lean proof or V premise
is claimed. Separately, the tail-filter inquiry finished 08:13:28, with its
source-backed analytic result still under independent review; it is not
adopted in this scope.

Production review ran 08:21:56–08:24:09 UTC, before its 08:27/08:32 bounds.
The 228-line diff has hash
`ffe5e0ef31f137c9d2435ea04d384e90af1d4fd976e8122d48125080f56be8fc`;
the 13-entry manifest is
`f3f67f6417f49a700e999f53e15203122c7dd0b819e239bf2e5bbf4eb7d5a833`.
All entries and the 15-entry source inventory matched independently. No
defects or blocking questions; one nonblocking I1 identified a displaced
existing section anchor. Parent moved that unchanged anchor back before its
original Normal prime-power heading in 67e01b, without changing mathematics.
Full review capture `review-full.md` has hash
`e00d9b861a9ec4d2943563bc9e12231d0a0040d3e3d0874da5580fef76b06762`.
Caller midpoint 67e01b at 08:25:42 verified all 13 frozen entries, 15 source
entries, three owned, 145 protected and 11 unrelated files before that repair.
Remote d6ec76 reverified 657bd34 near 08:24 UTC during the required review;
no ready reviewed commit was withheld. Only navigation and factual completion
records changed after review. Originality, natural-time Lean formalization
for this new family and actual selected-time hits remain unresolved.

## 2026-11-28 — Filtered actual tails and a changed dynamics inquiry

The second-anchor and originality record was committed and pushed as
`e8cb5777f4571b5dac4aa8e8526f57d8249f2804`, parent 657bd34. Commit d14f0b,
post-commit ed415a, push 40c5cc/7a7f1c and remote b057f5 verified publication
by 08:28:26 UTC. All three committed blobs matched, the index was empty,
and 145 protected plus 11 unrelated files were preserved. Docs 751746,
whitespace 83be19/1265b8 and exact stage 0fe948 passed; a61a69 verified the
navigation repair without mathematical changes. No further repair or PR.

The tail-transformation inquiry ran 07:56:36–08:13:28, before its 08:18
endpoint; the scheduled 08:08 midpoint was observed at 08:09:03. The
[selected filter](m4-transforms-and-periods.md#a-fractional-shift-filter-gives-a-known-alternative-pi-representation)
removes the nearest real Borel pole and retains a pi period, but its series
is the known Ferguson formula. Its moment density is signed. A separate
absolute Cauchy remainder and exact dyadic clearing change constants while
retaining the factorial-order scale and explicit actual target-placement gap.
The other screened reciprocal-Lerch candidate returns the original identity.

The immutable 0756 packet has v1 report
`389d5270b4ad5da4da31c6918c89fb6354ba0dc0160b7848041a3ce8d0442e26`, checker
`2941ef7f59842b2565a03c293cdbafe02d0f4374f9c96cbf7d6ef80cb20b9203` and receipt
`f6a4ce0985b0d83539254d10c86f51d5b8040fd1e019f09fc27f4e27e2e22ff9`.
Parent read the full report ebe083 and checker/receipt 61ac62, reran the
unchanged checker 54f755 successfully and reverified hashes 4ca824. An earlier
checker trailing-zero comparison was normalized before freeze. An intermediate
factor-16 normalization error was corrected before the frozen paper argument.
Neither check evaluated actual states or certified the analytic proof.

Independent criticism ran 08:15:33–08:22:27. D1 found an omitted target-domain
premise; parent wrote v2 with only `0<=a<b<=1` added, retaining v1 untouched.
V2 hash `f2a96a71cd585553d06accd4cc88bb69b763c4f1fcfa7cf2676885fdc9932cf0`
and revision receipt `ef59417c2e47dbb92ea77acca68f37c399d1aaa0e58a8b30f0491e3b0119556b`
were verified in focused review. D1 is resolved. I1 requests explicit zero
density below 11/8; the owner implements it. Q1 retains unproved actual T_N
placement. Full verbatim review is in the 0827 integration packet, hash
`ca02c879153339b11b7d30d5c6913c6c51544dd509cadd234363befee7a8a414`.

The reviewer initially lacked local source captures. Parent retrieved the
primary Lerch v4 HTML and Bailey PDF in a8b911/264445, extracted math-preserving
text cd3c1c and rendered Bailey p.9 in 371d2f. Both parent and reviewer inspected
the formula/attribution; Lerch branch conditions were retained. Source captures
are in `/tmp/pi-m4-tail-duality-sources-20261128T0816Z/`; no source limitation
was silently treated as checked before the captures arrived.

Three-document integration began 08:28:26, with 08:36 reassessment and 08:45
endpoint, in `/tmp/pi-m4-filter-integration-20261128T0827Z/`. Scope 528f24
protects 145 tracked and 11 unrelated files. The transform owner's obsolete
opening review-pending status was replaced by per-result evidence links.
Separate production review is complete as recorded below; final affected
checks gate publication.

The changed dynamics inquiry has 08:34 midpoint and 08:45 endpoint. Its fresh
context first found the proposed solenoid representation already recorded;
it did not count that as new work. It is now testing exact applicability of
homogeneous-orbit and finite-matrix descriptions, retaining the actual initial
point and excluding circular insertion of the unknown phase. Its mathematical
findings remain unadopted. V/M4 and actual selected-time placement remain open.

Production review ran 08:36:40–08:38:16, before its 08:40/08:43 bounds.
The 275-line frozen diff is
`8f395c21fdba29ce82b8550c66f137d0c47b8454c4b8a80c69456defb0842f86`;
the 11-entry manifest is
`668fe17cc036dfaab9b55209a75abb7aff1b22463921bdad8d5327f2d1c10220`.
All entries, nine source entries, three owned postimages, 145 protected and
11 unrelated files matched independently. D1's domain repair and I1's zero
density interval are verified; Q1 remains open, with no new D/I/Q. Full return
`review-full.md` in the 0827 packet has hash
`d7a76d5e72e0af4d4c4563001fbdd74bcfcd646e486f76521078c7e4ea95bd9f`.
Caller 4f8603 reverified the same inventory at 08:39:35. The scheduled 08:36
midpoint was assessed at freeze 08:36:23: paper work was complete and exact
production review was the remaining gate. Docs 61c71f, working whitespace
15b92d and staged whitespace 819950 passed; final factual completion records
receive affected checks. No mathematical repair followed production review.

## 2026-11-28 — Exact cocycle source fit and a finite-matrix obstruction

The filtered-tail record was published as
`0bd22d755446b9a1f8491dd68c24d87e0b08fe4b`, parent e8cb577. Commit aa5019,
post-commit cff136, push df95cc/6d4839 and remote 1e376c verified the exact
three owned blobs and publication by 08:41:54 UTC. Docs c23007, working/staged
whitespace c4ab91/de0cf6 and exact-stage 6a0d76 passed. The index was empty;
145 protected and 11 unrelated files were preserved. No repair or PR.

The fresh cocycle inquiry ran 08:24:18–08:36:58, with observed midpoint
08:33:45 and endpoint 08:45. Its [two tests](m4-two-adic-reflection.md#two-precise-finite-dimensional-representation-tests)
find a failed noncontraction hypothesis for natural matrix products and exclude
an eventual rational observation of any fixed finite constant matrix orbit.
The second exclusion also holds for F, so it supplies no actual-phase selection.
The autonomous rational skew map remains available; general nonlinear or
quotient observations are not excluded. The initial solenoid proposal was
matched to the archive rather than counted as a new representation.

Packet `/tmp/pi-m4-cocycle-sourcefit-20261128T082418Z/` has report
`dfac0f319cbba4dc6b73b60516c2ec0c83375210b9e74f5bd67157416b0aa03c`
and eight-entry manifest
`79bc8745870680d08d09a82f476f2f5fda443b4df64066c4477d0a6ae55e2a2b`.
Parent read the full argument ab701b and checker/self-criticism 4caca0,
verified all eight entries f6b1e0, and replayed the unchanged certificate in
a separate directory 1256ab, exit 0. The certificate tests symbolic poles
and synthetic identities, not the universal paper arguments. The immutable
vector-domain supplement has hash
`1e1a0e5c6ecdc3139db41829f8279596993b30b705553f423238f8118d5bb109`.

Independent review ran 08:37:50–08:41:09, before its 08:44/08:49 bounds.
No defects or acceptance-blocking questions; I1 clarifies that polynomial
boundedness belongs to the o-minimal structure. The owner implements that
wording, now verified in production review. Full return in
`/tmp/pi-m4-cocycle-integration-20261128T0843Z/paper-review-full.md` has hash
`12af5056c6997c6dbfb2e51e0671b0912a2342bc0b310ebfcdd9fd6cf6d4c20c`.
Local PDF extraction was unavailable; caller-rendered BSX pp.3–5 and Schneider
pp.3–4 in 8c3d21/a67314 supplied the required primary pages. Both reviewer and
parent inspected the decisive BSX hypotheses; no source gap was ignored.

Three-document integration began 08:43:11, scope fef7a1, with 08:52 midpoint
and 09:03 endpoint, protecting 145 tracked and 11 unrelated files. Exact
production review is complete; final affected checks gate publication. No Lean changed.

The next algebraic test classifies fiber-preserving affine rational commuting
maps of Psi and compares the same class for F (08:50 midpoint, 09:00 endpoint).
Its consumer is a possible independent scalar action; an iterate alone supplies
none. A separate fresh-context inquiry excludes matrix/centralizer routes and
seeks a changed actual-phase discriminator (08:54 midpoint, 09:05 endpoint).
These research findings are not yet adopted. V/M4 remains open.

Production review completed 08:46:01–08:46:49, before its 08:50/08:54 bounds.
The 233-line diff has hash
`38cae916c2e306712d3d7b6d2db0d57cbfe3e208d1829d9ea7351e5a4eda39a4`;
the 11-entry manifest is
`f51f1b0632fc0d91896cb3bf1e83e8191420edd75bce3b2b689381103a09f264`.
All frozen entries, 15 source entries, owned postimages and protection hashes
matched independently. No D/I/Q beyond verified prior I1. Full return
`review-full.md` has hash
`7da76ac299cb85222ad84a4959c6b802122773a81418a4b262da4848964f7ee4`.
Caller 6bcb93 verified the same inventory at 08:49:10, before factual status
updates. This early completion serves the 08:52 integration reassessment;
the remaining work is affected checks and publication, without math changes.

## 2026-11-28 — The restricted commuting-action test closes without a visit

The matrix record was committed as
`94f4e8b19449a0f31caa2cf4d22d2f873033db84`, parent 0bd22d7, and pushed.
Commit d05bd5, post-commit c8564c, push c809bb/ae5f82 and remote 2e9392
verified publication by 08:51:30. Docs 645c06, whitespace 2903a2/f167f3 and
exact staging 8de448 passed. Three owned blobs, 145 protected and 11 unrelated
files matched, with an empty index and no post-commit repair or PR.

The commuting-action inquiry ran 08:41:51–08:47:33, finishing before its
08:50/09:00 bounds. The [restricted centralizer proof](m4-two-adic-reflection.md#the-affine-rational-commuting-maps-supply-no-second-action)
finds only integer iterates, both for actual A and avoiding F. The comparison
therefore gives no actual-phase distinction. This representation route is
suspended; broader centralizers are outside the result and have no new
visitation consumer. The separate growing-prime inquiry continues.

Immutable packet `/tmp/pi-m4-affine-centralizer-20261128T084151Z/` has report
`cf944362e504225cc10876eb5db70768befa8ab9d89d705bfe5b79d8f04e7e1f`
and eight-entry manifest
`2ab2c09006f5c53bc2c9ffed363ece1bb082f1c1a8b230ae50572ef6d6c698cb`.
Parent read the full report/checker 1ebeff, verified hashes 9e0b9c and replayed
the unchanged print-only certificate 37ff25, exit 0. It checks both weighted
profiles and fourteen symbolic rational identities, not arbitrary maps.

Independent review ran 08:48:50–08:51:24, before its 08:54/08:59 bounds.
No defects or new improvements; author I1's fiber-domain clarification is
verified. Q1 retains broader classes outside scope; Q2 retains no actual-phase
consequence and the route suspension. Both primary PDFs and five caller-rendered
pages were inspected. Full return in the 0853 integration packet has hash
`7443165fa483ee5a24b6c5a67da16bf354e3faef8314874a47d755d13bceabf8`.
Two unavailable pdftotext calls supplied no evidence; preserved renders did.

Three-document integration began 08:53:44, scope 41632d, with 09:00 midpoint
and 09:08 endpoint, protecting 145 tracked and 11 unrelated files. Exact
production review is complete; final affected checks gate publication. No Lean or dependency
changed. The growing-prime test has observed midpoint 08:53:24 and endpoint
09:05; its findings remain unadopted. V/M4 and actual target placement are open.

Production review ran 08:56:21–08:57:43, before its 09:00/09:03 bounds.
The 157-line diff has hash
`a83f22361fe84307004467d3b9884e9ee426282dfff317ef706264c238024f0e`;
the 11-entry manifest is
`20b82e0090b2647272ef9840e291807cafb9de9d092eec59893aa9d8f612c4e6`.
All frozen, 14 source, three owned, 145 protected and 11 unrelated entries
matched. No defects; author I1 preserved. New nonblocking I2 identified stale
preceding research-question wording; parent replaced it with a cross-reference
to the completed restricted test, retaining no second action. Q1/Q2 remain.
Full production return `review-full.md` in the 0853 packet has hash
`dde4a34343a4e320790b99d1df2e16ba6a5db0da5660608cc6ed93b560c938e2`.
Caller 047635 reverified every frozen/source/protection entry at 08:58:44
before that navigation/status repair. Early completion serves the 09:00
integration reassessment; no mathematical proof changed after review.

## 2026-11-28 — Growing-prime distribution preserves a positive avoiding model

The restricted-centralizer record was published as
`11a9f8b946d6036ef08d3045a3788863f4ee8680`, parent 94f4e8b. Commit c17392,
post-commit fea82b, push d41454/887b0a and remote a76571 verified publication
by 09:00:39. Docs 07c6f4, whitespace a0a907/fc1965 and exact-stage 1cd826
passed. The owner differed from its reviewed postimage only by I2's exact
navigation repair. The index was empty; three committed blobs, 145 protected
and 11 unrelated files matched. No post-commit repair or PR.

The fresh-context inquiry ran 08:42:57–08:59:34, with observed midpoint
08:53:24 and endpoint 09:05. Its initial Pade/language idea matched archived
failures. The [changed growing-prime test](m4-fourier-windows.md#growing-prime-projections-and-the-unscaled-branch)
instead finds complete cycles between activations, uniform unit survival at
growing depth and an applicable complete-subgroup source estimate. The same
prime, horizon and global multiplier work for actual A and positive avoiding F.
This closes a projected short-piece question but rejects the projected-only
visitation consumer. No unscaled hit or new Lean theorem is supplied.

The immutable packet `/tmp/pi-m4-variable-prime-projection-20261128T0843Z/`
has report `657acff4f1c792af82609c9c16fc1f39c0b3aaf7add0b25f07e63d37dbab3286`
and 14-entry manifest
`fbcc558fcd247423d638c9c4c34743a47037f0b1da0c07720684d97ad0fa6da5`.
Parent read the full report cd5d8d and checker e18420, verified the inventory
3d3c16, and replayed the unchanged checker dbec69: 10,818 assertions, exit 0.
Parent receipt `/tmp/pi-m4-variable-prime-parent-receipt-20261128T0901Z.json`
is byte-identical to the worker receipt; 94f090 reverified all originals.
These are synthetic/universal-identity checks, not actual-prefix computation
or certification of the analytic inputs. Both source pages were inspected.

Independent review ran 09:00:40–09:04:16, before its 09:07/09:13 bounds.
All D/I/Q categories are empty for the scoped paper claim. Source inspection,
exact clocks, factorial height, initial mass, common multiplier and positive F
comparison all passed; mixed statistics and actual placement remain open.
Full return in `/tmp/pi-m4-variable-prime-integration-20261128T0902Z/` has hash
`6e3d28b7312850e1c16c9d68e3598bcf90402b95e5381cebad2ef7864ed94734`.

Integration began 09:02:30, scope aa0a39, with 09:12 reassessment and 09:23
endpoint. It protects 145 tracked and 11 unrelated files. The owner's obsolete
opening exception for only one Lean probe was replaced by per-result status
and a link to the checked full comparison. Exact production review is complete;
final affected checks gate publication; no Lean changed.

The next mixed-prime cycle has 09:12 midpoint and 09:22 endpoint. It must
restore the complementary integer branch and full conductor, test exact
source hypotheses and compare the same statistic with F. Separate marginal
distribution or a repeated full-CRT reformulation does not meet that endpoint.
Its findings are unadopted. V/M4 and all actual-hit premises remain open.

Production review ran 09:08:51–09:09:54, before its 09:13/09:17 bounds.
The 254-line diff has hash
`338394d1fe84d6507fcdbd949082024618b9e4fe62105cf0a0dcfa39b690557d`;
the 11-entry manifest is
`7e481f602c772a336aef4312110ea3d0e004503b1fecf02459190fdfe02415d8`.
All entries, 16 source files, four worker-input identities, three owned,
145 protected and 11 unrelated hashes matched. D/I/Q remained empty.
Full production return `review-full.md` in the 0902 packet has hash
`1e0052ce026e0fdc8f839740b501c0cf360a2e7e4d18334a8fc3cb4547e52c82`.
Caller 9bb698 reverified the complete inventory at 09:10:46 before factual
completion updates. This early completion serves the 09:12 reassessment;
only final affected checks and publication remain. No proof changed after review.

## 2026-11-28 — Joint two-prime cancellation and a correlated complement

The growing-prime record was committed and pushed as
`88b9d48c6c2a7a0c845bc19e3c63dae7b64d5c90`, parent 11a9f8b. Commit c38b82,
post-commit 82dabe, push 56f258/39145d and remote 71b7fc verified publication
by 09:13:47. Docs b16f6a, whitespace 454e4b/c8b1af and exact stage 306968
passed. Publication receipt e301a5 records the unchanged committed blobs,
145 protected and 11 unrelated files. Remote equality was checked again at
the subsequent directions, including 84409b at 09:29. No empty commit or PR.

The [joint two-prime test](m4-crt-phase.md#joint-two-prime-cancellation-still-leaves-the-complementary-phase)
ran 09:01:47–09:19:48, with midpoint 09:11:18 and endpoint 09:22.
Bourgain–Chang's few-prime-factor source applies to the joint projected
factor after an explicit split into periods and a remainder. Restoring the
actual complementary factor retains both the forcing and exponential
conductor. The fixed positive F has normalized projected and restored means
tending to zero and one at frequency21, with complementary squared variation 2N+o(N).
This rejects the proposed joint-projection-only consumer; it supplies no
actual A correlation, variation or selected hit.

Immutable packet `/tmp/pi-m4-mixed-prime-restoration-20261128T0901Z/` has
report `0b3b4de076b994f54fa0800ac3e3b56ce843d48041c0ad2751083bfaf75baa17`
and 14-entry manifest
`3b31636aac44d41c2ff5e52d1e5e4561d8c944bc70ad217de3181fc6d54e65e9`.
Parent read the full report e9b2c4/19667d and checker 8e6aee. After the
09:24 replay output was lost to context truncation, 82e3a4 explicitly replayed
to a fresh receipt and returned exit0. It passed 60,791 synthetic/universal
checks, of which 55,582 are elementary division/remainder bookkeeping.
Neither the source theorem nor asymptotics follow from those finite checks.
20d2f3 verified the identical receipt and both 14-entry original inventories.
No actual A/D/F prefix, denominator, digit, carry or orbit was computed.
Parent and reviewer inspected the preserved printed source pages38,42,43.

Independent review ran 09:22:36–09:28:26, before the 09:35 endpoint.
No blocking defects. I1 requires transitions to stay below H; I2 restricts
the ordered-partial lemma to offsets1,...,8. Both are implemented in the
production draft. Q1 actual correlation and Q2 actual variation remain open.
Full return in `/tmp/pi-m4-mixed-prime-integration-20261128T0932Z/` has hash
`28581d4c5bf289cfecf74c36b5bbcd9e2a9fa1c02fca4e16d2cafddfbaf3c2e5`.

Integration began 09:30:49, scope 20d2f3 with disjoint protection corrected
in a1c873, midpoint09:40 and endpoint09:49. Three documents are owned;
145 tracked and 11 unrelated files are protected. Exact production review
is complete; final affected checks gate publication. No Lean or dependency changes.

The next diagnostic tests the variation budget needed by summation by parts
against the exact actual complementary recurrence, midpoint09:33 and
endpoint09:44. A separate recovery tests moving-target Subspace Theorem
hypotheses against the four-pole recurrence, midpoint09:27 and endpoint09:38.
Neither inquiry's findings are adopted here. M4/V and the target-time
intersection remain open; a reviewed obstruction does not end the research.

Production review ran 09:34:21–09:35:45, before its 09:40/09:44 bounds.
All 295 diff lines, 11 packet entries, 31 source entries, three postimages,
145 protected and 11 unrelated files matched. Manifest hash
`112b9d06f1d69c82f685dad603151696ef0b417126d54911c88d6c28f9713821`;
diff `dc88c8a362be3656d5192b0d51f4fc246deabbfe1d5ecbaead60829c19b20892`.
No defects; I1/I2 verified. I3's limit wording is implemented in the log;
Q1/Q2 remain open. The mathematical owner is unchanged after review.
Full production return in the 0932 packet has hash
`a2b8c4667ee76bdd04b074a17762feb517d3f1b775dbab3bafe091c2b86a919b`.
Caller 461ab4 reverified every frozen/source/protection entry at 09:37:18
before I3 and factual status updates. Early review completion serves the
09:40 reassessment; final affected checks and publication remain.

## 2026-11-28 — Complementary variation and moving-target source limits

The joint-projection record was committed and pushed as
`4951e0004727d9cb1bdeca595d7758374af7866f`, parent 88b9d48. Commit d96b78,
post-commit 009b7f, push 980103/120acb and remote 362bf7 verified publication
by 09:38:23. Docs 88ab55, whitespace df60d7/669874 and exact stage1f0820
passed; the mathematical owner was unchanged after review and log I3 was
verified. Receipt a44cb7 records publication. Three committed blobs,
145 protected and 11 unrelated files matched; no post-commit repair or PR.

The [variation diagnostic](m4-crt-phase.md#complementary-variation-requires-more-than-the-finite-arithmetic-data)
ran 09:24:10–09:38:10, midpoint sent09:32, endpoint09:44. It quantifies the
position-sensitive Abel cost and the coarse sufficient budget. Small actual
variation forces a fifteenth-root shadow, but the restored pi approximation
retains denominator15P|h|16^N and gives insufficient precision at J=o(N).
Alternative entries preserve exact entry denominator, floor, projections and
future A while permitting tiny or linear variation. They lose initialization.
No actual regularity follows; the ordinary-variation repair is suspended.

Packet `/tmp/pi-m4-complement-variation-20261128T0924Z/` has report
`a290c8c05b197932c4050c3556a194777e199a5345c952030a8315c1d734591d`
and 11-entry manifest
`907fdf686850709a108e455b23782f9de1daa9f016793ebd2f2d39bb7d1153d4`.
Parent read all report/checker text in 6857b9/91bc3f/1c4faf and the DLMF
formulas0cb8e0. Initial receipt comparison f50c38 failed because the author
receipt wraps the result, not because the checker failed. Inspection044d72
identified that schema; 09747d replayed and compared its `result` exactly:
501 synthetic assertions, exit0. No analytic or actual-state certification.

Independent variation review ran 09:40:28–09:42:40, before09:46/09:55.
No defects; I1's canonical r_0, m|M and explicit CRT difference are implemented.
Q1 actual Abel regularity and Q2 actual entry selection remain open.
Full return in `/tmp/pi-m4-variation-moving-integration-20261128T0941Z/`
has hash `914ddf99882f35c5eaf1c4df60ca15a3a9bef1438bd64c143465256df26f1da1`.
All11 packet entries and both preceding14-entry packets remained intact.

The independent recovery's [moving-target test](m4-language-auxiliaries.md#moving-target-approximation-retains-degeneracy-or-insufficient-precision)
ran 09:17:22–09:33:58, midpoint09:27:02, endpoint09:38. Ru–Vojta's
forcing-centered forms violate coordinate independence on a recurring-carry
subset. Constant forms repair applicability but their fixed-place proximity
is only O(log n), below the linear-height budget. Even labels supply no gain;
the same mechanism works for F. No actual odd-carry or visitation result.

Packet `/tmp/pi-m4-moving-target-test-20261128T0923Z/` has report
`6a32d645216d044f97ca1ca7077a26c0b7dccefcd55c425045c353688f767dc4`
and 15-entry manifest
`172ab97d0bbf28a8e337b3d0206fbc5b215140ba3aff41e2023e52e49882baa2`.
Parent read report c5855e/daadf8 and checker b4f239; eff6cb verified all15
entries, e70810 replayed786 formal/synthetic assertions with exit0, and
09747d saved an exactly matching result. Parent visually inspected Vojta's
printed pp.552–554; no external proof-chain or Lean audit is claimed.
Independent review ran09:35:01–09:39:13, before09:43/09:50. No D/I;
Q1 admissible strong approximation and Q2 other representations remain open.
Full return in the0941 packet has hash
`2ccacbe8c9bcba85d8af95972c003373b229d41c42ad93fc8c5a6983d43b3850`.

Four-document integration began09:40:23, scope f50c38, with09:51 reassessment
and10:07 endpoint, protecting144 tracked and11 unrelated files. Both paper
reviews and exact production review are complete; affected checks gate publication.
No Lean, dependency or theorem-contract change. A fresh recovery began with
remote equality at09:38:23, midpoint09:49 and endpoint10:01. Its candidate
Euler-product/parity mechanism is exploratory and must distinguish archived
Dwork and bounded-Dold failures before adoption. V/M4 remain open.

Production review ran09:47:04–09:49:33, before09:52/10:00. All378 diff lines,
14 packet entries,60 source entries, four postimages,144 protected and11
unrelated files matched. Manifest
`a14c1a07c7424bb87f9e0703ed60ec3c292c534a4f4cfdf63da55b0c8a3ddc0b`;
diff `9db7f5f8f37cbd16b523c7d494f49c28a6cf03e299e369bc80d2c7557c4b1075`.
No defects. I1 verified; I2's projection time range is now expressly within
the fixed horizon. All four open obligations remain. Full production return
in the0941 packet has hash
`492b6410a3300e681279b48338a68000e7f8b34c3877822b9f168610f4f72fb2`.
Caller eda1bf reverified every frozen/source/protection entry at09:50:42
before the exact I2 clarification and factual status updates. This early
review completion serves the09:51 reassessment; final checks/publication remain.

## 2026-11-28 — Euler squares, radial periods and the retained state factor

The variation/moving-target record was committed and pushed as
`ecc01aec2108dd80e51be9ac700ec3f0c58a4e1b`, parent4951e00. Commit02d6ae,
post-commit318681, push a7d39c/07084b and remote837b01 verified publication
by09:51:47. Docs c7af86, whitespace a32366/fe8f3e, exact stage cda4a8 and
exact I2 owner replacement95f38f passed. Receipt701c87 records publication;
four committed blobs,144 protected and11 unrelated files matched. Remote
equality was rechecked at09:56:37 in b9622b for the subsequent result.

The [changed Euler-product test](m4-generating-functions.md#formal-squares-can-retain-a-transcendental-radial-exponent)
ran09:39:23–09:55:30, observed midpoint09:49:06, endpoint10:01. The earlier
09:47:52 update prematurely used the planned midpoint label and was corrected.
An exact four-pole integral gives a transcendental unweighted exponent L,
but an integral formal square can have exactly that radial exponent and a
finite positive leading constant. Actual Q_k=P_A*J_y retains the whole
selected-state factor; Q_k and J_y both have infinite radial order. The
candidate fails before it can distinguish the actual phase or positive F.

The parent proposed a separate [root-of-unity continuation test](m4-generating-functions.md#the-forcing-product-itself-has-a-natural-boundary),
independently reconstructed and frozen09:57:41. At each primitive root of
order m>=3, P_A has a noninteger radial exponent between0 and1/2, ruling
out meromorphic extension through the dense set. This generic positive-weight
mechanism also holds for F; it supplies no parity or visitation conclusion.
The remaining consumer needs independent control of the same J_y quotient.

Packet `/tmp/pi-m4-euler-radial-test-20261128T0948Z/` has original report
`e3b95a17f63f1e8bae9be3fcf7f12dcc01f142836ea64d3c8f0ff47aa362ce96`
and seven-entry manifest
`515d37406fe09622276b444f6bf0a659b3d9ec56382afe1cba8462f3892d1ea2`.
Supplement `3809911afc8dc1d95a5cda5a4a093975f9405cb83be13605f252f6a6088e2e33`
has three-entry manifest
`f72e0c9736a0554b9ac693d03994d78949b0a72bb7c913d74145af272cb03a08`.
Parent read both reports23f942/dde48c/221783, checkers fdde30/db9358 and
visually inspected Pomerat–Straub p.1 and Baker printed p.20. Because both
checkers write receipts, unchanged copies ran in
`/tmp/pi-m4-euler-parent-check-20261128T0958Z/`. Replays be6ede and6dbf17
passed1,700 and1,057 exact assertions, exit0, with byte-identical receipts.
cd95d0 verified every original/supplement entry remained unchanged.
The finite checks certify neither convergence nor Baker nor actual visits.

Independent paper review ran09:57:29–09:59:45, before10:05/10:12.
No D/I. Q1 selected-state control and Q2 other specified normalizations remain
open. Full return in `/tmp/pi-m4-euler-integration-20261128T0959Z/` has hash
`8b5e6e5f3838ea5aec817215b2be12080121eaee1f30596ec50a4b722b0002de`.
The Baker PDF identity and both theorem pages were checked, without auditing
their full proof chains or claiming Lean certification or originality.

Three-document integration began09:58:48, scope6dbf17, midpoint10:09 and
endpoint10:24, protecting145 tracked and11 unrelated files. Exact production
review is complete; affected checks gate publication. No Lean or dependency changes.
The next bounded investigation checks an exact global adelic/radius-product
source against the actual coefficient denominators and forbidden-word premise,
midpoint10:12 and endpoint10:23. Its claims are unadopted. C_odd/V/M4 remain open.

Production review ran10:05:58–10:07:19, before10:11/10:17. All279 diff lines,
11 packet entries,17 source files, three postimages,145 protected and11
unrelated hashes matched. No D/I; Q1/Q2 remain. Manifest
`10cb4ad06ee293e538eccc770322647fecd9e3cfdd1a39bceff046aca77e3465`;
diff `0820b983d66dc51e7add35474073ee7251b5bbb313bd2751401090206ced2712`.
Full production return in the0959 packet has hash
`2da7e8de140ca6ab804e53336bac508cca71053236d05b2f8ed683843fc79757`.
Caller3dc171 reverified every frozen/source/protection entry at10:09:22
before factual completion updates; the mathematical owner is unchanged.
Early review completion serves the10:09 reassessment. Final affected checks
and publication remain; the global adelic inquiry continues independently.

## 2026-11-28 — Arithmetic sizes and the same-function continuation gap

The Euler radial/natural-boundary record was committed and pushed as
`5e0950474be3168f899a59fb748c0a41c4aaf042`, parent ecc01ae. Commit47989b,
post-commit751236, push5c23ed/975f96 and remote e59601 verified publication
at10:10:26. Final docs42c76e, whitespace3efe19/1fd3c4 and exact stage65e7c9
passed. Publication receipt a34f24 preserves the three committed blobs and
145 protected/11 unrelated files. Remote c216e5 reverified the same head
after the next direction began; no reviewed commit was waiting to push.

The [global arithmetic-size test](m4-generating-functions.md#global-arithmetic-size-retains-an-actual-continuation-gap)
ran from the10:01:32 assignment through10:17:59, midpoint10:12:01,
endpoint10:23. An earlier update used a premature10:07 label, corrected to
the observed10:04:51. The actual state series has local radii at least1,
yet a vanishing arithmetic-size product and exact rho=0, sigma=tau=6.
The positive F comparison has tail cost8. Neither direct algebraization
criterion applies to Y. For integral K, one centered p-adic meromorphy disk
of radius>1 would force rationality, contradicting K(1/16)=pi; a hypothetical
even half-tail has the same obstruction. Avoidance supplies no continuation.

Frozen packet `/tmp/pi-m4-adelic-size-test-20261128T1003Z/` has report
`a821400fe730f9f9eefd32e2bf2f6b5e399468c83413d07ce59e56d36cda3c61`
and15-entry manifest
`7773bab53a4416de9a4e2f82c5c0a9f08f70cef28cb16f65c5a09136b35b054b`.
Parent read the full report/checker and inspected Bost–Chambert-Loir pages
10,11,13,14,48,49 and Chambert-Loir printed196; the PNT slide3 was reused
with unchanged hash. A byte-identical checker copy in separate scratch
passed796 assertions, receipt5f0328, exit0, with a byte-identical receipt.
All original files remained unchanged. These finite symbolic/synthetic
checks certify neither the source theorems, PNT, infinite limits nor V.

Independent paper review ran10:18:48–10:21:57, before10:27/10:35.
No defects or required improvements. Q1 avoidance-to-continuation and Q2
other specified adelic constructions remain open. Full return in
`/tmp/pi-m4-adelic-integration-20261128T1022Z/` has hash
`6a19a3108faea8816e1aaa382f2a2c59be0ebce32bffc208f390da963d15a3b7`.
It was fully recovered and read after compaction, not inferred from a
truncated tool result. Source proof chains, priority and Lean remain unaudited.

Three-document integration began10:20:42, scope f74ca6, with10:32
reassessment and10:47 endpoint, protecting145 tracked and11 unrelated files.
Exact production review and affected documentation checks gate publication.
No Lean or dependency changes. The meta-plan's fresh-context recovery began
10:22:49, midpoint10:34 and endpoint10:46, testing for a materially changed
actual four-pole argument. Its unreviewed ideas are not adopted here.
C_odd/V/M4 remain open; this negative result does not end the milestone.

Exact production review ran10:32:27–10:34:13, before10:38/10:44. It found
D1, an ambiguous sentence that read as an assertion of no odd carries.
The single replacement to "gives no odd-carry conclusion" was independently
checked against a separately frozen repair; D1 is resolved, with no remaining
or new defects and no required improvements. Q1/Q2 remain open. All251
diff lines,11 frozen entries,18 sources,145 protected and11 unrelated files
matched. Original manifest
`ba9e94f338071dbcb0207a54f96e6ed7c2b1058721b38ca8a6284d1d168c5537`;
diff `7b190efdf4d6d1bde8236ff225d2f7686b2c7689ec0d4405faa9ec313487a6b8`.
Full return in the1022 packet has hash
`8409da79667ab12fc55ec471b6ef03c0711ee35f769ab1d752ee62c36bddbd26`.
Caller c2b129 reverified the frozen/source/protection inventory and exact
repaired owner at10:35:41 before factual completion updates. The10:32
reassessment was the completed integration freeze5c8e9f at10:32:09;
final affected checks and publication remain. No mathematical owner change
follows D1. This integration defect is distinct from the no-defect paper review.

## 2026-11-28 — Stronger counting source, unchanged visitation gap

The arithmetic-size record is published as
`77aae52e12f54edf32960f2588d7d792552f356b`, parent5e09504: commit3b62c2,
post-commit e441bf, push688df3, remote7057bc at10:36:39. Docs827ee4,
whitespace67f1fa/aa8688 and exact stage a72809 passed; publication d908be
retains the evidence. Three owned blobs and145 protected/11 unrelated files
matched; D1 was resolved before commit.

Fresh-context recovery10:23:38–10:38:08, checkpoint10:34:09, endpoint10:46,
found a [stronger counting source with the same failed consumer](m4-generating-functions.md#restricted-elementary-counting-does-not-repair-the-source-fit).
Its contribution is the exact source contract and reciprocal-height check;
the exponential-growth/counting/floor obstructions were already known.
Packet `/tmp/pi-m4-restricted-elementary-test-20261128T1032Z/`, report
`564ccdf7d8be312b79722aa4f301ebb25a92e23ec730654ed9c5cdd9a4f19d5d`,
has20-entry manifest
`44965e7381778874b95e84bfe157822a7f7fbd818a73149c53b9824bd742fb39`.
Parent ab0a9e read the full report; ea0b3f verified all artifacts and the
four primary-page images were inspected. No numerical checker was needed.

Paper review10:39:29–10:42:09 found no defects. I1 implemented by linking
the already assessed recurrence instead of adopting it as new. Q1 applicable
counting/witness construction and Q2 actual odd-carry count remain open.
Full return in `/tmp/pi-m4-counting-integration-20261128T1041Z/` has hash
`8f521620afdc12e1bf2eeba304d95e541663fcaae1ff3f7d8a18b747d4bb2357`.
Three-document integration began10:39:40, scope bee716, midpoint10:49,
endpoint11:00. Exact production review and affected checks remain required.
Separately, the10:37–11:01 recurrence inquiry was narrowed after archive
screening to the even-carry gap and one growing-order residual test; its
results remain unadopted pending review. No Lean change or V/M4 advance.

Production review10:44:43–10:45:21 passed with no defects/new improvements;
I1 closed, Q1/Q2 retained. All112 diff lines,11 packet entries,21 sources,
145 protected and11 unrelated files matched. Manifest
`ef9f08411179175ff5f60e075dd6307b0bb2919ecad84093fd6a0f91898555fe`;
full return in the1041 packet
`090df8781a3923484d33a70e68f6528b384ca98c2711477c7b0008884b380740`.
Parent00c5ad reverified all inventories at10:46:57 before factual updates
only; the mathematical owner is unchanged. Early completion serves the10:49
reassessment. Final affected checks and publication remain.

## 2026-11-28 — Even carries and the cost of growing differences

The counting addendum is published as
`91dcf04cc3ad23d991fbfc1ca0944340361dd37c`, parent77aae52. Commit ccd000,
post-commit987ecf, push d5a486 and remote d73c57 verified publication
at10:49:57. Docs491b07, whitespace ee8ec3/1e4d90 and exact stage9628ca
passed; publication receipt4a0864 retains the evidence. Three owned blobs
and145 protected/11 unrelated files matched.

The [even-stencil inquiry](m4-rational-forcing.md#even-carries-do-not-repair-growing-binomial-differences)
ran10:37:11–10:47:35, ahead of10:49/11:01. Archive screening found the
adjacent recurrence already assessed, narrowing the test to even carries
and one growing binomial-difference family. Root63e2ec then identified
that the universal17/2 barrier also followed the earlier norm lemma.
The author incorporated that overlap before freezing. Added evidence is
the family's exact all-order mass/content and an even exact-A comparison
that loses rational zero initialization; no new general barrier or V advance.

Packet `/tmp/pi-m4-even-adjacent-stencil-20261128T1041Z/` has report
`aa7f96eac19066366cddac2daeda100bf31ae79924ae66e8bc89adf198cb43cb`
and six-entry manifest
`34876bc178ecf4569fe2819c844cd8cde9312785743b8217eac66446cc1e0dc9`.
Parent2aa6d0/99b886 read report/checker and inspected Bell–Chen p.2.
An unchanged checker copy in separate scratch passed886 assertions3e6e06,
exit0;4a0864 verified byte-identical receipts and unchanged originals.
These are unevaluated polynomial identities and synthetic fixtures, not
certification of all orders, actual states, analytic limits or Lean.

Paper review10:50:58–10:55:19 found no defects or required improvements.
Q1 actual correlated error and Q2 selected growing-order nonvanishing remain
open. Full return in `/tmp/pi-m4-stencil-integration-20261128T1053Z/` has
hash `a2ef4f027d475dd8a2a2c068b83af71d6e217195fe57b801aa439ec527464d00`.
The parent proposed an elementary fixed-order argument removing Bell–Chen
as a necessary dependency. The separately frozen supplement completed
10:55:23, report97f5ce768cca54cea5851b6c15f5e87d1622972bd2ef8b141115fbadba440353;
its focused review is separate from the original verdict.

Three-document integration began10:52:03, scope96b849, midpoint11:05,
endpoint11:19. Exact production review and affected checks remain due.
Another fresh discovery cycle is authorized with11:11/11:26 checkpoints;
it must preserve actual initialization and identify a materially different
consumer before substantial development. Its ideas are unadopted. No Lean
change, actual-state census or C_odd/V/M4 acceptance is claimed.

Separate supplement review10:58:29–10:59:05 passed with no D/I. It checks
the Newton identity including d=0, polynomial degree cap, integer convergence
and rational constant-tail contradiction. Q1/Q2 and M4 remain open. Full
return in the1053 packet has hash
`65dae70ed62525dc0128e747d14fd0d96d11bd5def222bf3f1cabdda5f2c277d`;
supplement manifest
`079b1cfb2e26f202d83d795b5fd9040ffe238003fd638713e956df8f5705f9e8`.
Parent66ab20 read the complete supplement; no numerical check was needed.
The elementary proof removes the external finite-alphabet theorem dependency
for fixed-order nonvanishing, without adding an actual-history bound.

Exact production review11:00:50–11:02:23 passed with no D/I; Q1/Q2 and
M4 remain open. All187 diff lines,12 frozen entries,11 sources,145 protected
and11 unrelated files matched. Manifest
`61518e6e668da73beb83a1f526f37c0b6d23743decdddce3c8254518f0497b12`;
full return in the1053 packet
`ff3a846e53a38c49642d647fa808cf2a1cc1c72428bfd4f36e0c1513e0c1c210`.
Parent c43315 reverified all inventories and owned postimages at11:03:59
before factual updates only; the mathematical owner is unchanged. Early
completion serves the11:05 reassessment. Final affected checks/publication
remain; the fresh discovery pass continues independently.

## 2026-11-28 — Discovery reassessment without a new proof step

The even-stencil record is published as
`7e9bf7f21144dd3169fc39d250cf283f36d410c9`, parent91dcf04: commit478d5c,
post-commit cf6292, push ed5a11 and remote cd53c7 at11:05:18.
Docs4b8c39, whitespace84ed04/0a9edc and exact stage95893a passed.
The publication receipt is in the1053 integration packet. Remote checks
at11:14:16,11:23:57 and11:29:50 still matched; no empty commit was needed.

The10:56–11:26 discovery assignment completed early at11:17:28 without a
new mechanism. Parent8fe9b3 read its compact report in
`/tmp/pi-m4-cantor-tail-interface-20261128T1106Z/`, hash
`ae10a7b00dd684758c8497f66300211a7cf3bdbb1000b3023f4c32783a46076f`.
The source-fit calculation remains unadopted; its conclusion was overlap
with the existing [fixed-localization gap](m4-generating-functions.md#fixed-odd-prime-support-limits-a-common-hole-family).
The parent's11:08:20–11:09:35 congruence screen likewise found the proposed
prime-power refinements already in [the lift assessment](m4-prime-square-lift.md).
Neither screen warrants a new mathematical owner section.

Fresh-context recovery11:14:13–11:27:24 ended before its11:29/11:44 bounds.
Raw parity, generating-function divisibility, projective elimination and
sine-zero proposals returned to the archived floor-selection gap; no new
actual-history estimate survived. The complete worker return is retained
in `/tmp/pi-m4-discovery-checkpoint-20261128T1131Z/`.
These are inconclusive discovery outcomes, not new impossibility theorems.
The meta-plan therefore shortens the record and changes the discovery question:
the11:29–11:52 source inquiry, midpoint11:40, asks whether a fixed-number
restricted-digit theorem gives more than ordinary approximation bounds for
logarithms or arguments of algebraic numbers. Source applicability, including
the particular π value, must be proved before adopting an estimate.
No Lean change, actual-state census or C_odd/V/M4 acceptance. Research continues.

Two-record review11:32:07–11:33:01 passed with no D/I; Q1 actual-history
estimate, Q2 source applicability and Q3 milestone obligations remain open.
All56 diff lines,9 frozen entries,4 sources,147 protected and10 untracked
files matched. Manifest
`e5c0296656551d3215cc574b0cb39ab5242771001792720a723311b660197902`;
full return in the1131 packet
`bcab9bdf93ff6c192b7de7edf397e6ef5f7005cb3fb53bc4fc290f478d27b200`.
Parent83c0e7 reverified integrity at11:34:06 before factual completion
updates. This review accepts the recording, not the unadopted calculations.

## 2026-11-28 — Fixed-entry height calibration and source limits

The discovery checkpoint is published as
`5cd3885ec43cf57b0d277225d5d7fdd855661dba`, parent7e9bf7f: commit09f57b,
post-commit e4835e, push9da4a9 and remote7a0cb6 at11:35:32.
Docs12c40d, whitespace6b41ef/8bbc31 and exact stage d73973 passed.
The1131 packet contains the publication receipt; remote240e05 still
matched at the12:00:52 clock observation.

The [fixed-anchor calibration](m4-generating-functions.md#fixed-anchor-height-bounds-have-an-approximation-ceiling)
distinguishes a fixed anchor from the earlier moving-anchor comparisons,
but supplies only a ceiling on a proposed height bound. The11:44 discovery
cycle completed11:54:59 before11:57/12:10. Parent dc3df8/324da8 read and
verified the two-file packet `/tmp/pi-m4-fixed-entry-height-20261128T1144Z/`,
report6d314ad632630bedaa51ef5d57a2769126bd083d53c5d0a90f8661f573fc3ceb.
Separate review12:03:28–12:04:51 found no D/I; actual setwise separation,
a positive slope and C_odd/V/M4 remain open. No finite checker was needed.

The11:29 source screen completed11:39:19 before11:40/11:52. Packet
`/tmp/pi-m4-logarithm-source-test-20261128T1134Z/` has report
e273c1c217bab0e7e425a832baee2e4effc9fd1a4d5c4edf155339c5b60eb6f1
and40-entry inventory
ba6553f33c851ad68c95abf8e8a8b739a21d89b142fc97912399ada29f9449da.
Parent f10253 read it, inspected four central source pages and verified
all entries in43230a. Review11:54:38–11:56:09 found no defects; I1 is
implemented as "initialized history" in the owner, preserving the frozen
original. Source applicability, exact-radix phase and M4 questions remain.

Full reviews are retained in `/tmp/pi-m4-fixed-entry-integration-20261128T1204Z/`:
source fd49c893380b3772683d56cb4c2cad6e8ef8f2882a9263d13524910d22483e28;
height c43001fb41744b53f356c2e040b4fc8eda529b8ce8d7f0f3c628d4276ae9b9a2.
Three-document integration began12:03:53 with12:11/12:24 checkpoints;
exact production review and affected checks remain. Independent12:00
geometry screening of the existing 1/n null gauge found no noncancellation
mechanism; its comparison is not adopted as a new theorem. No Lean change
or actual-state census. Research continues; V/M4 remain incomplete.

Exact integration review12:09:09–12:10:05 is complete with no defects or
additional improvements. Source I1 is closed; all source/height questions
and C_odd/V/M4 remain open. Full return in the1204 packet:
063b5b2494345d21758d1c329cd7d39b2158e2f83ce92c6bde27518d4b9d0c60.
Parent a43610 independently reverified the frozen/source/protected/live
inventories before factual updates. Remote822ca4 matched5cd3885ec43cf57b0d277225d5d7fdd855661dba
after the12:14:26 clock observation. Final affected checks remain due.

## 2026-11-28 — Additive and projected screens retain initialization

The fixed-anchor/source checkpoint is published as
`dd161b2d8167838f8e80fad99bf2b311d745406c`, parent5cd3885e. Docs34f637,
working/staged whitespace dc8b50/25370e and exact stage6ec65b passed;
commit2a0202, post-commit d19c08, push9b64ff and remote6f335e verified
publication. The1204 packet holds `publication.json`; remote865512 still
matched after the12:38:28 UTC clock observation. No Lean changes.

Two bounded discovery screens completed early, without a surviving M4
candidate. `/root/restricted_multiplier_bridge_1224` checked the proposed
consumer of [Iyer's digit-restricted multiplier theorem](https://arxiv.org/html/2312.01076):
its subset-sum approximation supplies no single-time selection. The
existing fixed-anchor comparison already distinguishes those claims.
`/root/early_column_recovery_1225` tested a periodic correction for
bounded-depth17-adic insertions; the projected construction still loses
the actual integer branch described in the
[owner](m4-fourier-windows.md#the-zero-branch-and-what-the-scaled-projection-loses).
Neither calculation is adopted as a new theorem or source application.

Full discovery returns are retained in
`/tmp/pi-m4-discovery-checkpoint-20261128T1240Z/`. No production proof,
actual-state census or Lean check was added. A fresh-context recovery
worker now seeks a different test retaining the exact initialized history,
with12:50/13:05 checkpoints. V, C_odd and M4 remain open; this recording
checkpoint does not end research. Exact record review and affected checks
remain due.

Exact record review12:40:32–12:41:03 completed without D/I. Q1 single-time
selection, Q2 actual integer history and Q3 C_odd/V/M4 remain. This accepts
the attribution and limitations, not either unadopted calculation. Full
return in the1240 packet:
f51b6d0e15482a1bb78a2154a320528137e7f021225163f9d5d278f7ac762e7d.
Parent714fed reverified all frozen/source/protected/live inventories before
factual completion updates. Final affected checks remain due.

## 2026-11-28 — Resonant-column entropy test

The preceding checkpoint is published as
`6c77cce00277d91abb1c564c404a08ed1a091e43`, parentdd161b2: commit59722a,
post-commit774301, pusheb0402 and remote31549d. Docs6fbe59, whitespace
e161c4/72ba3f and exact stagef062b0 passed. The1240 packet contains the
publication receipt. Remote c57e6c still matched after13:07:23 UTC.
The fresh-context recovery completed12:47, inconclusive: its three proposals
returned to the archived selected-embedding, integer-branch and unproved
dichotomy gaps. No new mathematical claim is adopted from that screen.

The12:50 entropy cycle changed the question from time selection to a possible
normal-core/remainder consumer. Its
[paper diagnostics](m4-fourier-windows.md#column-resonance-does-not-supply-a-small-entropy-remainder)
exclude low entropy along all cutoffs and identify the boundary term in one
resonant regrouping. They leave sparse cutoffs and controlled grouped tails
open. The90-line report is `/tmp/pi-m4-resonant-entropy-20261128T1300Z-report-v1.md`,
hash f2737f478e7b86c53daaeaf55418c591a4f42daa633cc964d3f9ba8be7f77371.
Parent834af8 read it and the full review;0ca78a reverified all five source
entries,146 protected and10 untracked files. The original owner is archived
as `owner-at-review.md` in the1301 paper-review packet before integration.

Separate paper review13:00:33–13:02:38 found no defects. I1 is implemented:
uniqueness of zero-boundary coefficients is only under the stated recurrence.
Q1 sparse cutoffs, Q2 grouped/infinite-sum entropy, Q3 individual pair estimates
and Q4 C_odd/V/M4 remain open. Full return in
`/tmp/pi-m4-entropy-integration-20261128T1302Z/paper-review-full.md` has hash
315868ffbd0ae104fa7c649980fe1bb089e48b6b6389204806f551fa1e62e658.
Exact three-document review and affected checks remain due. No Lean change,
actual-state census or novelty claim. The next bounded test asks whether
normality of actual interval sums can decide the sparse-cutoff loophole;
13:25/13:40 checkpoints reassess that question without assuming sums of
normal numbers are normal. Research continues.

Exact production review13:10:17–13:11:32 passed without defects or new
improvements; I1 is closed and Q1–Q4 retained. All151 diff lines,10 manifest
entries,6 sources,146 protected and10 untracked files matched. Full return
in the1302 packet has hash
8fe6b4e575c67755ebf7a2b61dced634a36ed12920ff58b045c98c0f6ddc2f53.
Parent893c20 reverified inventories and live owners at13:13:08 before
these factual completion updates. The owner remains unchanged; final
affected checks and publication remain due.

## 2026-11-28 — Sparse cutoffs do not repair the entropy transfer

The entropy diagnostics are published as
`51de45a44c5e64c79caf0ca168e096d1b4314c2c`, parent 6c77cce.
Docs 5db4e5, whitespace ab23c8/b8a448 and exact stage cfa798 passed;
commit fd8478, post-commit 1d5a04, push efbd70 and remote 6cea13 verified
publication at 13:14:15 UTC. The 1302 packet contains `publication.json`.
Remote 2931d9 still matched at 13:21:24, when the next direction began.

The [separated-cutoff argument](m4-fourier-windows.md#separated-cutoff-differences-rule-out-small-entropy-remainders)
completed early, before its 13:25/13:40 checkpoints. The frozen 178-line report
is `/tmp/pi-m4-separated-cutoff-entropy-20261128T1318Z-report-v1.md`, hash
f957ae04f2b689fedea877e6b897716f12b130f65bf25870d3619d566b676cde.
Parent fc61b5 read it completely. The unique-prime and algebraic-phase
argument gives normality of sufficiently separated actual cutoff differences;
its entropy consumer rules out small remainders along any unbounded cutoff
subsequence. This applies to every fixed real x, so infers no entropy of pi.

Separate paper review 13:19:10–13:22:42 found no D/I. Prior Q1 is closed
for these complete cutoffs; other cores, close intervals, individual pairs,
early visits and C_odd/V/M4 remain open. Full return in
`/tmp/pi-m4-separated-cutoff-integration-20261128T1322Z/paper-review-full.md`:
99f929eb0f5b9411c77066d6c63de082886b5c3e39f5401abc31055a8ffc0988.
Parent ef95b3 reverified four source entries and all protected/untracked files.
Exact production review and affected checks remain due; no Lean or census.

The next bounded test asks whether an actual logarithmic identity can construct
a variable subsequence approaching q*pi for q multiplicatively independent
of 16. The [archived symmetry gap](m4-approximation-interfaces.md#a-second-radix-action-and-the-finite-blocking-test)
already excludes treating a second action as established. The worker must
produce a subsequence construction, not just restate orbit-closure invariance.
Its 13:40/13:55 checkpoints reassess this unproved candidate. Research continues.

Exact production review 13:25:32–13:26:57 found no D/I. Prior Q1 is closed
only for these complete cutoffs; Q2–Q4 remain. All 176 diff lines, 10 frozen
entries, 6 sources, 146 protected and 10 untracked files matched. Full return
in the 1322 packet has hash
9e60d22cbab348dfc91d71d0016d286342328010d7c3fbfa29c3c5b3e2892239.
Parent 2464f2 reverified the inventories and live owners at 13:28:46 before
these factual updates. The mathematical owner is unchanged. Final affected
checks and publication remain due.

## 2026-11-28 — Two discovery screens and a fresh time-selection pass

The separated-cutoff result is published as
`ddbb0b47dc09185f7397e9b11e264b1832f5c0dd`, parent 51de45a. Docs 1908ea,
whitespace 476067/192943 and exact stage 09e9da passed; commit 374bde,
post-commit b0a6d5, push 98a458 and remote 87c993 verified publication at
13:29:38 UTC. The 1322 packet contains `publication.json`; remote a156ed
still matched at 13:33:56, when the next approximation test began.

The variable-subsequence screen completed early at 13:27. Its logarithmic
monodromy construction returned to the actual initialization/normalization
gap and supplied no orbit-closure inclusion. Full worker return is retained
in `/tmp/pi-m4-discovery-checkpoint-20261128T1340Z/monodromy-return.md`.
The prescribed-pole screen also completed early, before 13:45/14:00. Its
complete interpolant cancels the initially suspected weight-denominator
factors, but no new finite-hit consumer survived the error/period comparison.
Its unadopted report is `/tmp/pi-m4-prescribed-pole-screen-20261128T1341Z-v2.md`,
hash 749d75299ecb50ee66e7133f7c4bd348474ec642b29b681a5bd7a28c98000594.
Parent ea3002 read all 70 lines. Neither screen is adopted as a new theorem,
nor as an exclusion of every modular coincidence or alternative construction.

A fresh-context worker is testing a different actual time-selection mechanism,
with 13:55/14:10 checkpoints and the archived failures supplied. These screens
add no Lean change, actual-state census or C_odd/V/M4 acceptance. Keep the
record compact; exact record review and affected checks remain due.

Exact record review 13:42:09–13:42:39 completed without D/I. Q1 actual
initialization, Q2 selected-time hits and Q3 C_odd/V/M4 remain. All 53 diff
lines, 8 frozen entries, 5 sources, 147 protected and 10 untracked files
matched. Full return in the 1340 packet has hash
b0998cdf91fdebef8fa34794146130f45ea51af74cd254737c63ff159eb5d709.
Parent 6ee894 reverified integrity at 13:43:17 before factual updates.
This accepts the record, not the unadopted calculations. Final checks remain.

## 2026-11-28 — Actual-weight packets and an infinite-core test

The discovery record is published as
`ab4f96b76baa5a6c7bc12452d27d4ef820988f97`, parent ddbb0b4. Docs a263e3,
whitespace fce32f/fbf554 and exact stage 01ba51 passed; commit a6d0d2,
post-commit 32ac37, push 2146ce and remote 354a17 verified publication at
13:44:11 UTC. The 1340 packet holds `publication.json`. Remote 466d59 still
matched at 14:00:19 when the infinite-core source test began.

The fresh-context pass found [actual-weight finite resonant packets](m4-fourier-windows.md#actual-weight-packets-with-small-upper-entropy)
with upper entropy tending to zero, while retaining a residual-core and
whole-tail gap. Its 130-line report is
`/tmp/pi-m4-resonant-packet-20261128-fresh-time-selection.md`, hash
c08f8ee14f3ca51762ba0a913faf2a042f4703fc92f6c4b134143b306e27b80e.
Parent 4ce9aa read it completely. Separate paper review 13:56:56–13:59:41
found no blocking defect. I1 circle convergence and I2 the exact residue-4
shrinking-width partition scope are implemented in production. Q1 normal
residual/decomposition, Q2 infinite sums and Q3 actual hits/C_odd/V/M4 remain.
Full return in `/tmp/pi-m4-resonant-packet-integration-20261128T1403Z/paper-review-full.md`
has hash b12729276cbb44c00b5510e0788b4604eea3c16a7776dd23268abbb3228cadaf.
Parent 4ae497 verified four source entries and all protected/untracked files.
Exact integration review and affected checks remain due; no Lean or census.

The next source-fit test considers infinite cores whose cofactors use a fixed
finite set of primes and retain all eight top-level cofactors. A polynomial
denominator bound and sparse insertions may meet the existing arithmetic
certificate directly. The source contract is being checked with 14:20/14:35
checkpoints. No infinite-core theorem or transfer to pi is adopted yet; even
normality of such a core would leave the remaining-sum consumer open.


Exact production review 14:06:40–14:08:04 found no defect or additional
improvement. I1/I2 are closed. The original paper return's overbroad normality
question is corrected: the bound below one excludes normality; packet density
and Q1–Q3 remain open. All 150 diff lines, 10 frozen entries, six sources,
146 protected and 10 untracked files matched. Full return in the 1403 packet:
b690739f94773e1de631c7fd4c57cc4ab661b1355ad3e88d245f293fa3538c0d.
Parent 4ed43e reverified all inventories and live owners at 14:11:45 before
these factual updates. The mathematical owner is unchanged. Final affected
checks and publication remain due.


## 2026-11-28 — Infinite fixed-support actual cores

The actual-weight packet result is published as
`040f49e6be7eb2f2e0b56470a739a783b60179ce`, parent ab4f96b. Docs 008a67,
whitespace 219f4b/d87d11 and exact stage 0d28d8 passed; commit 9a3b21,
post-commit d90876, push 0da33b/8945b6 and remote f2e021 verified publication.
The 1403 packet holds `publication.json`, recorded at 14:13 UTC.

The [infinite-core source test](m4-fourier-windows.md#infinite-actual-cores-with-fixed-prime-support)
completed before its 14:20/14:35 checkpoints. Its 157-line report is
`/tmp/pi-m4-infinite-smooth-core-20261128T1408Z-report-v1.md`, hash
5eb4ed7377d8151116929ea7260f00486285df74a8fea667c78b8362a30eb5ec.
Parent 5ad1c2/342ecf read it completely and checked the source declarations.
The proof covers any fixed-support subset retaining all eight top cofactors,
including infinite subsets, with a direct unscaled arithmetic certificate.

Separate paper review 14:12:02–14:14:38 found no D/I. Q1 residual/time
selection, Q2 growing support and Q3 V/M4 remain. Full return in
`/tmp/pi-m4-infinite-smooth-core-integration-20261128T1416Z/paper-review-full.md`:
51590925bf3dd04e93a29e7427d4828ca41a41403852f712667543fdaa887cb4.
Parent 955082 reverified six sources before the three-document integration.
Source inspection is not an external build, transitive axiom audit, project
Lean proof or priority claim. Exact production review and affected checks remain.

The next bounded investigation tests an arithmetic joining or conditional
character estimate coupling this core to its actual complement on the same
windows, with 14:25/14:40 checkpoints. Pure fixed-support estimates do not
supply an arbitrary residual twist. The available source search has not
provided that bridge. No actual-prefix census or new Lean change is involved.


Exact production review 14:17:08–14:17:58 found no D/I; Q1–Q3 remain.
All 169 diff lines, 10 frozen entries, eight sources, 146 protected and
10 untracked files matched. Full return in the 1416 packet has hash
dcaa1e6edee1df682fcdbe59aa6dd079441461773b43df9821f324af4aa0ef02.
Parent verification of the inventories and live owners preceded these factual
updates; the mathematical owner is unchanged. Final checks and publication remain.


## 2026-11-28 — Packet disjunctivity and consumer reassessment

The infinite-core proof is published as
`c92402ddad08c8b89bc888f753037e07391027a4`, parent 040f49e. Docs 47dea4,
whitespace d2bda6/d1dd0b and exact stage a14763 passed; commit 3f64be,
post-commit 706e60, push 6bca39/e7e75e and remote 62da5d verified publication.
The 1416 packet retains `publication.json`.

The [actual finite packets](m4-fourier-windows.md#actual-weight-packets-with-small-upper-entropy)
are disjunctive despite being nonnormal. The 188-line report
`/tmp/pi-m4-resonant-packet-disjunctivity-20261128-v1.md` has hash
b6621bdcf968beabfb73d1f1f6928770d1eeaadf890d0802b36a9507e8937e64.
Parent 9e89e3 read it completely. The first active interval supplies a
complete grid with vanishing error; the existing rational-affine theorem
unscales qualitatively, without preserving those explicit windows.

Separate paper review 14:25:06–14:27:43 found no D/I and closed packet
density at paper level. Residual/decomposition, infinite sums/common grids,
quantitative unscaled windows and C_odd/V/M4 remain open. Full return in
`/tmp/pi-m4-packet-density-integration-20261128T1430Z/paper-review-full.md`:
8d4c1af0a8c129e471aa6e533b9127f0328856186298af62c9f70d2f06655dfe.
Parent 9562e7 reverified six sources before integration. No new build, Lean
theorem or priority claim. Exact production review and affected checks remain.

The core/complement source screen completed early at 14:22 without an actual
joining estimate. Its compact unadopted report is
`/tmp/pi-m4-core-complement-consumer-20261128T1422Z-screen-v1.md`, hash
40b1c58e25245a7cecc8789bd5125d11a9414d1e3ed19c8757bf5155fef5d195;
parent a9846a read all 102 lines. The pure-core sources leave the actual
residual character untouched, and the selected-residue formulas return to
the archived real-phase gap. The static countertest is not an adopted theorem.

Checkpoint: the new subseries results change our understanding of those
subseries but do not resolve actual target-time selection. Suspend repeated
support/CRT/limit transfers. A fresh backward discovery pass now seeks a
mechanism using the actual zero entry and four coefficients, with 14:45/15:00
checkpoints. A separate graded-logarithm source-fit check tests exact degree,
argument and parameter-order conditions; it does not assume ordinary
irrationality bounds imply visitation. No census or new Lean is involved.


The graded-source screen also finished early at 14:29. The 118-line report
`/tmp/pi-m4-chudnovsky-graded-source-fit-20261128T1429Z-v1.md`, hash
4e4c3d68328f1eb05499d0284f2c20abc9cbb3b637213fe5357339e40572e974,
was read completely by parent 06dde3. It records the direct evaluation,
small-argument and growing-degree mismatches for the primary versioned
[graded logarithmic source](https://arxiv.org/html/2610.28079v1), Sections 15–19.
No theorem or formal interface is adopted, and adaptations remain unexcluded.
The fresh discovery pass is testing the actual four-pole divided-difference
kernel against the initialized carry constraint; rank alone is not assumed
to constrain a finite-alphabet carry sequence.


Exact production review 14:31:55–14:32:45 found no D/I. Packet density is
closed at paper level; Q1–Q3 and the quantitative unscaling limit remain.
All 162 diff lines, 10 frozen entries, 10 sources, 146 protected and
10 untracked files matched. Full return in the 1430 packet:
342878b8296523a450d93eb54c5117384ad5c6b1a31e459166f7402e2328b524.
The two screens remain unadopted. Parent inventory/live verification preceded
these factual updates; the owner is unchanged. Final checks/publication remain.


## 2026-11-28 — Fresh actual time-selection investigation

The packet-density result is published as
`f88a74264097e0e4c507ef67337056eea4a24e0a`, parent c92402d. Docs 6fbe40,
whitespace d84ad4/297673 and exact stage 3d0f09 passed; commit 494389,
post-commit 6e811a, push e3bd20/eeb545 and remote ad2ed1 verified publication
at 14:35:06 UTC. The 1430 packet contains `publication.json`.

A fresh-context worker is now testing constructive time selection, distinct
from the ongoing exact-pole/carry inquiry. Its 14:55/15:10 checkpoints ask
whether a new mechanism retains the actual zero entry, complete real phase
and one common coverage/accuracy window. The full failure map and exact
owner/interface locations were supplied. No separate resources, changed
initialization, inverse branch choice or real-limit transfer will count as
that coupling. This is discovery work, with no new proof or V acceptance.


At the 14:45 checkpoint the exact-pole/carry lane returned no seed-specific
consumer. The immutable screen
`/tmp/pi-m4-loewner-zero-entry-screen-20261128-v1.md`, hash
bbdd212f88a052633cf155b8719a61955fc2e2c0f44051899b0f661ca78a6142,
was read completely by parent b7cd52. The screen did not produce a seed-specific constraint
on the coupled carry/state kernels. The countertest and
source assessment remain unadopted; no owner expansion or Lean change follows.
The worker's full final return is retained in
`/tmp/pi-m4-discovery-checkpoint-20261128T1447Z/worker-return.md`.
The separate fresh timing inquiry continues. Its total-charge test must not
become another collection of subseries theorems: the next useful condition
must control partial activation phases of the actual complement at common
times. Remote 4ab206 matched f88a742 at the fresh cycle's 14:38:44 start.
Exact record review and affected checks remain due; V/M4 stays open.


Exact record review 14:48:12–14:49:21 found no D. I1's narrower wording
is implemented verbatim; Q1 actual-entry constraint, Q2 common-time phase
control and Q3 C_odd/V/M4 remain. All 61 diff lines, eight frozen entries,
three sources, 147 protected and 10 untracked files matched. Full return
in the 1447 packet:
463051627ebfe0160d0051dd37bd141bed8162ede89054105e9e203a68af4125.
Parent integrity verification preceded the I1 and factual updates. Final
checks and publication remain due; no mathematical-owner change was made.

## 2026-11-28 — Timing screen and logarithmic point exclusion

The preceding discovery checkpoint is published as
`fbb14d08adb8eb1a707348616dbbd4b6463962ae`, parent f88a742. Docs 838918,
whitespace 5602a9/2688a3 and exact stage c49854 passed; commit 575542,
post-commit b87da5, push 850041/c183dc and remote 6f507d verified publication
at 14:52 UTC. The 1447 packet retains `publication.json`; remote fe6aa2
still matched at 15:05 UTC. No reviewed task-owned commit is waiting to push.

The fresh timing screen finished at 14:54, before its stated checkpoints.
Its 73-line report is
`/tmp/pi-m4-actual-time-coupling-20261128T1454Z-report-v1.md`, hash
d0b34f47d723add2c5655e50bb45f181ba4833372c914e143c915547625b2898.
Parent af2bb3 and bd62cd read it completely. The proposed total-charge
criterion did not supply same-window control of the full actual complement;
the report's packet countertest distinguishes completed cancellation from
partial activation. The backward-entry revision returned to the retained
entry-matching gap. Its calculations remain an unadopted screen, with no
new mathematical-owner theorem, Lean change or V proof.

Recovery now tests a different representation: pi as the specified logarithm
of an algebraic number. The fresh-context worker's 15:15/15:30 checkpoints
require a pointwise exclusion of a proper radix orbit closure, retaining
the actual branch. Early exponentiation alone still contains the unknown
digit selector; a coherent-root argument is under investigation. Generic
logarithm bounds or whole-set embedding theorems are not substitutes for
this particular point. No surviving mechanism is claimed. The full failure
map was supplied, and no actual-digit or orbit census is authorized.

The timing worker's complete return and preceding publication receipt are
retained in `/tmp/pi-m4-timing-checkpoint-20261128T1508Z/`. Exact record
review and affected checks remain due. C_odd, V and M4 remain open.

Exact record review 15:08:01–15:08:39 found no D/I. Q1 full-complement
phase control, Q2 actual-entry/branch mechanism and Q3 C_odd/V/M4 remain.
All 63 diff lines, eight frozen entries, three sources, 147 protected and
10 untracked files matched. Full return in the 1508 packet:
efc54cac6eb5ba7d978f397806f97430ff85fb3df528600232cb493cb1b64af4.
Parent 9a12ef reverified integrity and live owners at 15:09 before these
factual updates. The screen remains unadopted. Final checks/publication remain.

## 2026-11-28 — Logarithmic and Lambert source tests

The timing checkpoint is published as
`5d56dfd1528cc72b0ca59fe32fc8852322a2a1e6`, parent fbb14d0. Docs 6d6e7f,
whitespace baadf0/c3bc1e and exact stage 0a37a6 passed; commit 0ef30a,
post-commit c1a1c8, push 936afb/8e1000 and remote 23af14 verified publication
at 15:10 UTC. The 1508 packet holds `publication.json`; remote e4e330
matched when the Lambert source inquiry began. Unrelated work is preserved.

The logarithmic candidate closed early with no selected-branch estimate.
Its authoritative 155-line v2 report is
`/tmp/pi-m4-logarithmic-point-exclusion-20261128T151400Z-report-v2.md`, hash
bb76f9725b608b9da555a348de5493ebd05a83762cc6bccabc4f4793dae5c84d;
parent f935d2 read it completely. Finite word-component elimination leaves
the actual short-arc restriction unused. The component calculation and
Fischler source assessment remain unadopted, not a general exclusion of
algebraic methods. No new mathematical-owner or Lean theorem follows.

A separate [Erdős–Borwein source](https://github.com/CaptainSude/erdos-borwein-disjunctivity/blob/bd98789a177470cc4b3e33e6769e859f6144c906/paper/erdos-borwein-disjunctivity.tex)
encodes arbitrary words in one divisor count while earlier terms are
integers. Its Lean conclusion explicitly retains AGP and prime-supply
hypotheses; no external build or transitive audit was run. Five complete
pinned files are saved in `/tmp/pi-m4-lambert-source-20261128T1514Z/`.
The 73-line adaptation screen
`/tmp/pi-m4-lambert-source-bridge-20261128T1515Z/report.md`, hash
445b4b3d40c5a67ac09dc38ad2a6688c0c5bc2b38415a343bcad7fce5ff2092d,
was read completely by parent 167e3c. Adding that core leaves a residual
whose local block cancels the encoded midpoint; its full prefix phase is
still uncontrolled. This screen also remains unadopted.

The follow-on test now compares the source's integer-coefficient mechanism
with the already-owned Ramanujan/Catalan reciprocal-pi series, retaining
their growth, exact valuations and the separate nonlinear transfer gap.
Checkpoints are 15:28/15:38; no result about pi or its reciprocal is assumed.
The 1523 checkpoint packet retains both full worker returns and inventories.
Exact record review and affected checks remain due. C_odd, V and M4 stay open.

Exact record review 15:23:18–15:24:40 found no D/I. Q1 selected branch,
Q2 actual prefix/residual and Q3 reciprocal transfer/C_odd/V/M4 remain.
All 66 diff lines, nine frozen entries, six sources, five nested source
files, 147 protected and 10 untracked files matched. Full return in the
1523 packet: ca0ec6cdb97c4da774471e173cf5797dafed2d83e3c0267010b020a25f10f3d3.
Parent cdc15c reverified all inventories and live owners before these
factual updates. Both screens remain unadopted; final checks/publication remain.

## 2026-11-28 — Reciprocal-series encoding screen

The preceding checkpoint is published as
`a03c155f1b37aa4f97ca62777c1d905c35e1adf4`, parent 5d56dfd. Docs e2899d,
whitespace 3d6308/fa4268 and exact stage 58eb62 passed; commit 45ca52 and
post-commit 1a96d1 verified scope. The push response crossed compaction;
remote c3136c and parent 11d3f3 confirmed the matching remote HEAD without
retrying the push. The 1523 packet now holds its publication receipt.

The reciprocal-series worker completed its 58-line report at
`/tmp/pi-m4-lambert-reciprocal-fit-20261128T1522Z/report.md`, hash
e0040efce63cc3a9fa2ba5d406934b250f2cfd16ef693b73a41463498d70a239.
Parent 0ec05c read it completely and c1c586 replayed its scalar checks
successfully, without actual coefficient samples. Its termwise-integrality
test forces omitted tails too large for the source's encoding mechanism.

The root refinement tests cancellation within the whole local block:
`/tmp/pi-m4-reciprocal-summed-block-20261128T1535Z/report.md`, hash
32a58ae5df99b7b21143121347052f353083e63ec3eb8d764f1ed18c5972b3a4.
The candidate uses the unique least valuation of the last term to exclude
exact dyadic-grid encoding together with tail smaller than the grid spacing,
also when target depth grows. It retains the precise thresholds, normalization
and preceding-prefix caveat; it does not exclude approximate encoding, later
tail wrap or visitation. Scalar checks 6644f8 passed. Both reports remain
paper screens pending this review, with no Lean or mathematical-owner change.

A fresh-context discovery worker now tests a distinct mechanism or identifies
a discriminating failure, with checkpoints 15:47/16:02 UTC. The full actual
phase and prior failure map were supplied; branch selection cannot be replaced
by a finite algebraic elimination. No mechanism is yet adopted. The user's
originality question was answered with the existing bounded comparison:
developed here, no equivalent found, priority unconfirmed. C_odd, V and M4
remain open. The 1536 packet retains the complete reciprocal worker return,
source hashes and preceding publication receipt; review and checks remain due.

The separate review completed 15:36:39–15:39:29 with no D. Its I1 natural
parameter clarification is applied in immutable `report-v2.md` beside the
root report, hash 4276ca127446993658d8367f3e62b859b0b5a8ad7a295d50f56bd9ee9f067ce6.
Q1 approximate encoding/large-tail wrap, Q2 actual prefix and Q3 inversion/
C_odd/V/M4 remain. The reviewer assessed the narrow universal paper argument,
not only scalar checks, and found no unsupported step within that scope.
Parent 98893a verified all eight frozen entries, five sources, 147 protected
and 10 untracked files before the clarification and factual updates.
No mathematical-owner or Lean theorem is added; final checks/publication remain.

## 2026-11-28 — Direct integer inverse series and a preserving countermodel

The preceding checkpoint is published as
`3b1b1eec920fb36258ba9c7d356acca2f2599572`, parent a03c155. The 1536 packet
holds the check/commit/push receipt; remote 6602b9 verified it at15:43:32 UTC.
All task-owned bytes and unrelated work matched. No Lean change occurred.

The [direct inverse-series test](m4-catalan-transforms.md#direct-integer-inverse-series-and-the-remaining-exact-identity-requirement)
removes nonlinear value transfer, but exact dyadic encoding still conflicts
with a small tail. Parent 7e82df read the 114-line argument; DLMF formulas
and Flajolet–Odlyzko pp.220,224,225 were inspected, including the page images.
The 17-entry source packet matched and synthetic checker replay d21cac
passed. Its paper analysis, not those finite checks, supplies eventual sign.

The subsequent perturbation keeps integer coefficients, exact valuations,
arbitrarily long agreement, zero-freeness and every coefficient asymptotic
order while assigning a nearby irrational nondense value. Parent 17483b read
the complete argument and 76d57d replayed synthetic checks. The exact global
hypergeometric identity is lost; this is not a counterexample about pi.
Reports: `/tmp/pi-m4-inverse-hypergeometric-20261128T1540Z/report.md`, hash
5d2bd47621ffcda62848068abd8e3ac38360d777296d8f5cb6760b7be2e4a958;
`/tmp/pi-m4-inverse-analytic-perturbation-20261128T1555Z/report-v1.md`, hash
e449b152865b25b657af8b57888c6eeb11168b081cd57e3fcb3ec0447feb78ab.

The separate affine-word/source comparison found no usable finite invertible
recognizer or rational-base transfer. Its report, read fully by f819eb,
remains an unadopted screen: `/tmp/pi-m4-affine-word-source-fit-20261128T1543Z/report-v1.md`,
hash fb5469e6f3920591c658167760adc4e298d1f49cac0c1b2b5ec4376f88bc1707.
The new inverse owner and record integration await exact separate review in
the 1555 checkpoint packet. V/M4 remain open; no Lean or novelty claim follows.

Separate mathematical and exact-scope review completed 15:58:40–16:06:04,
with no D/I. Q1 actual phase placement, Q2 approximate encoding/large-tail
wrap and Q3 the exact-identity consumer remain open. Full return in the
1555 packet: 376e5d52862cf9ac18658e7138b97b4396f2561c239c2ee1378203196eac9286.
Parent d5dedc reverified 12 frozen entries, 11 direct sources, nested 17/8
inventories, three owners, 146 protected and 10 untracked files before factual
updates. The affine screen remains unadopted. Final checks/publication remain.

## 2026-11-28 — Sol experiment: irrational dyadic-flat avoiding comparison

The first Sol/Standard/Medium task produced the paper counterexample in
[m4-fourier-windows.md](m4-fourier-windows.md#sparse-flat-perturbations-preserve-every-dyadic-frozen-phase).
Sparse exponentially small pulses preserve every dyadic frozen fractional
prefix and full-period grid, the exact signed shadow bounds, positivity and
all fixed-order asymptotics, while making the constant irrational. The entire
perturbed recurrence still misses (3/4,7/8). Exact rational-function forcing
is lost. This screens out irrationality as a sufficient added input; it is
not a statement about pi, V, or a rational-function-forcing dichotomy.

Independent Sol review and focused integration review completed with no D;
I1 stronger-v=0-bound clarification and I2 wording/status were applied, and
Q1 caller-check evidence was supplied. The [review record](agy-reports/m4-continuation-review.md#sol-sparse-flat-screen--2026-11-28-utc)
retains scope hashes, full returns, dispositions and evidence limits. Parent
replayed 640 exact comparison phase checks and 17,126 admissible-index checks;
finite checks are distinct from the universal paper argument. Baseline
`lake build` and `lake env lean Test.lean` passed on pinned Lean; no Lean edit.

Meter readings at 21:45:24, 21:48:37 after the first task, and 21:51:12 before
the next worker were nonstale schema-1 successes: original account, prolite,
weekly reset 2026-12-05T21:34:44Z, 100% remaining, credits31793.4978140000.
Measured drop from the original21:35 baseline is0 points (not a claim of
zero underlying cost); unused ceilings remain5 block/60 trial points.
Next bounded test: paired sparse pulses with odd denominators, distinguishing
odd-denominator information from actual bounded pole/prime support. V/M4 open.

## 2026-11-28 — Sol experiment: odd-denominator and prime-power packets

The [paired-pulse screen](m4-fourier-windows.md#odd-denominator-packets-and-the-numerical-height-distinction)
retains all dyadic phases, grids, original DS bounds/margin, irrationality and
fixed-order asymptotics with odd denominators. Its full-repunit variant still
avoids the target globally, but when started at k=4 breaches linear prime
support. The LCM-divisor variant retains even den(F*(n)) dividing
lcm(1,...,8n+15), while proving only selected-phase avoidance. Do not infer
global avoidance for that variant. Both lose polynomial numerical denominator
height and exact rational-function forcing. Parent replay passed704 phase
samples, the257 witness,9 LCM checks and17126 admissible-index bounds.

Separate review completed with one production defect D1 (missing aggregate
D definition), fixed and rechecked. I1 wording and I2 starting-index qualifier
were applied; I1 optional local-identity extension deferred. Full return,
hashes, scope and limits are in the [review record](agy-reports/m4-continuation-review.md#sol-odd-packet-screen--2026-11-28-utc).
No Lean changes; baseline checks passed. The next fresh worker tests whether
finite-order rational separation plus actual coefficient height yields any
new timing constraint, beyond re-encoding the exact recurrence.

Post-task21:55:13 and predelegation21:57:09 meter readings returned schema1,
exit0, nonstale, same original account/plan/window,100% remaining and unchanged
credits31793.4978140000. Measured drop0, unused ceilings5 block/60 trial points.
V/M4 remain open; neither new screen proves a visit for actual BBP.

## 2026-11-28 — Sol experiment: height rigidity versus initialized timing

The [height/CRT screen](m4-fourier-windows.md#coefficient-height-and-exact-finite-anchor-numerator-freedom)
gives b_n=Theta(n^4), sharp little-o(n^-8) rational rigidity against
height-four rivals, and sharp little-o(n^-4) under denominator divisibility.
These recover an eventual forcing identity, without a timing estimate.
A finite CRT edit preserves prescribed initial history, every exact reduced
coefficient denominator and exact future while defeating the frozen hit at
a chosen large anchor. The witness may depend on the anchor: this is not
one fixed avoiding model or a refutation of eventual selected hits for A.
The paper prefix-denominator asymptotic is an explicit dependency.

Separate mathematical/transcription review found no defects; I1 quantified
wording,I2 grid versus identical point sets,I3 CRT modulus handoff were
applied. [Full review/evidence](agy-reports/m4-continuation-review.md#sol-coefficient-height-and-finite-anchor-screen--2026-11-28-utc)
retains hashes and limits. Parent replay passed10001 coefficient samples,
four CRT reconstructions and178 edited phases below the DS range; no Lean
or actual hit result follows. The external rwst equivalence raised by the
user was already inspected in the November24 comparison; it supplies no V.

Fresh22:03:33 meter: schema1 exit0 nonstale, original account/prolite/reset,
99% remaining,credits31793.4978140000 unchanged. Charge1point, leave4 block/
59 trial. Fresh worker actual_phase_recovery now seeks one exact initialized
rational-forcing consequence and a discriminating test, with the three
failure screens supplied. V/M4 remain open; reviews are diagnostics.

## 2026-11-28 — Sol experiment: actual two-anchor branch and denominator

The [actual transition screen](m4-fourier-windows.md#actual-two-anchor-back-projection-and-the-forward-denominator)
keeps A fixed everywhere. Its normalized phases differ by a positive vanishing
circular error, but inversion from the later selected phase needs the actual
long floor block m. The unnormalized innovation has ln den(I_N)=10N+o(N),
including the lag-N/exact-old-prefix-cancellation case outside the prior short
stencil result. The signed amplification diverges from a particular integer,
without a nearest-integer lower bound or an exclusion of modular cancellation.
No visit follows.

Separate mathematical/transcription review completed. D1 unsupported exhaustion
claim in the immutable draft was rejected and excluded from production; I1
named-integer identity applied; Q1 actual branch estimate remains open.
[Full review](agy-reports/m4-continuation-review.md#sol-actual-two-anchor-screen--2026-11-28-utc)
records hashes, exact scope and limits. Parent replay passed9312 segments,
2433 local-prime tests,1910 bands and72 branch fixtures, including unadmitted
small parameters; no visit census or universal analytic/PNT check follows.
No Lean edits; baseline build/Test passed.

Fresh22:12:33 meter: nonstale schema1 exit0, original account/prolite/reset,
99% remaining,credits31793.4978140000 unchanged. Charge1point, leave4block/
59trial. Next actual analytic test asks whether optimal finite truncation of
the positive Stieltjes tail expansion can control the fixed h=1 forward
phase, or whether the best signed remainder still amplifies. V/M4 remain open.

## 2026-11-28 — Sol experiment: optimal actual tail truncation

The [actual remainder estimate](m4-fourier-windows.md#optimal-finite-tail-truncation-still-has-a-large-forward-real-error)
proves min_K d_K(N)=Theta(16^-N/sqrtN). For fixed h=1,v=0, the best forward
absolute real error is Theta(N^(7/2)), with the later tail exact, omitted or
truncated at the same order. The lower bound covers every K, including0;
K=floor(ln16*N) gives the matching upper. This is not a nearest-integer
lower bound, excludes no modular cancellation/resummation and proves no visit.

Independent mathematical and production reviews completed. I1 explicit
three-comparison bounds applied; transcription D1 endpoints corrected to
almost everywhere and rechecked; I2 named upper constant applied. No open
review finding in scope. [Full returns/hashes](agy-reports/m4-continuation-review.md#sol-optimal-remainder-screen--2026-11-28-utc)
retain exact limitations. Parent replay passed12 masses,27 moments,1944
identities,18 brackets,992 bands; DLMF Stirling source inspected. No Lean edits.

At22:18:08 the schema1 meter was nonstale/exit0, same account/prolite/reset,
99% remaining and unchanged credits31793.4978140000:1point charged,4block/
59trial remain. A fresh strategy test now quantifies whether selected dyadic
hits are stronger than unrestricted V, via sparse digit constraints; this
cannot refute the actual BBP contract. M4 remains open.

## 2026-11-28 — Sol experiment: sparse selected hits are a stronger generic target

The [generic contract test](m4-fourier-windows.md#generic-late-visitation-does-not-imply-these-sparse-selected-hits)
constructs a rich radix orbit with digits0 at all2^s+j,0<=j<=s^2. Protected
positions have density0 and leave unbounded gaps for every word. Zeroing the
same positions preserves normality of any normal input. This separates generic
unrestricted V-style visits from selected visits, not two propositions about
actual BBP. The conditional Lean transfer and exact margin/index are unchanged.
Vanishing circular error preserves late visits and sufficiently late misses.

Separate mathematical/transcription review found no D. I1 eventual-perturbation
scope applied; I2 overly broad increasing-h phrase excluded; Q1 actual placement
remains open. [Full review/hashes](agy-reports/m4-continuation-review.md#sol-sparse-contract-screen--2026-11-28-utc)
and parent finite replay retain481/455/5689/630/one fixtures with no BBP data.
No Lean edits. Normality preservation is conditional on a normal input; the
rich construction is unconditional. No new consumer or novelty is claimed.

At22:22:40 the meter was schema1/exit0/nonstale,same original account/plan/reset,
99% and credits31793.4978140000 unchanged:1point charged,4block/59trial left.
Fresh Gaussian-tail test now investigates a genuinely different rational
approximation after the optimal finite-truncation obstruction. It must verify
positive quadrature error, rationality and exact source hypotheses before any
claim of a phase consumer. Actual target hits remain required; V/M4 open.

## 2026-11-28 — Sol experiment: growing Gaussian rule beats the real-error floor

The [growing-order Gaussian bound](m4-fourier-windows.md#growing-gaussian-order-gives-a-one-sided-forward-predictor)
uses the existing actual tail rule, sharpened by a monic Laguerre norm bound.
At orderN, its explicit rational error D_N satisfies16^N*D_N=O(N*(9/25)^N).
The same-order forward predictor has a strictly positive error below B,
vanishing uniformly at all selected later-anchor shifts. A rational phase
in(a+e_t,b-B) therefore certifies a hit via the existing transfer. Unbounded
actual placements are not supplied. No exact clearing, height advantage or
new quadrature construction is claimed.

Separate mathematical/transcription reviews found no defects. I1 optional
reverse-placement equivalence deferred because it supplies no placement and
the one-way consumer is sufficient scope. Q1 actual placement remains open.
[Full review/source/check receipts](agy-reports/m4-continuation-review.md#sol-growing-gaussian-screen--2026-11-28-utc)
retain hashes and limitations. Parent replay passed25 moments,78 orthogonality,
12 norms,288 values/brackets/signs and24 one-node checks. No initialized phase
or digit census. An interim extra1/N prefactor was removed before freeze;
the final rational exponential bound avoids Stirling. No Lean changes.

Fresh22:28:58 meter schema1 exit0/nonstale,same original account/prolite/reset,
99% remaining and unchanged credits31793.4978140000:1point charged,4block/
59trial left. The next arithmetic screen tests exact odd denominators/2-adic
normalization at growing m=N, where the prior fixed-order Bezout condition
cannot simply be substituted. V/M4 stay open.

## 2026-11-28 — Sol experiment: uniform growing-order non-clearing

The [actual moment/Legendre screen](m4-fourier-windows.md#a-uniform-odd-denominator-bound-at-growing-gaussian-order)
proves v2(R_m(N))>=2-floor(log2(2m-1)) and
oddDen(R_m(N))>256N^2/2^floor(log2(2m-1)). At m=N=2^s this excludes
clearing the isolated corrections at N and2N, without the fixed-order Bezout
condition. The normalized Gram is identity modulo2; finite rational geometric
moment recurrences, not a divergent2-adic interpretation of the real series,
justify reduction. Uniform2-integrality of R itself is not assumed or proved.

Separate mathematical/transcription review found no defects. I1 evidence
clarifies that correction formulas share moments/p_m and give algebraic
consistency, while coordinate solves separately check representations. Q1
combined-predictor cancellation and placement remains open. [Full receipts](agy-reports/m4-continuation-review.md#sol-gaussian-dyadic-arithmetic-screen--2026-11-28-utc)
retain hashes,33 moments,289 Gram entries,68 shifts,16 solve pairs and80 values.
No digits, initialized phases or Lean changes. The finite data prove no
universal claim by themselves.

Fresh22:37:21 meter schema1/nonstale/exit0,same account/prolite/reset,98%
remaining,credits31793.4978140000 unchanged:2points charged,3block/58trial left.
The next task directly tests cancellation in the full actual rational
predictor through coprime-excess denominator factors, not an inference from
isolated denominator growth. No target placement or V/M4 acceptance follows.

## 2026-11-28 — Sol experiment: actual combined cancellation

The [combined predictor screen](m4-fourier-windows.md#combined-predictor-cancellation-and-an-order-dependent-odd-resultant)
finds exact factor3 cancellation at N=4, so isolated correction denominators
cannot justify blanket non-cancellation. Unique deepest terms retain full prime
powers, and explicit excess divisors survive. Actual diagonal orthogonal
polynomials have reversed Eisenstein form; an odd nonzero dilation resultant
bounds overlaps, with constants depending on order. A good-prime criterion
retains its moment/Hankel/discriminant assumptions; infinitely often avoiding
all exceptional factors is unproved and would still give no target placement.

Separate mathematical/transcription review found no defects. I1 optional local
screening simplifications deferred; Q1 uniform non-clearing and Q2 actual
placement remain open. [Full evidence/review](agy-reports/m4-continuation-review.md#sol-combined-gaussian-cancellation-screen--2026-11-28-utc)
records formatting-only report-v2 cleanup, all hashes and parent captured
replay byte-identical to five frozen fixtures. No phase census, factoring or
Lean changes. No uniform coprimality inferred from small fixtures.

Fresh22:45:40 meter schema1/nonstale/exit0,same account/prolite/reset,98%
remaining,credits31793.4978140000 unchanged:2charged,3block/58trial remain.
Fresh global_avoidance_recovery worker now tests a consequence of permanent
avoidance at every sufficiently late actual index, rather than extend
clearing-only bounds or demand the stronger sparse-selected property.
Actual A and zero history stay fixed; V/M4 remain open.

## 2026-11-28 — Sol experiment: global avoidance and fresh-pole cut floors

The [global cut-floor test](m4-crt-phase.md#global-avoidance-synchronizes-a-compensated-fresh-pole-erasure)
uses an assumed permanent actual hole, not a sparse-hit assertion. At p=8m+1,
removing the fresh pole on the exact complementary denominator lattice yields
two closest edits. Their best first-split index is bounded by the cut-gap and
unit-distance thresholds, with conditional scale6m/log16<3m. The next forcing
injection is at lag3m. F lacks the isolated-pole prehistory signature, but no
actual arithmetic result forces a premature split and hence a target hit.

Separate review found D1: the finite F model had offset4 coefficient1/4
instead of1/2. Corrected frozen v2 plus two normalization guards passed3245
checks; fixture results and cut were unchanged, and parent replay exactly
matched the v2 receipt. The actual A checks and paper residue proof were
unaffected. D1 fixed/rechecked; I1 split/tail qualifications applied/rechecked;
Q1 premature split remains open. [Full records/hashes](agy-reports/m4-continuation-review.md#sol-global-cut-erasure-screen--2026-11-28-utc)
retain the entire review cycle, old evidence limitation and corrected receipt.
No Lean change, global-hole assertion or unconditional visit follows.

Fresh23:03:47 meter schema1/exit0/nonstale,same account/prolite/reset,97%
remaining,credits31793.4978140000 unchanged:3points charged,2block/57trial left.
The next joint-erasure compatibility test asks whether nearby injections can
remain consistent through a subcritical linear shadow, keeping the actual
initialized history as reference. It must not infer an eventual hole from
finite fixture minima or rule out every prescribed edit. V/M4 remain open.

## 2026-11-28 — Sol experiment: joint cut-floor compatibility

The [joint-erasure test](m4-crt-phase.md#nearby-prime-erasures-admit-compatible-unit-edits)
constructs compatible exact-cofactor unit edits for every fixed sign pattern
on an arbitrarily late fixed-size prime cluster. Under the global gap, floors
match through every c*m with c<6/log16; a common envelope gives the same upper
scale for the optimized first split. This is flexible-edit existence, not
success of every edit or a nearest-only rule. No actual hole or hit is asserted.

Separate review found transcription D1: earlier reinjections were incorrectly
compared with4m_i rather than the common4m. Corrected/rechecked ambient
induction and4m_j>=4m>M; I1 span/threshold and I2 existential qualifiers applied.
Q1 nearest-only denominator losses remain open. [Full review](agy-reports/m4-continuation-review.md#sol-joint-erasure-compatibility-screen--2026-11-28-utc)
retains all findings and scope hashes. Parent replay matched22977 frozen exact
checks on three finite clusters/twenty sign patterns. Paper asymptotics/PNT
remain explicit dependencies. No Lean changes or universal phase certificate.

Fresh23:11:22 meter schema1/exit0/nonstale,same account/prolite/reset,97%
remaining,credits31793.4978140000 unchanged:3charged,2block/57trial remain.
A fresh branch-aware discovery pass now seeks one materially different actual
constraint, rather than extend denominator or flexible-edit bounds alone.
No candidate placement argument is yet accepted; V/M4 remain open.

## 2026-11-28 — Sol experiment: actual synchronized lifts retain mixed signs

The [same-lift test](m4-language-auxiliaries.md#synchronized-actual-cyclotomic-lifts-still-have-mixed-signs)
uses three actual quiet returns and the exact initialized complement, not
resampled entry phases. Its unit product has relative norm1 and would be
positive near1 under a global cut gap, yet one common conjugate makes all
three factors negative. For p=9 mod16 it can lie outside<16>, so no actual
quiet phase identifies it. The two-condition phase/time criterion retains
the cofactor and does not assert injectivity of ratio values. No actual gap
or visit follows; this rejects total-positivity transfer, not every norm use.

Separate review found replay I1: old tests never exercised matching p with
different cofactors. Expanded v2 passed14876 assertions including24 true
self-cases and822 nontrivial cofactor cases. Production D1 eventual m>=T
qualifier restored/rechecked; I2 arc disjointness clarified/rechecked. Q1
actual cofactor spacing remains open. [Full cycle/evidence](agy-reports/m4-continuation-review.md#sol-synchronized-lift-norm-screen--2026-11-28-utc)
retains immutable v1/v2 hashes and evidence limits. No Lean changes.

Fresh23:23:05 meter schema1/exit0/nonstale,same account/prolite/reset,97%
remaining,credits31793.4978140000 unchanged:3charged,2block/57trial left.
A narrow exact spacing screen tests the proposed uniform-from73 three-return
max-gap<1/2 claim on the fixed primes. A finite counterexample cannot refute
an eventual unspecified-threshold claim or V. Keep room for required review
and checkpoint under the5-point first-block ceiling.

## 2026-11-28 — Sol first-block resource checkpoint and actual spacing screen

The [exact spacing screen](m4-language-auxiliaries.md#the-uniform-from73-three-return-spacing-claim-is-false)
refutes the specified uniform-from73 max-gap<1/2 claim at p=73. Its actual
three-return gap exceeds6759/10000; all six eligible fixed fixtures fail.
This does not refute an unspecified eventual threshold or V. The strict
translated-covering criterion and return-count necessity are stronger than
one target hit at the actual shift. Parent replay matched101 frozen exact
checks; no prime hunt, digit-word census or universal phase certificate.

Independent mathematical/transcription and checkpoint review found no
D; I1 cut-free decomposition applied/rechecked. Q1 actual late placement
remains open. [Full review/evidence](agy-reports/m4-continuation-review.md#sol-actual-return-spacing-and-block-checkpoint--2026-11-28-utc)
retains hashes and all dispositions. The [first-block retrospective](retrospectives/retrospective-2026-11-28-m4-sol-block-1.md)
records observational progress and limits, without a controlled Sol/Astra
quality claim. No Lean/dependency changes; baseline build/Test passed.

At23:27:27.377074Z the original account/prolite/reset meter was schema1,
exit0,nonstale and96% remaining; credits31793.4978140000 unchanged. Charge
4points from the original100% baseline, leaving1first-block/56trial points.
No new research after this guard: retain the point for whole-point meter
uncertainty, the already-running review and finalization within the5-point
ceiling. It is not reported as spent, and neither cap is called exhausted.
This is the actual reason for ending new research in this block, not a proof
result or mathematical difficulty. V/M4 remain incomplete.

Next bounded research question: distinguish supply of enough actual return
indices from distribution of their exact complementary phases; test a
weaker target-dependent placement claim or an exact branch constraint before
assuming uniform covering. No known hit-producing argument was truncated by
the allowance. Resume from the saved baseline/budget rather than resetting it.


## 2026-11-28 — Second Sol block: quiet-return lifts and return supply

User authorized up to another25 percentage points including review. New-block
baseline23:45:37.194261Z is96%, original account/prolite/reset unchanged,
credits31793.4978140000. Original100% trial baseline retained:4points
charged,56unused. Latest23:58:57.085020Z remains96%, no measured additional
drop. Retain at least1point for coarse-meter uncertainty and finalization.

The [quiet-return calculation](m4-language-auxiliaries.md#quiet-return-local-digits-still-leave-many-real-lifts)
extends the canonical finite-part relation to the actual post-pole cofactor,
retains the return-dependent integer correction, and disproves only the naive
uncorrected mod-p^2 reset at p73. It proves unbounded supply of primes with
any fixed required return count through lag2m. It does not place those phases.
A quantitative one-edit comparison programs arbitrary fixed-width return arcs
while matching all quiet p^s data when sigma+alpha*log16<6, retaining actual
history, entry denominator/floor and fresh4/p. It loses exactA at one index
and its polynomial forcing-height budget. Thus neither a local identity nor
return count supplies actual real placement. No actual avoiding model or V.

Independent review found no defects. I1 domain/source-link and I2 exact finite
small-edit coverage clarifications implemented/rechecked. Q1 actual integer
lift placement remains open. [Full review](agy-reports/m4-continuation-review.md#quiet-return-local-lifts--2026-11-28-utc)
retains scope, hashes, full returns and evidence limits. Parent replay7368
assertions byte-identical; process38tests/docs94 pass. No Lean/pin change.

Next bounded investigation follows the second recommended lead: prescribed
nearest-entry prime erasures. Can its exact numerator choices force an early
cut-floor split under a hypothetical global hole, or can their gcd losses
be controlled? Flexible unit edits do not settle that rule. Parent preliminary
checks use only the three existing clusters, not a new prime/digit census.
Fresh Sol/Medium worker nearest_branch_discovery owns its scratch question.
V/M4 remain incomplete; continuing within the additional25-point ceiling.


## 2026-11-29 — Prescribed nearest values with selected prime slots

The second recommended lead gives a new paper control, not a target visit.
[Common-history loss packing](m4-crt-phase.md#alternative-nearest-erasures-have-small-common-losses)
bounds common gcd loss of alternative next nearest edits by exp(O(log^2 m))
in a close cluster. Packing selects a small-loss slot in each fixed-size
group. For fixed r and c<6/log16, sufficiently large fixed groups therefore
supply r prescribed nearest edits with vanishing displacement through lag c*m.
Cut-floor agreement uses the hypothetical actual gap; no actual hole is claimed.
Slot selection remains free, unlike an externally fixed list or every-prime rule.
For a fixed close path an early split needs earlier cumulative gcd loss at least
(6-c*log16)*m+o(m). This necessary condition is not a hit or sufficient split.

The three old actual fixtures disprove pointwise G=1 and G<p; asymptotic
sublinear loss is unrefuted. Parent exact replay1663 assertions matched
byte-for-byte. Independent review found no D; I1 history/span/envelope bounds
clarified through one focused recheck plus the literal requested final bound,
parent-checked. Q1 same centered-error mass with actual complementary factors
remains open. Full scope/returns/dispositions in the
[review record](agy-reports/m4-continuation-review.md#alternative-nearest-loss-packing--2026-11-29-utc).
No Lean/dependency change or V/M4 acceptance.

Next bounded question: can the common-history estimate on a longer span
L=delta*m/log m bound the number of actual large-loss primes by O(log X)
in[X,2X]? If so, does rare loss plus a permanent gap force any actual
canonical-branch inequality, rather than another avoiding comparison?
A single permitted Astra/Medium discovery checkpoint started00:06UTC,
worker actual_loss_rigidity_astra,20–30minute reassessment. Its separate
account-wide usage baseline is00:06:44.539154Z,96%,same original account/
window/credits31793.4978140000. Original trial100%/4charged/56unused retained;
additional25-point block96%/0measuredcharged/25unused at that snapshot.
Do not attribute all concurrent debit precisely to one model or reset the budget.


## 2026-11-29 — Actual rare losses and finite Gaussian phase freedom

The Astra checkpoint delivered an actual arithmetic strengthening:
[at most O_epsilon(1) actual first-nearest losses](m4-crt-phase.md#actual-large-nearest-losses-are-rare-but-do-not-select-a-real-phase)
per dyadic shell exceed epsilon*n in logarithmic size. The interval-lcm
packing proof, simplified in review, uses only Chebyshev and ambient
denominators. It permits infinitely many exceptional slots and says nothing
about sequential losses of an edited path. No actual hole is assumed.

The combined consumer still fails to select an actual real phase. One finite
edit with log P=O(log^3 N) preserves every Q,e,eta and full numerators modulo
Q/P throughout the dyadic window. It retains fixed marked low G exactly and
only decreases the others by at most O(log^3 N). Yet it can miss(1/3,2/3)
at every admissible selected time, or hit a fixed target at one chosen time.
The signed Gaussian and shadow errors retain their actual bounds and n+1
offset. These distinct comparisons lose exact forcing at one index, use
quasipolynomial height and allow amplitude up to1; they are not infinite
avoiders. A single-j variant has polynomial height but not small amplitude.

Parent replay553 exact assertions matched; fixtures use true S_(2N) and do
not independently evaluate quadrature or instantiate asymptotic admissibility.
Independent review: no D; I1 elementary rarity proof and I2 transfer/target
uniformity/ratio clarifications applied and rechecked. Q1 actual-scale plus
polynomial-height steering remains open. Full evidence/dispositions in the
[review record](agy-reports/m4-continuation-review.md#actual-rarity-and-gaussian-phase-freedom--2026-11-29-utc).
No Lean/dependency change; V/M4 remain incomplete.

Astra/Medium discovery interval00:06:44.539154Z–00:15:22.051219Z changed
account-wide meter96% to95%,same original account/plan/window/credits.
Charge1point to this overlapping interval including supervisor work, not a
pure per-model charge. Post-review00:22:07.822793Z remains95%.
Additional25-point block baseline96%:1charged/24unused. Original trial
baseline100%:5charged/55unused. No credit spend/reset/purchase.

Next changed test: move the forcing edit from M/2 to L=M-H, H=O(log^2 M),
near the later dyadic anchor M. Count the joint actual-scale interval
abs(a/P)<=C/M^2 and target multiplier16^H with quiet-prime CRT exclusions;
check whether quasipolynomial steering persists. Then distinguish polynomial
height via the full sparse admissible set, without claiming a generic
measure bound controls the actual phase. Fresh Sol/Medium worker
forcing_scale_window_discovery owns that scratch investigation.


## 2026-11-29 — Forcing-scale steering and actual raw-pole resonance

The [late-edit argument](m4-fourier-windows.md#forcing-sized-steering-has-a-height-cost-and-a-raw-pole-boundary)
now retains positive O(M^-2) forcing magnitude, all state denominators and
centered errors, and the exact quiet-prime gcd-ratio profile. It can steer
all admissible phases with log height O(s^2/log s), s=log2 M. This is a
height upper bound, not a claim that every witness is superpolynomial.
A polynomial-height actual-scale edit can steer one early selected time.
The generic all-phase lower bound matches the whole-window order only;
its measure estimate says nothing about the actual BBP phase.

A different natural-support condition is rigid: bounded INTEGER edits on the
four raw denominators at L=M-ceil(s/2)-d affect selected phases by o(1).
For actual A, an aligned O(s) block is integer plus a small positive residue.
Adjacent sites have an explicit dyadic part plus small positive residue;
one actual term contributes1/4+o(1). This refutes blanket termwise suffix
excision, not block cancellation or unknown old-prefix placements. The exact
recurrence offset remains M+j+1, and true phase conclusions use admissible j.

Parent replay1072 exact assertions matched: small comparisons and large modular
identities, no huge prefix/digit census. Independent review found no D.
I1 height guarantee and I2 termwise qualifier applied/rechecked; optional
primitive-edit lower-witness repair declined as unnecessary. Q1 adjacent
aggregate/old-prefix consumer remains open. Full scope/returns in the
[review record](agy-reports/m4-continuation-review.md#forcing-scale-steering-and-raw-pole-boundary--2026-11-29-utc).
No Lean/dependency changes; V/M4 remain incomplete.

Next actual-arithmetic question is the aggregate dyadic residue on a specified
adjacent O(s) suffix. Parent preliminary fixed modular tests suggest quarter
cancellation for H=1..s/2+1 at the first shift, not a surviving isolated quarter.
These observations are unreviewed hints, not accepted results. Fresh Astra/Medium
worker actual_suffix_aggregate_astra started00:34UTC for a20–30minute
checkpoint, retaining the exact older prefix and seeking a joint consumer.
A fixed suffix contribution is homogeneous in16^j and does not force a hit
for an arbitrary prefix; the moving quarter map is likewise affine-conjugate.

Fresh00:34:25.073628Z meter95%,schema1/exit0/nonstale, same original
account/prolite/window/credits31793.4978140000. This new Astra-overlap
baseline is95%; previous Astra interval already charged1account-wide point.
Additional25block baseline96%:1charged/24unused; original100trial:
5charged/55unused. Reserve guard72%,ceiling71%; no credit use/reset/purchase.


## 2026-11-29 — Signed actual suffix and common-output older-prefix grid

[Actual suffix endpoint moments](m4-fourier-windows.md#actual-suffix-cancellation-and-joint-grids-of-older-prefixes)
show the half-logarithmic adjacent block cancels its isolated quarter, leaving
integer plus strictly positive o(1). An actual older initialized prefix lies
below the output in a common lift and the checked frozen current prefix lies
above, giving an additional conditional right-margin transfer. Other blocks
retain159/256 or15/16 at boundary offsets; specified longer aligned suffixes
also vanish. These are actual arithmetic, not phase resampling.

A moving family of actual amplified older-prefix samples at each common
admissible output has maximum gap O(log s/s), via a shifted7mod8 coefficient
permutation with growing q. Their unweighted fixed-frequency mean tends to0,
but restoring each matching tail gives exactly the SAME output and a mean
of modulus1. No actual recurrence hit follows. The unique upward canonical
comparison among these ordered actual residues locates the output; no estimate
selects that comparison's label or target arc. This is the explicit gap,
not an unresolved integer-moment or grid computation.

Parent replay1308 assertions matched byte-for-byte, no prefix/digit census.
Independent review no D; I1 fixed/growing grid hypotheses applied/rechecked.
Q1 actual paired-numerator signs remain open, blocking V/M4. Full scope,
evidence and returned reviews in the
[review record](agy-reports/m4-continuation-review.md#actual-suffix-signs-and-common-output-prefix-grid--2026-11-29-utc).
No Lean/dependency change or M4 acceptance.

Astra2 overlap00:34:25.073628Z95% to00:46:55.510882Z94% charges1point
account-wide including supervisor, not pure model usage. Fresh00:49:35.174063Z
remains94%,sameaccount/prolite/reset/credits31793.4978140000. Additional25
block96%:2used23unused; original100trial:6used54unused. No credit/reset use.

Next changed question: an A-specific signed inequality for actual paired
canonical numerators or a new necessary consequence of a permanent actual
hole. Fresh Astra/Medium worker canonical_sign_discovery_astra started00:49UTC,
a20–30minute checkpoint, baseline94%. It must not merely rename BBP digit
extraction or extend unweighted grids; initialization, all thresholds/intervals
and n+1 remain fixed. Discovering a new mechanism is authorized research.


## 2026-11-29 — Actual signed near-return count and its missing upper bound

The [fixed-order rational pair hierarchy](m4-crt-phase.md#actual-tail-coefficients-define-a-signed-near-return-hierarchy)
uses actual initialized amplified prefixes at consecutive output times, with
an A-specific signed tail center. A permanent actual hole forces at least
c_w*N^(2-d)/(log N)^2 successes at each fixed order, d<1. The derivative
remainder gain controls the same pairs across any finite order list. A reduced
denominator exp(6k+o(N)) excludes exact integral coincidences, but guarantees
only a tiny lower separation and no upper count. The test is sandwiched by
true-phase return counts at1/N and3/N, so it does not add independent samples.

Every different fixed rational-period rational forcing fails the A-tuned test
at its first Laurent mismatch. Explicit positive CM G=F+16U-U(.+1), using
F's same thirteen poles and rational phase, repairs cubic order but fails
quartic. It retains denominator exponent8, not actual6; it is no countermodel
to all actual inputs. No actual pair upper estimate or V visit was obtained.

Parent exact replay matched jets/gauge cases and120 rigorous tail enclosures,
without actual prefix/word census. Independent review no D; I1 all-order
nonvanishing/event and I2 denominator guarantee applied/rechecked, with the
true-count sandwich. Q1 actual centered-numerator upper count remains open.
Full scope/returns in the
[review record](agy-reports/m4-continuation-review.md#signed-near-return-hierarchy--2026-11-29-utc).

Astra3 interval00:49:35Z94%–01:03:51Z93% charges1account-wide point including
supervisor work. Fresh01:09:07.121037Z remains93%,sameaccount/prolite/reset/
credits31793.4978140000. Additional25block baseline96%:3used22unused;
original100trial:7used53unused. Reserveguard72%,ceiling71%; no credit/reset use.

Separate parent formalization now implements the surviving shifted raw-moment
integrality/HasSum/binomial ingredient, including negative integer shifts and
coefficients0,1,16D-23. Full pinned lake build and Test audit have passed;
a fresh independent Lean review is active and acceptance/publication remain
pending for that exact separate code scope. This paper cycle publishes only
its reviewed Markdown. The full suffix bracket/grid and pair-count theorem
remain paper-level; no actual placement premise is discharged. V/M4 incomplete.


## 2026-11-29 — Shifted raw-moment prerequisite kernel checked

The [new module](../PiDisjunctivity/BBP/ShiftedTailMoments.lean) formalizes the
surviving raw-moment ingredient of the actual suffix argument. For every
k:Nat and D:Int, the exact actual four-pole geometric series converges,
equals its finite binomial translation and has an integer value. The first
moments are0,1,16D-23. A public existing-moment HasSum interface supports
the translation. No shifted-tail remainder, signed bracket, moving grid,
pair-count upper estimate or actual visitation is claimed formalized.

Pinned full lake build7257jobs and lake env lean Test.lean exit0; early root
probes explicitly instantiate the new theorem and expanded raw source form,
including D=-1 giving-39 and odd order giving1. All eight new exact axiom
guards retain propext,Classical.choice,Quot.sound only. No pin/dependency
change, sorry/admit/custom axiom or native evaluation bypass. Compilation
repairs were local rewriting, finite-sum unfolding and function eta-expansion;
no mathematical hypothesis was introduced or weakened.

Fresh independent review found no D or blocking Q. I1 odd-order expanded
audit applied, Test rerun and focused review passed. Full code scope/receipt/
returns in the [review record](agy-reports/m4-continuation-review.md#shifted-raw-moments-kernel-implementation--2026-11-29-utc).
Blueprint and owner distinguish this checked prerequisite from paper-level
suffix estimates. V/M4 remain incomplete.

One fresh Astra/Medium actual_pair_bound_astra started01:13UTC,20–30minute
checkpoint on the first missing actual fixed-order pair upper inequality;
it must not add a new hierarchy instead of attempting an estimate. Fresh
baseline01:13:54.310762Z93%,same original account/prolite/window/credits.
Additional25block96%:3used22unused; original100trial:7used53unused.
Reserveguard72%,ceiling71%; no reset/purchase/credit use. Continue research
within authorization after publishing this reviewed prerequisite.


## 2026-11-29 — Cofactor means do not bound the initialized diagonal

The [reviewed CRT appendix](m4-crt-phase.md#pure-prime-means-do-not-select-the-initialized-diagonal)
proves a three-prime fiber upper mean but restoring the complementary numerator
recovers the same actual phase. No actual upper count follows. For every large
N an N-dependent, nonzero initial-entry perturbation preserves exact forcing,
all window denominators and components outside Q, yet makes all cubic pairs
succeed. Its entry varies with N; it is no fixed-entry asymptotic counterexample
and says nothing decisive about the actual zero entry. The contemplated global
pair upper bound would already imply binary density restrictions via collision
entropy. These are paper-level diagnostics, not visits or a proof of V/M4.

Exact parent replay at N8192 matched the immutable packet, without an actual
word/pair census. Independent review no D; I1/I2 tracked derivation and entropy
clarifications applied/rechecked, Q1 actual initialized control open. Full
scope, hashes, caller evidence and returns are in the
[review record](agy-reports/m4-continuation-review.md#initialized-diagonal-and-full-window-cofactor-obstruction--2026-11-29-utc).

Astra4 interval01:13:54Z93%–01:31UTC92% charges1 account-wide point including
supervisor. Latest01:41:27.668610Z meter91%,schema1/exit0/nonstale, sameaccount/
prolite/reset2026-12-05T21:34:44Z/credits31793.4978140000. Additional25block
baseline96%:5used20unused. Original60trial100%:9used51unused. Subsequent
92→91 debit includes root proof/review work; no pure-model attribution.
Reserveguard72%,ceiling71%; no reset/purchase/credit use. Continue authorized
research. Separate full shifted-tail expansion code passes build/Test and is
under independent review; this paper checkpoint excludes that pending scope.


## 2026-11-29 — Exact shifted-tail expansion kernel checked

[ShiftedTailExpansion.lean](../PiDisjunctivity/BBP/ShiftedTailExpansion.lean)
proves actual finite reciprocal division, HasSum of the explicitly defined
four-pole remainder, and the full finite tail equality for0<N,D<=N, all
natural orders including zero. For0<N,2D<=N it proves the uniform absolute
bound2[8(D+K+2)]^K/(8N)^(K+1), and the correctly amplified bound for every
natural E. This formalizes generic(SE), not a convergent asymptotic series.

Pinned full lake build7259jobs and Test exit0; root audits instantiate D=N,
K=0, an explicit physical coefficient index, and a shift-dependent order-three
correction. Five new axiom guards retain only propext,Classical.choice,
Quot.sound. Compiler repairs were algebraic rewriting/series eta-expansion;
no unproved mathematical hypothesis or trust exception was introduced.
Independent review found no Lean defect. I1 stronger order-three consumer
added/rechecked; D1 status wording now states the amplification factor
explicitly and was rechecked. Full scope and returns in the
[review record](agy-reports/m4-continuation-review.md#shifted-tail-expansion-and-absolute-remainder--2026-11-29-utc).

Next bounded question is the signed endpoint remainder, beginning with the
negative D=1 endpoint and positive large-shift endpoint. Admissible-scale
error decay, integral clearing, suffix assembly/grid and actual placement
remain separate. No actual upper count or V/M4 conclusion. Continue the
additional25point block from96%, latest verified91%:5used20unused; original
100%trial9used51unused. Baselines/account/window/credits/reserve unchanged.


## 2026-11-29 — Signed dyadic tail endpoints kernel checked

[ShiftedTailSigns.lean](../PiDisjunctivity/BBP/ShiftedTailSigns.lean) proves
negative shift-one remainder for positive even K and N>0. For K>=2,
K+5<=D,2D<=N the actual shifted remainder is at least(8N)^(-(K+1));
this positive bound also permits odd K. The proof retains exact finite
prefix plus shifted infinite suffix, with genuine series convergence.

[ShiftedTailShadow.lean](../PiDisjunctivity/BBP/ShiftedTailShadow.lean) proves
generic dyadic integral clearing and both endpoint shadows for s>=512,
every original admissible h>=1 and v. The first actual tail is integer minus
a positive error<=2^(-s/8), the second integer plus a positive error<=2^(-s/4).
Odd s is included. These explicit rates are coarser than the paper's
2^(-s/2+o(s)), which is not claimed formalized. Finite suffix assembly,
prefix bracket, joint grid and initialized placement remain downstream.

Pinned full build7263jobs and Test exit0, six standard-three-axiom guards.
Root checks include N=1 negative endpoint, equality in both positive-bound
premises, odd K, odd s with maximal v and exact-clearing v=0. Independent
review found no Lean defect. D1 positive-anchor premise in prose and I1
odd-parity equality consumer were applied/rechecked. A failed literal-index
fixture caused definitional normalization recursion depth, repaired by
preserving symbolic natural indices; no mathematical premise or trust option
changed. Full scope/returns in the
[review record](agy-reports/m4-continuation-review.md#shifted-dyadic-endpoint-signs-and-decay--2026-11-29-utc).

Latest verified01:53:11.365151Z91%, same account/prolite/window/credits.
Additional25block96%:5used20unused; original100trial9used51unused.
Reserveguard72%,ceiling71%. No reset/purchase/credit use. Continue with the
exact finite suffix and actual older-prefix bracket consumer; V/M4 remain open.


## 2026-11-29 — Actual suffix and initialized bracket kernel implementation

[ShiftedSuffix.lean](../PiDisjunctivity/BBP/ShiftedSuffix.lean) proves the
actual finite suffix identity, a positive dyadic modular suffix error, and
an opposite-sided bracket of the actual output between integer lifts of the
older and current frozen initialized prefixes. For s>=512 and every original
permitted h>=1,v, the older-lift/output displacement is0<delta<2^(-s/3).
The exact recurrence consumer at index2^s+j+1 retains actual older-prefix
placement in(a,b-2^(-s/3)),0<=a,b<=1. That premise remains unproved.

A refined logarithmic estimate log_2(s+2)<=s/51 and polynomial bound
2^(5s/12) yield first/large endpoint absolute errors2^(-s/4),2^(-s/3).
All prior public contracts remain unchanged; odd exponents and their exact
clearing boundary are retained. The positive lower endpoint error>=1/(8M)
strictly dominates the actual late output tail. No joint-grid permutation,
canonical phase position, visit or V/M4 proof follows.

Pinned full build7265jobs and Test exit0; seven new exact axiom guards
standard3. Root probes check physical suffix coefficients, maximal supported
block, empty block, one-coefficient identity, boundary target(0,1), and a
concrete odd513,h1,v0 bracket without assumed admissibility. Independent
review no D; I1 total-domain docstring and I2 concrete boundary consumer
implemented and independently rechecked. Full scope and returns in the
[review record](agy-reports/m4-continuation-review.md#actual-suffix-and-initialized-prefix-bracket--2026-11-29-utc).

Astra5 actual_moment_taylor_bridge ran02:00:20Z91%–02:06:28Z90%, charging
1account-wide point including parent work. It supplied frozen compiled
Taylor/Stirling and all-order signed finite-residue weights, not a grid or
phase-placement result. Parent production integration/independent review
remain pending. Latest usable02:08:16.100747Z90%, same account/prolite/reset/
credits31793.4978140000. Additional25block96%:6used19unused; original100trial
10used50unused. Reserveguard72%,ceiling71%; no reset/purchase/credit use.
Continue with the exact finite-weight joint-grid prerequisite and actual
placement question. V/M4 incomplete.


## 2026-11-29 — Actual moments to integral finite weights kernel implementation

[MomentTaylorWeights.lean](../PiDisjunctivity/BBP/MomentTaylorWeights.lean)
proves the unconditional all-order finite Stirling transform for the actual
raw moments, using integer coefficients of the explicit signed rational
formal Taylor series. Triangular recurrence uniqueness identifies the actual
real geometric moments with the polynomial model; they are not redefined.

For every Q dividing c!, the same finite signed Pascal weights represent
actual P_k(D) modulo Q for all k and signed D. An actual integer representative
is supplied by checked integrality. Odd k has the exterior minus sign; the
odd-index weights sum to1 mod2 when2 divides c!. All Taylor coefficients
have the explicit integer recurrence. This formalizes the exact bridge used
by the reviewed PB/JG argument, not its lifting, permutation, geometric grid,
canonical initialized carry or target placement. V/M4 remain incomplete.

Pinned full build7291jobs and Test exit0; six exact standard3 axiom guards.
Root definition probes, low coefficients0,-1,-11, signed P2(-1)=-39 mod16,
odd7>cutoff6, constant cancellation and an actual integer-witness consumer
pass. Independent review no D/blocking Q. I1 row reference and I2 exact known
moment at k=c=Q=2 were implemented and independently rechecked. The latter
independently derives weights1,-1 and the RHS residue before consuming the
actual bridge. Full review scope/returns are in the
[review record](agy-reports/m4-continuation-review.md#actual-taylorstirling-finite-residue-bridge--2026-11-29-utc).

Latest fresh02:15:40.672384Z90%, same original account/prolite/window/
credits31793.4978140000. Additional25block96%:6used19unused; original100trial
10used50unused. Reserveguard72%,ceiling71%; no reset/purchase/credit use.
Next bounded proof question: exact binary residue lifting/permutation from
these actual finite weights, retaining all cutoff and parity hypotheses.
Actual phase-placement work remains open, distinct from this prerequisite.


## 2026-11-29 — Actual moment residue grid kernel implementation

[MomentDyadicResidues.lean](../PiDisjunctivity/BBP/MomentDyadicResidues.lean)
proves actual P_k(D)=7 mod8 at odd k>=3 and the exact half-modulus increment
for odd k>=i+4 and odd signed stride d. It uses actual uniform finite weights,
vanishing even bases, odd-power period and the actual odd-index weight sum.
[MomentResidueGrid.lean](../PiDisjunctivity/BBP/MomentResidueGrid.lean) uses
binary lifting on normalized(z-7)/8. At every t>=1 the q=2^(4t-3) specified
slots cover all7mod8 classes modulo16^t, for every h,v>=0 and odd signed d.
No separate uniqueness contract or initialized-phase selection is claimed.

Pinned full build7295jobs, Test and early root interfaces/boundary probe
exit0; three exact standard3 axiom guards. Tests explicitly consume the
vanishing-order equality i3,k7 with negative D,d, and both t1 labels7/15
under a negative odd stride. Separate review no D. I1 slot-dependent
amplification wording clarified and independently rechecked. Full evidence in the
[review record](agy-reports/m4-continuation-review.md#actual-moment-dyadic-residues-and-complete-coverage--2026-11-29-utc).

Q1 next consumer is one actual common-output older-prefix slot, retaining
4t<=d, half-anchor bound, exponent identities and explicit scaled(SE) error.
Parent `/tmp/pi-m4-joint-prefix/Residual.lean` already compiles finite
correction splitting, that one-slot prefix formula and exact collapse after
restoring its matching tail; these are pending integration/review. Uniform
error across slots and canonical actual placement remain separate. V/M4 open.

Latest02:29:09.652648Z90%, same original account/prolite/reset/credits.
Additional25block96%:6used19unused; original100trial10used50unused.
Reserveguard72%,ceiling71%; no reset/purchase/credit use. Continue authorized
research after this reviewed arithmetic checkpoint.


## 2026-11-29 — Actual common-output prefix grid kernel checked

[JointGridBounds.lean](../PiDisjunctivity/BBP/JointGridBounds.lean) proves
all slot geometry and the uniform actual error bound Q^-1*2^(-s/4), with
s>=32 and original h/v/precision growth hypotheses. No evenness or maximal
Q is needed for that estimate.
[JointPrefixGrid.lean](../PiDisjunctivity/BBP/JointPrefixGrid.lean) adds even
s for the actual odd stride, finite correction clearing, every7mod8 residue
label and the initialized older-prefix identity at a COMMON output M+j.
Amplification E is slot-dependent. Its exact matching-tail consumer restores
every sample to the same true phase16^(M+j)*pi. All shifted moments, prefixes
and remainders remain actual; no placement hypothesis enters the grid.

Pinned full build7299jobs, Test and early root bounds probe exit0, six
standard3 guards. Nonvacuous s2048,h1,v128,t1, physical low-order residual,
D=N identity and exact restoration consumers pass. Independent review no D.
I1 stale analytic-status/specific-endpoint wording clarified and rechecked;
full scope and returns in the
[review record](agy-reports/m4-continuation-review.md#actual-joint-prefix-grid-and-matching-tail-collapse--2026-11-29-utc).
The error rate is coarser than the paper's sharper asymptotic, explicitly
retained as such. No target hit or V/M4 conclusion.

Arbitrary sampled-grid interval hits and placement of the SPECIFIC
D=floor(s/2)+2 suffix endpoint are different contracts. Canonical carry and
that endpoint's placement remain open. Next bounded mathematical research
returns to the actual zero-entry numerator/carry problem, without treating
further generic grid consequences as a new placement estimate. User's status
question was answered candidly: foundations are checked; evidence for a
proof of the missing actual placement remains weak. Existing Furstenberg/
second-radix screens must not be repeated as fresh leads.

Latest usable02:48:26.908234Z89%, same account/prolite/reset/credits.
Additional25block96%:7used18unused; original100trial11used49unused.
Reserveguard72%,ceiling71%; no reset/purchase/credit use. Continue authorized
research after publishing this reviewed assembly. V/M4 incomplete.


## 2026-11-29 — Actual old-lattice sign classifier, not sign placement

The [quarter-anchor paper result](m4-crt-phase.md#signed-quarter-anchor-prediction-on-the-actual-old-numerator-lattice)
uses the actual zero-initialized S_m at M=2^s=4m, s even. An explicit dyadic
filter gives a signed error below1/den(S_m), with the large exact dyadic
predictor denominator retained. Outside R=0, actual canonical comparisons
are decided by the initialized numerator plus high dyadic carries. Exact
short BBP gaps imply at mostQ/8 exceptional v-columns for fixed(s,t), over
all original h. This bounds ambiguous classifications, not either sign.

Independent review found no defects; explicit residue representatives/scale
quantifiers and the actual reduced-denominator paper/PNT reference clarified.
Finite exact checker replay exited0 and matched the frozen receipt; the
miniature m1 sign differs from the eventual sign, explicitly retained. Full
scope, hashes, limits and D/I/Q in the existing review record. No new Lean
claim or V/M4 conclusion. First missing implication is cofinal placement of
actual p_j plus high dyadic carry in each required interior target band;
even cofinal existence of the exceptional near-zero trigger is unproved.

Next bounded investigation must address ordinary nonexceptional high-bit
carry transitions under one missing word. Tiny-theta divisibility, the old
lattice denominator and rare-column exclusion do not provide sign frequency.
Fresh03:24:52Z87% on same account/window/reset/credits: additional25block
baseline96% gives9used16unused; original100baseline gives13used47unused.
Reserveguard72%,ceiling71%; no reset/purchase/credit use. Continue authorized
research through this checkpoint, with M4 incomplete.


## 2026-11-29 — Ordinary kicks do not make the guarded hole test selective

The [new exact paper test](m4-crt-phase.md#ordinary-physical-kicks-and-four-actual-dyadic-anchor-pole-lifts)
reindexes the M-term geometric correction: each physical Taylor defect is
positive, and its short weighted sum after the actual old-denominator scaling
is superexponentially small. It determines the coarse integer forcing kick,
including the integral case. The actual endpoint integer still remains.
At the SAME actual initialized starting state, EVERY candidate endpoint
integer passes the guarded absent-word cut test, within(16^k+1)/q of the
same common output. This suspends that specific consumer, not local
arithmetic generally, and asserts no attainability of varied candidates.

A different exact opening: on cofinal s=2^r,r=2^u, exactly four raw binary-
offset pole lifts of the actual quarter-head sum to a negative displacement
between−300 and−120 times2^(16h+4v−s), uniformly vanishing. Actual
S_(m−2), four remaining poles and filtered tail are all retained. One remaining
c6 pole yields an explicit centered modular-power collapse criterion; its
limit is unknown and success alone would still leave full target placement.
Relative bracket refinements without that placement are deferred.

Parent full packet read/reconstruction and unchanged exact replay exit0,
empty stderr, byte-identical receipt.27 small separating floor cases,8 small
folds and four admissible65536 rectangle-corner reductions at t1,2. These
are not asymptotic or phase-distribution evidence. Separate review found
no defects; I1 reproduction/evidence wording clarified, Q1/Q2 retained.
Full returns/scope/hashes in the existing review record. No Lean changes.
Latest03:39:27Z87%, same account/window/reset/credits, additional25block
baseline96% gives9used16unused; original100baseline13used47unused.
Astra7 launch87→end87 whole points, not zero usage. Reserve72%,ceiling71%;
no reset/purchase/credit use. V/M4 remain incomplete; continue authorized
investigation of an actual global phase or the precise residual test.


## 2026-11-29 — Independent period denominator improves, initialized phase remains

The [Pschill/Euler paper investigation](m4-crt-phase.md#independent-pschill-head-and-the-unselected-common-phase)
adds a genuinely distinct exact pi period after the simpler Euler series
collapses to(A-Ahat)/2. Its signed logarithm regrouping reconstructs the
published identity independently at paper level. Both rendered source
pages show negative c45; the apparent plus was a web-parser artifact, not
a source error. No source Lean code was imported or rebuilt.

At aligned physical m=15L the actual reduced denominator has log=(8/3)m+o(m).
Normalized prime compression has leading magnitude2 and remainder<=3/2,
so every fixed-scale rational state is nonzero before reducing modulo p.
Fixed H before cutoff infinity, and PNT, justify the exact exponent.
Actual unequal A/Ahat and triple gcds follow; at u,v=m+o(m), the shared
exponent falls from4 to8/3. This still leaves unit-preserving translated
phase alternatives for the denominator/relative-tail interface. They
preserve full raw/scaled denominators and exact relative tails, but change
the initialized numerators and reconstructed period. They are not pi or V
counterexamples. Aligned m is not dyadic; comparisons use entire exact
tails with explicit scaling and no new amplified-small-error assertion.

Parent full read/reconstruction and unchanged replay exit0, empty stderr,
byte-identical receipt. Both source images inspected. Full counts/hashes
and independent returns in owner/review record. Review found no defects;
I1 precise scale/asymptotic coverage clarified. Q1 retained actual target
placement. A quadratic relation would break exact rational-translation
symmetry, but uniqueness does not give a visit. Its old sign-to-zero tail
interval has Q2*width→infinity, so its necessary modular test is vacuous.
Next changed test must supply a sharper interval and FULL corrected
conductor with Q2*width<1/2, initialized-data evaluation and actual
missing-word exclusion. Do not repeat scalar square-root enclosures.

Latest04:00:45.893138Z86%, sameaccount/reset/credits; additional25 baseline96
now10used15unused, original100 now14used46unused. Sol discovery interval
87→86 includes parent work. Reserveguard72%,ceiling71%; no credit/reset/
purchase use. No new Lean theorem. V/M4 incomplete; authorized work continues.


## 2026-11-29 — Nonlinear precision separates edits, not the actual word

[Apéry precision and mixed-square paper results](m4-shared-residuals.md#an-apéry-precision-test-for-rational-edits-of-the-initialized-orbit)
change the quadratic test's status. The full reduced rational conductor and
adjacent-center width do satisfy Q*width<1/2 at a linear approximation order.
For every nonzero rational edit h=k/g of W=16^N*pi, some modular test at
order<=C(1+N+log max(2,g,abs k)) rejects it, with C absolute but numerically
unspecified. Nearest-integer residuals yield an exact Apéry recurrence;
rational Cramer heights and the degree2 Waldschmidt measure give a strict
contradiction. Actual initialized rational evaluation pays its full linear
uncertainty and entire integer part. These source inputs remain paper-level;
no corresponding kernel transcendence/Beukers/PNT result is claimed.

The actual zero edit passes even under hypothetical word avoidance. Exact
fixtures reject modified hitting entries as well as modified avoiding entries.
Thus relative identification, exact curve uniqueness and rational-entry
visitation equivalence give no chosen cylinder hit. This is the first
unsupported implication, not a compiler issue. The next research must
condition an ABSOLUTE actual phase estimate on a missing word or produce a
same-anchor guarded hit, rather than more relative edit rejection.

A separate actual mixed square cancels old p² poles and exposes the genuine
simple residue8q_p(2)−6sigma−2tau, with full incomplete endpoint retained.
Fixed-H root packing proves weighted cancellations o(M²), giving a density
lower conductor bound56n/3. The raw quadratic denominator has exact log16R;
the mixed one has uniform upper88n/3 versus raw32n and lower16n. Its literal
real residual grows as16^n*pi/(16n); density gives no sparse-dyadic placement.
An actual n19,p113 exception rules out universal simple-pole persistence.

Independent review D1 sign-scope overclaim corrected/rechecked, I1 reconstructed
period wording clarified, Q1 actual placement retained open. Parent unchanged
replay exit0, empty stderr, identical receipt; full scope/source hashes and
all limits in existing review record. Initial mixed-fixture unsquared helper
exit1 is archived; squared repair then passed twice in child and parent.
No source error, new Lean/dependency/axiom, actual phase census or V/M4 claim.
Latest04:22:49.164500Z85%, same account/window/reset/credits. Additional25
baseline96%:11used14unused; original100%:15used45unused. Astra8 interval
04:05:24Z86%→04:19:32Z85% includes parent work. Reserveguard72%,ceiling71%;
no reset/purchase/credit use. Authorized research continues through this
checkpoint. Do not manufacture a successful V consumer from edit exclusion.


### 2026-11-29 — Actual quadratic word-scale collision criterion

Independently reviewed paper reduction in
[mixed residuals](m4-shared-residuals.md#actual-quadratic-cofactor-and-the-word-scale-collision-test).
An eventual omitted word forces a power excess of nonzero rational-source
matches for the actual initialized Z_n=floor(sqrt(T_(2n))). The precise
joint upper bound is unproved. Factor-four energy comparison shows that
at the contemplated little-o scale it is equivalent to ordinary actual
π block collision energy; source-only Weil cancellation does not advance
that bound. Cofinal primes2·16^H<p<4·16^H remove modular wrap, leaving literal
root-block repetitions. Local entropy and absolute CRT results expose the
same selection gap. No new Lean/code changes or actual digit census.
Fresh read-only Sol review/focused rechecks: no defects, I1/I2 applied,
I3 placement applied, Q1 actual root-prefix upper remains open. Full evidence
and packet hashes in owner/review record. Continue with a changed question
about actual selection; V/M4 incomplete. Budget83%,13 of additional25 used,
12 unused at04:58:05Z; originaltrial17 of60used,43unused; same reset/account
and unchanged credits, reserve72/ceiling71.


### 2026-11-29 — Quadratic reflected zero and selected square gaps

[Owner](m4-shared-residuals.md#the-initialized-near-shift-square-gaps).
Exact two-radical elimination proves noncoincidence but its exp64n denominator
makes spacing useless at the word scale. The initialized squared row has a
zero reflected 2-adic sum, proved by a convergent formal dilogarithm identity;
T_(2n)/8 is an exact analytic isometry. On equal-root-block fibres actual gap
labels separate with v₂difference=3+v₂lag. This bounds a tagged SUBSET only.
Canonical gap bytes are nonperiodic; recurring complexity≥r+1, while full
byte entropy is equivalent to ordinary π digit entropy and remains open.
An exact prescribed-progression divisibility test would give words, but its
late-success supply is unproved. n25 refutes only a weaker unqualified finite
raw-square implication, not that progression or an eventual claim. Parent
proved no fixed algebraic relation for the raw joint analytic graph; this
structural statement uses noπirrationality and gives no word estimate.

Parent full packet/replay/source-algebra reconstruction, exit0/empty stderr/
identical receipt. Independent Sol review D1 scoped/focusedrechecked, I1/I2
applied, Q1 actual jointselection retained. Full review/packet hashes in owner
and existing review record. No Lean/code changes, full repetition upper,
actual digit census orV/M4 acceptance. Next question must constrain canonical
gap-label selection rather than assume continuous bytes or full entropy.
At05:22:48Z82%,14 ofadditional25used11unused; original18 of60used42unused,
sameaccount/reset and unchangedcredits, guard72/ceiling71.


### 2026-11-29 — Finite-precision gap comparison and the cost of tags

[Owner](m4-shared-residuals.md#canonical-gap-bytes-exact-adjacent-obstruction-and-finite-precision-comparison).
A global altered rational retains exact actual quadratic q, all leading raw
odd-prime units and growing dyadic precision, but changes exact forcing and
same-pi coupling. Its canonical gap language can have complexity≤r+63,
nonperiodic bytes and a period16 projection modulo128. Extra second digits
at log-prime weight above(16−8log2)n defeat this small-mesh construction,
not an actual word. Nested dyadic tags on actual collisions are index
congruences: the missing-word lower and proved upper pay the same modulus
factor. No total saving. Exact raw clock and even-adjacent mod16 restriction
survive; no actual complexity improvement beyondr+1 is accepted.

Initial parity-state alphabet/phase claims were retracted before acceptance
and the user-facing draft bound corrected. Failed originals preserved;
corrected8-state enumeration is an unaccepted finite screen. Parent corrected
replay exit0/empty stderr/identical; independent review no defects, I1/I2
clarified/rechecked, Q1 source plus real consumer open, Q2 finite certificate
deferred with plan trigger. Full scope/hashes/returns in owner/review. No
Lean/code changes or actual digit census. V/M4 remain incomplete.
At05:48:26Z81%,15 ofadditional25used10unused; original19 of60used41unused,
same account/reset and unchangedcredits. Continue within guard72/ceiling71.


### 2026-11-29 — Higher pole digits and a kernel-checked finite locking core

[Owner](m4-shared-residuals.md#second-pole-digits-guarded-positive-square-roots-and-window-coherence).
Exact normalized p² residue includes the rational carry and Fermat quotient;
no quotient distribution assumption. Two pole bands lock common-period
comparisons with uniform O(1) squared error; five lock bounded-carry positive
roots. Small-prime saturation and coprime endcaps reconstruct actual heads
on long chains. A changed incoming quadratic seed still realizes arbitrary
prescribed root blocks on the stated shorter linear windows, retaining its
selected local data and actual forcing inside the window. It does not retain
zero initialization or establish a target for the actual zero class.

Parent implemented three generic finite rational locking theorems in
[RationalLock.lean](../PiDisjunctivity/RationalLock.lean), root exports and
full-type/boundary/standard-axiom guards. Early root probe passed, full build
7301jobs and Test passed. Actual BBP pole/PNT/root premises remain paper-only.
Parent unchanged checker replay exit0/empty stderr/identical. Independent
mixed review no defects, I1 independent guard and I2 uniform-error scope
clarified/rechecked, Q1 actual zero-class selection retained. Full returns,
packet hashes and caller evidence in owner/review. No actual word census,
full complexity/collision estimate, or V/M4 acceptance. Next test needs a
word-sensitive constraint with a fixed incoming numerator across windows.
Latest06:10:42Z80%,16 ofadditional25used9unused, original20 of60used40unused;
same account/reset and credits, guard72/ceiling71. Continue authorized work.


### 2026-11-29 — Actual two-edge forcing and regular gap digits

[Owner](m4-shared-residuals.md#two-initialized-quadratic-edges-and-regular-gap-digits).
Paper packet passed independent review and focused recheck. A fixed-source raised-lift test
erases a selected suffix while preserving unsigned small gaps, bounded
carries and all principal pole data; it loses the correct signed gap.
Regular digits detect such edits. Exact short-row forcing imposes three-point
regular-label motion even on linear windows, but this also holds for coherent
artificial avoiding carries. A log-window rational-function bound gives≤56h
starts per carry/scalar fibre and a conditional O_w(p^s log p) upper for a
fixed increment pair under omission. The missing actual match supply remains
open; the zero pair is already sparse on average without word restrictions.

Parent full read/reconstruction and unchanged replay exit0, empty stderr,
identical receipt. Two specific Fermat-quotient source contracts average
bases and do not supply fixed q_p(2) or actual word correlation. Next test
requires independently computed moving regular increments and a charged
nonidentity/count bound, not free labels or the unknown floor. No Lean/code
change, pi digit census or V/M4 acceptance. Full hashes and limits in owner.
Latest06:27:57Z79%,17 ofadditional25used8unused; original21 of60used39unused,
same account/reset and unchangedcredits, guard72/ceiling71.


### 2026-11-29 — Moving linear predictions and sparse matches

[Owner](m4-shared-residuals.md#moving-linear-head-predictions-and-sparse-regular-matches).
Paper packet passed independent review and focused recheck. Substituting the actual unrounded
linear head produces rational targets of degree O(h), not fixed scalar
labels. A sparse-lag argument, including resonances, reuses the existing
finite-field pole classification to bound matches by O(p^(2/3)+sqrt(pD)).
At h=floor(log_16(p)/6), omission with exponent s<1 gives a FULL raw-pair
upper O_w(p^((2+s)/3)). The zero-carry scalar identity needs a separate full
pair test; matching source supply remains wholly unproved. A tiny changed
linear seed suppresses matches across finite prime windows without changing
any quadratic root or tested word, but loses original linear initialization.
No source-frequency conclusion follows from accurate real enclosures.

Parent full-read/reconstruction and unchanged checker replay exit0, empty
stderr, identical receipt; hashes in owner. No Lean/code change or pi-word
census. Next test keeps individual signed gap/word margin in a congruence
annulus and charges exact Fourier cost before invoking source cancellation.
V/M4 remain incomplete. Latest06:44:06Z79%,17 ofadditional25used8unused;
original21 of60used39unused, sameaccount/reset/credits, guard72/ceiling71.


### 2026-11-29 — Exact signed annulus and completion cost

[Owner](m4-shared-residuals.md#exact-signed-annulus-completion-cost-and-primitive-shadows).
Paper packet passed independent review and focused rechecks. The original signed kernel has an
exact alias-free dyadic expansion, with Ω_(B,W)(sqrt(16^i)) absolute cost on
a stationary frequency band after inner cancellation. The source's full
odd complementary character cannot be dropped. All-h absolute replacement
of T_i by16^(2i)π² costs O(f_i); no precision-based detector lower follows.
Bare transforms and triangle bounds are suspended; the signed joint sum
still needs an actual estimate. Small-modulus completion aliases are exact
synthetic controls, not π counterexamples.

Next test is the actual linear-head numerator predicate for a primitive
3-power shadow and a full permitted mesh. The complete moving denominator
and its odd complement remain; neither generic spacing nor a partial
modulus gives actual placement. Without further anchor restrictions this
criterion is V-equivalent, not progress by renaming. Parent full packet
read/reconstruction and unchanged exact replay exit0, empty stderr, identical
receipt; full hashes/limits in owner. No Lean change or actual digit census.
V/M4 remain incomplete; no new source-dependent signed estimate is proved.


### 2026-11-29 — Primitive towers and actual signed reservoirs

[Owner](m4-shared-residuals.md#primitive-bbp-towers-signed-reservoirs-and-predecessor-complexity).
Paper packet passed independent review and focused rechecks. Exact initialized3-adic towers and9-dilation
give a3-free upper approximation with large cost for that formula. Cheap
local recoding has polynomial overhead but changes kicks/clock; retained
dyadic and away-prime classes have an explicit conductor tradeoff. An actual
late-prime reservoir pays the leading mass, but its signed share is larger
than tolerance and is canceled by actual companion rows. No independence.

An explicit signed suffix has full fixed-margin accumulation modulo3. The
old same-index prefix remains. Bugeaud's fixed-degree logarithm bounds give
only necessary rational-proxy height on successful towers, with exact-zero
cases and moving target height charged. Source pp.2–3 visually/contract
checked; no full proof audit/Lean port. The normal-number sparse-anchor
control rejects an unsupported restriction of V. Next coarse test is actual
predecessor escape from low-denominator rational arcs, with full complementary
factors retained. Parent full-read/reconstruction and unchanged replay
exit0/empty stderr/identical; dyadic size fixture extension also passed. No
π-word census, positive full phase estimate or V/M4 acceptance. Full hashes
and evidence limits in owner. Latest07:29:07Z76%,20 ofadditional25used5unused,
original24 of60used36unused, sameaccount/reset/credits; guard72/ceiling71.


### 2026-11-29 — Consecutive anchors and initialized terminal quotient

[Owner](m4-shared-residuals.md#consecutive-anchor-escape-and-the-initialized-terminal-quotient).
Paper packet passed independent review and focused rechecks. The broad predecessor screen is
generic for all seeds, while the true suffix cancels its kick. Almost every
period misses all but finitely many proposed linear-window primitive tests;
a longer H=L²16^L window has almost-everywhere successes by disjoint cylinders.
Neither metric statement decides π. A sufficient single-terminal integer
quotient test retains the exact least real remainder. Its denominator/gcd
and exponentially small Archimedean interval do not determine its low digits;
the exact congruence with the actual numerator cannot be dropped. Parent full
read/reconstruction and unchanged replay exit0, empty stderr, identical;
hashes/limits in owner. No actual π-word census, Lean change, matched escape,
full primitive supply or V/M4 acceptance. Next question: source-specific joint
control of the Euclidean correction and literal dyadic suffix. Fresh07:59:26Z
75%,21 ofadditional25used4unused, original25 of60used35unused; same account,
reset and credits. Guard72/ceiling71. Remote resynchronized at08:00UTC.


### 2026-11-29 — Unknown short-period phase in a primitive shadow

[Owner](m4-shared-residuals.md#short-period-uncertainty-in-an-initialized-primitive-shadow).
Paper packet passed independent review and focused recheck. Complete primitive-orbit correlations
and finite shift averaging tolerate arbitrary r-periodic phases for r=o(L).
Actual rowwise17-primary elision and an early full17-power example fit this
consumer, keeping signed complements, higher poles and all future kicks.
The erased modulus has subword logarithmic size; the remaining initialized
complement has no proved cofinal primitive placement. A coprime periodL
model fails, without saying anything against V. Parent full-read/reconstruction
and unchanged replay exit0/empty stderr/identical; full hashes/counts/limits
in owner. No π digit census, Lean changes or V/M4 acceptance. Next test is
joint resolution/placement of the retained high-pole and prime-to17 phases,
not another marginal density assertion. Latest08:14:44Z74%,22additional points
used3unused, original26used34unused; sameaccount/reset/credits, guard72/ceiling71.


### 2026-11-29 — Polynomial prime-power uncertainty

[Owner](m4-shared-residuals.md#polynomial-17-primary-uncertainty-in-an-initialized-primitive-shadow).
Paper packet passed independent review and focused recheck. Fixed-depth differencing kills a
polynomial17-primary phase while enough3-conductor remains for exact zero
complete correlations. Finite intervals and every shift retain their scopes.
Full17-primary components at actual polynomial source clocks now fit even
with period≥4L. Other primes and forward kicks remain; their signed primitive
placement is unproved. A fixed finite prime support variant excludes3;
exponential17 phases can spoil coverage. The metric rarity persists for each fixed sequence of deterministic
subexponential-size anchor sets independent of the changed period; only E and
the lift are chosen adaptively. No actual hit, external theorem application, Lean change or
V/M4 acceptance. Parent full-read/reconstruction and unchanged replay exit0,
empty stderr, identical; hashes/counts/finite limits in owner. Latest08:24:46Z
74%,22additionalpointsused3unused, original26used34unused, sameaccount/reset/
credits; guard72/ceiling71. Next source test remains the actual joint integer
residual with fixed-lift congruence or an explicit union-lift argument.


### 2026-11-29 — Sourced mixed interval and exact17 denominator

[Owner](m4-shared-residuals.md#a-uniform-mixed-modulus-interval-estimate-and-the-exact-17-part-of-the-initialized-denominator).
Paper packet passed independent paper/source review. Effective-conductor splitting and
two finite differences apply the primary unweighted interval bound with
fixed17/base16, unit coefficient, γ>16 and lengthL≤E′; no moving base or
prime-weighted substitution. Source pages1904–05,1907,1919–20 visually/contract
checked, not full-proof audited/Leanported. Exact top-stratum residues prove
the full17 denominator formula at all initialized anchors. The longer source
window remains subexponential inL and doesn't supply a complementary primitive
hit; exponential clocks really have larger full17 parts, and a model retaining
the first-pole unit still avoids. Parent full packet read/reconstruction and
unchanged replay exit0/empty stderr/identical; hashes/counts/limits in owner.
No actualπdigitcensus, newLean change or V/M4acceptance. Next discriminating
question is higher-stratum control of actual balancedqk_i moduloE_i; even
excluding that particular bounded-numerator model would not proveV. Fresh
08:34:44Z73%,23additionalpointsused2unused, original27used33unused, sameaccount/
reset/credits; guard72/ceiling71. No additional scope authorization inferred.


### 2026-11-29 — Coherent17 numerator and cross-scale primitive separation

[Owner](m4-shared-residuals.md#coherent-initialized-17-primary-residues-and-separation-of-small-primitive-numerators).
Paper packet passed independent review and focused rechecks. Actual17-dilation proves the sharp
normalized difference and secondunit208mod289; growing canonical residues
are consistent. Primitive tags prevent consecutive small numerator models:
B_(n+h)+3^hB_n≥E_n. Bad scales below any prescribed subexponential threshold
have densityzero. Synthetic sharpness and cofinal-small models retain a
prescribed finite actual jet and the normalized difference congruence, while
replacing the initialized BBP row formula. No inference from an
omitted word to smallB_n is justified; the actual signed complement and future
kicks also remain. Parent full-read/reconstruction and unchanged replay
exit0/empty stderr/identical, full hashes/counts/limits in owner. No actual
πdigitcensus, newsource, assumed Diophantine exponent or Lean change; V/M4open.
Earlier reviewI1's second-digit suggestion is addressed in this separate
cycle, with its independent review now complete. Fresh08:44:19Z73%,23additionalpointsused2unused,
original27used33unused, sameaccount/reset/credits; guard72/ceiling71.


### 2026-11-29 — Precision and necessary anchor height

[Owner](m4-shared-residuals.md#the-required-shadow-precision-excludes-sublinear-anchors).
Parent bounded calibration passed separate review and focused recheck. The exact tail gives a
rational approximation at denominatorqE16^i. The assessed finite irrationality
bound therefore excludes o(L) successful anchors when logE=o(L); μ=8 gives
liminf i/L≥1/7. The actual terminal odd denominator asymptotic retains a
normalized bound liminf(log d)/L≥48/7 after subtracting k/E. No theorem about arbitrary
visits, auxiliary prefix clocks, model coverage or actual signed supply.
Primary1912.06345v2 page1 visually read for definition/statedbound only, not
full-proof audited or Leanported. Noactualπdigitfixture, newLean change or
V/M4acceptance. This tests an early-head shortcut without weakening the goal.


### 2026-11-29 — Second-block resource guard

Fresh nonstale schema1/exit0 meter09:02:18.843587Z72%, sameaccountcee2e59cde1858c5/
prolite/reset2026-12-05T21:34:44Z, credits31793.4978140000 unchanged. Additional25
baseline96% at2026-11-28T23:45:37.194261Z:24used1unused atguard. Original60
baseline100% at2026-11-28T21:35:38.146768Z:28used32unused. Stop NEWresearch;
reserve throughceiling71% covers requiredlastcalibrationreview/finalization.
The precision calibration was already written; its independent review remains
required before acceptance. The retrospective passed its separate review and
focused correction; closeout factual accounting added only after thisreading.
No reset/purchase/credits, no V/M4acceptance, no actualπdigitcensus. This is a
resource stop, not a mathematical acceptance or an external blocker. Preserve
all unused authorization and the exact open modelcoverage/signedplacement
questions for continuation. No furtherresearch begins inthisblock.


Closeout completion09:05UTC: last anchor-height calibration passed separate
review/focusedsummaryfix; retrospective passed separate review/focusedD1/I1
corrections. No acceptance-blocking review remains. Postcommitnecessityreview
retains the exact sourcehypotheses/consumerlimits/evidence; no cleanup patch
required. Gitdiff verified noLean/pinchangesafter29cf6fc. Latest09:05:14Z72%,
additional24used1unused, original28used32unused, creditsunchanged. Resourceguard,
not theorem completion, ended research. Finaldocs/newfile/indexscopechecks and
pushverification follow. M4/V remainincomplete; no newresearchafter09:02guard.


### 2026-11-29 — M4-P1 process experiment configured

At the user's request, the [workflow](proof-workflow.md#m4-process-experiment-m4-p1)
now defines a provisional three-cycle trial of the retrospective improvements:
explicit missing implication/downstream use, early tests chosen by estimated
usefulness and total cost, reassessment
before more auxiliary layers, and a compact outcome/decision receipt here.
The closed second block is descriptive baseline context, not a matched control.
AGENTS/current prompt/handoff point to the protocol so fresh sessions inherit it.
No prospective cycle or mathematical research has started; the prior resource
guard and all theorem/trust/budget/persistence requirements remain. Evaluate
useful decisions or discharged obligations alongside reporting burden, then
retain, revise, drop or mark inconclusive without claiming causal efficiency.
The user's clarification is explicit: a costlier test is preferred when its
substantially greater expected usefulness warrants the expense within the
budget. Record uncertainty and the selection rationale; cheapness alone is
not a goal. No prospective benefit or measured gain is claimed at setup.


### 2026-12-22 — M4-P1 cycle 1

- **Question and use:** Test the first unsupported implication of Obligation 1 (exponential-conductor model coverage at $L_n=3^n$, $q_n=3L_n$, $E_n=17^{\nu_n}\ge 16^{L_n}$): does full across-scale 17-adic coherence ($k_{\nu_n}\equiv K^*\bmod E_n$ for a single $K^*\in\mathbb{Z}_{17}^\times$, plus any prescribed finite jet of $K_\infty$ and the sharp difference congruence) force mixed-model coverage of every fixed open interval $(u,v)$? Downstream consumer: [Coherent initialized 17-primary residues](m4-shared-residuals.md#coherent-initialized-17-primary-residues-and-separation-of-small-primitive-numerators); Obligation 2 (actual cofinal signed complementary placement with all other primes, forward kicks, margins, and recurrence index $n+1$) remains open regardless.
- **Test choice and expected value:** Compare (A) computing higher finite jets of $K_\infty$ (cheap, negligible gain: fixed jets already fail single-scale countermodels) against (B) a two-part structural test: (B1) whether across-scale coherence + $3\nmid a_n$ rules out all fixed rational/periodic shadows $r/s\in\mathbb{Q}$ on density-one scales, and (B2) whether a single coherent unit $K^*\in\mathbb{Z}_{17}^\times$ with primitive $a_n$ can nonetheless avoid a fixed open interval $I\subset[0,1)$ on every scale $n\ge n_0$ via $\times 16$-invariant Cantor sets. Expected usefulness of (B) is high with moderate paper/exact-Python cost: either a rigorous all-scales coherent countermodel decisively closes the coherence-only covering route, or a structural obstruction reveals a new exponential-scale covering mechanism.
- **Decision and bound:** Run (B1) and (B2) in one bounded analytical + exact-arithmetic cycle (no new Lean formalization unless a covering mechanism survives; signed-complement and anchor-rarity screens are inapplicable to this Obligation-1-only model test and remain open in Obligation 2). Positive (coherence forces covering / blocks Cantor avoidance) motivates formalizing the obstruction; negative (B1 rules out rational shadows while B2 builds an all-scales coherent avoiding unit) suspends coherence-only exponential covering and redirects Cycle 2 to non-coherence structure or an orthogonal route; inconclusive (e.g. heuristic Cantor hit without rigorous proof) narrows to the exact missing analytic inequality.
- **Outcome and evidence:** [Owner](m4-shared-residuals.md#across-scale-17-adic-coherence-rational-shadows-rational-units-and-all-scales-equidistribution-failure); [review record](agy-reports/m4-continuation-review.md#m4-p1-cycle-1-review--2026-12-22). Paper proofs + frozen checker `/tmp/pi-m4-p1-cycle1-20261222/` (exit 0; independent review caught D1–D4, all repaired and passed focused follow-up recheck with 0 defects): (1) Across-scale 17-adic coherence + $3\nmid a_n$ excludes every fixed rational shadow $r/s$ (including $1/5,1/3,1/15$) and moving rational shadows with $v_3(s_n)\le n$, $\log s'_n=o(L_n)$ on density-one scales (and consecutive scales at fixed $\eta>0$, $\delta_n\le\eta/16^{L_n}$ up to $s'_n\le 16^{\beta L_n}$, $\beta<1/4$; $v_3(s_n)\ge n+2$ remains explicitly outside); (2) Every rational 17-adic unit $K^*\in\mathbb{Q}\cap\mathbb{Z}_{17}^\times$ gives uniform equidistribution at exponential conductors $E_n\ge 16^{L_n}$ (rationality of $K_\infty$ is unknown); (3) **Decisive negative result:** Block 2's sharpness unit $c_{n+1}=3c_n+E_n$ (matching any finite actual jet and artificial sharp differences) concentrates $\ge\frac{2}{3}L_n-1$ shifts in $(0,1/(7q_n))$ on **every** large scale $n$ (and $(1-3^{-d})L_n-1$ on density $1/d$), refuting exponential-sum/equidistribution covering along any subsequence from coherence alone; (4) Strict interval omission is exhibited coherently from $k_3=786$ through $n=1..4$ ($L=3..81$), while an all-scales Cantor-grid proof for $R=17^\Delta$ cannot use size+coprimality alone ($R=16^s-1$ first-period $L^1$ sum grows linearly in $m$). Obligation 1 (beyond coherence) and Obligation 2 (actual signed complementary placement) remain open; no Lean changes, no $\pi$ word hit.
- **Decision and cost context:** **Suspend** coherence-only exponential equidistribution; do not build a 17-power Cantor Fourier proof merely to strengthen the countermodel. Next Cycle 2 discriminating test: prioritize testing whether the actual BBP row formula forces a non-coherence algebraic/rational or 17-adic Diophantine constraint on $K_\infty$ (beyond $K_{\nu+1}-K_\nu\equiv -2\cdot 17^\nu$)—or, if that fails, pivot to a genuinely non-shadow route (note per review Q1: subexponential-range signed placement already faces the $16^{-L}$ measure barrier and $i\ge L/7$, $\log d\ge\frac{48}{7}L$ obstruction without a new mechanism). Expected learning matched/exceeded estimate at modest single-session paper/Python cost; compact receipt kept concise (reporting burden low). Wall-clock timestamps and Codex usage meter not measured in this Antigravity session.


### 2026-12-22 — M4-P1 cycle 2

- **Question and use:** Following Cycle 1's suspension of coherence-only exponential equidistribution and its [rational 17-adic unit equidistribution](m4-shared-residuals.md#rational-17-adic-units-equidistribute-uniformly-at-exponential-conductors) result ($K^*\in\mathbb{Q}\cap\mathbb{Z}_{17}^\times$ equidistributes uniformly at $E_n\ge 16^{L_n}$), ask: what is the **exact 17-adic identity** of the actual initialized limit $K_\infty=\lim_{\nu\to\infty} 17^\nu S_{(17^\nu-1)/8}\in\mathbb{Z}_{17}^\times$ from the BBP row formula, and does it satisfy a non-coherence algebraic, rational, or 17-adic Diophantine constraint capable of restoring exponential-conductor covering (Obligation 1)? Obligation 2 (actual cofinal signed complementary placement with all other primes, forward kicks, strict margins, and recurrence index $n+1$) remains open regardless.
- **Test choice and expected value:** Compare (A) brute-force computation of $k_4,k_5$ from raw BBP prefixes (expensive, gives no structural law) against (B) deriving an exact 17-adic limit formula for $K_\infty$ via shell decomposition $d=17^{\nu-m}u$ and $16=-(1-17)$, verifying against actual $k_1,k_2,k_3,k_4$, simplifying the resulting 17-adic harmonic/digamma sums, and testing high-precision 17-adic digits of $K_\infty$ for rationality, closed-form $\log_{17}$/algebraic identities, and 17-adic Diophantine structure. Expected usefulness of (B) is high at moderate analytical/Python cost: proving $K_\infty\in\mathbb{Q}$ would discharge Obligation 1 via Cycle 1's rational-unit result, whereas identifying a non-rational 17-adic structure reveals whether $p$-adic Diophantine bounds apply or whether M4 should pivot away from the 17-primary shadow route in Cycle 3.
- **Decision and bound:** Bound to one analytical + exact-arithmetic cycle (no Lean formalization unless a surviving covering mechanism emerges; signed-complement and anchor-rarity screens remain inapplicable to this Obligation-1-only $K_\infty$ identification test, though we check fixed-lift first-pole rarity on Obligation 2). Positive ($K_\infty\in\mathbb{Q}$ or a proved non-coherence Diophantine/covering constraint) advances Obligation 1; negative (exact 17-adic series shows no rational/algebraic collapse and yields no covering mechanism past Cycle 1's [all-scales equidistribution failure](m4-shared-residuals.md#all-scales-failure-of-equidistribution-under-full-coherence), combined with fixed-lift first-pole rarity) suspends the 17-primary first-pole exponential-shadow route and pivots Cycle 3 to a genuinely orthogonal attack on V; inconclusive (finite LLL rules out small-height rationals without proving $K_\infty\notin\mathbb{Q}$, while Obligation 2 still blocks the first-pole route) still warrants suspending the first-pole route while retaining $K_\infty\notin\mathbb{Q}$ as open.
- **Outcome and evidence:** [Owner](m4-shared-residuals.md#exact-17-adic-identity-for-k_infty-and-fixed-lift-rarity-on-first-pole-anchors); [review record](agy-reports/m4-continuation-review.md#m4-p1-cycle-2-review--2026-12-22). Paper proofs + frozen checker `/tmp/pi-m4-p1-cycle2-20261222/` (exit 0; independent review passed with **0 defects**; I1–I5 implemented): (1) Derived and proved the exact 17-adic series $K_\infty=4+\sum_{r\in\{1,4,5,6\}}c_r(1-17)^{(r-1)/8}\sum_{m\ge 1}17^m A_r(m)$ with $K_\nu-K_\infty\equiv 2\cdot 17^\nu\pmod{17^{\nu+1}}$ for all $\nu\ge 1$, exact rational telescoping to $17^M\sum_{j=0}^{(17^M-1)/8-1}(-1)^j/(8j+r)$, and exact Morita 17-adic digamma/Lambert-polygamma representation explaining all symmetries ($H_{(17-a)\bmod 16}(\infty)=-H_a(\infty)$, $A_4(\infty)=A_5(\infty)$, $A_1$ even in $17^m$, $A_5-A_5(\infty)$ odd in $17^m$); (2) $O(M^3)$ recurrence computes $K_\infty\bmod 17^{40}$ (matching raw BBP through $\nu=4$); 2D LLL rigorously rules out rationals with $\max(|p|,|q|)\le 10^{24}$, and degree 2–6 / $\log_{17}$ LLL screens hit Minkowski bounds (no small-height rational/algebraic collapse; irrationality of $K_\infty$ remains open); (3) **Fixed-lift Obligation 2 barrier:** Even given a free exponential-conductor covering theorem, fixed-lift complementary placement on the first-pole family $i_n=(E_n-1)/8$ has exact changed-period measure $1/(3\cdot 16^{3^n})$ (summable; Borel–Cantelli gives finitely many hits for almost every $\alpha$). Neither Obligation 1 nor Obligation 2 is discharged; no Lean change, no $\pi$-word hit.
- **Decision and cost context:** **Suspend** the entire 17-primary first-pole exponential-shadow route (both $K_\infty$-covering and first-pole fixed-lift placement face independent structural barriers). For **M4-P1 Cycle 3** (final cycle of the 3-cycle pilot), **pivot** away from the 3-and-17 primitive-shadow framework altogether to test a genuinely non-shadow / global dynamical or Diophantine mechanism directly targeting proper $\times 16$-invariant compact limit sets of `bbpRecurrence`. Expected learning exceeded estimate at low single-session paper/Python cost; compact receipt maintained (~10 lines). Wall-clock timestamps and Codex usage meter not measured in this Antigravity session.


### 2026-12-22 — M4-P1 cycle 3

- **Question and use:** Assume `¬ PiHexadecimalDisjunctivity`, so $F = \overline{\{\{16^n\pi\}\}} \subsetneq [0,1]$ lies in a missing-word subshift $X_w$ for some non-empty hex word $w$. First unsupported implication: irrationality of $\pi$ rules out finite $F$, but does not exclude infinite proper $F \subset X_w$. Ask whether *any* genuinely non-shadow mechanism—outside the audited shadow, carry/natural-boundary, 2-adic reflection, Padé/Hankel, CRT-phase, Catalan, and AGM/arctangent lines—provides a mathematical lever separating $\pi$ (or `bbpRecurrence`) from irrational numbers inside $X_w$ beyond $\mu(\pi) \le 7.1032$. Downstream consumer: direct contradiction to `¬ PiHexadecimalDisjunctivity` via checked `piHexadecimalDisjunctivity_iff_orbitClosure` (bypassing `B4`), or a non-shadow route to `V`.
- **Test choice and expected value:** Compare (A) a narrow single-paper deep dive against (B) a wide three-front non-shadow audit + creative computational/analytical probe: (1) Diophantine, transcendence-measure, complexity, and BBP-denominator sharpness on $X_w$; (2) multi-base Furstenberg–Shmerkin–Wu dimension intersection, nonlinear pushforwards, and non-binary algebraic-integer BBP formulas (including Zudilin 2024 norm-5 and Eisenstein norm-13); (3) direct non-autonomous BBP dynamics, altered-seed countermodels preserving exact $A(n)$, and the Stoneham vs. $\pi$ timescale-collision comparison. Expected usefulness of (B) is high at moderate analytical/literature/Python cost: either a surviving non-shadow mechanism emerges or a sharp global obstruction boundary isolates the exact remaining frontier before the post-Cycle-3 gate.
- **Decision and bound:** Bound to one analytical + wide literature + exact-Python cycle with zero Lean changes unless a surviving non-shadow mechanism emerges (shadow-specific signed-complement and anchor-rarity screens are inapplicable to this non-shadow audit). Positive surfaces a concrete non-shadow lemma surviving $\mu=2$ Cantor sets and exact-forcing avoiding models; negative confirms explicit obstructions across all three fronts; inconclusive isolates a specific external theorem needing targeted follow-up.
- **Outcome and evidence:** [Owner](m4-non-shadow-obstructions.md); [review record](agy-reports/m4-continuation-review.md#m4-p1-cycle-3-review--2026-12-22). Paper proofs, cited external theorems, and frozen checker `/tmp/pi-m4-p1-cycle3-20261222/` (`checker.py` SHA-256 `354a46fa...`, `receipt.txt` SHA-256 `898c3b88...`, exit 0):
  1. **Front 1 (Diophantine/complexity):** For every non-empty $w$, the safe OSC Cantor subset $K_w \subset X_w$ ($\dim_H \ge \log_{16}(13) \approx 0.9251$, $\{16^n\zeta\} \in [1/15, 14/15]$) has $\mu_w$-a.e. $x \in 3+K_w$ strongly extremal ($w_d(x)=d$ via Veronese pushforwards, $\mu(x)=2$, Kleinbock–Lindenstrauss–Weiss 2004; Weiss 2001), full-dimension $\mathrm{Bad} \cap K_w$ (BFKRW 2012), explicit 2-digit Thue–Morse $\xi_{\mathrm{TM}}$ with $\mu=2$ (Bugeaud 2011), and Sturmian $\mu_{\min} = \frac{5}{3} + \frac{4\sqrt{10}}{15} \approx 2.50994 \ll 7.1032$ (Bugeaud–Kim 2019). Proved exact odd-lcm growth $\log L_n \sim 6n$ ($\log L_{1000}/1000 = 6.00805$); combining with the reviewed reduced odd denominator asymptotic $\log D_{n+1} = 6n + o(n)$ ([m4-prime-compression.md](m4-prime-compression.md)) and exact $2$-adic valuation $v_2(16^n S_n) = v_2(n+1)$ ([m4-two-adic-reflection.md](m4-two-adic-reflection.md)) gives $\log Q_n = (\log 16 + 6)n + o(n)$, strictly sub-Dirichlet BBP partial-sum exponent $\frac{\log 16}{\log 16 + 6} \approx 0.31605 \ll 1$, and polylogarithmic proximity $R(n) \asymp (\log D_{n+1})^{-2}$.
  2. **Front 2 (Multi-base & non-binary BBP):** $\dim_H(X_w) \ge \log_{16}(15) \approx 0.97672$ ($1-\dim_H \le 0.02328$; $\le 0.00142$ for $m=2$) vs. $\log_3(2) \approx 0.63093$ ($27\times$ too big). By Host (1995) / Hochman–Shmerkin (2015) and Mosquera–Shmerkin (2018) / Baker–Banaji (2025) / Algom–Rodriguez Hertz–Wang (2024), $\mu_w$-a.e. $x \in 3+K_w$ is normal in every non-binary base *and* has $x^2$ normal in every base including base 16. Derived and verified exact Gaussian norm-5 ($\lambda=1+2i$, Zudilin 2024) and Eisenstein norm-13 ($\lambda=1+2i\sqrt{3}$) BBP identities for $\pi$, showing real base-5 tails blow up for $n < k < 2n - O(\log n)$ ($1.979\times 10^5$ at $n=20$) while the 2D torus recurrence hits both 2D avoiding seed shifts and base independence.
  3. **Front 3 (Non-autonomous BBP dynamics):** Proved $0 < R(n) \le R(0) < 1/120 < 1/15$ and the **exact-forcing altered-seed countermodel** $y_0^{(\alpha)} = \{(\xi-\pi)/16\}$, $y_{n+1}^{(\alpha)} = \{16y_n^{(\alpha)} + A(n)\} = \{16^n\xi\} - R(n) \in (1/18, 14/15)$ with zero wrap-around for all $n \ge 0$ (and $[0.125, 0.200]$ for Thue–Morse $\xi_{\mathrm{TM}}$), refuting every purely dynamical, ergodic, transfer-operator, $G$-function, or carry-series argument that omits exact seed rationality $y_0 = 0$; simultaneously collapses any finite family of power-of-2 BBP formulas via matched seeds $\alpha_j = \{(\xi-\pi)/b_j\}$. Compared against Stoneham $\alpha_{2,3}$ (plateau/period $= 3$ vs. BBP $O(1)/\operatorname{ord}_{D_n}(16) \to 0$, with $\operatorname{ord}_{D_{15}}(16) \approx 1.8\times 10^9$).
  `V` remains open (0% of a proof); no Lean changes, no $\pi$ word hit.
- **Decision and cost context:** **Close/suspend** all three audited non-shadow paradigms as standalone routes (Diophantine/complexity alone, multi-base/nonlinear-pushforward/non-binary BBP alone, and seed-agnostic non-autonomous dynamics). The **sole remaining unbricked frontier** is *either* a BBP-recurrence mechanism combining exact seed rationality $y_n^{(0)} \in \mathbb{Q}$ with joint multi-prime interaction across $p \le 8n+5$ (overcoming the Stoneham timescale-collision barrier), *or* a non-BBP global period/functional identity distinguishing $\pi$ from $3 + K_w$. Expected learning matched/exceeded estimate at modest single-session paper/literature/Python cost; compact receipt kept concise. Wall-clock timestamps and Codex usage meter not measured in this Antigravity session.


### 2026-12-22 — M4-P1 three-cycle process evaluation

Evaluates the completed 3-cycle [M4-P1 trial](proof-workflow.md#m4-process-experiment-m4-p1) across [Cycle 1](#2026-12-22--m4-p1-cycle-1) (`4423888`), [Cycle 2](#2026-12-22--m4-p1-cycle-2) (`bbd3451`), and [Cycle 3](#2026-12-22--m4-p1-cycle-3), with [review records](agy-reports/m4-continuation-review.md) and historical context from the [second-block retrospective](retrospectives/retrospective-2026-11-29-m4-sol-block-2.md):

1. **Did the chosen separating test precede downstream work relying on its result?** Yes in all three cycles. Zero speculative Lean modules were built; each cycle tested its first unsupported implication analytically and computationally before any downstream formalization.
2. **Were expected usefulness and total cost both assessed?** Yes in all three cycles. Higher-value structural tests (all-scales coherence sharpness in Cycle 1, exact 17-adic $K_\infty$ shell/Morita derivation in Cycle 2, and a three-front non-shadow + altered-seed audit in Cycle 3) were explicitly chosen over cheaper but low-gain alternatives (higher finite jets, brute-force $k_4/k_5$, narrow single-paper read).
3. **Did results change/justify decisions or discharge real obligations?** Yes for route-pruning and frontier localization: Cycle 1 suspended coherence-only exponential equidistribution; Cycle 2 suspended the entire 17-primary first-pole exponential-shadow line (proving exact Morita 17-adic structure for $K_\infty$ plus fixed-lift Borel–Cantelli rarity); Cycle 3 closed three non-shadow paradigms and proved the exact-forcing altered-seed countermodel plus $\log L_n \sim 6n$ / Stoneham timescale barrier. **No obligation of `V` was discharged** (`V` remains open at 0%).
4. **Did remaining premises stay correct, and how was reporting burden?** Yes: every cycle preserved exact open premises (`V`, Obligation 2, irrationality of $K_\infty$, external-citation scope) and underwent independent read-only adversarial verification (Cycle 1 caught D1–D4, repaired and rechecked; Cycle 2 passed with 0 defects; Cycle 3 caught D1–D5, repaired and rechecked). Compact 6–12 line receipts noticeably reduced log bulk compared to Block 2 narrative entries while keeping owning proofs modular.
5. **Unmeasured comparisons:** Wall-clock timings, Codex usage meter, and matched-control efficiency comparisons with Block 2 were **not measured**; no causal speed or quota-saving claim is made.
6. **Verdict:** **Retain provisionally** for any subsequent M4 exploratory cycles (the compact pre-test / post-outcome receipt format proved clear, low-overhead, and effective at preventing wasted formalization without weakening review gates). Standard persistence, trust, and independent-review rules continue unchanged; no automatic extension of the trial, new spend, or research authorization is granted.


### 2026-12-23 — M4-P1 cycle 4

- **Question and use:** Following Cycle 3's isolation of the sole remaining unbricked frontier, test two previously unexamined rational-orbit mechanisms: (4A) whether the BBP denominator-to-base ratio $\rho_{\mathrm{BBP}} = \lambda/\log b$ creates a usable $2$-adic sparse-set obstruction on $P_n \equiv L_n \widetilde{M}_n + u_n \pmod{16^L}$ for sub-critical BBP constants (like $\log(16/15)$, $\rho = 0.3607 < 1$) or for $\pi$; and (4B) whether *any* rational approximation sequence $p_n/q_n \to \pi$ (BBP, Bellard, Chudnovsky, Zeilberger–Zudilin, continued fractions) can exclude $\pi \in 3 + X_w$ via denominator-only Cantor-proximity / Chow–Varjú–Yu bounds, plus a broad dark-horse scan of remaining mathematical fields. Downstream consumer: `V` / `PiHexadecimalDisjunctivity` and prioritized post-Cycle-4 research roadmap.
- **Test choice and expected value:** Run exact-arithmetic Python probes + paper proofs on (4A) and (4B) together before committing to a multi-cycle Priority-1 direction: high expected learning at low cost, cleanly settling both $2$-adic sparse-set congruences and universal rational-proximity limits while surfacing prioritized Cycle 5+ directions.
- **Decision and bound:** Single bounded analytical + exact-Python cycle (zero Lean changes; shadow-specific signed-complement and anchor-rarity screens inapplicable). Positive yields a surviving $2$-adic or rational-proximity lever on $\log(16/15)$ or $\pi$; negative closes both mechanisms and transitions immediately to Priority 1 (multi-prime BBP / Stoneham-to-dense interpolation) in Cycle 5.
- **Outcome and evidence:** [Owner](m4-non-shadow-obstructions.md#6-cycle-4-bbp-denominator-to-base-phase-transition-universal-rational-approximation-no-go-theorem-and-dark-horse-audit); [review record](agy-reports/m4-continuation-review.md#m4-p1-cycle-4-review--2026-12-23). Frozen checker `/tmp/pi-m4-p1-cycle4-20261222/` (`checker.py` SHA-256 `09945dd1...`, `receipt.txt` SHA-256 `7abea41c...`, exit 0):
  1. **BBP phase transition $\rho_{\mathrm{BBP}} = \lambda/\log|b|$:** Classic $\pi$ BBP ($\rho = 6/\log 16 \approx 2.164 > 1$, exact reduced $\log D_{n+1} = 6n+o(n)$) is super-critical, saturating $\mathbb{Z}/16^L\mathbb{Z}$ at least $\lfloor D_{n+1}/16^n\rfloor \sim e^{3.227n}$ times even for one fixed suffix $\widetilde{M}$; Bellard ($\rho_{\mathrm{lcm}} = 1/\log 2 \approx 1.443$) and $\log 2$ ($\rho \approx 1.443$) also have $\rho_{\mathrm{lcm}} > 1$. Sub-critical $\log(16/15)$ ($\rho = 0.3607 < 1$) forces $P_n \bmod 16^L$ into an exponentially sparse set whenever $|\mathcal{D}| \le 5$ (0 hits out of $2^n$ for $N_0=0, L=n$ at $n=10,14,18$), yet an explicit rational-seed avoiding countermodel ($y_0 = 0$, $D_n \mid L_n$, $|c_n| < 16/L_{n-1} \to 0$, $\xi_{12} \in K_{16,\{1,2\}}$) hits the sparse set for all $n$.
  2. **Expected-count rational-approximation Cantor-proximity no-go theorem:** Because $\mu(\pi) \le 7.103205 \ll \tau_{\mathrm{crit}}(K_{16}^{\neq d_w}) = \frac{\log 16}{\log(16/15)} \approx 42.9602$ ($\approx 705.6$–$750.1$ for $m=2$), *every* rational sequence $p_n/q_n \to \pi$ leaves Lebesgue-measure expected count $\ge q_n^{0.83465} \to \infty$ in $(K_{16}^{\neq d_w})^{(M_n)}$ (0 empty odd denominators $q \in [101, 249]$ even at $\tau = 7.1$; exact probability-normalized single-digit discrete $\ell^1$ sum $= 2$).
  3. **Dark-horse audit:** Word-repetition bounds, $p$-adic periods ($B_{\mathrm{cris}}$), rank-2 $\langle\times 16, \times 3\rangle$ dynamics, circle-method averaging, and Kolmogorov/finite-state dimension all fail to separate $\pi$ from $3+K_w$. `V` remains open (0%); no Lean changes.
- **Decision and cost context:** Close $2$-adic sparse-set and measure/expected-count rational-proximity routes. **Immediately launch Cycle 5 on Priority 1** (multi-prime BBP prime-compression shell coupling + bounded diagnostic on 2-prime/sparse-prime Stoneham Hot-Spot extensions, fanning out parallel subagents). Expected learning matched estimate at low cost; wall-clock timings and usage meter not measured.


### 2026-12-23 — M4-P1 cycle 5

- **Question and use:** Execute **Priority 1** of [§6.3](m4-non-shadow-obstructions.md#63-dark-horse-non-bbp-domain-audit--prioritized-directions-for-cycles-5) across three parallel tracks: (1A) does decomposing $y_{n+1} = \sum_{p \le 8n+5} f_p(n) \pmod 1$ by prime-compression quotient shells $h = \lfloor n/p \rfloor$ expose usable multi-prime structure on $\pi$; (1B) does the backward branch $R_m$ satisfy any odd-prime zero identity analogous to $B(-1)=0$; and (1C) can Bailey–Crandall's 1-prime Stoneham normality proof be extended to multi-prime/smooth-prime BBP series, and where exactly does the cliff to dense-prime $\pi$ occur? Downstream consumer: `V` / `PiHexadecimalDisjunctivity` and transfer gate to Priority 2.
- **Test choice and expected value:** Fan out 3 parallel research/computational subagents (Track 1A/1B modular shell engine up to $N=1500$, Track 1C multi-prime Stoneham/smooth-BBP proof & simulation up to $N=100{,}000$, plus a Priority 1/2 literature scout). High expected value: tests the sole unbricked BBP multi-prime frontier while scouting Priority 2 in parallel.
- **Decision and bound:** Single bounded parallel cycle (zero Lean changes; shadow-specific screens inapplicable, transfer gate strictly enforced on 1C). Positive transfers a multi-prime mechanism to dense-prime $\pi$; negative/partial retains any standalone multi-prime theorem while advancing immediately to Priority 2 ($G$-function/period vs. $2$-Mahler separation) in Cycle 6.
- **Outcome and evidence:** [Owner](m4-multiprime-bbp-dynamics.md); [review record](agy-reports/m4-continuation-review.md#m4-p1-cycle-5-review--2026-12-23). Frozen checker `/tmp/pi-m4-p1-cycle5-20261223/` (`checker.py` SHA-256 `c8863d21...`, `receipt.txt` SHA-256 `671c7315...`, exit 0):
  1. **Track 1A (Exact shell coupling & backward obstruction):** Proved the **exact Fermat-collapse recurrence** for the $1 \bmod 4$ top-octave shell $S_{>4n+3}(n) \equiv 16^n \alpha_{\mathrm{top}} - R_{\mathrm{top}}(n) \pmod 1$ (zero $O(1)$ boundary jumps via $2^{p-1} \equiv 1 \pmod p$, `max_err = 8.88e-16` for $n=0..400$), splitting $\pi = \alpha_{\mathrm{top}} + (\pi - \alpha_{\mathrm{top}})$ into two equally open orbits; proved a decisive **backward-control obstruction** on $X_m = -16^{-m} R_m$ where `h0_bwd` looks uniform (`|W_1|=0.0151`) yet is 100% anti-phase-locked with its complement (`|C(-1,-1)|=1.000000`), refuting single-shell uniformity routes; identified exact quadratic Gauss-sum QR bias $\frac{(m/p)\sqrt{p}-1}{p-1}$ (with Legendre sign flip at $m=2$) in additive top-octave sums.
  2. **Track 1B (Odd-prime backward check):** Refuted odd-prime analogues of $v_2(R_m) = 4m + v_2(m)$ across $p \in \{3, 5, 7, 11, 13, 17\}$ (pole-dominated; sole positive hit in $m=1..30$ is pre-pole $v_{17}(R_3)=1$).
  3. **Track 1C (Elementary multi-prime BBP normality & exact cliff):** Proved **Theorem A** (elementary multi-prime LTE + CRT + ultrametric non-cancellation + Weyl differencing bound $\ll_{b,S,\delta,\sigma} L M^{-\sigma}$ for all $L \ge M^\delta$, verified 8/8 cases) and **Theorem B** (unconditional $b$-normality for all finite Stoneham sums $\sum_{r=1}^s \alpha_{b, c_r}$ with **pairwise multiplicatively independent** $c_r \ge 2$ coprime to $b$—settling Bailey–Borwein 2012 §§4 & 6 for arbitrary $s \ge 2$ and pairwise coprime $c_r$; general multiplicatively dependent composite-$g$ classes remain open—and for all $S$-smooth BBP constants $\theta_{\mathrm{smooth}}(b; S) = \sum_{m \in \mathcal{S}(S)} m^{-1} b^{-m}$ via the Smallest-Prime Non-Cancellation Lemma). Mapped the 5-regime cliff to dense BBP ($\log 2, \pi$): triple obstruction of $L = O(1)$ plateau collapse, $\delta_{\mathrm{eff}} = O(1/N) \to 0$, and squarefree $e_p = 1$ primes killing $p$-adic LTE.
  `V` remains open (0% of a proof); no Lean changes.
- **Decision and cost context:** Priority 1C yielded a clean standalone multi-prime normality theorem (new to this project) but fails the dense-prime transfer gate to $\pi$ (triple squarefree/$L=O(1)$ cliff), while Tracks 1A/1B close single-shell isolation and odd-prime backward zeros. **Advance immediately to Priority 2** ($G$-function/period vs. $2$-Mahler separation — "$\pi$ is not $16$-automatic") in Cycle 6 (literature pre-loaded by scout). Parallel fan-out delivered high mathematical yield in a single cycle; wall-clock timings and usage meter not measured.


### 2026-12-23 — M4-P1 cycle 6

- **Question and use:** Execute **Priority 2** of [§6.3](m4-non-shadow-obstructions.md#63-dark-horse-non-bbp-domain-audit--prioritized-directions-for-cycles-5): test whether *any* analytic, $2$-adic ($z=16$), radial ($z \to 1^-$), hybrid differential/Mahler, or Hankel/Padé mechanism separates the BBP $G$-function value $H(1/16) = \pi$ from a $2$-Mahler / $16$-automatic generating function $D(1/16)$ (the strictly weaker milestone "$\pi$ is not $16$-automatic", which already survives $\mu(\pi) = 2$ via Thue–Morse). Downstream consumer: Frontier Door 2 and transition to Priority 3.
- **Test choice and expected value:** Fan out two parallel tracks (pre-loaded by Cycle 5's literature scout): (2A) exact $2$-adic evaluation at $z=16$, radial $z \to 1^-$ decoupling, countermodel tests, and hybrid transcendence audit; (2B) exact 600-digit hex/carry alignment, Hankel/Padé comparison vs. $2$-automatic benchmarks, and $\mathbb{F}_p$-certified low-order $2$-Mahler exclusion + $2$-kernel lower bound. High expected diagnostic yield at single-cycle cost.
- **Decision and bound:** Single bounded parallel cycle (zero Lean changes; shadow-specific screens inapplicable). Positive uncovers a value-level differential/Mahler separation mechanism surviving $2$-Mahler countermodels; negative closes Priority 2 and transitions directly to Priority 3 (rational-orbit non-autonomous rigidity) in Cycle 7.
- **Outcome and evidence:** [Owner](m4-mahler-separation.md); [review record](agy-reports/m4-continuation-review.md#m4-p1-cycle-6-review--2026-12-23). Frozen self-contained checker `/tmp/pi-m4-p1-cycle6-20261223/` (`checker.py` SHA-256 `e31765de...`, sibling `verify_track2a.py` SHA-256 `c2cd130a...`, `receipt.txt` SHA-256 `2d4521b3...`, exit 0):
  1. **New exact $2$-adic closed form & transcendence for $H(16)$ (Track 2A):** Proved $64\,H(16) = 13\log_2(5) + 3\log_2(3) - 32\arctan_2(2) + 60\bigl(\frac{\log_2(1+\sqrt{2})}{\sqrt{2}} + \frac{\arctan_2(\sqrt{2})}{\sqrt{2}}\bigr)$ mod $2^{100}$ (via exact rational-function primitive $\Phi'(u) = F'(u)$ in $\mathbb{Q}(\sqrt{2})(u)$), proved $H(16) \in \mathbb{Z}_2^\times$ is transcendental over $\mathbb{Q}$ via prime splitting in $\mathbb{Q}(\zeta_8)$, $N=4$ $\exp_2$-domain scaling, Brumer (1967), and the $p$-adic Analytic Subgroup Theorem on $\mathbb{G}_a \times \mathbb{G}_m^5$ (Fuchs–Pham 2015/2016), and identified $B(-1) = 0$ geometrically as $H_\infty(1/16) = 0$ on $|z|_2 > 1$ (mod $2^{120}$).
  2. **Complete closure of Priority 2 analytic/$2$-adic routes (Track 2A):** At $z = 16$, $-255 \in \mathbb{Z}_2^\times$ imposes zero link between $H(16)$ and $K(16)$ (refuted by altered-seed $K_{\mathrm{TM}}$ and zero-seed all-jets $2$-adic analytic $K_g$). As $z \to 1^-$, exact Gauss-digamma $H(1) \approx 3.386048$ and $(1-16z)E(z) = \pi - H(z)$ decouple $H(z)$ into $-z E(z)$, fully compatible with Bell–Coons / Poulet–Rivoal log-periodic $2$-Mahler models. Hybrid differential/Mahler engines stall at $\theta \circ \sigma_2 = 2\,\sigma_2 \circ \theta$ (with full differential hypertranscendence via Adamczewski–Dreyfus–Hardouin 2021, and even $H(1/16)$ alone fails $G$-function bounds: $\sigma(H) = e^6 \approx 403.43 = 25.21 \times 16$).
  3. **Finite-prefix Hankel/$2$-Mahler/$2$-kernel certificates (Track 2B):** Verified 0 carry discrepancies ($k_n = d_n$ for $n < 80$ exact `Fraction`, certified $n < 594$), generic random-like Hankel/Padé growth ($\log_{10}|H_{25}| = 30.12$ vs. $\text{TM}_{2+} = 3.51$, $v_2(H_m(\text{TM}_{\pm 1})) = m-1$), unconditional $\mathbb{F}_p$-rank exclusion over $\mathbb{Q}$ of homogeneous $2$-Mahler equations for $r = 1 \dots 10$ up to saturation $d \le \lfloor 600/(r+1) \rfloor - 1$, and $2$-kernel size $|\mathrm{ker}_2(b)| \ge 254$ on $\pi$'s $0$-indexed fractional binary expansion ($\ge 254$ LSB-first states, $\ge 8$ MSB-first states); pinpointed the exact saturation and $2^{r-1} \ge M$ shift-collapse barriers.
  `V` remains open (0% of a proof); no Lean changes.
- **Decision and cost context:** **Close Priority 2** as a standalone route (retaining the exact $H(16)$ closed form/transcendence as a standalone $2$-adic result). **Advance immediately to Priority 3** (Cycle 7: non-autonomous perturbed-shift rigidity restricted to rational orbits $y_n \in \mathbb{Q}$, testing polynomial-denominator strictly positive avoiding forcings $c_n \asymp 1/n^2$ and auditing non-autonomous circle-map literature). Expected learning matched estimate; wall-clock timings and usage meter not measured.


### 2026-12-23 — M4-P1 cycle 7

- **Question and use:** Execute **Priority 3** of [§6.3](m4-non-shadow-obstructions.md#63-dark-horse-non-bbp-domain-audit--prioritized-directions-for-cycles-5): test whether restricting non-autonomous perturbed-shift dynamics $y_{n+1} = \{16 y_n + c_n\}$ to **rational initialized orbits** ($y_0 = 0, y_n \in \mathbb{Q}$) with strictly positive, $K$-monotone, exact BBP-decay forcing $c_n = \frac{15}{64 n^2} + O(n^{-3})$ and **strictly odd polynomial denominators** forces visitation/equidistribution (or rules out $\mu(\theta) = 2$), and audit 1995–2026 dynamical rigidity literature to prioritize Wave-2 directions.
- **Test choice and expected value:** Fan out two parallel tracks: (3A) explicit countermodel construction & exact `Fraction` verification targeting the missing taxonomy corner (polynomial odd denominators + strict positivity + $K$-monotonicity + $\mu(\theta) = 2$); (3B) dedicated literature audit of non-autonomous expanding maps, limit shadowing, sequential/quenched transfer operators, and post-Priority-3 Wave-2 ideation. High expected payoff in one bounded cycle.
- **Decision and bound:** Single bounded parallel cycle (zero Lean changes). An affirmative countermodel closes Priority 3 and exposes the exact remaining global walls for Wave-2 Priority 1 (Cycle 8).
- **Outcome and evidence:** [Owner](m4-rational-orbit-rigidity.md); [review record](agy-reports/m4-continuation-review.md#m4-p1-cycle-7-review--2026-12-23). Frozen exact `Fraction` checker `/tmp/pi-m4-p1-cycle7-20261223/` (`checker.py` SHA-256 `416c6cea...`, `receipt.txt` SHA-256 `f69f49ec...`, exit 0):
  1. **Knockout cancelling-dipole countermodel theorem (Track 3A, Theorem 1.1):** Using positive odd-denominator dipoles $\frac{1}{16^r + 1}$ at $(m - r, m)$ added to $f_n = 16 t_n - t_{n+1}$ ($t_n = \frac{1}{(8n+1)(8n+5)}$), proved for every integer $K \ge 1$ an explicit forcing $c_n \in \mathbb{Q}_{>0}$ with $y_0 = 0$, strictly positive $K$-monotonicity $(-1)^j \Delta^j c_n > 0$ ($0 \le j \le K$), exact BBP decay $c_n = \frac{15}{64 n^2} + O(n^{-3})$, strictly odd polynomial denominators $\operatorname{den}(c_n) = O(n^{2K+8})$ and $\operatorname{den}(y_n) = O(n^{2K+6})$ ($O(n^6)/O(n^5)$ in jump-buffered Variant A), transcendental Thue–Morse sum $\theta \in 3 + K_{16,\{3,4\}}$ with exact $\mu(\theta) = 2$ (Bugeaud 2011), optional asymptotic $2$-adic agreement $v_2(c_n - f_n) \to \infty$ (Variant B, $\min_{n \ge 500} v_2(s_n) = 8$, exact boundary check at $n=4096$), and permanent strict interval avoidance $y_{n+1} \in [\frac{112}{585}, \frac{4}{15})$ ($>92.4\%$ of $[0,1)$ avoided). Verified across all 7 models (up to $N = 1500$) with exact divisibility and closed-form orbit assertions.
  2. **Priority 3 literature closure (Track 3B):** Confirmed zero published theorems derive density from $y_n \in \mathbb{Q}$ for dense forcing $c_n = P(n)/Q(n)$; documented exact failure modes of asymptotically autonomous chain recurrence (Mischaikow–Smith–Thieme 1995), limit shadowing (Eirola–Nevanlinna–Pilyugin 1997), Lebesgue-a.e. sequential/quenched transfer operators (Conze–Raugi 2007; Aimino–Nicol–Vaienti 2015; Haydn–Nicol–Török–Vaienti 2017), and rank-2 multiplicative rigidity.
  `V` remains open (0% of a proof); no Lean changes.
- **Decision and cost context:** **Close Priority 3** formally; the entire Priorities 1–3 frontier now collapses to three sharp global walls: (A) $K = \infty$ complete monotonicity + polynomial odd denominators, (B) global $\mathbb{Z}_2$-continuity/analyticity + polynomial odd denominators, and (C) actual rational forcing $c_n \in \mathbb{Q}(n)$ (Bailey–Crandall Hypothesis A). **Advance to Wave-2 Priority 1 (Cycle 8)** testing Walls A & B in parallel, followed by Wave-2 Priority 2 (global adelic/height probes on Wall C) and Wave-2 Priority 3 (standalone Lean 4 formalizations of Cycle 5 Theorems A & B and exact countermodels). Parallel fan-out delivered a sharp countermodel theorem and full Wave-2 plan in one cycle; wall-clock timings and usage meter not measured.


### 2026-12-23 — M4-P1 cycle 8

- **Question and use:** Execute **Wave-2 Priority 1** of [m4-rational-orbit-rigidity.md §3.2](m4-rational-orbit-rigidity.md#32-wave-2-prioritized-research-directions-cycles-8): test the exact two non-rational global walls left standing by Cycle 7—**Wall B** (global $\mathbb{Z}_2$-continuity/smoothness/analyticity + polynomial odd denominators) and **Wall A** ($K = \infty$ complete monotonicity / Hausdorff moments + polynomial odd denominators)—to determine whether either constitutes an independent obstruction or collapses onto **Wall C** ($c_n \in \mathbb{Q}(n)$, Bailey–Crandall Hypothesis A).
- **Test choice and expected value:** Fan out two parallel tracks (8A on Wall B, 8B on Wall A), each attacking from both directions (rigidity theorems vs. sharpness countermodels) with 100% exact `fractions.Fraction` verification. High expected structural yield in a single cycle.
- **Decision and bound:** Single bounded parallel cycle (zero Lean changes). Resolving Walls A & B advances the program directly to Wall C (Wave-2 Priority 2, Cycle 9) under the Wave-2 stop/pivot rule.
- **Outcome and evidence:** [Owner](m4-global-rigidity-collapse.md); [review record](agy-reports/m4-continuation-review.md#m4-p1-cycle-8-review--2026-12-23). Frozen self-contained exact `Fraction` checker `/tmp/pi-m4-p1-cycle8-20261223/` (`checker.py` SHA-256 `db8b65e2...`, sibling `verify_track8a.py` `1d529c82...`, sibling `verify_track8b.py` `834f5df5...`, `receipt.txt` `8457b3b5...`, exit 0):
  1. **Wall B completely resolved via sharp phase transition (Track 8A):**
     - *Countermodel side (Theorem 1.1 & Cor. 1.2):* Polynomial-mesh $3$-power Mahler interpolation yields for every $r \ge 0, K \ge 1$ global $C^r(\mathbb{Z}_2)$ exact $2$-adic isometries with $B(-1) = 0$, odd polynomial denominators dividing $65 \cdot 3^{\max(e_n, 2)} = O(n^{r+K+3})$ (down to $O(n^4)$ for $r=0, K=1$ and $O(n^5)$ for $r=1, K=1$), strict $K$-monotonicity, exact BBP decay, transcendental $\mu(\theta) = 2$, and permanent avoidance $y_{n+1} \in [\frac{112}{585}, \frac{4}{15})$—and $C^\infty(\mathbb{Z}_2)$ at barely super-polynomial $O(n^{\psi(n)+K+2})$.
     - *Rigidity side (Theorems 1.2, 1.3, 1.4):* Unrestricted odd polynomial denominators $\max(|p_n|, q_n) \le C_0(n+1)^D$ + $C^{12 D + 3}(\mathbb{Z}_2)$ (in particular $C^\infty(\mathbb{Z}_2)$ or local analyticity) force $c$ to be **piecewise rational** mod $2^{k_1}$ (collapsing directly onto Wall C via $z_m = y_{2^{k_1} m}$), and global Tate analyticity ($R = 1$) + subexponential height $h(c_n) = o(n)$ forces a **single global rational function** $c(z) \in \mathbb{Q}(z)$ (proving `m4-two-adic-models.md`'s $\Theta(n)$ height optimal).
  2. **Wall A collapsed 100% identically onto Wall C (Track 8B):**
     - *Rigidity side (Theorems 2.1, 2.2, 2.3):* 3-line Chebyshev–Hausdorff bound $U_m - L_m \le 4^{1-m} c_0$ gives finite-prefix rigidity for all $\rho < 2$; 10-line elementary Leibniz collapse proves $Q(n) c_n \in \mathbb{Z} \implies Q(n) c_n = P(n)$ (and $c_n = P(n)/Q(n)$ with zero complex analysis when $n_0 \le 1$ and $Q$ is nonvanishing on $\mathbb{Z}_{\ge 1}$); and Siegel's Lemma + centered-disk/half-plane Blaschke + Hilbert's Irreducibility Theorem proves *varying* $\operatorname{den}(c_n) \le A \rho^n$ ($\rho \le e^{0.005}$, optimized to $1.0201$, covering all polynomial and subexponential denominators) forces $c_n = P(n)/Q(n) \in \mathbb{Q}(n)$ for all $n \ge 1$.
     - *Sharpness countermodel (Theorem 2.4):* Allowing exponential odd denominators $O(n^4 \cdot 16^n)$ resurrects $2^{\aleph_0}$ strictly completely monotone avoiding countermodels via S-fraction canonical-moment Cantor steering.
  `V` remains open (0% of a proof); no Lean changes.
- **Decision and cost context:** **Close Walls A & B completely.** Every non-rational obstruction wall now collapses cleanly onto **Wall C** (actual rational forcing $c_n \in \mathbb{Q}(n)$ = Bailey–Crandall Hypothesis A). **Advance to Wave-2 Priority 2 (Cycle 9: Global Adelic / Height-Product-Formula & All-Primes Coherence probes on Wall C)**, followed by Wave-2 Priority 3 (standalone Lean 4 + Mathlib formalizations) under the Wave-2 stop/pivot rule if no Hypothesis-A bypass emerges. Parallel fan-out resolved both walls cleanly in one cycle; wall-clock timings and usage meter not measured.


### 2026-12-23 — M4-P1 cycle 9

- **Question and use:** Execute **Wave-2 Priority 2** of [m4-global-rigidity-collapse.md §3](m4-global-rigidity-collapse.md#3-synthesis--next-active-direction-wave-2-priority-2-cycle-9): test whether global adelic heights, the product formula, carry Mahler measures, all-primes Sylow / Euler-product exponential sums, or any remaining 2020–2026 algebraic/period/spectral method yields traction directly on **Wall C** (actual rational forcing $c_n = A(n)$), and if not, execute the Wave-2 stop/pivot rule to **Wave-2 Priority 3** (standalone Lean 4 + Mathlib formalizations).
- **Test choice and expected value:** Fan out two parallel tracks: (9A) exact `Fraction` cancellation census, global height, and decoupled all-primes Sylow decomposition comparing $A(n)$ against Wall-C avoiding models $4 C(n), F(n)$ and altered seeds; (9B) final 2020–2026 Wall-C literature/structural sweep + read-only Mathlib `v4.37.0-rc1` audit and file-by-file Lean 4 formalization blueprint. High decision value for the Wave-2 pivot.
- **Decision and bound:** Final Wall-C probe under the Wave-2 stop/pivot rule (zero Lean changes in this record cycle). Negative outcome cleanly triggers Wave-2 Priority 3.
- **Outcome and evidence:** [Owner](m4-adelic-wall-c.md); [review record](agy-reports/m4-continuation-review.md#m4-p1-cycle-9-review--2026-12-23). Frozen exact `Fraction` checker `/tmp/pi-m4-p1-cycle9-20261223/` (`checker.py` SHA-256 `96425385...`, `receipt.txt` SHA-256 `ebfce3ce...`, exit 0):
  1. **Two new unconditional Wall-C arithmetic theorems (Track 9A):**
     - *Theorem 1.1:* On actual BBP $A(n)$, $p = 5$ **never** cancels (even partially) for any $n \ge 0$: $v_5(v_{n+1}) = e(n) = \max\{e \ge 1 : 5^e \le 8n+5\}$ with exact leading residue $5^{e(n)} S_n \equiv \pm 1 \pmod 5$ (verified $n = 0 \dots 2000$).
     - *Theorem 1.2:* Both avoiding Wall-C models $4 C(n)$ (in $(0, 1/40)$, avoiding $>97.5\%$) and $F(n)$ (non-telescoping completely monotone, in $(\frac{31}{350}, \frac{11}{21})$) satisfy $\log v_{n+1} = 8n + o(n)$—strictly exceeding $\pi$'s $6n + o(n)$ (verified on $15{,}108$ prime-compression congruences).
  2. **Three-way adelic / Sylow non-separation & Wall-C closure (Tracks 9A & 9B):** Confirmed that exponential Weil height, product-formula Liouville repulsion, Diophantine quality ($\approx 0.316 \ll 1$), carry Mahler measure ($\frac{1}{n}\log M(P_n) \to 0$), the forcing and zero-initialized rational Sylow towers (shared identically by irrational avoiding shifts $\alpha$, up to the additive twist $16^{n+1}\alpha$), Rayleigh-independent pairwise small-prime correlations ($4 C$ RMS $= 0.0237$ vs. $A$ RMS $= 0.0225$ at $N=2000$), and smooth/rough shells (100% anti-phase-locked on $4 C$; locked onto a $3$-cycle on $F$) cannot separate $\pi$ from avoiding orbits; 2020–2026 literature sweep confirms zero Hypothesis-A bypasses via Picard–Fuchs, Padé–Hermite/holonomy, or transfer operators on Dirac $\delta_0$.
  3. **Verified Wave-2 Priority 3 Lean 4 + Mathlib (`v4.37.0-rc1`) blueprint (Track 9B):** Confirmed `Nat.multiplicity_pow_sub_pow`, `span_fourier_closure_eq_top`, `Polynomial.Chebyshev.T`, and `fwdDiff` are already present in Mathlib `v4.37.0-rc1`, laying out Phase A (~550 LOC: `Moments/`, `BBP/AlteredSeedCountermodel.lean`, and `BBP/FiveAdicNonCancellation.lean`) and Phase B (~1,150–1,380 LOC, piloted via `Normality.lean`: flagship `Stoneham/` Cycle 5 Theorems A & B).
  `V` remains open (0% of a proof); no Lean changes in this cycle.
- **Decision and cost context:** **Close Wave-2 Priority 2 and trigger the Wave-2 stop/pivot rule to Wave-2 Priority 3 (Lean 4 + Mathlib formalization, Phase A followed by Phase B)**, strictly separated from `PiHexadecimalDisjunctivity`. Parallel fan-out delivered two new Wall-C theorems, final closure, and an implementation-ready Lean blueprint in one cycle; wall-clock timings and usage meter not measured.


### 2026-12-23 — Wave-2 Priority 3: Standalone Lean 4 + Mathlib formalizations (Phases A & B)

- **Question and use:** Execute **Wave-2 Priority 3** of [m4-adelic-wall-c.md §2.2](m4-adelic-wall-c.md#22-wave-2-pivot-triggered-ranked-lean-4--mathlib-v4370-rc1-formalization-blueprint): formally verify our standalone, publishable theorems from Cycles 3, 5, 8, and 9 in Lean 4 + Mathlib (`v4.37.0-rc1`) with zero external axioms, zero `sorry`, and strict separation from `PiDisjunctivity/Conjectures.lean` (`V` remains open at `0%`).
- **Outcome and evidence:** [Phase A review](agy-reports/m4-continuation-review.md#wave-2-priority-3-phase-a-lean-4-review--2026-12-23); [Phase B review](agy-reports/m4-continuation-review.md#wave-2-priority-3-phase-b-lean-4-review--2026-12-23).
  1. **Phase A (`656ddf3`, 4 modules, 2,045 LOC, 0 defects):** Formalized Cycle 8 Thm 2.1 (`PiDisjunctivity/Moments/HausdorffChebyshev.lean`), Cycle 8 Thm 2.2 (`PiDisjunctivity/Moments/HausdorffLeibnizCollapse.lean`), Cycle 3 Thm 4.2 + uncountable injective Cantor family (`PiDisjunctivity/BBP/AlteredSeedCountermodel.lean`), and Cycle 9 Thm 1.1 directly on `bbpPartialSumRat` (`PiDisjunctivity/BBP/FiveAdicNonCancellation.lean`), exported in `PiDisjunctivity.lean` and audited in `Test.lean` (`Wave2PhaseAAudit`, 11 axiom guards).
  2. **Phase B (7 modules in `PiDisjunctivity/Stoneham/`, 7,179 LOC, 0 defects):** Formalized **Cycle 5 Theorems A & B** end-to-end against Mathlib `v4.37.0-rc1` and `PiDisjunctivity.IsDisjunctive`:
     - `Normality.lean` (896 LOC): `eCircle`, `IsEquidistributedModOne`, `IsNormalInBase`, Weyl's equidistribution criterion via `span_fourier_closure_eq_top`, exact digit-block frequency equivalence (`isNormalInBase_iff_digitBlockFreq`), and `isDisjunctive_of_isNormalInBase`.
     - `DivisorBound.lean` (299 LOC): divisor-function $m^\varepsilon$ bound and $k$-tuple product-factorization bound (`sum_prodTupleCount_bound`).
     - `WeylDifferencing.lean` (1,376 LOC): iterated Weyl squaring/differencing, totalized linear exponential-sum bound, exact-rational reciprocal-distance sum, and Vaughan Lemma 2.4 (`weyl_inequality_exact_rat`).
     - `SimultaneousLTE.lean` (947 LOC): multi-prime base period (including `p = 2` and prime-order resonance), Lifting-the-Exponent `lte_base_step`, CRT mod-1 decomposition, degree-$d$ polynomial truncation `simultaneous_poly_truncation`, and exact two-sided $M^{1/(d+1)}$ denominator bounds (`scaled_leading_den_bounds`, `leading_den_bounds`).
     - `MultiPrimeExpSum.lean` (785 LOC — **Cycle 5 Theorem A**): `incomplete_geom_expSum_bound`, all-length `L ≥ M ^ δ` power-saving corollary `incomplete_geom_expSum_power_saving` (including `L > M` block-splitting with `d = 2` remainder), and shifted-interval `incomplete_geom_expSum_power_saving_Ico`.
     - `SmoothBBPNormal.lean` (1,285 LOC — **Cycle 5 Theorem B(1)**): smooth counting bound, Smallest-Prime Non-Cancellation Lemma, plateau-splitting Weyl convergence, `isNormalInBase_smoothBBP`, and `isDisjunctive_smoothBBP`.
     - `MultiStonehamNormal.lean` (1,591 LOC — **Cycle 5 Theorem B(2)**): `stonehamConst`, `PairwiseMultIndep`, `multiStonehamSum`, Strict Slope-Dominance Non-Cancellation Lemma, `isNormalInBase_multiStonehamSum`, `isDisjunctive_multiStonehamSum`, plus 1-term and 2-term corollaries.
  3. **Verification:** Full `lake build PiDisjunctivity` (7,589 jobs) and `lake env lean Test.lean` (including `Wave2PhaseBAudit`: 11 concrete non-vacuous instantiations spanning base 16 `{3, 5}`, `![3, 5, 15]`, and odd base 3 `{2, 7}` with `p = 2 ∈ S` and `2 ∣ ord_7(3)`, plus 20 `#guard_msgs in #print axioms` confirming strictly `[propext, Classical.choice, Quot.sound]`), `check_docs.py`, `unittest`, and `git diff --check` all exited `0` with **0 errors and 0 warnings**. `PiDisjunctivity/Conjectures.lean` remains untouched; `PiHexadecimalDisjunctivity` / `V` remains open (`0%`).


### 2026-12-23 — Wave-2 Priority 3: Refactor `I1`, Phase C Lean 4 formalizations, and standalone paper draft

- **Question and use:** Complete the three follow-up items requested after Phase B: (1) formalization of Cycle 7 Theorem 1.1, Cycle 8 Theorem 1.1, and Cycle 9 Theorem 1.2 in Lean 4 + Mathlib (`v4.37.0-rc1`) (**Phase C**); (2) deduplication of ~350 lines of private helpers across `PiDisjunctivity/Stoneham/` (**Refactor `I1`**); and (3) packaging all 15 kernel-checked Lean 4 modules and the Cycles 1–9 obstruction map into a standalone publication-ready paper draft ([standalone-paper-draft.md](standalone-paper-draft.md)).
- **Outcome and evidence:** [Review & focused recheck record](agy-reports/m4-continuation-review.md#refactor-i1-and-wave-2-priority-3-phase-c-lean-4-review--2026-12-23); [manuscript](standalone-paper-draft.md).
  1. **Refactor `I1` (`PiDisjunctivity/Stoneham/`, `-343` net LOC across 8 modules = `6,836` LOC):** Promoted shared `eCircle` algebraic/Lipschitz helpers into `Normality.lean` and `nat_add_one_le_two_pow` into `DivisorBound.lean`, and factored shared interval-partition and ultrametric rational-denominator lemmas into `PiDisjunctivity/Stoneham/PlateauHelpers.lean` (333 LOC), preserving all existing public signatures identically.
  2. **Phase C (3 modules in `PiDisjunctivity/BBP/`, `5,752` LOC, 0 defects after focused recheck):**
     - `WallCAvoidingModels.lean` (1,990 LOC — **Cycle 9 Thm 1.2**): exact integral representation & permanent avoidance of $4 C(n)$ (`(0, 1/40)`) and $F(n)$ (`(31/350, 11/21)`), `wallCFKernel_nonneg`, all-$(h,\ell)$ prime-compression non-vanishing, unconditional top-octave primorial divisibility for $4 C(n)$ and $F(n)$, and mirror forcing $-A^-(n)$ (`HasSum` to $\pi$ with disjoint $3 \bmod 4$ top-octave support).
     - `CancellingDipoleCountermodel.lean` (1,879 LOC — **Cycle 7 Thm 1.1**): arbitrary $K \ge 1$ odd-polynomial-denominator ($O(n^{2K+8}) / O(n^{2K+6})$) cancelling-dipole countermodel with strict $K$-monotonicity, exact BBP asymptotic $\frac{15}{64 n^2} + O(n^{-3})$, Cantor weighted sum (`¬ IsDisjunctive 16`), and permanent avoidance in $[\frac{112}{585}, \frac{4}{15})$.
     - `TwoAdicSmoothCountermodel.lean` (1,883 LOC — **Cycle 8 Thm 1.1**): arbitrary $r \ge 0, K \ge 1$ recursive Mahler-series countermodel with Schikhof $C^r(\mathbb{Z}_2)$ decay, exact $2$-adic isometry (`padicNorm 2`) for both $B$ and $g$, odd $3$-power polynomial denominators $O(n^{r+K+3})$, strict $K$-monotonicity, exact BBP decay, `¬ IsDisjunctive 16`, and permanent avoidance in $[\frac{112}{585}, \frac{4}{15})$.
  3. **Standalone Paper Manuscript ([standalone-paper-draft.md](standalone-paper-draft.md)):** Complete 8-section publication draft (~9,700 words, 50 references, Table 1 mapping all **15 Lean 4 modules = 14,641 LOC** vs. Table 2 paper-level results, Mermaid architecture diagram, and explicit open-problem statement).
  4. **Verification:** Full `lake build PiDisjunctivity` (`7,599` jobs), `lake env lean Test.lean` (`Wave2PhaseCAudit`: 20 concrete instantiations + 30 axiom guards; **61** Wave-2 Phase A/B/C guards and **263** repo-wide guards, all strictly `[propext, Classical.choice, Quot.sound]`), `check_docs.py` (`103` tracked Markdown files), `unittest` (`38/38`), and `git diff --check` all exited `0` with **0 errors and 0 warnings**. `PiDisjunctivity/Conjectures.lean` remains untouched; `PiHexadecimalDisjunctivity` / `V` remains open (`0%`).


### 2026-12-23 — Tier-1 audit of the 2026 proof playbook

- **Question and use:** Audit every mathematical mechanism proposed in [math-strategy-2026-proof-playbook.md](math-strategy-2026-proof-playbook.md)—testing Schanuel ($\mathbb{C}$ and $p$-adic $\mathbb{C}_2$), Grothendieck/André Period Conjectures, tensor-rank bridges, effective $abc$, Vojta's Conjecture, ERH/GRH, Stepanov/Behrend/theta-lift chains, function-field $\mathbb{F}_q((T^{-1}))$ Carlitz analogues, and fractal-rigidity/nonlinear-pushforward theorems—against the Cycles 1–9 obstruction map before spending Lean effort on an `exp/2026-axioms` scratch branch.
- **Outcome and evidence:** [Owner](m4-2026-playbook-audit.md). Four parallel Tier-1 tracks returned a unanimous negative verdict on an `exp/2026-axioms` Lean branch (zero conditional implications toward $\pi \notin 3 + K_w$, `IsDisjunctive 2 (Real.log 2)`, or non-automaticity of $\pi$ / $\log 2$), while establishing three new quantitative/structural results:
  1. Unconditional near-squarefreeness $\log\operatorname{rad}(v_{n+1}) / \log v_{n+1} = 1 - O(n^{-1/2}) \to 1$ ($q_{abc} \approx 0.37\text{–}0.45 \ll 1$) renders effective $abc$ automatically vacuous on every Wall-C orbit.
  2. Quantitative ceiling of the Cycle 5 `Stoneham/` smooth-BBP engine for growing prime sets $S(N)$: $|S(N)| \ll (\log\log N)^{1/3}$ under the current pointwise divisor bound (`DivisorBound.lean`), $\le \log_2\log N - \log_2\log\log N - \omega(1)$ under optimal $L^2$-averaged elementary Weyl differencing, and $\ll (\log N / \log\log N)^{1/3}$ even under BDG MVT.
  3. Carry-free function-field Wall-C toy $\theta_{\log,\mathbb{F}_q} = \sum_{n \ge 1} \frac{1}{P_n(T) T^n} \in \mathbb{F}_q((T^{-1}))$ satisfies $\deg L_N = N$ ($\rho_{\mathrm{BBP}} = 1$) at every full degree shell, reproducing the exact Regime-4 cliff without carries, while Shmerkin–Wu (2019) leaves $\dim_H(X_{16,1}) + \dim_H(X_{5,1}) - 1 \approx 0.838 > 0$.
  `V` remains open (`0%`); no Lean files were modified.


### 2026-12-23 — Tier-1 parallel sprint: Stoneham dichotomy, growing-$S(N)$ smooth BBP, carry-free $\mathbb{F}_q((T^{-1}))$, and $\log 2$ Mahler subclasses

- **Question and use:** Run a 3-agent parallel Tier-1 sprint combining (1) a mathematical + Lean-architecture feasibility study of Option 2a (dependent composite-$g$ weighted Stoneham sums) and Option 2b (growing-$S(N)$ infinite-prime smooth BBP), (2) exact $\mathbb{F}_2((T^{-1}))$ / Cartier / Hankel experiments on the carry-free Regime-4 lemniscate $\theta_{\log,\mathbb{F}_q}$ (Option 3a), and (3) subclass-exclusion and Padé–Legendre / $2$-adic audits for $\log 2$ at $z_0 = 1/2$ (Option 3b).
- **Outcome and evidence:** [Owner](m4-sprint-stoneham-ff-mahler.md).
  1. **Option 2a disproved as stated — sharp Stoneham dichotomy:** Open Benchmark #1 is false for composite dependent $g$: an explicit 4-term positive-weighted sum $\theta^*$ at $b = 2, g = 247 = 13 \cdot 19$ collapses every 6-term rational BBP block to an exact integer (independently verified mod $13^{12}, 19^{12}$), forcing $\ge \frac{246}{247} \approx 99.60\%$ zero bits and disproving base-2 normality. Conversely, weighted **prime-power** dependent sums ($c_r = p_r^{a_r}$) and weighted `PairwiseMultIndep` sums are unconditionally $b$-normal (Target A: ~430 LOC Lean).
  2. **Option 2b (growing-$S(N)$ infinite-prime smooth BBP) confirmed 100% sound:** Goes through cleanly via Path II (adaptive $y(m) \to \infty$, 0 existing-file edits, ~380–450 LOC) or Path I (explicit computable $y(m) = \max(p_1, \lfloor \log_2\log_2\log_2 m \rfloor)$, ~95 LOC additive constant exports + ~650–800 LOC).
  3. **Option 3a (carry-free $\mathbb{F}_q((T^{-1}))$):** Regime-4 cliff persists without carries—explicit carry-free Wall-C countermodel 2E has $4097/4097$ zeros while beating $\theta_{\log,\mathbb{F}_2}$'s denominator degree ($4075 > 4065$), and golden-ratio Sturmian sequences attain maximal Cartier span $2^D$. Proves a 2-line irrationality theorem + linear zero-run bound $m < \frac{q}{q-1}N + \log_q N$ for Carlitz degree-indexed $\theta_{\mathrm{deg},\mathbb{F}_q}$.
  4. **Option 3b ($\log 2$ Mahler separation):** Closes Padé–Legendre vs. stammering clashes (threshold stays $2$ even at maximal GCD) and $H_{\log 2}(2) = 0$ (sealed by $Y^*(2) = \frac{1}{3}K_{\mathrm{TM}}(2)$), while proving self-contained order-1 $q$-Mahler / infinite-product and arbitrary-intercept Sturmian ($\mu \ge \frac{1+\sqrt{1+4\lambda}}{2}$) exclusions for $\log 2$ and $\pi$.
  `V` remains open (`0%`); no Lean files were modified.


### 2026-12-23 — Parallel Tier-2 Lean formalizations (Targets A & B) and Tier-1 Cross-Field Discovery (Playbook Pass 2)

- **Question and use:** Simultaneously execute (1) Tier-2 Lean 4 formalizations of **Target A** (Sharp Stoneham Dichotomy) and **Target B** (Infinite-Prime Growing-$S(N)$ Smooth BBP) in disjoint new modules, and (2) Tier-1 Cross-Field Breakthrough Discovery following [m4-cross-field-discovery-program.md](m4-cross-field-discovery-program.md) (Tracks I–IV under the 4-Gate Countermodel Filter).
- **Outcome and evidence:** [Discovery results](m4-cross-field-discovery-results.md).
  1. **Target A (`PiDisjunctivity/Stoneham/WeightedStonehamDichotomy.lean`, 2,382 LOC):** Kernel-checked unconditional normality & disjunctivity for positive-weighted `PairwiseMultIndep` Stoneham sums (`isNormalInBase_weighted_multiStonehamSum`) and positive-weighted **prime-power** dependent sums without `PairwiseMultIndep` (`isNormalInBase_weighted_primePower_stonehamSum`), alongside the explicit 4-term $b = 2, g = 247 = 13 \cdot 19$ counterexample (`baseDigit_counterexample247_eq_zero`, `not_isNormalInBase_counterexample247`, `exists_pos_weighted_multiStoneham_not_isNormalInBase`).
  2. **Target B (`PiDisjunctivity/Stoneham/GrowingSmoothBBPNormal.lean`, 1,356 LOC):** Kernel-checked unconditional base-$b$ normality & disjunctivity of an **infinite-prime** growing-smoothness BBP constant (`exists_growSmoothBBP_isNormalInBase`, `isNormalInBase_growSmoothBBP`, `isDisjunctive_growSmoothBBP`), with `adaptiveSmoothBound_infinitely_many_multiples` mechanically certifying that every prime coprime to $b$ divides infinitely many active terms.
  3. **Tier-1 Cross-Field Discovery (Tracks I–IV):** Track I ("Murmurations") found a $+16\sigma$–$20\sigma$ quadratic/quartic Gauss-sum murmuration in top-octave BBP Sylow orbits (confirmed out-of-sample on $\log 2$'s $p \equiv 7 \bmod 8$ $\sin$-bias at $+9.7\sigma$ and $F$'s $\left(\frac{30}{p}\right)$-twisted bias at $+10.6\sigma$, failing Gate 1) and exposed an "all-or-nothing" threshold cliff (omitting just 3–6 wrapping top-octave primes erases $100\%$ of $4C$/$F$ avoidance coherence). Tracks II–III closed real MPS/Hartmanis–Stearns/Mellin and Machin/sum-product/carry-chain/adelic-solenoid routes against Gates 1–4. Track IV isolated 4 Minimal Bridge Lemmas clearing all 4 Gates (`B1, B2, A1, A2`) and two concrete next-cycle lemniscate toys (`Toy A1` first $e_p=1$ squarefree-prime normal BBP; `Toy A2` $\theta_{\mathrm{deg},\mathbb{F}_2}$ transcendence & complexity).
  4. **Verification:** Full `lake build` (`7,603` jobs, 0 errors, 0 warnings), `lake env lean Test.lean` (`Wave3StonehamAudit`: 6 concrete non-vacuous instantiations + 14 new axiom guards; **277** repo-wide `#print axioms` guards all strictly `[propext, Classical.choice, Quot.sound]`), `check_docs.py` (`108` tracked Markdown files), `unittest` (`38/38`), and `git diff --check` all exited `0`. `PiDisjunctivity/Conjectures.lean` remains untouched; `PiHexadecimalDisjunctivity` / `V` remains open (`0%`).


### 2026-12-24 — Wave 1: Explicit computable infinite-prime smooth BBP (Path I) and Tier-1 Toys A1, B1 & B2

- **Question and use:** Simultaneously execute Wave 1 of the 2-wave plan: (1) upgrade Target B to **Path I** (explicit computable infinite-prime threshold $y(m) = \max(\mathrm{minFac}(b+1), \lfloor \log_2\log_2\log_2 m \rfloor)$ via purely additive explicit-constant exports in `DivisorBound.lean`, `WeylDifferencing.lean`, `MultiPrimeExpSum.lean`, plus new `ExplicitGrowingSmoothBBP.lean`); (2) audit **Toy A1** (adding infinitely many $e_p = 1$ squarefree primes to $\theta_{\mathrm{smooth}} / \theta_{\mathrm{grow}}$); and (3) audit **Toys B1 & B2** (hybrid $\exp$–Mahler Kempner toy & Hurwitz CF non-automaticity of $e$).
- **Outcome and evidence:** [Toy A1 / B1 / B2 record](m4-toys-a1-b1-b2.md).
  1. **Target B Path I (`PiDisjunctivity/Stoneham/ExplicitGrowingSmoothBBP.lean`, 1,517 LOC, +530 LOC additive explicit-constant exports across 3 modules):** Kernel-checked unconditional base-$b$ normality and disjunctivity (`isNormalInBase_explicitGrowSmoothBBP`, `isDisjunctive_explicitGrowSmoothBBP`) for the 100% computable threshold `explicitSmoothBound b m := max (Nat.minFac (b + 1)) (Nat.log 2 (Nat.log 2 (Nat.log 2 m)))`, with every coprime prime participating infinitely often (`explicitSmoothBound_infinitely_many_multiples`).
  2. **Toy A1 (Unconditional elementary breakthrough across the $e_p = 1$ cliff):** Proved that adding infinitely many $e_p = 1$ squarefree primes (even all consecutive primes) onto $\theta_{\mathrm{smooth}}$ or $\theta_{\mathrm{grow}}$ is unconditionally base-$b$ normal & disjunctive via AP-splitting mod $T_j = \operatorname{ord}_{Q_j}(b)$ + adaptive Weyl degree $d \in [2, \lceil 3s/2 \rceil]$, achieving the $s$-independent universal exponent $n_j \ge Q_j^{3+\varepsilon}$ (and sub-polynomial $Q_j^{o(1)}$ for consecutive primes via Carmichael's $\lambda(Q_j)$), 100% elementary (~550–700 LOC Lean-ready).
  3. **Toys B1 & B2:** Proved Toy B1 for Case 0 (all $r \in \mathbb{Q}_{>0}$), Case 1 ($\mu(\alpha(c)) \ge 2^{R(c)+1} \ge 4$, ruling out $r = 1+1/m$ for all $m \ge 1$ including $\log 2$), and $R(c) = \infty$ (all $r \in \mathbb{Q}_{>0}$), isolating the single 1-parameter barrier $\kappa - \log 2 \notin \mathbb{Z}[1/2]$. Confirmed full non-$b$-automaticity of $e$ (Toy B2) remains open (Kempner $\kappa$ beats Davis everywhere; Thue–Morse has unbounded partial quotients with $\mu = 2$).
  4. **Verification:** Full `lake build` (`7,605` jobs, 0 errors, 0 warnings), `lake env lean Test.lean` (**286** repo-wide `#print axioms` guards, all strictly subset of `[propext, Classical.choice, Quot.sound]`), `check_docs.py` (`109` tracked Markdown files), `unittest` (`38/38`), and `git diff --check` all exited `0`. `PiDisjunctivity/Conjectures.lean` remains untouched; `PiHexadecimalDisjunctivity` / `V` remains open (`0%`).


### 2026-12-24 — Wave 2: Updated standalone paper draft and rendered 21-page PDF

- **Question and use:** Update [standalone-paper-draft.md](standalone-paper-draft.md) and re-render [standalone-paper-draft.pdf](standalone-paper-draft.pdf) once in Wave 2 to incorporate all Wave-3 kernel-checked Lean 4 theorems (`WeightedStonehamDichotomy.lean`, `GrowingSmoothBBPNormal.lean`, `ExplicitGrowingSmoothBBP.lean`, plus explicit constant exports across `DivisorBound`, `WeylDifferencing`, `MultiPrimeExpSum`) and Tier-1 Wave-1 findings (Toy A1, 2026 Playbook Audit, Cross-Field Discovery, Toys B1/B2).
- **Outcome and evidence:** Updated manuscript covers all **18 standalone Lean 4 modules (20,444 LOC)** within the **56-module, 27,184-LOC** library (**84** standalone / **286** repo-wide guarded `#print axioms` checks, **51** standalone concrete examples), adds Theorems C & D (Sharp Stoneham Dichotomy + Infinite-Prime Growing-Smoothness BBP) and Theorem 3.1 (paper-level Toy A1 $e_p=1$ two-tier normality), updates the Mermaid architecture diagram and §8 open benchmarks (marking former Benchmark #1 resolved), and re-renders cleanly to a verified 21-page PDF via Headless Chrome + KaTeX + Mermaid. `check_docs.py` (`109` tracked Markdown files), `unittest` (`38/38`), and `git diff --check` all exited `0`.


### 2026-12-24 — Wave-4 parallel sprint: Lean 4 formalization of Toy A1 ($e_p = 1$ two-tier BBP) and Tier-1 Lines 1–3 via git worktrees

- **Question and use:** Formalize **Toy A1** (first unconditional $e_p = 1$ squarefree-prime normal BBP theorem) in Lean 4 in the main checkout while simultaneously executing three isolated Tier-1 worktree branches: **Line 1** (pushing Toy A1 past the $T_j \asymp L$ wall), **Line 2** (Toy A2: Wade transcendence & complexity growth of Carlitz $\theta_{\mathrm{deg},\mathbb{F}_q}$), and **Line 3** (1-parameter Kempner wall $\kappa - \log 2 \notin \mathbb{Z}[1/2]$).
- **Outcome and evidence:**
  1. **Tier-2 Toy A1 (`PiDisjunctivity/Stoneham/TwoTierSquarefreeBBPNormal.lean`, 1,541 LOC + 98 LOC in `SimultaneousLTE.lean` + 635 LOC in `MultiPrimeExpSum.lean`):** Kernel-checked unconditional base-$b$ normality & disjunctivity for fixed-$S$ (`isNormalInBase_twoTierSmoothBBP`, `isDisjunctive_twoTierSmoothBBP`) and growing-$y(m) \to \infty$ (`exists_twoTierGrowBBP_isNormalInBase`) two-tier smooth + $e_p = 1$ squarefree-prime BBP constants under the universal $s$-independent growth condition $n_j \ge Q_j^{3+\varepsilon}$. Full `lake build` (`7,607` jobs, 0 errors, 0 warnings) and `lake env lean Test.lean` (**295** repo-wide `#print axioms` guards, all strictly `[propext, Classical.choice, Quot.sound]`, + 2 new concrete instantiations).
  2. **Tier-1 Line 1 ([m4-line1-two-tier-t-wall.md](m4-line1-two-tier-t-wall.md), merged from `tier1/line1-t-wall`):** Proved a 100% elementary breakthrough past **both** $T \asymp L$ and $M_{\mathrm{sm}} \gg L$ simultaneously (Theorem 1.6: LTE-Polynomialization + Weyl Degree-Reduction + Twisted Korobov, giving power saving for all $L \ge M_{\mathrm{sm}}^\delta$ and $p \le L^{2-2\varepsilon}$ with $\operatorname{ord}_p(b) \ge L$, certified at $M_{\mathrm{sm}} = 3^{21} > L = 10^{10} < p = 10{,}500{,}000{,}059$), plus **Toy A1+** ($w$-averaged Weyl eliminating Term 3, tightening universal Toy A1 from $3+\varepsilon$ to $5/2+\varepsilon$ and $2+\varepsilon$ for $s=1$), while isolating the exact triple collapse separating $O(1)$ large primes from $\log 2$.
  3. **Tier-1 Line 2 ([m4-line2-toy-a2-carlitz.md](m4-line2-toy-a2-carlitz.md), merged from `tier1/line2-toy-a2-carlitz`):** Proved **complete self-contained transcendence over $\mathbb{F}_q(T)$** (and hence non-$q$-automaticity via Christol's Theorem) for Carlitz $\theta_{\mathrm{deg},\mathbb{F}_q}$ for **all** prime powers $q$ (~450–550 LOC Lean-ready, zero ABP black boxes), exact irrationality exponent $\mu(\theta_{\mathrm{deg},\mathbb{F}_q}) = q$ ($q \ge 3$) and $2 \le \mu(\theta_{\mathrm{deg},\mathbb{F}_2}) \le 3$, unconditional exclusion of all eventually characteristic Sturmian words (including $\phi$), and odd-$q$ parity degeneracy ($\theta_{\mathrm{deg},\mathbb{F}_q} \in \mathbb{F}_q[[T^{-2}]]$).
  4. **Tier-1 Line 3 ([m4-line3-kempner-wall.md](m4-line3-kempner-wall.md), merged from `tier1/line3-kempner-wall`):** Proved the exact 3-regime wrap-around carry crossover at $n_*(k) = 2^{k+1}-k$, universal sealing of all integral linear forms (Padé/Rukhadze/Marcovecchio) against $\kappa$, exact odd-$u$ Kempner total cancellation in the Euler binary product $\sum \log(1+2^{-2^k})$, and the 1-line contrast $\kappa - e \notin \mathbb{Q}$, while confirming $\kappa - \log 2 \notin \mathbb{Z}[1/2]$ remains open.
  5. **Verification:** `lake build` (`7,607` jobs), `lake env lean Test.lean` (`295` axiom guards), `check_docs.py` (`112` tracked Markdown files), `unittest` (`38/38`), and `git diff --check` all exited `0`. `PiDisjunctivity/Conjectures.lean` remains untouched; `PiHexadecimalDisjunctivity` / `V` remains open (`0%`).

## 2026-12-24 — Research process adoption

At `5a2354d` on `feature/attempt-10` the user requested a unified research
process and archival treatment of the two briefs. The [meta-plan](meta-proof-plan.md#operating-summary)
now guides cross-field synthesis, finding intermediate objects, repair and
review. [M4 priorities](proof-plan.md#current-m4-priorities) separate π
obligations from discovery and standalone results. Retain the early tests from
[M4-P1](#2026-12-22--m4-p1-three-cycle-process-evaluation).

This is a process change only. Contracts, hypotheses, indices, Lean and audits
are unchanged. V remains open. No research, trial budget or workers for discovery
started. The [restart note](m4-handoff.md#research-process-transition--2026-12-24)
sets the new count at zero. At cycle 3 check which decisions a repair or
synthesis changed. At cycle 9 evaluate reuse, burden and cadence. Effectiveness
is unmeasured. See the [review record](agy-reports/m4-continuation-review.md#research-process-adoption).

Caller checks before and after review changes passed. Used
`uv --no-cache run --locked --offline python tools/check_docs.py` (116 Markdown
files) and `uv --no-cache run --locked --offline python -m unittest discover -s tests -v`
(38 tests), plus `git diff --check` and `git diff --cached --check`. Temporary
cache storage avoided a denied global uv cache read. Compared the saved
prompt limits, old prompts, V contract and original brief bodies to the
baseline. No Lean changes or local rebuild. Independent review found no
defects and confirmed both improvements.

Published `1a54e37d38019b65ba211dfb2dddbbe771cd6426` to `origin/feature/attempt-10`.
`git ls-remote` matched local HEAD on 2026-12-24 at 21:56:56 UTC. Post-commit
inspection found the reviewed strategy, entry points and archive intact.
The 14 files outside the log and review report matched the rechecked patch.
Only review and validation receipts followed that review. No substantive
follow-up was needed.

## 2026-12-24 — Carbon supervision and Astra collaboration

Starting from `4ab8f52` on `feature/attempt-10`, the user requested
[selective cross-model collaboration](meta-proof-plan.md#cross-model-collaboration).
The [current prompt](proof-attempt-session-prompt.md) replaces the Sol prompt.
Carbon directs the work. Astra can independently seek paths, repair or join
partial arguments and assess priorities. Acceptance requires a fresh reviewer.
The [handoff](m4-handoff.md#carbon-and-astra-transition--2026-12-24) retains
the existing review count. No new budget, research cycle, Lean change or
mathematical result. V remains open. The next authorized reviews will assess
actual decisions and costs. See [review evidence](agy-reports/m4-continuation-review.md#carbon-supervision-and-astra-collaboration).

Caller validation passed before and after the review change.
`uv --no-cache run --locked --offline python tools/check_docs.py` checked
117 Markdown files. `uv --no-cache run --locked --offline python -m unittest discover -s tests -v`
passed 38 tests. Both working and staged Git whitespace checks passed.
Compared all five active links, archived prompt bodies, M4 question and
contract, trust and persistence against the baseline. The Astra reviewer
reported no defects and confirmed the refill clarification. Documentation
only. No local Lean rebuild or live Carbon-to-Astra routing test.

Published `05a8f3ac5bcf6e48073721bc76809777a806fa53` on `origin/feature/attempt-10`.
At 2026-12-24 22:13:07 UTC `git ls-remote` matched local HEAD. Post-commit
inspection confirmed all 15 files outside the log and review record matched
the rechecked patch. The remaining additions were validation and review
receipts. No substantive follow-up was needed.

## Research cycle 1 · 2026-12-25 · Dyadic permitted-shift equivalence, irrational-sum countermodels, and Wall-C anchor rigidity

- **Before** — `arbitrarily_large_dyadic_grid_shadows` + `dyadic_tail_shadow` (`DyadicComparison.lean`) → missing placement of `fract(16^j * bbpPartialSumRat (2^s))` in `(a + dyadicShadowError s, b)` for permitted shifts `j = h*(s+3)+v ∈ J_s` at cofinal `s` → `dyadic_frozen_prefix_hit_transfer` → `V` (`bbpRecurrence (n+1) ∈ Set.Ioo a b` for all `0 ≤ a < b ≤ 1`, `n ≥ N`). Open premises: cofinal permitted-shift placement and `V`; the 13-pole avoiding comparison `F` (`wallCFModelRat`, sum `C = 32/21 ∈ ℚ`) retained `(DS)` and `(17-Grid)` while missing `(3/4, 7/8)`.
- **Choice** — Tested (1) bidirectional equivalence of permitted-shift prefix placement with ultra-sparse orbit visitation, (2) whether irrationality/transcendence + `(DS)` + `(17-Grid)` + exact BBP denominators or odd polynomial dipole forcing forces permitted-shift hits, and (3) independent Astra backward exploration + Wall-C (`R ∈ ℚ(n)`) dyadic-anchor rigidity, instead of finite digit searches on `S_{2^s}` (negligible universal gain). High expected learning at modest 1-cycle Lean + exact-`Fraction` + 1-Astra-pass cost.
- **Test** — Pass if a Gate 1–4 invariant of `A(n)` forces `J_s` hits; fail/eliminate if irrational-sum `(DS)` + `(17-Grid)` countermodels (including `V`-true models) still miss `(3/4, 7/8)` on `J_s`; synthesize any Wall-C restriction distinguishing `ℚ(n)` from piecewise dipoles.
- **After** — [Mathematical owner](m4-fourier-windows.md#exact-sparse-window-equivalence-irrational-sum-countermodels-and-wall-c-dyadic-rigidity).
  1. *Kernel-checked Lean equivalences (`PiDisjunctivity/BBP/DyadicComparison.lean`, 6 new public theorems, 6 new `#print axioms` guards in `Test.lean` = `301` repo-wide, all `[propext, Classical.choice, Quot.sound]`):* Cofinal permitted-shift placement of `bbpPartialSumRat (2^s)` with margin `dyadicShadowError s` is unconditionally equivalent (`↔`) to cofinal visitation of `bbpRecurrence (2^s + j + 1)` (`dyadic_frozen_prefix_placement_iff_sparse_recurrence`) and of `fract(16^(2^s + j) * Real.pi)` (`dyadic_frozen_prefix_placement_iff_sparse_pi_orbit`) on `2^s + J_s` (`|J_s| = Θ(s²/log s)`), and implies `V` (`bbpRecurrence_hitsOpenIntervals_late_of_dyadic_prefix_placement`).
  2. *Discovery / eliminations (paper + exact `Fraction` checker `/tmp/pi-m4-cycle1-carbon-20261225/checker.py`, SHA-256 `91d30864...`, exit 0):* Model I matches `bbpPartialSumRat n` for `n < N_0 = 2^{s_1}`, chooses a sub-cylinder `[m/16^{M_1}, (m+1/2)/16^{M_1}] ⊂ (π, π + τ)` (`M_1 > N_0`, `2^{s_2} > M_1 + 2`) to decouple approximation closeness from tail digit prescriptions (`≥ M_1 + 2`), and interpolates one-sided coprime numerators on `den(bbpPartialSumRat n)` for `n ≥ N_0`, giving `c_n > 0` for all `n ≥ 0`, `c_n = A(n) + O(e^{-6n+o(n)})`, identical reduced denominators at every `n ≥ 0`, exact `(DS)` for all `s ≥ 32`, exact `(17-Grid)`, irrational sum, and `0` permitted-shift hits in `(3/4, 7/8)` for all `s ≥ s_2` (both avoiding and `V`-true tails); Model II adds mid-block positive cancelling dipoles `w_m / (16^{r_s} + 1)` with block-constant span `r_s = ⌈(2K+4)(s+1)/4⌉` on `[2^s + 2^{s-1}, 2^{s+1} - 2]` (`s ≥ s_0(K)`) to `F(n)`, keeping `W_{2^s}^hyb - W_{2^s}^F ∈ ℤ`, single-span odd polynomial forcing denominators `O(n^{13+2K+4})`, strict `K`-monotonicity, exact `(DS)` for all `s ≥ 32`, and `(17-Grid)` while either permanently avoiding `(3/4, 7/8)` at all `n ≥ 0` with irrational sum (Branch 1, single sparse kick per block) or satisfying full `V` via `AffineOrbit` + mid-block words while missing `(3/4, 7/8)` at 100% of dyadic permitted shifts (Branch 2).
  3. *π obligation before and after:* `V`, `Hπ`, and `PiHexadecimalDisjunctivity` remain **open** (unchanged premises); discovery clarifies that `J_s` placement strictly implies `V` and is logically incomparable with global base-16 normality (not implied by `IsNormalInBase 16`).
- **Repair or synthesis** — Provisional decision before synthesis: suspend narrow `J_s` placement searches relying only on the shared comparison invariants. Synthesis of Astra's rational-perturbation question proved **Wall-C Dyadic-Anchor Rigidity** for `8n + r` simple-pole forcing (`/tmp/pi-m4-cycle1-synthesis-20261225/verify_wallc_rigidity.py`, SHA-256 `139b4b7e...`, exit 0): 4-stratum prime compression (`min(v_2(r), 3) ∈ {0,1,2,3}`) proves no `R(n) = ∑_{r=1}^{8B} c_r/(8n+r)` (`c_r ∈ ℚ`) satisfies `log den(W_{2^s}^R) = o(2^s)` infinitely often without rational telescoping (`∑ 16^{-n} R(n) ∈ ℚ`, and `R ≡ 0` if `den(W_{2^s}^R) = O(1)`), blocking `W_{2^s}^G - W_{2^s}^F ∈ ℤ` in that Wall-C pole family while leaving `|J_s| = Θ((log log Q)² / log log log Q)` rarity intact.
- **If consulted** — Carbon recorded Models I & II and the Lean equivalence before launching read-only `gpt-6.3-astra` (`01a2aacd-a1ae-76c0-9ea9-d964d33fc5fa`, 15,727 tokens, 69s; OpenAI meter `38% → 37%` before launch and `37% → 37%` across the call on `afdb1338...` / `reset_at: 2026-12-27T00:55:01Z`, credits `31793.4978140000` unchanged). Astra independently derived the sparse-orbit equivalence, a signed sparse pair `δ(3·2^k) = ±1/(16^{L_k}-1)` (strengthened by Carbon's everywhere-positive `K`-monotone and `V`-true branches), and proposed the Wall-C dyadic-anchor rigidity test that Carbon then proved. Zero mathematical disagreement.
- **Decision** — Suspend narrow `J_s`-only placement searches relying solely on the shared comparison invariants (`docs/proof-plan.md#current-m4-priorities`), reopening upon an independently justified property distinguishing actual BBP prefixes from Models I & II (such as Wall-C rational forcing `c_n ∈ ℚ(n)` coupled with a mechanism controlling cofinal/tail indices or bypassing `J_s` rarity). Next bounded question (**Research cycle 2**): test whether Wall-C rational-forcing structure (on `log 2` / `A(n)` via multi-anchor differences or one-sided positivity/anti-clustering lower bounds) yields a bridge to unrestricted late visitation `V` across cofinal tail indices (avoiding sparse complementary-gap escapes).
- **Review when due** — Independent Astra changed-file acceptance review completed across initial pass (`01a2aad8-2af1-7b31-ab9a-096d6a862dc2`) and two focused rechecks (`01a2aae0-5adf-74c1-9785-eff2271bf74c`, `01a2aae4-5719-7983-a45b-80ef7cbde84b`; OpenAI meter stayed at `36%` throughout): zero Lean defects; `D1–D11`, `I1–I4`, and `Q1–Q4` all resolved with zero remaining defects and byte-for-byte verbatim response verification ([review record](agy-reports/m4-continuation-review.md#research-cycle-1--2026-12-25)); scheduled Strategy Review due at **cycle 3** (and Process Review at **cycle 9**).

## Research cycle 2 · 2026-12-25 · Weyl-free one-sided BBP disjunctivity and intermediate-block transfer test

- **Before** — `DenominatorGrid.lean` (`bbpCover_prefix_words`) + `Stoneham/` normality modules → every checked BBP/Stoneham disjunctivity theorem required `Stoneham.IsNormalInBase` and `Stoneham.WeylDifferencing` (blocked on `π` and `log 2` by the double-squeeze wall `L ≤ N ≪ T_N ≤ λ(Q_N)`), while `bbpCover_prefix_words` gave only bare cylinder membership `[m/16^w, (m+1)/16^w)` for frozen rational prefixes `S_N` with no perturbation margin or transfer theorem to `Real.pi`. `V`, `Hπ`, and `PiHexadecimalDisjunctivity` remained open.
- **Choice** — Executed Row 4 of [current M4 priorities](proof-plan.md#current-m4-priorities) (*revisit a solved toy to remove a named dependency by seeking one-sided hits without full equidistribution, with an explicit transfer test*): remove **both** `WeylDifferencing` and `IsNormalInBase` via complete-period 17-adic principal-unit quarter-interior placement + exact dipole integer collapse, formalize the mechanism and `π` intermediate-block sufficiency theorem in Lean, and run a side-by-side transfer test on `A(n)` versus Gate-1 `4 C(n)` (`nullBBPFourRat`) and Gate-2 `F(n)` (`wallCFModelRat`), instead of another incremental two-sided `Stoneham/` Weyl exponent tweak (frozen on the `π` track).
- **Test** — Pass on the dependency-removal step if an explicit positive irrational BBP-type series is kernel-proved `IsDisjunctive 16` with zero `WeylDifferencing` modules in its transitive import closure while provably violating `IsNormalInBase 16`; test on `π` transfer whether joint `(hcell, hblock)` witnesses (`|(S_{N+t} - 16^t S_N) - z| < 1/(8·16^w)`) separate `A(n)` from `4 C(n)` at generic shifts or fail outside shadow windows.
- **After** — [Mathematical owner](m4-one-sided-disjunctivity.md).
  1. *Kernel-checked Lean module (`PiDisjunctivity/OneSidedBBPDisjunctivity.lean`, 12 public theorems, zero `WeylDifferencing` modules in its 18-module transitive project closure, `12` full-type checks and `12` `#print axioms` guards in `Test.lean` = `313` repo-wide, all `[propext, Classical.choice, Quot.sound]`):* `quarter_interior_occurs_before_of_discrepancy`, `grid17_mesh_lt_half_cylinder`, and `bbpCover_prefix_quarter_interior_in_period` upgrade `17`-cover actual BBP rational prefixes (already at depth `d = w + 1`) to strict quarter-interior hits `[(blockValue w s + 1/4)/16^w, (blockValue w s + 3/4)/16^w)` within one complete period; `word_occurs_of_quarter_interior_perturbation` and `pi_word_of_bbpPrefix_block_perturbation` prove sufficiency of a joint `(hcell, hblock)` witness (`|(bbpPartialSum (N + t) - 16^t * bbpPartialSum N) - z| < 1/(8 * 16^w)`) for length-`w` word occurrence in `Real.pi` at `N + t` (`N ≥ 16^w`); `irrational_of_isDisjunctive` proves every nonnegative base-16 disjunctive real is irrational; and `dipole17BBPConst` satisfies `0 < dipole17BBPConst`, `Irrational dipole17BBPConst`, `IsDisjunctive 16 dipole17BBPConst` (Weyl-free), and `¬ Stoneham.IsNormalInBase 16 dipole17BBPConst` (prefix frequency in `[0, 1/2)` at least `15/16` along `M_k = 16 B_k`).
  2. *Explicit side-by-side transfer diagnostic (`/tmp/pi-m4-cycle2-transfer-20261225/checker_v3.py`, SHA-256 `ecae1e74ec790330084571e0d855bec948032b0c3da6632d14acfdcbeed0c001`, embedded verbatim in [m4-one-sided-disjunctivity.md](m4-one-sided-disjunctivity.md#4-reproducible-exact-arithmetic-checker-and-receipt), exit 0):* At non-cover first-`17^2` diagnostic anchor `N = 36 = (17^2 - 1)/8` (`log_2 ord_{M_{36}}(16) ≈ 76.87` on `A(n)` and `≈ 110.71` on `4 C(n)`, `P_{36} = T_0`) over `1 ≤ t < 240`, small blocks occur at very short shifts (`0 < B_{36,1}^{(A)} = A(37) < 1/128`, where `fract(16 S_{36}^{(A)}) ∉ [49/64, 51/64)`), while the exact digit-`12` quarter-interior `[49/64, 51/64)` has `6` frozen hits on `A(n)` and `3` on `4 C(n)`, with **`0` joint `dist(B_{36,t}, ℤ) < 1/128` witnesses on both (`0/6` and `0/3`)** — failing to discriminate the models through that joint criterion in this window. Meanwhile, `A(n)` visits `[12/16, 13/16)` `14` times across `1 ≤ t < 240` (`0/14` with `dist(B_{36,t}^{(A)}, ℤ) < 1/128`) versus `0` times on `4 C(n)`, where the piecewise Gate-1 carry law (`a + fract(B_{N,t}^{(4C)}) = u` for `a ≤ u`, e.g. `N=1, t=14`, and `1 + u` for `a > u` with `u = S_{N+t}^{(4C)} ∈ (0, 1/40)`) forces the carry-`1` anti-phase-locking branch whenever `a ≥ 1/40` (`N + t ≥ 1`, e.g. `N=1, t=1` and all `(3/4, 7/8)` frozen visits; similarly toward `(31/350, 11/21)` on `F(n)`).
  3. *π obligation before and after:* `V`, `Hπ`, and `PiHexadecimalDisjunctivity` remain **open** (unchanged premises); one-sided word forcing no longer requires equidistribution or Weyl sums, while simultaneous `(hcell, hblock)` placement vs. non-small modulo-`1` variation of `S_{N+t} = 16^t S_N + B_{N,t}` remains open on `A(n)`.
- **Repair or synthesis** — Synthesizing Cycle 1 (piecewise/interpolated irrational Models I & II defeat shared prefix/shadow invariants on `J_s`, where `B_{2^s, j}^{(A)} = 16^j R_{2^s}^{(A)} - R_{2^s+j}^{(A)}` *does* satisfy `hblock`) with Cycle 2 (the `N = 36, 1 ≤ t < 240` diagnostic yields `0` joint `(hcell, hblock)` witnesses on `A(n)` and `4 C(n)` while rational-sum Wall-C models `4 C(n)` and `F(n)` anti-phase-lock `B_{N,t} mod 1` across all target hits) motivates testing candidate invariants that combine global Wall-C rational forcing `c_n ∈ ℚ(n)` with irrational period sum, while keeping reopening open to any independently demonstrated invariant that excludes the relevant countermodels.
- **If consulted** — Carbon executed Cycle 2 directly (conserving the remaining `2` percentage points of the 5-point OpenAI first-block ceiling for Cycle 2 independent acceptance review and Cycle 3 strategy + acceptance reviews).
- **Decision** — Update Row 4 of [current M4 priorities](proof-plan.md#current-m4-priorities) with the completed Weyl/equidistribution dependency removal and `N = 36` joint-witness diagnostic; suspend unguided searches for joint `(hcell, hblock)` witnesses and forcing-blind `B_{N,t} mod 1` bounds. Next bounded question (**Research cycle 3**, paired with the scheduled **Cycle 3 Strategy Review**): test candidate cross-formula / global-`ℚ(n)` + irrational-period invariants (`A(n)` + mirror `-A^-(n) = A(n) - 4 C(n)`, or `log 2` multi-step Padé/Hankel/unit-difference bounds) against **all four** countermodel gates.
- **Review when due** — Independent Astra changed-file acceptance review completed across initial pass (`01a2ab02-987e-7173-a7b7-03c91ccecf12`) and two focused rechecks (`01a2ab0d-d446-7201-ab17-417ee262112f`, `01a2ab17-dcb0-78e1-9354-c3973a0084d6`; OpenAI meter stayed at `35%` throughout, credits `31793.4978140000` unchanged): zero Lean defects; all findings `D1–D9`, `I1–I5`, and `Q1–Q4` resolved (including the final narrow `D8` prose-attribution separation in `docs/m4-handoff.md`) with verbatim response verification ([review record](agy-reports/m4-continuation-review.md#research-cycle-2--2026-12-25)); scheduled Strategy Review due next at **cycle 3** (and Process Review at **cycle 9**).

## Research cycle 3 & scheduled strategy review · 2026-12-25 · Multi-shift BBP non-collapse, Gate 1/2 annihilation, and accelerated 5-adic shadow strategy

- **Before** — No module in `PiDisjunctivity/` imported `Mathlib.Analysis.Real.Pi.Irrational` (`irrational_pi`), so no unconditional cofinal open-interval visitation theorem separated `bbpRecurrence (n + 1)` from rational-sum Wall-C avoiding models `4 C(n)` (sum `0`) and `F(n)` (sum `32/21`); meanwhile, mirror BBP `-A^-(n) = A(n) - 4 C(n)` (`WallCAvoidingModels.lean`) offered a candidate coprime-top-octave dual representation of `π`. `V`, `Hπ`, and `PiHexadecimalDisjunctivity` remained open.
- **Choice** — Tested (1) coprime-top-octave mirror pairing against a decaying cancelling-dipole countermodel `(D, D - 4 C)` early before Lean work, and (2) finite integer multi-shift operators `S_n^{[u]} = ∑_{j=0}^{d-1} u_j S_{n+j}` (`M_u = ∑ u_j 16^j ≠ 0`) coupled with `irrational_pi`, followed immediately by the scheduled **Cycle 3 Strategy Review** (`docs/meta-proof-plan.md#strategy-review`).
- **Test** — Pass on desert-index mirror pairing only if `(c^{(1)}, c^{(2)} = c^{(1)} - 4 C)` with cofinal desert-index top-octave denominator coprimality and irrational sum cannot both avoid `[1/3, 1)`; pass on multi-shift non-collapse if `M_u ≠ 0` preserves `V` (`↔`), forces cofinal `(δ, 1 - δ)` visits for all `δ < 1/17` on `A(n)`, and annihilates `4 C(n)` (`n ≥ 1`) and `F(n)` (`n ≥ 15`) outside `(1/18, 17/18)`.
- **After** — [Mathematical owner](m4-multishift-noncollapse.md).
  1. *Kernel-checked Lean module (`PiDisjunctivity/BBP/MultiShiftNonCollapse.lean`, 10 public theorems, `10` full-type checks, concrete `M_u ∈ {-1, 0, 15, 4095}` boundary checks, and `10` `#print axioms` guards in `Test.lean` = `323` repo-wide, all `[propext, Classical.choice, Quot.sound]`):* `bbpMultiShift_hitsOpenIntervals_late_iff` proves `↔` equivalence with `V` whenever `M_u ≠ 0`; `irrational_cofinal_fract_mem_Ioo` proves the sufficient `δ < 1/17` base-16 irrationality non-collapse bound while `rat_one_div_seventeen_fract_not_mem_Ioo` witnesses sharpness of `1/17` across never-eventually-integral real orbits at rational `1/17`; `bbpMultiShiftPrefix_cofinal_mem_Ioo`, `pi_orbit_cofinal_mem_Ioo`, and `bbpRecurrence_cofinal_mem_Ioo` import `irrational_pi` to establish unconditional cofinal `(δ, 1 - δ)` visits for all `δ < 1/17`; and `nullBBPFour_shift1_not_mem_Ioo` (`u = (-1, 1)`, `M_u = 15`, `n ≥ 1`) and `wallCF_shift3_not_mem_Ioo` (`u = (-1, 0, 0, 1)`, `M_u = 4095`, `n ≥ 15`) annihilate `4 C(n)` and `F(n)` outside `(1/18, 17/18)`.
  2. *4-Gate boundary & exact checker (`/tmp/pi-m4-cycle3-multishift-20261225/checker_v4.py`, SHA-256 `2970399045ecdc86dd242d0a774e8cabfe3ed81179b017d1f96579738c497209`, embedded verbatim in [m4-multishift-noncollapse.md](m4-multishift-noncollapse.md#5-reproducible-exact-arithmetic-checker-and-receipt), exit 0):* Decaying positive dipole `D(0) = 1/5, D(10k^2) = D(10k^2+k+1) = 1/(16^{k+1}+1) → 0` and `D_mir = D - 4 C` share an irrational sum, `105` positive desert indices (`1 ≤ n ≤ 114`) with no top-octave prime in `den(S_n^{(D)})` vs. full `(4n+3, 8n+7]` prime support in `den(S_n^{(D_mir)})` (while sharing `5` at `n = 0` and top-octave prime `p = 241` at active non-desert index `n = 40`, `gcd = 20485`, distinguishing positive desert-index coprimality from stronger untested all-index coprimality and actual BBP's `{1, 5}` vs. `{3, 7} mod 8` top-octave prime partition), and cofinal `(1/18, 17/18)` hits (`{'id': 114, 'shift1': 6, 'shift3': 6}`) while both avoid `[1/3, 1)` for all `n ≥ 0`; self-contained paper proof + exact 60-hex-digit rational brackets establish irrationality and all-shifts bound `dist(16^n τ_TM, ℤ) ≤ τ_TM` with `1/17 < 16/257 < τ_TM < 271/4352` (`m_L = 1/16 - x_L/256 → 271/4352` on `(0F)^L 0`).
  3. *π obligation before and after:* `V`, `Hπ`, and `PiHexadecimalDisjunctivity` remain **open** (unchanged premises); `bbpRecurrence (n + 1)` now has unconditional cofinal visits to `(δ, 1 - δ)` for every `δ < 1/17`, and rational-sum Wall-C models `4 C(n)` (`n ≥ 1`) and `F(n)` (`n ≥ 15`) are unconditionally separated on `(1/18, 17/18)` by `M_u ≠ 0` operators, leaving irrational digit-restricted phases as the surviving obstruction.
- **Repair or synthesis (Cycle 3 Strategy Review)** — Carbon recorded its provisional top-3 ranking before consultation (`scratch/cycle3_provisional_strategy_ranking.md`, `5457` bytes, SHA-256 `71a869f6...`: Rank 1 moment-cancelling polynomial multi-shift linear forms + `B2`; Rank 2 hybrid `exp`–Mahler `B1`; Rank 3 near-shift modular prefix collisions), then queried a fresh `gpt-6.3-astra` context without that ranking (`01a2ab2d-4598-7132-a631-c8a2e91a8359`, 20,395 tokens, 5m46s; OpenAI meter `35% → 35%`, credits `31793.4978140000` unchanged).
  - *Convergence & concrete improvement:* Both Carbon Rank 1 and Astra Rank 1 independently joined Cycle 3's `bbpMultiShift_split` with the Borel–Laplace moment integral of `bbpTail`, and Astra's binomial specialization `R_{N,k} = (16/15)^k ∇^k S_N` (`u_j = (-1)^{k-j} C(k, j)`, `M_u = 15^k`) at 5-adic anchors `N = (5^{2r}-1)/8, k = ⌊N/2⌋` simultaneously yields contiguous linear-window shadowing `|16^{N+t} π - 16^t R_{N,k}| ≤ 16^t b_N` (`b_N = (4/15)^{k+1}`, `0 ≤ t ≤ L = ⌊N/5⌋`) and odd-cofactor factorization `Q_N = 5^{2r+k} D_N` (`gcd(D_N, 10) = 1`) with conditional 5-adic grid `G_N = 5^{max(0, 2r+k-1-v_5(ord_{D_N}(16)))} ≥ 5^k` (`r ≥ 1`; `Q_{78} = 5^{43} D_{78}`, `v_3(D_{78}) = 43`, `G_{78} = 5^{40} ≥ 5^{39} > 16^{15}` and `< 1/50000` error across `0 ≤ t ≤ 15` verified at `N = 78, k = 39` in `checker_v4.py`, alongside telescoping control `A_*(n) = 16/(8n+1) - 1/(8n+9)` where `k ≡ ±1 mod 5` and even-`k` cylinder-boundary crossings require the `b_N`-thickened exceptional bound `(1 + 2·16^L b_N + 16^L/G_N)(1 - 16^{-w})^{⌊L/w⌋} ≤ e^{-c_w N}` for fixed `w ≥ 1` and sufficiently large `r`). Astra also supplied the verified Thue–Morse counterexample `τ_TM < 271/4352` (integrated immediately above) and promoted lag-decomposed near-collision bounds `E_N(H)` at `r ≥ 3` (`N = 1953, L = 390, H = 256`, subject to justified shadow estimates before comparing accelerated windows on other countermodels) to Rank 2.
  - *Cycles 1–3 pre-repair vs. actual audit:* Repairs/syntheses materially changed decisions in all 3 cycles (Cycle 1 Wall-C dyadic rigidity narrowed reopening to `ℚ(n)`; Cycle 2 `0/14` small-block measurement suspended unguided `(hcell, hblock)` searches; Cycle 3 `(D, D - 4C)` retired desert-index mirror pairing early and Strategy Review + initial acceptance review joined Cycles 1–3 into `b_N`-thickened `R_{N,k}`).
- **If consulted** — Fresh `gpt-6.3-astra` Strategy Review (`01a2ab2d-4598-7132-a631-c8a2e91a8359`) consulted per `docs/meta-proof-plan.md#strategy-review` (`35%` remaining before and after).
- **Decision** — Update [current M4 priorities](proof-plan.md#current-m4-priorities) to the reconciled 3-priority portfolio: **Priority 1** reopen initialized comparison specifically via accelerated 5-adic linear-window shadows `R_{N,k} = (16/15)^k ∇^k S_N` + conditional grid `G_N` + `b_N`-thickened exceptional-set bound + `A_*(n)` telescoping control (**Cycle 4 bounded contract**); **Priority 2** lag-decomposed near-collision bounds `E_N(H)` at `r ≥ 3` (`N = 1953, L = 390, H = 256`); **Priority 3** bounded Thue–Morse survivor / substitution-rigidity bridge toward hybrid `exp`–Mahler `B1` (keeping narrow `J_s` searches, unguided `(hcell, hblock)` searches, desert-index mirror pairing without `ℚ(n)` or complementary residue partitioning, standalone `B2`/`A1`, and two-sided `Stoneham/` extensions suspended/frozen).
- **Review when due** — Independent Astra changed-file acceptance review completed across initial pass (`01a2ab3d-51ac-7532-862c-6ff4f5506bde`) and two focused rechecks (`01a2ab4c-9dab-7b92-8520-1376eff3f3b7`, `01a2ab56-ae9b-7950-9192-f58933565559`, separate from advisory Strategy Review `01a2ab2d-4598-7132-a631-c8a2e91a8359`; OpenAI meter stayed at `35%` throughout, credits `31793.4978140000` unchanged): zero Lean defects; all findings `D1–D9`, `I1–I6`, and `Q1–Q2` resolved with zero remaining defects and byte-for-byte verbatim response verification ([review record](agy-reports/m4-continuation-review.md#independent-astra-changed-file-acceptance-review--cycle-3)); next scheduled Strategy Review at **cycle 6** and Process Review at **cycle 9**.

## Research cycle 4 · 2026-12-25 · Accelerated 5-adic BBP shadows, unconditional `1 / 5^k` grids, and `r = 3` 4-Gate collision separation

- **Before** — The Cycle 3 Strategy Review (`4fa7960`) identified normalized backward differences `R_{N,k} = (16/15)^k ∇^k S_N` at `N = (5^{2r} - 1)/8, k = ⌊N/2⌋` as Priority 1, backed only by a paper derivation and `r = 2` (`N = 78, k = 39, L = 15, H = 1`) rational check where `H = 1` could not discriminate lag-collision counts `E_N(H)`. `V`, `Hπ`, and `PiHexadecimalDisjunctivity` remained open.
- **Choice** — Executed the full Priority 1 bounded contract ([proof-plan.md](proof-plan.md#current-m4-priorities)) in Lean 4 (`PiDisjunctivity/BBP/AcceleratedFiveAdicShadow.lean`, reusing `FiveAdicNonCancellation.lean`) together with the Cauchy–Schwarz occupied-cell bridge and an exact rational 4-Gate lag-collision diagnostic at the first discriminating anchor `r = 3` (`N = 1953, k = 976, L = 390, H = 256`).
- **Test** — Pass on Priority 1 if `R_{N,k}` simultaneously achieves kernel-checked exponential linear-window shadowing `|(16 : ℝ)^{N+t} π - 16^t R_{N,k}| ≤ 16^t (4/15)^{k+1}` (`2k ≤ N+1`), an unconditional `< 1/5^k` complete-period grid at `N = (5^{2r}-1)/8` (`r ≥ 1`), wrap-around `b`-thickened single-arc grid bounds, and the negative telescoping control `A_*(n) = 16/(8n+1) - 1/(8n+9)` (`v_5 = -(2r + ⌊N/2⌋)` + even-`k` boundary crossing `< 16^{N+1}`); test on the `r = 3` collision pilot whether `E_{1953}(256)` separates `A(n)` from `A_*`, Gate 1 `4 C`, Gate 2 `F`, Gate 3 `τ_TM`, and Gate 4 `D`.
- **After** — [Mathematical owner](m4-accelerated-5adic-shadows.md).
  1. *Kernel-checked Lean module (`PiDisjunctivity/BBP/AcceleratedFiveAdicShadow.lean`, 7 `@[expose]` defs + 20 public theorems, `20` full-type checks, direct concrete theorem applications across `k = 0, 2`, `r = 1`, `L = 0, 4`, and wrapped `circleThickenedIco` grid counts, plus `20` `#print axioms` guards in `Test.lean` = `343` repo-wide, all `[propext, Classical.choice, Quot.sound]`):* `PrimeGrid5.rationalGrid5` and `PrimeGrid5.rational_period_grid5_discrepancy` establish complete-period `1/5^d` circle-grid invariance and `< 1/5^d` `Ico` discrepancy; `bbpTail_eq_integral`, `bbpAccelShadow_error_eq_integral`, `abs_pow_mul_pi_sub_bbpAccelShadow_le`, `abs_shifted_pi_sub_bbpAccelShadow_le`, and `bbpAccelShadowRat_pos` prove `|(16 : ℝ)^{N+t} π - 16^t R_{N,k}| ≤ 16^t (4/15)^{k+1}` and `0 < R_{N,k}` (`2k ≤ N+1`); `bbpAnchor5_eq`, `bbpAccelShadowRat_den_dvd`, `bbpAccelShadowRat_den_odd`, `bbpAccelShadowRat_val5` (reusing `bbpPartialSumRat_padicValRat_five`), `bbpAccelShadowRat_den_decomposition5`, `bbpAccelShadow_grid_in_period`, and `bbpAccelShadow_period_discrepancy` prove `den(R_{N,k}) = 5^{2r+k} D` (`D.Coprime 10`, `(p-1).factorization 5 ≤ 2r-1`) and `< 1/5^k` complete-period discrepancy with **zero** Euler-cover congruence on `r`; `teleStarPartialSumRat_eq`, `teleStarShadowRat_val5`, and `teleStarShadow_lt_pow_of_even` certify the negative telescoping control `A_*(n)`; `fract_mem_circleThickenedIco_of_abs_sub_le` and `shiftedGrid_circleThickenedIco_count_lt` prove the wrap-around `b`-thickened single-arc grid count `< m((v-u)+2b)+1`; and `sq_le_card_image_mul_add_two_mul_strictCollisionCount` proves the Cauchy–Schwarz occupied-cell bound `L^2 ≤ card(image f)(L + 2 · strictCollisionCount L f)`.
  2. *Exact `r = 1, 2, 3` & 4-Gate discriminating `r = 3` (`N = 1953, k = 976, L = 390, H = 256`) checker (`/tmp/pi-m4-cycle4-5adic-20261225/checker_v2.py`, SHA-256 `2508bbc25f8b017e29145a1d27b976b84b798a5cc29fdfe4d7830942336468c3`, embedded verbatim in [m4-accelerated-5adic-shadows.md](m4-accelerated-5adic-shadows.md#6-reproducible-exact-arithmetic-checker-and-receipt), exit 0):* Certifies `v_5(Q_N) = 2r + k ∈ {3, 43, 982}` and separate exact complete-period 5-adic grid exponents `G_A = G_star = {1: 1, 2: 40}` on `A` and `A_*`, `490`-term BBP tail bounds at `r = 3` (`t = 0, 390`), exact `390/390` `256`-cell match AND separate `75,855`-pair threshold certification `E_π(256) = E_shadow(256) = 608` on `[1953, 2343)`, `N = k = 0` digit-`E = 14` vs. actual `r = 3` even-`k = 976` leading-digit-`F = 15` boundary crossing on `R_{1953,976}^*` (`0 < 16^1954 - R^*_{1953,976} ≤ (1/9)(4/15)^976 < 1/16`, `w = 1` thickened bound `< 2 × 10^{-11}`), `100%` top-octave `{1, 5} mod 8` prime survival `F_{N - m_p} ≢ 0 mod p` at `r = 2` (`24/24`) and `r = 3` (`414/414`, vs. `F_1 = 0` at `N = 78, k = 16, p = 617`), and sharp 4-Gate collision/cell separation across `C(390, 2) = 75,855` pairs (`592.6` uniform expectation): **`A(n)` has `E = 608` (`190/256` cells, CS lower bound `94.7`, max lag `(8, h = 33)`)** versus `A_*(n)` (`75,855`, `1/256`, `(389, h = 1)`), Gate-1 `4 C(n)` (`75,855`, `1/256`, `(389, h = 1)`), Gate-2 `F(n)` (`25,155`, `3/256`, `(387, h = 3)`, colliding iff `3 ∣ h`), Gate-3 `τ_TM` on `[1953, 2343)` (`20930`, `4/256`, max lag `(231, h = 24)`), and Gate-4 true `D(n)` (`75,060`, `3/256`, `(385, h = 1)`, while naive `R_{1953,976}^{(D)}` diverges by certified true-orbit distance `> 1/9 > 1/17` at `t = 21`).
  3. *π obligation before and after:* `V`, `Hπ`, and `PiHexadecimalDisjunctivity` remain **open** (unchanged premises); simultaneous linear-window exponential initialized shadowing and Euler-cover-free `1/5^k` prime-power covering are now kernel-certified, reducing the downstream gap to Priority 2's cofinal collision sufficiency target `∀ ε > 0, ∀ r_0, ∃ r ≥ r_0, E_{N_r}(H_r) ≤ L_r^{1+ε}`.
- **Repair or synthesis** — Reusing `bbpPartialSumRat_padicValRat_five` (`FiveAdicNonCancellation.lean`) eliminated ~140 lines of duplicate 5-adic prefix valuation proofs and revealed that `v_5(16 - 1) = 1` combined with `p ≤ 5^{2r} + 4 < 2 · 5^{2r} + 1` removes `EulerCover.lean`'s congruence requirement (`r ≡ 1 mod bbpCoverLcm d`) completely on 5-adic accelerated shadows (and similarly `p ≤ 5^{2r} + 8 < 2 · 5^{2r} + 1` gives `G^*_{N,k} ≥ 5^k` on `A_*(n)`); initial Cycle 4 acceptance review (`01a2ab7a`: `D1–D6, I1–I4, Q1–Q2`) caught `F_1 = 0` at `(N = 78, k = 16, p = 617)` (sharpening top-octave pole survival to `p ∤ F_{N - m_p}`), `R^*_{0,0} = 16 - 1/9` (separating even-`k ≥ 2, 2k ≤ N` paper digit-`F` proximity from `N = k = 0`), the `[1953, 2343)` window offset in Gate 3, and the `∀ ε > 0` exponent quantifier needed for `E_N(H)` to contradict fixed-word entropy loss.
- **If consulted** — Carbon executed Cycle 4 directly; fresh independent `gpt-6.3-astra` acceptance reviews (`01a2ab7a-195b-7be2-bf66-5b887fd967eb`, `01a2ab89-8ac0-7e70-9d0f-2833bd0976c6`, OpenAI meter `34% → 33% → 33%` under the user's expanded authorization of the remaining weekly ChatGPT allowance window until `2026-12-27T00:55:01Z`) verified all 9 files with `0` Lean defects, `6` defects fixed, `0` remaining defects, and `3` forward-looking improvements (`I5–I7`) carried directly into Cycle 5.
- **Decision** — Suspend further `1/5^k` grid-size amplification per the Cycle 3 Strategy Review suspension trigger (since `A_*(n)` shares both `v_5 = -(2r + k)` and `G^*_{N,k} ≥ 5^k`) and execute **Research cycle 5** on Priority 2: incorporate `I5` (`R^{(A)}_{N,k} - R^{(4C)}_{N,k} ∈ ℤ_{(p)}` + `|R^{(4C)}_{N,k}| ≤ (11/10)(4/15)^k`, retiring `{1, 5} mod 8` top-octave survival alone) and `I6` (formalizing the recurrence-to-orbit collision-to-`V` sufficiency theorem in Lean 4), then investigate genuinely discriminating real-phase / multi-lag collision mechanisms beyond shared pole survival (consulting `gpt-6.3-astra` strategically in Cycle 5).
- **Review when due** — Independent Astra changed-file acceptance review completed across initial pass (`01a2ab7a-195b-7be2-bf66-5b887fd967eb`) and focused recheck (`01a2ab89-8ac0-7e70-9d0f-2833bd0976c6`, `33%` OpenAI meter remaining, credits `31793.4978140000` unchanged): `0` Lean defects, `D1–D6` fixed (`0` remaining defects), `I1–I4` implemented, `I5–I7` deferred with explicit Cycle 5 pointers, `Q1–Q2` resolved ([review record](agy-reports/m4-continuation-review.md#research-cycle-4--2026-12-25)); next scheduled Strategy Review at **cycle 6** and Process Review at **cycle 9**.

## Research cycle 5 · 2026-12-25 · Collision-to-visitation bridge, top-octave `4 C` non-separation, Euler–Beta steps, and `5^(2r-1)` chord-slope incidence

- **Before** — Cycle 4 (`0cf1354`, `AcceleratedFiveAdicShadow.lean`) left the `∀ ε > 0` collision-complexity-to-`V` reduction (`I6` + `D5`) and the Gate-1 `4 C` top-octave `{1, 5} mod 8` non-separation obstruction (`I5`) at paper level, and had not yet extracted an unconditional multi-lag collision saving beyond the `L(L - 1)/2` trivial bound. `V`, `Hπ`, and `PiHexadecimalDisjunctivity` remained open.
- **Choice** — Recorded Carbon's provisional Cycle 5 plan (`scratch/cycle5_carbon_provisional.md`, SHA-256 `faf5b081...`: kernel-checking `I6` + `I5` + pole-cancelling Euler–Beta step increments and testing cross-stratum dispersion), consulted an independent `gpt-6.3-astra` exploration pass (`01a2ab92-9f32-7023-8aa7-adc07a03c270`), and synthesized both into `PiDisjunctivity/BBP/CollisionVisitationBridge.lean` (`20` public theorems) plus the `5^(2r-1)` chord-slope incidence reduction and exact 6-model rational checker (`I7`).
- **Test** — Pass on the Lean reduction if `∀ ε > 0, ∀ r_0, ∃ r ≥ r_0, ratHexNearCollisionCount (R_{N_r, k_r}) L_r H_r ≤ L_r^{1+ε}` unconditionally implies `V` and `4 C` shares every `1 mod 4` top-octave prime pole while collapsing to `L(L - 1)/2` collisions; test on the `5^(2r-1)` chord-slope mechanism whether pulling out the terminal `4 / 5^{2r}` pole gives an unconditional near-linear slope-averaged first moment and separates actual BBP from all countermodel gates via slope variance at `r = 3`.
- **After** — [Mathematical owner](m4-collision-visitation-bridge.md).
  1. *Kernel-checked Lean module (`PiDisjunctivity/BBP/CollisionVisitationBridge.lean`, 7 `@[expose]` defs + 20 public theorems, `20` full-type checks, direct concrete boundary instantiations + `teleStarCoeffRat 0` check, and `20` `#print axioms` guards in `Test.lean` = `363` repo-wide, all `[propext, Classical.choice, Quot.sound]`):* `card_filter_baseDigit_ne`, `card_filter_hexSubblock_ne_le`, `strictCollisionCount_cell_le_ratHexNearCollisionCount`, `bbpRecurrence_visit_of_ratHexNearCollisionCount_lt` (`I6`), and `bbpRecurrence_hitsOpenIntervals_late_of_subquadratic_collisions` prove unconditional `V` sufficiency of `L_r^{1+ε}` collision control; `bbpBackwardDiffRat_eq_linearForm`, `topOctave_prime_dvd_bbpAccelShadowRat_den_iff`, and `bbpAccelShadowRat_halfOrder_vanishing_witness` establish `p ∣ den(R_{N,k}) ↔ ¬ p ∣ F_k(N - p/8)` and certify half-order sporadic cancellation at `(N, k, p) = (33, 16, 257)`; `not_prime_dvd_bbp_sub_nullBBP_accelShadow_den`, `prime_dvd_bbpAccelShadowRat_den_iff_nullBBP`, `abs_nullBBPAccelShadow_le` (`|R_{N,k}^{(4C)}| ≤ (1/2)(4/15)^k`), `ratHexNearCollisionCount_eq_choose_two_of_abs_le`, and `nullBBPAccelShadow_all_pairs_collide` discharge `I5`; `bbpAccelShadow_succ_sub_eq_integral`, `bbpAccelShadow_lt_pow_mul_pi_of_even`, and `pow_mul_pi_lt_bbpAccelShadow_of_odd` cancel `1/(16 - x^8)` across `R_{N, k+1} - R_{N, k}` (`k < N`) and bracket `R_{N, 2j} < 16^N π < R_{N, 2j+1}`; and `two_mul_modNearCollisionCount_le`, `fiveAdicChordX_mod_injective`, `sum_chordSlopeCollisionCount_le`, and `sq_sub_mean_le_sum_sq_sub_mean` prove `2 · modNearCollisionCount ≤ (2K + 1)(L + 2C)`, injectivity of `x_i = (16^i - 1)/5 mod 5^s` (`i < 5^s`), and the **unconditional** slope-summed first-moment bound `∑_{c : ZMod (5^s)} chordSlopeCollisionCount s L b c ≤ s L^2` (`L ≤ 5^s`).
  2. *Paper reductions & floor-rounded `r = 3` (`N = 1953, L = 390, M = 3125, T = 394`) 6-model chord-slope checker (`/tmp/pi-m4-cycle5-dispersion-20261225/checker_v3.py`, SHA-256 `ee84ddb57dee4c7aa4256af25afa7ee624b88531801213ef1b6a72e01ef0ed08`, embedded verbatim in [m4-collision-visitation-bridge.md](m4-collision-visitation-bridge.md#6-reproducible-exact-arithmetic-checker-and-receipt), exit 0, `I7`):* Certifies the exact ordered `20`-element list of half-order sporadic top-octave vanishings out of `21,625` pairs over `3 ≤ N ≤ 400`, `389/389` non-integral lags with `75,855` collisions on `R_{1953,976}^{(4C)}`, `100%` collisions (`75,855`, with exact set equality on all `414/414` eligible `{1, 5} mod 8` top-octave primes across `A`, `4C`, and `R_B`) on Astra's finite-scale irrational-sum rational-forcing twist `R_B(m) = 4C(m) + 16^{-2347}(A(m) - 4C(m))` (ruling out uniform single-anchor bounds based solely on shared top-octave poles, degree, and sum irrationality over unrestricted-height coefficients while leaving shifted `16^{N-B} π` dispersion open), exact Pochhammer Euler–Beta step identity (`0 ≤ k < N`) and all-order brackets (`0 ≤ k ≤ N`) across `N ∈ {5, 12, 33}`, freshly computed `EA = E_π = 608` (`0` undecided pairs out of `75,855`, `190` occupied `256`-cells) satisfying `C(4) ≤ E_N(H) ≤ (2K + 1)(C(4) + L/2)` (`K = ⌈M/H⌉ + 1 ≤ 130` for `r ≥ 2`; `27 ≤ 608 ≤ 6438` at `r = 3, K = 14`), separate terminal valuations `v_5(den(Z))` (`{'A': 6, 'A_star': 0, '4C': 6, 'F': 5, 'TM': 0, 'D': 0}`), and exact integer variance numerators `M_3 V_{1953}` (`M_3 L_3^2 = 475,312,500`): **`A(n)` has `(4, 27, (45, 228), 76070, 363, 265948850)` (`V/L^2 ≈ 0.5595`)** versus `A_*(n)` (`21306914708400`, `≈ 44,827.17`), `4 C(n)` (`21306914708400`, `≈ 44,827.17`), `F(n)` (`2308619060650`, `≈ 4,857.06`), `τ_TM` (`390057617900`, `≈ 820.63`), and `D(n)` (`9412435453600`, `≈ 19,802.63`).
  3. *π obligation before and after:* `V`, `Hπ`, and `PiHexadecimalDisjunctivity` remain **open**; `V` is now kernel-reduced to cofinal `L_r^{1+ε}` rational near-collision bounds, and the slope-averaged first moment on `(ZMod (5^{2r-1}))^2` is kernel-proved near-linear (`O(L log L)`), reducing the open step along this route to cofinal active-direction `C(4)_{N_r} ≤ L_r^{1+o(1)}` (or its strictly stronger sufficient upper bound, total chord-slope variance `V_{N_r} ≤ L_r^{2+o(1)}`).
- **Repair or synthesis** — Carbon's pre-recorded provisional plan (`faf5b081...`) discovered the pole-cancelling Euler–Beta step identity `R_{N, k+1} - R_{N, k}` and the `(33, 16, 257)` half-order sporadic pole cancellation; Astra's independent exploration (`01a2ab92`) contributed the finite-scale irrational-sum twist `R_B(m)` and the `5^{2r-1}` chord-slope graph decomposition `M · 16^i Z_N = ⌊M · 16^i Y_N⌋ + 4 x_i + θ_i`, which Carbon synthesized with `two_mul_modNearCollisionCount_le` and `sum_chordSlopeCollisionCount_le` into a kernel-checked `ZMod (5^s)` first-moment theorem. Initial acceptance review (`01a2ae17`: `0` Lean defects; `D1–D8, I1–I6, Q1–Q2`) caught the shifted-orbit `16^{N-B} π` scope on `R_B(m)`, `v_5(8N+6) = 1`, `math.floor` on negative `4C` tails, exact integer `M_3 V_{1953}` regression fixtures (`I7`), and the `b_i = -c_* x_i` separating family (`I1`, showing active-direction `C(4)` bounds are strictly weaker than total variance `V_N`).
- **If consulted** — Pre-recorded Carbon provisional plan (`faf5b081...`), then consulted read-only `gpt-6.3-astra` exploration (`01a2ab92-9f32-7023-8aa7-adc07a03c270`, `23,851` tokens, `6m33s`; OpenAI meter `33%` immediately after call and `31%` at pre-review checkpoint `2026-12-25T16:43:13.038038Z`, credits `31793.4978140000` unchanged).
- **Decision** — Retire pure `{1, 5} mod 8` top-octave pole survival in [current M4 priorities](proof-plan.md#current-m4-priorities) and proceed into **Research cycle 6** paired with the **scheduled Cycle 6 Strategy Review** (`docs/meta-proof-plan.md#strategy-review`): investigate the compatible-chord-pair second-moment equation for `V_{N_r}` alongside `{1,5}`–`{3,7}` cross-stratum coupling and Euler–Beta steps, while independently evaluating orthogonal multi-anchor `N`-averaging and Padé/Hankel Wronskian routes.
- **Review when due** — Independent Astra changed-file acceptance review completed across initial pass (`01a2ae17-94da-7523-931e-23576e3f17cb`) and two focused rechecks (`01a2ae26-5e62-7753-9ff4-26d3b79de928`, `01a2ae2b-e08e-70f3-9531-63bd79c705ed`, strictly separate from advisory exploration session `01a2ab92-9f32-7023-8aa7-adc07a03c270`; OpenAI meter `29%` remaining at `2026-12-25T17:08:38.895210Z`, credits `31793.4978140000` unchanged): `0` Lean defects, `9` defects (`D1–D9`) fixed (`0` remaining defects), `8` nonblocking improvements (`I1–I8`) implemented, and `Q1–Q2` resolved with `0` remaining questions ([review record](agy-reports/m4-continuation-review.md#independent-astra-changed-file-acceptance-review--cycle-5)); scheduled Strategy Review due next at **cycle 6** (and Process Review at **cycle 9**).

## Research cycle 6 & scheduled strategy review · 2026-12-25 · Uniform `O_I(1)` Fourier exceptional-direction lists, projective `5`-adic arithmetic lifts, and `25`-decimation strategy

- **Before** — Cycle 5 (`1cdb294`, `CollisionVisitationBridge.lean`) reduced `V` to cofinal `L_r^{1+ε}` near-collision bounds for every `ε > 0` (`∀ ε > 0, ∀ r_0, ∃ r ≥ r_0, ratHexNearCollisionCount(R_{N_r, k_r}, L_r, H_r) ≤ L_r^{1+ε}`) and proved an unconditional `O(L log L)` slope-averaged first moment across `5^{2r-1}` directions, while leaving open why BBP's active initial phase should obey subquadratic collision bounds and leaving the `ℚ` Pochhammer Euler–Beta step identity at paper level. `V`, `Hπ`, and `PiHexadecimalDisjunctivity` remained open.
- **Choice** — Ran the **Scheduled Cycle 6 Strategy Review** (`docs/meta-proof-plan.md#strategy-review`): recorded Carbon's pre-consultation provisional ranking (`scratch/cycle6_provisional_strategy_ranking.md`, SHA-256 `6ab6c3b8...`: diagnosing vertical shear invariance + complete-period coset realization, proposing the `ℚ` Pochhammer closed form, suspending unconditioned single-anchor coset reparametrizations, and ranking multi-order Pochhammer/Padé Wronskians + dual-stratum `{1,5}`–`{3,7} mod 8` coupling), then queried a fresh `gpt-6.3-astra` context without that ranking (`01a2ae32-9332-7b31-9d03-66f713e764e0`). Synthesized both into `PiDisjunctivity/BBP/ExceptionalDirectionLift.lean` (`4` `@[expose]` defs + `15` public theorems, zero `WeylDifferencing` modules in its `14`-module transitive project closure) and the frozen exact rational checker `/tmp/pi-m4-cycle6-exceptional-20261225/checker_v3.py`.
- **Test** — Pass on the Lean reduction if (1) modulo-`5^{2r}` character orthogonality + a Jordan/Fejér witness proves an `(r, Y)`-uniform `O_I(1)` bound on exceptional `5`-adic directions for **every** fixed open interval `I = (a, b) ⊆ [0, 1]` and **every** real residual `Y ∈ ℝ` (eliminating global collision-entropy overkill), (2) denominator-cutoff truncation `d ≤ 5^{2r}` (`T_r`) yields `5^{2r+1} ∣ num(5^{2(r+1)} T_{r+1} - 5^{2r} T_r)` and a projectively compatible arithmetic direction tower `a_{r+1} ≡ a_r mod 5^{2r}` whose cofinal non-membership in the `O_I(1)` exceptional list implies `V`, and (3) `R_{N, k+1} - R_{N, k}` equals its closed-form `ℚ` Pochhammer expression; test computationally at `r = 2, 3` (`r = 1..4` for `a_r`) across `A, 4 C, F, A_*`, the `7`-pole power-of-three twist `R~_{200000}`, and `25`-decimation `101`-adic logarithmic norms.
- **After** — [Mathematical owner](m4-exceptional-direction-lifts.md).
  1. *Kernel-checked Lean module (`PiDisjunctivity/BBP/ExceptionalDirectionLift.lean`, 4 `@[expose]` defs + 15 public theorems, zero `WeylDifferencing` modules across its `14`-module transitive project closure, `15` full-type checks, `9` concrete boundary instantiations including `r = 2` positive-window pointwise transfer and discriminating signed `5`-divisible `r = 2, h = -5` mean-square bounds at `L = 50 = 2 · 25` (`≤ 75/2`) and incomplete effective period `L = 20 < 25` (`≤ 225/4 < 625`), and `15` `#print axioms` guards in `Test.lean` = `378` repo-wide, all `[propext, Classical.choice, Quot.sound]`):* `sum_norm_sq_fiveAdicWindowExpSum_le` proves `∑_{c < 5^{2r}} ‖A_h(c)‖^2 ≤ 5^{2r}/L + 5 · gcd(|h|, 5^{2r-1})` (`r, L ≥ 1, h ≠ 0, ∀ Y : ℝ`); `card_fiveAdicExceptionalDirections_le` and `exists_uniform_bound_fiveAdicExceptionalDirections` prove `card(E_r(a, b)) ≤ 4(m - 1)^2(5^{2r}/L + 5(m - 1))` (`m > 2/(b - a)^2`) and the explicit `(r, Y)`-independent bound `4(m - 1)^2(43 + 5(m - 1))` for all `r ≥ 2` at `L_r = ((5^{2r} - 1)/8)/5`; `bbpPartialSumRat_sub_bbpCutoffPrefixRat` (implying paper valuation `v_5(S_{N_r} - T_r) = -1` for all `r ≥ 1` since `8 N_r + 6 = 5(5^{2r-1} + 1)`), `not_five_dvd_mul_bbpCutoffPrefixRat_den`, `five_pow_dvd_bbpCutoffPrefixRat_step_num`, `bbpPrimaryDir_lt`, `bbpPrimaryDir_zero`, `bbpPrimaryDir_one` (`a_1 = 9`), `not_five_dvd_sub_bbpPrimaryDir_den`, `bbpPrimaryDir_succ_mod` (`a_{r+1} % 5^{2r} = a_r`), and `bbpPrimaryDir_mod_five` (`a_r % 5 = 4` for `r ≥ 1`) establish the `5`-adic cutoff direction tower; `bbpRecurrence_visit_of_bbpPrimaryDir_nonExceptional` and `bbpRecurrence_hitsOpenIntervals_late_of_cofinal_nonExceptional` prove that `V` follows under the stated cofinal non-membership hypothesis (translation invariance `d_r ∉ E_r(R - d_r/5^{2r}, I) ↔ ∃ i < L_r, fract(16^i R) ∈ I` uses only `bbpPrimaryDir_lt r`); and `bbpAccelShadowRat_succ_sub_eq_pochhammer` proves the exact `ℚ` Pochhammer Euler–Beta step identity (`0 ≤ k < N`).
  2. *Exact rational diagnostics (`/tmp/pi-m4-cycle6-exceptional-20261225/checker_v3.py`, SHA-256 `0488ada2ee09819bf857c08a58461a0a127e07c0b91b4b76edbe0256cf8aeb4d`, receipt `/tmp/pi-m4-cycle6-exceptional-20261225/receipt_v3.txt` SHA-256 `e00085fcef6315f1d480cf597ee8b5cff9922882d230aab2d51796136cfb6f66`, embedded verbatim in [m4-exceptional-direction-lifts.md](m4-exceptional-direction-lifts.md#6-reproducible-exact-rational-checker-and-receipt), exit 0, fail-closed on `python3 -O`):* Verifies `84` Pochhammer step pairs; confirms `v_5(S_{N_r} - T_r) = -1` at `r = 1, 2, 3`, exact step valuations `[1, 3, 5, 7]` on `A` and `4 C`, and compatible `a_1..a_4` towers (`A: [9, 409, 14159, 342284]` with `a_1 = 9` also proved in Lean, `4C: [14, 114, 4489, 35739]`, `mirror: [20, 295, 9670, 306545]`, `F: [20, 370, 10370, 213495]`, `A_*: [0, 0, 0, 0]`); certifies that at `r = 3` (`q_3 = 15,625, L_3 = 390`) **actual BBP `A` has `0 / 15,625` exceptional directions** across `(1/4, 1/2)`, `(3/4, 7/8)`, and **all `16` raw and `10^{-4}`-margin-shrunk single-hex-digit open intervals**, whereas on tested avoided intervals (`4 C` and `A_*` on `(1/4, 1/2)` & `(3/4, 7/8)`; `F` on `(3/4, 7/8)`, while `F` visits `(1/4, 1/2)` with `E_3 = [4120] ∌ 10370`) the controls retain `O(1)` lists containing `a_3` and projecting mod `625` onto `{a_2}`; certifies the `7`-pole power-of-three twist `R~_{200000} = 4C + 3^{-200000}(A - 4C)` (`3^{200000} ≡ 1 mod (256 · 15625)`, `a_1..a_3 = [9, 409, 14159]`, `r = 3` `(1/4, 1/2)` exceptional list `[1659, 7909, 11034, 14159] ∋ 14159`); and verifies cleared-numerator norm `N_{ℚ(i)/ℚ}(8191 - i) = 67,092,482 = 2 · 101 · 332,141` (full factor norm `(8191^2 + 1)/8192^2`, `101`-divisible at `(101, i - 10)`) vs. `{2, 3, 5}`-only cleared norms `{4, 36, 100}` (full factor norms `{4, 36, 100}/16`) on all eight undecimated factors `1 - ζ_8^j t`.
  3. *π obligation before and after:* `V`, `Hπ`, and `PiHexadecimalDisjunctivity` remain **open**; fixed-hole visitation is now kernel-reduced to cofinal avoidance of an `(r, Y)`-uniform `O_I(1)` exceptional list by the single coherent `5`-adic ray `a_r` (`[9, 409, 14159, 342284, ...]`), avoiding the normal-number sparse-zero strength mismatch while leaving eventual-membership exclusion open.
- **Repair or synthesis (Scheduled Cycle 6 Strategy Review)** — Both Carbon (`6ab6c3b8...`) and Astra (`01a2ae32-9332-7b31-9d03-66f713e764e0`, `34,966` tokens, `9m57s`, OpenAI meter `29% → 29%`, credits `31793.4978140000` unchanged) independently concluded that single-anchor coset moment escalation should be suspended because coset averaging cannot select `t = 0` (the least positive `5^{2r-1}`-grid shift is `lcm(5^{k_r}, ord_{D_{N_r, k_r}}(16)) ≥ 5^{k_r} ≫ N_r`). Astra's sparse-zero normal-number observation and fixed-hole Fourier/cutoff joins upgraded the primary reduction from global collision variance (retained as backup) to `O_I(1)` exceptional-direction lists + compatible `5`-adic lifts, while `R~_B` sharpened Carbon's height-barrier diagnosis to `3`-adic twists in `span{A, 4C}` matching finite `{2, 5}`-adic data, and initial acceptance review (`01a2ae64`, `I2`: `∑ c_ℓ^{(A)} (1 - i)^ℓ = 16 - 16i` and `∑ c_ℓ^{(4C)} (1 - i)^ℓ = 32` are both `(101, i - 10)`-units) refined Cycle 7's `25`-decimation plan to pilot the weighted `(A, 4C)` inherited/complementary identity (with finite-boundary terms) before expanding to a 5-model valuation matrix. Across Cycles 4–6, every pre-review/pre-synthesis audit recorded concrete course corrections (`I5` retiring pure top-octave poles in Cycle 4; `I1` exposing active-direction vs. total variance in Cycle 5; `v_5(S_{N_r} - T_r) = -1` confirming mandatory `d ≤ 5^{2r}` truncation and `(A, 4C)` `(101, i - 10)`-unit weights focusing Cycle 7 in Cycle 6).
- **If consulted** — Fresh `gpt-6.3-astra` Strategy Review (`01a2ae32-9332-7b31-9d03-66f713e764e0`) consulted per `docs/meta-proof-plan.md#strategy-review` (`29%` remaining before and after, strictly advisory and separate from acceptance review).
- **Decision** — Update [current M4 priorities](proof-plan.md#current-m4-priorities) to the reconciled Cycles 6–9 portfolio: **Priority 1** `O_I(1)` exceptional lists + compatible `5`-adic lifts (formalized here; suspend further constant tweaks absent an independent complementary-sum property); **Priority 2** pilot the exact weighted inherited/complementary `25`-decimation identities (`P(t) = (1/25)P(t^{25}) + P_{\mathrm{comp}}(t)`, including finite-boundary terms) on `(A, 4C)` first (**Cycle 7 active target**, requiring a quantitative finite-window real-phase constraint before expanding to `A, 4C, F, A_*, A - 4C` or any transcendence Lean work); **Priority 3** height-sensitive classification of local-invariant countermodels (`R_B, R~_B`, Pochhammer/Padé height sensitivity, global vs. finite reflected-zero constraints), keeping the cofinal near-linear collision hypothesis as backup (with the slope-summed first moment as an auxiliary unconditional estimate) and keeping complete-period grid amplification, pure top-octave pole counts, and generic Baker/Ridout tweaks suspended.
- **Review when due** — Independent `gpt-6.3-astra` changed-file acceptance review completed across initial pass (`01a2ae64-d511-7800-8b45-0dfaf72b5fdb`) and four focused rechecks (`01a2ae75-3b7c-7ef3-8c51-f7a21cb1ce2a`, `01a2ae7c-f981-7520-9c0a-4b655c827dc8`, `01a2ae82-0273-7bf3-8a5f-cb88ce6632d6`, `01a2ae85-669e-7041-abb5-ac9925abd932`, strictly separate from advisory Strategy Review `01a2ae32-9332-7b31-9d03-66f713e764e0`; OpenAI meter `24%` remaining at `2026-12-25T18:47:20.721867Z`, credits `31793.4978140000` unchanged): `0` Lean defects across all passes, `12` defects (`D1–D12`) fixed (`0` remaining defects), `7` nonblocking improvements (`I1–I7`) implemented (`I8` optional `r = 3, m = 4` `Test.lean` audit deferred to next audit maintenance), and `Q1–Q2` resolved with `0` remaining questions ([review record](agy-reports/m4-continuation-review.md#independent-astra-changed-file-acceptance-review--cycle-6)); next scheduled Strategy Review and Process Review both due at **cycle 9**.

## 2026-12-25 — M4 meta-proving update: basis-point audits, framing-bias controls, and bounded multi-basis funnel

User-requested meta-proving and roadmap update on `feature/attempt-11-parallel`
from Cycle 5 baseline `1cdb294`. Documentation only: no Lean file, toolchain
pin, definition, or theorem contract was changed, and no mathematical proof
progress on `V`, `Hπ`, or `PiHexadecimalDisjunctivity` is claimed (`V` and M4
remain open; Cycle 5 was the last completed research cycle on `feature/attempt-11-parallel` before merging Cycle 6 commit `865e5ca`, so Cycle 6 is complete and **Research cycle 7** is next, with the next scheduled Strategy Review and Process Review at **cycle 9**).

Updated [AGENTS.md](../AGENTS.md), [meta-proof-plan.md](meta-proof-plan.md),
[proof-plan.md](proof-plan.md), [proof-workflow.md](proof-workflow.md),
[proof-attempt-session-prompt.md](proof-attempt-session-prompt.md),
[session-prompts.md](session-prompts.md), [handoff-template.md](handoff-template.md),
[m4-handoff.md](m4-handoff.md), and [standalone-paper-draft.md](standalone-paper-draft.md)
to adopt:

1. **Root-versus-frame distinction and contract clarity:** Explicit separation
   of BBP-independent root objects (`Real.pi`, hexadecimal cylinders,
   `hexadecimalOrbit Real.pi`, and fixed rational-affine transforms
   `(r : ℝ) * Real.pi + (s : ℝ)` for fixed `r s : ℚ` with `r ≠ 0`, chosen
   outside the interval and threshold quantifiers) from BBP-frame objects
   (`bbpRecurrence`, `bbpPartialSum`, `R_{N,k}`), clarifying that logical
   equivalence (`T ↔ V`) does not guarantee equal proof-search tractability and
   that non-BBP routes establishing late open-interval visits of
   `Int.fract ((16 : ℝ) ^ n * Real.pi)` (or such a fixed rational-affine
   transform) are in scope for M4 (leaving M5 final conjecture assembly separate).
2. **Level 2.5 Basis-Point Audits & framing-bias circuit breakers:** Five-coordinate
   defining menu of `π`, clean-room orthogonal-basis scout prompts (withholding
   BBP files/definitions initially before restoring full history at `Gate 2`–`Gate 3`),
   Frame-Artifact vs. True-Impostor countermodel diagnosis, terminology hygiene,
   and non-defensive evaluation of outside-frame proposals.
3. **Provisional `K = 2` Core + Scout portfolio pilot, `Gate 0`–`Gate 3` cost
   funnel, and symmetric route-stopping criteria:** Provisional ~80/20 split
   evaluated at the Cycle 9 process review (at most one active helper/reviewer,
   `K = 3` only for a one-cycle `Gate 0`–`Gate 1` scout tournament), mandatory
   `Gate 0` (distinguishing target-domain counterexamples, frame countermodels,
   and cross-domain period analogues) → `Gate 1` (exact-arithmetic scale & slack
   `Δ` probe comparing `ord_{q_{n,odd}}(16)` and `2`-adic preperiod `⌈a_n / 4⌉`
   of reduced `p_n / (2^(a_n) * q_{n,odd})` against the usable shift window
   within the target interval's interior error margin, no Lean) → `Gate 2`
   (exploratory adversarial paper bridge leaving at most one—including zero—non-conjunctive,
   non-reformulative obligation with new `π` leverage, distinguishing a
   visitation bridge from a weaker `π` benchmark and never replacing mandatory
   changed-file review) screening before `Gate 3` Lean investment (preserving
   independent changed-file acceptance review on all committed artifacts from
   any gate), ranked non-BBP scout queue (`(S1)` Padé/Beukers Wronskian families
   incl. `ℚ(i)/ℚ(ζ_8)` contours, `(S2)` multi-radix `× 16, × p` coupling, `(S3)`
   differential–Mahler / hybrid `exp`–Mahler), and four symmetric
   stopping/demotion triggers (`Δ < 0` permanent retirement, representation
   impostor seal suspending the sealed route immediately, `R_same = 3`
   premise-renaming stall freezing/demoting the incumbent and promoting an
   eligible unrefuted scout if available, and in-scope `Gate 2` dominance
   crossover promoting the Scout to Primary within M4 while retaining the
   outgoing route as Scout only if unsealed/eligible, flagged on the Frame Card)
   removing sunk-cost immunity from BBP while retaining checked modules under
   normal build/audit validation.
4. **Asynchronous human outside-the-frame check-ins & deferred paper backlog:**
   Non-blocking five-line plain-English Frame Card (everyday plain language with
   no project-defined Lean names, internal variable/label codes, or unexplained
   specialist terminology) templated in
   [handoff-template.md](handoff-template.md) and populated at the top of
   [m4-handoff.md](m4-handoff.md), natural check-in touchpoints, five
   outside-the-frame red-team questions, and the deferred barrier-filter /
   Basis-Point Audit paper and companion Lean artifact plan in
   [standalone-paper-draft.md](standalone-paper-draft.md#deferred-publication-and-companion-artifact-plan).

Validation & independent Astra acceptance review: `39` offline process unit
tests, `121`-file `tools/check_docs.py`, working and staged `git diff --check`,
and protected-file preservation checks all passed. Independent read-only
`gpt-6.3-astra` acceptance review completed across four passes
(`01a2af2a-6228-7bc3-aff0-6d5689bbc9fa`, `01a2af31-989e-7b30-ab82-76f1424d16f3`,
`01a2af35-cea8-7803-a92c-63da8a4dcd41`, `01a2af39-038c-7f43-8205-37ffe1448ab2`;
OpenAI meter `21% → 20%` remaining across the review window at
`2026-12-25T22:02:28.146272Z`, `credit_balance = 31793.4978140000` unchanged):
`5` documentation defects (`D1–D5`) resolved (`0` remaining defects), `7`
nonblocking improvements (`I1–I7`) implemented (`0` deferred), and `Q1`
resolved with `0` remaining questions
([review record](agy-reports/m4-continuation-review.md#meta-proving--basis-audit-update--2026-12-25)).
Published `b56f6ffc1004727407a8243089b65307eabddf7f` on `origin/feature/attempt-11-parallel`.

## 2026-12-25 — M4 orthogonal scout breakdown note (`docs/m4-non-bbp-candidate-bases.md`)

Follow-up documentation note from baseline `b56f6ff` preserving the full
mathematical breakdown, prioritization rationale, known boundary exclusions, and
`Gate 0`–`Gate 1` screening specifications for the orthogonal non-BBP candidate
bases `((S1)–(S3))` in [m4-non-bbp-candidate-bases.md](m4-non-bbp-candidate-bases.md),
linked from [proof-plan.md](proof-plan.md#current-m4-priorities),
[meta-proof-plan.md](meta-proof-plan.md#basis-point-audits-and-bounded-multi-basis-exploration),
and [m4-handoff.md](m4-handoff.md). Records: (1) how `(S1)` non-BBP period
integrals and Padé/Beukers/Wronskian families for fixed `θ = (r : ℝ) * π + (s : ℝ)`
(`r, s ∈ ℚ, r ≠ 0`) differ from BBP-series Padé approximants
([m4-pade-residues.md](m4-pade-residues.md)), distinguishing projective
non-collapse (`gcd(A_n, B_n) ∣ |W_n|`) from quantitative cell/collision
dispersion (`ratHexNearCollisionCount`) on the certified post-preperiod shift
window `J_n(η) = {⌈a_n/4⌉, ..., T_n(η)}` (`A_n ≠ 0`) and folding
`ℚ(i) / ℚ(ζ_8)` contour splitting inside `(S1)` rather than standalone (noting
the specific Gaussian norm-5 dynamical observations in
[Prop. 3.1](m4-non-shadow-obstructions.md#33-exact-non-binary-algebraic-integer-bbp-formulas-for-pi-norm-5-and-norm-13));
(2) why `(S2)` multi-radix topological coupling selects `× p`-invariance of the
circle hexadecimal accumulation set `Ω_16(π) ⊆ ℝ/ℤ` itself (retaining
integer-carry and coprime-cofactor obstacles such as `D_N` when `D_N > 1` in
`Q_N = 5^(2r+k) D_N`, while noting that marginal non-power-of-`2` cross-base
normality and Shmerkin–Wu dimension bounds used alone are retired in
[m4-non-shadow-obstructions.md](m4-non-shadow-obstructions.md#32-base-independence-and-nonlinear-image-normality-barriers));
and (3) why `(S3)` strictly separates `2`-automatic (`16`-automatic) numbers
from the larger `2`-Mahler value class `𝓜_2` (e.g., `√2/2 ∈ 𝓜_2` via `f(z) = z`)
and from non-`2^r`-uniform substitutions or general `X_w`, distinguishing
genuine weaker consequences of disjunctivity (non-`2`-automaticity and
`{0, F}`-tail exclusions toward `δ = 1/16`, equivalent for irrational `π` to
infinitely many hex digits outside `{0, F}`) from the separate stronger target
`π ∉ 𝓜_2`. Zero Lean changes and zero proof progress claimed (`V`, `Hπ`, M4,
and `PiHexadecimalDisjunctivity` remain open; Cycle 5 was the last
completed research cycle on `feature/attempt-11-parallel` before merging Cycle 6 commit `865e5ca`, so Cycle 6 is complete and Cycle 7 is next, with the next scheduled Strategy Review and Process Review at Cycle 9).

**Validation & independent acceptance review:** `uv run --locked --offline python -m unittest discover -s tests -v` (`39` tests OK), `uv run --locked --offline python tools/check_docs.py` (`122` tracked Markdown files OK), and `git diff --check` / `git diff --cached --check` passed. Independent read-only ChatGPT Astra `gpt-6.3-astra` changed-file review completed across four passes (`01a2af46-5fa7-7f72-8033-c07b725a13d7`, `01a2af4c-db6c-7e93-adf5-352b4dccf0c7`, `01a2af55-1bd4-7fb1-90dc-18e149e48c41`, `01a2af63-3d3c-7560-a7f7-44db51d02ad2`; OpenAI meter `19% → 18%` remaining across the `reset_at = 2026-12-27T00:55:01Z` segment through `2026-12-25T22:46:36.241937Z`, followed at `2026-12-25T22:49:34.182550Z` by a rolling `604800`s endpoint window at `100%` remaining with `available_resets = 1`, `confirmed_reset_uses = 3`, and `credit_balance = 31793.4978140000` unchanged): `9` documentation defects (`D1–D9`) fixed (`0` remaining defects), `8` nonblocking improvements (`I1–I8`) implemented (`0` deferred), and `4` questions (`Q1–Q4`) resolved (`0` remaining questions) ([review record](agy-reports/m4-continuation-review.md#orthogonal-non-bbp-candidate-bases-breakdown-note--2026-12-25)).

## 2026-12-25 — README current-state and multi-gate countermodel filter overview

Updated [README.md](../README.md) from baseline `1e58c5c` to bring the top-level
inventory, active M4 frontier, directory map, and repository guide current with
Cycle 6 (`62` modules under `PiDisjunctivity/`, `36,429` LOC, `378` `#print axioms`
guards in [Test.lean](../Test.lean), `39` offline process unit tests) and added
an overview of the two-layer pre-formalization screening architecture
(4-Gate Countermodel Filter + Level `2.5` Basis-Point Audits & `Gate 0`–`Gate 3`
funnel) with direct links to the checked Lean countermodel, rigidity-collapse,
and discriminator modules (`V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity`
remain open; no formal filter paper or `BarrierGates.lean` wrapper exists yet).
Validated with `39` unit tests, `123`-file `tools/check_docs.py`, and
`git diff --check` / `git diff --cached --check`. Independent read-only ChatGPT
Astra `gpt-6.3-astra` changed-file review completed across three passes
(`01a2af92-6071-7db1-92ba-e4a2567de9f1`, `01a2af97-b3f1-7ce0-a5e3-2d6b3cd33538`,
`01a2af9c-572c-7741-8f8f-3bd5d7b0901c`; OpenAI meter `98% → 97%` remaining on
window `reset_at = 2027-01-01T22:58:06.000000Z` at
`2026-12-25T23:51:52.555914Z`, `credit_balance = 31793.4978140000` unchanged):
`6` documentation defects (`D1–D6`) fixed (`0` remaining defects), `6`
nonblocking improvements (`I1–I6`) implemented (`0` deferred), and `3`
questions (`Q1–Q3`) resolved (`0` remaining questions)
([review record](agy-reports/m4-continuation-review.md#readme-current-state-and-multi-gate-filter-summary-update--2026-12-25)).

## 2026-12-25 — Standalone pre-compiled multi-gate filter and Basis-Point Audit briefing

Added [multi-gate-filter-briefing.md](multi-gate-filter-briefing.md) (linked from
[README.md](../README.md), [standalone-paper-draft.md](standalone-paper-draft.md),
and [m4-handoff.md](m4-handoff.md)) from baseline `35a4e30` as a self-contained
reader-facing technical briefing covering the 4-Gate Countermodel Filter
(`Gates 1–4` with selected kernel-checked Lean 4 declarations and hypotheses),
worked pre-formalization eliminations and partial-separator diagnostics
(Walkthroughs A–D), Level `2.5` Basis-Point Audits and the `Gate 0`–`Gate 3`
scout escalation funnel, and intended design adaptations for open-problem
formalization projects (`V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain
open; the formal methodology paper and `BarrierGates.lean` wrapper remain
deferred). Validated with `39` unit tests, `124`-file `tools/check_docs.py`, and
`git diff --check` / `git diff --cached --check`. Independent read-only ChatGPT
Astra `gpt-6.3-astra` changed-file review completed across three passes
(`01a2afa8-8a95-7a90-8768-b65c7c3b692d`, `01a2afaf-d227-7100-9e6a-7e7a6c7a864d`,
`01a2afb5-3d4a-7251-9d2d-f9201e05e119`; OpenAI meter `97% → 96%` remaining on
window `reset_at = 2027-01-01T22:58:06.000000Z` at
`2026-12-26T00:18:35.748821Z`, `credit_balance = 31793.4978140000` unchanged):
`7` documentation defects (`D1–D7`) fixed (`0` remaining defects), `6`
nonblocking improvements (`I1–I6`) implemented (`1` nonblocking improvement
`I7` deferred with recorded rationale), and `2` evidence questions (`Q1–Q2`)
resolved (`0` remaining questions)
([review record](agy-reports/m4-continuation-review.md#standalone-multi-gate-filter--basis-point-audit-briefing--2026-12-25)).

## Research cycle 7 · 2026-12-25 · Weighted `(A, 4 C)` `5^(2s)`-decimation bounds, two-order `5`-adic height rigidity, and linear-precision twist obstruction

- **Before** — Cycle 6 (`865e5ca`, `ExceptionalDirectionLift.lean`) reduced `V` to cofinal non-membership of `bbpPrimaryDir r` (`a_r`) in the `(r, Y)`-uniform `O_I(1)` exceptional list of `Y_r = R_{N_r, k_r} - a_r / 5^{2r}` and showed that `25`-decimation separates `101 ∣ (8191^2 + 1)` from `{2, 3, 5}`-supported undecimated norms while leaving both `A` (`16 - 16i`) and `4 C` (`32`) as `(101, i - 10)`-units at `j = 1`, and exhibited the single-scale `7`-pole twist `R~_{200000} = 4 C + 3^{-200000}(A - 4 C)` matching `a_1..a_3 = [9, 409, 14159]` while failing `(1/4, 1/2)` visitation at `r = 3`. `V`, `Hπ`, and `PiHexadecimalDisjunctivity` remained open.
- **Choice** — Rolled out `m4/bbp-5adic` from `ce37b5a`, recorded Carbon's pre-consultation provisional assessment (`cycle7_carbon_provisional.md`, SHA-256 `66733c1b...`), consulted independent `gpt-6.3-astra` exploration (`01a2ae8d-e06b-7ac1-95fc-d59c7dca2639`) on the Priority 2 weighted `(A, 4 C)` `5^(2s)`-decimation pilot and next phase/height mechanism, and synthesized both into `PiDisjunctivity/BBP/TwoOrderHeightRigidity.lean` (`4` `@[expose]` defs + `17` public theorems, zero `WeylDifferencing` modules in its `15`-module transitive project closure) and exact rational checker `/tmp/pi-m4-cycle7-rigidity-20261225/checker.py` (instead of immediately building a 5-model logarithmic valuation matrix or generic Baker–Matveev formalization before testing recombination).
- **Test** — Pass on Priority 2 only if the weighted inherited + complementary `5^(2s)`-decimation identities yield a quantitative finite-window real-phase constraint at scale `L_r = ⌊N_r / 5⌋` surviving `4 C` cancellation and `R~_B` (otherwise suspend the 5-model valuation matrix and transcendence Lean work per the Cycle 6 gate); test on Priority 3 whether two window-accurate acceleration orders `(k_-(r), k_+(r)) = (34, 35) · 5^{2r-4}` yield a `ℚ_5`-invertible two-order determinant of exact valuation `v_5(Δ_r) = 1` (`Δ_r / 5 ∈ ℤ_{(5)}^×`) on `span{4 C, A - 4 C}` eliminating `5`-integral two-order-matching twists under `2 H < 5^{s-1}` while testing linear-precision (`mod 5^{2r+1}`) normalized-measurement growing-height twists `R~_{B_r}` (`B_r = 4 · 5^{2r-1}`).
- **After** — [Mathematical owner](m4-two-order-height-rigidity.md).
  1. *Kernel-checked Lean module (`PiDisjunctivity/BBP/TwoOrderHeightRigidity.lean`, `2,820` LOC, `4` `@[expose]` defs + `17` public theorems + `42` private helpers, zero `WeylDifferencing` modules across its `15`-module transitive project closure, `17` full-type checks, `7` concrete boundary/theorem-instantiating checks + Cycle 6 `I8` `r = 3, L = 390, (1/8, 7/8), m = 4` `card ≤ 1982` rounded integer bound, and `17` `#print axioms` guards in `Test.lean` = `395` repo-wide, all `[propext, Classical.choice, Quot.sound]`):* `integral_sixteen_mul_nullBBPKernel_Icc` and `integral_bbpKernel_eq_half_nullBBPKernel_add_arctan` prove `∫_0^y 16 · nullBBPKernel = 4 log((2 - y^2)/(y^2 - 2y + 2))` (`= 0` at `y = 1`) and `∫_0^y K_A = (1/2) ∫_0^y 16 · nullBBPKernel + 4 arctan(y / (2 - y))` on `[0, 1]`; `bbpAnchor5_comp`, `bbpDecimatedCutoffRat_zero`, `bbpDecimatedCutoffRat_self`, `abs_bbpDecimatedCutoff_sub_integral_le`, and `abs_bbpComplementaryCutoff_sub_pi_sub_integral_le` prove `N_r = 5^{2s} N_{r-s} + N_s` and bound actual BBP's inherited (`≤ (8 / 5^{2r}) 16^{-3 N_s}`, exponential in `N_s` and super-exponential in `s`) and complementary (`≤ (68/15)/5^{2r} + (8 / 5^{2r}) 16^{-3 N_s}`) finite-cutoff `5^(2s)`-decimation errors (`1 ≤ s ≤ r`); `bbpTwoOrder_window_bounds`, `fiveAdicShadowMeas_bbp_eq`, `fiveAdicShadowMeas_bbp_eq_add`, `not_five_dvd_twoOrderDet_div_five`, `twoOrder_coeff_congruence_of_meas_congruence`, and `twoOrder_eq_bbp_of_height_lt` prove `2 k_± ≤ N_r + 1`, `16^{L_r} (4/15)^{k_± + 1} ≤ (4/15)(3/5)^{5^{2r-4}}`, exact determinant valuation `v_5(Δ_r) = 1` (`¬ 5 ∣ Δ_r.den ∧ 5 ∣ Δ_r.num ∧ ¬ 25 ∣ Δ_r.num`, `r ≥ 2`), `(u - 1, w - 1)` divisibility by `(5^s, 5^{s-1})` for `5`-integral `(u, w)` matching normalized `fiveAdicShadowMeas` of `A` mod `5^s` at **both** `k_-` and `k_+`, and unique coefficient recovery `u = 1 ∧ w = 1` when reduced numerator/denominator heights also satisfy `2 H < 5^{s-1}`; and `growingTwist_shadowMeas_congruence`, `growingTwist_accelShadow_window_lt_quarter`, `growingTwist_window_not_mem_Ioo_quarter_threeQuarters`, and `nullBBPAccelShadowRat_step_zero_neg` prove all-order `mod 5^{2r+1}` normalized-measurement indistinguishability paired with `|16^i R_{N_r, k_r}| < 1/4` (`∉ (1/4, 3/4)` across `0 ≤ i < L_r`, `r ≥ 2`) on `4 C + 3^{-4 · 5^{2r-1}}(A - 4 C)` plus `R_{N, 1}^{(4C)} - R_{N, 0}^{(4C)} = 4 C(N)/15 < 0` (`N ≥ 1`).
  2. *Exact rational diagnostics (`/tmp/pi-m4-cycle7-rigidity-20261225/checker_v5.py`, SHA-256 `8cb3e1ed58686346ed54232c0efe92f376e9f7be4e801b0df3a255f07faab948`, receipt `/tmp/pi-m4-cycle7-rigidity-20261225/receipt_v5.txt` SHA-256 `f0d1682dc6bcc4d9d6bb858d33e9724dbbc7c576f5a7d4cd0bae4174eadfdf33`, embedded verbatim in [m4-two-order-height-rigidity.md](m4-two-order-height-rigidity.md#4-reproducible-exact-rational-checker-and-execution-receipt), exit `0`, fail-closed on `python3 -O`):* Verifies exact `ℚ(i, √2)` Fourier weights `W_0..W_7` across `A, 4 C, A - 4 C` (`W_2 = W_3 = W_5 = W_6 = 0`) and `< 10^{-60}` rational alternating-series bracket overlaps on **both** `A` and `4 C` at `s = 1` (`arctan(1/8191)`, `log(33554431/33546241)` with `33546241 = 101 · 332141`); certifies **both endpoints** of the negative inherited-error ratio inside `(1/20, 1/3)` and the paper two-sided complementary scale `2.79/5^{2r} < E_{\mathrm{comp}}(r, s) < 4.54/5^{2r}` across all `1 ≤ s ≤ r ≤ 3`; verifies column-scaled modulo-`5` rows `(F_k(4C) mod 5, (F_k(D)/5) mod 5) = [(4, 2), (4, 4)]` (`r = 2`) and `[(4, 3), (4, 4)]` (`r = 3`), `v_5(Δ_r) = 1`, `A_*` modulo-`5` rejection (`0 ≠ 4`), unique `(1, 1)` match across all `153^2 = 23,409` reduced `5`-integral rational pairs of height `H ≤ 12` at `s = 3`, and adjacent-height `H = 13` sharpness at `(1, -12/13)` (`I2`); verifies `B_2 = 500` (`< 10^{-5}`, `v_3(den) = 543 = B_2 + 43`, negative step `0` at `N_2 = 78`, separate cutoff `a_2 = 409`) and `B_3 = 12,500` (`< 10^{-90}`, `v_3(den) = 13,479 = B_3 + 979`, negative step `0` at `N_3 = 1953`, separate cutoff `a_3 = 14159`) in Pass 4a alongside `1 ≤ N ≤ 50` step-`0` sign separation on `A` (`> 0`) vs. `4 C` (`< 0`, `N = 0` `Nat.sub` saturation `-47/15`) in Pass 4b; and in Pass 4c verifies `no5(den(S_n^{(A)})) ∣ U_{N_r}` across all `79` prefixes (`U_{78}`, `663` bits) and all `1,954` prefixes (`U_{1953}`, `16,867` bits), plus `5 ≤ δ_r = 5 t_r / U_{N_r} < 10` (`X_0 ≠ S_{N_r}^{(A)}`, `δ_3 ≠ 16^{1875} δ_2`), `D_A, D_X ∣ 3^k U_{N_r}`, `5^{2r}(15/16)^k X_k ≡ F_k(S^{(A)}; r) mod 5^{2r+1}`, and translated step equality `X_{k+1} - X_k = R_{N_r, k+1}^{(A)} - R_{N_r, k}^{(A)}` across all `79` orders/`78` steps at `r = 2` and sampled orders `[0, 850, 875, 976]`/steps `[0, 975]` at `r = 3`, with `max_{i < L_r} |16^i(X_{k_r} - J_r)| < 1/4`.
  3. *π obligation before and after:* `V`, `Hπ`, and `PiHexadecimalDisjunctivity` remain **open**; Priority 2's logarithmic valuation-matrix route is suspended (paper logarithmic null cancellation + two-sided `Θ(5^{-2r})` complementary boundary scale blowing up as `16^{L_r} / 5^{2r}`), while all `5`-integral `(u, w)` twists in `span{4 C, A - 4 C}` matching both normalized measurements mod `5^s` with `2 H < 5^{s-1}` are now kernel-eliminated (`Traction-Ladder Rung 1` countermodel-class elimination on `fiveAdicShadowMeas`, leaving real-phase selection of `Y_r` open at `R_same = 1` relative to Cycle 6).
- **Repair or synthesis** — Carbon's pre-consultation assessment (`66733c1b...`) and Astra's independent exploration (`01a2ae8d-e06b-7ac1-95fc-d59c7dca2639`) converged independently on suspending the 5-model logarithmic valuation matrix and transcendence formalization; synthesizing Carbon's two-kernel integral split + actual-BBP finite-cutoff bounds and `N ≥ 1` step-`0` Pochhammer sign theorem with Astra's `(34, 35) · 5^{2r-4}` Lucas-compressed two-order determinant and `B_r = 4 · 5^{2r-1}` linear-precision twist produced a single self-contained `WeylDifferencing`-free module. Initial acceptance review (`01a2b02f-3abc-7ab0-8987-ceb1aafda024`) flagged the missing `3^k` and common-denominator accounting in `Q1` and supplied `I1` (`X_k = J + p_k / (5^{2r+k} · 3^{3 N_r})`), and Focused Recheck 1 (`01a2b040-3cd6-7f42-b496-ccb27dfac166`) supplied the explicit common-denominator support bound `D_{N_r, k}^{(A)} ∣ 3^k U_{N_r}` (`log U_N = 6N + o(N)`, `log D_{N_r, k}^{(A)} ≤ (6 + (log 3)/2) N_r + o(N_r)`, `D7`) plus the stronger Pochhammer-step-preserving common translation `X_k = R_{N_r, k}^{(A)} + 5 t_r / U_{N_r}` (`I5`), narrowing Cycle 8 directly to initial-prefix pinning (`X_0 = S_{N_r}^{(A)}`) and cross-anchor shift coupling.
- **If consulted** — Pre-recorded Carbon provisional assessment (`66733c1b...`), then consulted read-only `gpt-6.3-astra` exploration (`01a2ae8d-e06b-7ac1-95fc-d59c7dca2639` on the closed `2026-12-27T00:55:01Z` segment; fresh resumption baseline on `m4/bbp-5adic` at `2026-12-26T00:57:43.125941Z` showed `95%` remaining on `reset_at = 2027-01-01T22:58:06.000000Z`, `credit_balance = 31793.4978140000` unchanged).
- **Decision** — Suspend Priority 2's 5-model logarithmic valuation matrix and transcendence formalization in [current M4 priorities](proof-plan.md#current-m4-priorities) (reopening only upon an independent complementary-phase or inherited/complementary correlation estimate), retire aggregate cofactor-height/step-sign (`I1`) and unpinned single-anchor Pochhammer-difference (`I5`) criteria, and execute **Research cycle 8** on Priority 3's bounded initial-prefix + cross-anchor coupling paper test (`R_same = 1`, `Traction-Ladder Rung 1`, `I8`): test on paper and exact arithmetic first whether initial-prefix pinning (`X_0 = S_{N_r}^{(A)}`) + cross-anchor shift coupling (`S_{N+1} = 16 S_N + A(N+1)` / `N_{r+1} = 25 N_r + 3`) yields (a) a usable fractional-phase or exponential-sum estimate on `fract(16^i R_{N_r, k_r}^{(A)})` / `A_h(a_r)`, (b) a CRT carry-freedom counterexample to a precisely specified relaxation/projection of those couplings, or (c) exact-reconstruction saturation collapsing only to `R_{N_r, k}^{(A)}` / `A(m)` without bounding `dist(16^i R_{N_r, k_r}^{(A)}, ℤ)` (suspending Priority 3 under the strategy gate on (b)/(c), without claiming general impossibility, ahead of the scheduled **Cycle 9 Strategy Review, Level 2.5 Basis-Point Audit & `(S1)` clean-room scout, and Process Review**).
- **Review when due** — Independent read-only `gpt-6.3-astra` changed-file acceptance review completed across initial pass (`01a2b02f-3abc-7ab0-8987-ceb1aafda024`) and five focused rechecks (`01a2b040-3cd6-7f42-b496-ccb27dfac166`, `01a2b04b-17f0-7230-94b2-7b3ed56888c2`, `01a2b053-ef21-7df2-80b2-611d1cc88f3b`, `01a2b058-ff61-7831-83c1-b2b0891ea9d1`, `01a2b05e-ab53-7af1-85c2-3a5c9605a73d`, strictly separate from advisory exploration `01a2ae8d-e06b-7ac1-95fc-d59c7dca2639`; OpenAI meter `95% → 91%` remaining at `2026-12-26T03:24:06.479623Z` on window `reset_at = 2027-01-01T22:58:06.000000Z`, `credit_balance = 31793.4978140000` unchanged): `0` Lean defects, `14` documentation/checker defects (`D1–D14`) fixed (`0` remaining defects), `11` nonblocking improvements (`I1–I11`) implemented (`0` deferred), and `2` evidence questions (`Q1–Q2`) resolved (`0` remaining questions) ([review record](agy-reports/m4-continuation-review.md#independent-astra-changed-file-acceptance-review--cycle-7)); scheduled Strategy Review, Level 2.5 Basis-Point Audit, and Process Review due at **cycle 9** (or earlier on `R_same ≥ 2`).

## Research cycle 8 · 2026-12-26 · Cross-anchor shift/order tautology, homogeneous kernel reconstruction, and single-series global multi-anchor block-steering obstruction

- **Before** — Cycle 7 (`1c39dc2`, `TwoOrderHeightRigidity.lean`) suspended Priority 2's logarithmic valuation-matrix route, proved conditional bounded-height two-order `5`-adic uniqueness on `span{4 C, A - 4 C}` (`2 H < 5^{s-1}` for `5`-integral `(u, w)` matching actual BBP on both normalized order-`(k_-, k_+)` measurements mod `5^s`), and exhibited on paper both `D_{N_r, k}^{(A)} ∣ 3^k U_{N_r}` (`log U_N = 6N + o(N)`) and the bounded nonzero single-anchor difference-preserving rational translation `X_k = R_{N_r, k}^{(A)} + 5 t_r / U_{N_r}` (`5 ≤ δ_r < 10`, `I5`/`D12`) matching every single-anchor Pochhammer step, all-order `mod 5^{2r+1}` congruences, exact `5`-exponent `2r + k`, and `D_X ∣ 3^k U_{N_r}` while violating initial-prefix pinning `X_0 = S_{N_r}^{(A)}` and global cross-anchor shift coupling. `V`, `Hπ`, and `PiHexadecimalDisjunctivity` remained open.
- **Choice** — Recorded Carbon's pre-consultation provisional analysis (`cycle8_carbon_provisional.md`, SHA-256 `3367d20628dd432b9ed3bf0c53a1881085470a5e7231e4006d6e2686c097e734`), consulted a neutral independent read-only `gpt-6.3-astra` exploration (`01a2b06d-14ac-70f3-abd6-104a579361b2`) on Outcomes `(a)`–`(c)` of the initial-prefix + cross-anchor shift-coupling test (`I8`), verified exact rational arithmetic across `r = 2, 3` first (`/tmp/pi-m4-cycle8-crossanchor-20261226/checker.py`, SHA-256 `a32decd5545c684c5e5fb81479e205bb6b57a1fd72245a95ab9220bb1bb0ff91`, receipt SHA-256 `8637fbf93a0123a6154e4f228bbbd002f6655e667943d93193b0d929b0b8ab59`), and formalized both Outcomes `(c)` and `(b)` (together with Cycle 7's paper `D_{N, k}^{(A)} ∣ 3^k U_N` envelope) in `PiDisjunctivity/BBP/CrossAnchorObstruction.lean` (`14` `@[expose]` defs + `18` public theorems, zero `WeylDifferencing` modules in its `16`-module transitive project closure).
- **Test** — Distinguish literal anchor-prefix pinning `X_0 = S_{N_r}^{(A)}` (with actual BBP recurrence `S_{n+1}^{(A)} = 16 S_n^{(A)} + A(n + 1)`) from the coherent single-series global relaxation `S'_0 = S_0^{(A)} = 47/15`, `S'_{n+1} = 16 S'_n + M(n + 1)`, `X_0 = S'_{N_r}` across `N_r = (5^{2r} - 1)/8` for **one** series `∑_{m=0}^∞ M(m) 16^{-m}`, and test whether these couplings yield (a) a usable fractional-phase or Fourier non-coherence bound on `fract(16^i R_{N_r, k_r}^{(A)})`, (b) a single global positive rational series refuting the coherent single-series relaxation (`0 ≤ k < N_r - 2 L_r` Pochhammer steps covering every `2 k ≤ N_r + 1` admissible for the shadow estimate, all-order `mod 5^{2r+1}` measurement-difference congruences, cutoff directions `bbpPrimaryDir r`, and `D' ∣ 3^k U_{N_r}` across all `r ≥ 2`) while avoiding `(1/16, 15/16)` across every `[N_r, N_r + L_r)` window, or (c) exact algebraic reconstruction of `R_{N_r, k_r}^{(A)}`, `S_n^{(A)}`, or `A(m)` with zero bound on `dist(16^i R_{N_r, k_r}^{(A)}, ℤ)` (suspending Priority 3 on `(b)`/`(c)` under the Cycle 7 strategy gate).
- **After** — [Mathematical owner](m4-cross-anchor-obstruction.md).
  1. *Kernel-checked Lean module (`PiDisjunctivity/BBP/CrossAnchorObstruction.lean`, `3,363` LOC, `14` `@[expose]` defs + `18` public theorems + `5` private defs + `73` private lemmas with `0` dead helpers, zero `WeylDifferencing` modules across its `16`-module transitive project closure, `14` `rfl` checks, `18` full-type checks, concrete `N = 0, 1, 2`, `L = 0, 15`, `k = N = 3`, `r = 2`, discriminating `r = 3` `75,855`-collision, `≤ 1/H` equality-threshold, and non-coprime-moduli `solvePrefixLcm` boundary checks, and `18` `#print axioms` guards in `Test.lean` = `413` repo-wide, all `[propext, Classical.choice, Quot.sound]`):* **Outcome `(c)`:** (alongside paper order-`k_r` telescoping `X_{k_r} = R_{N_r, k_r}^{(A)}` under literal `X_0 = S_{N_r}^{(A)}` + steps `0 ≤ k < k_r`) `seqAccelShadowRat_succ_sub_sixteen_mul` proves `R_S(N + 1, k) - 16 R_S(N, k) = 15(R_S(N + 1, k + 1) - R_S(N + 1, k))` for all `S, N, k` (including `Nat.sub` saturation); `seqAccelShadowRat_step_zero_eq`, `seqAccelShadowRat_steps_eq_iff_hom_shift`, `seqPrefix_eq_bbp_of_all_steps_and_init`, and `ratFunc_eq_bbpCoeffRat_of_cofinal_step_zero` prove `1D` homogeneous kernel equivalence (`S_1(n) - S_2(n) = 16^n(S_1(0) - S_2(0))` on `n ≤ N`), exact BBP prefix reconstruction under `S(0) = 47/15` + all `N` steps, and fixed-degree `P(m)/Q(m)` (`Q(m) ≠ 0`) uniqueness from cofinal `N ≥ 1` step-`0` agreement. **Envelope & PNT-free block bounds:** `bbpAccelShadowRat_oddCofactor_dvd_commonLcm` proves `no5(den(R_{N, k}^{(A)})) ∣ 3^k U_N` (`k ≤ N`); `bbpBlockFiveFiveLcm_dvd_commonLcm` proves `B_L ∣ U_N` (`2 L ≤ N`); and `sixteen_pow_lt_two_mul_bbpBlockFiveFiveLcm` (`∀ L`) plus `bbpBlockFiveFiveLcm_gt_window_scale` (`145 · 16^L < B_L ∧ 8 L · 16^L < B_L` for `L ≥ 15`) prove PNT-free partial-fraction LCM bounds on `[L, 2 L]`. **Outcome `(b)`:** recursively steering on disjoint blocks `[L_r, 2 L_r]` (`2 L_r < N_r - k_r < N_r < 5 N_r = L_{r+1}`) constructs **one single global computable sequence** `globalCrossAnchorCoeff` (with convergent sum `globalCrossAnchorReal`, `hasSum_globalCrossAnchorCoeff`) satisfying `M(0) = A(0) = 47/15`, `0 < M(m) < 14`, `N ≥ 1` step-`0` positivity, and `M(L_r) ≥ A(L_r) + 5` (`∀ r ≥ 2`, `globalCrossAnchorCoeff_bounds_and_ne_bbp`, so `S'_{N_r} - S_{N_r}^{(A)} ≥ 5 · 16^{N_r - L_r} > 0`), exact BBP Pochhammer steps across `0 ≤ k < N_r - 2 L_r` (`globalCrossAnchor_pochhammer_steps_eq`), all-order `mod 5^{2r+1}` measurement-difference congruences + `seqPrimaryDir globalCrossAnchorCoeff r = bbpPrimaryDir r` (`∀ r, k : ℕ`, `globalCrossAnchor_shadowMeas_congruence_and_primaryDir`), exact `5^{2r+k} D'` denominator with `D'.Coprime 10 ∧ D' ∣ 3^k U_{N_r}` (`1 ≤ r, k ≤ N_r`, `globalCrossAnchor_den_decomposition5`), Fourier coherence `‖A_h - 1‖ ≤ 7 |h| / (4350 L_r)` (`globalCrossAnchor_windowExpSum_sub_one_le`), and simultaneous `(1/16, 15/16)` avoidance across `0 ≤ i < L_r` at **every** `r ≥ 2` for both `R'_{N_r, k_r}` (`ratHexNearCollisionCount = L_r(L_r - 1)/2`, `bbpPrimaryDir r` exceptional for `(1/4, 3/4)`, `globalCrossAnchor_shadow_window_avoidance_and_collisions`) and `globalCrossAnchorReal` (`globalCrossAnchorReal_window_not_mem_Ioo`).
  2. *Post-review revalidated exact rational diagnostics (`/tmp/pi-m4-cycle8-crossanchor-20261226/checker_v3.py`, SHA-256 `c09214c468c6ffd07b58207c405091b929eae04e180192b10b0f985d9f6235c2`, receipt `/tmp/pi-m4-cycle8-crossanchor-20261226/receipt_v3.txt` SHA-256 `3e4986f9e5e88971beb49deab7955ae93873238be973583df7da744d5c14c246`, embedded verbatim in [m4-cross-anchor-obstruction.md](m4-cross-anchor-obstruction.md#5-reproducible-bounded-exact-rational-checker-and-execution-receipt), exit `0`, fail-closed on `python3 -O`; superseding initial `checker.py` `a32decd5...` and `checker_v2.py` `4a14431d...`):* Replicates Mathlib's `Nat.xgcdAux` / `solvePrefixLcm` identically (`[7, 5, 4]` on non-coprime moduli `[6, 9, 15]`) and weak-inequality `≤ 1/H` `ratHexNearCollisionCount` (`R = 1/240, H = 16`); verifies Pass 1 shift/order tautology (`0 ≤ N ≤ 25, 0 ≤ k ≤ N + 2`), `1D` `span{16^n}` kernel, and order-`⌊N/2⌋` telescoping (`1 ≤ N ≤ 20`); Pass 2 AP partial-fraction identity, `2 B_L > 16^L` (`0 ≤ L ≤ 40`), `B_L > max(145, 8 L) 16^L`, and Fourier majorant `< 7 / (4350 L)` (`15 ≤ L ≤ 40` and `L_3 = 390`, `B_{15} = 95` bits, `B_{390} = 2,637` bits); and Pass 3 joint evaluation of **one** global `M(0..1953)` (`0 ≤ n < 1953` recurrence up to `S'_{1953}`) across `r = 2` (`N_2 = 78, L_2 = 15, H_2 = 1`, `a_2 = 409`, `B_{15} ∣ U_{30} ∣ U_{78}`, all `48` Pochhammer steps `0..47`, all `79` `F_k mod 5^5` orders `0..78`, all `40` `2k ≤ 79` denominator orders `0..39`, `max_{i < 15} |16^{78+i} θ' - 16^i J_2| < 10^{-6} < 1/16`, `near_collisions = 105 = C(15, 2)`) and `r = 3` (`N_3 = 1953, L_3 = 390, H_3 = 256`, `a_3 = 14159`, `B_{390} ∣ U_{780} ∣ U_{1953}`, sampled extended-range steps `[0, 1, 850, 875, 975, 976, 1172]`, sampled `F_k mod 5^7` orders `[0, 1, 850, 875, 976, 1500, 1953]`, sampled `2k ≤ 1954` denominator orders `[0, 1, 850, 875, 976]`, `max_{i < 390} |16^{1953+i} θ' - 16^i J_3| < 10^{-92} < 1/16`, `near_collisions = 75,855 = C(390, 2)`), alongside `a_1 = 9` and `no5(den(S'_n)) ∣ U_n` across `0 ≤ n ≤ 100` and `n ∈ {78, 1953}`.
  3. *π obligation before and after:* `V`, `Hπ`, and `PiHexadecimalDisjunctivity` remain **open**; Priority 3's initial-prefix + cross-anchor coupling sub-route is closed and **suspended** (`R_same = 2` relative to Cycle 6, `Traction-Ladder Rung 1` negative-control / tautology seal).
- **Repair or synthesis** — Carbon's pre-consultation analysis (`3367d206...`) and Astra's independent exploration (`01a2b06d-14ac-70f3-abd6-104a579361b2`) converged independently on Outcomes `(b)` & `(c)` and suspending Priority 3; synthesizing Astra's disjoint-block `[L_r, 2 L_r]` (`2 L_r < N_r - k_r < N_r < 5 N_r = L_{r+1}`) recursive steering geometry with Carbon's AP partial-fraction proof of `B_L > max(145, 8 L) 16^L` (`L ≥ 15`), `FiveDivAt 1` / `FiveClearedBy` prime-to-`5` denominator control, and fixed-degree `ℚ(m)` step-`0` rigidity yielded an unconditional, PNT-free, `WeylDifferencing`-free Lean formalization across all `r ≥ 2`. Initial Cycle 8 acceptance review (`01a2b09d-57c9-7b72-947f-a24489758ea1`) found `0` Lean proof or public contract defects and surfaced `D1–D9`, `I1–I4`, and `Q1` (distinguishing literal `X_0 = S_{N_r}^{(A)}` order-`k_r` telescoping from the coherent single-series `X_0 = S'_{N_r}` relaxation, aligning `checker_v2.py` / `checker_v3.py` to Mathlib's `Nat.xgcdAux` / `solvePrefixLcm` and `≤ 1/H` collisions, and adding the discriminating `r = 3` `75,855`-collision audit in `Test.lean`); Focused Recheck 1 (`01a2b0b4-74f0-7c51-8399-88e810ab4daf`) confirmed `D1–D9`, `I2–I4`, and `Q1` resolved with `0` Lean defects and surfaced reporting/provenance items `D10–D11`, `I1` trigger, `I5`, and `Q2`, all verified resolved in Focused Recheck 2 (`01a2b0cd-41cb-7760-a1e0-112cd49f0550`).
- **If consulted** — Pre-recorded Carbon provisional analysis (`3367d206...`), then consulted neutral read-only `gpt-6.3-astra` exploration (`01a2b06d-14ac-70f3-abd6-104a579361b2`; OpenAI `m4-usage` readings before `2026-12-26T03:36:59.938571Z` and after `2026-12-26T03:42:15.846872Z` both `90%` remaining on closed window `reset_at = 2027-01-01T22:58:06.000000Z`, `credit_balance = 31793.4978140000` unchanged).
- **Decision** — Suspend Priority 3 in [current M4 priorities](proof-plan.md#current-m4-priorities) under its pre-declared Cycle 7/8 investment gate (reopening only upon a quantitative numerator/Archimedean phase mechanism exploiting global fixed-degree `A(m) ∈ ℚ(m)` across `L_r` in the presence of `log U_{N_r} = 6 N_r + o(N_r)` and `D_{N_r, k_r}^{(A)} ∣ 3^{k_r} U_{N_r}`) and proceed immediately after Cycle 8 acceptance review to **Research cycle 9**: the scheduled Strategy Review, Level `2.5` Basis-Point Audit across the five-coordinate menu of `π`, `(S1)` Padé/Beukers/Wronskian `Gate 0`–`Gate 1` clean-room scout ([m4-non-bbp-candidate-bases.md](m4-non-bbp-candidate-bases.md)), Plain-English Frame Card update, and 9-Cycle Process Review.
- **Review when due** — Independent read-only `gpt-6.3-astra` changed-file acceptance review completed across initial pass (`01a2b09d-57c9-7b72-947f-a24489758ea1`) and two focused rechecks (`01a2b0b4-74f0-7c51-8399-88e810ab4daf`, `01a2b0cd-41cb-7760-a1e0-112cd49f0550`, strictly separate from advisory exploration `01a2b06d-14ac-70f3-abd6-104a579361b2`; OpenAI meter `100% → 98%` remaining at `2026-12-26T05:29:04.610686Z` on window `reset_at = 2027-01-02T04:13:57.000000Z`, `credit_balance = 31793.4978140000` unchanged): `0` Lean proof or public theorem contract defects, `11` documentation/checker defects (`D1–D11`) fixed (`0` remaining defects), `4` nonblocking improvements (`I2–I5`) implemented + `1` (`I1`) deferred with explicit reconsideration trigger, and `2` evidence questions (`Q1–Q2`) resolved (`0` remaining questions) ([review record](agy-reports/m4-continuation-review.md#research-cycle-8--2026-12-26-utc)); scheduled Strategy Review, Level `2.5` Basis-Point Audit, and Process Review due next at **cycle 9** (`R_same = 2`).

## Research cycle 9 & Scheduled Strategy, Basis-Point, and Process Review · 2026-12-26 · `(S1)` `Gate 1` period-integral screen, sharp irrational Thue–Morse threshold, and single-return Furstenberg hybrid

- **Before** — Cycle 8 (`51ba6c2`, `CrossAnchorObstruction.lean`) closed and suspended Priority 3 (`R_same = 2` relative to Cycle 6), leaving Priority 1 (`ExceptionalDirectionLift.lean`, `a_r ∉ E_r(I; Y_r)`) lacking an independent phase-selection mechanism on `Y_r = R_{N_r, k_r}^{(A)} - a_r / 5^{2r}`, Priority 2 suspended (`1c39dc2`), and the scheduled **Cycle 9 Strategy Review, Level `2.5` Basis-Point Audit & `(S1)` `Gate 0`–`Gate 1` clean-room scout ([m4-non-bbp-candidate-bases.md](m4-non-bbp-candidate-bases.md)), Plain-English Frame Card update, and 9-Cycle Process Review** due. `V`, `Hπ`, and `PiHexadecimalDisjunctivity` remained open.
- **Choice** — Carbon recorded its pre-consultation provisional Strategy Review, 5-coordinate Basis-Point Audit, `(S1)` `Gate 1` evaluation, and 9-Cycle Process Review (`cycle9_carbon_provisional.md`, `14140` bytes, SHA-256 `45ec3a724c6d3cecb3d067987aea0ec8f98c12547714ceba4d71fe6b19796c0d`) and executed the `(S1)` `Gate 0`–`Gate 1` exact-arithmetic probe (`/tmp/pi-m4-cycle9-s1-probe-20261226/s1_gate1_probe.py` `53db8043b7f6e06f...`, updated through `s1_gate1_probe_v2.py` `4558c9da3bc350bd...`, `s1_gate1_probe_v3.py` `7bbefe7f3460a3c9...`, `s1_gate1_probe_v4.py` `430e47895f745564...`, and `s1_gate1_probe_v5.py`, `23157` bytes, SHA-256 `8e873207fa273301c0bb557ec1edb79dbe69847bfcb2571bbd29faca9abe59ff`, receipt `receipt_v5.txt` `5661` bytes, SHA-256 `3c32273affe54d0b913824b6cf0daebbbb7ba11ba29331712692845569e01d1c`), consulted an unprimed read-only `gpt-6.3-astra` strategist and process auditor (`01a2b0df-ae60-7e93-930f-dd0f95dc677c`, `33,478` bytes, SHA-256 `13b0b08d8f268617eaba4cbf3b93276e380f3f35b852a80b170a585b915fea2b`) with Carbon's ranking withheld, and synthesized the 5-coordinate audit, Frame Card, and process decisions into [m4-non-bbp-candidate-bases.md §5](m4-non-bbp-candidate-bases.md#5-research-cycle-9-level-25-basis-point-audit-executed-s1-gate-1-probe-and-narrowed-s2--s3-queue-2026-12-26-utc), [retrospective-2026-12-26-m4-cycle9.md](retrospectives/retrospective-2026-12-26-m4-cycle9.md), [proof-plan.md](proof-plan.md#current-m4-priorities), [meta-proof-plan.md](meta-proof-plan.md#maintained-decisions-and-evidence), and [m4-handoff.md](m4-handoff.md) (`0` Lean files modified).
- **Test** — Audit all five defining coordinates of `π` against the four symmetric stopping/demotion triggers; run `(S1)`'s parameterized `Gate 0`–`Gate 1` exact-arithmetic probe across `(S1-A)` Dalzell–Lucas (`θ = π`), `(S1-B)` Legendre–Stieltjes `ℚ(i)` Padé `[n-1/n]` + effective multi-weight combinations `P_{48} + 4λ P_{50}` (`θ = π/4`), `(S1-C)` higher-pole even `[0, 1]` integrals (`θ = π/4`), and `(S1-D)` simplified Hata-type two-factor `ℚ(i)` contour integrals (`θ = π/4`) vs. `IMP-1` (`1/(16^{38} - 1)`) and `IMP-2` (certified continued-fraction convergents of avoiding Thue–Morse `τ_{TM}`) at `w = 2, H = 256, η = 1/1024`; search for overlooked cross-route joins; and audit `9`-cycle `K = 2` and Carbon/Astra cross-model cost vs. value.
- **After** — [Scout screening owner](m4-non-bbp-candidate-bases.md#5-research-cycle-9-level-25-basis-point-audit-executed-s1-gate-1-probe-and-narrowed-s2--s3-queue-2026-12-26-utc) and [9-cycle retrospective](retrospectives/retrospective-2026-12-26-m4-cycle9.md) (independently accepted across 4 `gpt-6.3-astra` review passes `01a2b0fb`, `01a2b10b`, `01a2b11f`, `01a2b127`).
  1. *`(S1)` `Gate 0`–`Gate 1` outcome (`s1_gate1_probe_v5.py`, SHA-256 `8e873207fa273301c0bb557ec1edb79dbe69847bfcb2571bbd29faca9abe59ff`, exit `0`, fail-closed on `python3 -O`):* Verifies `W_n ≠ 0` on the evaluated determinant grids (`(S1-A)` `1..19`, `(S1-B)` `1..32`, `(S1-C)` `1..19`, `(S1-D)` `1..24`), `a_n = 0` (`t_{0,n} = 0`) on sampled `(S1-B)`–`(S1-D)` rows, and `16^{L_n(η)} > q_{n,odd}` on every sampled `(S1-D)` row `n ∈ {4, 8, 12, 16, 20, 24}` (`L_{24} = 59, log_{16} q_{24,odd} ≈ 49.31`, `55/256` cells, `near = 12` vs. uniform `13.37`). However, (i) the triangle inequality proves `d_{ℝ/ℤ}(16^t u, 16^t v) < 2η` across any common certified window (`≤ 7.66 × 10^{-5} < 1/512` across `P_{48} + 4λ P_{50}`, `4λ ∈ {-4, 0, 4, 8}`), sealing common-window multi-weight dispersion; and (ii) `IMP-2` (`τ_{TM}` convergents, with backward and forward unimodular determinants verified through `k = 77`) achieves `W_k = ±1`, `a_k = 0`, `ord_{q_{k,odd}}(16) > 50,000`, and `L_{75} / log_{16} q_{75,odd} ∈ (1.9525, 1.9535)` (`1.953` to 3 d.p., `q_{75,odd}^{3905} < 16^{2000 L_{75}} < q_{75,odd}^{3907}`) and `L_{76} / log_{16} q_{76,odd} ∈ (1.9535, 1.9545)` (`1.954` to 3 d.p., `q_{76,odd}^{3907} < 16^{2000 L_{76}} < q_{76,odd}^{3909}`) while visiting `4/256` cells (`near = 832` and `858`; separately `k = 74` has `a_{74} = 5`, `5/256` cells, `near = 794`) and avoiding `(1/16, 15/16)`. **Standalone `(S1)` dispersion is parked before `Gate 2`.**
  2. *Two constructive paper joins identified (`Rung 2` Core + `#2` Scout):* (a) **Sharp universal irrational central-interval threshold & quantified critical carry blocks:** both Carbon and read-only advisory Astra independently proved on paper that every irrational `x ∉ ℚ` visits `(δ, 1 - δ)` cofinally under `fract(16^n x)` for all `δ < τ_{TM} = 15 ∑_{j ≥ 0} t_j 16^{-(j+1)} ≈ 0.0622701682` (certified via `6227016815 / 10^{11} < τ_{TM} < 6227016825 / 10^{11}` and `1/17 < 255/4096 < 16/257 < τ_{TM} < 271/4352 < 1/16`, sharp at irrational `τ_{TM}`; historical binary correspondence Allouche–Cosnard 1983 & Komornik–Loreti 1998, self-contained base-`16` proof in [§5.4](m4-non-bbp-candidate-bases.md#54-narrowed-s3--multishiftnoncollapse-core-rung-2-join-sharp-irrational-tau_mathrmtm-threshold--quantified-critical-carry-blocks)), and iterated `μ(0) = 01, μ(1) = 10` desubstitution proves that eventual critical avoidance `A(x)` implies `∀ k ≥ 1, ∃ S_k ∈ ℕ, ∀ j ≥ 0, ‖(16^ℓ + 1) 16^{S_k + j 2^k} x‖_{ℝ/ℤ} ≤ 16^{-ℓ}` (`ℓ = 2^{k-1}`, so refuting `A(π)` at fixed depth `k` follows from cofinal violations in every alignment class `mod 2^k`); (b) **Single-return `(S2)` + `(S1-D)` Furstenberg criterion:** conditionally on Furstenberg's multiplicatively independent semigroup orbit-closure theorem (Furstenberg 1967, *Math. Systems Theory* 1, 1–49, Theorem IV.1, external, not in Mathlib), `H(θ) ↔ liminf_{n → ∞} ‖(16^n - p) θ‖_{ℝ/ℤ} = 0` for irrational `θ = π/4` and `p ∈ {3, 5}`, making a sufficient two-denominator `(S1-D)` route (`e_n = q_n θ - u_n`) the existence of cofinal integer relations `16^t - p = h q_n + k q_{n+1}` (`t → ∞`) **with vanishing weighted approximation error `|h| |e_n| + |k| |e_{n+1}| → 0`** (since `‖(16^t - p) θ‖_{ℝ/ℤ} ≤ |h| |e_n| + |k| |e_{n+1}|`, to be tested for fixed `(n, t, p)` via convex piecewise-linear minimization of `|h(m)| |e_n| + |k(m)| |e_{n+1}|` over `m ∈ ℤ`, `h(m) = h_0 + m q_{n+1}/g_n, k(m) = k_0 - m q_n/g_n`).
  3. *9-Cycle Process Review & `π` obligation before/after:* `V`, `Hπ`, and `PiHexadecimalDisjunctivity` remain **open** (`0` new Lean declarations in Cycle 9; BBP direct-`V` `R_same = 2` preserved). Selective advisory Astra calls (`7 / 9` cycles) added distinct mathematical structure (with counterfactual quality on skipped Cycles 2 & 4 unmeasured), while Cycles 7–8 acceptance reviews (`0` Lean defects vs. `25` doc/checker reporting defects across `9` total passes = `4.5` total passes / `3.5` focused rechecks per cycle) motivated adopting **Carbon's 7-point Pre-Review Evidence Reconciliation Pass** (review point Cycle 12) while retaining provisional `K = 2` (`~80% / ~20%`) and `3` / `9` cycle review intervals.
- **Repair or synthesis** — Carbon's pre-consultation analysis (`45ec3a72...`) and Astra's unprimed read-only review (`01a2b0df`, `13b0b08d...`) converged independently on parking standalone `(S1)` dispersion, freezing further BBP local-invariant relaxations at `R_same = 2`, ranking the sharp irrational `δ < τ_{TM}` theorem as Cycle 10's Core `Rung 2` target, and adopting pre-review evidence reconciliation; Cycle 9 acceptance review passes (`01a2b0fb`, `01a2b10b`, `01a2b11f`, `01a2b127`) caught `D1–D14`, `I1–I9`, and `Q1–Q3` (decimal value `0.0622701682`, quantified alignment offsets `S_k`, discarding unbounded initial runs + explicit odd-index `t_{4n+1} = t_{4n+2} = 1 - t_n` doublets in §5.4, effective `P_{48} + 4λ P_{50}` weights, row-separated `IMP-2` assertions incl. `(1.9525, 1.9545)` ratio enclosure, explicit `|h||e_n| + |k||e_{n+1}| → 0` Scout obligation, Furstenberg 1967 Theorem IV.1 / Hata 1993 citations, Frame Card wording, and `3.5` focused-recheck vs. `4.5` total-pass baseline), reconciled across `s1_gate1_probe_v5.py` and the 8 Cycle 9 documents.
- **If consulted** — Pre-recorded Carbon provisional assessment (`45ec3a72...`), then consulted unprimed read-only `gpt-6.3-astra` strategist/auditor (`01a2b0df-ae60-7e93-930f-dd0f95dc677c`; OpenAI `m4-usage` readings before `2026-12-26T05:41:55.129528Z` at `98%` remaining and after `2026-12-26T06:03:58.087121Z` at `97%` remaining on window `reset_at = 2027-01-02T04:13:57.000000Z`, `credit_balance = 31793.4978140000` unchanged, `0` banked resets redeemed).
- **Decision** — Park standalone `(S1)` dispersion before `Gate 2`, freeze further BBP local-invariant relaxations at `R_same = 2` (retaining `ExceptionalDirectionLift.lean` as conditional consumer), refresh the five-line Plain-English Frame Card in [m4-handoff.md](m4-handoff.md), adopt Carbon's 7-point Pre-Review Evidence Reconciliation Pass (review point Cycle 12), and execute **Research cycle 10** on the provisional `K = 2` portfolio: **Core (`Rung 2`, distinct from `V`)** — kernel-check the sharp universal irrational central-interval threshold `δ < τ_{TM}` (transferring to `Real.pi`, `bbpRecurrence (n + 1)`, and `M_u ≠ 0` multi-shift prefixes, plus irrationality and `(τ_{TM}, 1 - τ_{TM})` avoidance of `τ_{TM}`, with `0` `WeylDifferencing` imports) and test quantified critical aligned-block relations `‖(16^ℓ + 1) 16^{S_k + j 2^k} π‖ ≤ 16^{-ℓ}`; **`#2` Scout (`Gate 0`–`Gate 1` paper/Python)** — test the sufficient `(S2)` + `(S1-D)` single-return period-denominator route `16^t - p = h q_n + k q_{n+1}` (`p ∈ {3, 5}, t → ∞`) with vanishing weighted approximation error `|h| |e_n| + |k| |e_{n+1}| → 0` (`e_n = q_n (π/4) - u_n`).
- **Review when due** — Initial independent read-only `gpt-6.3-astra` changed-file acceptance review (`01a2b0fb-49c9-75a1-987c-ea08840a9c06`, `97% → 97%` remaining at `2026-12-26T06:18:41.008130Z`) and Focused Recheck 1 (`01a2b10b-49b1-7bf1-9a89-d56241b3c052`, `96% → 96%` remaining at `2026-12-26T06:37:10.175643Z` on window `reset_at = 2027-01-02T04:13:57.000000Z`, `credit_balance = 31793.4978140000` unchanged) surfaced `12` defects (`D1–D12`), `6` nonblocking improvements (`I1–I6`), and `3` evidence questions (`Q1–Q3`), all addressed for Focused Recheck 2 ([review record](agy-reports/m4-continuation-review.md#research-cycle-9--2026-12-26-utc)); next scheduled Strategy Review, Level `2.5` Basis-Point Audit, and pre-review reconciliation evaluation due at **cycle 12** (`R_same = 2` preserved on BBP direct-`V` phase selection), and next Process Review due at **cycle 18**.

## Research cycle 10 · 2026-12-26 · Sharp universal irrational Thue–Morse central-interval threshold, quantified critical carry-block contrapositives, and `(S2) + (S1-D)` single-return `Gate 1` refutation

- **Before** — Cycle 9 (`e240e83`, Strategy Review, Level `2.5` Basis-Point Audit, `(S1)` `Gate 1` probe, and 9-Cycle Process Review) parked standalone `(S1)` dispersion before `Gate 2`, froze further BBP local-invariant relaxations at `R_same = 2` (retaining `ExceptionalDirectionLift.lean` as conditional consumer), adopted Carbon's 7-point Pre-Review Evidence Reconciliation Pass, and selected Cycle 10's `K = 2` portfolio: **Core (`~80%`, `Traction-Ladder Rung 2`, explicitly distinct from `V`)** — kernel-check the sharp universal irrational central-interval threshold `δ < τ_{TM} ≈ 0.0622701682` (transferring via `irrational_pi` to `Real.pi`, `bbpRecurrence (n + 1)`, and `M_u ≠ 0` multi-shift prefixes, plus irrationality and `(τ_{TM}, 1 - τ_{TM})` avoidance of `τ_{TM}`, with `0` `WeylDifferencing` imports) and formalize/probe the quantified critical carry-block implication `(Irrational x ∧ A(x)) ⟹ ∀ k ≥ 1, ∃ S_k, ∀ j ≥ 0, ‖(16^ℓ + 1) 16^{S_k + j 2^k} x‖_{ℝ/ℤ} ≤ 16^{-ℓ}` (`ℓ = 2^{k-1}`); **`#2` Scout (`~20%`, `Gate 0`–`Gate 1` paper/Python, `0` Lean)** — test the sufficient `(S2) + (S1-D)` single-return period-denominator construction `16^t - p = h q_n + k q_{n+1}` (`p ∈ {3, 5}, t → ∞`) with `|h| |e_n| + |k| |e_{n+1}| → 0` (`e_n = q_n (π/4) - u_n`). `V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remained open.
- **Choice** — Formalized the complete Core `Rung 2` theorem suite together with both the real-orbit (for `Irrational x`) and rational BBP-prefix critical-endpoint contrapositive criteria directly from scratch in [`PiDisjunctivity/BBP/ThueMorseThreshold.lean`](../PiDisjunctivity/BBP/ThueMorseThreshold.lean) (`1,785` LOC, `4` `@[expose]` defs + `17` public theorems, `0` `WeylDifferencing` or `Stoneham` imports), root-exported via [`PiDisjunctivity.lean`](../PiDisjunctivity.lean) and audited in [`Test.lean`](../Test.lean), and froze one self-contained exact-arithmetic checker `/tmp/pi-m4-cycle10-probes-20261226/cycle10_probe_v4.py` (`27,705` bytes, SHA-256 `eb4587b86a7bb4057f7a5c5f5cf06577c151e9c56880dd014708ce1c9da87d03`, receipt `receipt_v4.txt` `4,068` bytes, SHA-256 `22fc8c28ed64401468abb841fc6ce92fb205c025bfd1f1683d310e2a8b75bcbc`, fail-closed on `python3 -O`; superseding `cycle10_probe.py` `211b4c4e...`, `cycle10_probe_v2.py` `58e44552...`, and `cycle10_probe_v3.py` `1817a297...`) testing both finite `A(π)` carry-block alignment (against `τ_{TM}` and `16 τ_{TM}` across `k ∈ {1, 2, 3, 4}`, and at depth `k = 1` against Cycle 8's `globalCrossAnchorReal`) and exhaustive `(S2) + (S1-D)` two-denominator solvability across `1 ≤ n ≤ 23, 1 ≤ t ≤ T_{\max}(n, 1/2)`.
- **Test** — On Core: pass only if `lake build` (`0` warnings), `lake env lean Test.lean` (`430` repo-wide `#print axioms` guards), and transitive import inspection (`0` `WeylDifferencing` or `Stoneham` modules) succeed with zero `sorry`/custom axioms, and check certified exact-arithmetic carry-block violations across all `2^k` classes for `k ∈ {1, 2, 3, 4}` on `π` vs. `τ_{TM}` and `16 τ_{TM}` (plus the depth-`k = 1`, `ℓ = 1` diagnostic on `globalCrossAnchorReal` matching `r = 2`'s `H_2 = 1` / `(1/16, 15/16)` single-digit steering scale). On `#2` Scout: check `g_n = gcd(q_n, q_{n+1}) ∣ (16^t - p)` (`p ∈ {3, 5}`) and convex piecewise-linear minimization of `|h(m)| |e_n| + |k(m)| |e_{n+1}|` across `1 ≤ n ≤ 23` up to the certified horizon `T_{\max}(n, 1/2)`, demoting immediately on a persistent `gcd` obstruction or negative coefficient-vs.-error exponent budget per the pre-committed Cycle 9 rule.
- **After** — [Core & probe owner](m4-thuemorse-threshold.md) and [Scout §6 owner](m4-non-bbp-candidate-bases.md#6-research-cycle-10-s2--s1-d-single-return-gate-1-refutation-and-cycle-11-s3-subshift-scout-queue-2026-12-26-utc).
  1. *Kernel-checked Lean module (`PiDisjunctivity/BBP/ThueMorseThreshold.lean`, `1,785` LOC, `4` `@[expose]` defs + `17` public theorems + `9` private defs + `56` private lemmas with `0` unreachable private declarations under directed call-graph walk, zero `WeylDifferencing` or `Stoneham` modules in its `19`-module transitive project closure, `4` definition type + `4` `rfl` checks, `17` full-type checks, `5` concrete multi-clause boundary instantiations, and `17` `#print axioms` guards in `Test.lean` = `430` repo-wide across `65` modules / `44,397` LOC, all `[propext, Classical.choice, Quot.sound]`):* `thueMorseBit_zero`, `thueMorseBit_le_one`, `thueMorseBit_two_mul`, `thueMorseBit_two_mul_add_one`, `hasSum_thueMorseHexTerm`, `thueMorseHexConst_rational_brackets` (`1/17 < 255/4096 < 16/257 < τ_{TM} < 271/4352 < 1/16`), and `thueMorseHexConst_decimal_enclosure` (`6227016815 / 10^{11} < τ_{TM} < 6227016825 / 10^{11}`); `irrational_thueMorseHexConst` and `thueMorseHexConst_orbit_not_mem_Ioo` (proving sharpness among all irrationals); `irrational_cofinal_fract_mem_Ioo_thueMorse` (`∀ β, Irrational β → ∀ δ < τ_{TM}, ∀ N, ∃ n ≥ N, Int.fract (16^n * β) ∈ Ioo δ (1 - δ)`) with unconditional BBP transfers `bbpMultiShiftPrefix_cofinal_mem_Ioo_thueMorse`, `pi_orbit_cofinal_mem_Ioo_thueMorse`, and `bbpRecurrence_cofinal_mem_Ioo_thueMorse`; and `realCircleNorm_ratCast`, `irrational_critical_avoidance_aligned_carry_le` (for `Irrational x`), `irrational_cofinal_fract_mem_Ioo_exact_thueMorse_of_all_classes_carry_gt` (for `Irrational x`), and `pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_all_classes_bbpPrefix_gt` (reducing crossing `δ = τ_{TM}` on `π` to cofinal `ratCircleNorm (bbpPartialSumRat (r + j 2^k + ℓ) + bbpPartialSumRat (r + j 2^k)) ≥ 1/16^ℓ + ε` at **one fixed `k ≥ 1` (`ℓ = 2^{k-1}`) and one fixed `ε > 0`, across every residue class `r < 2^k`**).
  2. *Frozen Cycle 10 exact-arithmetic diagnostics (`/tmp/pi-m4-cycle10-probes-20261226/cycle10_probe_v4.py`, `27,705` bytes, SHA-256 `eb4587b86a7bb4057f7a5c5f5cf06577c151e9c56880dd014708ce1c9da87d03`, receipt `/tmp/pi-m4-cycle10-probes-20261226/receipt_v4.txt`, `4,068` bytes, SHA-256 `22fc8c28ed64401468abb841fc6ce92fb205c025bfd1f1683d310e2a8b75bcbc`, embedded verbatim in [m4-thuemorse-threshold.md §3](m4-thuemorse-threshold.md#3-reproducible-frozen-cycle-10-exact-arithmetic-checker-v4-and-execution-receipt), exit `0`, fail-closed on `python3 -O`):* **Part A (finite `A(π)` carry-block alignment diagnostics):** Across balanced complete-period ranges `0 ≤ s < J · 2^k` (`J = 260 // 2^k`: `0..259` for `k = 1, 2` and `0..255` for `k = 3, 4`; `pi_hi - pi_lo < 16^{-300}`, `tm_hi - tm_lo = 16^{-302}`), `π` violates `≤ 1/16^ℓ` in every residue class (`[118, 119]/130` at `k = 1`, `[65, 65, 64, 65]/65` at `k = 2`, `32/32` across all `8` classes at `k = 3`, `16/16` across all `16` classes at `k = 4`), whereas `τ_{TM}` has `0` violations in `r = 0` and `16 τ_{TM}` has `0` violations in `r = 2^k - 1` (paired in [m4-thuemorse-threshold.md §2.1](m4-thuemorse-threshold.md#21-part-a--core-aπ-critical-carry-block-alignment-probe-finite-diagnostics) with a direct paper proof that `16 τ_{TM}` admits no `k`-independent common offset `S`); Cycle 8's `globalCrossAnchorReal` (`ca_hi - ca_lo < 16^{-222}`, literal `Nat.xgcdAux` replica verified on equal-input `(2, 2)` and all `16` `r = 2` entries against Lean `#eval`) satisfies `< 10^{-5}` integer proximity across `[78, 92]`, `0/14` carry violations on `[78, 91]`, and `[57, 67]` finite parity violations across `[0, 159]`; and `ratCircleNorm (bbpPartialSumRat (s + ℓ) + bbpPartialSumRat s) ≥ 1/16^ℓ + 1/100` (`|R_{s+ℓ} + R_s| < 1/100` certified on `13 ≤ s ≤ 259`) registers `[108, 109]` finite hits at `k = 1` and `[57, 62, 60, 61]` finite hits at `k = 2`. **Part B (`#2` Scout `(S2) + (S1-D)` `Gate 1` screen):** Computing `25` `(S1-D)` approximants (`u_1/q_1 = 11/14, u_2/q_2 = 2851/3630`, `W_n ≠ 0` verified across `1 ≤ n ≤ 24`), across all `1 ≤ n ≤ 23` and `1 ≤ t ≤ T_{\max}(n, 1/2)` (`T_{\max}(23, 1/2) = 60`, `8` display rows printed), `0 / 1,480` `(n, t, p)` triples are solvable for `p ∈ {3, 5}` (`g_1 = gcd(14, 3630) = 2` for `t ≥ 1`, and `5 ∣ g_n` for **every** `2 ≤ n ≤ 23` while `16^t - 3 ≡ 3 (mod 5)` and `16^t - 5 ≡ 1 (mod 5)` for all `t ≥ 0`; also `0` solvable for `p ∈ {31, 241, 271}` across `4 ≤ n ≤ 23`), while the finite homogeneous Wronskian lattice step diagnostic reaches `log_{10}(|\widetilde{W}_{23}|/g_{23}) ≈ 26.03` to 2 d.p. (`10^{5205} < (|\widetilde{W}_{23}|/g_{23})^{200} < 10^{5207}`; vs. `IMP-2` `g_k = 1, |\widetilde{W}_k| = 1` on `3` sampled pairs `(20, 12), (40, 25), (75, 40)` whose exact minima satisfy `min_err ≥ (p - 1) τ_{TM} > (p - 1)(16/257)`, reported with certified outward 6-d.p. rational decimal enclosures).
  3. *π obligation before and after:* `V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain **open**; `δ < τ_{TM}` is now kernel-checked as the sharp universal ceiling achievable from `Irrational Real.pi` alone (`Traction-Ladder Rung 2`, leaving BBP direct-`V` `R_same = 2` unchanged), and tested two-denominator `(S2) + (S1-D)` single-return constructions are parked at `Gate 1` on the decisive modular `gcd` trigger.
- **Repair or synthesis** — Implemented the Cycle 9 co-designed Carbon (`45ec3a72...`) + advisory Astra (`01a2b0df`, `13b0b08d...`) paper proofs directly in Lean 4 without external combinatorics-on-words dependencies, verifying `wordComp_wordMu` for arbitrary `ℕ → ℕ` words and adding `pi_orbit_cofinal_mem_Ioo_exact_thueMorse_of_all_classes_bbpPrefix_gt`; initial Cycle 10 independent acceptance review (`01a2b157-35ea-7352-884a-8d82eeb47649`), Focused Recheck 1 (`01a2b165-dd18-7730-8400-c167434629dd`), and Focused Recheck 2 (`01a2b16f-a1a1-7db2-a66a-f7ee5e346020`) found `0` Lean proof or theorem-contract defects and surfaced `D1–D12`, `I1–I9`, and `Q1–Q4` (`Irrational x` retention, exact `u_1/q_1 = 11/14, u_2/q_2 = 2851/3630`, `25` approximants for `1 ≤ n ≤ 24` Wronskians, `0..255` depth-`3,4` shift bounds, paper proof of `16 τ_{TM}` offset depth-dependence + cutoff-`M` finite-comparison note, total zero-modulus `solve_prefix_lcm_lean` + literal `Nat.xgcdAux` replica verified on `([0],[1],0,1)` and equal-input `(2, 2)`, decisive modular `Gate 1` attribution, exact-real-minima vs. `divmod` outward 6-d.p. `IMP-2` intervals, Frame Card `< τ_{TM}` precision, aperiodic three-regime `S_k^{\min}` offset distinction, removal of unreachable `isBinWord_mu` / `isBinWord_wordMu_iter`, depth-`k = 1` `globalCrossAnchorReal` test alignment, and definitional `rfl` + `δ = -1` BBP audits in `Test.lean`), all resolved in `ThueMorseThreshold.lean`, `cycle10_probe_v4.py`, `Test.lean`, and the Cycle 10 documents.
- **If consulted** — `0` advisory Astra calls in Cycle 10 (executing the specifications already co-designed with `01a2b0df` in Cycle 9; `m4-usage` readings on `reset_at = 2027-01-02T04:13:57.000000Z` at mid-cycle `2026-12-26T07:35:51.709445Z`, pre-review `2026-12-26T07:52:52.327235Z`, post-initial-review `2026-12-26T07:58:26.026144Z`, pre-recheck-1 `2026-12-26T08:08:59.720530Z`, post-recheck-1 `2026-12-26T08:13:26.451661Z`, pre-recheck-2 `2026-12-26T08:19:49.854647Z`, and post-recheck-2 `2026-12-26T08:23:54.745244Z` all showed `95%` remaining, `credit_balance = 31793.4978140000` unchanged, `0` banked resets redeemed).
- **Decision** — Park tested two-denominator `(S2) + (S1-D)` single-return constructions at `Gate 1` on the observed modular `gcd` trigger in [current M4 priorities](proof-plan.md#current-m4-priorities) and [m4-non-bbp-candidate-bases.md §6](m4-non-bbp-candidate-bases.md#6-research-cycle-10-s2--s1-d-single-return-gate-1-refutation-and-cycle-11-s3-subshift-scout-queue-2026-12-26-utc), refresh the five-line Plain-English Frame Card in [m4-handoff.md](m4-handoff.md), and advance to **Research cycle 11** (`K = 2` portfolio): **Core (`~80%`)** — prove the balanced `{0, F}` pair-alternation & minimal Thue–Morse subshift `ω`-limit corollary of `(Irrational x ∧ A(x))` (eliminating all eventually one-sided irrational orbits such as `CancellingDipoleCountermodel` from `A(x)`) and test depth-`k = 1` BBP prefix parity exceedance on `17 S_s^{(A)} + A(s + 1)`; **`#2` Scout (`~20%`, `Gate 0`–`Gate 1` paper/Python)** — separating `sup_k S_k^{\min} < ∞` (countable shifts of `t, t̄`, where `u = (01)^3 t` already refutes `S_k^{\min}(u) < S_{\mathrm{init}} + 2^k` via `S_{\mathrm{init}} = 1, S_2^{\min}(u) = 6 > 5` while keeping `S_k^{\min}(u) ≤ 6` for all `k`, `I10`), subshift alignment `S_k^{\min} < 2^k`, and unbounded excess `sup_k (S_k^{\min} - 2^k) = ∞` within one single aperiodic `SatisfiesTMLexBound` word, verify on paper from closedness/shift-invariance of `SatisfiesTMLexBound` on the perfect uncountable minimal subshift `Ω_{TM}` that uncountably many non-automatic transcendental irrationals already satisfy `A(x)` under `S_k^{\min} < 2^k` (`Gate 0`), then test whether single-word unbounded excess occurs alongside stammering / rational-approximation witnesses against `π`.
- **Review when due** — Independent read-only `gpt-6.3-astra` changed-file acceptance review completed across initial pass (`01a2b157-35ea-7352-884a-8d82eeb47649`) and three focused rechecks (`01a2b165-dd18-7730-8400-c167434629dd`, `01a2b16f-a1a1-7db2-a66a-f7ee5e346020`, `01a2b179-bbe5-7771-bfb2-b3de38b31b1a`; OpenAI meter `95% → 94%` remaining across `2026-12-26T07:52:52.327235Z` to `2026-12-26T08:34:20.046847Z` on window `reset_at = 2027-01-02T04:13:57.000000Z`, `credit_balance = 31793.4978140000` unchanged, `0` banked resets redeemed): `0` Lean proof or theorem-contract defects, `12` documentation/checker defects (`D1–D12`) fixed (`0` remaining defects), `11` nonblocking improvements (`I1–I10, I12`) implemented + `1` (`I11`) clarified in owner prose while preserving frozen `cycle10_probe_v4.py` bytes, and `4` evidence questions (`Q1–Q4`) resolved (`0` remaining questions) ([review record](agy-reports/m4-continuation-review.md#research-cycle-10--2026-12-26-utc)); next scheduled Strategy Review, Level `2.5` Basis-Point Audit, and pre-review reconciliation evaluation due at **cycle 12** (`R_same = 2` preserved on BBP direct-`V` phase selection), and next Process Review due at **cycle 18**.


## Research cycle 11 · 2026-12-26 · Minimal Thue–Morse subshift dynamics, one-sided thresholds, supercritical `271 / 4352` depth-one BBP criteria, and `(S3)` `Gate 1` parking

- **Before** — Cycle 10 (`3821a88`, [`ThueMorseThreshold.lean`](../PiDisjunctivity/BBP/ThueMorseThreshold.lean) + `(S2) + (S1-D)` `Gate 1` probe) kernel-checked the sharp universal irrational central-interval threshold `δ < τ_{TM} ≈ 0.0622701682` (`Traction-Ladder Rung 2`, explicitly distinct from `V`, `R_same = 2` preserved on BBP direct-`V` phase selection) alongside the quantified carry-block implication `(Irrational x ∧ A(x)) ⟹ ∀ k ≥ 1, ∃ S_k, ∀ j ≥ 0, ‖(16^ℓ + 1) 16^{S_k + j 2^k} x‖_{ℝ/ℤ} ≤ 16^{-ℓ}` (`ℓ = 2^{k-1}`) and its `+ ε` two-class BBP contrapositive, parked two-denominator `(S2) + (S1-D)` single-return constructions at `Gate 1` on `0 / 1,480` modular `gcd` solvability across `1 ≤ n ≤ 23`, and queued Cycle 11's `K = 2` portfolio: **Core (`~80%`)** — prove the balanced `{0, F}` pair-alternation & minimal Thue–Morse subshift `Ω_{TM}` `ω`-limit consequences of `(Irrational x ∧ A(x))` and investigate depth-`k = 1` BBP prefix exceedance on `S_{s+1}^{(A)} + S_s^{(A)} = 17 S_s^{(A)} + A(s + 1)`; **`#2` Scout (`~20%`, `Gate 0`–`Gate 1` paper/Python, `0` Lean)** — determine `Ω_{TM}` closure under `SatisfiesTMLexBound` (`S_k^{\min} < 2^k`) vs. single-word unbounded excess `sup_k (S_k^{\min} - 2^k) = ∞` and screen stammering / Diophantine exclusions against `π`. `V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remained open.
- **Choice** — Pre-recorded Carbon's provisional analysis (`scratch/cycle11_carbon_provisional.md`, SHA-256 `f94ba706f3397f0bc822e7a8431b91de3ee18730ad1562fcdae11c736fc06c8d`), consulted an unprimed read-only `gpt-6.3-astra` exploration helper (`01a2b189-8ca7-77f3-a2aa-473d4e5815b4`, `/tmp/pi-m4-cycle11-astra-explore-20261226/response.md`, SHA-256 `7a3ab7bcee50d2f556db82b66209d7a1e985583ef6917981c5c467a1736e0eeb`), synthesized both into a zero-`sorry` Lean 4 module [`PiDisjunctivity/BBP/ThueMorseSubshift.lean`](../PiDisjunctivity/BBP/ThueMorseSubshift.lean) (`2,657` LOC, `3` `@[expose]` defs + `18` public theorems, `0` `WeylDifferencing` or `Stoneham` imports, `0` edits to `ThueMorseThreshold.lean`), root-exported via [`PiDisjunctivity.lean`](../PiDisjunctivity.lean) and audited in [`Test.lean`](../Test.lean), and froze one exact-arithmetic checker `/tmp/pi-m4-cycle11-probes-20261226/cycle11_probe_v2.py` (`21,377` bytes, SHA-256 `4bb552c0b2a132da61b0920bb36cb650ccd9d9c8ccac06cf560dd241ca135bf8`, receipt `receipt_v2.txt` `1,357` bytes, SHA-256 `c2a88d5f9ea1e793ed96d41b3437773b2c3a164b8d25e21ad4127c0b2222e70a`, 100% `int` / `Fraction` arithmetic, fail-closed on `python3 -O`; superseding initial-review snapshot `cycle11_probe.py` `cacdb5d0...`).
- **Test** — On Core: pass only if `lake build` (`0` warnings), `lake env lean Test.lean` (`448` repo-wide `#print axioms` guards, including concrete supercritical instantiation at `δ_* = 622701683 / 10^{10} > τ_{TM}` and `lacunaryHexZeroFConst` at `n = 0, 1, 2, 3`), directed call-graph reachability (`0` unreachable private declarations), and transitive import inspection (`0` `WeylDifferencing` or `Stoneham` modules) succeed, and certify exact-arithmetic BBP depth-`1` counts on `13 ≤ s ≤ 259` with lookahead agreement and strict boundary separation against `realCircleNorm (17 · 16^s · π)`. On `#2` Scout: prove `Ω_{TM}` closure (`S_k^{\min} < 2^k`), the canonical minimal-offset recursion, and uncountable regime-*(iii)* non-emptiness on paper, check finite prefixes (`K = 1..6`) and prefix-square stammering `|U| / |V| ≤ 4` across `Ω_{TM}` shifts in exact arithmetic, and park the tested standalone `(S3)` exclusions at `Gate 1` if `2^{\aleph_0}` non-`2`-automatic, non-`2`-Mahler transcendental critical avoiders survive both `S_k^{\min} < 2^k` and `sup_k (S_k^{\min} - 2^k) = ∞`.
- **After** — [Core & probe owner](m4-thuemorse-subshift.md) and [Scout §7 owner](m4-non-bbp-candidate-bases.md#7-research-cycle-11-s3-thuemorse-subshift-closure-canonical-minimal-offset-decomposition-and-gate-1-parking-2026-12-26-utc).
  1. *Kernel-checked Lean module (`PiDisjunctivity/BBP/ThueMorseSubshift.lean`, `2,657` LOC, `3` `@[expose]` defs + `18` public theorems + `8` private defs + `61` private lemmas = `90` declarations with `0` unreachable private declarations under directed call-graph walk, zero `WeylDifferencing` or `Stoneham` modules in its `20`-module transitive project closure, `3` definition type + `4` `rfl` checks, `18` full-type checks, `5` concrete multi-clause boundary instantiations, and `18` `#print axioms` guards in `Test.lean` = `448` repo-wide across `66` modules / `47,054` LOC, all `[propext, Classical.choice, Quot.sound]`):* `isInTMSubshift_thueMorseBit`, `tmHexVal_thueMorseBit`, `isInTMSubshift_shift`, `isInTMSubshift_comp`, `irrational_tmHexVal_of_isInTMSubshift`, `tmHexVal_orbit_not_mem_Ioo`, and `tmHexVal_injOn_tmSubshift`; `irrational_critical_avoidance_pair_alternation_and_occupancy` (eliminating irrational boundary orbits spending `≥ 3` consecutive late steps in `(0, τ_{TM}]` or `[1 - τ_{TM}, 1)`, whereas the fractional orbit of `PiDisjunctivity.dipoleLimit K b` visits `[1/5, 4/15] ⊂ (τ_{TM}, 1 - τ_{TM})` at every index `n` via `dipoleLimit_fract_mem_Icc`), `lacunaryHexZeroFConst_avoid_one_sixteenth_and_visit_thueMorse`, and `irrational_critical_avoidance_omega_limit_tmSubshift` (necessary forward `Ω_{TM}` `ω`-limit consequences; converse false via `∏_{k ≥ 1} μ^k(0111)`); `irrational_cofinal_fract_mem_Ioo_left_thueMorse`, `irrational_cofinal_fract_mem_Ioo_right_thueMorse` (proved via `Ω_{TM}` interior clustering `I1`), and `pi_orbit_and_bbpRecurrence_cofinal_asymmetric_thueMorse`; and `bbpPartialSumRat_succ_add_self`, `irrational_avoid_supercritical_seventeen_norm_dichotomy` (`∀ τ' < 271/4352`), `irrational_critical_avoidance_parity_norm_split`, `bbp_supercritical_mem_Ioo_of_two_parity_ge_15_div_256` (removing `+ ε` and pushing past `τ_{TM}` to all `δ < 271/4352` via `supercritical_parity_switch_sum_id`), and `bbp_supercritical_mem_Ioo_of_parity_free_gap_or_upper_wall` (removing **both** `+ ε` and `∀ r < 2` via cofinal hits of `D_s = ratCircleNorm (17 S_s^{(A)} + A(s + 1))` in `[15/256, 1/16]` or `≥ 271/4096`).
  2. *Frozen Cycle 11 exact-arithmetic diagnostics & `#2` Scout `(S3)` paper + finite-prefix resolution (`cycle11_probe_v2.py`, `21,377` bytes, SHA-256 `4bb552c0b2a132da61b0920bb36cb650ccd9d9c8ccac06cf560dd241ca135bf8`, receipt `receipt_v2.txt`, `1,357` bytes, SHA-256 `c2a88d5f9ea1e793ed96d41b3437773b2c3a164b8d25e21ad4127c0b2222e70a`, embedded verbatim in [m4-thuemorse-subshift.md §3](m4-thuemorse-subshift.md#3-frozen-cycle-11-probe-source-v2-and-execution-receipt)):* **Part A:** Certifies `271/4352 = H(0 1 1 (0 1)^∞) > δ_* = 622701683 / 10^{10} > τ_{TM}`, `0 < M_{lo} < M_{hi} < 15/256 < 1/16 < L_{lo} < L_{hi} < U_{lo} < U_{hi} < 271/4096 < 1/2`, and across `13 ≤ s ≤ 259` (`247` steps: `123` even, `124` odd, `390240 / 10^9 ≤ min_thresh_margin < 390241 / 10^9` with strict boundary separation and exact `12`-step lookahead certification matching `realCircleNorm (17 · 16^s · π)`) finds `111 / 123` even & `115 / 124` odd `≥ 15/256` hits, `0 / 247` `[15/256, 1/16]` hits, and **`222 / 247` (`89.9%`)** parity-free upper-wall `≥ 271/4096` hits (`v_{17}` record-high running maxima `[(1, 1), (35, 2)]` and `17` consecutive-step increases on `1 ≤ s ≤ 259`), vs. `0` gap and `0` upper-wall hits on `τ_{TM}`, `16 τ_{TM}`, `(01)^3 t` (`s ≥ 6`), and `u_*(2)` (`s ≥ 2`), plus `lacunaryHexZeroFConst` critical hits `[r^2 - 1 : 1 ≤ r ≤ 10]` on `0..100` (finite witnesses validating non-vacuity while cofinality `∀ N_0, ∃ s ≥ N_0` remains open). **Part B (`#2` Scout `(S3)`):** Proves on paper that `2^{\aleph_0}` non-`2`-automatic, non-`2`-Mahler (`∉ 𝓜_2`, §3.3) transcendental avoiders exist inside `Ω_{TM}` (`S_k^{\min} < 2^k`) AND satisfy the self-contained uniform irrationality-exponent bound `μ(H(u)) ≤ 6 < 7.10321` (`I6`, without relying on external Mahler literature; Zeilberger–Zudilin 2020 `μ(π) < 7.10321`, `arXiv:1912.06345v2` p. 1), establishes the canonical decomposition `v = a^{S_1^{\min}(v)} μ(v')` (`S_k^{\min} = ∑_{i < k} m_i 2^i`, yielding a 4-way disjoint offset partition *(i)*, *(ii)*, *(ii')*, *(iii)*), proves regime *(iii)* `sup_k (S_k^{\min} - 2^k) = ∞` is uncountably non-empty via `u_*(m) = ∏_{k ≥ 0} (μ^k(0))^{m_k}` (separating the individual `2`-automatic / `𝓜_2` examples `[2, 6, 14, 30, 62, 126]` at `m_k = 2` and run-bounded `[1, 5, 13, 29, 61, 125]` avoiding `000`/`111` while containing `(01)^3` at `1..6` for `(1, 2, 2, ...)`, and the individual **non-`2`-automatic** superlinear witness `[2, 8, 24, 64, 160, 384] = [K · 2^K]` at `m_k = k + 2` per `D20`, plus `[1, 3, 7, 15, 31, 63]` at `m_k = 1` and `[0, 6, 6, 6, 6, 6]` on `(01)^3 t`, from `2^{\aleph_0}` non-`2`-automatic, non-`𝓜_2` transcendental run-bounded `m_0 = 1, m_k ∈ {2, 3}` and arbitrarily fast-growing `m_k ∈ {M_k, M_k + 1}` subfamilies), proves the self-contained uniform bound `μ(H(u_*(m))) ≤ 5 < 7.10321` across the `2^{\aleph_0}` run-bounded regime-*(iii)* subfamily `m_0 = 1, m_2 = 3, m_i ∈ {2, 3}` (`i ≥ 1, i ≠ 2`, `I9`), and shows prefix-square stammering `|U_k| < 3 |V_k|` (`max |U|/|V| = 2` on `0 ≤ p < 128`) confirms Adamczewski–Bugeaud transcendence (two-copy stammering gives lower bounds `∈ (5/4, 2]` on the selected `Ω_{TM}` squares and `> 1 + 1/(B + 1)` for bounded `1 ≤ m_i ≤ B` in `u_*(m)`, while high-multiplicity families such as `m_i = 30` when `8 ∣ i` and `m_i = 2` otherwise exceed `10`)—**parking the tested standalone and joint `(S3)` exclusions in both `Ω_{TM}` and regime *(iii)* at `Gate 1`**.
  3. *π obligation before and after:* `V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain **open**; `ThueMorseSubshift.lean` kernel-checks necessary `Ω_{TM}` `ω`-limit consequences, sharp one-sided thresholds, and parity-free zero-`ε` supercritical `271 / 4352` depth-one BBP conditional consumers (leaving BBP direct-`V` `R_same = 2` unchanged).
- **Repair or synthesis** — Both Carbon (`f94ba706...`) and unprimed Astra (`01a2b189`, `7a3ab7bc...`) independently derived `u_*(m)` with `S_K^{\min} = ∑_{k < K} m_k 2^k` and the `Gate 1` parking verdict on `(S3)`; Astra contributed the supercritical rational threshold `271 / 4352 = H(0 1 1 (0 1)^∞)`, the parity-free upper wall `271 / 4096`, and the conditional `μ(π) < 8` positive-tail disjunction, which Carbon synthesized with a zero-`sorry` alternating-chain parity-locking proof (`supercritical_parity_switch_sum_id`) and a `9 P`-window Thue–Morse factor non-periodicity theorem. Initial Cycle 11 independent acceptance review (`01a2b1c5-5e16-77e0-a476-563e76e35354`) found `0` defects in the `18` public Lean theorem contracts and surfaced `D1–D12`, `I1–I5`, and `Q1–Q4` (period-`2` cube `(01)^3` in `u_*(1, 2, 2, ...)`, retraction of Astra's informal completely monotone dyadic perturbation sketch, removal of the false `≤ 4` periodic-approximation upper bound + exact Bugeaud 2011 / outward-rounded Zeilberger–Zudilin `< 7.10321` citations + standalone `(S3)` parking scope, forward-only `Ω_{TM}` `ω`-limit wording + `∏_{k ≥ 1} μ^k(0111)` counterexample, 4-way disjoint offset partition + `𝓜_2` countability proof, cofinal `1 ≤ j_k ≤ m_k + 3` witness selection in §1.2(1), `149`-line Lean proof simplification in `ThueMorseSubshift.lean` via `I1–I3`, transition trigger + eventual circle-norm Frame Card wording, scaled-tail comment + record-high vs. `17` consecutive-step `v_{17}` increases + boundary assertions in `cycle11_probe_v2.py`, finite-prefix vs. paper-proof attribution, and `n = 0, 1, 2, 3` `Test.lean` instantiation), and Focused Recheck 1 (`01a2b1de-0773-7551-9f0b-ec00087a6ffd`) verified `0` Lean defects, contributed the self-contained uniform `μ(H(u)) ≤ 6` theorem across all `u ∈ Ω_{TM}` (`I6`), and surfaced `D13–D19`, `I6–I8`, and `Q5` (`H(Ω_{TM})` permanent-vs.-eventual proximity qualifier, `Ω_{TM}` vs. bounded-multiplicity `1 + 1/(B + 1)` two-copy lower-bound domain + full `m_i = 30` on `8 ∣ i`, `m_i = 2` elsewhere specification, disposition accuracy on `S_k^{\min} < 2^k` / doublet band / reduced-denominator `v_{17}` / `𝓜_2` `i_0`-extraction / `dipoleLimit_fract_mem_Icc` fractional orbit / receipt & radius citations, individual `2`-automatic `u_*(1, 2, 2, ...)` vs. `2^{\aleph_0}` `m_0 = 1, m_k ∈ {2, 3}` continuum separation, and `9 P` / prefix-length-induction `u_*(m)` explanations), Focused Recheck 2 (`01a2b1ed-24ca-7e43-b1e9-866fd9007f65`) verified `0` Lean defects and verified `I6`/`I8`, contributed the self-contained `μ(H(u_*(m))) ≤ 5` theorem on `2^{\aleph_0}` run-bounded regime-*(iii)* words (`I9`) and the `2`-kernel non-`2`-automaticity proof for `u_*(k + 2)` (`D20`), and surfaced `D20–D21`, `I9–I10`, and `Q6`, and Focused Recheck 3 (`01a2b1f8-4dbc-7613-8ba5-73413e0bd093`) verified `D1–D21`, `I1–I10`, and `Q1–Q6` and recommended Cycle 11 acceptance (`0` remaining defects, `0` remaining open questions; `I11` Frame Card sentence separation applied, `I12` optional cube-free `z = 00 μ(z̄)` paper construction deferred per reviewer note).
- **If consulted** — Pre-recorded Carbon provisional analysis (`f94ba706...`), then consulted unprimed read-only `gpt-6.3-astra` exploration helper (`01a2b189-8ca7-77f3-a2aa-473d4e5815b4`; OpenAI `m4-usage` readings on `reset_at = 2027-01-02T04:13:57.000000Z`: pre-helper `2026-12-26T08:46:51.096163Z` `94%` remaining, post-helper `2026-12-26T08:57:12.481718Z` `94%` remaining, pre-review `2026-12-26T09:37:38.645639Z` and `2026-12-26T09:53:02.577743Z` `93%` remaining, post-initial-review `2026-12-26T09:58:55.264174Z` `93%` remaining, pre-recheck-1 `2026-12-26T10:18:33.620525Z` `93%` remaining, post-recheck-1 `2026-12-26T10:27:30.289194Z` `93%` remaining, pre-recheck-2 `2026-12-26T10:36:42.854386Z` `93%` remaining, post-recheck-2 `2026-12-26T10:42:33.154023Z` `93%` remaining, pre-recheck-3 `2026-12-26T10:48:51.283533Z` `93%` remaining, post-recheck-3 `2026-12-26T10:53:25.437952Z` `92%` remaining, `credit_balance = 31793.4978140000` unchanged, `0` banked resets redeemed).
- **Decision** — Park the tested standalone and joint `(S3)` exclusions in both `Ω_{TM}` (`μ ≤ 6`) and regime *(iii)* (`μ ≤ 5`) at `Gate 1` in [current M4 priorities](proof-plan.md#current-m4-priorities) and [m4-non-bbp-candidate-bases.md §7](m4-non-bbp-candidate-bases.md#7-research-cycle-11-s3-thuemorse-subshift-closure-canonical-minimal-offset-decomposition-and-gate-1-parking-2026-12-26-utc), refresh the Plain-English Frame Card in [m4-handoff.md](m4-handoff.md), and advance immediately to the scheduled **Research cycle 12 Strategy Review, Level `2.5` Basis-Point Audit across the 5-coordinate menu of `π`, Plain-English Frame Card update, and 3-cycle (`Cycles 10–12`) Pre-Review Evidence Reconciliation evaluation** (`R_same = 2` preserved on BBP direct-`V` phase selection).
- **Review when due** — Independent read-only `gpt-6.3-astra` changed-file acceptance review completed across initial pass (`01a2b1c5-5e16-77e0-a476-563e76e35354`) and three focused rechecks (`01a2b1de-0773-7551-9f0b-ec00087a6ffd`, `01a2b1ed-24ca-7e43-b1e9-866fd9007f65`, `01a2b1f8-4dbc-7613-8ba5-73413e0bd093`; OpenAI meter `93% → 92%` remaining across `2026-12-26T09:53:02.577743Z` to `2026-12-26T10:53:25.437952Z` on window `reset_at = 2027-01-02T04:13:57.000000Z`, `credit_balance = 31793.4978140000` unchanged, `0` banked resets redeemed): `0` Lean proof or theorem-contract defects, `21` documentation/checker/reporting defects (`D1–D21`) fixed (`0` remaining defects), `10` nonblocking improvements (`I1–I6, I8–I11`) implemented + `2` (`I7, I12`) deferred per reviewer recommendation, and `6` evidence questions (`Q1–Q6`) resolved (`0` remaining questions) ([review record](agy-reports/m4-continuation-review.md#research-cycle-11--2026-12-26-utc)); scheduled Strategy Review, Level `2.5` Basis-Point Audit, and pre-review reconciliation evaluation due next at **cycle 12**, and next Process Review due at **cycle 18**.


## Research cycle 12 & Scheduled Strategy, Basis-Point, and Reconciliation Review · 2026-12-26 · `Z[1/3]` valuation-preserving BBP steering obstruction, all-order Hausdorff rigidity, and $C_{256}$ restricted-digit approximation scout

- **Before** — Cycle 11 (`b545b69`, [`ThueMorseSubshift.lean`](../PiDisjunctivity/BBP/ThueMorseSubshift.lean) + `(S3)` `Gate 1` screen) kernel-checked $\Omega_{\mathrm{TM}}$ subshift dynamics, balanced `{0, F}` pair alternation (`irrational_critical_avoidance_pair_alternation_and_occupancy`), sharp one-sided thresholds, and the two zero-$\varepsilon$ supercritical `271 / 4352` depth-one BBP conditional consumers—the **two-parity** consumer `bbp_supercritical_mem_Ioo_of_two_parity_ge_15_div_256` (`111 / 123` even and `115 / 124` odd finite `≥ 15/256` hits on $13 \le s \le 259$) and the **parity-free** consumer `bbp_supercritical_mem_Ioo_of_parity_free_gap_or_upper_wall` (`0 / 247` finite `[15/256, 1/16]` gap hits and `222 / 247` finite `≥ 271/4096` upper-wall hits on $13 \le s \le 259$, with cofinality open on both)—parked the tested standalone and joint `(S3)` exclusions (`2`-automaticity, $\mathcal{M}_2$, stammering, $\mu(\pi) < 7.10321$, and $S_k^{\min} < 2^k$) at `Gate 1` via $2^{\aleph_0}$ avoiders with $\mu \le 6$ in $\Omega_{\mathrm{TM}}$ and $\mu \le 5$ in run-bounded regime *(iii)*, and queued the scheduled **Cycle 12 Strategy Review, second five-coordinate Level `2.5` Basis-Point Audit, Plain-English Frame Card update, and 3-cycle (`Cycles 10–12`) Pre-Review Evidence Reconciliation & `K = 2` portfolio evaluation** (`R_same = 2` preserved on BBP direct-`V` phase selection). `V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remained open.
- **Choice** — Pre-recorded Carbon's provisional Strategy Review, 5-coordinate audit, and 3-cycle reconciliation assessment (`scratch/cycle12_carbon_provisional.md`, `13,619` bytes, SHA-256 `1ea7c111ca664d5561747a1f166bcd416f3bd4eda7aab9a099225293d51aba63`) and pre-executed `/tmp/pi-m4-cycle12-audit-probe-20261226/cycle12_audit_probe.py` (`21,107` bytes, SHA-256 `ded5a5636188ac8234b1f6f44a2917ace6969446d178538f1748a065e90b847e`, receipt `16e7ded8a32b0f14...`), consulted an unprimed read-only `gpt-6.3-astra` strategist (`01a2b213-12b4-7303-a3de-5923a18ca4b6`, `/tmp/pi-m4-cycle12-astra-strategy-20261226/response.md`, `28,804` bytes, SHA-256 `725e9b6dd433890d55a0562049fb068b0f954fd79ff6ad3ac2922eb955ba3bb9`) with Carbon's ranking withheld, verified and froze the synthesized three-part exact-arithmetic probe `/tmp/pi-m4-cycle12-audit-probe-20261226/cycle12_audit_probe_v3.py` (`29,266` bytes, SHA-256 `0d8e5d3dca2430fb2a4c2fe4db6661d4f3f3893ad477688a3f89826dd2f918a0`, receipt `receipt_v3.txt` `800` bytes, SHA-256 `4f6e1af7c5512415c2a7e6bc21d5d0fc3b986481061ef19cb473a3cc690adaa4`, `0` floats, fail-closed on `python3 -W error` and `python3 -W error -O`; superseding initial-review snapshot `v2` `e97ae4c0...`), and recorded the audit and process decisions in [m4-non-bbp-candidate-bases.md §8](m4-non-bbp-candidate-bases.md#8-research-cycle-12-level-25-basis-point-audit-denominator-preserving-bbp-steering-obstructions-and-c_256-restricted-digit-scout-contract-2026-12-26-utc), [retrospective-2026-12-26-m4-cycle12.md](retrospectives/retrospective-2026-12-26-m4-cycle12.md), [proof-plan.md](proof-plan.md#current-m4-priorities), [meta-proof-plan.md](meta-proof-plan.md#maintained-decisions-and-evidence), and [m4-handoff.md](m4-handoff.md) (`0` Lean files modified).
- **Test** — Audit all five defining coordinates of `π` against the four symmetric stopping/demotion triggers; test `(S2) + (S1)` multi-denominator quotient-lattice structure and inhomogeneous slab lower bounds across `(S1-B/C/D)`; test candidate BBP supercritical separators (`v_2(\operatorname{den}) \le 1`, finite-$K$ monotonicity, odd polynomial coefficients, and exponential mixed-prefix reduced-denominator growth) against `15 × CancellingDipole` and smooth $\mathbb{Z}[1/3]$ BBP perturbations; identify surviving cross-coordinate joins; and evaluate the 3-cycle (`Cycles 10–12`) Pre-Review Evidence Reconciliation Pass against the Cycle 9 rollback rule (`> 5` min average without reducing focused rechecks below `3.5`, or duplication without catches) and `K = 2` portfolio accounting.
- **After** — [Audit & frozen probe owner](m4-non-bbp-candidate-bases.md#8-research-cycle-12-level-25-basis-point-audit-denominator-preserving-bbp-steering-obstructions-and-c_256-restricted-digit-scout-contract-2026-12-26-utc) and [Cycle 12 retrospective](retrospectives/retrospective-2026-12-26-m4-cycle12.md).
  1. *Quotient-lattice refinement & slab lower bound on `(S2) + (S1)` (`cycle12_audit_probe_v3.py` Part A):* For $m \ge 2$ approximations $u_j / q_j$ to $\theta = \pi / 4$ with at least two distinct fractions ($e_j = q_j \theta - u_j$, $g = \gcd_j q_j > 0$, $G = \gcd_{i < j} \lvert q_i u_j - q_j u_i\rvert > 0$), proves $u(\ker_{\mathbb{Z}}(q)) = (G / g)\mathbb{Z}$, $L_e(v) = \sum \lvert v_j\rvert \lvert e_j\rvert \ge \lvert u \cdot v\rvert \ge G / g \ge 1$ **for every $v \in \ker_{\mathbb{Z}}(q)$ with $u \cdot v \neq 0$** (while $K_0 = \ker_{\mathbb{Z}}(q) \cap \ker_{\mathbb{Z}}(u)$ has rank $m - 2 \ge 1$ for $m \ge 3$ and admits $q = (4, 5, 9), u = (3, 4, 7), v = (1, 1, -1) \in K_0$ with $L_e(v) = 2(\pi - 3) < 1$), and $L_e(c) \ge \lVert M \theta\rVert_{\mathbb{R}/\mathbb{Z}}$ for every $q \cdot c = M$ (while consecutive unimodular convergents admit $c \in \mathbb{Z}^2$ with $L_e(c) \le \lVert M \theta\rVert + 2\lvert M e_n e_{n+1}\rvert$, reproducing the single-return distance); verified across `300` primitive pair checks, `30` $m = 3$ cross-product joint-kernel checks, and `316` inhomogeneous checks on `(S1-B)` ($1 \le n \le 20$), `(S1-C)` ($1 \le n \le 18$), and `(S1-D)` ($1 \le n \le 24$, where $5 \mid q_n$ holds on $2 \le n \le 24$ while $p = 11$ yields `22` tested solvable $(m, \mathrm{start}, t)$ window–exponent instances across $t \in \{4, 8, 12\}$).
  2. *Denominator-preserving BBP supercritical steering obstructions & paper all-order Hausdorff discriminator (`cycle12_audit_probe_v3.py` Parts B & C + §8.2(4)):* Proves $\operatorname{Odd}(\operatorname{den}(A(n)))$ for all $n \ge 0$ (`-2/(8n+4) - 1/(8n+6) = -(3n+2)/((2n+1)(4n+3))`); verifies the $K = 1$ `15 × CancellingDipole` mathematical replica ($X^* = 48 + \tau_{\mathrm{TM}} / 16^{11663}$, `11,792` forcing entries `0..11,791`, globally certified complete start-map scan via $(m+1)^3 < 16 m^3$, `even_ge:43,odd_ge:0,gap:0,wall:0` on `11,663..11,790`, `111`-bit odd denominator / `9` milli-bits/step); and proves on paper + verifies on a $K = 2, d = 5, L = 16, C = 3^{32}$ instance ($0 \le n \le 880$) that Astra `01a2b213`'s smooth $\mathbb{Z}[1/3]$ perturbation $M_3(0) = A(0) = 47/15$, $M_3(n) = A(n) + R_n - 16 R_{n-1}$ ($R_n \in B_n^{-1}\mathbb{Z} \subset \mathbb{Z}[1/3]$ rounding $16^n(X - \pi)$ for critical avoider $X = (\lfloor 16^L \pi \rfloor + \tau_{\mathrm{TM}}) / 16^L$) simultaneously preserves $M_3(0) = 47/15$, strictly odd polynomial coefficient denominators, any prescribed finite order $K$ of strict alternating-difference monotonicity, AND **exact reduced-denominator $p$-adic valuations $v_p(\operatorname{den}(\cdot))_{M_3} = v_p(\operatorname{den}(\cdot))_A$ for every prime $p \neq 3$** on $M_3(n)$, $S_n^{(M_3)}$, and $17 S_s^{(M_3)} + M_3(s + 1)$ (`exact_non3_den_match_0_879:True`, `8,610` non-$3$ milli-bits/step at $s = 879$, certified $s = 750$ tail-plus-grid margin, and `even_ge:0,odd_ge:42,gap:0,wall:0` across $750 \le s \le 877$; logarithmic denominator difference $\le \log B_{s+1} = O(\log s)$ elementarily, while primes $4s + 7 < p \le 8s + 5$ with $p \equiv 1 \pmod 4$ survive in both mixed-prefix denominators for $s \ge 3$, giving $\liminf s^{-1}\log\operatorname{den} \ge 2 > 0$ via PNT in APs mod $4$), while proving on paper that **all-order** complete monotonicity ($\lim M(n) = 0$) + finite-prime-support polynomial perturbation $M(n) - A(n) \in \mathbb{Z}[S^{-1}]$ ($\operatorname{den} \le C'(n+1)^D$, $D \in \mathbb{N}$) collapses at $k = \lvert S\rvert D + 1$ (via Weierstrass on $u^{N_*} d\nu(u)$) to $M(n) = A(n)$ for all $n \ge 1$.
  3. *New paper $C_{256}$ restricted-digit rational-approximation `#2` Scout join, provisional 3-cycle reconciliation verdict & $\pi$ obligation before/after:* Proves on paper that eventual avoidance of `Ioo τ' (1 - τ')` ($\tau' < 271/4352$) places $\{16^N \pi\}$ along $N \ge M_1, N \equiv M_1 \pmod 2$ inside $C_{256} = \{\sum_{j \ge 1} c_j 256^{-j} : c_j \in \{15, 240\}\}$ ($\dim_H = 1/8$), forcing $d_{C_{256}}(Q_n) \le \max(4 \cdot 16^{M_1}, 128)\,\lvert e_n\rvert$ for every reduced $u_n / (2^{a_n} Q_n) \to \pi / 4$, whereas Farey separation bounds reduced fractions $P / Q$ ($T \le Q < 2T, \gcd(P, Q) = 1$) with $\min_{x \in C_{256}} \lvert Q x - P\rvert \le T^{-\sigma}$—and hence **distinct exceptional denominators** $T \le Q < 2T$ with $d_{C_{256}}(Q) \le T^{-\sigma}$ ($0 < \sigma \le 1$)—by $O(T^{(9 - 7\sigma)/8}) = o(T)$ for $1/7 < \sigma \le 1$. Across Cycles 10–12, observed mean review passes were `4.0` (`3.0` focused rechecks, with $r_{10} = r_{11} = r_{12} = 3$) vs. `4.5` (`3.5` focused rechecks) across Cycles 7–8 (without claiming causation), while initial checklist wall time averaged `2.90` min (`< 5` min ceiling, `12` total catches, `0` Lean defects across `35` public theorems, and `~3.5` min cumulative Cycle 12 delta-recheck time), so Carbon's 7-point pass is retained through Cycle 18 with a bounded-cost (`< 2` min/recheck, tracked separately) delta-recheck literal-signature/receipt/attribution sharpening; `K = 2` (`~80% / ~20%`) is retained with timed Core vs. Scout wall-clock minutes. `V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain **open** (`0` Lean declarations added; BBP direct-`V` `R_same = 2` preserved).
- **Repair or synthesis** — Carbon's pre-consultation assessment (`1ea7c111...`) and initial probe (`ded5a563...`) retired bounded $2$-adic valuation + finite-$K$ monotonicity + odd polynomial denominators via `15 × CancellingDipole` and provisionally proposed formalizing BBP's exponential odd-denominator growth in Lean; **unprimed Astra (`01a2b213`, `725e9b6d...`) overturned that provisional Lean formalization before any Lean spend** by exhibiting the smooth $\mathbb{Z}[1/3]$ prime-valuation-preserving perturbation $M_3$ + paper all-order Hausdorff collapse theorem, qualifying Part A via $u(\ker_{\mathbb{Z}}(q)) = (G / g)\mathbb{Z}$ and $\operatorname{rank} K_0 \ge m - 2$, and contributing the paper $C_{256}$ ($\dim_H = 1/8$) restricted-digit rational-approximation Scout join, with the three executable arithmetic checks (Part A finite `(S1-B/C/D)` checks, Part B $K = 1$ `15 × CancellingDipole` replica, Part C finite $K = 2, L = 16$ $M_3$ instance) verified and frozen in `cycle12_audit_probe_v3.py` (`0d8e5d3d...`). Initial Cycle 12 independent acceptance review (`01a2b235-d6e9-78e1-a432-d060396a3162`), Focused Recheck 1 (`01a2b245-d13c-7772-8d34-6e4114f3ab96`), Focused Recheck 2 (`01a2b24d-7104-7581-83d7-28a0be52c318`), and Focused Recheck 3 (`01a2b253-8cbf-77d3-aae9-0ea2f9348316`, `92% → 92%` remaining across all four passes) resolved `D1`–`D14`, `I1`–`I6`, and `Q1`–`Q3` and recommended Cycle 12 acceptance (`0` remaining defects, `0` remaining open questions).
- **If consulted** — Pre-recorded Carbon provisional assessment (`1ea7c111...`), then consulted unprimed read-only `gpt-6.3-astra` strategist (`01a2b213-12b4-7303-a3de-5923a18ca4b6`; OpenAI `m4-usage` readings on `reset_at = 2027-01-02T04:13:57.000000Z`: Cycle 12 start `2026-12-26T11:00:35.916580Z` `92%` remaining, pre-consultation `2026-12-26T11:17:46.152865Z` `92%` remaining, post-consultation `2026-12-26T11:27:37.661197Z` `92%` remaining, pre-initial-review `2026-12-26T11:55:42.217373Z` `92%` remaining, post-initial-review `2026-12-26T12:01:54.566881Z` `92%` remaining, pre-recheck-1 `2026-12-26T12:13:21.771344Z` `92%` remaining, post-recheck-1 `2026-12-26T12:17:53.954106Z` `92%` remaining, pre-recheck-2 `2026-12-26T12:21:51.903572Z` `92%` remaining, post-recheck-2 `2026-12-26T12:25:20.538405Z` `92%` remaining, pre-recheck-3 `2026-12-26T12:28:31.316955Z` `92%` remaining, post-recheck-3 `2026-12-26T12:31:14.901931Z` `92%` remaining, `credit_balance = 31793.4978140000` unchanged, `0` banked resets redeemed).
- **Decision** — Retire bounded $2$-adic valuation, finite-$K$ monotonicity, and exponential reduced-denominator growth / non-$3$ prime-valuation agreement as standalone supercritical mechanisms in [current M4 priorities](proof-plan.md#current-m4-priorities), refresh the Plain-English Frame Card in [m4-handoff.md](m4-handoff.md), retain Pre-Review Evidence Reconciliation + bounded-cost `< 2`-min delta-recheck reconciliation, and execute **Research cycle 13** under `K = 2` (`~80% / ~20%`, both tracks at `Gate 0`–`Gate 1` paper/Python initially with `0` unscreened Lean spend and recorded Core vs. Scout wall-clock minutes): **Core (`~80%`)** — test whether all-order Hausdorff complete monotonicity or global fixed-degree $A(n) \in \mathbb{Q}(n)$ yields quantitative phase leverage on $D_s$ beyond uniqueness (or whether an irrational-sum $X \notin \mathbb{Q}$ all-order completely monotone moving-odd-denominator series can also avoid $(\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$, `I2`); **`#2` Scout (`~20%`)** — build a terminating exact branch-and-bound interval-tree solver for $d_{C_{256}}(Q)$ (`I4`, `I5`) and test $d_{C_{256}}(Q_n) / \lvert e_n\rvert$ across `(S1-B/C/D)` and $\pi/4$ convergents against matching avoiding controls (`IMP-2` and $K = 1$ `15 * dipoleLimit` / $M_3$ approximants, including delayed dipole $12/1$, `I1`, `D11`).
- **Review when due** — Independent read-only `gpt-6.3-astra` changed-file acceptance review completed across initial pass (`01a2b235-d6e9-78e1-a432-d060396a3162`) and three focused rechecks (`01a2b245-d13c-7772-8d34-6e4114f3ab96`, `01a2b24d-7104-7581-83d7-28a0be52c318`, `01a2b253-8cbf-77d3-aae9-0ea2f9348316`, strictly separate from advisory strategist `01a2b213-12b4-7303-a3de-5923a18ca4b6`; OpenAI meter `92% → 92%` remaining across `2026-12-26T11:55:42.217373Z` to `2026-12-26T12:31:14.901931Z` on window `reset_at = 2027-01-02T04:13:57.000000Z`, `credit_balance = 31793.4978140000` unchanged, `0` banked resets redeemed): `14` documentation/summary/reporting defects (`D1–D14`) fixed (`0` remaining defects), `6` nonblocking improvements (`I1–I6`) implemented (`0` deferred), and `3` evidence questions (`Q1–Q3`) resolved (`0` remaining questions) ([review record](agy-reports/m4-continuation-review.md#research-cycle-12--2026-12-26-utc)); next scheduled Strategy Review & Level `2.5` Basis-Point Audit due at **cycle 15** (`R_same = 2` preserved on BBP direct-`V` phase selection), and next 9-Cycle Process Review due at **cycle 18**.
## Research cycle 13 · 2026-12-26 · All-order Hausdorff denominator-degree dichotomy, diagonal Pade scale barrier, and terminating `C_256` Cantor proximity solver

- **Before** — Cycle 12 (`9bb9a14`, Strategy Review, second five-coordinate Level `2.5` Basis-Point Audit, `cycle12_audit_probe_v3.py`, and 3-cycle Pre-Review Evidence Reconciliation review) retired bounded $2$-adic valuation (`Odd(den)`), finite-$K$ monotonicity, and exponential mixed-prefix reduced-denominator growth / non-$3$ prime-valuation agreement as standalone supercritical separators via Astra `01a2b213`'s smooth $\mathbb{Z}[1/3]$ perturbation $M_3$, proved finite-prime-support polynomial perturbations $M(n) - A(n) \in \mathbb{Z}[S^{-1}]$ ($\operatorname{den} \le C'(n+1)^D$, $D \in \mathbb{N}$) collapse under all-order Hausdorff complete monotonicity with $\lim_{n \to \infty} M(n) = 0$ to $M(n) = A(n)$ for all $n \ge 1$, reduced supercritical avoidance ($\tau' < 271/4352$) along aligned odd denominators $Q_n$ of $\pi/4$ approximants to $d_{C_{256}}(Q_n) \le \max(4 \cdot 16^{M_1}, 128)\,\lvert e_n\rvert$ on $C_{256}$ ($\dim_H = 1/8$, Farey exceptional-denominator count $O(T^{(9 - 7\sigma)/8}) = o(T)$ for $1/7 < \sigma \le 1$), and pre-committed Cycle 13 to `K = 2` (`~80% Core / ~20% #2 Scout`, both tracks at `Gate 0`–`Gate 1` paper/Python with `0` unscreened Lean spend and separately timed Core vs. Scout wall-clock minutes; `R_same = 2` preserved on BBP direct-`V` phase selection). `V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remained open.
- **Choice** — Timed Core (`32.04` min, `77.1%`) vs. `#2` Scout (`9.54` min, `22.9%`) across `41.58` min of research work (`12:35:37Z`–`13:17:12Z`): pre-executed `/tmp/pi-m4-cycle13-probes-20261226/cycle13_probe_v1.py` (`31,638` bytes, SHA-256 `6cca5774a73e18c065c0dd69d37bcff902628c2b592a16eaf601aefe8302e37c`, receipt `receipt_v1.txt` `1,590` bytes, SHA-256 `5a559657737666622f8ad7080f0d852e18701636115c367d83650788c7f98fc4`) and pre-recorded Carbon's provisional assessment (`scratch/cycle13_carbon_provisional.md`, `8,061` bytes, SHA-256 `f12ce7bd584b17f3a087abfeccc117c153be5d35a5a462f0f54421efaf9597e7`), consulted an unprimed read-only `gpt-6.3-astra` exploration helper (`01a2b272-8fd5-71a0-a085-7a9c68ba8b0a`, `/tmp/pi-m4-cycle13-astra-explore-20261226/prompt.md` `11,498` bytes, SHA-256 `8762aeee322a45c5f9c7c8217c7f4b0c0aca2cea43fd2773fec2e5825a9c9399`; `response.md` `14,391` bytes, SHA-256 `19decfda9b8a7b88b074c4960fb27dbb387b6c74a6ba9bd561b5501a8b8d485e`, `0` tool calls) with Carbon's construction, numbers, and ranking withheld, audited every returned paper proof step (`0` Lean files modified, `D10`), verified finite exact-arithmetic instances in `/tmp/pi-m4-cycle13-probes-20261226/cycle13_probe_v5.py` (`46,732` bytes, SHA-256 `3afcac6ad959fd7c5fa4ccddc3e8ddaa449462f9f786de265040d2eb4b8d4f22`, receipt `receipt_v5.txt` `2,576` bytes, SHA-256 `33469c1993ef978463d4560f158b21d34f4fe516c612614ba2a4a108d4b5406a`, `0` floats via `ast.walk`, byte-identical stdout under `python3 -W error` and `python3 -W error -O`; superseding `v2` `58d9110d...`, `v3` `ef759c9e...`, and `v4` `66d7acb1...`), and recorded the paper proofs and frozen finite checks in [m4-non-bbp-candidate-bases.md §9](m4-non-bbp-candidate-bases.md#9-research-cycle-13-all-order-hausdorff-dichotomy-pade-scale-barrier-and-terminating-c_256-cantor-proximity-solver-2026-12-26-utc), [proof-plan.md](proof-plan.md#current-m4-priorities), and [m4-handoff.md](m4-handoff.md).
- **Test** — On Core: test both unrestricted (no polynomial denominator bound, `Q2`) and polynomially bounded ($\operatorname{den}(M(n)) \le C(n+1)^D$, unrestricted moving primes) all-order Hausdorff completely monotone rational sequences with irrational sum $X \notin \mathbb{Q}$ (`I2`), $M(0) = 47/15$, BBP leading decay $15/(64 n^2)$, and odd denominators for critical/supercritical avoidance, and test whether backward-difference or diagonal `[m - 1 / m]` Padé eliminations on $A(n) \in \mathbb{Q}(n)$ at $z = 1/16$ supply a quantitative non-collapse bound or hit an explicit excess-denominator barrier. On `#2` Scout: build a terminating exact branch-and-bound interval-tree solver for $d_{C_{256}}(Q)$ with modulo-$Q$ periodic cycle detection (`I4`, `I3`), independent depth-`3` hull oracle validation (`I2`), and fail-closed `INCONCLUSIVE` threshold-straddling reporting (`I5`), evaluate $d_{C_{256}}(Q_n) / \lvert e_n\rvert$ across `(S1-B/C/D)` and $\pi/4$ convergents against 5 avoiding controls (`IMP-2`, shifted $\Omega_{\mathrm{TM}}$, delayed $K = 1$ dipole $12/1$, $L = 8$ delayed avoider of $M_{\mathrm{CM}}$, and $L = 16$ Cycle 12 $M_3 / 4$ target, `I1`, `D11`, `Q3`), and test whether smooth / `lcm`-divisible denominators force an analytic `Gate 2` lower bound on $d_{C_{256}}(Q)$.
- **After** — [Mathematical & frozen-probe owner](m4-non-bbp-candidate-bases.md#9-research-cycle-13-all-order-hausdorff-dichotomy-pade-scale-barrier-and-terminating-c_256-cantor-proximity-solver-2026-12-26-utc).
  1. *Core all-order Hausdorff denominator-degree dichotomy & linear-elimination scale barriers (`cycle13_probe_v5.py` Part A finite checks + general paper theorems in §9.1, `0` new Lean declarations, `D10`):* (a) **Unrestricted (no polynomial denominator bound) countermodel $M_{\mathrm{CM}}(n)$ (`Q2`, `D9`):** shifted-Jacobi Rodrigues densities $\Phi_k(t) = \frac{(-1)^k}{8^{k+3} k! (k+2)!}\frac{d^k}{dt^k}[t^{k-7/8}(1-t)^{k+2}]$ ($\lvert\Phi_k(t)\rvert \le \frac{1}{2 \cdot 8^{k+3}} t^{-7/8}(1-t)^2$) have moments $J_k(n) = 0$ ($n < k$) and $J_k(n) = \binom{n}{k}/\prod_{j=0}^{k+2}(8n+8j+1)$ ($n \ge k$), with Cauchy–Schwarz monotonicity $I_k / I_{k+1} \le I_1 / I_2 = \gamma_1 / (32\gamma_2) \in (108, 109)$ giving $\gamma_k / \gamma_{k+1} < 872(k + 3)$ for all $k \ge 1$; greedy $\mathbb{Z}[1/3]$ coefficients $c_k = m_k / B_k$ ($\lvert c_k\rvert \le 7/6 < 2$) targeting $X = (\lfloor 16^8 \pi \rfloor + \tau_{\mathrm{TM}}) / 16^8 \notin \mathbb{Q}$ keep $W_{M_{\mathrm{CM}}}(t) \ge \frac{55}{3584} t^{-7/8}(1 - t)^2 > 0$ (all-order strict Hausdorff complete monotonicity), $M_{\mathrm{CM}}(0) = 47/15$, $15/(64 n^2) + O(n^{-3})$ decay, strictly odd denominators (`11,792`-bit coeff den at $n = 880$, `16,545`-bit / `18,822` milli-bits/step mixed-prefix den at $s = 879$), and `even_ge:0,odd_ge:42,gap:0,wall:0` across $750 \le s \le 877$ (exact prefix `0..880` verified with zero series truncation at asserted separate $16^{-4600}$ enclosure widths `pi: 4602, tau: 1, gamma_max: 1` using `64` binary guard bits); (b) **Paper-only moving-prime polynomial-denominator Hausdorff rigidity (Astra `01a2b272` §1, audited on paper by Carbon; `D10`, `Q1`, `I4`):** for any finite signed Borel measure $\nu$ on $[0, 1]$ with $M(n) = \int_{[0, 1]} t^n\,d\nu(t) \in \mathbb{Q}$ and $\operatorname{den}(M(n)) \le C(n + 1)^D$ ($n \ge 1$, unrestricted prime support), $(d, d)$-bidegree Siegel pigeonhole ($(d+1)^2 > 2K, K = 2\lceil(D+1)d\rceil + 2 > d \implies \deg_Y P \ge 1$), inductive Rolle/Newton zero propagation ($\lvert q_n^d G(n)\rvert < C_2 N^{-2} < 1$), right-half-plane $H^\infty(\mathbb{D})$ Blaschke uniqueness (Rudin 1987 Ch. 15; Duren 1970 Ch. 2; primary print pages not cached in-repo), and Hilbert's Irreducibility Theorem over $\mathbb{Q}$ (Hilbert 1892; Lang 1983 Ch. 9 positive-integer specializations via thin-set density `0`; primary print pages not cached in-repo) prove $M(n) = U(n) / V(n) \in \mathbb{Q}(n)$ for all $n \ge 1$ ($\deg V \le D$, giving $\overline{\mathbb{Q}}$-linear Lerch transcendent values when $\deg U < \deg V$); (c) **Linear-elimination barriers at $z = 1/16$ (`D1`, `D2`, `D5`, `D6`):** BBP shadows $R_{N, \lfloor N/2 \rfloor}^{(A)}$ retain every prime $2N + 1 < p \le 4N + 1, p \equiv 1 \pmod 4$ ($p > 5$) at its unique index $j_p \le N/2$ with coefficient $16^{N - j_p}$ ($\log Q_{N, \lfloor N/2 \rfloor} \ge N + o(N)$ by PNT in APs mod $4$) and satisfy $\lvert 16^N \pi - R_{N, \lfloor N/2 \rfloor}^{(A)}\rvert > \frac{1}{82944}(32/135)^{\lfloor N/2 \rfloor}$ on $t \in [1/3, 2/3]$, proving $Q_{N, \lfloor N/2 \rfloor}\lvert 16^N \pi - R_{N, \lfloor N/2 \rfloor}^{(A)}\rvert \ge \exp((1 + \frac{1}{2}\log\frac{32}{135} + o(1))N) \to \infty$ (`37` prime checks and matching floored lower/upper certified integer bit-lengths `33 → 324` bits across `9/9` indices $N = 4..36$, `D19`, excluding §8.3(3)'s $T^{-\sigma} < 1$ ($\sigma > 0$) regime without conflating primitive $\gcd(P, Q) = 1$ with unrestricted $\le 1/2$), while diagonal `[m - 1 / m]` Padé polynomials satisfy $\log H_m \ge (6 + o(1)) m$ (first-entry prime survival + PNT in APs mod $4$, Davenport 2000 Ch. 20) and $16^m(Q_m(1/16)\pi - R_m(1/16)) > \frac{1}{1024 \cdot 256^m}$ (elementary $t = \sin^2\theta$ Parseval bound), giving $H_m 16^m \lvert Q_m(1/16)\pi - R_m(1/16)\rvert > \frac{H_m}{1024 \cdot 256^m} \ge \exp((6 - \log 256 + o(1)) m) \to \infty$ (`103` prime checks, strict same-sign enclosures, and `12 / 12` assertions $D_m > H_m$, $D_m\lvert Q_m(1/16)\pi - R_m(1/16)\rvert > 1$, and matching floored lower/upper certified integer bit-lengths across $1 \le m \le 12$ reaching `1,257` bits at $m = 12$, `D19`).
  2. *`#2` Scout terminating exact $d_{C_{256}}(Q)$ solver, finite `Gate 1` separation, smoothness obstruction & adversarial `lcm` cofactors (`cycle13_probe_v5.py` Part B + §9.2):* `solve_d_c256(Q)` (`501 / 501` brute-force agreement on odd $1 \le Q \le 1001$, `151 / 151` independent non-recurrence depth-`3` hull oracle agreement on odd $1 \le Q \le 301$ `I2`, post-transition cycle check catching period-`2` $16/257$ at `max_cycle_steps = 2` `I3`, unique zeros `{17, 257}`, Fermat zero `65537`, `d(51) = 211/256`, `d(255) = 31/256`, separate end-to-end capped solver vs. synthetic positive-enclosure `INCONCLUSIVE` checks `I2`) observes finite lower-ratio separation on `CF (π/4)` (`62` convergents up to `96`-bit $Q_n$, `62/62` exact, reaching `87` bits $> 2^{86}$) and `(S1-D)` (`14/24` exact rows up to `113`-bit $Q_{14}$, reaching max `21` bits $> 2^{20}$ at row `12` and `19` bits at row `14`; `10/24` rows `15..24` at `124..200` bits `INCONCLUSIVE` at `max_nodes = 16384`; evaluated `(S1-B)` rows `6..20` and `(S1-C)` rows `13..18`—including asserted unclosed rows `[16, 17, 18]` `D13`—certified at $d_{\mathrm{hi}}/\lvert e_n\rvert_{\mathrm{lo}} < 1$, `D7`, `D8`) against the $\max(4 \cdot 16^{M_1}, 128) = \max(2^{4 M_1 + 2}, 128)$ ceilings across all 5 controls (`D3`, `Q3`: `CTRL-1` `IMP-2` $\tau_{\mathrm{TM}}/4$, $M_1 = 0$, ceiling `128`, `53` rows, `5` certified exact zeros, max `7` bits; `CTRL-2` $\{16\tau_{\mathrm{TM}}\} / 4$, $M_1 = 1$, ceiling `128`, `59` rows, `7` certified exact zeros, max `6` bits; `CTRL-3` delayed $K = 1$ dipole $12/1$, $M_1 = 11663$, ceiling $2^{46654}$, `46,654` bits $> 16^{11662}, \le 4 \cdot 16^{11663}$; `CTRL-4a` $L = 8$ delayed target, $M_1 = 8$, ceiling $2^{34}$, `22` pre-delay rows $\le 32$ bits and `26` post-delay rows `33..95` bits all in `30..34` bits $\le 2^{34}$; `CTRL-4b` $L = 16$ Cycle 12 $M_3 / 4$ target, $M_1 = 16$, ceiling $2^{66}$, `46` rows, max `66` bits, `11` post-delay rows $\ge 65$ bits all $\le 66$ bits $\le 2^{66}$). Proves on paper (and checks selected finite instances in `cycle13_probe_v5.py`, `D10`) the exact period-$r$ ($r = \operatorname{ord}_Q(256)$) zero criterion (including period-`25` witness $x = \frac{1}{17} + \frac{225}{256^{25}-1}$ with $v_5(Q) = 1$), the $p^2 \mid Q$ order-lifting obstruction ($\operatorname{ord}_Q(256) > \operatorname{ord}_{Q/p}(256) \implies d_{C_{256}}(Q) > 0$, `77` checks on $Q \le 1001$, forcing $\operatorname{ord}_Q(256) = \operatorname{ord}_{\operatorname{rad}(Q)}(256)$ and finiteness of fixed-$S$-smooth exact-zero denominators—a partial resolution of fixed-$S$-smoothness: beyond the trivial $1 / (17 \cdot 256^{\operatorname{ord}_Q(256)})$ finite-state floor, useful power-law lower bounds $d_{C_{256}}(Q) \gg_S Q^{-\kappa}$ beating the approximation error for fixed-$S$-smooth $Q$ remain open, `D4`, `I6`), and the adversarial `lcm`-cofactor construction $Q = H_m L$ ($\operatorname{odd}(\operatorname{lcm}(1, \dots, m)) \mid Q$ with $d_{C_{256}}(Q) \le 1/R < Q^{-4/5}$ verified at $m = 17, r = 19$, `169`-bit $Q$, `145`-bit $R$).
  3. *π obligation before and after:* `V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain **open** (`0` Lean declarations added; BBP direct-`V` `R_same = 2` preserved).
- **Repair or synthesis** — Carbon's pre-consultation assessment (`f12ce7bd...`) and `cycle13_probe_v1.py` (`6cca5774...`) constructed $M_{\mathrm{CM}}(n)$ in the unrestricted no-polynomial-bound regime, observed finite `33 → 324`-bit floored lower-bound BBP shadow product growth on $N = 4..36$, validated `solve_d_c256(Q)` across `CF (π/4)` / `(S1-D)` vs. $\max(2^{4 M_1 + 2}, 128)$ ceilings on 4 controls, and provisionally queued moving-prime polynomial-denominator Hausdorff rigidity and smooth-denominator $C_{256}$ lower bounds for Cycle 14; unprimed Astra (`01a2b272`, `19decfda...`) **resolved on paper** the moving-prime polynomial-denominator Hausdorff rigidity question, proved diagonal `[m - 1 / m]` Padé divergence $\ge \exp((6 - \log 256 + o(1)) m)$, **partially resolved** fixed-$S$-smoothness on $C_{256}$ via exact-zero finiteness (leaving useful power-law fixed-$S$-smooth positive-distance lower bounds $\gg_S Q^{-\kappa}$ open beyond the trivial $1 / (17 \cdot 256^{\operatorname{ord}_Q(256)})$ finite-state floor, `D4`, `I6`), and **refuted** standalone unrestricted-cofactor `lcm` divisibility via $Q = H_m L$; Carbon audited those general paper proofs (`0` new Lean declarations, `D10`—replacing the asymptotic Padé $L^2$ step with the self-contained $t = \sin^2\theta$ Parseval bound $> \frac{1}{1024 \cdot 256^m}$, adding explicit $\deg_Y P \ge 1$, irreducible-factor, and $v_p$-excess steps, and incorporating Initial Review `01a2b28c`'s general `D1` accelerated-shadow lower-bound proof $\ge \exp((1 + \frac{1}{2}\log\frac{32}{135} + o(1))N)$ plus Focused Rechecks 1–2 `01a2b2a7` & `01a2b2b3` repairs) and verified the corresponding finite instances in `cycle13_probe_v5.py` (`3afcac6a...`, superseding `v2` `58d9110d...`, `v3` `ef759c9e...`, and `v4` `66d7acb1...`).
- **If consulted** — Pre-recorded Carbon provisional assessment (`f12ce7bd...`), then consulted unprimed read-only `gpt-6.3-astra` exploration helper (`01a2b272-8fd5-71a0-a085-7a9c68ba8b0a`; OpenAI `m4-usage` readings on `reset_at = 2027-01-02T04:13:57.000000Z`: Cycle 13 start `2026-12-26T12:35:44.784046Z` and `2026-12-26T12:44:18.893463Z` `92%` remaining, pre-exploration `2026-12-26T13:02:33.734046Z` `92%` remaining, post-exploration `2026-12-26T13:11:01.405546Z` `92%` remaining, `credit_balance = 31793.4978140000` unchanged, `0` banked resets redeemed).
- **Decision** — Retire unrestricted (no polynomial denominator bound) all-order Hausdorff complete monotonicity ($M_{\mathrm{CM}}$), single-point diagonal `[m - 1 / m]` Padé coefficient clearing at $z = 1/16$, and standalone unrestricted-cofactor `lcm`-divisibility $C_{256}$ lower bounds ($Q = H_m L$) in [current M4 priorities](proof-plan.md#current-m4-priorities), preserve useful power-law fixed-$S$-smooth positive-distance lower bounds $\gg_S Q^{-\kappa}$ as open (`D4`, `I6`) and retain `solve_d_c256` at its current cap without Lean solver formalization (`I5`), and execute **Research cycle 14** under `K = 2` (`~80% / ~20%`, `Gate 0`–`Gate 2` paper/Python first with `0` unscreened Lean spend and timed Core vs. Scout minutes) ahead of the scheduled **Cycle 15 Strategy Review & Level `2.5` Basis-Point Audit**: **Core (`~80%`)** — test simultaneous multi-shift / Hermite–Padé relations on $A(n) \in \mathbb{Q}(n)$ and bounded-degree rational-moment carry-block constraints $\lVert(16^\ell + 1) 16^{S_k + j 2^k} X_R\rVert \le 16^{-\ell}$; **`#2` Scout (`~20%`)** — test whether an explicit $\pi / 4$ period-integral family—actual `(S1-D)` Cauchy-residue cofactor $A_n = [x^{3n}](x - 1)^{2n}(x^2 - 2x + 2)^{2n}$ and numerator $B_n$ (whose observed $\sigma \approx +0.247$ is currently empirical) or an alternative higher-$\sigma$ Hata/Rhin–Viola period integral—admits **along the same growing-denominator subsequence ($Q_n \to \infty$)** (`I8`) **both** an independently established error bound $\lvert e_n\rvert \ll Q_n^{-\sigma}$ ($\sigma > \kappa$) (`I7`) **and** **primitive** depth-$k = \lceil (1 + \kappa)\log_{256} Q_n \rceil$ ($\kappa = 0.20$) base-$256$ carry exclusion $\forall W \in \{\sum_{j=1}^k c_j 256^{k-j} : c_j \in \{15, 240\}\},\; \min_{\gcd(P, Q_n)=1} \lvert Q_n W - 256^k P\rvert > 2 Q_n$ (`I1`; whereas prime-square order lifting currently establishes only qualitative positivity and would require a separate quantitative power-law lower-bound estimate before advancing past `Gate 2`, `I8`).
- **Review when due** — Independent read-only `gpt-6.3-astra` changed-file acceptance review completed across initial pass (`01a2b28c-e679-7600-8649-9f0a779673ca`) and three focused rechecks (`01a2b2a7-b03b-7ef2-acde-7950b06440c5`, `01a2b2b3-0c5c-7ff0-9a2d-efaa73298d0b`, `01a2b2bb-8733-76f1-b669-6c60e2616041`, strictly separate from advisory exploration helper `01a2b272-8fd5-71a0-a085-7a9c68ba8b0a`; OpenAI meter `92% → 91%` remaining across `2026-12-26T13:30:52.629203Z` to `2026-12-26T14:25:25.788369Z` on window `reset_at = 2027-01-02T04:13:57.000000Z`, `credit_balance = 31793.4978140000` unchanged, `0` banked resets redeemed): `19` defects (`D1–D19`) fixed (`0` remaining defects), `9` nonblocking improvements (`I1–I9`) implemented (`0` deferred), and `3` questions (`Q1–Q3`) resolved/noted (`0` blocking open questions) ([review record](agy-reports/m4-continuation-review.md#research-cycle-13--2026-12-26-utc)); next scheduled Strategy Review & Level `2.5` Basis-Point Audit due at **cycle 15** (`R_same = 2` preserved on BBP direct-`V` phase selection), and next 9-Cycle Process Review due at **cycle 18**.


## Research cycle 14 · 2026-12-26 · 8-channel Hermite-Pade interpolation, quasipolynomial carry-complexity bound, `(S1-D)` rigorous exponent, and dyadic-window `Gate 2` obstruction

- **Before** — Cycle 13 (`5bd5eb9`, `cycle13_probe_v5.py` + paper Hausdorff dichotomy & `[m - 1 / m]` Padé barrier + `solve_d_c256(Q)` screen) retired unrestricted (no polynomial denominator bound) all-order Hausdorff complete monotonicity ($M_{\mathrm{CM}}$), diagonal `[m - 1 / m]` Padé coefficient clearing at $z = 1/16$, and standalone unrestricted-cofactor `lcm`-divisibility $C_{256}$ lower bounds ($Q = H_m L$), collapsed all moving-prime $\operatorname{den}(M(n)) \le C(n + 1)^D$ Hausdorff moment sequences on $n \ge 1$ to $U(n) / V(n) \in \mathbb{Q}(n)$ ($\deg V \le D$), and pre-committed Cycle 14 to `K = 2` (`~80% Core / ~20% #2 Scout`, `Gate 0`–`Gate 2` paper/Python first with `0` unscreened Lean spend and separately timed Core vs. Scout wall-clock minutes; `R_same = 2` preserved on BBP direct-`V` phase selection) ahead of Cycle 15's scheduled Strategy Review & Level `2.5` Basis-Point Audit. `V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remained open.
- **Choice** — Timed Core (`33.64` min, `73.1%`) vs. `#2` Scout (`12.40` min, `26.9%`) across `46.04` min of research work (`14:29:25Z`–`15:15:27Z`): pre-executed `/tmp/pi-m4-cycle14-probes-20261226/cycle14_probe_v1.py` (`24,642` bytes, SHA-256 `8195f2e65cfde34052111253dc7151c2520a97e47d855eee73efd80d4563fc30`, receipt `receipt_v1.txt` `1,576` bytes, SHA-256 `9d600799315bdabd1ba61b341572ae6837b61cbe576e31c3bbc60520d7a6755a`) and pre-recorded Carbon's provisional assessment (`scratch/cycle14_carbon_provisional.md`, `7,158` bytes, SHA-256 `e064a527f8105f371696aaf587a53876f27e07b09586083291d9b827cd7936e1`), consulted an unprimed read-only `gpt-6.3-astra` exploration helper (`01a2b2d7-1dc0-7bd0-91b1-bc4eaaca29e4`, `/tmp/pi-m4-cycle14-astra-explore-20261226/prompt.md` `5,662` bytes, SHA-256 `c345a9615a18470e46c01d41dcf66f0838393f806780162a53c4ee5f49d3be61`; `response.md` `42,205` bytes, SHA-256 `1a109cca75f57d3aee1942ac0559dafc011ccf6a13a918558fc7b9e4fdd610b4`, `0` tool calls) with Carbon's empirical numbers, closed-form Type II polynomials, and provisional assessment withheld, audited every returned paper proof step (`0` Lean files modified), verified finite exact-arithmetic instances in `/tmp/pi-m4-cycle14-probes-20261226/cycle14_probe_v5.py` (`45,835` bytes, SHA-256 `bacb989514ed295c7c3775d77683667355cafcb0cc682d55d097133f1847c449`, receipt `receipt_v5.txt` `1,923` bytes, SHA-256 `2efe3a9d86bdef6d41984c0a244f051663d85dafdb761b9fad2ced2b90ab860b`, `0` floats via `ast.walk`, byte-identical stdout under `python3 -W error` and `python3 -W error -O`; superseding initial-review `v2` `b59f682d...`, Recheck-1 `v3` `ede4dd0a...`, and Recheck-2 `v4` `7f05622c...`), and recorded the paper proofs and frozen finite checks in [m4-non-bbp-candidate-bases.md §10](m4-non-bbp-candidate-bases.md#10-research-cycle-14-8-channel-hermite-pade-interpolation-quasipolynomial-carry-complexity-bound-s1-d-rigorous-exponent-and-dyadic-window-gate-2-obstruction-2026-12-26-utc), [proof-plan.md](proof-plan.md#current-m4-priorities), and [m4-handoff.md](m4-handoff.md).
- **Test** — On Core: determine the exact pure-$\pi$ subspace of the 8-channel radix-$16$ kernel $(16 - x^8)^{-1}$, test whether off-diagonal / Type I / Simultaneous Type II Hermite–Padé relations at $z = 1/16$ hit a universal post-evaluation reduced-denominator barrier or admit period-preserving interpolation, and test bounded-degree rational-moment carry-block constraints $\mathcal{K}(X) : \forall k \ge 1,\; \exists S_k,\; \forall j \ge 0,\; \lVert(16^\ell + 1) 16^{S_k + j 2^k} X\rVert_{\mathbb{R}/\mathbb{Z}} \le 16^{-\ell}$ across rational and irrational sums. On `#2` Scout: derive the exact analytic and arithmetic cancellation rates of `(S1-D)` ($A_n (\pi/4) + B_n = \operatorname{Im} J_n$) to establish its guaranteed positive reduced exponent range vs. finite $1/7, 1/8$ samples, validate an exact primitive depth-$k$ carry-exclusion solver `exact_min_prim_carry(Q, k)`, and test whether prescribed-divisor bounds $M \mid Q$ in dyadic windows $[T, 2T]$ suffice for `Gate 2` primitive carry exclusion.
- **After** — [Mathematical & frozen-probe owner](m4-non-bbp-candidate-bases.md#10-research-cycle-14-8-channel-hermite-pade-interpolation-quasipolynomial-carry-complexity-bound-s1-d-rigorous-exponent-and-dyadic-window-gate-2-obstruction-2026-12-26-utc).
  1. *Core 8-channel pure-$\pi$ subspace, canonical Type II finite evaluations vs. unrestricted 8-channel interpolation, rational carry classification & unconditional quasipolynomial recurrent-word complexity bound (`cycle14_probe_v5.py` Part A + general paper theorems in §10.1, `0` new Lean declarations):* (a) **8-channel period matrix & canonical vs. unrestricted Hermite–Padé:** across $I_r = \Phi_{r+1}(1/16)$ ($0 \le r \le 7$), the $6$ non-$\pi$ period rows over $(\arctan 2, \frac{\arctan(1/\sqrt{2})}{\sqrt{2}}, \log 2, \log 3, \log 5, \frac{\log(1+\sqrt{2})}{\sqrt{2}})$ have exact $\mathbb{Q}$-rank `6`, leaving a formal 2D pure-$\pi$ subspace modulo $16 - x^8$ spanned by $K_A(x) = 4 - 2x^3 - x^4 - x^5$ and $K_B(x) = 4x + 2x^2 + 2x^3 - \frac{1}{2}x^6$ ($2 K_A + 2 K_B = \frac{16 - x^8}{x^2 - 2x + 2}$); finite evaluations (`D11`) of canonical off-diagonal `[L/m]` Padé (`9/9` pairs, `167 → 849` bits), 2-channel Type I on $(F_A, F_B)$ (`m = 1..6`, `82 → 1,238` bits), and closed-form 4-channel Type II Simultaneous Padé $Q_d(z)$ (`d = 1..7`, paper $\log H_{4d} = O(d)$ via $H_{4d} \mid D_d / \operatorname{odd}(d!)^4 < 2^{29 d}$ `17 → 133` bits + $d = 84, j = 29, p = 73$ `lcm` counterexample `D4`, self-contained `t = x^8` polynomial Descartes $(15/16)^{4d} < Q_d(1/16) < 1$ on $\operatorname{span}\{t^{h + r/8 - 1} : 0 \le h < d, r \in \{1, 4, 5, 6\}\}$ `D3`/`I8`, `38` verified eligible `(d, p)` degree–prime pairs covering `18` distinct primes $16d + 1 < p \le 32d - 3, p \equiv 1 \pmod 4$ through $d = 7$ `D14`/`D19`, `26 → 206` bits) all exhibit $\lvert Q_{\mathrm{red}}\pi - P_{\mathrm{red}}\rvert > 1$ growing rapidly across the evaluated ranges, **whereas** Astra `01a2b2d7` §1.2's period-preserving Cauchy interpolation $P(x) = a E(x) + (1 - x^8/16) T(x)$ ($E(x) = \frac{1 - x^8/16}{x^2 - 2x + 2}$, $\deg T \le 8m - 1$) embeds **every** $(a, b) \in \mathbb{Q}^2$ into order-$9m - 1$ 8-channel Type I relations $\sum_{r=1}^8 Q_r(z)\Phi_r(z) - R(z) = O(z^{9m - 1})$ with $\mathcal{L}_P(1/16) = a\frac{\pi}{4} + b$ (`2/2` exact recovery checks on $355/113$ at $m = 1, 2$), refuting any universal ansatz-free post-evaluation multi-channel barrier; (b) **Rational carry classification, $0 < M(n) \le M(0) = 47/15$ telescoping exclusion & quasipolynomial complexity bound:** for rational $X \in \mathbb{Q}$, two consecutive scales ($16^{\ell_0} > Q, 16^{2\ell_0} > Q$) prove $\mathcal{K}(X) \iff X \in \mathbb{Z}[1/2]$, whereas rational eventual critical avoiders of `Set.Ioo τ_TM (1 - τ_TM)` are eventually periodic `{0, F}` expansions with periodic tail a cyclic shift of $\mu^s(0)^\infty$ ($s \ge 0$, `D15`, self-contained periodic equivalence `I1`/`Q1`, `510` period-`1..8` templates checked incl. `16/16` symbolic period-dividing-`8` words `D10`/`D20`; e.g. $1/17$ avoids `Ioo τ_TM (1 - τ_TM)` while failing $\mathcal{K}$ for $k \ge 2$); $M_{\mathrm{dyad}}$ ($M_{\mathrm{dyad}}(0) = 458/153$, exact Hausdorff measure $\frac{187}{153}\delta_0 + \frac{1}{64}t^{-7/8}(1-t)(16-t)\,dt$ checked on `0..89` `D2`) telescopes exactly to $3 \in \mathbb{Z}$, while $2$-adic continuity along $1 + 2^j \to 1$ gives $X_R \in \mathbb{Z}_{(2)}$ unconditionally and, **together with $0 < M(n) \le M(0) = 47/15$** (`D5`), traps $\{X_R\} \in (\frac{2}{15}, \frac{77}{225}] \subset (\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$ (`M_nondyad` exact telescoping sum `2402/765` excluded across all shifts via exact multiplicative order $\operatorname{ord}_{765}(16) = 6$ at $k = 2..4$, `D10`/`I13`) and excludes **every** odd-denominator rational telescoping series $M(n) = F(n) - F(n+1)/16$ satisfying $0 < M(n) \le M(0) = 47/15$; and for **every** irrational $X \notin \mathbb{Q}$ satisfying $\mathcal{K}(X)$ (with **no** `{0, F}` digit restriction or compatibility assumption on $(S_k)_{k \ge 1}$), subblock 3-residue carry propagation ($U_{\mathrm{mid}} + V_{\mathrm{mid}} \equiv 0, -1, -2 \pmod{16^{b - a}}$, `144` $\tau_{\mathrm{TM}}$ + `2,304` exhaustive $\ell = 2$ checks across $U + V \in \{0, 254, 255, 256, 510\}$ `I2`/`D13`) and dyadic-shell cut telescoping ($c_0 + \sum_{k=1}^m d_k \le 2m + 1$ with $c_0 \in \{0, 1\}$, `1,098` exhaustive phase-vector checks across $m = 1..4$ `D9`/`I7`) prove **$p_{\mathrm{rec}}(2^K; X) \le 2^K \cdot 16^{K + 1} \cdot 3^{K(K + 1)}$** ($\forall K \ge 1$, $p_{\mathrm{rec}}(N; X) \le \exp((\log 3 + o(1))(\log_2 N)^2)$), so recurrent growth exceeding this proved quasipolynomial bound ($\limsup \frac{\log p_{\mathrm{rec}}(N; \pi)}{(\log_2 N)^2} > \log 3$, `I5`) refutes $\mathcal{K}(\pi)$ directly (whereas actual critical avoidance $A(\pi)$ already implies the linear bound $p_{\mathrm{rec}}(N; \pi) < 8N$ via `irrational_critical_avoidance_omega_limit_tmSubshift`, `I4`, `D15`).
  2. *`#2` Scout `(S1-D)` guaranteed positive exponent range $0 < \sigma < \sigma_* \approx 0.068047$, controlled $2$-adic subsequence, finite $\sigma_n < 1/8$ samples, & dyadic-window prescribed-divisor `Gate 2` obstruction (`cycle14_probe_v5.py` Part B + §10.2):* Proves on paper for `(S1-D)` that $\lim_{n \to \infty} n^{-1}\log\lvert A_n\rvert = a := \log\frac{r^2(r^2+1)^2}{(r-1)^3} \approx 4.55634$ ($3r^3 - 6r^2 - r - 2 = 0$), Vieta critical-value product $-\frac{512}{729}$ + 2-segment contour concavity & acute-angle corner-saddle expansion ($0 \to w \to i$, $D = \frac{\sqrt{\pi}}{(1+w)\lambda} \neq 0$, $\mathbb{F}_7$-irreducibility Galois $\beta \notin \mathbb{R}$, `D6`/`D12`) give $\limsup \lvert\operatorname{Im} J_n\rvert^{1/n} = e^{-b}$ with $b = \frac{1}{2}(a + \log\frac{729}{512}) \approx 2.45485$, every $B_n$ ($n \ge 1$) is unconditionally $2$-integral (`65/65` checked across $1 \le n \le 65$), and $2^{\lfloor n/2 \rfloor}\Omega_n \mid G_n = \gcd(\lvert L_n A_n\rvert, \lvert L_n B_n\rvert)$ ($\omega = 2\log 2 - \frac{3}{2}\log 3 + \frac{\pi}{2\sqrt{3}} \approx 0.64528$, `297` Frobenius prime-gap checks, $c = 3 - \omega - \frac{1}{2}\log 2 \approx 2.00815$), yielding **unconditionally for all $n$** that $Q_n^{\sigma}\lvert e_n\rvert \to 0$ for every $0 < \sigma < \sigma_* := \frac{b - c}{a + c} \approx 0.068047$ (`D1`, e.g. $\sigma = 1/15$); combining $v_2(q_n) = O(\log n)$ on **both** members of $\{2^j, 2^j + 1\}$ ($v_2(A_{2^j}) = 2^{j-1} + 2$ for $j \ge 3$, $v_2(A_{2^j + 1}) = 2^{j-1} + 4$ for $j \ge 4$; `7` controlled $v_2(A_n)$ checks + `6` reduced-denominator $v_2(q_n)$ checks on `16, 17, 32, 33, 64, 65`, `I10`) with consecutive-pair corner-saddle selection of at least one favorable member $n_j \in \{2^j, 2^j + 1\}$ proves exponential odd-denominator growth $Q_{n_j} \ge \exp((\frac{b - c}{2} + o(1)) n_j) \to \infty$ and reduces $\sigma_{n_j}$ to extra odd-gcd gain $\delta_{n_j}$ (`D7`), while pure-integer checks verify $Q_n\lvert e_n\rvert^{15} < 1$ ($\sigma_n > 1/15$) across all `10` milestones and invalidate extrapolating Cycle 13's $n \le 14$ sample above $1/7$ (`D11`: $\sigma_n > 1/7$ at $n \in \{10, 14, 20\}$ + transient finite-exponent bump at $n = 32$ `D10`, vs. **$\sigma_n < 1/7$ at $n \in \{25, 30, 33, 50, 64, 65\}$ and $\sigma_n < 1/8$ at $n \in \{50, 64, 65\}$**, keeping asymptotic $\delta_n = o(1)$ and permanent $\sigma_n < 1/8$ open on paper, `Q2`). Validates `exact_min_prim_carry(Q, k)` (`28/28` independent primitive-scan checks + independently scanned $Q = 1001, k = 4$ exact minimum `447406503` & capped `"ENCLOSED"` test `I3`/`I9`, $Q = 289$ contrast, `13/14` `(S1-D)` rows `1..14` exceeding $2 Q_n$ with unique failing row `[(2, 1815, 2, 368)]` `D10`) and proves Astra `01a2b2d7` §4.2's dyadic-window single-digit-flip theorem ($x_h = \frac{1}{17} + \frac{225}{256^h} \in C_{256}$): for every $0 < \kappa < 1$, $T \ge 2^{17}$, and odd prescribed divisor $M \le c_\kappa T^{1 - \kappa}$, an odd multiple $Q = M\tilde{L} \in [T, 2T]$ and primitive $P$ satisfy $\lvert Q W - 256^k P\rvert < \frac{18}{17} Q < 2 Q$ (`97`-bit witnesses verified across $\kappa \in \{1/5, 3/20, 1/8\}$ for $M = \operatorname{odd}(\operatorname{lcm}(1..19)) = 14,549,535$, defeating divisor-only `Gate 2` criteria in $[T, 2T]$, `D8`).
  3. *π obligation before and after:* `V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain **open** (`0` Lean declarations added; BBP direct-`V` `R_same = 2` preserved).
- **Repair or synthesis** — Carbon's pre-consultation assessment (`e064a527...`) and `cycle14_probe_v1.py` (`8195f2e6...`) established the 8-channel rank-`6` / 2D pure-$\pi$ subspace, closed-form 4-channel Type II finite evaluations, $M_{\mathrm{dyad}}$ vs. $M(0) = 47/15$, `(S1-D)` $2$-integrality + Frobenius prime-gap cancellation + finite $\sigma_n < 1/8$ samples, and `exact_min_prim_carry(Q, k)`; unprimed Astra (`01a2b2d7`, `1a109cca...`) **refuted** universal ansatz-free 8-channel Type I post-evaluation barriers via $P(x) = a E(x) + (1 - x^8/16) T(x)$, completed the rational carry vs. periodic critical-avoider classification and $2$-adic telescoping exclusion, proved the **unconditional quasipolynomial recurrent-word complexity bound**, supplied the Vieta $-\frac{512}{729}$ identity + 2-segment contour concavity + controlled $\{2^j, 2^j + 1\}$ $2$-adic valuations giving `(S1-D)` $0 < \sigma < \sigma_* \approx 0.068047$, and constructed the dyadic-window $x_h$ counterexample up to $M \le c_\kappa T^{1 - \kappa}$; Carbon audited every paper proof step (`0` new Lean declarations—incorporating Initial Review `01a2b2fc`'s `D1–D11`/`I1–I6`, Focused Recheck 1 `01a2b325`'s `D12–D17`/`I7–I10`, and Focused Recheck 2 `01a2b337`'s `D18–D20`/`I11–I13` repairs including $d\mu_{\mathrm{dyad}} = \frac{187}{153}\delta_0 + \frac{1}{64}t^{-7/8}(1-t)(16-t)\,dt$, $H_{4d} \mid D_d / \operatorname{odd}(d!)^4 < 2^{29 d}$, self-contained `t = x^8` polynomial Descartes root bound, acute-angle corner-saddle $D \neq 0$ with $\mathbb{F}_7$ cubic irreducibility, and exponential $Q_{n_j}$ growth) and verified the finite checks in `cycle14_probe_v5.py` (`bacb9895...`, superseding `v2` `b59f682d...`, `v3` `ede4dd0a...`, and `v4` `7f05622c...`).
- **If consulted** — Pre-recorded Carbon provisional assessment (`e064a527...`), then consulted unprimed read-only `gpt-6.3-astra` exploration helper (`01a2b2d7-1dc0-7bd0-91b1-bc4eaaca29e4`; OpenAI `m4-usage` readings on `reset_at = 2027-01-02T04:13:57.000000Z`: Cycle 14 start `2026-12-26T14:29:38.007391Z` `91%` remaining, pre-exploration `2026-12-26T14:52:33.529800Z` `91%` remaining, post-exploration `2026-12-26T15:06:57.948558Z` `91%` remaining, `credit_balance = 31793.4978140000` unchanged, `0` banked resets redeemed).
- **Decision** — Retire ansatz-free multi-channel Type I post-evaluation barrier conjectures, odd-denominator rational telescoping carry candidates satisfying $0 < M(n) \le M(0) = 47/15$ (`D5`), extrapolations of `(S1-D)`'s $n \le 14$ finite exponent above $1/7$ (`D11`), and divisor-only `Gate 2` carry-exclusion criteria knowing only $M_n \mid Q_n$ ($M_n \le c_\kappa T_n^{1 - \kappa}$) and $Q_n \in [T_n, 2 T_n]$ (`D8`) in [current M4 priorities](proof-plan.md#current-m4-priorities), and advance next to **Research cycle 15**: the scheduled fifth Strategy Review, third five-coordinate Level `2.5` Basis-Point Audit, Plain-English Frame Card update, and `docs/retrospectives/retrospective-2026-12-26-m4-cycle15.md` (`R_same = 2` preserved on BBP direct-`V` phase selection; pausing right after Cycle 14 closes per user instruction to upgrade research infrastructure before starting Cycle 15).
- **Review when due** — Independent read-only `gpt-6.3-astra` changed-file acceptance review completed across initial pass (`01a2b2fc-003d-7b41-9e85-18d3a501a56a`) and three focused rechecks (`01a2b325-035a-7421-a30c-e52ff0cffc6c`, `01a2b337-569d-7a73-8160-b9e6aef2e411`, `01a2b341-5184-7120-982e-feff538480ee`, strictly separate from advisory exploration helper `01a2b2d7-1dc0-7bd0-91b1-bc4eaaca29e4`; OpenAI meter `91% → 91%` remaining across `2026-12-26T15:31:03.257704Z` to `2026-12-26T16:53:28.913735Z` on window `reset_at = 2027-01-02T04:13:57.000000Z`, `credit_balance = 31793.4978140000` unchanged, `0` banked resets redeemed): `20` defects (`D1–D20`) fixed (`0` remaining defects), `14` nonblocking improvements (`I1–I14`) implemented (`0` deferred), and `7` questions/evidence notes (`Q1–Q7`) resolved/noted (`0` blocking open questions) ([review record](agy-reports/m4-continuation-review.md#research-cycle-14--2026-12-26-utc)); user-directed pause taken after Cycle 14 publication for research-infrastructure upgrades, with scheduled Strategy Review & Level `2.5` Basis-Point Audit due immediately upon resuming at **cycle 15**, and next 9-Cycle Process Review due at **cycle 18**.
