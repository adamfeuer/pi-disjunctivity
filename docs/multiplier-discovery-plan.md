# Multiplier co-discovery and testing implementation plan

**Status:** Proposed plan (2026-12-25) — not yet implemented. While
[research-multipliers-plan.md](research-multipliers-plan.md) specifies how to
implement *already-identified* research multipliers, this companion plan
specifies a repeatable **human + supervisor meta-discovery pipeline** for
finding, stress-testing, and piloting *new* project-specific effectiveness
multipliers from actual research friction.

No mathematical progress on `V`, `Hπ`, M4, or `PiHexadecimalDisjunctivity` is
claimed here. All Lean dependency/trust rules, theorem contracts, and
[independent acceptance review](gemini-review.md) requirements remain unchanged.

---

## 1. Core thesis and guardrails

Both major process multipliers already in this project—parallel clean-room
multi-basis scouting and cross-provider model collaboration—were discovered by
diagnosing a **structural failure mode of the search process itself** rather
than pushing harder inside a single proof attempt. Operationalizing that
meta-move requires four strict guardrails:

1. **Evidence before invention.** Every proposed multiplier must target a
   concrete, evidenced bottleneck observed in
   [research-log.md](research-log.md), [m4-handoff.md](m4-handoff.md), or
   [retrospectives/](retrospectives/)—never generic productivity folklore.
2. **Never block autonomous persistence.** Human + agent co-discovery sessions
   attach to [natural non-blocking touchpoints](meta-proof-plan.md#asynchronous-human-outside-the-frame-check-ins)
   (9-cycle process reviews, allowance resets, or user-initiated check-ins) and
   never halt an authorized unattended proof block mid-run.
3. **Zero context bloat on math turns.** Meta-discovery scripts and prompts
   live in standalone offline tools (`tools/`) and an on-demand project skill
   (`.agents/skills/`), keeping always-loaded `AGENTS.md` and `GEMINI.md` lean.
4. **Anti-bloat ("One-In, Audit-One") discipline.** Every new process rule or
   tool starts as a bounded, reversible pilot and must simplify, automate, or
   retire at least as much friction as it adds.

---

## 2. Four-stage closed-loop discovery pipeline

The four co-discovery methods form a single sequential funnel from raw log
evidence to a bounded experiment:

| Stage | Method | Primary artifact / tool | Question answered |
| --- | --- | --- | --- |
| Stage 1 | [1. Failure-Log Forensics Pass](#3-method-1-failure-log-forensics-pass) | `tools/log_forensics.py` + forensics receipt | *Where did recent cycles actually leak time, tokens, or decisions?* |
| Stage 2 | [2. Cross-Domain Mechanism Import](#4-method-2-cross-domain-mechanism-import-protocol) | Domain-translation matrix & filter | *How do other high-uncertainty fields solve this exact structural bottleneck?* |
| Stage 3 | [3. Interactive Red-Team and Assumption Audits](#5-method-3-interactive-red-team-and-assumption-audits) | Red-team question bank + `/grill-me` / async brief | *What hidden assumption or process bloat are both models missing?* |
| Stage 4 | [4. Tiny, Reversible 1-Page Pilot Protocol](#6-method-4-tiny-reversible-1-page-pilot-protocol) | Standardized 1-page pilot spec & rollback rule | *What is the cheapest 2–3 cycle test that proves or kills this multiplier?* |

Each stage can also be invoked standalone by the user in a single prompt (packaged
via [Section 7](#7-packaging-as-an-on-demand-local-skill)).

---

## 3. Method 1: Failure-Log Forensics Pass

### Goal

Replace subjective impressions of "what feels slow" with an empirical audit of
recent research cycles and retrospectives—surfacing repeated dead ends, slow
manual inner loops, late refutations that could have been caught at `Gate 0`,
and review defect patterns.

### Implementation steps

1. **Build a deterministic receipt analyzer (`tools/log_forensics.py`).**
   - Parse structured [cycle receipts](proof-workflow.md#cycle-procedure-and-compact-receipt)
     in [research-log.md](research-log.md), allowance checkpoints in
     [m4-handoff.md](m4-handoff.md), and dated files in
     [retrospectives/](retrospectives/) across a configurable window
     (default: last `6–9` cycles).
   - Extract objective friction indicators:
     - **Same-wall streaks (`R_same`)** and premise-renaming stalls;
     - **Stage-of-death distribution** (how many claims died late in `Gate 2`,
       Lean elaboration, or acceptance review when a `Gate 0`/`Gate 1` check
       could have killed them earlier);
     - **Repeated manual toil** (e.g., rewriting ad hoc Python checks for the
       same countermodels or re-explaining the same excluded routes);
     - **Review finding patterns** (recurring `D/I/Q` categories such as
       quantifier/offset slips, missing boundary exclusions, or status drift);
     - **Cost per decision changed** (allowance/time delta where recorded,
       explicitly preserving unmeasured boundaries).
2. **Add offline unit tests (`tests/test_log_forensics.py`).**
   - Verify deterministic parsing on synthetic receipt fixtures via
     `uv run --locked --offline python -m unittest discover -s tests -v`.
3. **Define the Forensics Synthesis Contract.**
   - Using `tools/log_forensics.py` output plus targeted inspection of the
     flagged cycles, produce a concise **3-Bottleneck Forensics Brief**:
     for each bottleneck, state *(a) observed evidence & cycle citations*,
     *(b) estimated cost/drag*, *(c) underlying structural failure mode*, and
     *(d) candidate lever class (inner-loop automation, memory/indexing,
     framing breaker, or verification probe)*.
4. **Initial calibration run.**
   - Run the first forensics pass on **M4 Cycles 1–6** plus the B1–B3
     retrospectives to establish the empirical baseline before Cycle 9's
     scheduled [process review](meta-proof-plan.md#10-improving-the-proving-process).

### Evaluation and rollback

- **Success criterion:** Surfaces at least 1 non-obvious, evidenced bottleneck
  per 6–9 cycle window that directly motivates a concrete pilot or retires an
  unproductive habit.
- **Rollback trigger:** If `tools/log_forensics.py` becomes brittle against
  legitimate receipt prose variations, simplify it to lightweight regex/section
  slicing rather than enforcing rigid receipt bureaucracy.

---

## 4. Method 2: Cross-Domain Mechanism Import Protocol

### Goal

Systematically import battle-tested discovery architectures from outside pure
mathematics whenever Method 1 (or the user) identifies a specific structural
bottleneck—avoiding generic analogies by requiring an exact operational mapping.

### Implementation steps

1. **Codify the Cross-Domain Translation Matrix.**
   Anchor every external search to one concrete bottleneck and query five
   high-uncertainty discovery domains by **abstract operational mechanism**:

   | Source domain | Proven mechanisms worth adapting | Typical repo bottleneck addressed |
   | --- | --- | --- |
   | **Preclinical drug discovery & screening** | Hit-to-lead attrition funnels, pan-assay interference (`PAINS`) filters, orthogonal secondary assays | Eliminating seductive "impostor-friendly" invariants before expensive Lean formalization |
   | **Structured intelligence analysis (Heuer)** | Analysis of Competing Hypotheses (`ACH` — scoring evidence by *diagnosticity* across hypotheses rather than confirming hits), pre-mortems, Key Assumptions Check | Breaking confirmation bias when two models agree on a plausible heuristic |
   | **Fuzzing, program synthesis & model checking** | Counterexample shrinking (minimal failing witness), CEGAR (Counterexample-Guided Abstraction Refinement), MAP-Elites diversity archives | Shrinking complex countermodels to minimal obstructions; searching parametric constructions |
   | **Experimental physics & signal detection** | Blind analysis / "salting" (injecting known synthetic fakes to verify the filter catches them), null-test channels | Auditing whether a new `Gate 1` test or reviewer prompt actually detects subtle flaws |
   | **Sequential R&D & bandit portfolio theory** | Real-options stage gates, Gittins/UCB exploration bonuses, pre-committed kill triggers | Allocating bounded budget between Primary and Orthogonal Scout tracks without thrashing |

2. **Enforce a 4-question Translation Filter.**
   Before proposing any imported mechanism to the user, require a 4-line pass:
   - **Original failure mode:** What exact trap did this solve in its home field?
   - **Exact repo mapping:** Which concrete file, gate, countermodel, or step
     plays each role here?
   - **Delta over current process:** Why doesn't [meta-proof-plan.md](meta-proof-plan.md)
     already capture this?
   - **Friction budget:** Can it run offline inside existing Python/Lean/Markdown
     constraints in `< 1` day of setup and `< 5%` per-cycle overhead?
   Discard any candidate that fails any of the four checks.

### Evaluation and rollback

- **Success criterion:** At least one imported mechanism clears the 4-question
  filter and advances to a Stage 4 pilot with measurable benefit.
- **Rollback trigger:** Drop any source domain from the matrix that repeatedly
  yields decorative metaphors rather than executable workflow mechanisms.

---

## 5. Method 3: Interactive Red-Team and Assumption Audits

### Goal

Give the human researcher and supervisor a high-signal, low-jargon protocol for
stepping *outside* active proof tactics together—catching shared model blind
spots, manual inner loops, and accumulated process ceremony.

### Implementation steps

1. **Establish a 4-Axis Process Red-Team Question Bank.**
   Maintain a sharp set of audit prompts organized across four blind-spot axes:
   - **Axis A — Slow manual inner loops:** *What deterministic check, lookup,
     or algebra step did an agent do by hand $\ge 2$ times recently that could
     be a 3-second local command?*
   - **Axis B — Shared cross-model blind spots:** *What unexamined assumption do
     both Gemini Carbon and ChatGPT Astra inherit from published literature,
     standard notation, or existing repository APIs?*
   - **Axis C — Ceremony vs. decision value (Creative Destruction):** *Which
     current checklist item, paragraph, or reporting rule could we delete today
     without changing a single mathematical test or catching fewer defects?*
   - **Axis D — 20-cycle meta-premortem:** *Suppose 20 more cycles run and M4
     is still stuck at the exact same Traction-Ladder rung. Which process habit
     caused us to spin our wheels—and how do we test for that today?*

2. **Support two distinct execution modes:**
   - **Mode 1: Interactive Co-Discovery Interview (on user request or `/grill-me`).**
     1. Agent opens with 2–3 concrete empirical observations from Method 1
        (Forensics) in plain language.
     2. Agent interviews the user **one focused question at a time** (using
        structured choices where helpful), digging into whichever axis exposes
        the sharpest leverage.
     3. Session ends directly with 1–2 candidate multipliers ready for Stage 4
        pilot specs (or one explicit deletion of unhelpful process overhead).
   - **Mode 2: Asynchronous 5-Bullet Process Brief (at Cycle 9 process reviews).**
     When running unattended across a 9-cycle boundary, append a compact
     5-bullet plain-English Process Red-Team Brief below the
     [Plain-English Frame Card](meta-proof-plan.md#asynchronous-human-outside-the-frame-check-ins)
     in [m4-handoff.md](m4-handoff.md) so the user can spot meta-level drift in
     60 seconds at the next natural check-in.

### Evaluation and rollback

- **Success criterion:** Interactive sessions or Cycle 9 briefs consistently
  produce either (a) a high-leverage pilotable multiplier or (b) a concrete
  simplification removing non-decision-changing reporting overhead.
- **Rollback trigger:** If the async brief merely repeats the Frame Card, fold
  it back into the existing Cycle 9 process-review receipt in
  [research-log.md](research-log.md).

---

## 6. Method 4: Tiny, Reversible 1-Page Pilot Protocol

### Goal

Ensure new multipliers are tested like scientific hypotheses—with bounded cost,
clear baselines, and clean deletion when they fail—so the repository never
accumulates untested process debt.

### Implementation steps

1. **Adopt a mandatory 1-Page Pilot Spec Template (max ~35 lines).**
   Every candidate multiplier (whether from
   [research-multipliers-plan.md](research-multipliers-plan.md) or newly
   co-discovered via Methods 1–3) must fill out five fields before adoption:

   ```markdown
   ### Pilot: <short name> (<date>, target window: Cycles <X>–<Y>)
   - **Evidenced bottleneck:** <forensics metric or cycle links showing the friction>
   - **Hypothesis & minimal mechanism:** <smallest reversible script/prompt/rule change>
   - **Cost & anti-bloat cap:** <max setup effort; max per-cycle cost; what manual step it replaces>
   - **Measurable pass criterion:** <specific observable outcome required within 2–3 cycles>
   - **Rollback action:** <exact files/lines to revert if criterion is not met by Cycle Y>
   ```

2. **Protect core policy files during pilots.**
   - Do **not** rewrite `AGENTS.md`, `GEMINI.md`, or mandatory review gates to
     launch an unproven pilot. Keep pilots inside `tools/`, `.agents/skills/`,
     or an explicitly marked provisional section until evaluated under
     [lightweight evaluation](meta-proof-plan.md#lightweight-evaluation).
3. **Enforce binary closeout at the pilot's target cycle.**
   At the end of the 2–3 cycle trial window (or scheduled 9-cycle process
   review), record one of three dispositions in [research-log.md](research-log.md):
   - **Adopt & simplify:** Promote into [proof-workflow.md](proof-workflow.md) /
     [meta-proof-plan.md](meta-proof-plan.md) and retire any superseded manual
     step ("One-In, Audit-One").
   - **Revise once:** Run at most one bounded 2-cycle refinement if the signal
     was positive but an implementation friction point distorted the test.
   - **Rollback & log negative lesson:** Remove the pilot artifact and record a
     3-line summary in the dated retrospective so future sessions do not re-run
     the same failed process experiment.

### Evaluation and rollback

- **Success criterion:** Zero unreviewed/permanent process sprawl; 100% of
  tested multipliers reach an explicit Adopt / Revise-once / Rollback decision
  within their stated cycle window.
- **Rollback trigger:** Self-enforcing—any pilot whose window expires without
  meeting its pass criterion defaults automatically to rollback.

---

## 7. Packaging as an On-Demand Local Skill

### Goal

Make all four co-discovery methods effortless to invoke in one sentence without
bloating normal M4 proof-cycle context.

### Implementation steps

1. **Create `.agents/skills/multiplier-discovery/SKILL.md`.**
   - Following the repository's existing skill layout (alongside
     [`.agents/skills/ai-usage/SKILL.md`](../.agents/skills/ai-usage/SKILL.md)),
     package the operational instructions for:
     - `forensics`: run `tools/log_forensics.py` and synthesize the top 2–3
       evidenced bottlenecks;
     - `import`: apply the Cross-Domain Translation Matrix and 4-question
       filter to a named bottleneck;
     - `red-team`: run the interactive 4-axis assumption audit (or generate the
       5-bullet Cycle 9 async brief);
     - `pilot`: draft or evaluate a 1-Page Pilot Spec under the anti-bloat rule.
2. **Keep skill execution strictly read-only by default.**
   - Running `forensics`, `import`, or `red-team` inspects logs and outputs
     analysis without mutating proof plans or active branches; file changes
     happen only when the user approves writing or launching a specific Stage 4
     pilot.

---

## 8. Recommended implementation order and validation

1. **Step 1 — Build the empirical sensor (`Method 1` + `Method 4` template):**
   - Implement `tools/log_forensics.py` + `tests/test_log_forensics.py` and
     run the baseline forensics pass on M4 Cycles 1–6.
   - Use those actual findings to verify priority order in
     [research-multipliers-plan.md](research-multipliers-plan.md) and draft the
     first 1-Page Pilot Spec.
2. **Step 2 — Package the reusable interface (`Method 2` + `Method 3` + Skill):**
   - Create `.agents/skills/multiplier-discovery/SKILL.md` bundling the
     Forensics runner, Cross-Domain Translation Matrix, 4-Axis Red-Team
     interview protocol, and 1-Page Pilot Spec template.
3. **Step 3 — Run the first live co-discovery session:**
   - Walk through the Cycles 1–6 forensics output together in a 10-minute
     interactive red-team + cross-domain import pass to see whether a new,
     higher-leverage multiplier emerges alongside Phase 1 of
     [research-multipliers-plan.md](research-multipliers-plan.md).
4. **Required validation for every implementation commit:**
   - `uv run --locked --offline python -m unittest discover -s tests -v`
   - `uv run --locked --offline python tools/check_docs.py`
   - `git diff --check` and `git diff --cached --check`
   - Follow [independent acceptance review](gemini-review.md) at required gates
     before accepting milestone changes.
