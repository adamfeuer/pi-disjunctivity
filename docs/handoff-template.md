# Milestone handoff template

Copy this structure into a milestone-specific handoff. Keep it concise and
dated; link evidence instead of copying logs or the whole roadmap. A historical
handoff describes its checkout at that time, not a future authorization.

## Plain-English Frame Card (research milestones)

For open research milestones, keep five lines in everyday plain language (no
project-defined Lean names, internal variable/label codes, or unexplained
specialist terminology; keep technical details in the surrounding handoff below
the card) at the top of the active checkpoint, refreshed at strategy reviews
and session/budget handoffs without pausing unattended work:

1. **Main Goal:** Plain-language statement of what we are trying to prove.
2. **Main Approach (~80% provisional pilot):** The idea or representation currently receiving most of our effort.
3. **What This Leaves Out About π:** Everyday description of familiar facts or alternative ways of describing π that our main approach currently ignores.
4. **Backup Approach (~20% provisional pilot):** A genuinely different angle being tested cheaply on paper/arithmetic first (or `"None active"` with a plain reason).
5. **Where We Might Be Fooling Ourselves:** One blunt sentence naming the biggest risk that our current main approach will stall, plus any pending or executed change of main approach.

## Baseline and authorized endpoint

- Date, milestone/substeps, branch, starting commit, and preserved unrelated work.
- Complete authorized endpoint and exclusions; actual completed/partial status.
- Keep a compact acceptance checklist with links to evidence; update it as
  checks finish rather than repeating receipts across status documents.
- Local commit IDs (or a command to identify the handoff's own commit), and
  publication state: local only, pushed, or verified PR URL as applicable.

## Cross-model work when applicable

- Link the [cycle receipt](proof-workflow.md#cycle-procedure-and-compact-receipt).
  Record actual supervisor, helper and reviewer identities and roles. Identify
  any exposure to earlier conclusions and who is eligible for independent review.
- For each pending assignment give its handle, owner, question, bound, status
  and evidence location. Check live state before resuming or reassigning.
  Record disagreement, decisive test, integration decision and unresolved risks.
- Preserve each provider's original baseline, window, verified remaining limits
  and outstanding commitments. Report unknown usage and integration overhead.
  State what the extra perspective changed and what remained duplicative.

## Contracts and indexing

- Exact checked theorem types, hypotheses, dependencies, and root visibility.
- Index origin, inclusive/exclusive boundaries, casts/division, convergence,
  and recurrence/orbit offsets where relevant; link the authoritative contract.
- For a process-only milestone, state that mathematical contracts and indices
  are unchanged.

## Acceptance evidence and limitations

- Actual validation commands/results, axiom inspection, and semantic checks.
- Review report link: baseline/hash, model/conversation, attempts and elapsed
  time, capture completeness, findings/disposition, denied or omitted coverage.
- Whole-cycle summary: defects found/fixed/remaining, improvement dispositions,
  open questions, and acceptance-relevant limits. Link to the review report
  owning guide revisions/read evidence and per-item reasons, rather than
  duplicating them; include those details here only if no separate report exists.
  Distinguish caller checks from reviewer-performed verification.
- Post-commit necessity review and any actual follow-up commits.
- For tool evaluations, distinguish installed, configured, protocol-tested, and
  available-and-tested in the actual host; record the source/version, measured
  case benefit and cost, adopt/defer/reject decision, rollback/tested fallback,
  and any exact pending activation step.
- Explicit limitations: checks not run, unavailable tooling, incomplete review,
  temporary capture retention, remote CI or clean-environment status.

## Restart and remaining obligations

- All remaining obligations and unproved hypotheses, including conditional ones.
- Implementation pitfalls and repairs; distinguish compiler errors from missing
  mathematics. Interface failures, compiler repairs, review attempts/time,
  capture gaps, and stale-entry incidents may be short measured counts or
  "not measured" with evidence links. Do not invent historical measurements.
- State what the cycle changed about the next decision: continue, narrow,
  revise or suspend the proposed route/process, why, and the next bounded test.
  If interrupted before acceptance, state the actual interruption reason and
  next investigable question; it may be a discovery task without a proof idea.
  Distinguish suspension of one route from the still-authorized objective.
  Use the [meta-plan](meta-proof-plan.md#review-the-plan-at-each-bounded-endpoint)
  to evaluate the evidence. Continue tests within the invoked milestone without
  renewed permission; a proposal outside that scope is not authorization.
- For research, link the latest [cycle receipt](proof-workflow.md#cycle-procedure-and-compact-receipt).
  Give the last completed cycle number, any unfinished question or review,
  and the next [strategy and process checkpoints](meta-proof-plan.md#9-periodic-evaluation-and-strategy-revision).
  Link partial paths by what they supply, what they lack and what would reopen them.
- Link [the current session entry point](proof-attempt-session-prompt.md),
  [proof plan](proof-plan.md), [blueprint](proof-blueprint.md), and supporting
  evidence. Verify checkout state before resuming; do not copy a mutable next
  task into agent memory. Stop at the authorized endpoint.
