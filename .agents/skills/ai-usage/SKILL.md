---
name: ai-usage
description: Check the OpenAI allowance and spending-credit balance of this project's local Codex supervisor. Use at the start of a budgeted proof block, before delegation, and at budget checkpoints or handoffs.
---

# Supervisor usage checks

Run from the proof checkout. The separate ai-usage checkout is usually beside
it. Set `AI_USAGE_CHECKOUT` if it is elsewhere, such as when using a worktree.

```sh
proof_root="$(git rev-parse --show-toplevel)"
tracker="${AI_USAGE_CHECKOUT:-$proof_root/../ai-usage}"
"$tracker/bin/m4-usage" status --refresh --json
```

This fetches OpenAI usage and emits one versioned JSON object without an HTTP
server or background collector. It uses the launcher's existing SQLite history.
If `collect` is already running for that database, a cache read with
`status --json` is enough when `data.stale` is false and `data.fetched_at`
has advanced since the last checkpoint. If the launcher is unavailable, look
for `ai-usage` on PATH and pass the existing database with `--db PATH`. If
neither route is available, report the blocker before starting budgeted work.

Check exit status and `schema_version: 1`. Inspect `data.account`,
`data.fetched_at`, `data.stale`, the window with `duration_seconds: 604800`,
its `remaining_percent` and `reset_at`, and `data.credit_balance`. A
`partial` report can still have usable readings for these fields. A failed
refresh, stale status, or missing required field leaves the corresponding
budget unverified. Pause new model work until a usable reading is available.

Use the same account, plan, window, and reset time when computing percentage
points used: starting remaining percentage minus current remaining percentage.
If they change, close the comparison and account for the boundary explicitly.
The live meter and balance are account-wide. Concurrent work can contribute to
a drop, so use it as a conservative charge against the active block. Per-chat
accounting may arrive later. The skill observes usage; it cannot stop an
in-flight request or enforce a billing cap.

Read before the block, before launching another worker, and at checkpoints.
Record the original baseline and the unused explicitly authorized budget in
the existing handoff so a new chat can resume it. Follow the budget and
reserve in the active prompt or user instructions. A budget reading does not
authorize redeeming a banked reset, changing the plan, or buying credits.
