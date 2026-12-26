# Offline process tools

These tools prepare/check evidence; they do not invoke `agy`, retry reviews,
change permissions, or assess proof correctness. Follow the mandatory
[review procedure](gemini-review.md) and [workflow](proof-workflow.md).

## Setup and checks

The repository root is a `uv` project. Install its locked Python dependencies
once with `uv sync --locked`, then run offline:

```sh
uv run --locked --offline python -m unittest discover -s tests -v
uv run --locked --offline python tools/check_docs.py
```

In a restricted environment, `uv --no-cache run ...` uses temporary cache storage
without changing global configuration. The checks themselves use no network.
CI installs Python/dependencies first, then runs both offline commands in a
separate job, preserving the existing Lean build and axiom audit.
[setup-uv](https://github.com/astral-sh/setup-uv) is pinned to a release commit.

The Python-only dependencies are `markdown-it-py` (Markdown parsing), its
transitive `mdurl`, and PyYAML (CI structure tests), all MIT licensed, plus
`mpmath` and `sympy` (BSD-3-Clause licensed) for pre-Lean exact-arithmetic and
symbolic `Gate 0`/`Gate 1` discovery probes. All are locked in `uv.lock`; they
introduce no Lean dependency or import. Markdown parsing uses the
[documented token API](https://markdown-it-py.readthedocs.io/en/latest/using.html).

## Documentation scope and active entries

`tools/check_docs.py` reads Git-tracked Markdown, including staged additions,
from the working tree. Stage explicitly owned new documents before the final
check. Untracked personal notes/papers are excluded. It verifies local file
targets, Markdown heading/explicit HTML anchors, exactly one level-2 Current
prompt in `docs/session-prompts.md`, and explicitly marked active links.

README and the session entry point must each have exactly one marked link.
Other maintained documents may mark their current-entry link too. Put the
marker immediately before the link within a paragraph, on the same line:

```markdown
Next session: <!-- current-prompt --> [Current prompt](session-prompts.md#current-prompt-b2-complete-orbit-bridge)
```

Marked links must target the actual current section, not a bare file or an
archived but valid anchor. Ordinary links to archived instructions remain valid
historical references. Markdown reference links and fenced examples are parsed,
not classified with blanket searches for old milestone names. The checker is
not a general website crawler: remote URLs, generated Lean API anchors, raw
HTML hyperlinks, and a full GitHub renderer are outside its scope. Heading IDs
support the repository's heading vocabulary and duplicate-heading suffixes.
Dated review reports may cite source lines (`#L…`) from their reviewed snapshot;
these are not current heading IDs and their historical line numbers are not
revalidated. One named exception preserves the literature review's links into
its then-inspected sibling `deepmind-formal-conjectures` checkout. All other
out-of-checkout relative links fail. These exceptions still check in-repository
target existence and cannot satisfy an active entry marker.
Fixtures exercise stale valid anchors, missing targets/anchors, multiple current
sections, valid history, and reference links/fences. When
[obstructions-index.json](obstructions-index.json) is present, `tools/check_docs.py`
also validates its JSON schema, non-BBP clean-room hygiene, and relative
Markdown `#anchor` references.

## Pre-Lean discovery and negative-knowledge tools

Three offline utilities support `Gate 0`–`Gate 1` falsification and clean-room
scouting ([research-multipliers-plan.md](research-multipliers-plan.md)) strictly
outside the Lean trust boundary:

- **`tools/gate_harness`** (`models.py`, `oracles.py`, `cli.py`): runs candidate
  invariants or approximant families against the 15-entry pre-compiled
  countermodel gallery (`uv run --locked --offline python -m tools.gate_harness --probe ...`),
  preserving four-valued property statuses (`established_true`,
  `established_false`, `open_conjectured`, `inapplicable`) across all 17
  standard gallery properties with De Morgan-exact `prop_and` / `prop_or` /
  `prop_not` helpers, archimedean irrational-domain scoping for Dirichlet
  exponent properties (with Zeilberger–Zudilin 2020 $\mu(\pi) \le 7.103206 < 7.11$),
  independently validated `target_conclusion_status`, symmetric `math_domain`
  separation (`archimedean_real` vs. `positive_characteristic_laurent`),
  target-relative counterexample classification across non-target same-domain
  gallery entries (including reference adapters with a demonstrated
  contradiction), and target/basis-scope compatibility (requiring
  `positive_characteristic_laurent` under `carlitz` scope while screening all
  14 `archimedean_real` gallery models under representation-free `root`,
  `mahler`, and `multiradix` scopes), executable `conclusion_params` contracts
  (exposing `single_anchor_geometry`, validating target and countermodel reduced
  partial-fraction naive height $H_{\mathrm{pf}}$, enforcing the $H = 16$
  circular-distance Turán floor $1/15$, exact finite-anchor witnesses
  $r \in \{1, 2, 3\}$ reconciled against executable $5$-adic shadow profiles
  across all six Wall-C models on universal all-anchor contracts, and
  asymptotic lower-limit certificates such as $1/3$ on `wall_F`, and
  distinguishing eventual/cofinal-subsequence/finite collapse certificates),
  strictly increasing positive multi-scale `Gate 1` checks (reporting
  single-scale Wronskian/growth comparison fields as `None` / `n/a`),
  `dont_inherit=True` `.pyc`-bypassing byte-compiled custom-script provenance,
  and replayable exact-arithmetic/SymPy/`mpmath` `OracleReceipt` records
  (`format_exact_rational` and `format_exact_int` hex serialization above
  $8{,}192$ bits across rationals, margins `eta`, isolated affine overrides,
  continued-fraction quotients, Wronskian row GCDs, shift-pattern bases and
  shifts, multiplicative-order bases, single-anchor contract heights, and
  window resolutions, explicit `fallback_used=True` routing provenance when
  oversize continued-fraction inputs bypass optional Pari/GP, plus nonblocking
  raw-byte/UTF-8 `stdin`/`stdout`/`stderr` streaming process-group subprocess
  wrappers enforcing remaining deadlines through final exit over the verified
  pure-Python/SymPy fallback; live `gp`/`z3` binaries are absent on the baseline
  host and qualified as optional mock-tested adapters).
- **`tools/query_obstructions.py`**: filters and validates
  [obstructions-index.json](obstructions-index.json), supporting `--basis`,
  `--exclude-basis bbp` (`< 40`-line $\pi$-aware clean-room output with shared
  BBP-frame redaction), `--pi-blind` (`< 40`-line constant-blind `theta` /
  `base b = 2^k` projection with shared BBP-frame + camelCase/acronym-prefixed
  `Pi`/`Hex` and Python/TeX `16**n` / `R_{B}` / `A_{*}` lexical guards across
  all raw unescaped and serialized fields, supplementing manual semantic
  review), `--query`, `--json`, and `--validate` (enforcing mandatory `#anchor`
  targets and single-line string fields).
- **`tools/evo_search`** (`evaluator.py`, `loop.py`): runs deterministic,
  generation-capped offline MAP-Elites evolutionary searches over parametric
  Scout `(S1)` period-integral constructions wired to the non-scalarized
  finite-scale eligibility + `Gate 1` fitness evaluator (counting distinct
  sampled rational approximant signatures in `unique_eligible_constructions`,
  with upfront configuration validation including `max_weight_terms` degree
  compatibility, $O(1)$-memory coefficient mutation, sampled-scale symbolic
  integral pinning with `format_exact_rational`-safe rejection messages
  retaining explicit all-scale $A_n \neq 0$ and convergence obligations,
  iterative sentinel-scale contraction refinement separating `certified_false`
  `gate0_rejected` outcomes from `inconclusive_numerical` truncation/boundary
  outcomes and adaptive preperiod shift scans, preserved `evaluation_context`,
  `sampled_pairs`, and completed `Gate 1`/sentinel evidence across rejections,
  cooperative post-stage in-process deadline checks vs. `stdin`-framed
  JSON-config + raw-byte-transported `dont_inherit=True` bounded process-group
  execution with structured launch-`OSError` accounting checked through parent
  payload deserialization and `(A_n, B_n, receipt)` + `TARGET_R`/`TARGET_S`
  parity, and a canonicalized explicit-seed-validated shared-parameter-box
  random-proposal comparator).

## Prepare an explicitly scoped review

Stage only the owned changes and inspect the index first. The helper never
stages files and rejects unstaged/untracked scope, directories, nonexistent or
unchanged paths. Unrelated staged files are excluded by the explicit file list.
Keep `git add` separate from `uv` checks when using a saved Git approval rule;
a mixed shell command may not match that rule. No permission change is needed
when the existing approved execution path suffices.
Use a new temporary output directory; existing captures are never overwritten:

```sh
uv run --locked --offline python tools/prepare_review.py \
  --baseline BASELINE_COMMIT --output /tmp/pi-MILESTONE-review \
  AGENTS.md docs/proof-workflow.md
```

Replace the baseline and paths with the actual review scope. The output contains
`diff.patch` (index versus resolved baseline, including new/deleted files) and
`scope.json` (baseline, HEAD, exact path list, SHA-256, bytes, preparation time).
Check the scope and hash again if files change. This is file-level selection:
split mixed-ownership edits deliberately before preparing; the helper cannot
infer ownership of hunks. Capture files belong outside the scoped diff.

For M4 supply the prepared patch and inventory to the
[independent Astra reviewer](gemini-review.md#current-user-directed-reviewer-replacement).
Record the full response and actual evidence limits. No Carbon commands or
stream captures are required for Astra.

### Historical Carbon invocation — dormant

Supply that exact diff inline in the literal `agy` command or in a reviewer-readable
file, together with baseline/hash/scope and the review question. Keep the actual
invocation outside scripts/wrappers, as prescribed in the Gemini procedure.
Prefer inline evidence for paths outside reviewer access; never retry a denied
read through another tool. The helper does not execute a command or grant authorization.

## Save and inspect review capture

The following CLI capture steps are for historical Carbon reviews only.

Request an adequate execution-tool output budget (the recent local runs used
50,000 tokens initially and 60,000 per poll). Save the full returned object after
each call using a separate permitted file-write operation; display only concise
summaries. A display budget and an execution capture budget are distinct.
Wait at most sixty seconds per poll and record meaningful event changes.

Save one JSON file per execution-tool chunk, in order, including stdout/stderr
as returned in `output`, `original_token_count`, and the observed `exit_code`
on the final chunk. Add these caller fields without altering the raw output:

```json
{
  "sequence": 0,
  "started_at": "2026-11-25T00:00:00Z",
  "captured_at": "2026-11-25T00:00:01Z",
  "requested_max_tokens": 50000,
  "original_token_count": 100,
  "output": "...full execution output...",
  "exit_code": 0
}
```

`sequence` starts at zero; `started_at` is required on the first chunk. Preserve
session/chunk identifiers and all other returned fields too. Do not fabricate
an exit for a running process. If the transport truncates, preserve that fact
(`truncated: true`) and any warning; a surviving terminal response does not
restore the missing intermediate stream. Then inspect, for example:

```sh
uv run --locked --offline python tools/inspect_review.py \
  /tmp/pi-MILESTONE-capture-000.json /tmp/pi-MILESTONE-capture-001.json \
  --attest-complete --report /tmp/pi-MILESTONE-inspection.json
```

Use `--attest-complete` only after checking every execution chunk was saved
losslessly. Missing output cannot always be detected from the surviving files.
Without attestation, completeness is unverified. The report retains the full
terminal result (`status`, `response`, `error`, `finished_reason`,
`denied_actions` when present), init/model/conversation, errors, denials,
diagnostics, and progress observations. It inspects execution chunks only, not
`--log-file`: zero reported diagnostic lines does not imply an empty CLI log.
Inspect that log separately. It checks sequence, budget/truncation,
JSON events, terminal result, and observed exit. Startup stderr is retained
for human inspection: persistence/auth initialization messages need not mean
that the review itself failed. Missing or malformed events fail conservatively.

Exit zero means only **candidate for human acceptance**: transport checks passed,
the process exited zero and the response is nonempty SUCCESS without detected
errors/denials. The caller must still require substantive findings or explicit
category-specific no-items statements, assess coverage and all diagnostics,
and evaluate correctness. Apply the
[response/disposition contract](gemini-review.md#response-categories-and-caller-disposition)
to the entire response, including suggestions in limitation paragraphs. The
inspector checks transport and completion signals, not guide selection, output
categories, mathematical quality, or whether recommendations were addressed.
An arbitrary nonempty response is not sufficient; “no findings” is not proof.
Unresolved denials, unknown termination reasons, errors/timeouts, missing results,
or capture gaps fail the utility. This never authorizes automatic recovery;
use the mandatory bounded-recovery procedure after investigation.

## Retention

Raw prompts, diffs, chunk JSON, per-invocation `--log-file` diagnostics, and full
inspection reports normally live in
milestone-specific `/tmp/pi-...` paths. Record the actual locations, invocation
timestamps, hash, conversation, findings/disposition, capture gaps, and review
limitations in `docs/agy-reports/` and link from the handoff/log. Include the
selected adversarial guides/revisions and per-item dispositions, preserving
earlier findings even when the final review has no remaining defects. Temporary
files may disappear and persisted conversations may be unavailable; neither is
guaranteed archival storage. Commit concise evidence summaries, not large raw
streams. If durable raw retention is needed, choose an explicitly authorized
destination; do not silently upload captures or create a new service.
