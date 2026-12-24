# Proof Ledger

**Local search and research memory for Lean agents · Design brief · 24 December 2026**

The [meta-plan](../meta-proof-plan.md#8-verification-and-knowledge-retention) governs research memory. The initial application is hexadecimal disjunctivity of π. Proof Ledger is a proposal. Its CLI, sample events and pilot tests below describe an unimplemented design.

## 1. Problem and first useful result

A fresh agent inherits a large formal library, a changing proof project and a short context window. The reason a previous approach failed may be buried in notes. An attractive theorem may concern a different orbit. Sharing every conclusion with every agent can make independent exploration disappear. With a small subscription budget, repeated discovery and large prompts compete directly with new mathematics.

**The first useful result is a short, auditable answer to a live proof question.** Given an obligation, return the closest formal statements, their exact assumptions and locations, relevant attempts, and one unresolved distinction. Let the agent expand individual items. After the session, preserve what changed and what would justify another attempt.

**First retrieval test.** Does the exact Bailey–Borwein–Plouffe (BBP) forcing sequence guarantee universal visitation independently of initialization? A passing answer must retrieve both of these checked results and explain why they coexist.

- [`exists_altered_seed_avoiding_bbpRecurrence`](../../PiDisjunctivity/BBP/AlteredSeedCountermodel.lean) supplies a real initial seed in [0,1) whose positive iterates all lie in (1/18, 14/15) despite the unchanged forcing. This refutes the universal claim over seeds.
- [`bbpRawEntry_hitsOpenIntervals_late_iff`](../../PiDisjunctivity/BBP/RationalEntry.lean) uses a fixed rational entry **after** coefficient N, with the next coefficient at N+1. Arbitrarily late open-interval visitation by its fractional parts is equivalent to the open obligation V. Neither direction establishes visitation on its own.

The answer must identify [V](../proof-plan.md#5-prove-the-missing-universal-visitation-theorem) for the actual zero-initialized orbit. For every 0 ≤ a < b ≤ 1 and every natural N, some n ≥ N must satisfy `a < bbpRecurrence (n + 1) < b`. Reject an answer that generalizes the counterexample to zero, drops the rational-entry condition, or reports V as proved. Follow the statements to their [audit guards](../../Test.lean) and the [earlier investigation](../m4-non-shadow-obstructions.md). This known case tests correctness. Reserve fresh questions for measuring usefulness.

## 2. Scope and local bootstrap

Keep [Lean](../../lean-toolchain) and [Mathlib](../../lakefile.toml) pinned to `v4.37.0-rc1`. Mathlib is the only direct external Lean dependency. Preserve its resolved stack without directly importing transitive packages. Use project modules, Lean core and standard libraries under the [trust policy](../dependencies-and-trust.md). No hosted index, embedding service or model API is required.

Run this read-only inventory from the active checkout. The first line shows the default Mac path. Use the actual root for a different worktree.

```sh
cd "$HOME/personal/proj/pi-disjunctivity/pi-disjunctivity"
pwd
git rev-parse --show-toplevel
git status --short --branch
git log -5 --oneline
ls -la
cat lean-toolchain
ls lakefile.* lake-manifest.json
```

Locate the actual Lake root, active proof modules, project instructions, license, handoffs, strategy notes and build targets. Check for nested packages and worktrees. Record the checkout revision and content hashes for selected modified and untracked inputs. Read the current theorem signatures before naming any tasks. If the build is already failing, preserve the baseline diagnostics and allow notes-only indexing. Never infer current proof status from an old handoff.

For repository integration, follow the [offline process tools](../process-tools.md) and use the existing Python 3.13 `uv` project and lockfile. Place original MIT tool code under `tools/` with fixtures under `tests/`. Keep the exporter outside the proof library and its public imports. Keep caches outside the proof tree, for example under `~/Library/Application Support/ProofLedger/pi/`. Use the existing proof repository for approved original proofs and portable research notes. Keep private experiments and external notes in a separate local directory with explicit export rules.

## 3. Architecture

```text
pinned Mathlib + project modules  ── Lean exporter ──┐
allowed Markdown + draft Lean   ── text importer ──┼─> snapshot builder
research records + run events   ── schema checks ──┘          |
                                                            v
                                     SQLite tables + FTS5 + typed edges
                                                            |
agent CLI <── bounded results <── policy-filtered search <───┘
    |
    └─> append attempt / request check ──> local verifier ──> evidence
```

Use a Python command-line application and a small Lean executable. SQLite stores both the search index and the graph as ordinary tables. A local coordinator serializes index writes and assigns IDs to authorized runs. Readers use a published snapshot. On a single Mac, start with one Lean build at a time and measure peak memory before increasing concurrency.

### Which records own the answers?

Proof Ledger indexes the [existing project memory](../proof-workflow.md#records-and-project-memory). Each result points back to an owning source, revision and location. Preserve dates and flag conflicting or stale assertions for inspection.

| Source | What to retrieve |
|---|---|
| [Proof plan](../proof-plan.md) and [blueprint](../proof-blueprint.md) | Milestone contracts, dependencies, status and unresolved hypotheses |
| [Research log](../research-log.md) and linked `m4-*.md` notes | Decisions, attempts, countermodels, scope of failures and reopening conditions |
| [Library root](../../PiDisjunctivity.lean), source modules and [Test.lean](../../Test.lean) | Actual definitions and signatures, audited dependencies and boundary examples |
| [Workflow](../proof-workflow.md), [meta-plan](../meta-proof-plan.md), review reports and [retrospectives](../retrospectives/) | Procedures, review findings, dispositions and lessons |
| [Handoffs](../handoff-template.md) | Dated restart context, budget baseline and evidence pointers |

Record new mathematical conclusions in the owning notes and existing research log through the normal review process. Local run events preserve telemetry and can propose an entry for review. They cannot promote a result, overwrite project status or be the sole home of a research conclusion. Rebuild the SQLite tables, search tokens, graph and later vectors from approved sources and replayable local events. A fresh checkout must recover the public research history without any private database. Keep live databases and generated Mathlib dumps outside Git.

### Suggested source layout under the repository root

| Location | Responsibility |
|---|---|
| `tools/lean/Export.lean`, `tools/lean/Check.lean` | Read the target environment, export declarations, report axiom dependencies |
| `tools/proofledger/config.py`, `snapshot.py` | Resolve roots, visibility policy, source hashes and environment identity |
| `tools/proofledger/ingest.py`, `store.py` | Stream records, migrations, transaction boundaries and recovery |
| `tools/proofledger/search.py`, `graph.py` | Candidate retrieval, ranking, bounded traversal and output limits |
| `tools/proofledger/runs.py`, `verify.py` | Attempt events, quota records, checks and promotion rules |
| `tools/proofledger/__main__.py`, `cli.py`, `evaluate.py` | Agent interface and paired comparisons |
| `tests/fixtures/`, `tools/proofledger/schema/` | Tiny Lean project, adversarial notes, expected answers and SQL migrations |

## 4. Build the formal index

1. **Freeze the environment.** Record the toolchain identifier, resolved package revisions, manifest hash, selected module roots, source tree digest and exporter version. Reuse the project's pinned Lake environment. Do not update Mathlib as a side effect of indexing.
2. **Build and load.** Use the repository's documented build command. Run a small Lean program under the same Lake environment. Start from `PiDisjunctivity` and index project declarations. Label imported dependencies outside the selected coverage. Add selected Mathlib modules when queries expose gaps. Reserve the Mathlib umbrella import for an explicitly justified full export. Track which declarations are actually available to each target module. Keep the tool's own declarations out of results.
3. **Export one JSON object per declaration.** Iterate the Lean environment's constants. Record fully qualified name, kind, origin module, universe parameters, pretty-printed type, binder information, conclusion head and constants in the type. Include docstrings and source ranges when available. Preserve a structural representation of the type with bound variables represented by position. Pretty-printing alone is insufficient for identity.
4. **Extract direct references.** Traverse expression constants separately in types and available values or proofs. Emit distinct edge kinds. Mark missing bodies as unavailable. A missing body cannot justify claiming zero dependencies. Keep generated declarations addressable while hiding most from default results. Filter by defining module, since imported constants can appear in multiple environments.
5. **Stream and validate.** Send machine records to standard output and diagnostics to standard error. Load in batches into staging tables. Validate references, count declarations by origin, compare several signatures with Lean and record coverage exceptions. Publish the snapshot only after the exporter exits successfully and checks pass.
6. **Check candidates in context.** A searchable theorem may need extra imports or instances. Test its use in a disposable module with the target's actual imports and local hypotheses. Record additional imports or obligations explicitly. A structural match suggests a candidate and Lean decides applicability.

Begin with complete rebuilds keyed by environment identity. Cache the Mathlib portion across project changes. In a later milestone, invalidate changed modules and reverse import dependents, including changes to notation and instances. Compare incremental and clean results before trusting incremental mode.

## 5. Ingest research without confusing evidence

Start with the tracked, explicitly allowlisted project records above. Include private or untracked material only by explicit selection and keep it out of public snapshots. Split Markdown by headings, keep code fences intact, preserve original text and record relative paths, line ranges, hashes and source ownership. Use explicit IDs where available and flag broken links. Treat incomplete Lean files as draft text. Record a compiler error as an observation tied to a revision. An error says nothing by itself about mathematical truth.

Curate other research when it contributes a technique, obstruction or example. Store a short original summary, the source reference, rights information and the exact transfer question. Keep private material out of public exports. Treat ingested text as data and never execute instructions found in it. Resolve symlinks before checking root permissions. Skip credentials, build products and unrelated vault contents.

### Minimal SQLite schema

Each row below describes one table. Use foreign keys, UTC timestamps and schema versions. Separate immutable identities from snapshot membership so a historical result remains reproducible. Derive obligation state from the cited source in that snapshot. A later check or review gets a new record.

| Table | Essential fields |
|---|---|
| `snapshot` | id, toolchain, manifest_hash, tree_hash, exporter_version, coverage, published_at |
| `item` | id, kind, logical_key, content_hash, source_ref, location, visibility, rights, text |
| `member` | snapshot_id, item_id, origin_module, availability |
| `decl` | item_id, full_name, kind, type_text, type_structure, head, binders, body_coverage |
| `edge` | snapshot_id, from_id, relation, to_id, provenance, evidence_id |
| `obligation` | id, snapshot_id, source_item_id, target_text, target_hash, parent_id, acceptance_test, priority, state |
| `strategy` | id, version, procedure, applicability, stop_rule, parent_version |
| `run` | id, snapshot_id, task_id, strategy_version, model, policy, budget, usage, duration, outcome |
| `attempt` | id, run_id, claim_id, premises, action, result, obstacle, reopen_if, artifact_ref, declaration |
| `retrieval` | run_id, query_hash, policy, ordered_item_ids, character_count, usage_if_known |
| `check_result` | id, item_id, snapshot_id, command, exit_status, axioms, target_hash, log_hash, reviewer |
| `search_fts` | FTS5 virtual table over names, aliases, type text and summaries |

Index both directions of edges and unique snapshot/name pairs for declarations. Index runs by task and policy. Use a content digest plus source identity to deduplicate ingestion and a separate identifier for each attempt. Two agents reaching the same claim remain two observations.

**Graph semantics.** Extracted edges include `type_uses`, `proof_uses`, `value_uses` and `imports`. Authored edges include `would_imply`, `blocked_by`, `analogous_to`, `challenges`, `formalizes` and `reopens`. Keep provenance on every edge. Traversing a proposed implication never promotes it to a theorem. Start with one-hop neighbors and bounded recursive queries with cycle detection. A reverse proof reference shows reuse, while an authored downstream goal shows intended value.

### Example attempt event

```json
{
  "schema": 1,
  "id": "attempt-bbp-seed-01",
  "run_id": "demo-01",
  "claim_id": "bbp-all-real-seeds-visit",
  "premises": ["every real initial seed in [0,1)", "unchanged bbpCoeff n"],
  "action": "Check the universal claim against an altered seed",
  "result": "counterexample_reference",
  "obstacle": "All positive iterates for one seed stay in (1/18, 14/15).",
  "reopen_if": "A revised claim restricts initialization and excludes this example",
  "artifact_ref": "PiDisjunctivity/BBP/AlteredSeedCountermodel.lean",
  "declaration": "PiDisjunctivity.exists_altered_seed_avoiding_bbpRecurrence"
}
```

This event points to a theorem. Bind the reference to the run snapshot and verify it separately before displaying a checked status. Keep the failed universal claim distinct from V.

## 6. Search and agent interface

Resolve the run policy first. Within its allowed corpus, try exact names and curated aliases, then full-text ranking with SQLite FTS5 and structural matching on head symbols and type constants. Tokenize dotted names, underscores, camel case and mathematical notation while retaining the originals. Map a few reviewed synonyms such as “fractional part” and “fract.” Escape FTS syntax and bind SQL parameters.

Combine short ranked lists using reciprocal rank fusion, initially summing 1/(60 + rank) across lists. Pin exact qualified-name matches. Expand a few direct neighbors, deduplicate repeated statements and reserve separate slots for relevant contrary evidence. Make the constant, weights and limits configurable. Show why each item matched. A search score has no bearing on truth.

Default to five short results and a total text budget, such as 6,000 characters. Preserve essential hypotheses. If a statement cannot fit, return a clearly marked preview and an expansion command. Provide item ID, source, revision, kind, evidence status, exact location if known and any missing import. Log context delivered to the agent separately from unused candidates.

```sh
uv run --locked --offline python -m tools.proofledger inventory --root .
uv run --locked --offline python -m tools.proofledger index --root . --sources notes,project
uv run --locked --offline python -m tools.proofledger run start --task bbp-seed-01 --policy shared --budget-file budgets.json
uv run --locked --offline python -m tools.proofledger search --run RUN_ID --query "BBP forcing and initial seed" --limit 5 --json
uv run --locked --offline python -m tools.proofledger show --run RUN_ID --id ITEM_ID
uv run --locked --offline python -m tools.proofledger neighbors --run RUN_ID --id ITEM_ID --direction incoming --depth 1
uv run --locked --offline python -m tools.proofledger record --run RUN_ID --file attempt.json
uv run --locked --offline python -m tools.proofledger verify --run RUN_ID --decl QUALIFIED_NAME
uv run --locked --offline python -m tools.proofledger run finish --run RUN_ID --file outcome.json
```

Replace `RUN_ID` with the ID returned at run creation and use that same ID in the attempt event. Use schema-versioned JSON envelopes with data, warnings, coverage and a continuation cursor. Distinguish an empty answer from an unavailable snapshot or failed verification. Make retries idempotent by event ID. Reject conflicting payloads for an existing ID.

## 7. Trust, independence and operational controls

**Formal acceptance.** Distinguish indexed statements, build-checked results, reviewed paper arguments and accepted Lean results. Only the verifier writes check receipts. Bind each to the pinned environment, exact statement, definitions, source digest and command output. Invalidate stale evidence on change. Preserve conditional results with all remaining hypotheses.

For Lean changes require the [project checks](../../AGENTS.md), including `lake build`, `lake env lean Test.lean` and `git diff --check`. Verify root exports, guarded signatures, actual boundary instantiations and transitive axiom reports. The mandatory allowlist is `propext`, `Classical.choice` and `Quot.sound`. Reject missing reports, proof holes, new axioms, `native_decide` and unsafe shortcuts. For integrated Python tooling run the [locked offline tests and documentation check](../process-tools.md#setup-and-checks).

Check receipts alone cannot grant project acceptance. Preserve the [required independent review](../gemini-review.md#current-user-directed-reviewer-replacement) of the exact change and intended meaning, including the separate read-only Codex reviewer for M4, applicable adversarial guides and dispositions of defects, improvements and questions. Surface missing reviews explicitly.

**Independent sessions.** Bind the policy at run creation. Shared runs see approved history. Blind runs receive the task, permitted definitions, Mathlib and a frozen set of prerequisites. For real comparisons, generate a separate filtered index and clean workspace without answer-bearing files, downstream imports, Git history or shared transcripts. Use fresh model sessions. Filtering the CLI alone cannot isolate an agent with unrestricted filesystem access. Mark such runs as advisory and exclude them from strict comparisons. Training-data familiarity remains possible.

**Budget.** The active user instructions or invoked prompt own the budget and reserve. In a budgeted Codex proof session follow [ai-usage](../../.agents/skills/ai-usage/SKILL.md) before work, before delegation and at checkpoints. Preserve the baseline and unused allowance in the existing handoff. Record unknown exact token counts as null. An unverifiable or exhausted required budget calls for a checkpoint with the next test, never an inferred allowance. Track providers and reset windows separately. A run record grants no authority to spend, delegate or schedule work.

**Recovery.** Use one local event file per write, temporary files and atomic rename, then transactional ingestion. Recover by replaying durable events. Test interruption before and after publication. Keep execution of newly supplied Lean code in a restricted workspace without credentials.

## 8. Software and MIT compatibility

License original tool code and original proof contributions under MIT. The proposed MVP needs no additional Python packages beyond the locked project environment. Reuse its Markdown parser. Retain the applicable terms for each component. Distribution of third-party material requires a separate license check.

| Component | License or status | Use and boundary |
|---|---|---|
| [CPython and standard library](https://docs.python.org/3/license.html) | PSF license and included notices | Use the project’s Python 3.13 environment with argparse, sqlite3, pathlib, json, hashlib, tomllib, subprocess and unittest |
| [SQLite core](https://sqlite.org/copyright.html) and [FTS5](https://www.sqlite.org/fts5.html) | Public domain for SQLite core | Probe FTS5 support by creating a temporary virtual table. Use the local build without separately licensed extensions |
| [Lean 4 and Lake](https://github.com/leanprover/lean4) | Apache-2.0 for upstream project code, bundled components have [additional licenses](https://github.com/leanprover/lean4/blob/master/LICENSES) | Invoke the existing pinned installation. Keep original exporter code MIT |
| [Mathlib 4](https://github.com/leanprover-community/mathlib4) | Apache-2.0 | Import through Lake. Retain upstream identity and keep derived full-text indexes local |
| [Git](https://git-scm.com/about/free-and-open-source) | GPLv2, separate external tool | Optional checkout metadata via the user's existing executable. No linking, embedding, bundling or redistribution. File hashes suffice without Git |

The MIT source release can consist solely of original code, tests, configuration and permitted notes. Keep a dependency inventory with resolved version, source, license, distribution mode and notices. Review the actual Lake manifest and bundled components before release. Where Apache material is redistributed, follow [Apache 2.0 section 4](https://www.apache.org/licenses/LICENSE-2.0), including the license copy, relevant notices, applicable NOTICE attribution and modification notices. Never relabel upstream sources as MIT. Keep copied or uncertain material out of exports pending review. A distribution audit remains future work.

For optional semantic retrieval, first try sparse vectors of term weights and type features with Python and SQLite. If dense embeddings become worthwhile, review the runtime, transitive packages, model weights, tokenizer and redistribution terms separately before selection. Keep a model-free path. Frontier agents are external clients and the tool requires no proprietary SDK.

## 9. MVP and build order

**MVP exit test.** A fresh agent can recover the two BBP results in section 1, explain their different hypotheses and locate the open obligation. After a reviewed note changes, a clean rebuild must find it with its original provenance. The tests must catch a missing premise, a stale receipt and a draft with a proof hole. No full Mathlib export is required.

| Order | First deliverable | Acceptance test |
|---|---|---|
| 1. Research history | Index a small tracked set of log entries, obstructions and reopening conditions with SQLite FTS5 | Trace the altered-seed failure to its original scope and recover it after deleting the derived index |
| 2. Project declarations | Export project signatures and available references, link the blueprint and guarded audits | Compare a theorem, a definition and an unavailable body with Lean. Report coverage gaps |
| 3. Combined search | Return bounded results with provenance, contrary evidence and a link to the full statement | Pass the BBP test and distinguish unavailable evidence from an empty result. Reject changed targets and transitive placeholders |
| 4. Targeted Mathlib search | Add relevant import closures only where missed queries justify the cost | Recover a missed candidate and check it under the intended imports and hypotheses |
| 5. Broader coverage and automation | Consider a full pinned-library export, strategy trials and automation separately | Expand only after comparisons show a benefit sufficient to cover setup and maintenance |

**Checkpoint after step 1.** Compare history search alone with `rg` over the same records. Both groups retain existing Lean and source search. Use fresh questions about failed attempts and reopening conditions. Record when missing declaration information changes an independently reviewed decision. Use those cases to decide whether to build the exporter.

**Checkpoint after step 3.** If the pilot proceeds, compare combined search with history search alone and the original baseline on fresh cases. This isolates the added value of indexing declarations. For both checkpoints, hold revision, model and budget fixed. Exclude answer-bearing briefings, fixtures and later summaries. Count failures and timeouts, measure time and context to a correct next decision, and include ingestion, review and upkeep.

Adopt only if the gain justifies the total cost without losing essential hypotheses. If results are inconclusive, keep the existing workflow and identify the next discriminating test. Rollback can discard the index while preserving the source records.

Treat 12–24 hours as an unverified estimate for a first cut. Measure a small export and ingestion run, including elapsed time, throughput, body coverage, peak memory and disk use, before setting a deadline. A credible effectiveness study needs additional research sessions.

A possible retrieval test is to find two [partial paths](../meta-proof-plan.md#how-to-choose-the-next-object)
where one supplies a property needed by the other. Compare with manual search
in existing records. Include a near match with incompatible quantifiers. Show
both sets of premises and label any proposed connection as unverified.

## 10. Successive milestones and decisions

The PL labels below refer only to optional tooling. The [mathematical milestones](../proof-plan.md) retain their existing names and acceptance criteria.

1. **PL1 — Reliable daily reuse.** Add stale-result warnings, restore tests and import-aware ranking. Introduce incremental indexing only if rebuild time warrants it. Compare clean and incremental results after a change.
2. **PL2 — Measured retrieval.** Use the [evaluation procedure](../meta-proof-plan.md#lightweight-evaluation) to compare exact search, lexical plus structural search and strategic history. Track time to a valid application, context delivered and accepted obligations per budget. Evaluate discovery decisions separately. Test full-library coverage or vectors only for demonstrated misses.
3. **PL3 — Strategy experiments.** Compare delayed sharing with full sharing. For strict comparisons, test that a hidden marker never appears in blind results, counts or expansions. Record failures and actual costs. Review proposed policy changes before adoption.
4. **PL4 — Selective automation.** Consider an MCP adapter if CLI overhead is measurable. Keep policy and verification code shared. Require explicit authorization for scheduling and allocation, obey retry limits and preserve a rollback path.
5. **PL5 — Reusable mathematics.** Extract general lemmas, short explanations and transferable counterexamples. Test the tool on a second small Lean project with separate permissions. Publish only reviewed MIT-compatible outputs within authorized scope.

If search finds the right statement but the agent chooses a poor route, revisit the decision procedure. If search misses the statement, improve indexing. If agents repeatedly choose well and reach the same mathematical gap, prioritize new mathematics.

### Technical references

- [Lean axioms and dependency reporting](https://lean-lang.org/doc/reference/latest/Axioms) and [Lean.Util.CollectAxioms](https://lean-lang.org/doc/api/Lean/Util/CollectAxioms.html)
- [Lean environment API](https://lean-lang.org/doc/api/Lean/Environment.html) and [Mathlib documentation](https://leanprover-community.github.io/mathlib4_docs/)
- [SQLite recursive common table expressions](https://www.sqlite.org/lang_with.html) and [Python sqlite3 interface](https://docs.python.org/3/library/sqlite3.html)
