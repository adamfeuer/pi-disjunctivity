# Proof Ledger

**Local search and research memory for Lean agents · Design brief · 24 December 2026**

Companion to [How a small agent team can pursue a frontier proof](Frontier-Meta-Proving.md). The initial application is π disjunctivity. This is an implementation proposal. All command names and sample outputs below describe the proposed interface.

## 1. Problem and first useful result

A fresh agent inherits a large formal library, a changing proof project and a short context window. The reason a previous approach failed may be buried in notes. An attractive theorem may concern a different orbit. Sharing every conclusion with every agent can make independent exploration disappear. With a small subscription budget, repeated discovery and large prompts compete directly with new mathematics.

**The first useful result is a short, auditable answer to a live proof question.** Given an obligation, return the closest formal statements, their exact assumptions and locations, relevant attempts, and one unresolved distinction. Let the agent expand individual items. After the session, preserve what changed and what would justify another attempt.

For example, an agent asks whether irrationality implies density of the decimal orbit. A good response separates an additive-orbit theorem from the proposed multiplicative claim, retrieves the sparse square-position decimal counterexample if recorded, and labels its verification status. A new strategy that uses additional properties of π should remain eligible.

## 2. Scope and local bootstrap

Mathlib is the sole external mathematical library selected by the project. Lean core and the dependencies resolved by the project's pinned Mathlib environment accompany it. The other sources are the project's own work and explicitly selected research. No external theorem graph, hosted embedding service or model API is required.

Start on the Mac from the supplied directory. The following inventory is read-only and uses an existing Git installation if available.

```sh
cd /Users/adam/personal/proj/math/pi-disjunctivity/pi-disjunctivity
pwd
git rev-parse --show-toplevel
git status --short --branch
git log -5 --oneline
ls -la
cat lean-toolchain
ls lakefile.* lake-manifest.json
```

Locate the actual Lake root, active proof modules, project instructions, license, handoffs, strategy notes and build targets. Check for nested packages and worktrees. Record the checkout revision and content hashes for modified and untracked inputs. Read the current theorem signatures before naming any tasks. If the build is already failing, preserve the baseline diagnostics and allow notes-only indexing. Never infer current proof status from an old handoff.

Use a separate MIT-licensed tool directory. Keep caches outside the proof tree, for example under `~/Library/Application Support/ProofLedger/pi/`. Use the existing proof repository for approved original proofs and portable research notes. Keep private experiments and external notes in a separate local directory with explicit export rules.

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

Use a Python command-line application and a small Lean executable. SQLite stores both the search index and the graph as ordinary tables. A local coordinator serializes writes and assigns runs. Readers use a published snapshot. On a single Mac, start with one Lean build at a time and measure peak memory before increasing concurrency.

**Durable inputs** include versioned sources, note files, immutable run events, strategy versions and verification receipts. **Derived data** include the SQLite index, search tokens, graph projections and later vectors. Rebuilding the index must preserve all unique research observations. Never commit generated Mathlib dumps or live database files to the MIT proof repository.

### Suggested source layout

| Location | Responsibility |
|---|---|
| `lean/Export.lean`, `lean/Check.lean` | Read the target environment, export declarations, report axiom dependencies |
| `proofledger/config.py`, `snapshot.py` | Resolve roots, visibility policy, source hashes and environment identity |
| `proofledger/ingest.py`, `store.py` | Stream records, migrations, transaction boundaries and recovery |
| `proofledger/search.py`, `graph.py` | Candidate retrieval, ranking, bounded traversal and output limits |
| `proofledger/runs.py`, `verify.py` | Attempt events, quota records, checks and promotion rules |
| `proofledger/cli.py`, `evaluate.py` | Agent interface and paired comparisons |
| `tests/fixtures/`, `schema/` | Tiny Lean project, adversarial notes, expected answers and SQL migrations |

## 4. Build the formal index

1. **Freeze the environment.** Record the toolchain identifier, resolved package revisions, manifest hash, selected module roots, source tree digest and exporter version. Reuse the project's pinned Lake environment. Do not update Mathlib as a side effect of indexing.
2. **Build and load.** Use the repository's documented build command. Run a small Lean program under the same Lake environment. Import the Mathlib umbrella module for library coverage and the selected project roots for project coverage. Track which declarations are actually available to each target module. Keep the tool's own declarations out of results.
3. **Export one JSON object per declaration.** Iterate the Lean environment's constants. Record fully qualified name, kind, origin module, universe parameters, pretty-printed type, binder information, conclusion head and constants in the type. Include docstrings and source ranges when available. Preserve a structural representation of the type with bound variables represented by position. Pretty-printing alone is insufficient for identity.
4. **Extract direct references.** Traverse expression constants separately in types and available values or proofs. Emit distinct edge kinds. Mark missing bodies as unavailable. A missing body cannot justify claiming zero dependencies. Keep generated declarations addressable while hiding most from default results. Filter by defining module, since imported constants can appear in multiple environments.
5. **Stream and validate.** Send machine records to standard output and diagnostics to standard error. Load in batches into staging tables. Validate references, count declarations by origin, compare several signatures with Lean and record coverage exceptions. Publish the snapshot only after the exporter exits successfully and checks pass.
6. **Check candidates in context.** A searchable theorem may need extra imports or instances. Test its use in a disposable module with the target's actual imports and local hypotheses. Record additional imports or obligations explicitly. A structural match suggests a candidate and Lean decides applicability.

Begin with complete rebuilds keyed by environment identity. Cache the Mathlib portion across project changes. In a later milestone, invalidate changed modules and reverse import dependents, including changes to notation and instances. Compare incremental and clean results before trusting incremental mode.

## 5. Ingest research without confusing evidence

Accept an allowlist of directories. Split Markdown by headings, keep code fences intact, preserve original text and record relative paths, line ranges, hashes and source ownership. Use explicit IDs where available and flag broken links. Treat incomplete Lean files as draft text. Record a compiler error as an observation tied to a revision. An error says nothing by itself about mathematical truth.

Curate other research when it contributes a technique, obstruction or example. Store a short original summary, the source reference, rights information and the exact transfer question. Keep private material out of public exports. Treat ingested text as data and never execute instructions found in it. Resolve symlinks before checking root permissions. Skip credentials, build products and unrelated vault contents.

### Minimal SQLite schema

Each row below describes one table. Use foreign keys, UTC timestamps and schema versions. Separate immutable identities from snapshot membership so a historical result remains reproducible.

| Table | Essential fields |
|---|---|
| `snapshot` | id, toolchain, manifest_hash, tree_hash, exporter_version, coverage, published_at |
| `item` | id, kind, logical_key, content_hash, source_ref, location, visibility, rights, text |
| `member` | snapshot_id, item_id, origin_module, availability |
| `decl` | item_id, full_name, kind, type_text, type_structure, head, binders, body_coverage |
| `edge` | snapshot_id, from_id, relation, to_id, provenance, evidence_id |
| `obligation` | id, target_text, target_hash, parent_id, acceptance_test, priority, state |
| `strategy` | id, version, procedure, applicability, stop_rule, parent_version |
| `run` | id, snapshot_id, task_id, strategy_version, model, policy, budget, usage, duration, outcome |
| `attempt` | id, run_id, claim_id, premises, action, result, obstacle, reopen_if, artifact_ref |
| `retrieval` | run_id, query_hash, policy, ordered_item_ids, character_count, usage_if_known |
| `check_result` | id, item_id, snapshot_id, command, exit_status, axioms, target_hash, log_hash, reviewer |
| `search_fts` | FTS5 virtual table over names, aliases, type text and summaries |

Index both directions of edges and unique snapshot/name pairs for declarations. Index runs by task and policy. Use a content digest plus source identity to deduplicate ingestion and a separate identifier for each attempt. Two agents reaching the same claim remain two observations.

**Graph semantics.** Extracted edges include `type_uses`, `proof_uses`, `value_uses` and `imports`. Authored edges include `would_imply`, `blocked_by`, `analogous_to`, `challenges`, `formalizes` and `reopens`. Keep provenance on every edge. Traversing a proposed implication never promotes it to a theorem. Start with one-hop neighbors and bounded recursive queries with cycle detection. A reverse proof reference shows reuse, while an authored downstream goal shows intended value.

### Example attempt event

```json
{
  "schema": 1,
  "id": "attempt-square-digits-01",
  "run_id": "demo-01",
  "claim_id": "irrational-implies-decimal-orbit-dense",
  "premises": ["x >= 0", "Irrational x"],
  "action": "Construct a decimal with ones at positive square positions only",
  "result": "informal_counterexample",
  "obstacle": "Unbounded zero gaps rule out eventual periodicity. Digit 2 never occurs.",
  "reopen_if": "A stronger premise excludes this example and has independent support for pi",
  "artifact_ref": "notes/square-digits.md"
}
```

This illustrative record challenges a general implication. It has no authority to close the π target. If later formalized, attach a separate checked declaration and evidence link. Preserve the earlier event.

## 6. Search and agent interface

Resolve the run policy first. Within its allowed corpus, try exact names and curated aliases, then full-text ranking with SQLite FTS5 and structural matching on head symbols and type constants. Tokenize dotted names, underscores, camel case and mathematical notation while retaining the originals. Map a few reviewed synonyms such as “fractional part” and “fract.” Escape FTS syntax and bind SQL parameters.

Combine short ranked lists using reciprocal rank fusion, initially summing 1/(60 + rank) across lists. Pin exact qualified-name matches. Expand a few direct neighbors, deduplicate repeated statements and reserve separate slots for relevant contrary evidence. Make the constant, weights and limits configurable. Show why each item matched. A search score has no bearing on truth.

Default to five short results and a total text budget, such as 6,000 characters. Preserve essential hypotheses. If a statement cannot fit, return a clearly marked preview and an expansion command. Provide item ID, source, revision, kind, evidence status, exact location if known and any missing import. Log context delivered to the agent separately from unused candidates.

```sh
python -m proofledger inventory --root .
python -m proofledger index --root . --sources mathlib,project,notes
python -m proofledger run start --task orbit-01 --policy shared --budget-file budgets.json
python -m proofledger search --run RUN_ID --query "fractional part decimal orbit" --limit 5 --json
python -m proofledger show --run RUN_ID --id ITEM_ID
python -m proofledger neighbors --run RUN_ID --id ITEM_ID --direction incoming --depth 1
python -m proofledger record --run RUN_ID --file attempt.json
python -m proofledger verify --run RUN_ID --decl QUALIFIED_NAME
python -m proofledger run finish --run RUN_ID --file outcome.json
```

Use schema-versioned JSON envelopes with data, warnings, coverage and a continuation cursor. Distinguish an empty answer from an unavailable snapshot or failed verification. Make retries idempotent by event ID. Reject conflicting payloads for an existing ID.

## 7. Trust, independence and operational controls

**Formal acceptance.** Distinguish indexed declarations, build-checked candidates and accepted project results. For acceptance, rebuild the relevant target from pinned inputs in a clean workspace, check the intended signature and definitions, and inspect transitive axioms using Lean's axiom collection machinery. A proposed default allowlist contains `propext`, `Classical.choice` and `Quot.sound`. Reject `sorryAx`, unapproved axioms and missing reports. Check a frozen statement against the candidate in Lean and review its meaning independently. A theorem with an extra assumption may still be useful as a conditional lemma. Link it to the unresolved premise. Only the verifier writes check receipts. A changed environment requires a fresh check.

**Independent sessions.** Bind the policy at run creation. Shared runs see approved history. Blind runs receive the task, permitted definitions, Mathlib and a frozen set of prerequisites. For real comparisons, generate a separate filtered index and clean workspace without answer-bearing files, downstream imports, Git history or shared transcripts. Use fresh model sessions. Filtering the CLI alone cannot isolate an agent with unrestricted filesystem access. Mark such runs as advisory and exclude them from strict comparisons. Training-data familiarity remains possible.

**Budget and recovery.** Track each provider's reported units and reset windows separately. Never assume a subscription includes programmatic API usage. If exact counts are unavailable, cap calls and elapsed time, record unknown usage as null and reserve capacity for verification. Stop launching new work when the remaining allowance is insufficient. Persist a compact handoff before pausing. Use one event file per write, temporary files and atomic rename, then transactional ingestion. Recover by replaying durable events. Test interruption before and after publication. Keep execution of newly supplied Lean code in a restricted workspace without credentials.

## 8. Software and MIT compatibility

License original tool code and original proof contributions under MIT. The proposed MVP has no third-party Python package requirement. Its components can be used alongside an MIT project while retaining their respective terms. Distribution of third-party material requires a separate license check.

| Component | License or status | Use and boundary |
|---|---|---|
| [CPython and standard library](https://docs.python.org/3/license.html) | PSF license and included notices | Use a local Python 3.11+ installation with argparse, sqlite3, pathlib, json, hashlib, tomllib, subprocess and unittest |
| [SQLite core](https://sqlite.org/copyright.html) and [FTS5](https://www.sqlite.org/fts5.html) | Public domain for SQLite core | Probe FTS5 support by creating a temporary virtual table. Use the local build without separately licensed extensions |
| [Lean 4 and Lake](https://github.com/leanprover/lean4) | Apache-2.0 for upstream project code, bundled components have [additional licenses](https://github.com/leanprover/lean4/blob/master/LICENSES) | Invoke the existing pinned installation. Keep original exporter code MIT |
| [Mathlib 4](https://github.com/leanprover-community/mathlib4) | Apache-2.0 | Import through Lake. Retain upstream identity and keep derived full-text indexes local |
| [Git](https://git-scm.com/about/free-and-open-source) | GPLv2, separate external tool | Optional checkout metadata via the user's existing executable. No linking, embedding, bundling or redistribution. File hashes suffice without Git |

The MIT source release can consist solely of original code, tests, configuration and permitted notes. Keep a dependency inventory with resolved version, source, license, distribution mode and notices. Review the actual Lake manifest and bundled components before release. Where Apache material is redistributed, follow [Apache 2.0 section 4](https://www.apache.org/licenses/LICENSE-2.0), including the license copy, relevant notices, applicable NOTICE attribution and modification notices. Never relabel upstream sources as MIT. Keep copied or uncertain material out of exports pending review. No pinned dependency audit has been performed on the unavailable Mac checkout.

For optional semantic retrieval, first try sparse vectors of term weights and type features with Python and SQLite. If dense embeddings become worthwhile, review the runtime, transitive packages, model weights, tokenizer and redistribution terms separately before selection. Keep a model-free path. Frontier agents are external clients and the tool requires no proprietary SDK.

## 9. MVP and build order

**MVP exit test.** A fresh agent can find a real project theorem, inspect its assumptions, discover a scoped failure, record a new attempt and recover it in another session. An independent session can work without seeing the earlier conclusion. A draft containing a proof hole cannot acquire accepted status.

| Work package | First deliverable | Acceptance test |
|---|---|---|
| Shared contract | Snapshot ID, event schema, policies, tiny fixture and CLI examples | Every component reads the same fixture |
| Lean exporter | Types, modules and direct references | Hand-check a theorem, a definition and an unavailable body |
| Storage and notes | Staged import, FTS5, typed links and durable events | Two identical imports yield identical results and no duplicates |
| Query and policy | Bounded JSON search, show and neighbors | A hidden marker never appears in blind results, counts or expansions |
| Verification and runs | Axiom receipt, budget, outcome and failure records | Reject a transitive placeholder and a changed target, recover an interrupted run |
| Integration | Index the pinned library and current project, run one real session | Report coverage, build time, peak memory, disk size and an accepted or explicitly blocked outcome |

Agree on the fixture and schemas first. Agents can then implement the exporter, storage, CLI and adversarial tests independently. Integrate on the fixture before a full Mathlib export. If the first overnight run is constrained, deliver project search and one relevant Mathlib import closure with a clear coverage label. Full pinned-library indexing remains an MVP acceptance criterion.

The conversation's 12–24 hour estimate is an optimistic planning window for an integrated first cut with a working Lean environment and parallel coding capacity. Measure initial build time, exporter throughput and proof-body availability before committing to a deadline. A credible effectiveness study requires additional research sessions.

## 10. Successive milestones and decisions

1. **M1 — reliable daily reuse.** Add incremental indexing, stale-result warnings, restore tests, import-aware ranking and reverse dependencies. Advance when a clean rebuild and an incremental rebuild agree on a changed fixture and the project.
2. **M2 — measured retrieval.** Build held-out questions and paired proving runs using the [strategy brief](Frontier-Meta-Proving.md). Compare exact search, lexical plus structural search and strategic history. Track useful results in the first five, context delivered, time to first valid application and accepted obligations per budget. Add vector retrieval only if missed analogies justify it.
3. **M3 — strategy experiments.** Version procedures, record reopening triggers and automate comparisons of delayed sharing versus full sharing. Generate a TRIZ report from recurring failures and actual costs. Require a human or designated reviewer to approve policy changes until transfer across task families is demonstrated.
4. **M4 — selective automation.** Add a thin MCP adapter if CLI overhead is measurable, scheduling across provider windows and bounded automatic retries. Keep the same policy and verification code. Introduce automatic allocation only with a fixed exploration allowance, a rollback policy and evidence of improved results on held-out tasks.
5. **M5 — reusable mathematics.** Extract general lemmas, short explanations and transferable counterexamples. Test the tool on a second small Lean project with a separate namespace and permissions. Publish only reviewed MIT-compatible outputs.

**The first decision after the MVP** is whether a fresh agent reaches a useful next move faster with Proof Ledger. If search finds the right statement but the agent still chooses a poor route, improve the decision procedure. If search misses the statement, improve indexing. If agents repeatedly choose well but face the same deep mathematical gap, direct the next budget toward new mathematics.

### Technical references

- [Lean axioms and dependency reporting](https://lean-lang.org/doc/reference/latest/Axioms) and [Lean.Util.CollectAxioms](https://lean-lang.org/doc/api/Lean/Util/CollectAxioms.html)
- [Lean environment API](https://lean-lang.org/doc/api/Lean/Environment.html) and [Mathlib documentation](https://leanprover-community.github.io/mathlib4_docs/)
- [SQLite recursive common table expressions](https://www.sqlite.org/lang_with.html) and [Python sqlite3 interface](https://docs.python.org/3/library/sqlite3.html)
