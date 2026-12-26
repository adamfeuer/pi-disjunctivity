# Research effectiveness multipliers implementation plan

**Status:** Phase 1 and Phase 2 implemented on `meta/process` (2026-12-25);
Multiplier 5B remains deferred (**To be implemented later**). This document
specifies the staged, reversible implementation of six research effectiveness
multipliers designed to strengthen discovery and falsification within M4 without
adding external Lean dependencies or weakening verification gates. See
[Section 11](#11-implementation-pilot-and-review-receipts-2026-12-25) and the
dedicated implementation report
([2026-12-25-research-multipliers-implementation.md](codex-reports/2026-12-25-research-multipliers-implementation.md))
for exact deliverables, Scout S1 pilot receipts, offline validation, and
independent Astra acceptance review dispositions. No mathematical progress on
`V`, `Hπ`, M4, or `PiHexadecimalDisjunctivity` is claimed here, and all theorem
contracts and [independent acceptance review](gemini-review.md) requirements
remain unchanged.

---

## 1. Guiding principles and guardrails

Every multiplier in this plan obeys four project constraints:

1. **Zero Lean trust expansion.** All discovery harnesses, symbolic/CAS
   oracles, evolutionary search scripts, and obstruction indices operate
   strictly in the pre-Lean discovery layers (`Gate 0`–`Gate 2` in
   [meta-proof-plan.md](meta-proof-plan.md#basis-point-audits-and-bounded-multi-basis-exploration)).
   Mathlib remains the sole direct external Lean library, and Lean `v4.37.0-rc1`
   pins, axiom audits (`Test.lean`), and kernel checking remain untouched.
2. **Reversible, bounded pilots.** Each multiplier ships as a small, testable
   pilot evaluated under
   [lightweight evaluation](meta-proof-plan.md#lightweight-evaluation) at the
   next scheduled process review (or after three cycles of use), with an
   explicit rollback trigger if its maintenance or reporting overhead exceeds
   its decision-changing value.
3. **No unmeasured hype.** Track concrete operational outcomes—time to
   falsify a candidate, dead ends avoided, new constraints discovered, and
   decisions changed—rather than speculative speedup claims.
4. **Preserve clean-room boundaries.** Discovery tools must never leak incumbent
   BBP framing into clean-room orthogonal-basis scouts
   ([proof-workflow.md](proof-workflow.md#carbon-and-astra-assignments)).

---

## 2. Sequenced rollout overview

| Phase | Multiplier | Target layer | Status | Anticipated payoff (unmeasured design estimate) |
| --- | --- | --- | --- | --- |
| Phase 1 | [1. Executable `Gate 0` / `Gate 1` Falsification Harness](#3-multiplier-1-executable-gate-0--gate-1-falsification-harness) | `Gate 0`–`Gate 1` | Implemented on `meta/process` (`tools/gate_harness/`) | Estimated faster reusable inner-loop screening versus ad hoc countermodel scripts (pending 3-cycle evaluation) |
| Phase 1 | [3. Queryable "Negative Knowledge" Obstruction Index](#5-multiplier-3-queryable-negative-knowledge-obstruction-index) | Cross-session memory & clean-room scouts | Implemented on `meta/process` (`docs/obstructions-index.json` + `tools/query_obstructions.py`) | Compact dead-end retrieval without loading ~730 KB of historical prose (pending 3-cycle evaluation) |
| Phase 1 | [4. $\pi$-Blind "Operation-First" Retrieval Protocol](#6-multiplier-4-pi-blind-operation-first-retrieval-protocol) | Discovery & scouts | Implemented on `meta/process` ([proof-workflow.md](proof-workflow.md#operation-first-retrieval-and-two-step-re-grounding)) | Intended to reduce Bailey–Crandall / $\pi$-folklore prior lock-in (pending A/B scout comparison) |
| Phase 2 | [5A. Dedicated CAS / Exact-Arithmetic & SMT Oracles](#7-multiplier-5a-dedicated-cas--exact-arithmetic--smt-oracles) | `Gate 1` | Implemented on `meta/process` (`tools/gate_harness/oracles.py` + locked `sympy`/`mpmath`) | Intended to reduce manual algebra/precision drift via replayable exact receipts (pending 3-cycle evaluation) |
| Phase 2 | [2. Evolutionary / Program-Search Loop over Constructions](#4-multiplier-2-evolutionary--program-search-loop-over-constructions) | `Gate 1` (esp. Scout S1) | Implemented & offline-piloted on `meta/process` (`tools/evo_search/`) | Explores multi-parameter slack coordinates $\Delta = \mathrm{Gain} - \mathrm{Loss}$ on larger families (pending comparison against enumeration) |
| Phase 2 | [6. Reverse-Mathematics / Hypothesis-Weakening Probes in Lean](#9-multiplier-6-reverse-mathematics--hypothesis-weakening-probes-in-lean) | `Gate 2`–`Gate 3` | Implemented on `meta/process` ([proof-workflow.md](proof-workflow.md#reverse-mathematics-and-hypothesis-weakening-scratch-probes-in-lean)) | Identifies demonstrated sufficiency boundaries `H'` within tested conjuncts and checks against `3 + K_w` |
| Deferred | [5B. Third Frontier Model Family](#8-multiplier-5b-third-frontier-model-family-to-be-implemented-later) | Strategy reviews & clean-room scouts | **To be implemented later** | Intended to further decorrelate model priors once a suitable model is chosen |

---

## 3. Multiplier 1: Executable `Gate 0` / `Gate 1` Falsification Harness

### Goal

Turn the project's pre-compiled countermodel gallery (`4C`, `F`, finite-scale
irrational twists `R_B`, generic Cantor `3 + K_w` samples, rational
approximations, and carry-free function-field analogues) into a fast,
reusable local Python CLI so any candidate invariant, inequality, or
separation claim can be falsified in seconds.

### Implementation steps

1. **Inventory existing ad hoc scripts and formulas.** Extract the exact
   definitions of the recorded countermodels from
   [m4-non-bbp-candidate-bases.md](m4-non-bbp-candidate-bases.md),
   [m4-collision-visitation-bridge.md](m4-collision-visitation-bridge.md), and
   [m4-non-shadow-obstructions.md](m4-non-shadow-obstructions.md).
2. **Create a minimal package under `tools/gate_harness/`.**
   - `models.py`: exact-arithmetic generators (Python `fractions.Fraction` /
     exact integer arithmetic, plus high-precision interval arithmetic where
     needed) for $\pi$ prefixes/approximants and each countermodel class,
     explicitly tagged by the three `Gate 0` classes in
     [meta-proof-plan.md](meta-proof-plan.md#basis-point-audits-and-bounded-multi-basis-exploration):
     (i) target-domain counterexamples, (ii) frame-specific countermodels, and
     (iii) cross-domain analogues.
   - `cli.py`: runner accepting a candidate predicate/invariant script (or
     built-in probe such as `ord_{q_{n,odd}}(16)`, $2$-adic preperiod
     $\lceil a_n / 4 \rceil$, Wronskian rank, or $p$-adic valuation profile)
     across scales and emitting a compact JSON + Markdown `Gate 0`/`Gate 1`
     receipt.
3. **Add deterministic unit tests under `tests/`.** Verify exact-arithmetic
   sanity checks (e.g., `4C(n)` sums to `0`, known `Gate 0` failures reproduce
   deterministically) via
   `uv run --locked --offline python -m unittest discover -s tests -v`.
4. **Integrate into the workflow.** Document the one-command invocation in
   [proof-workflow.md](proof-workflow.md) as the default pre-Lean check for
   `Gate 0` and `Gate 1` probes.

### Evaluation and rollback

- **Success criterion:** Used across at least 3 research cycles; catches at
  least one false invariant or scale collapse in under 2 minutes without
  custom boilerplate.
- **Rollback trigger:** If maintaining countermodel generators takes more
  effort than ad hoc scripts over 3 cycles, freeze the harness and keep only
  the core `models.py` definitions.

---

## 4. Multiplier 2: Evolutionary / Program-Search Loop over Constructions

### Goal

Pair LLM construction proposals with the exact-arithmetic evaluator from
Multiplier 1 (and CAS tools from Multiplier 5A) in a bounded evolutionary loop
to optimize parametric families—such as Beukers/Padé period integrals,
auxiliary polynomials, or multi-radix linear forms—where hand-tuning
asymptotic exponents (`Δ = Gain - Loss`) is error-prone.

### Implementation steps

1. **Define a strict evaluation contract (`tools/evo_search/evaluator.py`).**
   - Input: a candidate Python function returning exact symbolic or rational
     approximants $(p_n, q_n)$ or integral/weight parameters.
   - Fitness vector (non-scalarized, to prevent reward hacking):
     (a) `Gate 0` survival (hard filter),
     (b) nonvanishing Wronskian / linear-independence rank,
     (c) exact multiplicative order $\mathrm{ord}_{q_{n,\mathrm{odd}}}(16)$
     versus usable shift window, and
     (d) empirical asymptotic slack $\Delta = \mathrm{Gain} - \mathrm{Loss}$.
2. **Implement a bounded mutation-and-archive loop (`tools/evo_search/loop.py`).**
   - Store top-$K$ diverse candidates (MAP-Elites style, bucketed by basis
     family and denominator structure) in a local scratch JSON archive so
     search does not collapse onto one local optimum.
   - Run strictly offline/sandboxed with hard per-candidate CPU and memory
     timeouts and a fixed generation cap per research cycle.
3. **Pilot target: Scout S1 (Padé / Beukers Wronskian families).** Run a
   single bounded `Gate 1` pilot on
   [m4-non-bbp-candidate-bases.md](m4-non-bbp-candidate-bases.md) Scout S1
   before considering broader use.

### Evaluation and rollback

- **Success criterion:** Produces either a parametric family with strictly
  improved verified slack $\Delta$ over hand-derived baselines, or a sharp
  exact-arithmetic obstruction explaining why the search space saturates at
  $\Delta \le 0$.
- **Rollback trigger:** Retire the evolutionary loop if 2 bounded pilots yield
  only degenerate or overfit finite-scale artifacts with no asymptotic insight.

---

## 5. Multiplier 3: Queryable "Negative Knowledge" Obstruction Index

### Goal

Extract a compact, machine-queryable index of killed mechanisms, countermodels,
and reopening conditions from the ~730 KB
[research-log.md](research-log.md) and ~220 KB
[m4-handoff.md](m4-handoff.md)—implementing the highest-value minimal slice of
[tools/Proof-Ledger.md](tools/Proof-Ledger.md) without building a heavy
database service.

### Implementation steps

1. **Define a minimal schema (`docs/obstructions-index.json` or `.yaml`).**
   Each entry holds only six fields:
   - `id` (stable short key, e.g., `OBS-BBP-4C-TOP-OCTAVE`)
   - `basis` (`root`, `bbp`, `pade`, `multiradix`, etc.)
   - `mechanism` (one-line summary of the attempted claim/invariant)
   - `killed_by` (exact countermodel or obstruction class)
   - `missing_invariant` (exact property still needed)
   - `source` (relative doc link + cycle number) and `reopening_trigger`
2. **Backfill from Cycles 1–6 and key M4 barrier docs.** Populate an initial
   seed of the ~15–25 sharpest obstructions (including `4C`, `F`, `3 + K_w`
   Cantor typicality exclusions, altered-seed countermodel, and top-octave
   `{1,5} mod 8` non-separation).
3. **Add a tiny query CLI (`tools/query_obstructions.py`).**
   - Supports filtering by `--basis`, `--exclude-basis bbp` (for clean-room
     scouts!), and keyword search.
   - Output fits in <40 lines so it can be pasted directly into a clean-room
     scout prompt without leaking BBP APIs.
4. **Add schema & link validation.** Validate JSON/YAML structure and source
   links inside `tests/` (and hook into `tools/check_docs.py` if appropriate).
5. **Lightweight upkeep rule.** Add or update at most one entry per research
   cycle when a mechanism is retired or suspended.

### Evaluation and rollback

- **Success criterion:** Clean-room scouts and fresh sessions stop
  re-proposing already-killed mechanisms, and cycle startup context shrinks
  measurably.
- **Rollback trigger:** If the index drifts out of sync with
  [research-log.md](research-log.md) or adds noticeable cycle-close friction
  over 3 cycles, freeze it as a static snapshot.

---

## 6. Multiplier 4: $\pi$-Blind "Operation-First" Retrieval Protocol

### Goal

Prevent frontier models from snapping to Bailey–Crandall / base-16 BBP
folklore by adding an explicit **$\pi$-blind, operation-first** query mode to
clean-room scouting and cross-field exploration.

### Implementation steps

1. **Create a reusable prompt template in [proof-workflow.md](proof-workflow.md).**
   - Strip `Real.pi`, "BBP", "hexadecimal", and "normality of $\pi$" from the
     initial query.
   - State only: (a) the abstract objects available (e.g., a sequence of
     reduced rationals $p_n/q_n \to \theta$ with nonvanishing Wronskian and
     growth bounds), (b) the exact missing operation needed (e.g., forcing
     orbit density of $\{b^n \theta \bmod 1\}$ without equidistribution), and
     (c) the representation-free `Gate 0` obstruction (generic Cantor points
     share optimal Diophantine exponents and transcendence).
   - Ask for 3–5 concrete mechanisms from distinct subfields (ergodic theory,
     Mahler/automata theory, $p$-adic analysis, additive combinatorics,
     Diophantine approximation), naming the exact hypotheses and failure mode
     of each.
2. **Require a two-step re-grounding check.** After receiving the $\pi$-blind
   mechanisms, re-introduce $\pi$ and immediately run each candidate through
   `Gate 0` (Multiplier 1) before any deeper write-up.
3. **Pilot during the next strategy review or clean-room scout.** Compare one
   $\pi$-blind pass against a standard clean-room pass on the same bottleneck,
   recording whether it surfaced a mechanism not previously in
   [m4-non-bbp-candidate-bases.md](m4-non-bbp-candidate-bases.md).

### Evaluation and rollback

- **Success criterion:** Surfaces at least one genuinely distinct candidate
  mechanism or cross-field transfer that passes `Gate 0` and was absent from
  $\pi$-named prompts.
- **Rollback trigger:** Drop the extra template if 2–3 trials produce only
  overly abstract textbook summaries that fail to transfer back to $\pi$.

---

## 7. Multiplier 5A: Dedicated CAS / Exact-Arithmetic & SMT Oracles

### Goal

Separate mathematical conjecturing (LLM) from exact symbolic, high-precision,
and $p$-adic computation (CAS/SMT) during `Gate 1` probes so asymptotic
exponents, Padé approximants, and modular orders are computed exactly rather
than estimated by hand.

### Implementation steps

1. **Standardize offline Python symbolic/precision stack via `uv`.**
   - Evaluate adding `sympy` and `mpmath` as optional dev/discovery
     dependencies in `pyproject.toml` (locked for `--locked --offline` runs,
     strictly outside Lean).
2. **Define optional local binary adapters (graceful fallback if absent).**
   - Optional thin wrappers in `tools/gate_harness/oracles.py` for local
     `gp` (Pari/GP for fast $p$-adic orders, LLL, and continued fractions) or
     `z3` (for finite-scale combinatorial/shift-pattern feasibility checks),
     falling back cleanly to pure Python/SymPy when not installed.
3. **Enforce receipt hygiene.** Every `Gate 1` report citing a CAS/SMT output
   must record exact input parameters, precision/exactness mode, script path,
   and command output—never conflating finite-scale numerical evidence with a
   general theorem.

### Evaluation and rollback

- **Success criterion:** Reduces manual algebra/precision errors in `Gate 1`
  computations (especially Scout S1 Wronskian/Padé checks and multi-radix
  order checks) while keeping `uv` offline tests fast and green.
- **Rollback trigger:** Keep only the minimal libraries actually exercised by
  `tools/gate_harness/` after 3 cycles; remove unused adapters.

---

## 8. Multiplier 5B: Third Frontier Model Family *(To be implemented later)*

> **Status: To be implemented later.** Do **not** implement or wire up a third
> model family yet. Anthropic/Claude is excluded for now while the user
> researches which alternative frontier model family is most suitable for this
> project.

### Intended role (once a model is selected)

- **Advisory diversity only (initially):** Use the third frontier model
  selectively for **3-cycle strategy reviews** and **clean-room `Gate 0`–`Gate 1`
  orthogonal-basis scouts**, further decorrelating mathematical priors beyond
  Gemini Carbon + ChatGPT Astra.
- **Unchanged governance:** Gemini Carbon remains supervisor/integrator and
  fresh uninvolved ChatGPT Astra remains the mandatory independent acceptance
  reviewer unless the user explicitly revises
  [gemini-review.md](gemini-review.md).

### Pre-implementation selection criteria (for the user's model research)

When evaluating candidate third frontier models, check five criteria:

1. **Genuine training/prior diversity:** Distinct provider and post-training
   lineage from both Gemini Carbon and ChatGPT Astra.
2. **Frontier mathematical & formal-reasoning strength:** Strong performance on
   open-ended proof strategy, counterexample construction, and exact quantifier
   critique (not merely short-answer math benchmarks).
3. **Clean-room & read-only isolation:** Supports fresh stateless contexts via
   CLI/API with read-only or no-tool modes so clean-room scouts and advisory
   reviews cannot mutate files or inherit prior conversation history.
4. **Transparent budget & usage metering:** Predictable cost/allowance tracking
   compatible with the project's supervisor usage monitoring policy in
   [AGENTS.md](../AGENTS.md#supervisor-usage-monitoring).
5. **Low integration friction:** Works cleanly within existing bounded
   assignment packets ([proof-workflow.md](proof-workflow.md#carbon-and-astra-assignments))
   without requiring a new always-on daemon or custom agent framework.

### Deferred implementation checklist (when authorized)

1. Record the chosen model, provider, CLI/invocation shape, and budget rules in
   [proof-workflow.md](proof-workflow.md) and [meta-proof-plan.md](meta-proof-plan.md).
2. Run a 2-cycle bounded pilot on one clean-room scout (`Gate 0`–`Gate 1`) and
   one strategy review with Carbon's provisional ranking withheld.
3. Evaluate at the next process review whether the third model surfaced a
   distinct surviving mechanism or defect that both Carbon and Astra missed.

---

## 9. Multiplier 6: Reverse-Mathematics / Hypothesis-Weakening Probes in Lean

### Goal

Use Lean not only to verify finished bridges, but as a precision instrument to
probe **demonstrated sufficiency boundaries `H'`** within tested conjuncts that
still discharge `V` or `H(Real.pi)`—and immediately test whether Cantor
typicality (`3 + K_w`) already satisfies `H'`.

### Implementation steps

1. **Add a "minimal-premise probe" step to conditional Lean work.**
   Whenever a conditional bridge `H → V` or `H → H(Real.pi)` is formalized (or
   already exists in `PiDisjunctivity/`), run a bounded `/tmp` scratch probe:
   - Drop or weaken one conjunct/quantifier at a time (e.g., uniform vs.
     cofinal, full equidistribution vs. positive-density/liminf hitting,
     all primes vs. a subsequence of anchors).
   - Inspect `#print axioms` and exact elaboration through `import PiDisjunctivity`
     to see which weakened `H'` still closes the proof.
2. **Pair every weakened `H'` with an immediate `Gate 0` Cantor check.**
   - If `3 + K_w` satisfies `H'`, then either `H'` is *too weak* (impossible
     for `H' → V` to hold—exposing a hidden assumption!) or the remaining gap
     lives precisely in the conjunct just removed.
   - Record the sharpest surviving boundary `(H'_min, countermodel_for_H'_weaker)`
     in the obstruction index (Multiplier 3) and
     [proof-blueprint.md](proof-blueprint.md).
3. **Keep production modules clean.** All exploratory weakening happens in
   disposable `/tmp` probes; only genuinely sharper, independently reviewed
   conditional bridges enter `PiDisjunctivity/`.

### Evaluation and rollback

- **Success criterion:** Tightens at least one active conditional bridge in
  `PiDisjunctivity/` or eliminates an over-strong hypothesis before spending a
  discovery cycle trying to prove it.
- **Rollback trigger:** Keep the step optional rather than mandatory if it
  rarely changes the active hypothesis over 3 conditional formalizations.

---

## 10. Recommended execution order and acceptance checks

1. **Start with Phase 1 (highest payoff, lowest risk):**
   - Build **Multiplier 3** (Obstruction Index seed + query CLI) and
     **Multiplier 1** (Executable `Gate 0` / `Gate 1` Harness) together—they
     reinforce each other directly.
   - Adopt **Multiplier 4** ($\pi$-Blind Operation-First prompt template) in
     the very next clean-room scout.
2. **Advance to Phase 2 once Phase 1 is validated in live cycles:**
   - Add **Multiplier 5A** (CAS/exact-arithmetic oracles) to power
     **Multiplier 2** (Evolutionary search pilot on Scout S1).
   - Apply **Multiplier 6** (Lean hypothesis-weakening probes) on the next
     conditional bridge before investing in proving its premise.
3. **Hold Multiplier 5B (Third Frontier Model Family)** as **to be implemented
   later** until the user completes model research and explicitly authorizes
   integration.
4. **Validation for every implementation PR/commit:**
   - Process/docs/tool changes:
     `uv run --locked --offline python -m unittest discover -s tests -v`,
     `uv run --locked --offline python tools/check_docs.py`, and
     `git diff --check`.
   - Lean changes (only when production `.lean` files change):
     `lake build`, `lake env lean Test.lean`, and `git diff --check`.
   - Follow [independent acceptance review](gemini-review.md) at required
     gates before accepting milestone changes.

---

## 11. Implementation, pilot, and review receipts (2026-12-25)

All Phase 1 (`Multipliers 1, 3, 4`) and Phase 2 (`Multipliers 5A, 2, 6`)
deliverables were implemented on branch `meta/process` from baseline `62ba510`,
leaving **Multiplier 5B** deferred (**To be implemented later**) and leaving all
Lean pins, production `.lean` modules, `Test.lean`, `.github/workflows/lean_action_ci.yml`,
and active `m4/bbp-5adic` worktree records untouched:

1. **Multiplier 1 (`tools/gate_harness/models.py`, `cli.py`, `__main__.py`):**
   15-entry target and countermodel gallery (explicitly revised from 14 to 15
   entries when separating existential `cantor_typical_existence` from rational
   `cantor_periodic_fixture`) tagged across `target_reference`,
   `target_domain_counterexample`, `frame_specific_countermodel`, and
   `cross_domain_analogue`, using four-valued property statuses
   (`established_true`, `established_false`, `open_conjectured`, `inapplicable`)
   across a complete 17-key `STANDARD_GALLERY_PROPERTIES` schema with De
   Morgan-consistent `prop_and` / `prop_or` / `prop_not` combinators and
   archimedean irrational-domain scoping for `optimal_mu_le_7_11`
   (Zeilberger–Zudilin 2020 $\mu(\pi) \le 7.103206 < 7.11$) and `mu_equals_2`,
   independently validated `target_conclusion_status`, symmetric `math_domain`
   separation (`archimedean_real` vs. `positive_characteristic_laurent`),
   target-relative counterexample classification across non-target same-domain
   gallery entries, and target/basis-scope compatibility (requiring
   `positive_characteristic_laurent` under `carlitz` scope while screening all
   14 `archimedean_real` gallery models under representation-free `root`,
   `mahler`, and `multiradix` scopes), executable `conclusion_params` contracts
   for `uniform_single_anchor_dispersion` (exposing `single_anchor_geometry`,
   validating target and countermodel reduced partial-fraction naive rational
   height $H_{\mathrm{pf}}$, e.g. $4$ on `actual_pi_bbp` and `null_4C`,
   $2 \cdot 16^{100}$ on `twist_RB`, and $4 \cdot 3^{320} - 2$ on `twist_pow3`,
   enforcing the $H = 16$ circular-distance Turán floor $1/15$ alongside all 18
   exact finite-anchor witnesses reconciled across all six Wall-C models at
   $r \in \{1, 2, 3\}$ such as `10/105 = 2/21` at $r = 2$ and `9787/75855` at
   $r = 3$ on `actual_pi_bbp` for universal all-anchor contracts, asymptotic
   lower-limit certificates such as $1/3$ on `wall_F` across both quantifiers,
   plus distinct eventual, cofinal-subsequence, and finite-range collapse
   certificates),
   separation of `supporting_conclusion_models` from unresolved/inapplicable
   scrutiny warnings, `dont_inherit=True` `.pyc`-bypassing byte compilation for
   custom `--script` probes, strictly increasing positive multi-scale `Gate 1`
   checks (reporting single-scale comparison fields as `None` / `n/a`), and
   `Gate 1` certified shift-window, `ratHexNearCollisionCount`, and $5$-adic
   accelerated-shadow profiles across all six Wall-C models through anchor
   $r = 3$ ($N_3 = 1953$).
2. **Multiplier 3 (`docs/obstructions-index.json`, `tools/query_obstructions.py`):**
   20-entry validated JSON index covering non-BBP (`root`, `multiradix`, `pade`,
   `mahler`, `carlitz`) and BBP (Cycles 1–6 and structural barriers) entries
   using seven single-line string keys (`id`, `basis`, `mechanism`, `killed_by`,
   `missing_invariant`, `source`, `reopening_trigger`) with mandatory `#anchor`
   links, `< 40`-line `--exclude-basis bbp` ($\pi$-aware non-BBP) and
   `--pi-blind` (constant-blind `theta` / `base b = 2^k`) projections, shared
   BBP-frame and case-sensitive camelCase `Pi`/`Hex` leakage guards across all
   serialized fields (supplemented by manual semantic review), and automated
   validation in `tools/check_docs.py`.
3. **Multiplier 4 ([proof-workflow.md](proof-workflow.md#operation-first-retrieval-and-two-step-re-grounding)):**
   Constant-blind, operation-first retrieval prompt template qualified for
   general $b = 2^k$ including $b = 2$ (paired with
   `tools/query_obstructions.py --pi-blind`) and mandatory two-step re-grounding
   check ($\pi$ specialization + immediate executable `tools/gate_harness`
   screen).
4. **Multiplier 5A (`tools/gate_harness/oracles.py` + `pyproject.toml` / `uv.lock`):**
   Locked `sympy` (`1.14.0`) and `mpmath` (`1.3.0`) in `uv.lock` (preserving
   existing `markdown-it-py==4.3.0` and `pyyaml==6.0.4` pins) alongside
   complete, replayable `OracleReceipt` wrappers (`format_exact_rational` and
   `format_exact_int` hex serialization above $8{,}192$ bits across rationals,
   continued-fraction partial quotients, Wronskian row GCDs, shift-pattern
   bases, and window resolutions) for certified rational $\pi$ / $r\pi + s$
   intervals, exact rational period integration (capped by `max_denom_power`),
   Wronskian rank/determinants, Padé approximants (supporting consistent
   underdetermined Toeplitz systems), $p$-adic valuations, modulus-bounded
   minimality-checked multiplicative orders, continued fractions, and two-phase
   finite-domain shift-pattern feasibility cross-checked across
   `max_python_domain` (with nonblocking `stdin`/`stdout`/`stderr` streaming and
   process-group-isolated subprocess wrappers enforcing remaining deadlines
   through final exit; optional local `gp`/`z3` binary adapters remain
   mock-tested and explicitly qualified until verified on a host with live
   `gp`/`z3` installed).
5. **Multiplier 2 (`tools/evo_search/evaluator.py`, `loop.py`, `__main__.py`):**
   Bounded offline MAP-Elites evolutionary search wired to the non-scalarized
   finite-scale eligibility + `Gate 1` fitness vector
   (`lexicographic_key_within_bucket`) with sampled-scale symbolic period
   pinning (`sampled_scales_symbolic_pi_integral` retaining explicit all-scale
   $A_n \neq 0$, $\log 2$-cancellation, convergence, and dispersion obligations),
   sentinel-scale certified error contraction, preserved `evaluation_context`,
   `sampled_pairs`, and completed `Gate 1` / sentinel evidence across early and
   terminal rejections, cooperative post-stage in-process deadline checks prior
   to mathematical rejections (including duplicate-approximant checks) vs.
   pre-ingestion bounded process-group timeouts, `(A_n, B_n, receipt)` and
   affine-target (`TARGET_R`, `TARGET_S`) parity in `.pyc`-bypassing isolated
   script evaluation, and a canonicalized explicit-seed-validated
   shared-parameter-box random-proposal comparator. Verified via a deterministic
   offline Scout `(S1)` pilot (`seed = 20261225`, `4` generations $\times$ `6`
   offspring across scales `1, 2, 3` + sentinel `5`, `28` evaluations, `16`
   unique eligible constructions, `5` finite-scale eligibility rejections, `0`
   infrastructure failures, `3` populated diversity cells vs. `21` unique
   eligible, `3` cells, best `Delta_odd = 1.93077` on matched-count random
   proposals; routine adoption remains deferred pending held-out comparison
   against simpler enumeration under `FINITE_EVIDENCE_CAVEAT`).
6. **Multiplier 6 ([proof-workflow.md](proof-workflow.md#reverse-mathematics-and-hypothesis-weakening-scratch-probes-in-lean)):**
   Single-conjunct `/tmp` Lean hypothesis-weakening scratch-probe protocol
   requiring explicit old-versus-weakened proposition comparison, downstream
   instantiation for non-vacuity, and immediate `Gate 0` applicability checks
   against `cantor_typical_existence` (`3 + K_w`) and `thue_morse_avoiding`.

Full verification commands, Scout `(S1)` pilot table, OpenAI `ai-usage`
readings, and independent read-only ChatGPT Astra acceptance review findings and
dispositions are recorded in
[2026-12-25-research-multipliers-implementation.md](codex-reports/2026-12-25-research-multipliers-implementation.md).
