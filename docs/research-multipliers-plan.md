# Research effectiveness multipliers implementation plan

**Status:** Proposed plan (2026-12-25) — not yet implemented. This document
specifies a staged, reversible implementation plan for six research
effectiveness multipliers designed to strengthen discovery and falsification
within M4 without adding external Lean dependencies or weakening verification
gates. No mathematical progress on `V`, `Hπ`, M4, or
`PiHexadecimalDisjunctivity` is claimed here, and all theorem contracts and
[independent acceptance review](gemini-review.md) requirements remain unchanged.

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

| Phase | Multiplier | Target layer | Status | Primary payoff |
| --- | --- | --- | --- | --- |
| Phase 1 | [1. Executable `Gate 0` / `Gate 1` Falsification Harness](#3-multiplier-1-executable-gate-0--gate-1-falsification-harness) | `Gate 0`–`Gate 1` | Ready to pilot | Shrinks hypothesis-to-refutation inner loop from ~30 min to seconds |
| Phase 1 | [3. Queryable "Negative Knowledge" Obstruction Index](#5-multiplier-3-queryable-negative-knowledge-obstruction-index) | Cross-session memory & clean-room scouts | Ready to pilot | Prevents rediscovering dead ends without loading ~730 KB of prose |
| Phase 1 | [4. $\pi$-Blind "Operation-First" Retrieval Protocol](#6-multiplier-4-pi-blind-operation-first-retrieval-protocol) | Discovery & scouts | Ready to pilot | Breaks Bailey–Crandall / $\pi$-folklore prior lock-in |
| Phase 2 | [5A. Dedicated CAS / Exact-Arithmetic & SMT Oracles](#7-multiplier-5a-dedicated-cas--exact-arithmetic--smt-oracles) | `Gate 1` | Ready to pilot | Eliminates manual algebra drift in asymptotic & $p$-adic probes |
| Phase 2 | [2. Evolutionary / Program-Search Loop over Constructions](#4-multiplier-2-evolutionary--program-search-loop-over-constructions) | `Gate 1` (esp. Scout S1) | Ready to pilot | Optimizes multi-parameter slack $\Delta = \mathrm{Gain} - \mathrm{Loss}$ |
| Phase 2 | [6. Reverse-Mathematics / Hypothesis-Weakening Probes in Lean](#9-multiplier-6-reverse-mathematics--hypothesis-weakening-probes-in-lean) | `Gate 2`–`Gate 3` | Ready to pilot | Isolates minimal sufficient hypotheses `H'` and tests against `3 + K_w` |
| Deferred | [5B. Third Frontier Model Family](#8-multiplier-5b-third-frontier-model-family-to-be-implemented-later) | Strategy reviews & clean-room scouts | **To be implemented later** | Further decorrelates model priors once a suitable model is chosen |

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

- **Success criterion:** Eliminates manual algebra/precision errors in `Gate 1`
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
find the **weakest sufficient hypothesis `H'`** that still discharges `V` or
`H(Real.pi)`—and immediately test whether Cantor typicality (`3 + K_w`)
already satisfies `H'`.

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
