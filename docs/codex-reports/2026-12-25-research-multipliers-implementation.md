# Phase 1 & Phase 2 Research Multipliers Implementation and Acceptance Review Report

- **Date:** 2026-12-25
- **Branch & baseline:** `meta/process` from baseline commit `62ba510d01fc399ee253ba83493daa510c4e8f2a`
- **Plan executed:** [research-multipliers-plan.md](../research-multipliers-plan.md) — Phase 1 (`Multipliers 1, 3, 4`) and Phase 2 (`Multipliers 5A, 2, 6`); **Multiplier 5B** left deferred (**To be implemented later**)
- **Mathematical status & parallel-worktree boundary:** Tooling and workflow implementation only. **No mathematical progress on `V`, `Hπ`, M4, or `PiHexadecimalDisjunctivity` is claimed (`V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain open).** No Lean source file (`PiDisjunctivity/*.lean`, `Test.lean`), Lean/Mathlib pin (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`), CI workflow (`.github/workflows/lean_action_ci.yml`), or active `m4/bbp-5adic` tracking document (`docs/research-log.md`, `docs/m4-handoff.md`, `docs/proof-plan.md`, `docs/proof-blueprint.md`) was modified.

---

## 1. Deliverables Summary

| Multiplier | Implemented files / sections | Key design properties & post-review guardrails |
| --- | --- | --- |
| **1. Executable `Gate 0` / `Gate 1` Falsification Harness** | `tools/gate_harness/__init__.py`, `tools/gate_harness/models.py`, `tools/gate_harness/cli.py`, `tools/gate_harness/__main__.py`, `tests/test_gate_harness.py` | 15-entry exact-arithmetic gallery (`Q5`, leaving a separate $\tau_{\mathrm{TM}}$ companion entry for a later gallery extension, `I17`) tagged by `target_reference`, `target_domain_counterexample`, `frame_specific_countermodel`, and `cross_domain_analogue` with symmetric `math_domain` separation (`archimedean_real` vs. `positive_characteristic_laurent`, `D23`), target-relative counterexample classification across non-target same-domain models (`D25`), and strict target/basis-scope compatibility (`positive_characteristic_laurent` required under `carlitz` scope, `D26`, plus full 14-model `archimedean_real` screening under representation-free real scopes `root`, `mahler`, and `multiradix`, `I19`, `Q12`). Uses four-valued statuses (`established_true`, `established_false`, `open_conjectured`, `inapplicable`) across a complete 17-key `STANDARD_GALLERY_PROPERTIES` schema (raising `KeyError` on unclassified keys, with `omits_hex_word = open_conjectured` on $\pi$ and `universal_hex_visitation = inapplicable` on `carlitz_fq_laurent`, `D16`) with De Morgan-exact `prop_and` / `prop_or` / `prop_not` combinators (`I6`, `D14`), archimedean irrational-domain scoping for `optimal_mu_le_7_11` (Zeilberger–Zudilin 2020 $\mu(\pi) \le 7.103206 < 7.11$, `Q8`) and `mu_equals_2` (both `inapplicable` on rationals and `carlitz_fq_laurent`, `Q6`, `D18`), independently validated `target_conclusion_status` and target coefficient-height applicability ($H_{\mathrm{pf}}(A) = 4$ on `actual_pi_bbp`, `D16`), executable `conclusion_params` contracts exposing `single_anchor_geometry` (`N_r = (5**(2*r) - 1) // 8`, `k_r = N_r // 2`, `L_r = max(2, N_r // 5)`, `H = 16`, inclusive circular point distance $\le 1/16$, `I12`, `D22`), enforcing the asymptotic circular-distance Turán floor $1/15$ (`D19`), all 18 exact finite-anchor witnesses reconciled across all six Wall-C models (`D19`, `Q10`, `I21`, `Q11`), asymptotic lower-limit certificates such as $1/3$ on `wall_F` across both quantifiers (`D29`), reduced partial-fraction height $H_{\mathrm{pf}}$ (`2 * 16^100` on `twist_RB`, `4 * 3^320 - 2` on `twist_pow3`), and eventual/cofinal-subsequence/finite collapse certificates (`D3`), strictly increasing positive multi-scale `Gate 1` checks with `None` / `n/a` single-scale comparison reporting (`I25`), `dont_inherit=True` `.pyc`-bypassing byte compilation (`D17`, `Q7`), shared `(A_n, B_n)` / `(A_n, B_n, receipt)` extraction (`D8`, `D17`), and `Gate 1` $5$-adic shadow profiles across all six Wall-C models through anchor $r = 3$ ($N_3 = 1953$, `D10`, `I21`). |
| **3. Queryable Negative-Knowledge Obstruction Index** | `docs/obstructions-index.json`, `tools/query_obstructions.py`, `tools/check_docs.py`, `tests/test_obstructions_index.py` | 20 validated backfilled entries from M4 Cycles 1–6 and barrier notes (`10` non-BBP across `root`, `multiradix`, `pade`, `mahler`, `carlitz`; `10` `bbp`; subset-tested for routine future additions, `I14`), using 7 single-line string keys (`id`, `basis`, `mechanism`, `killed_by`, `missing_invariant`, `source`, `reopening_trigger`) with mandatory `#anchor` targets. Supports `--exclude-basis bbp` (`31 < 40` lines, $\pi$-aware non-BBP mode) and `--pi-blind` (`31 < 40` lines, constant-blind `theta` / `base b = 2^k` mode) using one shared BBP-frame pattern (catching standalone `4C`, `R_B`/`R_{B}`, `A_*`/`A_{*}`, and `R_B = 4C + lambda * (A - C)`) plus case-sensitive camelCase/acronym-prefixed `Pi`/`Hex` (`CASPiOrbit`, `CASHexOrbit`) and `16 ^ n` / `16**n` detection validated on both raw unescaped fields and final serialized output (`D6`, `I15`, `I20`, `I22`, supplementing manual semantic review), with upward-rounded Zeilberger–Zudilin $\mu(\pi) \le 7.103206 < 7.11$ (`Q8`), explicit Shmerkin–Wu second-set dimension hypothesis $\dim_H(B) > 1 - \dim_H(K_w)$ (`D21`), construction-specific $\beta = T^{-1} + \alpha^2$ vs. binary Tribonacci attributions (`Q9`, `D28`), resolution-adjusted and zero-density-qualified sparse-zero lower bounds (`D7`, `I11`), and binary-base qualifications (`I7`). |
| **4. $\pi$-Blind Operation-First Retrieval Protocol** | [proof-workflow.md](../proof-workflow.md#operation-first-retrieval-and-two-step-re-grounding) | Constant-blind, operation-first query template qualified for general $b = 2^k$ including $b = 2$ (`I7`), paired with `query_obstructions.py --pi-blind` + manual semantic review initially and `--exclude-basis bbp` + `tools/gate_harness` during mandatory two-step re-grounding. |
| **5A. Dedicated CAS / Exact-Arithmetic & SMT Oracles** | `pyproject.toml`, `uv.lock`, `tools/gate_harness/oracles.py`, [process-tools.md](../process-tools.md) | Locked pure-Python universal wheels `sympy==1.14.0` and `mpmath==1.3.0` (BSD-3-Clause) in `uv.lock` while preserving existing `markdown-it-py==4.3.0` and `pyyaml==6.0.4` pins; replayable `OracleReceipt` wrappers (`format_exact_rational`, non-coercing `format_exact_int`, and recursive `sanitize_large_ints` hex serialization above $8{,}192$ bits across all public receipt/archive dicts and error messages, `D10`, `D31`), explicit `cleared_determinant` alongside rational Wronskian `determinant` (`D33`), explicit `fallback_used=True` routing notes when oversize CF inputs bypass Pari/GP (`I23`), nonblocking raw-byte/UTF-8 `selectors` streaming across `stdin`, `stdout`, and `stderr` with cleanup-protected initialization (`I27`), `os.killpg` process-group termination, and absolute `deadline_monotonic` enforcement through final process exit (`D5`, `D17`, `D30`), `max_denom_power`-capped period integration, modulus-bounded minimality-checked multiplicative orders, consistent singular Padé solving, and two-phase `(check-sat)` / `(get-value)` SMT queries cross-checked across `max_python_domain` (`D12`, `Q3`; live `gp`/`z3` binaries absent locally and qualified as optional mock-tested adapters). |
| **2. Bounded Evolutionary Construction Search** | `tools/evo_search/__init__.py`, `tools/evo_search/evaluator.py`, `tools/evo_search/loop.py`, `tools/evo_search/__main__.py`, `tests/test_evo_search.py` | Seeded offline MAP-Elites loop bucketed by `(basis_family, denominator_bucket)` over Scout `(S1)` `dalzell_power4` and `even_jacobi` period integrals with upfront `SearchConfig` and isolated-evaluator parameter validation (`I16`, `I24`, `D31`) and $O(1)$-memory coefficient mutation (`D24`), wired to `FitnessVector` (`finite_scale_eligible`, `sampled_scales_symbolic_pi_integral` with `format_exact_rational`/`sanitize_large_ints`-safe receipts and rejection messages, cleared-determinant GCD documentation, and explicit all-scale $A_n \neq 0$, $\log 2$-cancellation, convergence, and dispersion obligations documenting finite-sentinel limits, `D4`, `D10`, `D33`, `I9`, `I18`), three-valued contraction certification (`certified_true`, `certified_false`, `inconclusive` with iterative precision doubling) and adaptive preperiod shift scanning separating `inconclusive_numerical` outcomes from `gate0_rejected` mathematical failures (`D20`), cooperative post-stage in-process deadline checks vs. `stdin`-framed JSON-config + raw-byte-transported `dont_inherit=True` (PEP 263 and annotation-semantics-identical, `D17`) bounded process-group execution recomputing remaining allowance post-framing with structured launch-`OSError` (`E2BIG`/resource/exec) accounting checked through final parent JSON deserialization (`D5`, `D27`, `D30`, `I26`), preserved `evaluation_context`, `sampled_pairs`, completed `gate1_summary`, `sentinel_contraction_verified`, and `effective_rlimits` across rejections (`D8`), shared `(A_n, B_n)` / `(A_n, B_n, receipt)` + affine-target (`TARGET_R`, `TARGET_S`) parity (`D15`, `D17`, `Q7`), and canonicalized explicit-seed-validated shared-box random proposals (`D13`, `I13`). |
| **6. Reverse-Mathematics / Lean Hypothesis-Weakening Probes** | [proof-workflow.md](../proof-workflow.md#reverse-mathematics-and-hypothesis-weakening-scratch-probes-in-lean) | Disposable `/tmp/pi-weaken-<slug>.lean` single-conjunct weakening protocol requiring explicit comparison of `H` vs. `H'`, concrete downstream instantiation for non-vacuity (`#print axioms` checks axiom hygiene only), and concrete `--script /tmp/pi-weaken-<slug>-probe.py` applicability checks (`I28`) against `cantor_typical_existence` (`3 + K_w`) and `thue_morse_avoiding`. |

---

## 2. Deterministic Offline Scout `(S1)` Pilot Receipt (Multiplier 2)

Command executed offline and replayed twice in `tests/test_evo_search.py` (`test_q2_d8_exact_4x6_pilot_double_replay_and_receipt_reconstruction`):

```sh
uv run --locked --offline python -m tools.evo_search --seed 20261225 --generations 4 --offspring 6
```

- **Effective configuration:** `seed = 20261225`, `generations = 4`, `offspring_per_generation = 6`, `top_k_per_cell = 2`, `scales = [1, 2, 3]` + sentinel holdout scale `5`, `eta = 1/64`, `word_depth = 1` (`H = 16`), `max_poly_degree = 128`, `max_denom_power = 128`, `max_weight_terms = 4`, `max_abs_coeff = 6`, `per_candidate_timeout_sec = 4.0`.
- **Outcome totals (shared parameter box):** `28` candidates evaluated, `16` unique eligible constructions (counting distinct sampled rational approximant signatures `((p_n, q_n), ...)` across `scales = [1, 2, 3]`, `I1`), `5` certified finite-scale eligibility rejections (`gallery_screen_status = "not_evaluated_by_numeric_evaluator"`: `seed_dalzell_cancelling_trap` with $A_1 = 0$; `gen1_cand2` and `gen3_cand4` with $C_{\log 2} = 16$; `gen1_cand5` and `gen2_cand4` with $C_{\log 2} = -96$ — each retaining its `candidate_spec`, `evaluation_context`, `sampled_pairs`, and `period_integral_receipts` for replay, `D8`, `I9`), `0` inconclusive numerical checks (`D20`), `0` infrastructure failures (`timeout`/`resource_limit`/`execution_error`), `3` MAP-Elites cells populated.
- **Matched-count random-proposal comparator (`28` evaluations over the identical raw parameter box followed by primitive `canonicalize_weight_coeffs`, seed `20261225 ^ 0x5A5A5A`, `D13`):** `21` unique eligible sampled signatures, `7` certified finite-scale eligibility rejections, `0` inconclusive numerical checks, `0` infrastructure failures, `3` diversity cells populated, best `Delta_odd = 1.93077` (vs. `0.471718` on the 28-evaluation seeded MAP-Elites run). Canonicalizing uniformly sampled raw integer coefficient tuples induces the primitive-polynomial pushforward distribution rather than uniform sampling over canonicalized classes.

| Cell (`family::denom`) | Candidate | Sentinel `n = 5` Contraction | Net Odd-Denom `Delta_odd` | Empirical Window Slack `Delta` | Max Occupied `16`-Cells | Scale `n = 3` `(L, ord_16, near_coll)` |
| --- | --- | --- | --- | --- | --- | --- |
| `dalzell_power4::high_dyadic` | `gen4_cand2` | `True` | `-3.209552` | `12.476649` | `9/16` | `(14, 796950, 9)` |
| `dalzell_power4::high_dyadic` | `gen3_cand5` | `True` | `-4.372703` | `9.704061` | `7/16` | `(11, 159390, 7)` |
| `dalzell_power4::low_dyadic` | `seed_dalzell_baseline` | `True` | `-0.078074` | `6.931472` | `6/16` | `(6, 990, 1)` |
| `dalzell_power4::low_dyadic` | `gen2_cand5` | `True` | `-0.125969` | `5.545177` | `5/16` | `(6, 990, 1)` |
| `even_jacobi::odd_denom` | `gen3_cand0` | `True` | `0.471718` | `9.704061` | `7/16` | `(9, 13950, 4)` |
| `even_jacobi::odd_denom` | `seed_even_jacobi_m_n_plus_1` | `True` | `-0.422331` | `6.931472` | `6/16` | `(6, 3570, 1)` |

**Scope & investment interpretation (`I1`, `I18`, `D4`, `D13`, `D20`):** All finite-scale numbers above are pre-Lean `Gate 1` diagnostics only (`FINITE_EVIDENCE_CAVEAT`); sampled symbolic integration establishes $A_n \neq 0$ and $C_{\log 2} = 0$ only at the evaluated scales `1, 2, 3, 5`, and a single sentinel contraction step does not prove convergence to $\theta$ (for example, $(A_n, B_n) = (n, 3n + 1) \to 3$ passes finite contraction across `3 -> 5 -> 7` at `eta = 1/16`, `I18`), leaving all-scale $A_n \neq 0$, target convergence, and asymptotic window slack unproved. At `28` evaluations over this compact box, random proposals outperform the seeded mutation walk on both distinct eligible sampled signatures (`21` vs. `16`) and best finite-scale `Delta_odd` (`1.93077` vs. `0.471718`); routine adoption of Multiplier 2 remains deferred pending a held-out unseen-scale comparison against simpler enumeration or random sampling during Scout `(S1)`.

---

## 3. Offline Validation & Supervisor Usage Checkpoints

- `uv sync --locked` (exit `0`)
- `uv run --locked --offline python -m unittest discover -s tests -v` (`62` offline unit tests, exit `0`)
- `uv run --locked --offline python tools/check_docs.py` (`Documentation OK: 127 tracked Markdown files`, including `docs/obstructions-index.json` validation, exit `0`)
- `uv run --locked --offline python tools/query_obstructions.py --validate` (`20 validated entries`, exit `0`), `--exclude-basis bbp` (`31` lines, exit `0`), and `--pi-blind` (`31` lines, exit `0`)
- `uv run --locked --offline python -m tools.gate_harness --probe gate1-padic-profile --scales 1,2,3` (all 6 Wall-C models `actual_pi_bbp`, `null_4C`, `wall_F`, `tele_star`, `twist_RB`, and `twist_pow3` evaluated across anchors `1, 2, 3`, confirming all 18 stored `finite_anchor_near_collision_ratios` entries and `v_5 = -3, -43, -982` under default `int_max_str_digits = 4300`, exit `0`)
- `git diff --check`, `git diff --cached --check`, and zero-diff verification on `.github/workflows/lean_action_ci.yml`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `Test.lean`, `PiDisjunctivity/`, `docs/research-log.md`, `docs/m4-handoff.md`, `docs/proof-plan.md`, and `docs/proof-blueprint.md` (all exit `0`).

### OpenAI `ai-usage` meter readings (`afdb1338-33ae-4d64-b876-e4d7ed91ce1a`, `prolite`)

- **Pre-work baseline (`2026-12-26T04:12:19.614002Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:12:19.000000Z`) `remaining_percent = 100%` (`used_percent = 0%`), `credit_balance = 31793.4978140000` (`0` paid credit spend).
- **Pre-Pass-1 checkpoint (`2026-12-26T04:33:51.074857Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 100%` (`used_percent = 0%`), `credit_balance = 31793.4978140000` unchanged.
- **Post-Pass-1 checkpoint (`2026-12-26T04:40:20.429580Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 100%` (`used_percent = 0%`), `credit_balance = 31793.4978140000` unchanged (`0` paid credit spend).
- **Pre-Pass-2 checkpoint (`2026-12-26T05:11:59.564431Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 99%` (`used_percent = 1%`), `credit_balance = 31793.4978140000` unchanged.
- **Post-Pass-2 checkpoint (`2026-12-26T05:17:26.252346Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 99%` (`used_percent = 1%`), `credit_balance = 31793.4978140000` unchanged (`0` paid credit spend).
- **Pre-Pass-3 checkpoint (`2026-12-26T05:57:06.108063Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 97%` (`used_percent = 3%`), `credit_balance = 31793.4978140000` unchanged.
- **Post-Pass-3 checkpoint (`2026-12-26T06:03:09.939507Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 97%` (`used_percent = 3%`), `credit_balance = 31793.4978140000` unchanged (`0` paid credit spend).
- **Pre-Pass-4 checkpoint (`2026-12-26T06:22:27.441492Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 97%` (`used_percent = 3%`), `credit_balance = 31793.4978140000` unchanged.
- **Post-Pass-4 checkpoint (`2026-12-26T06:27:40.552898Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 97%` (`used_percent = 3%`), `credit_balance = 31793.4978140000` unchanged (`0` paid credit spend).
- **Pre-Pass-5 checkpoint (`2026-12-26T06:44:51.278162Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 96%` (`used_percent = 4%`), `credit_balance = 31793.4978140000` unchanged.
- **Post-Pass-5 checkpoint (`2026-12-26T06:51:05.296178Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 96%` (`used_percent = 4%`), `credit_balance = 31793.4978140000` unchanged (`0` paid credit spend).
- **Pre-Pass-6 checkpoint (`2026-12-26T07:13:17.181250Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 96%` (`used_percent = 4%`), `credit_balance = 31793.4978140000` unchanged.
- **Post-Pass-6 checkpoint (`2026-12-26T07:18:28.794505Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 95%` (`used_percent = 5%`), `credit_balance = 31793.4978140000` unchanged (`0` paid credit spend).
- **Pre-Pass-7 checkpoint (`2026-12-26T07:28:41.538832Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 95%` (`used_percent = 5%`), `credit_balance = 31793.4978140000` unchanged.
- **Post-Pass-7 checkpoint (`2026-12-26T07:34:14.724847Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 95%` (`used_percent = 5%`), `credit_balance = 31793.4978140000` unchanged (`0` paid credit spend).
- **Pre-Pass-8 checkpoint (`2026-12-26T07:51:41.406381Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 95%` (`used_percent = 5%`), `credit_balance = 31793.4978140000` unchanged.
- **Post-Pass-8 checkpoint (`2026-12-26T07:58:16.874989Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 95%` (`used_percent = 5%`), `credit_balance = 31793.4978140000` unchanged (`0` paid credit spend).
- **Pre-Pass-9 checkpoint (`2026-12-26T08:18:12.804773Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 95%` (`used_percent = 5%`), `credit_balance = 31793.4978140000` unchanged.
- **Post-Pass-9 checkpoint (`2026-12-26T08:23:14.670917Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 95%` (`used_percent = 5%`), `credit_balance = 31793.4978140000` unchanged (`0` paid credit spend).
- **Pre-Pass-10 checkpoint (`2026-12-26T08:29:02.689003Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 95%` (`used_percent = 5%`), `credit_balance = 31793.4978140000` unchanged.
- **Post-Pass-10 checkpoint (`2026-12-26T08:34:29.202057Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 94%` (`used_percent = 6%`), `credit_balance = 31793.4978140000` unchanged (`0` paid credit spend).
- **Pre-Pass-11 checkpoint (`2026-12-26T08:38:31.630827Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 94%` (`used_percent = 6%`), `credit_balance = 31793.4978140000` unchanged.
- **Post-Pass-11 checkpoint (`2026-12-26T08:43:42.015839Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 94%` (`used_percent = 6%`), `credit_balance = 31793.4978140000` unchanged (`0` paid credit spend).
- **Pre-Pass-12 checkpoint (`2026-12-26T08:49:05.818892Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 94%` (`used_percent = 6%`), `credit_balance = 31793.4978140000` unchanged.
- **Post-Pass-12 checkpoint (`2026-12-26T08:54:37.103987Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 94%` (`used_percent = 6%`), `credit_balance = 31793.4978140000` unchanged (`0` paid credit spend).
- **Pre-Pass-13 checkpoint (`2026-12-26T09:05:46.583379Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 94%` (`used_percent = 6%`), `credit_balance = 31793.4978140000` unchanged.
- **Post-Pass-13 checkpoint (`2026-12-26T09:13:02.582804Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 93%` (`used_percent = 7%`), `credit_balance = 31793.4978140000` unchanged (`0` paid credit spend).
- **Pre-Pass-14 checkpoint (`2026-12-26T09:17:06.537008Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 93%` (`used_percent = 7%`), `credit_balance = 31793.4978140000` unchanged.
- **Post-Pass-14 final checkpoint (`2026-12-26T09:21:37.843073Z`):** `stale = false`, `primary_window` (`604800`s, `reset_at = 2027-01-02T04:13:57.000000Z`) `remaining_percent = 93%` (`used_percent = 7%` cumulative weekly allowance across all 14 review passes from the `100%` baseline), `credit_balance = 31793.4978140000` unchanged (`0` paid credit spend).

---

## 4. Independent Read-Only ChatGPT Astra Acceptance Review

### 4.1 Pass 1 — Initial Review (`session id: 01a2b0a3-5061-7930-9e4a-819c3f29bb49`)

- **Reviewer model & invocation:** Fresh, uninvolved `gpt-6.3-astra` via `codex exec -m gpt-6.3-astra --disable code_mode_host --web-search disabled --no-subagents --no-read-memories --ephemeral -s read-only` (`3m7s`, `103,258` tokens, exit `0`).
- **Reviewed scope & hashes:** 22 staged files against baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a` (`/tmp/pi-multipliers-phase12-review-pass1/diff.patch`, `256,612` bytes, SHA-256 `9dfe126c9cdde46d07a9d21539058b12d7e521b7680432e99bb66181c04de659`; inline packet `/tmp/pi-multipliers-phase12-review-pass1/review_packet.md`, `314,821` bytes, SHA-256 `ec76069daf1772c55644c30eba30838848f97a65b288a79dfd9a2ae0a3ab2cc8`).
- **Guides supplied in full:** `AGENTS.md` (`aa0b5e94a46bb193dafac12c70c874858fc5f503f86425015a85158bb501c4bc`), `docs/gemini-review.md` (`aa856abbedc38d74427347cc2a78702632ddb287e3bd7a725c8b7919b4894b22`), and `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` (`01bfcae91c73174f7a6b7c88aac7df8174e4283db5b7d8ae580fcd6963b7c251`).

#### Verbatim Pass 1 Reviewer Response

~~~~~text
## 1. Brief verdict

**Changes required before acceptance.**

The patch establishes a substantial pre-Lean discovery framework, including reusable exact-arithmetic routines, a structured obstruction index, and a reproducible search design. The most consequential problem is that the harness can issue authoritative-looking falsification and survival verdicts from unsupported mathematical premises. Those verdicts feed directly into the proposed research workflow.

The supplied pilot establishes useful finite-scale operational evidence. It does not establish improved research effectiveness or mathematical progress toward universal hexadecimal visitation.

**Reviewed scope** — `meta/process`, supplied baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a`, all 22 supplied staged-file diffs, identified by SHA-256 `9dfe126c9cdde46d07a9d21539058b12d7e521b7680432e99bb66181c04de659`. Independent checkout verification was unavailable, as detailed below.

## 2. Defects

All findings below concern the current task. Confidence in the identified code behavior is high unless otherwise indicated. Proposed repairs are untested.

### D1 — High · Unproved target properties are encoded as established facts

**Location** — `tools/gate_harness/models.py`, `build_model_gallery`, approximately lines 365–445 and the `twist_RB` entry. `cli.py:47–55`.

Both π reference models assert the following properties.

- `normal_non_pow2_bases = True`
- `square_normal_base16 = True`
- `non_2_automatic = True`

The supplied evidence does not establish these claims. The built-in Diophantine probe consumes the first two and reports that its predicate holds on the target.

Consequently, a receipt can assert an unproved premise about π even when the underlying generic Cantor obstruction is valid.

**Repair** — Separate established facts, hypothetical assumptions, unknown properties and inapplicable properties. Permit a generic implication to be refuted independently of whether its premises are established for π. Add a regression test requiring an explicitly unresolved target status for the current Diophantine probe.

### D2 — High · The executable Cantor sample contradicts its own mathematical metadata

**Location** — `models.py:145–164`, `cantor_typical_sample` in `build_model_gallery`.

The digit generator uses

\[
d_k=D[(k^2+7k+3)\bmod |D|].
\]

This sequence is periodic with period dividing \(|D|\). Its infinite limit is rational. With the default 14-element alphabet, the index is always odd, so it does not even exercise all allowed digits.

The gallery describes the same model as transcendental, Diophantine-optimal and normal in independent bases.

A custom predicate combining metadata and executable approximants therefore evaluates an inconsistent object. This directly compromises the proposed Multiplier 6 screen.

**Repair** — Separate the theorem-backed existential Cantor model from the deterministic finite digit fixture. Give the fixture only properties actually justified by its construction. Require a mathematical applicability argument before treating a finite fixture as a counterexample to a quantified claim.

### D3 — High · Gate 0 rejects claims outside the countermodel’s demonstrated scope

**Location** — `models.py`, `evaluate_gate0_predicate`, approximately lines 697–773. `docs/proof-workflow.md:458–470`.

The evaluator checks whether a predicate holds on an in-scope model. It never checks whether that model violates the candidate’s intended conclusion.

For example, the predicate `represents_affine_pi` holds on the target and on `twist_RB`. The latter triggers automatic frame rejection even though its sum is \(16^{-100}\pi\). Its eventual hexadecimal visitation is equivalent to that of π. Its demonstrated collapse concerns a bounded single-anchor window.

A basis tag alone cannot distinguish that finite obstruction from a cofinal visitation claim.

**Repair** — Require explicit conclusion and applicability information, including anchor ranges, quantifiers and any height restrictions. Reserve rejection for an established premise/conclusion contradiction. Return a scrutiny or unresolved result otherwise.

The existing cross-domain warning branch correctly avoids automatic rejection and should be retained.

### D4 — High · Evolutionary Gate 0 can admit its designated collapsing impostor

**Location** — `tools/evo_search/evaluator.py:309–383`, `tests/test_evo_search.py:37–80`.

The purported convergence screen only inspects the first and last finite horizons. Consider the existing impostor

\[
(A_n,B_n)=(n,3n+1)
\]

at scales `(5,6,7)`. Every approximant is distinct, every consecutive determinant is \(-1\), and the final approximant is \(22/7\). Its error is smaller than \(1/64\), giving a nonempty certified window. The evaluator therefore accepts it despite its limit being 3.

Moreover, distinct reduced approximants with nonzero \(A_n\) already imply nonzero consecutive determinants. That fitness component cannot discriminate among survivors.

The evaluator also never invokes the gallery’s `evaluate_gate0_predicate`. Its `gate0_survival` represents a separate collection of numerical and algebraic filters.

**Repair** — Distinguish finite eligibility from demonstrated convergence and gallery survival. Retain an explicit convergence obligation. Add the shifted-scale impostor regression and identify which fitness coordinates independently affect selection.

### D5 — High · Advertised resource bounds do not cover the complete evaluation

**Location** — `evaluator.py:268–592`, `loop.py:32–59`, `oracles.py`, `multiplicative_order`.

- Callable evaluation checks elapsed time only between operations. A stalled callable or expensive order computation cannot be interrupted by those checks.
- The isolated worker computes pairs only. Gate 1 subsequently executes in the parent with a fresh timeout allowance.
- CPU and data-limit installation failures are silently ignored. `RLIMIT_DATA` does not establish a general process-memory bound.
- Captured subprocess output has no size bound. The direct `gate_harness --script` path also executes inside the caller.
- Timeouts and infrastructure failures are counted as Gate 0 rejections.

These behaviors undermine the bounded-search contract and can distort research conclusions.

**Repair** — Bound the complete evaluation under one deadline, including oracle work and output collection. Report effective resource-limit support explicitly. Separate timeout, resource exhaustion, execution error and mathematical rejection. Document the trusted-script boundary.

### D6 — High · The clean-room workflow leaks the very framing it instructs scouts to omit

**Location** — `tools/query_obstructions.py:37–42, 171–230, 306–337`, `docs/proof-workflow.md:231–300`, `docs/obstructions-index.json:6–95`.

The recommended compact output explicitly contains `pi`, `base-16`, hexadecimal terminology, π-specific period identities and specialized target questions. Pasting it into the initial operation-first request defeats constant blindness.

The BBP regex also misses identifiers such as `actual_pi_bbp`, `altered_seed_bbp` and `myBBPRecurrence`. Its trailing word boundary can miss `4C(n)` followed by punctuation or whitespace. The JSON metadata itself contains `clean_room_no_bbp`.

The tests reuse the production regex, so they reproduce its blind spots.

**Repair** — Define separate BBP-excluded and genuinely constant-blind projections. Use the latter for initial retrieval, with independent negative fixtures covering embedded identifiers, mathematical notation, source metadata and serialized output. Alternatively, reserve the existing index for re-grounding.

### D7 — High · Several obstruction records overstate or misstate their evidence

**Location** — `docs/obstructions-index.json`, especially lines 33–41, 51–59, 69–86 and 96–104. `models.py`, altered-seed gallery entry.

| Record | Issue |
|---|---|
| `OBS-BBP-ALTERED-SEED` | The asserted interval cannot include the initial seed. For \(\xi_{\rm TM}(2,3)\le 3.2\), the fractional part of \((\xi-\pi)/16\) lies near zero or one. The executable generator starts at \(y_1\). |
| `OBS-MAHLER-THUE-MORSE-AUTOMATIC` | The stated interval below \(1/16\) cannot contain \(\xi_{\rm TM}(2,3)\), whose integer part is 3 and whose fractional part exceeds \(2/16\). Separate the two constants’ bounds. |
| `OBS-PADE-WRONSKIAN-PROJECTIVE-COLLAPSE` | The exhibited pair has gcd 1. It refutes dispersion but does not itself refute coprimality. Scaling both components by 2 supplies the missing example with determinant \(-4\). |
| `OBS-ROOT-SPARSE-ZERO-COLLISION-STRENGTH` | \(\Theta(L^{3/2})\) remains subquadratic. It rules out the stated stronger near-linear estimates for sufficiently small \(\epsilon\), without ruling out subquadratic bounds generally. |
| `OBS-ROOT-BLACKBOX-CONJECTURES` | Generic Cantor points do not constitute counterexamples to implications involving π-specific global conjectures. The evidence identifies a missing transfer argument. |

**Repair** — Correct the quantifiers and classifications against the cited sources. Distinguish proved counterexamples, finite diagnostics, structural barriers and missing implications. These distinctions matter because the index governs which routes future scouts retire.

### D8 — Medium · Oracle receipts omit inputs required for reproducibility

**Location** — `oracles.py`, `exact_wronskian_and_rank`, `rational_period_integral_pi`, `pade_rational_approximant`. `evaluator.py:390–416`. `docs/proof-workflow.md:469–476`.

The determinant receipt retains matrix shape without matrix entries. The integral receipt retains degree and denominator power without numerator coefficients. The Padé receipt omits the input series. Evolutionary evaluation removes the per-scale oracle receipts and discards the integration receipts.

The recorded information is insufficient to replay several calculations under the workflow’s own audit requirements.

**Repair** — Retain canonical exact inputs, backend information and results, or provide a durable content-addressed reference to those inputs. Include replay coverage for all three operations and an archived candidate.

### D9 — Medium · Exact-oracle edge cases produce incorrect claims or failures

**Location** — `oracles.py`, `certified_affine_pi_interval`, `multiplicative_order`, `pade_rational_approximant`.

- A singular Padé system does not imply nonexistence. For coefficients `[1,0,0]` and degrees `[1/1]`, \(P=Q=1\) is a valid normalized solution.
- A GP response of `4` for base 16 modulo 255 passes the modular-power check, although the order is 2. An empty successful GP response can also raise uncaught `IndexError`.
- Converting an arbitrary rational multiplier to floating point before taking its logarithm can underflow or overflow, for example \(r=16^{-300}\).

**Repair** — Distinguish inconsistent and underdetermined normalized systems, validate optional-backend responses or explicitly qualify their trust, handle malformed responses, and determine enclosure precision using integer arithmetic.

### D10 — Medium · Requested and evaluated parameters can differ silently

**Location** — `cli.py:275–281`, `models.py`, `evaluate_approximant_window` and `evaluate_approximant_family_gate1`, `evaluator.py:194–230`.

The 5-adic CLI silently changes `--scales 3` to anchors `(1,2)`. The window scan can stop at 128 while reporting an apparently resolved horizon. Arbitrary adjacent supplied scales are called consecutive Wronskians. An accepted even-Jacobi specification with both \(b\) parameters zero silently evaluates \(b_n=1\).

The power-of-three gallery fixture also uses \(E=20\), which fails its stated simultaneous congruence prerequisite already modulo \(2^8\), since \(3^{20}\equiv145\pmod{256}\).

**Repair** — Reject unsupported inputs or report explicit substitutions and truncation. Distinguish adjacent sampled determinants from consecutive-family determinants. Use a congruence-valid twist for the claimed demonstration or label it as a separate fixture.

## 3. Nonblocking improvements

**I1 — Pilot the search against enumeration.** `tools/evo_search/loop.py:240–330` and implementation report §2. Compare MAP-Elites with fixed-grid or seeded random sampling under the same evaluation budget. Measure distinct surviving constructions, held-out-scale performance, elapsed time and review effort. This is a later effectiveness decision, with modest experimental cost.

**I2 — Clarify archive selection.** `evaluator.py:108–124`, `loop.py:72–100`. The archive uses lexicographic ranking within cells. The name `pareto_key_within_bucket` suggests a different selection rule. Document the priority ordering, including the absence of the order/window ratio from ranking. A rename is sufficient unless actual Pareto retention is desired.

**I3 — Minimize unrelated lockfile churn.** `uv.lock`. The patch also upgrades `markdown-it-py` and PyYAML. Preserve their previous locked versions if compatible, or record the reason for upgrading them. This reduces unrelated documentation-parser and CI dependency risk.

**I4 — Strengthen the weakening protocol.** `docs/proof-workflow.md:491–535`. Require an explicit comparison of old and weakened propositions, retained hypotheses, and a downstream application. `#print axioms` cannot determine vacuity. Record the demonstrated sufficiency boundary without implying global minimality.

**I5 — Harden index validation.** `tools/query_obstructions.py:76–127`. Stop field-specific validation after incompatible types, reject additional line separators, and clarify whether source anchors are mandatory. The current validator can raise `TypeError` on malformed entries and accepts anchorless sources. Small negative fixtures would cover these cases.

## 4. Open questions or missing evidence

**Q1 — Exact checkout identity.** The execution host rejected both read-only inspection attempts with `code-mode host is disabled`. The supervisor should confirm the supplied baseline, staged byte count, hash, guide revisions and protected-file exclusions still match the acceptance target. This limits independent scope verification.

**Q2 — Corrected pilot evidence.** Implementation report §2 and `tests/test_evo_search.py:145–185`. The deterministic unit test uses two generations and four offspring, whereas the reported pilot uses four and six. After D4–D5 are addressed, replay the stated pilot twice and compare canonical archives excluding timing. Retain rejection reasons and full effective configuration. The current pilot’s interpretation depends on those corrections.

**Q3 — Optional backend behavior.** `tests/test_gate_harness.py:93–128, 170–212`. Mock executables establish adapter plumbing. Actual GP and Z3 compatibility remains unverified in the supplied evidence. When available locally, compare representative results with the fallback, including malformed output, timeout and unsatisfiable cases. This need not block a clearly qualified fallback-only claim.

## 5. Tooling investment summary and coverage

### Investment decisions

Expected benefits and costs below are qualitative. Comparative productivity gains have not been measured.

| Priority | Multiplier | Decision | Expected benefit and cost |
|---|---|---|---|
| 1 | 3 — Obstruction index | **Revise, then adopt** · D6–D7, I5 | High recurring retrieval value over manual document searching. Modest maintenance requires accurate classifications. |
| 2 | 1 — Falsification harness | **Revise before adoption** · D1–D3, D10 | Reusable countermodels could materially shorten screening. Incorrect automated rejection is the largest current research risk. |
| 3 | 5A — Arithmetic oracles | **Adopt corrected core, qualify optional adapters** · D8–D9, Q3 | Exact reusable calculations offer credible advantages over disposable scripts. Additional dependencies and backend testing carry recurring costs. |
| 4 | 4 — Operation-first retrieval | **Pilot after correction** · D6 | Low implementation cost. Compare with an abstract prompt containing no index material. |
| 5 | 6 — Lean weakening | **Pilot after harness correction** · D2–D3, I4 | Low setup cost and a plausible way to expose unnecessarily strong premises. Requires explicit statement review. |
| 6 | 2 — Evolutionary search | **Defer routine adoption** · D4–D5, I1–I2, Q2 | Highest engineering complexity. The current evidence does not distinguish its value from bounded enumeration. |

Multiplier 5B remains properly deferred.

### Mathematical and engineering coverage

The following components appear sound by static inspection.

- The BBP remainder bound is conservative, and negative affine multipliers reverse interval endpoints correctly.
- The rational integral decomposition, including the \(J_r\) recurrence, odd-power logarithmic term and \(A\pi-B+C\log2\) sign convention, is consistent.
- The integer circular-distance comparison correctly implements the inclusive near-collision threshold. Dyadic preperiod removal and strict error-margin checks are coherent.
- The pilot’s finite-scale caveat appropriately preserves the open asymptotic obligations.
- The supplied patch contains no changes to the protected Lean sources, pins, CI workflow or active sibling-worktree records.

None of these finite calculations supplies the missing universal argument that every hexadecimal word occurs in π. No progress on `V`, `Hπ`, M4 or `PiHexadecimalDisjunctivity` is established.

### Verification record

I read and applied all three guides in full as supplied.

| Guide | Supplied SHA-256 prefix |
|---|---|
| `AGENTS.md` | `aa0b5e94a46b` |
| `docs/gemini-review.md` | `aa856abbedc3` |
| `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` | `01bfcae91c73` |

**Independent reviewer checks** included static inspection of the complete supplied diff, formula reconstruction, control-flow analysis, mathematical counterexamples, test-coverage review and comparison with simpler workflows.

**Caller receipts** included successful locked synchronization, offline unit tests, documentation validation, 20-entry schema validation, 31-line compact output and Git checks. I did not independently execute these checks.

No files were edited, Git state mutated, builds or probes executed, network services contacted, packages installed or agents launched.

**Acceptance disposition — blocked.** D1–D7 are the highest-priority corrections. The remaining confirmed defects also require disposition and focused re-review of substantive repairs before acceptance.
~~~~~

#### Caller Dispositions on Pass 1 Findings (`D1–D10`, `I1–I5`, `Q1–Q3`)

- **D1, D2, D9, I2, I3, I4, I5, Q2:** Implemented after Pass 1 and confirmed resolved in Pass 2 (`D1`: four-valued property statuses on $\pi$; `D2`: existential `cantor_typical_existence` separated from rational `cantor_periodic_fixture`; `D9`: consistent singular Padé, GP order minimality, empty stdout, and `bit_length` affine scaling; `I2`: `lexicographic_key_within_bucket`; `I3`: minimal `uv.lock` diff; `I4`: explicit `H` vs. `H'` comparison and non-vacuity instantiation; `I5`: non-string/line-separator/mandatory-anchor validation; `Q2`: 2x deterministic `4x6` pilot replay).
- **D3, D4, D5, D6, D7, D8, D10, I1, Q1, Q3:** Addressed iteratively across Pass 2 (§4.2)–Pass 7 (§4.7) below.

---

### 4.2 Pass 2 — Recheck Review (`session id: 01a2b0c4-6321-7c01-a6e5-f418efcd3dfd`)

- **Reviewer model & invocation:** Fresh, uninvolved `gpt-6.3-astra` via `codex exec -m gpt-6.3-astra --disable code_mode_host --web-search disabled --no-subagents --no-read-memories --ephemeral -s read-only` (`4m4s`, `121,137` tokens, exit `0`).
- **Reviewed scope & hashes:** 22 staged files against baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a` (`/tmp/pi-multipliers-phase12-review-pass2/diff.patch`, `331,281` bytes, SHA-256 `9d1c9dab7a606e80ec1e13cc1a33f4b341015f686b5f844dbf0be4eceaca8df6`; inline packet `/tmp/pi-multipliers-phase12-review-pass2/review_packet.md`, `392,508` bytes, SHA-256 `ae57fd21cc1b6f377bf160e33ba069bd582b86e3353b311b082fc150583286`).

#### Verbatim Pass 2 Reviewer Response

~~~~~text
# 1. Brief verdict

**Changes required before acceptance.**

The patch substantially improves the first-pass implementation. The exact-arithmetic core, distinction between existential and executable Cantor models, separate constant-blind projection, and deterministic search replay are worthwhile additions.

The most consequential remaining problem is **incorrect automated falsification**. Several gallery conclusions are mathematically false as encoded, and the scope mechanism still permits misleading verdicts. The bounded-search implementation also retains consequential resource-accounting gaps.

The pilot establishes finite-scale operational evidence only. It establishes no mathematical progress on `V`, `Hπ`, M4, or `PiHexadecimalDisjunctivity`.

**Reviewed scope** — All 22 supplied staged-file diffs on `meta/process`, supplied baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a`, supplied patch SHA-256 `9d1c9dab7a606e80ec1e13cc1a33f4b341015f686b5f844dbf0be4eceaca8df6`, 331,281 bytes. Independent checkout verification was unavailable.

# 2. Defects

All defects concern the current implementation. Confidence in the identified behavior is high unless qualified. Proposed repairs and regression checks are untested.

## Resolved

| ID | Assessment |
|---|---|
| **D1** | The originally challenged π properties now have explicit open statuses. The built-in Diophantine probe preserves the unresolved target premise. Other gallery assertions require separate attention under Q4. |
| **D2** | `models.py`, Cantor constructors and gallery. The existential model has no executable approximants. The periodic fixture is correctly identified as rational and cycles through the permitted alphabet. |
| **D9** | `oracles.py`, Padé, order and affine enclosure routines. The consistent singular Padé example is handled correctly, the GP order undergoes minimality checking, empty output falls back, and affine precision uses conservative integer bit-length arithmetic. |

## Remaining

### D3 — High · Incorrect conclusion metadata still causes false rejection

**Location** — `tools/gate_harness/models.py`, `_all_false_conclusions`, `build_model_gallery`, `evaluate_gate0_predicate`, approximately lines 427–965.

Two concrete counterexamples to the gallery metadata are decisive.

- `wall_F` has rational sum \(32/21\). Its hexadecimal fractional orbit cycles through \(11/21,8/21,2/21\). Every point lies in both \((1/16,15/16)\) and \((1/18,17/18)\). Both interior-visitation conclusions are marked established false.
- For `rational_sparse_block`, the member \(3+1/(16^m-1)\) has a periodic shift
  \[
  \frac{16^{m-1}}{16^m-1}>\frac1{16}.
  \]
  This point is also below \(15/16\), and recurs indefinitely. Both interior-visitation conclusions are again marked established false if interpreted for the displayed family members. The limiting number 3 is a different object.

A predicate selecting either model can therefore produce an invalid automatic rejection.

The new single-anchor conclusion also lacks executable parameters for anchor range, height restriction, dispersion threshold and quantifier. `applicability_notes` describes these restrictions but the evaluator never consumes them. An unknown `candidate_basis_scope` silently excludes every non-root frame.

**Repair** — Replace blanket false maps with individually justified statuses. Separate family-member and limiting-object claims. Validate basis scopes, and require a sufficiently specified conclusion contract before automatic frame rejection. Add positive interior-visitation regressions for both examples and a restricted-height/range regression for the twists.

The cross-domain warning branch and the cofinal `twist_RB` correction should be retained.

### D4 — High · Finite integral identities still receive excessive target-pinning credit

**Location** — `tools/evo_search/evaluator.py`, module documentation, `_verify_monotone_certified_contraction`, `evaluate_callable_candidate`, `evaluate_period_candidate`.

The designated `(5,6,7)` impostor regression is repaired. The new sentinel remains a finite test. The module documentation overstates what it excludes, and `symbolic_pi_integral_verified` suppresses the explicit analytic target-pinning obligation after checking only sampled scales.

A concrete example inside the supported grammar is `even_jacobi` with

\[
a_n=b_n=2n,\qquad m_n=2,\qquad P(t)=37+35t.
\]

Writing \(E(t)=t^{2n}(1-t)^{2n}P(t)\), the implemented integral recurrence gives

\[
A_n=\frac{E'(-1)+E(-1)/2}{4}
    =\frac{4^n}{2}(18-3n).
\]

Thus \(A_1,A_2,A_3,A_5=30,96,288,1536\), while **\(A_6=0\)**. The positive integrals contract by at least a factor of 16 per unit scale, and the sampled coefficients increase. The candidate satisfies the sampled contraction condition despite losing its π coefficient at the next scale.

This example challenges an all-scale nonvanishing claim. A single exceptional scale would still permit an eventual theorem with an appropriate cutoff.

The serialized `gate0_survival` alias also continues to equate numerical eligibility with gallery survival, although the evolutionary evaluator never invokes the gallery.

**Repair** — Mark symbolic identities as verified at the sampled scales. Retain eventual nonvanishing, log-term cancellation, convergence and dispersion as explicit obligations wherever unproved. Separate gallery status from numerical eligibility and add the example above as a regression.

### D5 — High · Output and elapsed-time bounds remain incomplete

**Location** — `evaluator.py`, `evaluate_period_candidate`, `evaluate_script_candidate_isolated`; `oracles.py`, `_run_bounded_subprocess`, `_is_minimal_multiplicative_order`, `multiplicative_order`.

- Both subprocess implementations call `communicate()` before checking output length. The claimed hard output cap is a post-collection size check. A printing worker can exhaust parent memory.
- Timeout cleanup kills only the immediate child and then calls `communicate()` without a deadline. A descendant retaining an inherited pipe can delay completion indefinitely.
- Every negative worker return code is classified as timeout, including unrelated signals.
- Period evaluation grants at least another 0.05 seconds after expansion, even when its original allowance is exhausted. Its successful `elapsed_sec` excludes expansion and integration.
- The in-process evolutionary path remains cooperative. A modulus bit cap does not establish a wall-clock bound for SymPy factorization. GP-supplied candidate orders also reach `factorint` without first being bounded by the modulus.
- Denominator power is uncapped independently of polynomial degree. `rational_period_integral_pi` allocates arrays proportional to that power.

The separate infrastructure counters and reported limit-installation flags are meaningful improvements.

**Repair** — Enforce bounded streaming capture and bounded process-tree cleanup, preserve one absolute evaluation deadline, include all stages in elapsed time, constrain denominator power and returned order, and distinguish resource termination from unrelated crashes. Either isolate expensive built-in evaluations or explicitly narrow their advertised time guarantee.

Caller tests should include excessive output, retained descendant pipes, signal termination and an exhausted expansion budget.

### D6 — Medium · Clean-room guards remain incomplete

**Location** — `tools/query_obstructions.py:47–59, 210–242, 322–410, 465–503`; `tests/test_obstructions_index.py`.

The supplied default projections appear free of the originally identified literal leaks. The new regexes correctly catch embedded `bbp` identifiers and `4C(n),`.

However, the two production guards differ. `R_{N,k}` is forbidden in the BBP guard and omitted from the constant-blind guard. Neither reliably recognizes variants such as `4 C(n)`, `twist_RB` or `twist_pow3`. The constant guard also permits concatenated identifiers such as `PiOrbit`.

Projection validation checks projected prose but does not apply the complete constant-blind guard to the retained ID and basis. The independent negative fixture combines two offending strings in one field, so it cannot establish that each is detected individually.

**Repair** — Share a common frame-token guard, validate every serialized field in each projection, and add individually failing fixtures for the examples above. Retain manual review for semantic leakage, which lexical guards cannot establish.

### D7 — Medium · Some obstruction summaries still overstate their scope

**Location** — `docs/obstructions-index.json`, sparse-zero and Cycle 3 entries; `tools/query_obstructions.py`, `PI_BLIND_PROJECTIONS`.

The five specifically requested corrections have largely landed. The altered-seed indexing, separate Thue–Morse intervals, scaled Wronskian example, near-linear exponent restriction and black-box classification are materially improved.

Three residual problems remain.

- The overwritten zero block supplies a collision **lower bound** of order \(L^{3/2}\). It does not by itself bound the total collision count above by that order.
- The Cycle 3 dipole entry cites 105 coprime prefixes while framing the challenged premise as cofinal. A finite count cannot discharge that quantifier. The record needs the separate cofinal argument or a narrower classification.
- The constant-blind Carlitz projection asserts binary complexity \(p(m)=2m-1\) without a range qualification. At \(m=1\), a nonconstant binary sequence has complexity 2.

**Repair** — State the collision lower bound, distinguish finite observations from the cofinal construction, and qualify or remove the unsupported exact complexity formula.

### D8 — Medium · Replayability remains incomplete outside successful elites

**Location** — `evaluator.py`, `_failed_evaluation`, `_verify_monotone_certified_contraction`; `loop.py`, `MapElitesArchive.insert`; `gate_harness/cli.py`, custom-script handling.

Matrix, integral and Padé input receipts are repaired, and successful period elites preserve substantially better evidence.

Remaining omissions include:

- Failed evaluations discard completed integral receipts. Archive rejection records also discard the candidate specification.
- Sentinel contraction discards its interval receipts and comparison bounds.
- Custom CLI reports omit the candidate script path and content identity. The oracle wrapper's own `script_path` identifies a different file.
- The standard Dalzell gallery adapter slices away its integral receipt.

These omissions prevent independent replay of several reported decisions from their retained records alone.

**Repair** — Retain candidate specifications, relevant completed receipts, sentinel comparison evidence and custom-script provenance. Add replay coverage for a rejection and a custom probe, alongside the existing elite replay.

### D10 — High · Advertised anchor 3 fails under the default Python integer conversion limit

**Location** — `models.py`, `evaluate_padic_shadow_profile`; `oracles.py`, `padic_valuation`.

The previous silent scale substitution, truncation reporting, adjacent determinant naming, Jacobi parameter substitution and \(E=320\) congruence are repaired.

The newly advertised third anchor has \(N=1953,\ k=976\). For the telescoping control,

\[
S_N=16^{N+1}-\frac1{8N+9}.
\]

Consequently its accelerated shadow is

\[
R_{N,k}=16^{N+1}-
\frac{(-1)^k128^k k!}
{15^k\prod_{m=N-k}^{N}(8m+9)}.
\]

All denominator factors are odd. After reduction, its denominator \(D\) satisfies

\[
D\ge
\frac{15^{976}7825^{977}}{976!}
>120^{976}.
\]

The shadow exceeds \(16^{1953}\). Its reduced numerator therefore has more than 4,300 decimal digits. `padic_valuation` constructs its receipt using `str(q)`, which exceeds the standard Python decimal integer conversion limit under default settings.

The existing tests exercise anchors 1 and 2 and reject anchor 5. They never exercise the advertised anchor 3.

**Repair** — Use a reversible bounded representation for large rational receipt components, such as explicit hexadecimal numerator and denominator strings, or restrict supported anchors until the conversion problem is addressed. Require an anchor-3 regression under the default interpreter configuration.

## New

### D11 — Medium · The named μ=2 probe tests a different hypothesis

**Location** — `tools/gate_harness/cli.py:63–83, 272–286`.

`gate0-diophantine-mu2` checks `optimal_mu_le_7_11`, not `mu_equals_2`. Its open π status currently comes from the additional normality premises. A caller can mistake the receipt for an evaluation of the advertised exponent equality.

**Repair** — Use the equality property or rename the probe and its documentation to identify the weaker bound. Test a model on which the bound is established and equality is unresolved.

### D12 — Medium · SMT verification coverage differs from the documented threshold

**Location** — `oracles.py`, `check_shift_pattern_feasibility`, approximately lines 747–887.

The documentation associates unverified external `unsat` with exceeding `max_python_domain`. The implementation actually stops cross-checking above `min(4096, max_python_domain)`.

With the default configuration, modulus 4097, shift 0 and forbidden interval `[0,0]`, residue 1 is a witness. A mock returning successful `unsat` nevertheless produces `feasible=False` and `avoiding_count=0`. The `verification` label identifies the missing cross-check, but the ordinary result fields remain authoritative-looking.

**Repair** — Align the documented and implemented thresholds. Preserve external-only `unsat` as unresolved unless the caller explicitly accepts that trust level. Add a regression immediately above 4096.

### D13 — Medium · The random comparator is neither uniform nor drawn from the same effective domain

**Location** — `tools/evo_search/loop.py:225–350`; implementation report §2.

The random Dalzell sampler selects from `(1,1,2)` for the denominator offset. Polynomial normalization produces additional sampling bias. Random even-Jacobi candidates can have `b_offset=1`, whereas the default seeds and evolutionary mutations preserve `b_offset=0`.

Further, coefficient extension draws from ±1 through ±3 independently of `max_abs_coeff`, and the initial population can exceed user-selected weight bounds.

The reported equal evaluation counts remain useful. The interpretation as uniform sampling over an identical bounded domain is inaccurate.

**Repair** — Enforce one shared parameter domain and configuration limits, or document the actual proposal distributions and their differences. Repeat the comparison if making comparative effectiveness claims.

# 3. Nonblocking improvements

## Resolved

| ID | Assessment |
|---|---|
| **I2** | The archive key is accurately named and its lexicographic priorities are documented. |
| **I3** | The supplied lockfile changes preserve the existing Markdown and YAML package versions. |
| **I4** | The weakening procedure now explicitly compares propositions, retained hypotheses and downstream applications, and correctly distinguishes axiom hygiene from non-vacuity. |
| **I5** | The validator now short-circuits incompatible field types, rejects additional line separators and requires source anchors. |

## Remaining

**I1 — Comparative effectiveness study.** The matched-count random baseline is a useful partial implementation, subject to D13. The sentinel is used for selection and consequently cannot serve as an independent held-out evaluation. The deferred study should reserve additional unseen scales and compare elapsed time, surviving constructions and review effort against simple enumeration or sampling. Later Scout S1 scope.

## New

**I6 — Make four-valued predicates easier to compose correctly.** `models.py`, `CountermodelSpec.prop`. All four status strings are truthy in Python. A custom predicate written using ordinary `and` or `or` can accidentally discard a false or open conjunct. Provide small status-aware conjunction and disjunction helpers with examples. Low implementation cost and recurring screening benefit.

**I7 — Qualify the generic-base retrieval template.** `docs/proof-workflow.md:231–305`. At fixed base \(b=2\), omitting one digit leaves no uncountable single-digit Cantor construction, and using only two digits is vacuous. Specify sufficiently long forbidden blocks when requiring dimension arbitrarily close to one, and distinguish the binary case. This preserves the operation-first design without overgeneralizing the hexadecimal examples.

**I8 — Separate expected benefits from measured outcomes.** `docs/research-multipliers-plan.md`, phase table. Claims such as reducing a 30-minute loop to seconds and eliminating algebra drift remain anticipated benefits. Label them as estimates pending comparative evidence. The same qualification applies to claims of minimal sufficient hypotheses.

# 4. Open questions or missing evidence

## Resolved

**Q2 — Exact pilot replay.** `tests/test_evo_search.py`, `test_q2_d8_exact_4x6_pilot_double_replay_and_receipt_reconstruction`, now runs the specified configuration twice and compares canonical reports excluding elapsed time. Section 2 supplies the effective configuration and rejection reasons. This resolves the original configuration mismatch. The revised pilot will need fresh receipts after substantive evaluator changes.

## Remaining

**Q1 — Independent checkout identity.** The execution host returned `code-mode host is disabled` for my read-only inspection request. I reviewed the complete inline packet and did not retry through another interface. The supervisor should retain confirmation that the final staged hash, byte count, baseline, guide revisions and protected-file exclusions match the reviewed revision.

**Q3 — Live optional adapters.** The qualification of GP and Z3 as mock-tested adapters is appropriate. Live compatibility remains unverified. In particular, the SMT query unconditionally requests a model value after `check-sat`, including when the result is `unsat`. A live backend may emit an error and nonzero exit, causing fallback or resource failure. Compare actual `sat`, `unsat`, malformed output and timeout behavior when the binaries are available. This need not block a properly qualified fallback-only claim.

## New

**Q4 — Mathematical provenance of remaining established gallery properties.** `models.py`, `thue_morse_avoiding`, `altered_seed_bbp`, `decaying_dipole_D`, `carlitz_fq_laurent`.

The supplied patch does not establish several affirmative or negative classifications, particularly:

- `mahler_s_number = established_false` for the Thue–Morse real.
- Exclusion of a nonzero rational-affine relationship with π for the explicit Thue–Morse and dipole constants.
- Transcendence of the particular decaying dipole sum.
- The scope of the Carlitz irrationality-exponent bound across the advertised values of \(q\).

The underlying sources may establish some of these. The supplied descriptions alone do not settle them.

**Smallest investigation** — Supply the precise supporting theorem or argument for each property, including its domain and quantifiers. Otherwise mark it open or inapplicable. This is acceptance-blocking where the property can drive automatic real-domain rejection.

**Q5 — Gallery count contract.** The neutral request specifies 14 entries. The implementation contains 15 following the Cantor split, in agreement with the revised report and documentation. The split is justified. Record the revised count explicitly as the intended acceptance contract and assert the exact set of model IDs in a test.

# 5. Tooling investment summary and coverage

## Investment decisions

| Priority | Multiplier | Decision | Evidence and expected cost |
|---|---|---|---|
| 1 | 3 — Obstruction index | **Revise, then adopt** | D6–D7, I5. Strong recurring retrieval value over manual historical searching. Maintaining duplicate projections adds editorial cost. |
| 2 | 1 — Falsification harness | **Revise before adoption** | D3, D10–D11, Q4. Highest credible screening benefit, provided automatic rejections are trustworthy. |
| 3 | 5A — Exact oracles | **Retain corrected core, qualify adapters** | D5, D8–D10, D12, Q3. Reusable exact rational calculations offer a credible advantage over disposable scripts. |
| 4 | 4 — Operation-first retrieval | **Pilot after correction** | D6–D7, I7. Low-cost comparison against a purely abstract prompt without index context. |
| 5 | 6 — Lean weakening | **Pilot after harness correction** | D3, I4. Low setup cost and a useful method for testing the sufficiency boundary of conditional bridges. |
| 6 | 2 — Evolutionary search | **Defer routine adoption** | D4–D5, D13, I1. Highest implementation and maintenance costs. The present pilot gives no evidence of superiority over simpler sampling. |

Multiplier 5B remains appropriately deferred.

The most useful immediate intervention is **D3**, particularly a table-driven regression for every established interior-visitation status. A failure there directly changes which mathematical routes the workflow automatically retires.

## Mathematical coverage

Static reconstruction supports the following components.

- The rational BBP remainder bound and affine interval endpoint reversal.
- The period-integral recurrence, odd-power logarithmic contribution and \(A\pi-B+C\log 2\) sign convention.
- The normalized Padé coefficient equations and consistent singular-system handling.
- The circular near-collision comparison and dyadic preperiod calculation.
- The corrected \(3^{320}\equiv1\pmod{256\cdot25}\) fixture.
- The distinction between existential Cantor points and rational periodic fixtures.
- The qualified finite-evidence interpretation of the pilot.

The unresolved mathematical obligation remains universal hexadecimal visitation for π. Neither certified finite contraction nor positive empirical window slack supplies the missing all-scales argument.

## Verification record

I read and applied all three supplied guides in full.

| Guide | Supplied SHA-256 prefix |
|---|---|
| `AGENTS.md` | `aa0b5e94a46b` |
| `docs/gemini-review.md` | `aa856abbedc3` |
| `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` | `01bfcae91c73` |

**Independent reviewer checks** included static inspection of all supplied changed files, prior findings and dispositions, formula reconstruction, counterexamples, subprocess control flow, regex boundaries, test coverage, dependency changes and documentation claims.

**Caller receipts** included successful locked synchronization, offline tests, documentation checks, index validation, compact output counts and Git exclusion checks. I did not independently execute those checks.

The supplied diff contains no changes to the protected Lean files, pins, CI workflow or active sibling-worktree records. I made no file edits or Git mutations, ran no builds or probes, contacted no services, installed no packages and launched no agents.

**Acceptance disposition — blocked.** The first-pass repairs represent substantial progress, but D3–D6 and D10 remain consequential acceptance failures. The remaining confirmed defects and Q4 also require disposition, followed by focused independent review of substantive repairs.
~~~~~

#### Caller Dispositions on Pass 2 Findings (`D3–D8`, `D10–D13`, `I1`, `I6–I8`, `Q1`, `Q3–Q5`)

- **D4, D11, D12, I6, I8, Q4, Q5:** Implemented after Pass 2 and confirmed resolved in Pass 3 (`D4`: removed `gate0_survival`, renamed to `sampled_scales_symbolic_pi_integral` with explicit all-scale obligations and $P(t) = 37 + 35t \implies A_6 = 0$ regression; `D11`: `gate0-diophantine-mu2` consumes `mu_equals_2`; `D12`: SMT `unsat` cross-checked across full `max_python_domain` including `4097`; `I6`: exported status combinators; `I8`: labeled anticipated payoffs as unmeasured estimates; `Q4`: downgraded unproven Thue–Morse/dipole statuses and scoped Carlitz to $q = 2$; `Q5`: explicit 15-entry gallery contract and exact ID-set test).
- **D3, D5, D6, D7, D8, D10, D13, I1, I7, Q1, Q3:** Further refined across Pass 3 (§4.3)–Pass 7 (§4.7) below.

---

### 4.3 Pass 3 — Recheck Review (`session id: 01a2b0ed-f429-7743-9093-3d44dac9ee8b`)

- **Reviewer model & invocation:** Fresh, uninvolved `gpt-6.3-astra` via `codex exec -m gpt-6.3-astra --disable code_mode_host --web-search disabled --no-subagents --no-read-memories --ephemeral -s read-only` (`4m25s`, `145,895` tokens, exit `0`).
- **Reviewed scope & hashes:** 22 staged files against baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a` (`/tmp/pi-multipliers-phase12-review-pass3/diff.patch`, `433,926` bytes, SHA-256 `4fd21a57b7928beb7a67970bc1ca9638036e8203c61a0a3ee01f0bd5c0bb7876`; inline packet `/tmp/pi-multipliers-phase12-review-pass3/review_packet.md`, `498,914` bytes, SHA-256 `0a4bfb94cb4023a7b4930d76747a57156e8a78477db95ebff7b8732a62eb36fb`).

#### Verbatim Pass 3 Reviewer Response

~~~~~text
# 1. Brief verdict

**Changes required before acceptance.**

The revision materially improves the mathematical classification of countermodels, finite-scale search reporting, arithmetic receipts, and clean-room retrieval. The corrected visitation examples and sampled-scale obligations are particularly valuable.

The most consequential remaining risk is **incorrect automatic falsification**. The four-valued predicate logic can turn an inapplicable property into an established premise. The single-anchor height contract also lacks a sufficiently precise mathematical definition. Separately, the subprocess implementation still permits an indefinitely blocking input write.

The pilot supplies useful operational evidence and supports deferring routine evolutionary search. It establishes no mathematical progress on `V`, `Hπ`, M4, or `PiHexadecimalDisjunctivity`.

**Scope reviewed** — All 22 supplied staged-file diffs on `meta/process`, supplied baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a`, supplied patch SHA-256 `4fd21a57b7928beb7a67970bc1ca9638036e8203c61a0a3ee01f0bd5c0bb7876`, 433,926 bytes. Independent checkout verification remains unavailable.

# 2. Defects

All defects below concern the current task. Confidence in the identified code paths is high. Proposed repairs and regression checks are untested.

## Resolved prior defects

| ID | Assessment |
|---|---|
| **D1** | The challenged π properties retain explicit open statuses. The Diophantine probe preserves the unresolved target premise. |
| **D2** | The existential Cantor model and rational periodic fixture remain properly separated. |
| **D4** | The numerical survival alias is removed. Sampled symbolic verification preserves the eventual nonvanishing, cancellation, convergence and dispersion obligations. Both the shifted impostor and \(A_6=0\) regressions are present. |
| **D9** | The singular consistent Padé case, GP order minimality, empty output and extreme affine multiplier cases remain repaired. |
| **D11** | The named exponent-equality probe now consumes `mu_equals_2`. |
| **D12** | External `unsat` is cross-checked throughout the configured Python domain. Above that domain, the default result remains unresolved. |

## Remaining prior defects

### D3 — High · Single-anchor rejection still lacks a defined coefficient-height measure

**Location** — `tools/gate_harness/models.py`, `_validate_single_anchor_params`, `_resolve_conclusion_status`, and the gallery collapse profiles.

The corrected `wall_F` and `rational_sparse_block` visitation classifications are sound. The new multishift distinction and basis validation are also appropriate.

The height restriction still compares the caller’s bound against unexplained constants supplied by each model. These constants need not bound the coefficients of the displayed forcing.

For example, write \(M=16^{100}\). In `twist_RB`, the coefficient multiplying \(1/(8m+7)\) is

\[
\frac{1-M^{-1}}2=\frac{M-1}{2M}.
\]

This is reduced because \(M\) is even. Its ordinary rational height is \(2M\). The profile nevertheless sets `required_coeff_height = M`.

Consequently, a restricted-height contract with `max_coeff_height = M` admits this countermodel under the implementation, although the displayed coefficient violates that bound under the usual rational-height interpretation.

There is an additional quantifier issue. `collapses_cofinally=True` alone does not contradict cofinal dispersion. Both properties could hold on different infinite subsequences. The particular rational controls may satisfy stronger eventual-collapse bounds, but the profile does not express that distinction.

**Repair** — Define the representation and height convention explicitly, derive the profile bounds under that convention, and distinguish finite, cofinal and eventual collapse certificates. Preserve scrutiny when the available certificate does not contradict the requested quantifier. Add boundary regressions at the actual coefficient-height thresholds.

### D5 — High · Subprocess deadlines and outcome accounting remain incomplete

**Location** — `tools/gate_harness/oracles.py`, `run_bounded_subprocess`, approximately lines 130–238. `tools/evo_search/evaluator.py`, callable, period and isolated evaluation paths.

The streaming stdout/stderr cap, process-group cleanup, signal distinction, denominator-power cap and shared period-evaluation deadline are substantial improvements.

Three remaining problems affect the advertised bounds.

- `proc.stdin.write(...)` and `proc.stdin.close()` execute synchronously before the selector loop. A child that does not consume stdin can block the parent indefinitely once the pipe fills. An SMT query containing sufficiently many constraints can reach this path.
- Several cooperative deadline checks occur after mathematical rejection branches. A callable that consumes the entire budget and returns `A_n = 0` is recorded as a mathematical rejection. The same problem occurs when an over-budget integral returns a nonzero logarithmic coefficient or when contraction verification exceeds its budget and fails.
- Successful isolated evaluations return the worker’s `elapsed_sec`. That excludes interpreter startup, imports and candidate-module loading, although the parent has measured the complete subprocess duration.

The explicit qualification of in-process SymPy work as cooperative is appropriate.

**Repair** — Stream stdin with nonblocking selector writes under the same absolute deadline, including closure. Check elapsed time after expensive stages before assigning mathematical outcomes. Preserve parent-observed elapsed time for isolated evaluations. Add regressions for oversized unread stdin and an over-budget callable returning a mathematically invalid pair.

### D6 — Medium · Canonical frame notation still escapes both lexical guards

**Location** — `tools/query_obstructions.py:47–84`, `_SHARED_BBP_FRAME_PATTERN`; `tests/test_obstructions_index.py`.

The previously identified isolated tokens and retained-field validation are repaired. The current curated projections appear free of the originally reported literal leaks.

However, the canonical expression

```text
R_B = 4C + lambda * (A - C)
```

passes both shared frame-token guards. The `r_b` alternative requires an opening parenthesis, while the `4C` alternatives require a preceding minus, a `null` prefix or a following opening parenthesis.

This is precisely the incumbent twist notation that the clean-room guard is intended to exclude. It can enter a future non-BBP entry without failing validation.

**Repair** — Cover standalone mathematical identifiers `R_B` and `4C` with suitable boundaries, including assignment and addition contexts. Test the individual identifiers and the complete expression in both modes. Retain mandatory manual semantic review.

### D7 — Medium · The sparse-zero collision lower bound still needs a resolution qualification

**Location** — `docs/obstructions-index.json`, `OBS-ROOT-SPARSE-ZERO-COLLISION-STRENGTH`; `tools/query_obstructions.py`, corresponding constant-blind projection.

The revised lower-bound classification is an improvement. The Cycle 3 cofinal-desert calculation and the Carlitz \(m=1\) qualification address their prior specific objections.

The sparse-zero entry now asserts that \(d=\lfloor L_r^{3/4}\rfloor\) overwritten zeros force at least \(\binom d2\) near-collisions from that prefix alone. That exact count depends on the resolution.

For example, in base 16 let the zero block be followed by digit 8. The final shift beginning inside the zero block has fractional part at least \(8/16^2=1/32\). An early shift in that block can be arbitrarily close to zero. Those two shifts need not collide at resolution \(H=64\).

More generally, retaining at least \(\lceil\log_b H\rceil\) leading zeros suffices for the \(1/H\) comparison. The guaranteed count from the overwritten block alone is therefore at least

\[
\binom{\max(0,d-\lceil\log_b H\rceil+1)}2.
\]

This still gives the intended \(\Omega(L_r^{3/2})\) obstruction when \(\log_b H=o(d)\).

**Repair** — State the resolution and anchor-growth assumptions, or use the resolution-adjusted count in both summaries. If the source construction includes additional padding, state that padding explicitly. Preserve the distinction between this lower bound and any upper bound on total collisions.

### D8 — Medium · Rejected evaluations can retain contradictory or insufficient evidence

**Location** — `tools/evo_search/evaluator.py`, `_failed_evaluation` and the terminal-window rejection branch; `tools/evo_search/loop.py`, `MapElitesArchive.insert`.

The requested integral, script provenance, sentinel and rejected-specification improvements are present.

A failure occurring **after successful contraction and completed Gate 1 diagnostics** still loses those diagnostics. `_failed_evaluation` unconditionally sets `gate1_summary=None` and `sentinel_contraction_verified=False`.

Consider scales `(1,2)` and sentinel `4`, with successive approximants

\[
0,\quad 3,\quad 22/7.
\]

The certified errors contract by more than a factor of two at both comparisons. The terminal approximant 3 has an empty usable window at the default margin. The evaluator therefore rejects it, records a false sentinel-verification flag, and discards the completed window calculation explaining the rejection.

The archive retains the sentinel bounds but omits the completed Gate 1 evidence and effective isolated-worker limits.

**Repair** — Preserve completed stage results and distinguish failed, passed and unevaluated stages. Retain the effective evaluation parameters and relevant Gate 1 summary on rejection. Add a replay regression for the terminal-window failure above.

### D10 — Medium · Large-integer serialization remains incomplete outside the anchor profile

**Location** — `tools/gate_harness/oracles.py`, `continued_fraction_convergents` and `exact_wronskian_and_rank`.

The advertised anchor-3 rational serialization defect appears repaired. The hexadecimal representation is reversible and the supplied regression exercises the affected shadow.

Other `OracleReceipt` result fields still contain arbitrarily large bare Python integers. For example,

```python
continued_fraction_convergents(
    Fraction(1, 1 << 15000), prefer_gp=False
)
```

produces partial quotients `[0, 1 << 15000]`. The convergents are formatted safely, but `result["quotients"]` retains the oversized integer. Standard JSON serialization can consequently exceed the default 4,300-digit limit.

The row-GCD fields in `exact_wronskian_and_rank` have the same exposure.

**Repair** — Apply reversible large-integer formatting consistently to unbounded integer receipt fields. Add JSON round-trip tests for both examples. The anchor-specific repair should be retained.

### D13 — Medium · Explicit initial populations can bypass the shared comparison domain

**Location** — `tools/evo_search/loop.py`, `run_evolutionary_search`, `mutate_period_candidate`, approximately lines 244–476.

The default seed population, mutation distributions and random sampler now share the documented parameter box. The reported default pilot is materially better qualified.

The exported search API nevertheless accepts `seeds=` without validating the shared domain. For example, the revision’s own `even_jacobi` candidate with coefficients `(37,35)` is accepted as an explicit seed under the default `max_abs_coeff=6`. The random comparator remains restricted to coefficients of absolute value at most 6.

Likewise, a supplied parent can carry exponent parameters outside the documented box through a coefficient-only mutation.

**Repair** — Validate explicit seeds against the shared domain before claiming a matched-domain comparison, or record the expanded domain and draw the comparator from it. Reject an empty explicit seed population when offspring generation requires a parent.

## New defects

### D14 — High · Four-valued disjunction can manufacture an established premise

**Location** — `tools/gate_harness/models.py:105–155`, `prop_and`, `prop_or`, `prop_not`; `tests/test_gate_harness.py`, combinator tests.

The new helpers prevent Python truthy-string mistakes, but their current truth tables introduce a separate logical failure.

Let \(F\) denote `established_false` and \(I\) denote `inapplicable`. The implementation gives

\[
\operatorname{not}(\operatorname{or}(F,I))=T,
\qquad
\operatorname{and}(\operatorname{not}F,\operatorname{not}I)=I.
\]

Thus two ordinarily equivalent formulations of a predicate can receive different rejection decisions.

A concrete gallery instance is the rational periodic Cantor fixture. Its `irrational_limit` is false and its `rational_seed_y0_zero` is inapplicable. The predicate

```python
prop_not(prop_or(
    spec.prop("irrational_limit"),
    spec.prop("rational_seed_y0_zero"),
))
```

returns `established_true`, even though the fixture has no recurrence seed to which the second premise applies. It can therefore trigger a target-domain rejection for a seed-dependent implication.

The current test explicitly expects `prop_or(inapplicable, established_false)` to be false, so passing that test preserves the failure.

**Repair** — Define a sound treatment of inapplicability under logical composition. In particular, a false disjunct should not erase an inapplicable alternative and subsequently permit an established negation. Test both De Morgan formulations across all status pairs and add an end-to-end rejection regression.

### D15 — High · Isolated script evaluation silently changes affine targets

**Location** — `tools/gate_harness/cli.py`, custom `gate1_pair` handling; `tools/evo_search/evaluator.py`, `evaluate_script_candidate_isolated` worker; `docs/proof-workflow.md`, executable harness instructions.

The direct CLI reads `TARGET_R` and `TARGET_S` from a custom script. The recommended isolated evaluator loads the same `gate1_pair` interface but always calls `evaluate_callable_candidate` with its default target π.

A script declaring `TARGET_R = 1`, `TARGET_S = 1` and returning improving approximants to \(\pi+1\) therefore receives valid direct diagnostics against \(\pi+1\), followed by an apparent convergence failure against π in isolated mode.

This is a change in mathematical input caused by switching execution mode.

**Repair** — Forward and record the script’s affine target in isolated mode, or reject unsupported target declarations explicitly. Add an affine-target parity regression comparing the underlying scale diagnostics between the two paths.

# 3. Nonblocking improvements

## Resolved prior improvements

| ID | Assessment |
|---|---|
| **I2** | The lexicographic ranking and coordinate priorities are explicit. |
| **I3** | Existing Markdown and YAML lockfile versions are preserved. |
| **I4** | The weakening protocol compares quantified statements and retained premises, requires downstream application, and distinguishes axiom hygiene from non-vacuity. |
| **I5** | The validator handles incompatible field types, additional line separators and mandatory source anchors. |
| **I6** | Status-aware helpers are exported, documented and exercised. Their logical defect is separately classified under D14. |
| **I8** | The rollout table identifies anticipated payoffs as unmeasured estimates. The sufficiency-boundary wording is appropriately narrower. |

## Remaining prior improvements

**I1 — Comparative effectiveness study.** `docs/codex-reports/2026-12-25-research-multipliers-implementation.md`, §2. The acknowledged deferral is reasonable. The revised default pilot favors random proposals on both reported discriminators. Later Scout S1 evaluation should reserve genuinely unseen scales, count rejected and timed-out evaluations, and compare elapsed time and review effort against enumeration or sampling.

**I7 — Complete the binary-base qualification.** `docs/proof-workflow.md:231–305` and `tools/query_obstructions.py`, `PI_BLIND_PROJECTIONS`. The template now handles the principal binary obstruction. The first constant-blind projection still refers generically to self-similar missing-digit Cantor sets, and the sparse-periodic projection says the examples miss central intervals. At \(b=2\), their maximal orbit point approaches \(1/2\) from above. Use sufficiently long omitted blocks and specify a fixed omitted interval away from the accumulation points. This is a small editorial correction.

## New improvements

**I9 — Clarify numerical rejection terminology.** `tools/evo_search/loop.py`, `format_pilot_markdown`, and archive field names. The default Markdown report still labels finite numerical failures “Gate 0 Rejections,” although the fitness record explicitly says gallery screening was not performed. Display “Finite-scale eligibility rejections” and preserve the gallery status in compact receipts. This reduces misinterpretation at low cost.

**I10 — Separate successful conclusion matches from scope warnings.** `models.py`, `evaluate_gate0_predicate`. Every established premise with a conclusion other than established false currently enters `out_of_conclusion_scope_models`, including models where the conclusion is established true. The multishift regression explicitly expects this treatment of `decaying_dipole_D`. Separate supported matches, unresolved conclusions and genuinely inapplicable models so scrutiny warnings identify actionable uncertainty.

# 4. Open questions or missing evidence

## Resolved prior questions

- **Q2 — Pilot configuration and replay.** The test uses the stated four-generation, six-offspring configuration and compares two reports after stripping elapsed times. The report includes the revised default totals and rejection reasons.
- **Q4 — Challenged gallery provenance.** The previously challenged Thue–Morse, altered-seed and dipole properties have been downgraded appropriately. The Cantor countability argument is sound, and the function-field exponent property now has explicit binary scope.
- **Q5 — Gallery count.** The revised 15-entry contract is explicit and tested against the exact model-ID set. The split is justified.

## Remaining prior questions

**Q1 — Independent checkout identity.** My read-only inspection request returned `code-mode host is disabled`. I did not retry through another interface. The supervisor’s checkout and hash confirmation remains caller evidence. Preserve confirmation that the acceptance revision still matches the supplied baseline, staged size, hash, guide revisions and protected-file exclusions.

**Q3 — Live optional adapters.** The two-phase SMT design corrects the unconditional model request after `unsat`. Live GP and Z3 behavior remains unverified. Additionally, the supplied successful SAT mock prints a witness immediately, leaving the second-query SAT path without direct mock coverage. A strict mock that emits a witness only after receiving `(get-value (x))` would settle that path cheaply. Live compatibility can remain deferred under the existing explicit qualification.

## New questions

**Q6 — Irrationality-exponent convention on rational gallery members.** `models.py`, the periodic Cantor, sparse rational and rational-forcing entries. These mark `optimal_mu_le_7_11` as established false. The interpretation depends on whether the property includes irrationality as a separate requirement, adopts the conventional exponent 1 for rationals, or is defined only for irrational inputs. State the exact predicate definition and align these statuses. This matters for automatic rejection under negated Diophantine predicates.

**Q7 — Custom-script provenance versus executed source.** `cli.py`, `_load_custom_script`, and the isolated worker use the standard import loader while independently hashing source bytes. Timestamp-based bytecode reuse can make a rapid same-size script replacement execute cached code under a new source hash. The smallest check is two same-length script revisions with matching timestamp metadata and distinguishing results. This affects the strength of the script-replay claim.

# 5. Tooling investment summary and coverage

## Investment decisions

Expected benefits remain qualitative. Comparative improvements in proof effectiveness have not been established.

| Priority | Multiplier | Decision | Evidence and cost |
|---|---|---|---|
| 1 | **1 — Countermodel harness** | **Revise before adoption** | D3, D14–D15, Q6. Highest credible recurring screening benefit and greatest risk of incorrectly retiring viable routes. |
| 2 | **3 — Obstruction index** | **Revise, then adopt** | D6–D7, I7. Compact retrieval offers a credible advantage over repeated historical document searches. Duplicate projections require ongoing editorial maintenance. |
| 3 | **5A — Arithmetic oracles** | **Retain corrected core, qualify adapters** | D5, D8, D10, Q3. Exact rational and symbolic calculations justify reusable tooling. Subprocess and serialization contracts require further work. |
| 4 | **4 — Operation-first retrieval** | **Pilot after corrections** | D6–D7, I7. Low setup cost. The proposed comparison against an abstract prompt without index material remains useful. |
| 5 | **6 — Lean weakening** | **Pilot after harness correction** | D3, D14, I4. Low setup cost and plausible benefit for identifying sufficient conditional hypotheses. |
| 6 | **2 — Evolutionary search** | **Defer routine adoption** | D5, D8, D13, I1, I9. Highest maintenance burden. Random proposals currently perform better on the supplied finite-scale comparison. |

Multiplier 5B remains appropriately deferred.

The highest-value immediate correction is **D14**, followed by **D3**. These directly affect which mathematical implications the workflow automatically rejects.

## Mathematical coverage

Static reconstruction supports the following components.

- The rational BBP tail enclosure and negative affine endpoint reversal.
- The period-integral recurrence, logarithmic contribution and \(A\pi-B+C\log 2\) sign convention.
- The normalized Padé equations and consistent singular-system handling.
- The inclusive circular near-collision comparison and dyadic preperiod calculation.
- The corrected \(32/21\) orbit and fixed sparse-rational interior visits.
- The \(3^{320}\equiv1\pmod{256\cdot25}\) congruence.
- The Cycle 3 desert calculation, where the two completed dipole contributions combine to an integer and the remaining denominator is 5.
- The distinction between sampled symbolic identities and eventual analytic obligations.

The unresolved mathematical obligation remains universal hexadecimal visitation for π. Neither finite contraction, positive empirical slack nor a compiling conditional bridge supplies that universal argument.

## Verification record and limitations

I read and applied all three guides in full as supplied.

| Guide | Supplied SHA-256 prefix |
|---|---|
| `AGENTS.md` | `aa0b5e94a46b` |
| `docs/gemini-review.md` | `aa856abbedc3` |
| `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` | `01bfcae91c73` |

**Independent reviewer checks** included static inspection of all supplied changed files, prior findings and dispositions, mathematical reconstruction, predicate truth tables, subprocess control flow, serialization boundaries, comparator domains, test coverage, dependency changes and workflow claims.

**Caller receipts** included successful locked synchronization, offline unit tests, documentation and index validation, compact output counts, anchor-3 diagnostics and Git exclusion checks. I did not independently execute them.

The supplied diff contains no changes to the protected Lean files, toolchain pins, CI workflow or active sibling-worktree records. I could not independently inspect the cited unchanged mathematical sources or the live checkout. I made no file edits or Git mutations, ran no builds or probes, contacted no services, installed no packages and launched no agents.

**Acceptance disposition — blocked.** Six prior defects are resolved, seven retain narrower outstanding issues, and two new high-severity defects affect the falsification and isolated-evaluation contracts. Substantive repairs require focused independent re-review before acceptance.
~~~~~

#### Caller Dispositions on Pass 3 Findings (`D3`, `D5–D8`, `D10`, `D13–D15`, `I1`, `I7`, `I9–I10`, `Q1`, `Q3`, `Q6–Q7`)

- **D3, D6, D7, D13, D14, D15, I7, I9, I10, Q6, Q7 (plus Q3 two-phase SAT mock):** Implemented after Pass 3 and confirmed resolved in Pass 4 (`D3`: verified partial-fraction heights `2 * 16^100` and `4 * 3^320 - 2` + distinct eventual/cofinal-subsequence/finite collapse quantifiers; `D6`: standalone `4C`, `R_B`, `A_*` and `R_B = 4C + lambda * (A - C)` guard; `D7`: resolution-adjusted sparse-zero count; `D13`: explicit `seeds=` box and non-empty validation; `D14`: exact 16-pair De Morgan `prop_or`; `D15`: `TARGET_R`/`TARGET_S` isolated worker forwarding; `I7`: binary-base `b = 2` wording; `I9`: finite-scale eligibility vs. gallery screen label; `I10`: `supporting_conclusion_models` separation; `Q3`: strict two-phase `(get-value)` SAT mock; `Q6`: irrational-real exponent convention on rationals; `Q7`: direct byte-buffer compilation without `__pycache__`).
- **D5, D8, D10, I1, Q1:** Further refined across Pass 4 (§4.4)–Pass 7 (§4.7) below.

---

### 4.4 Pass 4 — Recheck Review (`session id: 01a2b104-a553-73b0-a81e-ab86d74aadc6`)

- **Reviewer model & invocation:** Fresh, uninvolved `gpt-6.3-astra` via `codex exec -m gpt-6.3-astra --disable code_mode_host --web-search disabled --no-subagents --no-read-memories --ephemeral -s read-only` (`4m3s`, `158,065` tokens, exit `0`).
- **Reviewed scope & hashes:** 22 staged files against baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a` (`/tmp/pi-multipliers-phase12-review-pass4/diff.patch`, `488,558` bytes, SHA-256 `9e975e3a83b1730d528237a058ba7b74c5c2c96dd0ed4f9eeefbb1567bb19843`; inline packet `/tmp/pi-multipliers-phase12-review-pass4/review_packet.md`, `551,763` bytes, SHA-256 `6d213397d6007806fc3f36758686994e55f1e4ee92cf5e08c94ea182016da011`).

#### Verbatim Pass 4 Reviewer Response

~~~~~text
# 1. Brief verdict

**Changes required before acceptance.**

The revision resolves substantial portions of the previous three reviews. In particular, the four-valued De Morgan correction, partial-fraction coefficient heights, collapse quantifiers, sampled-scale obligations, nonblocking subprocess input, and corrected sparse-zero collision bound are meaningful improvements.

The most consequential remaining issue is **Gate 0 verdict reliability**. The evaluator can report `PASS` when the requested conclusion is inapplicable to the selected target. Additional gaps affect isolated-script compatibility, rejection replayability, deadline accounting, and large-integer serialization.

The pilot provides useful finite-scale evidence supporting continued deferral of routine evolutionary search. It establishes no mathematical progress on `V`, `Hπ`, M4, or `PiHexadecimalDisjunctivity`.

**Reviewed revision** — All 22 supplied staged-file diffs on `meta/process`, supplied baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a`, patch SHA-256 `9e975e3a83b1730d528237a058ba7b74c5c2c96dd0ed4f9eeefbb1567bb19843`, 488,558 bytes. Independent checkout verification was unavailable.

# 2. Defects

All findings concern the current task. Confidence in the identified code behavior is high. Proposed repairs and regression checks are untested.

## Resolved prior defects

| ID | Assessment |
|---|---|
| D1, D2 | The challenged π properties remain open, and the existential Cantor model remains separate from the rational fixture. |
| D3 | The previous height and quantifier objections are resolved. The displayed partial-fraction decompositions support the revised heights. Cofinal collapse alone no longer refutes cofinal dispersion. A separate target-applicability defect appears under D16. |
| D4 | Sampled integral identities retain explicit eventual obligations. Both mathematical impostor regressions remain present. |
| D6 | The specific previously reported frame tokens, including standalone `4C`, `R_B`, `A_*` and the complete twist expression, are covered. |
| D7 | The resolution-adjusted sparse-zero count and binary sparse-periodic interval are correct under the intended anchor-growth conditions. See I11 and Q8 for narrower qualifications. |
| D9, D11, D12 | The previous singular Padé, multiplicative-order, affine precision, exponent-probe and SMT threshold defects remain repaired. |
| D13 | Explicit seed bounds and empty-population validation address the prior findings. Mutation clamps parent exponents. |
| D14 | The revised truth tables satisfy both De Morgan identities for all 16 pairs. The rational Cantor regression addresses the original false rejection. |
| D15 | The isolated worker forwards affine targets and records their effective values. The ordinary two-component pair interface now agrees with the direct runner on this point. See D17 for a separate interface mismatch. |

## Remaining prior defects

### D5 — Medium · Deadline accounting still admits over-budget outcomes

**Location** — `tools/evo_search/evaluator.py`, `evaluate_callable_candidate` and `evaluate_script_candidate_isolated`. `tools/gate_harness/oracles.py`, `run_bounded_subprocess`.

The oversized unread-stdin repair and the new post-stage deadline checks address the principal Pass 3 failures.

Three narrower inconsistencies remain.

- Duplicate-approximant detection performs division and constructs the set of rational approximants before checking the deadline. Its rejection branch precedes the next deadline check.
- The isolated evaluator reads, hashes and decodes the entire candidate source before starting its parent timer. The advertised end-to-end duration excludes those operations.
- The subprocess wrapper permits `proc.wait(timeout=max(0.01, remaining))` and can accept an exited process after the deadline without a final elapsed-time check. This matters when a child closes its output streams before completing.

The cooperative qualification for in-process SymPy work remains appropriate.

**Repair** — Check the deadline before duplicate rejection, start parent accounting before source ingestion, and enforce the remaining subprocess allowance through the final successful return. Document the distinction between bounded process execution and cooperative parent-side work. Add deterministic clock-controlled regressions for the rejection and final-wait boundaries.

### D8 — Medium · Early rejected candidates still lack complete replay evidence

**Location** — `evaluator.py`, `_failed_evaluation`, zero-coefficient and duplicate-approximant branches. `loop.py`, `MapElitesArchive.insert`.

The terminal-window regression correctly preserves completed Gate 1 diagnostics, successful contraction and effective limits.

However, consider a custom script returning `(1, 3)` at every scale. Evaluations at `(1,2)` with sentinel 4 and `(5,6)` with sentinel 8 both reach the duplicate rejection. Their retained rejection records contain the same candidate specification and reason, without the evaluated scale list, sentinel, observed pairs or comparison evidence.

The isolated script specification records its affine target and source hash, but these alone cannot reconstruct which samples caused the rejection. A callable returning `A_n = 0` similarly loses its observed pair.

**Repair** — Retain effective evaluation parameters and completed sampled pairs independently of whether contraction or Gate 1 runs. Preserve them through archive insertion. Add a rejection replay test using nondefault scales and sentinel values.

### D10 — Medium · Large-integer serialization remains incomplete in other public receipt paths

**Location** — `tools/gate_harness/oracles.py`, `check_shift_pattern_feasibility`. `models.py`, `evaluate_approximant_window`. `cli.py`, `format_markdown_receipt`.

The supplied anchor-3, continued-fraction and Wronskian fixes appear correct.

A remaining concrete counterexample is:

```python
_, receipt = check_shift_pattern_feasibility(
    3, 1 << 15000, [0], [(0, 0)], prefer_z3=False
)
```

This is a tiny exhaustive search. Its receipt retains the unbounded integer `base` directly. Standard `json.dumps(receipt.to_dict())` can therefore exceed Python’s default decimal conversion limit.

The public window interface also accepts `word_depth=3750`, producing `resolution_H = 1 << 15000`. Both the JSON field and Markdown rendering encounter the same exposure.

**Repair** — Apply reversible serialization consistently to unbounded receipt parameters and outputs, or explicitly validate supported input ranges. Include both examples in serialization regressions.

## New defects

### D16 — High · Gate 0 can pass an inapplicable target conclusion

**Location** — `tools/gate_harness/models.py`, `evaluate_gate0_predicate`, approximately lines 1190–1320.

The evaluator calculates `target_status` from the premise alone. It never independently validates the target’s resolved conclusion status. Target-reference models are subsequently excluded from conclusion classification.

For example, the following combination is sufficient to expose the problem:

```python
evaluate_gate0_predicate(
    "inapplicable_target",
    lambda s: s.model_id == "dalzell_lucas_pi",
    target_model_id="dalzell_lucas_pi",
    candidate_basis_scope="pade",
    target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
    conclusion_params=dict(DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS),
)
```

The Dalzell model explicitly marks this BBP single-anchor conclusion `inapplicable`. Its premise is true, there are no triggered countermodels, and the evaluator reaches `PASS`.

The same problem occurs with the BBP multishift conclusion on that target.

There is a related distinction between missing metadata and mathematical falsity. `CountermodelSpec.prop` defaults absent keys to `inapplicable`, while the evaluator classifies an inapplicable target premise as `SELF_REFUTED_ON_TARGET`. For example, `omits_hex_word` is absent on the π references despite being mathematically meaningful and unresolved there.

**Consequence** — A candidate can receive a positive receipt for a conclusion outside its target’s domain, or an excessively negative receipt for an unclassified target premise.

**Repair** — Resolve and serialize the target conclusion independently, verify target/frame compatibility, and distinguish inapplicable or unsupported target contracts from established false premises. Preserve generic counterexample reporting independently. Add regressions for both Dalzell examples and a mathematically meaningful missing target property.

### D17 — Medium · The recommended isolated runner rejects valid receipt-bearing Gate 1 scripts

**Location** — `models.py`, `_extract_pair_and_receipts`. `evaluator.py`, `evaluate_callable_candidate` and the isolated worker. `docs/proof-workflow.md`, pre-Lean harness instructions.

The direct Gate 1 runner accepts `(A_n, B_n, receipt)` and preserves the receipt. The isolated evaluator unconditionally unpacks two values.

A minimal example uses the project’s own adapter:

```python
from tools.gate_harness import dalzell_lucas_pair

def gate1_pair(n):
    return dalzell_lucas_pair(n)
```

The direct runner supports this script. The isolated evaluator reaches an unpacking exception and reports `execution_error`.

The isolated worker additionally prefers `candidate_pair` when both functions exist, whereas the direct Gate 1 runner selects `gate1_pair`.

**Repair** — Share the pair-extraction and receipt-preservation logic between execution modes. Define consistent function selection or reject ambiguous interfaces. Test the receipt-bearing Dalzell example across both runners.

### D18 — Low · Carlitz exponent metadata contradicts the documented domain convention

**Location** — `models.py`, `build_model_gallery` documentation and `carlitz_fq_laurent`.

The documented convention makes both `optimal_mu_le_7_11` and `mu_equals_2` inapplicable to positive-characteristic Laurent series. The Carlitz model sets only the former to `inapplicable`. It sets `mu_equals_2` to `open_conjectured`.

Cross-domain scrutiny prevents this discrepancy from automatically refuting a real-number theorem, limiting its immediate severity.

**Repair** — Make both real-only keys inapplicable and use a distinct function-field equality property if needed. Extend the Q6 regression to cover both keys on the Carlitz model.

# 3. Nonblocking improvements

## Resolved prior improvements

| ID | Assessment |
|---|---|
| I2, I3 | Lexicographic selection remains explicit, and unrelated package pins remain preserved. |
| I4, I5 | The weakening protocol and index schema/anchor validation retain their earlier corrections. |
| I6 | The exported combinators now have consistent documented truth tables. |
| I7 | Sufficiently long missing words and the fixed omitted interval `(3/5,1)` address the binary-base concern. |
| I8 | Anticipated productivity improvements are appropriately qualified. |
| I9 | The compact pilot report now distinguishes numerical ineligibility from gallery screening. |
| I10 | Supported, unresolved and inapplicable countermodel conclusions are separated. |

## Remaining prior improvement

**I1 — Comparative effectiveness study.** Implementation report §2 and `tools/evo_search/loop.py`.

The recorded deferral remains appropriate. Random proposals produced more distinct eligible constructions and better reported odd-denominator slack at equal evaluation counts. The sentinel participates in selection, so it cannot independently measure generalization.

For later Scout S1 work, reserve genuinely unseen scales and compare surviving constructions, elapsed time, failures and human review effort against simple sampling or enumeration. Routine adoption should remain deferred pending that evidence.

## New improvements

**I11 — State the zero-density overwrite condition explicitly.** `docs/obstructions-index.json`, `OBS-ROOT-SPARSE-ZERO-COLLISION-STRENGTH`, and the corresponding `PI_BLIND_PROJECTIONS` entry.

The corrected collision count is sound. Preservation of normality additionally requires the overwritten positions to have density zero. Sparse starting positions alone do not ensure this if unrestricted window lengths grow much faster than their starting positions. A short qualification specifying zero-density modifications would make the portable summary self-contained. Current scope, low cost.

**I12 — Expose the fixed collision geometry in Gate 0 receipts.** `models.py`, `DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS` and collapse profiles.

The height and quantifier contracts are substantially improved. Recording the intended formulas for \(N_r,k_r,L_r\), resolution \(H=16\), and inclusive circular-distance convention would make the meaning of the certified collision fractions independently auditable. The fixed profiles need not support arbitrary resolutions. Current scope, low cost.

**I13 — Normalize explicit seeds consistently.** `loop.py`, `validate_in_shared_s1_box` and `run_evolutionary_search`.

Explicit seeds now satisfy the raw parameter bounds but need not undergo primitive coefficient normalization. For example, trailing zeros can increase the computed degree cap even when the mathematical polynomial is unchanged. Normalizing validated seeds before evaluation would align their treatment with generated proposals and reduce avoidable resource rejections. Current scope, low cost.

# 4. Open questions or missing evidence

## Resolved prior questions

- **Q2** — The specified four-generation, six-offspring replay and timing-independent comparison remain present.
- **Q4** — The previously challenged transcendence, independence and function-field classifications retain their corrected qualifications, subject to D18.
- **Q5** — The revised 15-model contract is explicit and tested.
- **Q6** — The irrational-real convention and rational-entry statuses are consistent. D18 identifies the remaining separate Laurent-series inconsistency.
- **Q7** — The main script is compiled directly from the hashed buffer in both execution modes. The same-size, same-mtime regressions address stale main-module bytecode.

## Remaining prior questions

**Q1 — Independent checkout identity.** The read-only inspection request returned `code-mode host is disabled`. I did not retry through another interface. The supervisor’s confirmation remains caller evidence. Preserve confirmation that the final staged hash, byte count, baseline, guide hashes and protected-file exclusions match the reviewed revision.

**Q3 — Live optional adapters.** The strict two-phase SAT mock now exercises the second query directly, resolving the missing mock coverage. Live GP and Z3 compatibility remains unverified. The existing optional-backend qualification is appropriate. Actual binary comparison can remain deferred until the binaries are available locally.

## New question

**Q8 — Exact numerical upper bound on the irrationality exponent of π.** `models.py`, `build_model_gallery` property-domain convention. `docs/obstructions-index.json`, `OBS-ROOT-CANTOR-EXPECTED-COUNT`.

The gallery defines the established bound as \(\mu(\pi)\le 7.103205\), while the obstruction index states \(\mu(\pi)\le 7.1032\). The familiar published Zeilberger–Zudilin bound is approximately \(7.103205334137\ldots\). Neither displayed truncation follows from that value by upward rounding.

The supplied packet does not establish whether a sharper supporting result is available.

**Smallest investigation** — Supply the exact supporting bound and its source, or use a conservative ceiling such as \(7.11\) and recompute any dependent decimal estimates. This is acceptance-blocking for the asserted exact target-property classification until its numerical provenance is settled.

# 5. Tooling investment summary and coverage

## Investment decisions

Expected benefits remain qualitative. No comparative improvement in proof productivity has been established.

| Priority | Multiplier | Decision | Evidence and tradeoff |
|---|---|---|---|
| 1 | **1 — Countermodel harness** | **Revise before adoption** | D16–D18, Q8, I12. Highest credible recurring screening benefit. Incorrect verdicts can prematurely retire viable routes. |
| 2 | **3 — Obstruction index** | **Adopt after qualification** | D6–D7, I11, Q8. Strong retrieval advantage over repeated historical searches. Maintaining two projections requires editorial discipline. |
| 3 | **5A — Arithmetic oracles** | **Retain corrected core, qualify adapters** | D5, D8, D10, Q3. Reusable exact arithmetic offers credible benefits over disposable scripts. Serialization and resource contracts still need work. |
| 4 | **4 — Operation-first retrieval** | **Pilot** | D6, I7, I11. Low setup cost. Comparative value against a purely abstract prompt remains unknown. |
| 5 | **6 — Lean weakening** | **Pilot after harness correction** | I4, D16. Low engineering cost and useful conditional-bridge scrutiny. Applicability requires mathematical review. |
| 6 | **2 — Evolutionary search** | **Defer routine adoption** | D5, D8, D17, I1, I13. Highest maintenance burden. Supplied finite-scale results currently favor simpler random proposals. |

Multiplier 5B remains appropriately deferred.

The highest-value immediate correction is **D16**. A table-driven target-applicability regression across the gallery and supported conclusions would directly test whether positive receipts have the intended mathematical meaning.

## Mathematical coverage

Static reconstruction supports the following components.

- The revised partial-fraction heights \(2\cdot16^{100}\) and \(4\cdot3^{320}-2\).
- The distinction between finite, cofinal-subsequence and eventual-all-anchor collapse.
- The De Morgan identities and corrected rational-domain exponent convention.
- The rational BBP enclosure, affine endpoint reversal and rational period-integral recurrence.
- The normalized Padé equations and consistent singular-system handling.
- The inclusive circular near-collision calculation and dyadic preperiod removal.
- The resolution-adjusted sparse-zero collision lower bound.
- The binary sparse-periodic omission claim, since the largest relevant orbit point is at most \(4/7<3/5\) for \(b\ge2,\ m\ge3\).
- The distinction between sampled symbolic identities and eventual analytic obligations.

The universal hexadecimal-visitation obligation remains open. Neither finite contraction, empirical window growth nor a conditional Lean bridge establishes it.

## Verification record and limitations

I read and applied all three guides in full as supplied.

| Guide | Supplied SHA-256 prefix |
|---|---|
| `AGENTS.md` | `aa0b5e94a46b` |
| `docs/gemini-review.md` | `aa856abbedc3` |
| `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` | `01bfcae91c73` |

**Independent reviewer checks** included static inspection of the complete supplied patch, prior review responses and dispositions, formula reconstruction, predicate and target classification, subprocess control flow, serialization boundaries, clean-room projections, replay paths, dependency changes and comparative pilot interpretation.

**Caller receipts** included successful locked synchronization, offline unit tests, documentation and index validation, compact-output counts, anchor-3 diagnostics and Git checks. I did not independently execute these checks.

The supplied diff contains no changes to protected Lean sources, pins, CI workflow or active sibling-worktree records. I could not independently inspect the unchanged mathematical source documents or verify the live checkout. I made no file edits or Git mutations, ran no builds or probes, contacted no services, installed no packages and launched no agents.

**Acceptance disposition — blocked.** Twelve prior defects are resolved, three retain narrower issues, and three new defects remain. D16 is the highest-priority correctness failure. Q8 also requires resolution before accepting the established target-property claims. Substantive repairs require focused independent re-review.
~~~~~

#### Caller Dispositions on Pass 4 Findings (`D5`, `D8`, `D10`, `D16`, `D17`, `D18`, `I1`, `I11–I13`, `Q1`, `Q3`, `Q8`)

- **D8, D18, I11, I12, I13, Q8:** Implemented after Pass 4 and confirmed resolved in Pass 5 (`D8`: `evaluation_context` and `sampled_pairs` retained on early rejections; `D18`: `mu_equals_2 = inapplicable` on `carlitz_fq_laurent`; `I11`: zero-density overwrite condition `sum_{s <= r} d_s / N_r -> 0`; `I12`: `SINGLE_ANCHOR_COLLISION_GEOMETRY` exposed with `N_r = (5**(2*r) - 1) // 8`, `k_r = N_r // 2`, `L_r = max(2, N_r // 5)`, `resolution_H = 16`, and inclusive circular point distance `min(|x_j - x_i| mod 1, 1 - (|x_j - x_i| mod 1)) <= 1 / H`, corrected per `D22`; `I13`: explicit `seeds=` canonicalized before box validation; `Q8`: upward-rounded Zeilberger–Zudilin 2020 `mu(pi) <= 7.103206 < 7.11`).
- **D5, D10, D16, D17, I1, Q1, Q3:** Further refined across Pass 5 (§4.5)–Pass 7 (§4.7) below.

---

### 4.5 Pass 5 — Recheck Review (`session id: 01a2b119-1c68-7781-96cc-db6a1457c005`)

- **Reviewer model & invocation:** Fresh, uninvolved `gpt-6.3-astra` via `codex exec -m gpt-6.3-astra --disable code_mode_host --web-search disabled --no-subagents --no-read-memories --ephemeral -s read-only` (`5m13s`, `174,089` tokens, exit `0`).
- **Reviewed scope & hashes:** 22 staged files against baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a` (`/tmp/pi-multipliers-phase12-review-pass5/diff.patch`, `542,268` bytes, SHA-256 `0851f51909152b20df063ccf373ec51610b6a9ecdcf572c27a0df95d8dfb7275`; inline packet `/tmp/pi-multipliers-phase12-review-pass5/review_packet.md`, `605,899` bytes, SHA-256 `57b8c229caff225f6e626ba557d5c2e9ca0bced79a3ed8d388891bb1e02062ab`).

#### Verbatim Pass 5 Reviewer Response

~~~~~text
# 1. Brief verdict

**Changes required before acceptance.**

The revision establishes a useful pre-Lean discovery framework and resolves the principal examples from Pass 4. The most consequential remaining problem is **Gate 0 applicability**. The harness can still deliver a positive verdict for an incompatible target contract or a mathematically impossible dispersion bound.

The evolutionary evaluator also conflates some inconclusive numerical checks with mathematical failures. The supplied pilot supports continued deferral of routine evolutionary search.

**Reviewed revision** — All 22 supplied staged-file diffs on `meta/process`, supplied baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a`, patch SHA-256 `0851f51909152b20df063ccf373ec51610b6a9ecdcf572c27a0df95d8dfb7275`, 542,268 bytes. Independent checkout verification remains unavailable.

No mathematical progress on `V`, `Hπ`, M4 or `PiHexadecimalDisjunctivity` is established.

# 2. Defects

All findings concern the current task. Confidence in the identified code behavior is high. Proposed repairs and regression checks are untested.

## Resolved prior defects

| ID | Assessment |
|---|---|
| D1–D4 | The original target-property, Cantor-fixture, collapse-quantifier, coefficient-height and sampled-integral objections are addressed. Additional applicability and numerical-screening defects appear below. |
| D6–D7 | The previously identified frame tokens, sparse-zero resolution and overwrite conditions, dipole quantifiers, and binary qualifications are addressed. See D21 for a separate dimension claim. |
| D8 | Early zero-coefficient and duplicate rejections now retain evaluation parameters and observed pairs through archive insertion. Completed terminal diagnostics are preserved. |
| D9, D11–D15 | The previous Padé, order, exponent-probe, SMT, comparison-domain, De Morgan and affine-target examples remain repaired. |
| D18 | Both archimedean exponent properties are now inapplicable on the Carlitz model. The separate function-field equality property is appropriately unresolved. |

## Remaining prior defects

### D16 — High · Target applicability remains incomplete

**Location** — `tools/gate_harness/models.py`, `_resolve_conclusion_status`, `build_model_gallery`, `evaluate_gate0_predicate`, approximately lines 630–1450. `tests/test_gate_harness.py`, target-applicability table.

The two previous Dalzell examples are repaired. Two additional cases escape the new validation.

**Restricted coefficient height.** The actual BBP forcing has partial-fraction coefficients \(4,-2,-1,-1\), hence \(H_{\mathrm{pf}}(A)=4\). Consider the following contract.

```python
evaluate_gate0_predicate(
    "height_excludes_target",
    lambda s: s.model_id == "actual_pi_bbp",
    target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
    conclusion_params={
        **DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS,
        "unrestricted_coeff_height": False,
        "max_coeff_height": 3,
    },
)
```

The target’s base conclusion status is open. `_resolve_conclusion_status` immediately returns that status before checking the height restriction. No countermodel triggers, so the verdict reaches `PASS`, although the target lies outside the specified coefficient-height domain.

**Carlitz target.** `carlitz_fq_laurent` marks `omits_hex_word` as inapplicable but `universal_hex_visitation` as open. Selecting this model as the target with a predicate selecting only itself consequently permits `PASS` for the real hexadecimal conclusion on a Laurent series.

The \(15\times6\) test derives its expected applicability from the gallery metadata itself. It cannot detect an incorrectly assigned open status. It also exercises only the default unrestricted-height contract.

**Repair** — Evaluate target-domain restrictions independently of collapse certificates. Record the target’s coefficient height where applicable, classify the Carlitz real-visitation conclusion as inapplicable, and add independent expected-applicability fixtures for these cases.

### D5 — Medium · End-to-end deadline accounting still stops before final deserialization

**Location** — `tools/evo_search/evaluator.py`, `evaluate_script_candidate_isolated`, approximately lines 1170–1309. `tests/test_gate_harness.py`, subprocess deadline tests.

The duplicate-approximant deadline check, pre-ingestion timer and strict subprocess final-wait checks address the three specific Pass 4 paths.

The parent nevertheless measures `elapsed` and checks its deadline before:

```python
payload = json.loads(stdout_s.splitlines()[-1])
...
return CandidateEvaluation.from_dict(payload)
```

There is no subsequent deadline check. A worker completing immediately before its deadline can therefore return an eligible result after the parent’s deadline, with reported elapsed time excluding deserialization.

The documented cooperative nature of parent-side processing is appropriate. Cooperative processing still needs a check after that processing to support the advertised single end-to-end deadline.

Additionally, the implementation report describes a deterministic clock-controlled final-wait regression. The supplied final-wait test actually launches a sleeping subprocess. It tests timeout behavior, but does not independently establish the post-wait elapsed-time boundary.

**Repair** — Check the original absolute deadline after reconstruction and record final parent-observed elapsed time. Add controlled-clock tests covering successful subprocess return followed by over-budget deserialization and a late successful `wait()` return. Correct the test-evidence description.

### D10 — Medium · Unbounded shift and contract parameters still break receipt serialization

**Location** — `tools/gate_harness/oracles.py`, `check_shift_pattern_feasibility`, approximately lines 920–1122. `models.py`, single-anchor parameter serialization. `cli.py`, `format_markdown_receipt`.

The specific Pass 4 `base` and `resolution_H` examples are repaired.

A remaining small-domain example is:

```python
_, receipt = check_shift_pattern_feasibility(
    3, 16, [1 << 15000], [(0, 0)], prefer_z3=False
)
```

Modular exponentiation is feasible for this small modulus. The receipt retains `norm_shifts` as bare integers, so `json.dumps(receipt.to_dict())` exceeds the default decimal conversion limit.

A comparable Gate 0 example uses `max_coeff_height = 1 << 15000` under a restricted-height contract. This is a meaningful parameter magnitude for the documented large-exponent twists. The validated parameters are returned directly and passed to `json.dumps` during Markdown formatting.

**Repair** — Apply reversible formatting at the receipt boundary to unbounded integer parameters, including shifts and coefficient-height restrictions. Preserve numeric values internally for comparisons. Add JSON round-trip and Markdown regressions for both examples.

### D17 — Medium · Direct and isolated runners still differ on valid Python source encodings

**Location** — `tools/gate_harness/cli.py`, `load_module_from_source_bytes`. `tools/evo_search/evaluator.py`, `evaluate_script_candidate_isolated`, source ingestion.

The receipt-bearing Dalzell example and ambiguous-function selection are repaired.

The direct loader compiles raw Python source bytes, which supports Python encoding declarations. The isolated loader first performs:

```python
source_text = raw_bytes.decode("utf-8")
```

A valid Python script declaring `# coding: latin-1` and containing a Latin-1 non-ASCII comment can therefore execute directly while raising an uncaught `UnicodeDecodeError` in the isolated parent. This also bypasses the promised `CandidateEvaluation` infrastructure-error classification.

**Repair** — Transport the hashed source buffer as bytes, or explicitly enforce and document the same UTF-8-only contract in both runners. Convert source-ingestion failures into structured isolated evaluation errors. Add a valid encoding-cookie regression.

## New defects

### D19 — High · The fixed collision geometry admits an impossible dispersion contract as `PASS`

**Location** — `models.py`, `SINGLE_ANCHOR_COLLISION_GEOMETRY`, `_validate_single_anchor_params`, `_resolve_conclusion_status`.

The newly exposed geometry fixes \(H=16\), with \(L_r=\max(2,\lfloor N_r/5\rfloor)\). At anchor \(r=3\),

\[
N_3=1953,\qquad L_3=390.
\]

For any 390 points distributed among 16 cells, the number of same-cell pairs is minimized by six cells containing 25 points and ten containing 24 points. Thus

\[
C_{\mathrm{near}}
\ge C_{\mathrm{same}}
\ge 6\binom{25}{2}+10\binom{24}{2}
=4560.
\]

There are \(\binom{390}{2}=75855\) pairs, giving a near-collision ratio exceeding \(0.0601\), independently of the forcing.

Consequently, `max_near_collision_ratio=0.01` is impossible under the all-anchor default quantifier. The same threshold is impossible cofinally because the pigeonhole lower bound approaches \(1/16\).

Nevertheless, a predicate selecting only `actual_pi_bbp` with that threshold returns an open target conclusion and reaches `PASS`.

This is a representation-independent obstruction already implied by the harness’s exact collision definition. It requires no conjecture about π or optional backend.

**Repair** — Check the necessary combinatorial lower bound before issuing survival verdicts. Reject impossible fixed-resolution contracts or classify their conclusions as established false. Add both all-anchor and cofinal regressions with threshold `0.01`.

This is the highest-value immediate correction alongside D16.

### D20 — High · Inconclusive finite diagnostics are classified as mathematical failures

**Location** — `tools/evo_search/evaluator.py`, `_verify_monotone_certified_contraction` and terminal-window rejection in `evaluate_callable_candidate`. `models.py`, `evaluate_approximant_window`.

Two concrete examples demonstrate the distinction.

**Truncated horizon.** Set \(r=16^{-130}\), \(s=0\), scales `(1,2)` and sentinel `4`, with approximants

\[
x_1=\frac3{16^{130}},\qquad
x_2=\frac{22}{7\cdot16^{130}},\qquad
x_4=\frac{355}{113\cdot16^{130}}.
\]

Their errors against \(r\pi\) contract by more than a factor of two at both comparisons.

The terminal approximant \(x_2\) has dyadic preperiod 130. At shift 130,

\[
16^{130}|x_2-r\pi|
=|22/7-\pi|
<1/64.
\]

Its usable post-preperiod window is therefore nonempty.

The default scan stops at 128 and correctly reports `horizon_scan_truncated=True`. The evolutionary evaluator nevertheless records a mathematical rejection for an empty usable window. The archived reason contradicts the actual window.

**Inconclusive contraction.** Let \(U\) be the upper endpoint returned by `certified_affine_pi_interval(1, 0, 64)`, and choose \(r=1,\ s=2-U\). Then the target is \(2-\varepsilon\) for a strictly positive, extremely small \(\varepsilon\).

Use approximants

\[
2-\frac2{101},\qquad
2-\frac1{101},\qquad
2-\frac1{303}.
\]

The first comparison satisfies strict contraction because

\[
2(1/101-\varepsilon)<2/101-\varepsilon.
\]

The evaluator’s enclosure has upper endpoint 2. Its independent error-bound comparison cannot certify that strict inequality, and none of the approximants lies inside the target enclosure to trigger refinement. The evaluator reports that contraction failed.

Rejecting a candidate from a bounded eligibility pool when certification is unavailable is reasonable. Recording an unverified condition as mathematically false distorts the rejection evidence and comparative counts.

**Repair** — Distinguish certified failure, certified success and unresolved numerical comparison. Extend the horizon through the relevant preperiod when affordable, otherwise record a truncated or inconclusive outcome. Refine ambiguous contraction bounds under the remaining budget or preserve them as unresolved. Add both examples as regressions.

### D21 — Medium · The multiradix obstruction omits a necessary dimension hypothesis

**Location** — `docs/obstructions-index.json`, `OBS-MULTIRADIX-MARGINAL-CROSSBASE`, approximately lines 60–68. `tools/query_obstructions.py`, corresponding `PI_BLIND_PROJECTIONS` entry.

The index asserts that

\[
\dim_H(K_{16,F})=\log_{16}(15)>0.9767
\]

leaves \(\dim_H(A)+\dim_H(B)-1>0\). The constant-blind projection makes the same inference from high dimension alone.

This requires a lower bound on the other dimension:

\[
\dim_H(B)>1-\log_{16}(15)\approx0.02327735.
\]

For example, taking \(B\) to be a singleton makes the displayed dimension sum negative.

The underlying marginal-normality counterexample remains valuable. The unqualified dimension claim is a separate error that could mislead scouts assessing smaller auxiliary invariant sets.

**Repair** — State the dimension assumption on the second set, identify the particular pair of sets from the source calculation, or remove the unconditional positivity assertion. Preserve the distinction between a dimension upper bound and an actual intersection or exclusion result.

### D22 — Medium · The durable review record states a different collision geometry from the implementation

**Location** — `docs/codex-reports/2026-12-25-research-multipliers-implementation.md`, §4.4, caller disposition I12, approximately lines 1214–1217. `models.py`, `SINGLE_ANCHOR_COLLISION_GEOMETRY` and `evaluate_padic_shadow_profile`.

The implementation and recorded disposition disagree materially.

| Parameter | Executable implementation | Recorded I12 disposition |
|---|---|---|
| \(N_r\) | \((5^{2r}-1)/8\) | \((5^{r+1}-5)/2\) |
| \(k_r\) | \(\lfloor N_r/2\rfloor\) | \(r+1\) |
| \(L_r\) | \(\max(2,\lfloor N_r/5\rfloor)\) | \(N_r-r\) |
| Collision | Circular distance between points at most \(1/H\) | Circular distance between cell indices at most 1 |

At \(r=2\), the executable geometry gives \((78,39,15)\). The disposition gives \((60,3,58)\).

The two collision predicates also differ. Points 0 and \(3/32\) occupy adjacent 16-cells but their circular distance exceeds \(1/16\).

This compromises the durable acceptance evidence for I12 even though the executable profile agrees internally with its exported geometry.

**Repair** — Correct the caller disposition to match the executable formulas and point-distance predicate. Add a regression checking the geometry against the actual profile values at anchors 1–3. Preserve the historical reviewer responses verbatim.

# 3. Nonblocking improvements

## Resolved prior improvements

| ID | Assessment |
|---|---|
| I2–I10 | The ranking description, dependency restraint, weakening protocol, malformed schema handling, status combinators, binary-base qualifications, estimated-payoff labels, numerical terminology and conclusion-bucket separation remain substantially addressed. |
| I11 | The zero-density overwrite condition is now explicit in both obstruction projections. |
| I12 | Geometry is exposed in JSON and Markdown. D22 concerns the separate inaccurate disposition record. |
| I13 | Explicit seeds are canonicalized before shared-box validation and degree evaluation. |

## Remaining prior improvement

**I1 — Comparative effectiveness study.** Implementation report §2 and `tools/evo_search/loop.py`.

Retain the deferred Scout S1 study. The supplied matched-count pilot favors random proposals on both unique eligible count and best odd-denominator slack. The sentinel participates in selection, so it cannot independently assess generalization.

For later Scout S1 work, use unseen scales and compare eligibility, inconclusive outcomes, elapsed time and human review effort against random sampling or enumeration. The comparison should follow the D20 accounting correction.

## New improvements

**I14 — Make index backfill tests compatible with routine maintenance.** `tests/test_obstructions_index.py`, `test_live_obstructions_index_validates_cleanly`, and `docs/proof-workflow.md`, negative-knowledge upkeep.

The test requires exactly 20 entries, while the workflow instructs researchers to add entries as mechanisms are retired. The first legitimate addition will require changing the test. Assert the required backfilled ID subset and uniqueness instead. Document the need to maintain the corresponding constant-blind projection for each new non-BBP entry. Current scope, low cost.

**I15 — Extend the lexical guard’s identifier boundary cases.** `tools/query_obstructions.py:47–84`.

The previously requested camelCase examples are covered. Acronym-prefixed identifiers such as `CASPiOrbit` and `CASHexOrbit` still evade the supplied patterns because the preceding character is uppercase. Spaced exponent notation such as `16 ^ n` also escapes the literal `16^` alternative.

The current curated projections appear clean. Add independent fixtures for these cases while preserving mandatory semantic inspection. This is a low-cost defense against future editorial leakage.

**I16 — Validate search configuration before evaluating candidates.** `tools/evo_search/loop.py`, `SearchConfig.__post_init__`, and `evaluator.py`, `evaluate_period_candidate`.

Validate positive strictly increasing scales, sentinel ordering, margin, word depth and finite resource settings at the configuration boundary. Currently some invalid configurations reach symbolic expansion, generate candidate-level execution failures, or encounter inconsistent late validation. Early validation would improve diagnostic quality and reduce wasted evaluation effort. Current scope, modest cost.

**I17 — Add the sharp Thue–Morse interior-avoidance control.** `models.py`, `thue_morse_tau_prefix` and `build_model_gallery`.

The implemented `thue_morse_avoiding` model uses digits 2 and 3, so it visits both tested interior intervals. Its documented companion \(\tau_{\mathrm{TM}}\) supplies the more discriminating obstruction at \(1/16\), but currently has no independently selectable gallery entry.

A later gallery extension could expose that companion as a separate, explicitly justified model. It would make the weakening protocol more useful when screening attempts to improve the \(1/17\) threshold. This would extend the agreed 15-entry contract and should be treated as later scope.

# 4. Open questions or missing evidence

## Resolved prior questions

- **Q2** — The stated four-generation, six-offspring replay and timing-independent comparison are present.
- **Q4–Q6** — The previously challenged provenance, revised gallery count and irrational-real exponent convention retain their corrections.
- **Q7** — The main script is compiled from the hashed source buffer in both runners for supported UTF-8 inputs. D17 identifies the remaining encoding discrepancy.
- **Q8** — The conservative ceiling \(7.103206<7.11\) resolves the downward-truncation objection. The dependent estimate
  \[
  1-7.103206(1-\log_{16}15)\approx0.834656
  \]
  supports the stated conservative exponents for sufficiently large denominators. I did not independently retrieve the external publication.

## Remaining prior questions

**Q1 — Independent checkout identity.** My read-only inspection request returned `code-mode host is disabled`. I did not retry through another interface. I reviewed the complete inline patch. The supervisor’s confirmation of baseline, staged hash, byte count, guide revisions and protected-file exclusions remains caller evidence.

**Q3 — Live optional adapters.** The strict two-phase SAT mock and false-`unsat` fallback tests provide useful adapter evidence. Actual GP and Z3 compatibility remains unverified. The existing explicit qualification is appropriate. Live comparison can remain deferred until those binaries are available locally.

## New question

**Q9 — Exact binary Tribonacci complexity attribution.** `tools/query_obstructions.py`, `PI_BLIND_PROJECTIONS["OBS-CARLITZ-FF-CARRYFREE-SEAL"]`.

The projection attributes the exact complexity \(p(m)=2m-1\) for \(m\ge2\) to wording that groups `T^(-1) + alpha^2` and binary Tribonacci examples together. The ordinary index states a weaker no-`11` and exponent claim. The supplied patch does not identify the precise binary coding or clearly assign each stronger property to a particular construction.

**Smallest investigation** — Supply the relevant source statement and its construction-specific hypotheses, or restrict the projection to the supported linear-complexity claim. This affects the precision of the clean-room obstruction summary. It does not undermine the real-domain theorem because the control is cross-domain only.

# 5. Tooling investment summary and coverage

## Investment decisions

Expected benefits and costs remain qualitative. The supplied evidence establishes operational functionality without measuring improved proof productivity.

| Priority | Multiplier | Decision | Evidence and tradeoff |
|---|---|---|---|
| 1 | **1 — Countermodel harness** | **Revise before adoption** | D16, D19, D22. Highest credible recurring screening value over ad hoc scripts. Incorrect verdicts can prematurely retire viable research routes. |
| 2 | **3 — Obstruction index** | **Revise, then adopt** | D21, I14–I15, Q9. Strong retrieval benefit over repeated historical searches. Duplicate projections create continuing editorial costs. |
| 3 | **5A — Exact arithmetic** | **Retain core, qualify adapters** | D5, D10, Q3. Reusable exact calculations and replayable inputs offer substantial value over disposable calculations. External adapters add maintenance and verification costs. |
| 4 | **4 — Operation-first retrieval** | **Pilot** | I15. Low setup cost. Comparative value against an abstract prompt without index context remains unknown. |
| 5 | **6 — Lean weakening** | **Pilot after harness correction** | D16, D19, I17. The disposable protocol is inexpensive and preserves the distinction between conditional sufficiency and satisfaction of the premises. |
| 6 | **2 — Evolutionary search** | **Defer routine adoption** | D5, D17, D20, I1, I16. Highest complexity and maintenance burden. Current finite-scale evidence favors simpler random proposals. |

Multiplier 5B remains appropriately deferred.

## Mathematical obligation coverage

| Obligation | Assessment | Downstream significance |
|---|---|---|
| Exact BBP and affine enclosures | Conservative remainder bound and negative-multiplier endpoint reversal supported by static reconstruction | Certified finite approximation errors |
| Rational period integrals | Even/odd decomposition, \(J_r\) recurrence, logarithmic term and \(A\pi-B+C\log2\) sign convention appear consistent | Sampled symbolic identities |
| Padé and multiplicative order | Normalized equations, consistent singular cases and candidate-order minimality checks appear coherent | Finite algebraic diagnostics |
| Collision and denominator arithmetic | Inclusive circular-distance comparison and dyadic preperiod calculation are sound | D19–D20 concern interpretation of the resulting diagnostics |
| Single-anchor countermodels | Revised partial-fraction heights and finite/cofinal/eventual certificate distinctions are sound for the previously reviewed examples | D16 concerns target restrictions |
| All-scale nonvanishing, cancellation, convergence and dispersion | Explicitly retained as open obligations | Necessary for a subsequent mathematical bridge |
| Universal hexadecimal visitation of π | Open | No finite receipt or conditional weakening establishes the conjecture |

## Verification record and limitations

I read and applied all three supplied guides in full.

| Guide | Supplied SHA-256 prefix |
|---|---|
| `AGENTS.md` | `aa0b5e94a46b` |
| `docs/gemini-review.md` | `aa856abbedc3` |
| `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` | `01bfcae91c73` |

**Independent reviewer checks** included static inspection of the complete supplied patch, prior findings and dispositions, formula reconstruction, mathematical counterexamples, predicate applicability, subprocess control flow, serialization boundaries, replay paths, clean-room projections, dependency changes, test coverage and comparative pilot interpretation.

**Caller receipts** included successful locked synchronization, offline tests, documentation and index validation, compact-output counts, anchor-3 diagnostics and Git checks. I did not independently execute these checks.

The supplied patch contains no changes to protected Lean sources, pins, CI workflow or active sibling-worktree records. Independent inspection of the live checkout and unchanged mathematical source documents was unavailable. I made no file edits or Git mutations, ran no builds or probes, contacted no services, installed no packages and launched no agents.

**Acceptance disposition — blocked.** Four prior defects retain narrower outstanding issues, and four new defects are identified. D16, D19 and D20 are the highest-priority correctness failures. The remaining confirmed defects require disposition, followed by focused independent review of substantive repairs.
~~~~~

#### Caller Dispositions on Pass 5 Findings (`D5`, `D10`, `D16`, `D17`, `D19–D22`, `I1`, `I14–I17`, `Q1`, `Q3`, `Q9`)

- **D5, D16, D20, D21, D22, I14, I15, I16 (and deferred I17):** Implemented after Pass 5 and confirmed resolved in Pass 6 (`D5`: post-deserialization deadline check + deterministic controlled-clock `proc.wait()` and deserialization regressions; `D16`: restricted target `max_coeff_height` applicability check and `universal_hex_visitation = inapplicable` on `carlitz_fq_laurent`; `D20`: three-valued contraction refinement, adaptive preperiod scan, and separate `inconclusive_numerical` archive bucket; `D21`: explicit `dim_H(B) > 1 - dim_H(K_w)` hypothesis; `D22`: aligned §4.4 `I12` geometry summary and anchor `1..3` parity test; `I14`: subset-based backfill IDs; `I15`: acronym-prefixed `CASPiOrbit`/`CASHexOrbit` and spaced `16 ^ n` guards; `I16`: upfront `SearchConfig` validation; `I17`: separate $\tau_{\mathrm{TM}}$ gallery entry deferred to preserve the 15-entry `Q5` contract).
- **D10, D17, D19, I1, Q1, Q3, Q9:** Further refined in §4.6 and §4.7 below.

---

### 4.6 Pass 6 — Recheck Review (`session id: 01a2b132-fc92-77a1-b276-d3ecf4735732`)

- **Reviewer model & invocation:** Fresh, uninvolved `gpt-6.3-astra` via `codex exec -m gpt-6.3-astra --disable code_mode_host --web-search disabled --no-subagents --no-read-memories --ephemeral -s read-only` (`4m20s`, `190,034` tokens, exit `0`).
- **Reviewed scope & hashes:** 22 staged files against baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a` (`/tmp/pi-multipliers-phase12-review-pass6/diff.patch`, `613,799` bytes, SHA-256 `2736a27ee229b764eaa621978309c103262582c8371a4e253850496adb747261`; inline packet `/tmp/pi-multipliers-phase12-review-pass6/review_packet.md`, `677,797` bytes, SHA-256 `0199c244d90801acf151903c9949e66e907f069c3df6af92355d4f510190d76e`).

#### Verbatim Pass 6 Reviewer Response

~~~~~text
# 1. Brief verdict

**Changes required before acceptance.**

The revision resolves the principal Pass 5 examples concerning coefficient-height applicability, numerical uncertainty, source encoding, parent-side deserialization deadlines, and obstruction-index qualifications.

The most consequential remaining issue is **Gate 0 verdict reliability**. The new combinatorial dispersion bound is mathematically sound, but its boundary regression overlooks an actual finite-anchor counterexample. The harness can also automatically reject a valid function-field implication using a real-number counterexample.

The arithmetic core and obstruction index demonstrate credible research value. The evolutionary pilot supports continued deferral of routine MAP-Elites adoption.

**Reviewed revision** — All 22 supplied staged-file diffs on `meta/process`, supplied baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a`, patch SHA-256 `2736a27ee229b764eaa621978309c103262582c8371a4e253850496adb747261`, 613,799 bytes. Independent checkout verification remains unavailable.

No mathematical progress on `V`, `Hπ`, M4 or `PiHexadecimalDisjunctivity` is established.

# 2. Defects

All defects concern the current implementation. Confidence in the identified control-flow behavior is high. Proposed repairs and regression checks are untested.

## Resolved prior defects

| ID | Assessment |
|---|---|
| D1–D4 | The original property classifications, existential Cantor split, collapse quantifiers, partial-fraction heights and sampled-integral obligations remain substantially repaired. |
| D5 | The specific final-wait and post-deserialization deadline objections are resolved. Both controlled-clock regressions are present. |
| D6–D9 | The previously challenged lexical examples, obstruction qualifications, rejection evidence and exact-oracle examples remain repaired. |
| D11–D15 | The exponent probe, SMT verification threshold, shared comparison domain, De Morgan logic and affine-target forwarding retain their corrections. |
| D16 | Restricted target height is checked before open-status resolution. The Carlitz real-visitation conclusion is now inapplicable. D23 concerns a separate domain-direction error. |
| D18 | Both real irrationality-exponent properties remain inapplicable on the Laurent-series model. |
| D20 | Three-valued contraction certification and adaptive preperiod scanning address both supplied counterexamples. Capped numerical uncertainty has separate archive accounting. |
| D21 | Both index projections now state the necessary second-set dimension hypothesis and distinguish dimension bounds from emptiness. |
| D22 | The corrected historical disposition agrees with the executable geometry. The anchor and adjacent-cell regressions are present. |

## Remaining prior defects

### D19 — High · The all-anchor boundary regression accepts a false dispersion claim

**Location** — `tools/gate_harness/models.py`, `_resolve_conclusion_status`, `evaluate_padic_shadow_profile`; `tests/test_gate_harness.py`, `rep_boundary_ok` regression.

The Turán calculation is correct. At inclusive resolution \(H=16\), arbitrary circular point configurations have asymptotic near-collision density at least \(1/15\).

That necessary condition does not settle whether the **actual BBP target** satisfies an all-anchor threshold of \(1/15\).

At \(r=2\), the implemented geometry gives

\[
N=78,\quad k=39,\quad L=15,\quad \binom L2=105.
\]

The threshold permits at most seven near-collisions.

The hexadecimal expansion of \(\pi\) beginning immediately after digit 78 is

```text
77BE5466CF34E90C…
```

The accelerated shadow differs from \(16^{78}\pi\) by less than

\[
\frac{(16/15)^{39}}
     {15\cdot40\binom{79}{39}}
<16^{-20}.
\]

This follows by applying the 39th backward difference to the BBP remainder, bounding the four absolute coefficients by their sum 8, and using the geometric tail sum \(1/15\).

Consequently, the following ten zero-indexed pairs of shifts have circular distance strictly below \(1/16\), already distinguishable from their leading hexadecimal digits:

```text
(0,1) (0,7) (1,7)
(3,9) (3,12)
(4,5) (4,11) (5,11)
(6,7) (9,12)
```

For example, the leading two-digit values `7B` and `6C` differ by 15 units of \(1/256\), which places the corresponding points strictly within \(1/16\).

Thus the anchor has at least

\[
10/105=2/21>1/15
\]

near-collision density.

The regression currently requires `survives_gate0=True` and `open_conjectured` at exactly \(1/15\) for **both** quantifiers starting at \(r=1\). The all-anchor expectation is contradicted by this finite witness.

The cofinal contract remains open on this evidence.

**Repair** — Retain the Turán obstruction and incorporate available exact finite-anchor witnesses when resolving all-anchor contracts. Separate the boundary regression into universal and cofinal cases. Have the supervisor confirm the ten-pair calculation directly using the existing exact `actual_pi_bbp` anchor-2 profile.

Additionally, correct the comment claiming strict increase of the Turán ratio across anchors. The first two window lengths, 2 and 15, both have minimum circular collision count zero.

**Confidence** — High in the mathematical counterexample. The requested exact executable confirmation remains unrun.

### D10 — Medium · Large-rational serialization remains incomplete at public evaluation boundaries

**Location** — `tools/evo_search/evaluator.py`, `evaluate_script_candidate_isolated`, worker argument construction; `tools/evo_search/loop.py`, `SearchConfig.to_dict`; `tools/gate_harness/cli.py`, Gate 1 report construction.

The newly requested `shifts`, `max_coeff_height`, multiplicative-order base and window-resolution examples are repaired.

The isolated evaluator nevertheless formats explicit rational overrides using ordinary decimal conversion:

```python
str(Fraction(target_r))
str(Fraction(target_s))
str(Fraction(eta))
```

For example, an explicit

```python
target_r = Fraction(1, 1 << 15000)
```

passes the earlier hexadecimal-safe receipt formatting, then encounters Python’s standard decimal conversion limit while constructing the worker command. This happens outside the subprocess exception handling.

`SearchConfig.to_dict()` and the direct Gate 1 CLI report similarly use unguarded `str(eta)`.

The application already supports extreme rational affine parameters and explicitly claims reversible large-number handling.

**Repair** — Use `format_exact_rational` and `parse_exact_rational` consistently across worker transport and report boundaries. Add an explicit large affine override and a large-denominator margin regression. Review the remaining raw candidate coefficient and resource-parameter fields under the same supported-range policy.

### D17 — Medium · Identical source bytes still compile under different Python semantics

**Location** — `tools/gate_harness/cli.py`, `load_module_from_source_bytes`; `tools/evo_search/evaluator.py`, isolated worker `compile` call.

Raw-byte transport and PEP 263 compatibility are repaired.

The direct loader resides in a module containing:

```python
from __future__ import annotations
```

Its `compile(raw_bytes, resolved, "exec")` inherits those future flags by default. The isolated worker is started through a separate `python -c` module without that future import.

An annotation-dependent script can consequently execute different behavior under the same recorded SHA-256. For example:

```python
from tools.gate_harness import dalzell_lucas_pair

def gate1_pair(n: int):
    convert = gate1_pair.__annotations__["n"]
    return dalzell_lucas_pair(convert(n))
```

Under inherited postponed annotations, `convert` is a string. Under ordinary annotation semantics it is the `int` type.

A forward-reference annotation also distinguishes the two execution modes on Python 3.13.

**Repair** — Specify `dont_inherit=True` in both compilation calls, allowing the candidate’s own explicit future imports to determine its semantics. Add an annotation-dependent parity test alongside the encoding-cookie and stale-bytecode regressions.

## New defects

### D23 — High · Real countermodels can automatically refute a valid Carlitz-domain theorem

**Location** — `tools/gate_harness/models.py`, `evaluate_gate0_predicate`, approximately lines 1390–1510.

The evaluator protects real-domain claims from automatic rejection by `cross_domain_analogue` entries. The reverse direction remains unprotected.

Consider the supported invocation:

```python
evaluate_gate0_predicate(
    "function_field_transcendence",
    lambda s: s.prop("transcendental_limit"),
    target_model_id="carlitz_fq_laurent",
    candidate_basis_scope="carlitz",
    target_conclusion=CONCLUSION_NON_2_AUTOMATIC,
)
```

The Carlitz target has an established true premise and conclusion. Its basis matches the candidate scope.

The iteration nevertheless includes every `root` model, including `thue_morse_avoiding`. That real number is transcendental and 2-automatic, so it enters `triggered_target_counterexamples` and produces automatic rejection.

Over \(\mathbb F_2((T^{-1}))\), however, Christol’s theorem gives the contrapositive implication

\[
\text{transcendental over }\mathbb F_2(T)
\Longrightarrow
\text{coefficient sequence is not 2-automatic}.
\]

The real Thue–Morse number cannot refute this function-field implication.

**Consequence** — An explicitly scoped, mathematically valid theorem can receive `REJECTED_TARGET_COUNTEREXAMPLE`.

**Repair** — Separate mathematical domain from basis representation when determining automatic rejection eligibility. A simpler alternative within the agreed gallery contract is to prohibit cross-domain analogues as theorem targets and retain them exclusively as scrutiny controls.

Add a regression for the invocation above and its real-target counterpart.

### D24 — Medium · Mutation can exhaust memory outside the candidate resource budget

**Location** — `tools/evo_search/loop.py`, `mutate_period_candidate`, approximately lines 395–410.

Every mutation constructs:

```python
nonzero_domain = [
    c for c in range(
        -config.max_abs_coeff,
        config.max_abs_coeff + 1,
    )
    if c != 0
]
```

The list is allocated before selecting the mutation operation, even when no coefficient extension occurs.

A valid `SearchConfig(max_abs_coeff=10**9)` therefore attempts to materialize two billion Python integers during each mutation. The per-candidate evaluation deadline and degree caps do not cover this allocation.

The coefficient magnitude requires only about 30 bits. The memory consumption comes from enumerating the proposal domain.

**Repair** — Sample a nonzero coefficient directly by drawing an index in a range of size \(2M\) and mapping it to \([-M,-1]\cup[1,M]\). This can preserve the current seeded proposal ordering while using constant additional memory. Add a large-bound mutation regression.

# 3. Nonblocking improvements

## Resolved prior improvements

| ID | Assessment |
|---|---|
| I2–I13 | The previously reviewed ranking, dependency, weakening, schema, combinator, qualification, provenance, geometry and seed-normalization improvements remain substantially implemented. |
| I14 | Required backfill IDs are now a subset requirement. Projection upkeep is documented. |
| I15 | Both acronym-prefixed identifiers and spaced exponent notation have independent negative fixtures. |
| I16 | The common scale, sentinel, margin, depth and resource configuration checks now occur before period expansion. |

## Remaining prior improvements

**I1 — Comparative effectiveness study.** Implementation report §2 and `tools/evo_search/loop.py`.

Retain the deferred Scout S1 comparison. The recorded matched-count pilot favors random proposals on both distinct eligible signatures and best odd-denominator slack. The sentinel participates in selection and cannot independently measure generalization.

Reserve genuinely unseen scales for the later comparison. Include numerical uncertainty, infrastructure failures, elapsed time and human review effort. Clarify that `unique_eligible_constructions` currently counts distinct sampled rational signatures.

**I17 — Separate sharp Thue–Morse control.** `models.py`, `thue_morse_tau_prefix` and `build_model_gallery`.

The explicit deferral remains appropriate under the revised 15-entry contract. Reconsider a separately selectable \(\tau_{\mathrm{TM}}\) control when the project next screens stronger interior-visitation thresholds.

## New improvements

**I18 — Document the limits of the sentinel screen with a passing impostor.** `tools/evo_search/evaluator.py`, module documentation and contraction tests.

The existing impostor \((A_n,B_n)=(n,3n+1)\) can pass with scales `(3,5)`, default sentinel `7`, and `eta=1/16`. Its successive errors are approximately \(0.19174,0.05841,0.00126\), giving certified contraction and a nonempty terminal window despite convergence to 3.

This is compatible with the corrected finite-eligibility contract. A positive regression would make the remaining limitation especially clear and prevent future descriptions from overstating the filter. Current scope, low cost.

**I19 — Make the representation-free target selectable.** `models.py`, target/basis compatibility checks.

Neither π reference has `basis_scope="root"`. Selecting the explicitly supported `root`, `mahler` or `multiradix` candidate scopes therefore excludes both π representations from positive target evaluation.

Consider distinguishing the underlying real target from its BBP and period-integral adapters when revisiting domain handling under D23. This would improve the operation-first workflow without increasing the agreed gallery count. Current scope, modest interface cost.

**I20 — Validate projected fields before JSON escaping.** `tools/query_obstructions.py`, `main`, JSON output branch.

The dedicated index validator examines unescaped projection fields, but ordinary JSON rendering applies its final lexical guard after `json.dumps` with default ASCII escaping. A future literal `π` in curated projection text would appear as `\u03c0` at that stage.

The existing validation command catches that example. Applying the same field-level check during normal rendering would provide inexpensive defense against bypassing validation during editing. Retain mandatory manual semantic inspection.

# 4. Open questions or missing evidence

## Resolved prior questions

- **Q2** — The exact four-generation, six-offspring double replay and timing-independent comparison remain present.
- **Q4–Q6** — The challenged provenance classifications, revised 15-entry gallery contract and irrational-real exponent convention retain their corrections.
- **Q7** — Direct compilation of the recorded bytes addresses stale main-module bytecode. D17 identifies a separate compiler-flag discrepancy.
- **Q8** — The upward-rounded \(7.103206\) ceiling resolves the numerical truncation concern.

## Remaining prior questions

**Q1 — Independent checkout identity.** The read-only inspection request returned `code-mode host is disabled`. I did not retry through another interface. I reviewed the complete inline packet. Confirmation of the staged hash, byte count, branch, baseline, guide revisions and protected-file exclusions remains caller evidence.

**Q3 — Live optional adapters.** The strict two-phase SAT mock and false-`unsat` fallback tests remain useful evidence. Live GP and Z3 behavior remains unverified. The existing qualification is appropriate, and live comparison may remain deferred until the binaries are locally available.

**Q9 — Binary Tribonacci provenance.** The revised JSON and constant-blind projection now distinguish the two constructions, identify the coding, and qualify the complexity formula at \(m=1\). This resolves the attribution ambiguity.

Independent verification of the exact complexity and exponent claims against `docs/m4-line2-toy-a2-carlitz.md` §3.3 remains unavailable. The smallest remaining check is a supervisor-supplied excerpt confirming those precise claims for the stated coding. The current tests establish textual agreement between the projections and expected strings.

## New question

**Q10 — Exact finite-anchor witness confirmation.** `models.py`, `evaluate_padic_shadow_profile`, anchor 2, `actual_pi_bbp`.

Have the supervisor retain the exact `near_collisions` and `total_pairs` fields for this row and compare them with the D19 reconstruction. This directly determines the proper all-anchor boundary regression. The current tests check anchor geometry and selected control counts but omit this target count.

This confirmation affects acceptance of the dispersion contract.

# 5. Tooling investment summary and coverage

## Investment decisions

The following benefits are qualitative estimates. Comparative proof productivity remains unmeasured.

| Priority | Multiplier | Decision | Evidence and tradeoff |
|---|---|---|---|
| 1 | **1 — Countermodel harness** | **Revise before adoption** | D19, D23, Q10. Highest credible recurring screening value over ad hoc scripts. Incorrect automatic verdicts can prematurely retire valid routes. |
| 2 | **3 — Obstruction index** | **Adopt with provenance qualification** | D21 resolved, I14–I15 implemented, I20 and Q9. Strong retrieval advantage over repeated historical searches. Maintaining duplicate projections creates recurring editorial cost. |
| 3 | **5A — Arithmetic oracles** | **Retain core, qualify adapters** | D5 resolved, D10, Q3. Reusable exact arithmetic substantially improves auditability over disposable calculations. Transport and backend qualification require continued maintenance. |
| 4 | **4 — Operation-first retrieval** | **Pilot** | I15, I19–I20. Low implementation cost. Comparative benefit over a purely abstract prompt remains unknown. |
| 5 | **6 — Lean weakening** | **Pilot after harness correction** | D19, D23, I17. Low setup cost and useful discrimination of conditional hypotheses. Mathematical applicability remains essential. |
| 6 | **2 — Evolutionary search** | **Defer routine adoption** | D17, D24, I1, I18. Highest engineering burden. The supplied finite-scale pilot favors simpler random proposals. |

Multiplier 5B remains appropriately deferred.

**Highest-value immediate action** — Resolve D19/Q10 using the existing exact anchor-2 diagnostic, alongside D23’s function-field regression. Both directly test whether the harness’s automated decisions have their intended mathematical meaning.

## Mathematical obligation coverage

| Obligation | Static assessment | Downstream significance |
|---|---|---|
| BBP and affine enclosures | Conservative remainder bound and negative-multiplier endpoint reversal are sound | Certified finite errors |
| Rational period integration | Even/odd decomposition, \(J_r\) recurrence and logarithmic coefficient convention are consistent | Sampled symbolic identities |
| Padé and multiplicative order | Normalized equations, consistent singular cases and candidate-order minimality checks are coherent | Finite algebraic diagnostics |
| Partial-fraction heights | The displayed decompositions support the revised target and twist heights | Restricted countermodel applicability |
| Circular collision geometry | Inclusive point-distance calculation and \(1/15\) asymptotic Turán bound are sound | D19 concerns the stronger target-specific contract |
| Contraction and preperiod scanning | Three-valued enclosure comparisons correctly distinguish certified failure and uncertainty | Finite candidate eligibility |
| All-scale nonvanishing, cancellation, convergence and dispersion | Explicitly retained as open obligations | Required for a subsequent mathematical bridge |
| Universal hexadecimal visitation of π | Open | No finite computational receipt or conditional weakening establishes the conjecture |

## Verification record and limitations

I read and applied all three guides in full as supplied.

| Guide | Supplied SHA-256 prefix |
|---|---|
| `AGENTS.md` | `aa0b5e94a46b` |
| `docs/gemini-review.md` | `aa856abbedc3` |
| `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` | `01bfcae91c73` |

**Independent reviewer checks** included static inspection of all supplied changed files, historical findings and dispositions, mathematical reconstruction, counterexamples, domain applicability, compiler semantics, subprocess control flow, numerical uncertainty, serialization boundaries, clean-room projections, dependency changes, regression coverage and pilot interpretation.

**Caller receipts** included successful locked synchronization, offline tests, documentation and index validation, compact output counts, anchor-3 diagnostics and Git checks. I did not independently execute those checks.

The supplied diff contains no changes to protected Lean sources, pins, CI workflow or active sibling-worktree records. Independent inspection of the live checkout and unchanged mathematical sources was unavailable.

I made no file edits or Git mutations, ran no builds or probes, contacted no network services, installed no packages and launched no agents.

**Acceptance disposition — blocked.** Three prior defects retain narrower outstanding issues, and two new defects are identified. D19 and D23 are the highest-priority correctness failures. The remaining confirmed defects require disposition and substantive repairs require focused independent re-review.
~~~~~

#### Caller Dispositions on Pass 6 Findings (`D10`, `D17`, `D19`, `D23`, `D24`, `I1`, `I17–I20`, `Q1`, `Q3`, `Q9`, `Q10`)

- **D17, D19, D23, D24, I18, I19, I20, Q10:** Implemented after Pass 6 and confirmed resolved in Pass 7 (`D17`: `dont_inherit=True` across both compilers + runtime annotation parity test; `D19`/`Q10`: exact finite-anchor witness ratios consumed on universal `all_anchors_from_r_min` contracts and non-refuting on `cofinal_anchors`, confirming `10/105 = 2/21` at $r = 2$ and `9787/75855` at $r = 3$ on `actual_pi_bbp`; `D23`/`I19`: symmetric `math_domain` separation and representation-free real scope selectability; `D24`: $O(1)$-memory nonzero coefficient sampler; `I18`: `(n, 3n + 1)` sentinel-limitation regression; `I20`: unescaped field-level lexical guard before `json.dumps`).
- **D10 (remaining `c_log2` formatting branch):** Narrowed in Pass 7 and completed in §4.7 below.
- **I1 & I17 — Acknowledged & Deferred:** Retained the deferred Scout `(S1)` held-out study (`I1`) and later $\tau_{\mathrm{TM}}$ 16th gallery extension (`I17`).
- **Q1 & Q3 — Confirmed & Deferred (Q3):** Preserved caller checkout attestation (`Q1`) and optional live `gp`/`z3` binary qualification (`Q3`).
- **Q9 (Supervisor provenance excerpt for binary Tribonacci complexity and exponent, revised per `D28`) — Confirmed:** Verbatim table row from unchanged `docs/m4-line2-toy-a2-carlitz.md` §3.3 (line 248): `| **Binary Tribonacci projection** ($0 \mapsto 01, 1 \mapsto 02, 2 \mapsto 0$, $2 \mapsto 0$) | Yes (irrational 1-density $1/\tau^2 \notin \mathbb{Q}$) | **Yes** (both parities i.o.) | $\mu \approx 2.217 < 3$ | **$p(k) = 2k - 1 = O(k)$**, zero 11s forever |`. At length $m = 1$, the ternary alphabet $\{0, 1, 2\}$ has $3$ length-1 factors (`0`, `1`, `2`), and projecting $2 \mapsto 0$ identifies `0` and `2`, collapsing **one** pair to leave $p(1) = 2$ binary factors (`0`, `1`). For $m \ge 2$, the general projected complexity formula $p(m) = 2m - 1$ (and permanent omission of `11`) is attributed directly to the supplied source statement in unchanged `docs/m4-line2-toy-a2-carlitz.md` §3.3 (line 248), with a $35{,}890$-bit projected prefix check (`0` occurrences of `11`, `p(1) = 2`, and `p(m) = 2m - 1` for $m = 2 \dots 15$) supplied strictly as finite corroboration rather than an all-length combinatorial proof.

---

### 4.7 Pass 7 — Recheck Review (`session id: 01a2b141-0dc9-7642-8c11-eb962ecf1d74`)

- **Reviewer model & invocation:** Fresh, uninvolved `gpt-6.3-astra` via `codex exec -m gpt-6.3-astra --disable code_mode_host --web-search disabled --no-subagents --no-read-memories --ephemeral -s read-only` (`4m42s`, `202,329` tokens, exit `0`).
- **Reviewed scope & hashes:** 22 staged files against baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a` (`/tmp/pi-multipliers-phase12-review-pass7/diff.patch`, `656,124` bytes, SHA-256 `56164e240cb8bd454f748d1101fd502f5e5773fd6e486e8eae0e42236e2cf81f`; inline packet `/tmp/pi-multipliers-phase12-review-pass7/review_packet.md`, `719,686` bytes, SHA-256 `36b695dfaa475d4b0695da2d94e904d6ac0662e88769b54289fc697d58db1fad`).

#### Verbatim Pass 7 Reviewer Response

~~~~~text
# 1. Brief verdict

**Changes required before acceptance.**

The revision addresses the principal Pass 6 examples, including the exact anchor-2 counterexample, symmetric mathematical-domain separation, compilation flags, and constant-memory coefficient sampling.

The most consequential remaining issue is **Gate 0 verdict reliability**. When a countermodel is selected as the target, the evaluator can suppress an established counterexample on the actual π reference and return `PASS`. Two additional implementation paths compromise the claimed bounded, replayable evaluation contract.

The exact-arithmetic core and obstruction index have credible research utility. The evolutionary pilot provides operational evidence and supports continued deferral of routine MAP-Elites adoption.

**Reviewed revision** — All 22 supplied staged-file diffs on `meta/process`, supplied baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a`, patch SHA-256 `56164e240cb8bd454f748d1101fd502f5e5773fd6e486e8eae0e42236e2cf81f`, 656,124 bytes. Independent checkout verification remains unavailable.

No mathematical progress on `V`, `Hπ`, M4 or `PiHexadecimalDisjunctivity` is established.

# 2. Defects

All findings concern the current task. Confidence in the identified control-flow failures is high. Proposed repairs and regression checks are untested.

## Resolved prior defects

| ID | Assessment |
|---|---|
| D1–D4 | The challenged property classifications, Cantor split, coefficient-height definitions, collapse quantifiers and sampled-scale obligations retain their corrections. |
| D5–D9 | The previously identified deadline boundaries, lexical examples, mathematical qualifications, rejection evidence and exact-oracle examples remain repaired. D27 identifies a separate subprocess failure path. |
| D11–D16 | The exponent probe, SMT verification threshold, shared proposal domain, De Morgan identities, affine-target forwarding and previously challenged target restrictions remain repaired. |
| D17 | Both compilation paths use `dont_inherit=True` on the hashed source bytes. The annotation-dependent regression directly exercises the previous discrepancy. |
| D18 | Both archimedean exponent predicates remain inapplicable on Laurent series. |
| D19 | Universal contracts now consume recorded finite witnesses. Cofinal contracts correctly disregard finite witnesses. The revised Turán commentary and boundary tests are consistent. |
| D20–D22 | Three-valued numerical certification, the second-set dimension hypothesis and the recorded collision geometry retain their corrections. |
| D23 | The real-versus-Laurent automatic-rejection defect is repaired in both directions. D26 identifies a narrower target-scope inconsistency. |
| D24 | The direct nonzero coefficient sampler correctly reproduces the ordered domain of the former list without materializing it. |

## Remaining prior defect

### D10 — Medium · Large coefficients can still prevent mathematical rejection receipts

**Location** — `tools/evo_search/evaluator.py`, `evaluate_period_candidate`, nonzero logarithmic-coefficient rejection branch.

The requested worker-argument, margin, configuration and candidate serialization corrections are present.

The evaluator still constructs its rejection message using ordinary decimal conversion.

```python
f"Eligibility failure: nonzero log(2) period contamination C_log2={c_log2} at scale n={n}"
```

Consider this valid candidate.

```python
PeriodIntegralCandidate(
    candidate_id="large_log2",
    kernel_family="dalzell_power4",
    a_slope=1, a_offset=0,
    b_slope=0, b_offset=0,
    denom_slope=0, denom_offset=2,
    weight_even_coeffs=(1, 1 << 15000),
)
```

At \(n=1\), write \(M=2^{15000}\) and substitute \(t=x^2\). The odd numerator contribution gives

\[
-2\int_0^1\frac{t^2(1+Mt)}{1+t}\,dt.
\]

Its logarithmic coefficient is therefore

\[
C_{\log 2}=-2(1-M)=2(M-1).
\]

This integer exceeds the default 4,300-digit conversion limit. Although the oracle receipt formats it safely, the rejection message subsequently attempts ordinary decimal conversion outside the integration exception handler.

**Consequence** — A low-degree candidate with an explicitly supported large coefficient can terminate evaluation without producing its mathematical rejection record.

**Repair** — Use `format_exact_rational(c_log2)` in the rejection message. Exercise the complete evaluation and archive-serialization path with this candidate, expecting `STATUS_GATE0_REJECTED` and a replayable nonzero logarithmic coefficient.

The new large-coefficient regression currently exercises candidate serialization alone.

## New defects

### D25 — High · Selecting a different target suppresses a genuine π counterexample

**Location** — `tools/gate_harness/models.py`, `evaluate_gate0_predicate`, approximately lines 1450–1500.

The evaluator excludes every same-domain `target_reference` from counterexample classification.

```python
or (
    spec.gate0_class == GATE0_TARGET_REFERENCE
    and spec.math_domain == target_spec.math_domain
)
```

This is consequential now that the evaluator accepts any gallery member as the target and has exact finite-anchor witnesses on π.

Consider the following supported invocation.

```python
evaluate_gate0_predicate(
    "reference_counterexample",
    lambda s: s.model_id in ("actual_pi_bbp", "twist_RB"),
    target_model_id="twist_RB",
    candidate_basis_scope="bbp",
    target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
    conclusion_params={
        **DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS,
        "anchor_r_min": 3,
        "max_near_collision_ratio": Fraction(9600, 75855),
    },
)
```

The supplied gallery gives the following exact classifications.

| Model | Anchor-3 ratio | Resolved conclusion |
|---|---:|---|
| `twist_RB` | \(9513/75855\) | Open |
| `actual_pi_bbp` | \(9787/75855\) | Established false |

The threshold exceeds the Turán floor. The twist’s finite collapse certificate ends at anchor 2.

The predicate is established true on both models. Nevertheless, the evaluator skips the actual π counterexample because of its reference tag. No other model triggers, so the verdict reaches `PASS`.

The resulting receipt can simultaneously contain an established-true premise and established-false conclusion in `evaluations`, alongside a positive verdict.

**Repair** — Determine counterexample eligibility relative to the selected target. Exclude the selected model itself and genuine equivalent representations where appropriate. A same-domain reference with a demonstrated contradiction must either refute the implication or receive an explicit, justified exclusion.

Alternatively, restrict selectable targets to the intended reference roles and document that limitation.

Add the regression above and check that every positive receipt is consistent with its included, applicable premise/conclusion rows.

**Priority** — Highest. This directly affects research-route retirement decisions.

### D26 — Medium · A real root model can pass under the Carlitz-only target scope

**Location** — `models.py`, `evaluate_gate0_predicate`, target compatibility and per-model filtering.

The new representation-free real scopes correctly permit both π adapters.

The remaining adapter-specific branch still permits a `root` target under `carlitz`.

```python
target_scope_incompatible = target_spec.basis_scope not in (
    "root", candidate_basis_scope
)
```

For example:

```python
evaluate_gate0_predicate(
    "real_target_under_carlitz",
    lambda s: s.prop("mahler_s_number"),
    target_model_id="cantor_typical_existence",
    candidate_basis_scope="carlitz",
    target_conclusion=CONCLUSION_NON_2_AUTOMATIC,
)
```

The selected Cantor target is an archimedean real with an established true premise and conclusion. Its `root` tag passes the compatibility condition. The Carlitz model's Mahler S-number predicate is inapplicable. The other root controls supply no established counterexample.

The function therefore reaches `PASS` for a real target under the purported function-field-only scope.

**Repair** — Require the Laurent mathematical domain for `carlitz` target selection. Retain the root-model exception only where it is mathematically compatible with the selected frame. Add a negative target/scope regression alongside the Christol tests.

### D27 — Medium · Subprocess launch failures escape structured evaluation accounting

**Location** — `tools/evo_search/evaluator.py`, `evaluate_script_candidate_isolated`, approximately lines 1320–1390. `tools/gate_harness/oracles.py`, `run_bounded_subprocess`.

The isolated evaluator catches `subprocess.TimeoutExpired` and `OracleResourceLimitError` around subprocess execution. It does not catch `OSError` from `subprocess.Popen`.

This matters for the new large-rational transport. Hexadecimal formatting avoids Python's decimal conversion limit, but explicit affine overrides and margins still travel through command-line arguments subject to OS argument-size limits.

A sufficiently large valid affine denominator can therefore cause `E2BIG` during process creation. Ordinary launch failures such as exhausted file descriptors have the same accounting problem.

**Consequence** — The exported evaluator can raise instead of returning a structured infrastructure outcome. The parent cannot archive the failure consistently through the advertised interface.

**Repair** — Convert launch `OSError` failures into structured evaluation results retaining the candidate specification and evaluation context. Classify argument-size exhaustion explicitly. An alternative for large supported parameters is a framed input payload carrying both configuration and source bytes.

A mocked `Popen` raising `OSError(errno.E2BIG, ...)` would provide a small deterministic regression.

### D28 — Low · The Q9 disposition contains an incorrect factor-count explanation

**Location** — `docs/codex-reports/2026-12-25-research-multipliers-implementation.md`, §4.6, final Q9 disposition.

The disposition states that mapping ternary symbol `2` to `0` “collapses zero pairs at \(m=1\).”

At length one, the three ternary factors are \(0,1,2\). The projection identifies \(0\) and \(2\), reducing the factor count from three to two. Exactly one identification occurs.

Furthermore, the fact that every `1` and `2` is flanked by `0` does not alone establish the claimed exact number of identifications at every larger length. That requires additional structure of the Tribonacci language.

**Repair** — Correct the length-one count. Attribute the general complexity formula to the supplied source statement, with the finite prefix check explicitly identified as corroboration. Retain a separate all-length proof only if its missing combinatorial argument is supplied.

This finding concerns the explanation in the current disposition. It does not establish that the projected complexity formula itself is false.

# 3. Nonblocking improvements

## Resolved prior improvements

| ID | Assessment |
|---|---|
| I2–I16 | The previously reviewed ranking, dependency restraint, weakening protocol, schema checks, status helpers, binary qualifications, geometry, seed normalization and configuration improvements remain substantially implemented. |
| I18 | The passing `(3,5,7)` impostor regression demonstrates the finite sentinel limitation while retaining the analytic obligations. |
| I19 | Both real π representations are selectable under `root`, `mahler` and `multiradix`. |
| I20 | The JSON rendering path now checks unescaped field values before ASCII escaping. The literal Unicode regression exercises the intended failure. |

## Remaining prior improvements

**I1 — Comparative effectiveness study.** Implementation report §2 and `tools/evo_search/loop.py`.

The sampled-signature interpretation is now explicit. Retain the deferred Scout S1 comparison using genuinely unseen scales, infrastructure and inconclusive outcomes, elapsed time, and human review effort.

The supplied matched-count pilot favors random proposals on both recorded discriminators. The sentinel participates in selection and cannot independently establish generalization.

**I17 — Separate sharp Thue–Morse control.** `models.py`, `thue_morse_tau_prefix`.

The existing deferral remains appropriate under the 15-entry contract. Reconsider a separate selectable control when screening proposed improvements to the interior-visitation threshold.

## New improvements

**I21 — Reconcile every hard-coded finite witness with executable arithmetic.** `models.py`, `build_model_gallery`, `evaluate_padic_shadow_profile`, and `tests/test_gate_harness.py`.

There are six models with new finite-anchor ratio tables. The profile evaluates five, omitting `twist_pow3`, while the comprehensive exact-count regression checks `actual_pi_bbp`.

A table-driven comparison of all 18 stored ratios against independently computed shadow counts would reduce the risk of transcription errors affecting automatic rejection. The existing functions suffice. This is a modest current-scope test investment, subject to Q11.

**I22 — Extend clean-room defenses to common executable and TeX notation.** `tools/query_obstructions.py:47–86`.

The requested existing fixtures are covered. Additional individually recognizable forms such as `16**n`, `R_{B}` and `A_{*}` escape the current patterns. These are plausible future inputs in mixed Python and mathematical documentation.

Add isolated negative fixtures where the intended lexical policy includes these forms. Preserve manual semantic inspection. The current curated projections appear free from these particular leaks.

**I23 — Clarify skipped optional-backend provenance.** `oracles.py`, `continued_fraction_convergents`.

When `prefer_gp=True` and the rational exceeds the 8,192-bit GP routing threshold, the function uses Python directly while retaining `requested_backend="pari_gp"` and `fallback_used=False`.

An explicit skip reason or consistent fallback flag would distinguish deliberate size-based bypass from actual GP execution. Low implementation cost.

**I24 — Bound proposal construction before polynomial evaluation.** `tools/evo_search/loop.py`, `SearchConfig` and `sample_random_period_candidate`.

The D24 coefficient-domain allocation is repaired. A separate large `max_weight_terms` setting can still generate a very large raw coefficient list before the polynomial degree cap is consulted.

For example, `max_weight_terms=10**9` with the default degree cap permits a random draw averaging roughly 500 million coefficients, despite the overwhelming majority of those lengths exceeding the feasible degree.

Consider an explicit proposal-size bound or configuration compatibility rule. Preserve the declared comparison distribution when imposing any restriction. Current-scope defensive engineering, with no effect required on the default pilot.

**I25 — Distinguish unavailable growth estimates from zero growth.** `models.py`, `evaluate_approximant_family_gate1`.

The direct Gate 1 interface accepts a single scale, for which it reports zero empirical growth and false adjacent-Wronskian nonvanishing. Neither comparison has observations in that case. Repeated first and last scales also produce zero growth through the same branch.

Preserve single-scale diagnostics while reporting these comparison fields as unavailable. Validate strictly increasing positive scales for multi-scale comparisons. This would align direct diagnostics with the evolutionary configuration contract.

# 4. Open questions or missing evidence

## Resolved prior questions

- **Q2** — The specified four-generation, six-offspring double replay and timing-independent comparison remain present.
- **Q4–Q8** — The previously challenged classifications, gallery count, irrational-real domain convention, source-byte compilation and conservative numerical ceiling retain their corrections.
- **Q9** — The supplied source excerpt resolves the requested construction-specific attribution. D28 concerns the additional explanation in the new disposition.
- **Q10** — The supplied exact anchor-2 receipt and corresponding direct regression confirm \(10/105=2/21\). The anchor-3 receipt supplies the stronger finite witness for universal contracts beginning at anchor 1.

## Remaining prior questions

**Q1 — Independent checkout identity.** The host rejected my read-only shell inspection with `code-mode host is disabled`. I did not retry through another interface. The supplied inline patch and caller attestation establish the available review scope. The supervisor should retain confirmation of the final staged hash, byte count, baseline, guide revisions and protected-file exclusions.

**Q3 — Live optional adapters.** The strict two-phase SAT mock, false-`unsat` fallback and GP minimality tests supply useful adapter evidence. Live GP and Z3 compatibility remains unverified. The existing explicit qualification is appropriate. Live comparison can remain deferred until suitable binaries are locally available.

## New question

**Q11 — Provenance of the non-reference finite-anchor tables.** `models.py`, particularly `twist_pow3.finite_anchor_near_collision_ratios` and the anchor-3 entries for `twist_RB` and `wall_F`.

The new tables directly participate in automatic falsification. The supplied caller receipts explicitly confirm the π counts, but do not supply all non-reference counts. In particular, the public profile excludes `twist_pow3`.

The smallest investigation is the all-model comparison described in I21, retaining the exact numerator and denominator counts across anchors 1–3.

This affects acceptance of the claim that all stored finite witnesses are exact. No discrepancy in these particular counts has been established by this review.

# 5. Tooling investment summary and coverage

## Investment decisions

Expected benefits and costs remain qualitative. Comparative proof productivity has not been measured.

| Priority | Multiplier | Decision | Evidence and tradeoff |
|---|---|---|---|
| 1 | **1 — Countermodel harness** | **Revise before adoption** | D25–D26, I21, Q11. Highest credible recurring screening value over manual countermodel analysis. Incorrect positive verdicts can misdirect subsequent research. |
| 2 | **3 — Obstruction index** | **Adopt after record correction** | D28, I22. Substantial retrieval benefit over repeated historical searches. Maintaining parallel projections creates recurring editorial cost. |
| 3 | **5A — Arithmetic oracles** | **Retain core, qualify adapters** | D10, D27, I23, Q3. Reusable exact arithmetic and canonical inputs offer credible auditability benefits over disposable scripts. |
| 4 | **4 — Operation-first retrieval** | **Pilot** | I19–I20 implemented, I22. Low implementation cost. Comparative advantage over an abstract prompt without index context remains unknown. |
| 5 | **6 — Lean weakening** | **Pilot after harness correction** | D25–D26, I17. Low setup cost and a useful method for isolating conditional sufficiency boundaries. |
| 6 | **2 — Evolutionary search** | **Defer routine adoption** | D10, D27, I1, I24–I25. Highest maintenance burden. Simpler random proposals currently perform better on the supplied finite-scale comparison. |

Multiplier 5B remains appropriately deferred.

**Highest-value immediate action** — Address D25 and reconcile the finite-witness tables under I21/Q11. These directly test the mathematical reliability of automated falsification.

## Mathematical obligation coverage

| Obligation | Static assessment | Downstream significance |
|---|---|---|
| BBP and affine enclosures | Conservative rational remainder and negative-multiplier endpoint reversal are consistent | Certified finite approximation errors |
| Rational period integration | Even/odd decomposition, \(J_r\) recurrence, logarithmic residue and sign convention are consistent | Sampled symbolic identities, subject to D10 receipt handling |
| Padé and multiplicative order | Normalized equations, consistent singular systems and order minimality checks are coherent | Finite algebraic diagnostics |
| Partial-fraction heights | The displayed decompositions support the target and twist heights | Restricted countermodel applicability |
| Circular collision geometry | Inclusive distance, Turán floor, target-specific finite witnesses and quantifier distinction are sound | D25 affects how established contradictions are consumed |
| Numerical eligibility | Three-valued contraction and adaptive preperiod checks retain the earlier improvements | Finite candidate screening |
| All-scale nonvanishing, cancellation, convergence and dispersion | Explicitly retained as open obligations | Required for a subsequent mathematical bridge |
| Universal hexadecimal visitation of π | Open | No finite computational receipt or conditional weakening establishes the conjecture |

The operation-first template's binary qualifications and two-step re-grounding are appropriate. The disposable Lean protocol preserves the distinction between checking conditional sufficiency, auditing axioms and establishing actual premise satisfaction.

## Verification record and limitations

I read and applied all three supplied guides in full.

| Guide | Supplied SHA-256 prefix |
|---|---|
| `AGENTS.md` | `aa0b5e94a46b` |
| `docs/gemini-review.md` | `aa856abbedc3` |
| `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` | `01bfcae91c73` |

**Independent reviewer checks** included static inspection of the complete supplied patch, prior findings and dispositions, mathematical reconstruction, counterexamples, target-selection logic, subprocess control flow, serialization boundaries, clean-room projections, dependency changes, test coverage and comparative pilot interpretation.

**Caller receipts** included successful locked synchronization, offline unit tests, documentation and obstruction validation, compact-output counts, exact π anchor diagnostics and Git exclusion checks. I did not independently execute those checks.

The supplied patch contains no changes to the protected Lean files, pins, CI workflow or active sibling-worktree records. Live checkout inspection, independent inspection of unchanged mathematical sources and external publication verification were unavailable.

I made no file edits or Git mutations, ran no builds or probes, contacted no network services, installed no packages and launched no agents.

**Acceptance disposition — blocked.** Four Pass 6 defects are resolved, D10 retains a narrower failure, and four new defects are identified. D25 is the highest-priority correctness issue. Q11 requires supporting evidence for the complete finite-witness claim. Substantive repairs require focused independent re-review before acceptance.
~~~~~

#### Caller Dispositions on Pass 7 Findings (`D10`, `D25–D28`, `I1`, `I17`, `I21–I25`, `Q1`, `Q3`, `Q11`)

- **D25 (High — Target-relative counterexample classification across non-target same-domain reference models) — Implemented:** Updated `evaluate_gate0_predicate` (`tools/gate_harness/models.py`) so only `model_id == target_model_id` is skipped from countermodel evaluation, and any in-scope same-domain model (`model_id != target_model_id`) with `premise_status == established_true` and `conclusion_status == established_false`—including a `GATE0_TARGET_REFERENCE` model (`actual_pi_bbp` or `dalzell_lucas_pi`) when another model such as `twist_RB` is selected as `target_model_id`—triggers an immediate refutation (`REJECTED_TARGET_COUNTEREXAMPLE` for non-BBP-frame conclusions, or `REJECTED_FRAME_COUNTERMODEL` for BBP-frame-only conclusions), while sibling $\pi$ reference adapters without a demonstrated contradiction avoid emitting spurious unresolved/inapplicable countermodel warnings against $\pi$. Added the exact `twist_RB` vs. `actual_pi_bbp` anchor-3 regression (`9513/75855 < 9600/75855 < 9787/75855`) plus a `15 x 6 x 7` global positive-receipt consistency check verifying that no `survives_gate0` receipt across all gallery targets, conclusions, and candidate basis scopes ever leaves an included same-domain `(established_true, established_false)` row unrefuted in `tests/test_gate_harness.py`.
- **D26 (Medium — Require Laurent mathematical domain under `carlitz` target scope, disposition wording aligned per `D32`) — Implemented:** Tightened `target_scope_incompatible` in `evaluate_gate0_predicate` (`tools/gate_harness/models.py`) so `candidate_basis_scope == "carlitz"` requires `target_spec.math_domain == MATH_DOMAIN_POSITIVE_CHAR_LAURENT` and `target_spec.basis_scope == "carlitz"`, while real scopes (`bbp`, `pade`, `root`, `mahler`, `multiradix`) require `target_spec.math_domain == MATH_DOMAIN_REAL`. Added the exact `cantor_typical_existence` under `candidate_basis_scope="carlitz"` negative regression (`INCOMPATIBLE_TARGET_BASIS_SCOPE`, `survives_gate0 = False`) alongside the positive `carlitz_fq_laurent` test in `tests/test_gate_harness.py`.
- **D10 (Medium — `format_exact_rational(c_log2)` in nonzero logarithmic-contamination rejection messages and full evaluation/archive regression) — Implemented (further completed in §4.8):** Replaced `f"... C_log2={c_log2} ..."` with `f"... C_log2={format_exact_rational(c_log2)} ..."` in `evaluate_period_candidate` (`tools/evo_search/evaluator.py`), and added the full `evaluate_period_candidate` + JSON archive serialization/replay regression on `weight_even_coeffs=(1, 1 << 15000)` (`STATUS_GATE0_REJECTED` with hex-encoded `c_log2 = 2 * ((1 << 15000) - 1)`) in `tests/test_evo_search.py`.
- **D27 (Medium — `stdin`-framed worker configuration transport and structured subprocess launch `OSError` accounting) — Implemented:** Updated `evaluate_script_candidate_isolated` (`tools/evo_search/evaluator.py`) to frame all worker configuration parameters (`scales`, `sentinel_scale`, `eta`, `word_depth`, `target_r`, `target_s`, `cpu_seconds`, `memory_mb`) as a single UTF-8 JSON header line on nonblocking `stdin` immediately preceding `raw_bytes`—keeping `argv` fixed-size (`[sys.executable, "-B", "-c", worker_code]`) regardless of rational parameter bit-length—and wrapped `run_bounded_subprocess` in `except OSError as exc:` classifying `E2BIG`, `ENOMEM`, `EAGAIN`, `EMFILE`, and `ENFILE` as `STATUS_RESOURCE_LIMIT` and other launch `OSError`s (such as `ENOENT`) as `STATUS_EXECUTION_ERROR` while preserving `candidate_spec` and `evaluation_context`. Added both a live `target_s = Fraction(1, 1 << 4500000)` (`> 1.12` MB hex string exceeding macOS `ARG_MAX`) subprocess round-trip test and mocked `Popen` `E2BIG` / `ENOENT` regressions in `tests/test_evo_search.py`.
- **D28 (Low — Corrected `m = 1` identification count and source attribution in §4.6 `Q9` disposition) — Implemented:** Updated §4.6 (`Q9`) above so length $m = 1$ explicitly records that mapping ternary `2 -> 0` identifies `0` and `2` among $\{0, 1, 2\}$ (collapsing **one** pair from $3$ down to $p(1) = 2$), and attributed $p(m) = 2m - 1$ for $m \ge 2$ directly to unchanged `docs/m4-line2-toy-a2-carlitz.md` §3.3 (line 248) with the $35{,}890$-bit prefix check explicitly labeled as finite corroboration.
- **I21 & Q11 (Executable reconciliation and exact counts for all 18 finite-anchor witness ratios across all 6 Wall-C models) — Implemented & Confirmed:** Added `"twist_pow3"` to `evaluate_padic_shadow_profile` (`tools/gate_harness/models.py`) and added a table-driven reconciliation block in `test_d3_d11_i6_q4_table_driven_visitation_combinators_and_provenance` (`tests/test_gate_harness.py`) asserting that all 18 stored `(near_collisions, total_pairs)` ratios across all 6 Wall-C models and anchors $r \in \{1, 2, 3\}$ match the independently computed $H = 16$ circular-distance shadow counts identically:

| Model (`model_id`) | `r = 1` (`N_1 = 3, L_1 = 2`, `v_5 = -3`) | `r = 2` (`N_2 = 78, L_2 = 15`, `v_5 = -43`) | `r = 3` (`N_3 = 1953, L_3 = 390`, `v_5 = -982`) |
| --- | --- | --- | --- |
| `actual_pi_bbp` | `0 / 1 = 0` (`2/16` cells) | `10 / 105 = 2 / 21` (`11/16` cells) | `9787 / 75855` (`16/16` cells) |
| `null_4C` | `1 / 1 = 1` (`1/16` cells) | `105 / 105 = 1` (`1/16` cells) | `75855 / 75855 = 1` (`1/16` cells) |
| `wall_F` | `0 / 1 = 0` (`2/16` cells) | `30 / 105 = 2 / 7` (`3/16` cells) | `25155 / 75855 = 129 / 389` (`3/16` cells) |
| `tele_star` | `0 / 1 = 0` (`2/16` cells) | `105 / 105 = 1` (`1/16` cells) | `75855 / 75855 = 1` (`1/16` cells) |
| `twist_RB` | `1 / 1 = 1` (`1/16` cells) | `105 / 105 = 1` (`1/16` cells) | `9513 / 75855 = 3171 / 25285` (`16/16` cells) |
| `twist_pow3` | `1 / 1 = 1` (`1/16` cells) | `105 / 105 = 1` (`1/16` cells) | `9361 / 75855` (`16/16` cells) |

- **I22 (Extend lexical clean-room guards to `16**n`, `R_{B}`, and `A_{*}`, declaration names aligned per `D32`) — Implemented:** Extended `_SHARED_BBP_FRAME_PATTERN` (`CLEAN_ROOM_FORBIDDEN_BBP_RE`) and `CONSTANT_BLIND_FORBIDDEN_RE` (`tools/query_obstructions.py`) to catch `16**n` / `16 ** n`, `R_{B}`, and `A_{*}`, verified by isolated negative fixtures in `tests/test_obstructions_index.py` (while keeping manual semantic review mandatory).
- **I23 (Clarify skipped optional Pari/GP provenance above `8,192` bits) — Implemented:** Set `fallback_used = True` and `"backend_routing_note": "bypassed_pari_gp_input_exceeds_8192_bits"` in `continued_fraction_convergents` (`tools/gate_harness/oracles.py`) whenever `prefer_gp=True` bypasses Pari/GP due to input bit-length, verified in `tests/test_gate_harness.py`.
- **I24 (Bound `max_weight_terms` compatibly with `max_poly_degree` in `SearchConfig`) — Implemented:** Added `max_weight_terms <= max(4096, (max_poly_degree // 2) + 2)` validation in `SearchConfig.__post_init__` (`tools/evo_search/loop.py`), preventing unbounded raw coefficient list allocations before polynomial degree checks while leaving the default pilot (`max_weight_terms = 4 <= 4096`) and shared-box distribution completely unchanged; verified in `tests/test_evo_search.py`.
- **I25 (Distinguish unavailable single-scale growth/Wronskian comparisons from zero/false and enforce strictly increasing positive scales) — Implemented:** Updated `evaluate_approximant_family_gate1` (`tools/gate_harness/models.py`) and `format_markdown_receipt` (`tools/gate_harness/cli.py`) to validate strictly increasing positive integer `scales` and report `all_adjacent_wronskians_nonzero = None` and `empirical_window_growth_slack_delta = None` (`"n/a"` in Markdown) when `len(scales) == 1`; verified in `tests/test_gate_harness.py`.
- **I1, I17, Q1, Q3 — Acknowledged & Preserved:** Retained the deferred Scout `(S1)` held-out comparison (`I1`), deferred separate $\tau_{\mathrm{TM}}$ 16th gallery control (`I17`), caller checkout attestation (`Q1`), and optional live `gp`/`z3` binary qualification (`Q3`).

---

### 4.8 Pass 8 — Recheck Review (`session id: 01a2b157-2081-71d1-9b32-8442731fd9c2`)

- **Reviewer model & invocation:** Fresh, uninvolved `gpt-6.3-astra` via `codex exec -m gpt-6.3-astra --disable code_mode_host --web-search disabled --no-subagents --no-read-memories --ephemeral -s read-only` (`4m11s`, `211,428` tokens, exit `0`).
- **Reviewed scope & hashes:** 22 staged files against baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a` (`/tmp/pi-multipliers-phase12-review-pass8/diff.patch`, `701,372` bytes, SHA-256 `f67481c2312913a8c965c10682626c2e48954a576fab2ce5049ef149dbe07e10`; inline packet `/tmp/pi-multipliers-phase12-review-pass8/review_packet.md`, `766,142` bytes, SHA-256 `e411c1b772a43a951a7010b5376f7e2572fca52baf4dffed8ef8d4493d549899`).

#### Verbatim Pass 8 Reviewer Response

~~~~~text
## 1. Brief verdict

**Changes required before acceptance.**

The Pass 7 repairs address the five specific examples raised previously. The expanded 18-cell reconciliation also provides materially stronger evidence for the finite-anchor tables.

The most consequential remaining issue is **Gate 0 verdict reliability**. The gallery's own rational `wall_F` control supplies an asymptotic obstruction stronger than its executable certificate. Consequently, a mathematically false cofinal dispersion contract can receive `PASS`.

There are also narrower outstanding issues involving deadline accounting, parameter validation, serialization and documentation accuracy.

**Reviewed revision** — All 22 supplied staged-file diffs on `meta/process`, baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a`, supplied patch SHA-256 `f67481c2312913a8c965c10682626c2e48954a576fab2ce5049ef149dbe07e10`, 701,372 bytes.

The pilot establishes finite-scale operational evidence. No mathematical progress on `V`, `Hπ`, M4 or `PiHexadecimalDisjunctivity` is established.

## 2. Defects

All findings concern the current task. Proposed repairs and additional regressions are untested.

### Resolved prior defects

| ID | Assessment |
|---|---|
| D1–D9, D11–D24 | The previously identified examples retain their corrections. D30 identifies a separate deadline boundary. |
| D25 | The non-target reference exclusion is removed. The exact `twist_RB` versus `actual_pi_bbp` regression and positive-receipt consistency matrix are present. |
| D26 | The implementation requires the Laurent domain and Carlitz basis. The negative regression correctly expects `INCOMPATIBLE_TARGET_BASIS_SCOPE`. D32 concerns the disposition record. |
| D27 | Configuration and source travel over framed stdin. Launch `OSError` classification retains candidate identity and evaluation context. |
| D28 | The length-one identification count is corrected. The general complexity statement is attributed to the supplied source, with finite corroboration distinguished appropriately. |

### Remaining prior defect

#### D10 — Low · Large-integer serialization remains incomplete for accepted scale and configuration parameters

**Location** — `tools/evo_search/evaluator.py`, `evaluate_callable_candidate` and `_build_numerator_coeffs`. `tools/evo_search/loop.py`, `MapElitesArchive.to_dict`. `tools/gate_harness/oracles.py`, `continued_fraction_convergents`.

The specific large logarithmic-coefficient rejection is repaired. Its expected coefficient \(2(2^{15000}-1)\) agrees with the integral decomposition.

Other accepted integer parameters remain unformatted at public receipt boundaries. A small computational example is

```python
ev = evaluate_callable_candidate(
    "large_scale",
    "custom",
    lambda n: (1, 3),
    scales=(1, 1 << 15000),
)
```

The duplicate rejection requires only three evaluations of a constant pair. Its `evaluation_context` and `sampled_pairs` retain oversized bare scale integers. Standard `json.dumps(ev.to_dict())` can therefore exceed the default conversion limit.

Similarly, `continued_fraction_convergents(Fraction(1), max_terms=1 << 15000, prefer_gp=False)` terminates after one quotient but retains the unbounded `max_terms` integer in the receipt.

**Repair** — Apply the existing serialization policy consistently to accepted integer parameters, or define explicit supported bounds. Include the inexpensive duplicate-rejection regression.

**Confidence** — High. These are extreme parameter settings with limited impact on the default pilot.

### New defects

#### D29 — High · `wall_F` permits a provably false cofinal dispersion contract to pass

**Location** — `tools/gate_harness/models.py`, `_resolve_conclusion_status` and `build_model_gallery`, `wall_F.single_anchor_collapse_profile`.

Consider the supported invocation

```python
evaluate_gate0_predicate(
    "wall_F_cofinal",
    lambda s: s.model_id == "wall_F",
    target_model_id="wall_F",
    candidate_basis_scope="bbp",
    target_conclusion=CONCLUSION_UNIFORM_SINGLE_ANCHOR,
    conclusion_params={
        **DEFAULT_UNIFORM_SINGLE_ANCHOR_PARAMS,
        "quantifier": "cofinal_anchors",
        "max_near_collision_ratio": Fraction(3, 10),
    },
)
```

The evaluator reaches `PASS` with an open target conclusion.

- The threshold exceeds the universal Turán floor.
- The cofinal quantifier correctly disregards isolated finite witnesses.
- The stored eventual collision floor is \(30/105=2/7<3/10\).

However, the gallery itself records that the collision ratio tends to \(1/3\). That limit rules out the requested cofinal bound.

The limit follows independently from the displayed forcing and shadow construction. Write \(c=32/21\), \(N=N_r\), \(k=\lfloor N/2\rfloor\), and \(L=\lfloor N/5\rfloor\) for sufficiently large anchors. For each partial-fraction pole, the backward difference satisfies

\[
\left|\nabla^k\frac1{8m+j}\right|
=\frac{8^k k!}{\prod_{i=0}^{k}(8(m-i)+j)}.
\]

Applying this to the exponentially weighted tail gives

\[
\max_{0\le t<L}
16^t|R_{N,k}-16^Nc|
=
O\!\left(
\frac{16^L(16/15)^k}
{N\binom Nk}
\right)
=o(1),
\]

since \(16^{1/5}\sqrt{16/15}<2\).

The target orbit cycles through \(11/21,8/21,2/21\). Its minimum distinct circular separation is \(3/21>1/16\). Consequently, sufficiently late shadow windows have near-collisions exactly within the three residue classes of shift indices modulo 3. Their normalized pair count tends to \(1/3\).

Thus every sufficiently large anchor violates the \(3/10\) ceiling.

**Consequence** — A known rational control receives a positive verdict for a false cofinal proposition. The exhaustive target/scope test cannot detect this because it trusts the resolved conclusion metadata.

**Repair** — Add an asymptotic collision lower-limit certificate, with its mathematical justification, separate from the uniform finite-start floor. Reject thresholds strictly below the certified lower limit under either quantifier. Preserve the distinction at equality. Add the invocation above and an all-anchor regression beginning after anchor 3.

**Confidence** — High in the counterexample and limiting calculation. The proposed implementation remains untested.

#### D30 — Medium · Framing time is added back to the isolated worker's allowance

**Location** — `tools/evo_search/evaluator.py`, `evaluate_script_candidate_isolated`, between `remaining_before_spawn` and `run_bounded_subprocess`.

The parent calculates its remaining allowance before constructing and encoding the JSON header and concatenating the source bytes. It then passes that unchanged allowance to `run_bounded_subprocess`, which starts a new relative timer.

The new transport explicitly supports megabyte-scale rational parameters. Formatting, JSON encoding and buffer construction therefore need not be negligible.

If 0.2 seconds remain before framing and framing consumes 0.3 seconds, the worker can still be launched with a fresh 0.2-second allowance. The subsequent parent check prevents a late eligible result, but the claimed single execution deadline has already been exceeded.

**Repair** — Recalculate the remaining allowance immediately after framing and refuse launch if exhausted, or propagate the original absolute deadline into the subprocess wrapper. Add a controlled-clock regression advancing time during framing and asserting that no worker is launched after expiration.

**Confidence** — High.

#### D31 — Medium · Isolated evaluation silently coerces invalid scale parameters

**Location** — `tools/evo_search/evaluator.py`, `evaluate_script_candidate_isolated`, stdin-header construction. `tools/gate_harness/oracles.py`, `format_exact_int`.

The direct evaluator and `SearchConfig` reject Boolean and noninteger scales. The isolated evaluator constructs its header before applying equivalent validation.

`format_exact_int` begins with `int(value)`. Accordingly, supplied scales `(True, 2)` become `(1, 2)`, and `(1.5, 2.5)` likewise become `(1, 2)` before the worker validates them.

A valid candidate can consequently be evaluated successfully at different scales from those requested. The same coercion affects explicit sentinel and word-depth parameters.

**Repair** — Validate common evaluation parameters in the parent before transport, using the existing `_validate_eval_params` contract. Add direct-versus-isolated invalid-input parity regressions.

**Confidence** — High.

#### D32 — Low · The durable D26 and I22 dispositions disagree with the implementation

**Location** — `docs/codex-reports/2026-12-25-research-multipliers-implementation.md`, §4.7 caller dispositions.

The D26 disposition records a Carlitz target basis condition admitting `("root", "carlitz")` and describes the negative regression as `TARGET_CONCLUSION_INAPPLICABLE`.

The implementation requires `target_spec.basis_scope == "carlitz"`, and the regression expects `INCOMPATIBLE_TARGET_BASIS_SCOPE`.

The I22 disposition also names `BBP_LEXICAL_LEAK_RE` and `PI_BLIND_EXTRA_LEAK_RE`. The executable declarations are `CLEAN_ROOM_FORBIDDEN_BBP_RE` and `CONSTANT_BLIND_FORBIDDEN_RE`.

**Repair** — Correct the caller disposition names and conditions while preserving historical reviewer responses verbatim.

**Confidence** — High.

#### D33 — Low · The cleared-row GCD explanation uses the wrong determinant

**Location** — `tools/evo_search/evaluator.py`, `FitnessVector` documentation. `tools/gate_harness/oracles.py`, `exact_wronskian_and_rank`.

The fitness documentation describes the cleared-row GCD as dividing \(|W_n|\). This requires the determinant of the denominator-cleared integer rows.

For example, the admissible rational rows

\[
(2/3,4/3),\qquad(3/2,9/2)
\]

have original determinant 1. Their cleared rows are \((2,4)\) and \((3,9)\), with GCDs 2 and 3. Neither divides 1. Both divide the cleared determinant 6.

The underlying GCD calculations are consistent.

**Repair** — Qualify the divisibility statement using the cleared determinant and distinguish it from the original rational determinant retained in the receipt.

**Confidence** — High.

## 3. Nonblocking improvements

### Resolved prior improvements

| ID | Assessment |
|---|---|
| I2–I16, I18–I20 | The previously addressed examples remain substantially implemented. |
| I21 | All six forcing functions are included in the profile. The table-driven test compares all 18 exact numerator/denominator counts with executable arithmetic and stored ratios. |
| I22 | The requested Python exponentiation and braced TeX tokens have isolated negative fixtures. |
| I23 | Oversized continued-fraction inputs now record fallback and routing provenance. |
| I24 | The new proposal-length compatibility check prevents the previous billion-coefficient allocation under default degree limits. |
| I25 | The direct family interface validates strictly increasing positive scales and reports unavailable single-scale comparisons as `None` or `n/a`. |

### Retained prior improvements

**I1 — Comparative effectiveness study.** Implementation report §2. Retain the deferred held-out Scout S1 study. The supplied matched-count comparison favors random proposals on both recorded discriminators. The sentinel participates in eligibility and cannot independently measure generalization.

**I17 — Separate sharp Thue–Morse control.** `models.py`, `thue_morse_tau_prefix`. The existing deferral remains appropriate under the agreed 15-entry contract.

### New improvements

**I26 — Require positive evidence of large-header worker completion.** `tests/test_evo_search.py`, `iso_big_r` regression.

The test excludes execution and resource failures but permits `STATUS_TIMEOUT`. The timeout record already contains the parent-supplied affine parameters and margin, allowing the round-trip assertions to succeed without a completed worker response.

Require the expected certified contraction rejection and worker-generated sampled evidence for this particular input. This strengthens D27 transport evidence at low cost.

**I27 — Protect subprocess initialization with the cleanup handler.** `oracles.py`, `run_bounded_subprocess`.

Selector creation and stdin encoding occur after successful `Popen` and before the cleanup-protected `try`. An exception during that interval can leave the launched process without the promised group cleanup. Prepare input before launch and place post-launch initialization inside the cleanup boundary. A mocked selector-construction failure would exercise this path.

**I28 — Make the weakening protocol's invocation directly usable.** `docs/proof-workflow.md`, hypothesis-weakening Step 2.

The displayed bare `python -m tools.gate_harness` invocation requires either `--script` or `--probe`. Show a concrete `--script /tmp/pi-candidate-probe.py` invocation linking the weakened premise to its executable predicate. The earlier harness examples already supply the necessary interface.

## 4. Open questions or missing evidence

### Resolved prior questions

- **Q2, Q4–Q10** — The previously supplied corrections and supporting evidence remain present.
- **Q11** — Resolved within the supplied evidence. The 18-cell table, executable inclusion of `twist_pow3`, and direct reconciliation test agree. Independent numerical execution was prohibited.

### Remaining prior questions

**Q1 — Checkout identity.** The host rejected my read-only checkout inspection with `code-mode host is disabled`. I did not retry through another interface. The branch, baseline, patch hash, guide revisions and protected-file exclusions remain caller-attested.

**Q3 — Live optional adapters.** The GP and Z3 mock coverage remains useful. Actual binary compatibility remains unverified and appropriately qualified. The existing deferral can stand.

### New question

**Q12 — Intended completeness of representation-free real screening.** `models.py`, `evaluate_gate0_predicate`, per-model basis filtering.

Representation-free scopes permit every real target, but the non-target filter excludes BBP and Padé models unless their basis matches the selected scope.

For example, `candidate_basis_scope="root"`, `target_conclusion=CONCLUSION_DELTA_1_18`, and an identically true predicate admit the π target and four root controls. All support the conclusion. The integer-limit controls `null_4C`, `tele_star` and `collapsing_wronskian_impostor` are excluded, although their underlying real values refute universal interior visitation.

The smallest investigation is to specify whether these scopes intentionally select a restricted gallery or are intended to screen representation-independent implications against every applicable real value. The latter interpretation requires wider inclusion. The former warrants an explicit coverage qualification.

This affects interpretation of representation-free survival receipts.

## 5. Tooling investment summary and coverage

### Investment decisions

Expected benefits and costs remain qualitative. Comparative proof productivity has not been established.

| Priority | Multiplier | Decision | Evidence and tradeoff |
|---|---|---|---|
| 1 | **1 — Countermodel harness** | **Revise before adoption** | D29, Q12. Highest credible recurring screening benefit over manual countermodel analysis. Incorrect survival judgments can misdirect research. |
| 2 | **3 — Obstruction index** | **Adopt after record correction** | D32, I22. Compact historical retrieval has clear practical value. Maintaining parallel projections imposes continuing editorial costs. |
| 3 | **5A — Arithmetic oracles** | **Retain core, qualify adapters** | D10, D33, I27, Q3. Exact reusable calculations improve auditability over disposable scripts. |
| 4 | **4 — Operation-first retrieval** | **Pilot** | I22, Q12. Low setup cost. Comparative effectiveness against an abstract prompt without index context remains unknown. |
| 5 | **6 — Lean weakening** | **Pilot after harness correction** | D29, I17, I28. Useful for testing conditional sufficiency with modest setup cost. |
| 6 | **2 — Evolutionary search** | **Defer routine adoption** | D30–D31, I1, I26. Highest maintenance burden. Simpler random proposals currently outperform the seeded walk on the supplied finite diagnostics. |

Multiplier 5B remains appropriately deferred.

**Highest-value immediate action** — Resolve D29 using the rational three-cycle control and a cofinal threshold of \(3/10\). This directly tests the mathematical meaning of automated falsification.

### Mathematical obligation coverage

| Obligation | Static assessment |
|---|---|
| BBP and affine enclosures | Conservative remainder and negative-multiplier endpoint reversal are consistent. |
| Rational period integration | Even/odd decomposition, recurrence, logarithmic coefficient and sign convention are consistent. |
| Padé and multiplicative order | Normalized singular-system treatment and candidate-order minimality checks are coherent. |
| Circular collision geometry | Inclusive comparison, Turán floor and supplied finite-anchor arithmetic are consistent. D29 concerns the stronger asymptotic implication. |
| Numerical eligibility | Three-valued contraction and adaptive preperiod checks preserve the distinction between certified failure and uncertainty. |
| Operation-first retrieval | The binary-base qualifications and two-step re-grounding are appropriate. Lexical filtering still requires the documented semantic inspection. |
| Lean weakening | The protocol preserves conditional sufficiency, axiom hygiene and the separate requirement to establish premise applicability. |
| All-scale nonvanishing, cancellation, convergence and dispersion | Explicitly retained as open obligations. |
| Universal hexadecimal visitation of π | Open. |

### Verification record and limitations

I read and applied all three guides in full as supplied.

| Guide | Supplied SHA-256 prefix |
|---|---|
| `AGENTS.md` | `aa0b5e94a46b` |
| `docs/gemini-review.md` | `aa856abbedc3` |
| `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` | `01bfcae91c73` |

**Independent reviewer checks** included static inspection of the supplied patch, prior dispositions, mathematical reconstruction, counterexamples, target classification, finite-anchor provenance, transport and deadline control flow, serialization, lexical defenses, dependency changes, test coverage and pilot interpretation.

**Caller receipts** included successful locked synchronization, offline unit tests, documentation checks, obstruction validation, compact-output counts, anchor diagnostics and Git exclusion checks. I did not independently execute them.

The supplied diff contains no changes to protected Lean sources, pins, CI workflow or active sibling-worktree records. Independent checkout inspection, unchanged-source inspection and external publication verification were unavailable.

I made no file edits or Git mutations, ran no builds or probes, contacted no network services, installed no packages and launched no agents.

**Acceptance disposition — blocked.** The five specific Pass 7 examples are addressed. D10 retains a narrower serialization issue, and five new defects are identified. D29 is the highest-priority correctness failure. Substantive repairs require focused independent re-review before acceptance.
~~~~~

#### Caller Dispositions on Pass 8 Findings (`D10`, `D29–D33`, `I1`, `I17`, `I26–I28`, `Q1`, `Q3`, `Q12`)

- **D29 (High — Asymptotic near-collision lower-limit certificate $1/3$ on `wall_F`) — Implemented:** Added `"certified_asymptotic_lower_limit"` to `single_anchor_collapse_profile` (`Fraction(1, 3)` on `wall_F`, `Fraction(1, 1)` on `null_4C` and `tele_star`, separate from the finite-start uniform floor `certified_near_collision_floor = Fraction(30, 105)` on `wall_F`) with its backward-difference tail justification ($c = 32/21$, $3$-cycle $\{11/21, 8/21, 2/21\}$ of minimum circular gap $1/7 > 1/16$, $\max_{0 \le t < L_r} 16^t |R_{N_r, k_r} - 16^{N_r} c| = O(16^{L_r}(16/15)^{k_r} / (N_r \binom{N_r}{k_r})) = o(1)$ since $16^{1/5}\sqrt{16/15} < 2$, giving exact late-anchor ratio $(L_r - 3)/(3(L_r - 1)) \to 1/3$ strictly from below). Updated `_resolve_conclusion_status` (`tools/gate_harness/models.py`) to reject thresholds strictly below `certified_asymptotic_lower_limit` under both `cofinal_anchors` and `all_anchors_from_r_min` (including `anchor_r_min = 4 > 3`) while preserving `open_conjectured` at equality `Fraction(1, 3)`; verified all four cases in `tests/test_gate_harness.py`.
- **D30 (Medium — Recompute remaining deadline immediately after `stdin` framing and propagate `deadline_monotonic`) — Implemented:** Updated `evaluate_script_candidate_isolated` (`tools/evo_search/evaluator.py`) to recompute `remaining_after_framing = deadline - time.monotonic()` immediately after constructing `framed_stdin`—refusing to launch `run_bounded_subprocess` and returning `STATUS_TIMEOUT` if exhausted—and added `deadline_monotonic` to `run_bounded_subprocess` (`tools/gate_harness/oracles.py`). Verified with a deterministic controlled-clock regression asserting `run_bounded_subprocess` is never called when framing consumes the remaining budget in `tests/test_evo_search.py`.
- **D31 (Medium — Upfront parameter validation in `evaluate_script_candidate_isolated` and non-coercing `format_exact_int`) — Implemented:** Validated `(scales, sentinel_scale, eta, word_depth, timeout_sec)` upfront via `_validate_eval_params` (plus strict integer checks on `max_memory_mb` and `max_output_bytes`) in `evaluate_script_candidate_isolated` (`tools/evo_search/evaluator.py`), and hardened `format_exact_int` (`tools/gate_harness/oracles.py`) to reject `bool` and non-`int` inputs with `TypeError`. Added direct-versus-isolated invalid-parameter parity tests for `(True, 2)`, `(1.5, 2.5)`, `sentinel_scale=True`/`3.5`, and `word_depth=True`/`1.5` in `tests/test_evo_search.py` and `tests/test_gate_harness.py`.
- **D10 (Low — Recursive `sanitize_large_ints` and `format_exact_int` across all accepted scale and configuration parameters) — Implemented:** Added recursive `sanitize_large_ints` (`tools/gate_harness/oracles.py`, exported via `tools.gate_harness`) and applied it across `OracleReceipt.to_dict()`, `FitnessVector.to_dict()`, `CandidateEvaluation.to_dict()`, `MapElitesArchive.to_dict()`, `evaluate_gate0_predicate`, `evaluate_approximant_window`, and `evaluate_approximant_family_gate1`, alongside `format_exact_int` in all scale/parameter f-strings (`_build_numerator_coeffs`, `_verify_monotone_certified_contraction`, `evaluate_callable_candidate`, `evaluate_period_candidate`) and `parse_exact_int` in `FitnessVector.from_dict`. Verified with `evaluate_callable_candidate(..., scales=(1, 1 << 15000))`, `MapElitesArchive(top_k_per_cell=1 << 15000)`, `evaluate_period_candidate(..., scales=(1, 1 << 15000))`, and `continued_fraction_convergents(Fraction(1), max_terms=1 << 15000)` JSON serialization/round-trip regressions in `tests/test_evo_search.py` and `tests/test_gate_harness.py`.
- **D32 (Low — Aligned §4.7 `D26` and `I22` caller disposition wording with exact implementation identifiers) — Implemented:** Corrected §4.7 `D26` (`target_spec.basis_scope == "carlitz"` and `INCOMPATIBLE_TARGET_BASIS_SCOPE`) and §4.7 `I22` (`CLEAN_ROOM_FORBIDDEN_BBP_RE` and `CONSTANT_BLIND_FORBIDDEN_RE`) above while keeping all verbatim reviewer responses untouched.
- **D33 (Low — Qualified `cleared_row_gcds` divisibility against `cleared_determinant`) — Implemented:** Updated `FitnessVector` (`tools/evo_search/evaluator.py`), `exact_wronskian_and_rank` (`tools/gate_harness/oracles.py`, now also recording `cleared_determinant`), and `docs/proof-workflow.md` to state explicitly that `cleared_row_gcds` divide the denominator-cleared integer determinant $|L_n L_{n+1} W_n|$ rather than the unscaled rational determinant $W_n$, verified on `[[2/3, 4/3], [3/2, 9/2]]` (`determinant = "1"`, `cleared_determinant = 6`, `cleared_row_gcds = [2, 3]`) in `tests/test_gate_harness.py`.
- **I26 (Positive worker-completion evidence on `> 1.12` MB `ARG_MAX`-exceeding `iso_big_r` regression) — Implemented:** Tightened the `iso_big_r` assertions in `tests/test_evo_search.py` to require `STATUS_GATE0_REJECTED`, `len(sampled_pairs) == 3`, and `sentinel_contraction["contraction_verdict"] == "certified_false"`.
- **I27 (Cleanup-protected post-`Popen` selector initialization in `run_bounded_subprocess`) — Implemented:** Encoded `stdin_text` before `subprocess.Popen` and moved `selectors.DefaultSelector()` inside the `try ... finally` `_terminate_process_group(proc)` cleanup boundary in `run_bounded_subprocess` (`tools/gate_harness/oracles.py`), verified by a mocked `DefaultSelector` failure test in `tests/test_gate_harness.py`.
- **I28 (Concrete `--script` invocation in hypothesis-weakening Step 2) — Implemented:** Updated Step 2 of the hypothesis-weakening protocol in `docs/proof-workflow.md` to show `uv run --locked --offline python -m tools.gate_harness --script /tmp/pi-weaken-<slug>-probe.py`.
- **Q12 (Full 14-model `archimedean_real` coverage under representation-free real scopes `root`, `mahler`, and `multiradix`) — Implemented & Clarified:** Updated `evaluate_gate0_predicate` (`tools/gate_harness/models.py`) and the accompanying documentation so representation-free real scopes (`root`, `mahler`, `multiradix`) screen against all 14 `archimedean_real` gallery members (including integer/rational-limit real controls `null_4C`, `tele_star`, and `collapsing_wronskian_impostor`, excluding only positive-characteristic `carlitz_fq_laurent`), verified by `True => delta_1_18_interior_visitation` under `candidate_basis_scope="root"` (`len(evaluations) == 14`, refuted by `null_4C`, `tele_star`, and `collapsing_wronskian_impostor`) in `tests/test_gate_harness.py`.
- **I1, I17, Q1, Q3 — Acknowledged & Preserved:** Retained the deferred Scout `(S1)` held-out comparison (`I1`), deferred separate $\tau_{\mathrm{TM}}$ 16th gallery control (`I17`), caller checkout attestation (`Q1`), and optional live `gp`/`z3` binary qualification (`Q3`).

---

### 4.9 Pass 9 — Recheck Review (`session id: 01a2b16e-b3ad-70d1-9575-069c3df46aa0`)

- **Reviewer model & invocation:** Fresh, uninvolved `gpt-6.3-astra` via `codex exec -m gpt-6.3-astra --disable code_mode_host --web-search disabled --no-subagents --no-read-memories --ephemeral -s read-only` (`3m44s`, `222,786` tokens, exit `0`).
- **Reviewed scope & hashes:** 22 staged files against baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a` (`/tmp/pi-multipliers-phase12-review-pass9/diff.patch`, `749,178` bytes, SHA-256 `5d637842d70f2a17811fbbf0933206c4eb557b8aa4657b74cfb8372e0ea0c308`; inline packet `/tmp/pi-multipliers-phase12-review-pass9/review_packet.md`, `813,426` bytes, SHA-256 `229ab13312a829d6357414a6faf7cebaed21821251bebd755aed0b1f0f16f8cb`).

#### Verbatim Pass 9 Reviewer Response

~~~~~text
# 1. Brief verdict

**Changes required before acceptance.**

The Pass 8 repairs substantially improve the harness, particularly the `wall_F` asymptotic certificate, isolated-worker deadline accounting, parameter validation, and representation-free real screening.

The most consequential remaining defect is **incorrect automatic falsification under an incompatible mathematical scope**. A Carlitz-scoped request can still receive a real-domain counterexample verdict. Two additional engineering issues affect large-scale evaluation and archive selection.

**Reviewed revision** — All 22 supplied staged-file diffs on `meta/process`, baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a`, supplied patch SHA-256 `5d637842d70f2a17811fbbf0933206c4eb557b8aa4657b74cfb8372e0ea0c308`, 749,178 bytes.

The pilot establishes finite-scale operational evidence. No mathematical progress on `V`, `Hπ`, M4 or `PiHexadecimalDisjunctivity` is established.

# 2. Defects

All findings concern the current task. Confidence in the identified control-flow behavior is high. Proposed repairs and additional regressions are untested.

## Resolved prior defects

| ID | Assessment |
|---|---|
| D1–D9, D11–D28 | The previously challenged examples retain their substantive corrections. D34 identifies a further interaction between target compatibility and domain filtering. |
| D29 | The asymptotic lower-limit certificate and strict comparison correctly handle the rational three-cycle obstruction under both quantifiers. |
| D30 | Remaining time is recomputed after framing, and the original absolute deadline reaches the subprocess wrapper. |
| D31 | The isolated parent validates common parameters before transport. `format_exact_int` rejects Boolean and noninteger inputs. |
| D32 | The D26 and I22 disposition identifiers now agree with the implementation. |
| D33 | The rational determinant and denominator-cleared determinant are distinguished correctly. The supplied example gives determinants 1 and 6, respectively. |

## Remaining prior defect

### D10 — Low · Accepted large scales still break successful evaluation and CLI receipts

**Location** — `tools/evo_search/evaluator.py`, `evaluate_callable_candidate`, final fitness computation. `tools/gate_harness/cli.py`, `run_probe`, custom Gate 1 report construction.

The recursive serialization repair addresses the specific Pass 8 rejection examples. Two additional paths remain.

**Successful evaluation.** Consider the following supported callable.

```python
M = 1 << 15000

pairs = {
    1: (1, 3),
    M: (7, 22),
    2*M - 1: (113, 355),
}

evaluate_callable_candidate(
    "large_success",
    "custom",
    lambda n: pairs[n],
    scales=(1, M),
)
```

The default sentinel is `2*M - 1`. These three approximants satisfy the contraction test, and \(22/7\) has a nonempty terminal window at the default margin.

The final calculation nevertheless performs

```python
net_odd_slack = (d_gain - d_loss_odd) / dn
```

Here the numerator is a floating-point value and `dn = M - 1`. Converting that integer denominator to a Python float exceeds its representable range, producing `OverflowError`.

**CLI serialization.** A constant-pair custom script evaluated through `run_probe` at `scales=(M,)` avoids the multi-scale calculation entirely. The family receipt is sanitized, but the outer report reconstructs `"scales": list(eff_scales)` using bare integers. Both Markdown and JSON rendering remain exposed to the decimal conversion limit.

**Repair** — Use overflow-safe scaling for empirical fitness calculations and sanitize the complete outer Gate 1 report. Exercise both successful evaluation and custom-script rendering with large scales.

These are extreme inputs with limited impact on the default pilot.

## New defects

### D34 — High · An incompatible Carlitz request can receive a real-domain refutation

**Location** — `tools/gate_harness/models.py`, `evaluate_gate0_predicate`, target compatibility, per-model filtering and final verdict precedence.

The D26 repair correctly detects incompatible real targets under `carlitz`. However, the evaluator continues screening models and gives counterexample verdicts precedence over that incompatibility.

Consider the following invocation, which leaves the default target unchanged.

```python
evaluate_gate0_predicate(
    "christol_scope",
    lambda s: s.prop("transcendental_limit"),
    candidate_basis_scope="carlitz",
    target_conclusion=CONCLUSION_NON_2_AUTOMATIC,
)
```

The control flow is decisive.

1. The default target is `actual_pi_bbp`, so `target_scope_incompatible=True`.
2. For real non-target models, both `spec.math_domain` and `target_spec.math_domain` are real.
3. The filtering branch consequently admits models with basis `"root"` under the requested `"carlitz"` scope.
4. `thue_morse_avoiding` has an established true transcendence premise and established false nonautomaticity conclusion.
5. `triggered_target_cex` takes precedence over `target_scope_incompatible`.

The resulting verdict is `REJECTED_TARGET_COUNTEREXAMPLE`.

The requested function-field implication is precisely the valid Christol contrapositive already covered by the positive Carlitz regression. The real Thue–Morse control cannot refute it.

The existing D26 negative regression uses `mahler_s_number`, which happens to avoid this conflicting counterexample. The global positive-receipt consistency matrix also cannot detect an erroneous negative verdict.

**Repair** — Resolve target/basis and conclusion/basis incompatibilities before issuing mathematical refutation verdicts. Preserve separately labeled diagnostic rows if useful. Filter Carlitz-scoped models by the requested Laurent domain independently of the selected target's domain.

Add the invocation above and require `INCOMPATIBLE_TARGET_BASIS_SCOPE`, with no automatic real-domain refutation. Retain the valid explicitly selected Carlitz target regression.

This is the highest-priority correction because the workflow uses these verdicts to retire research mechanisms.

### D35 — Medium · Archive deduplication can discard the better-ranked representative

**Location** — `tools/evo_search/loop.py`, `MapElitesArchive.insert`. `tools/evo_search/evaluator.py`, `FitnessVector.lexicographic_key_within_bucket`.

Within a cell, the archive immediately rejects an incoming evaluation with an existing sampled rational signature, before comparing fitness.

Consider two callable candidates at scales `(1,2)` and sentinel `4`.

| Candidate | Sampled pairs | Sentinel pair |
|---|---|---|
| Scaled | `(2,6)`, `(14,44)` | `(226,710)` |
| Primitive | `(1,3)`, `(7,22)` | `(113,355)` |

Both produce the same approximants \(3,22/7,355/113\). Both satisfy finite eligibility, occupy the same diversity cell and have identical dispersion and slack diagnostics.

Their maximum cleared-row GCDs are 2 and 1, respectively. The documented lexicographic ranking therefore prefers the primitive candidate.

Inserting the scaled candidate first prevents the primitive candidate from replacing it. Reversing insertion order retains the better-ranked representative.

The existing scalar-multiple regression exercises only the favorable insertion order.

**Consequence** — The documented cancellation-sensitive ranking does not consistently determine the best retained representative of a sampled signature. Proposal order can affect subsequent parent selection.

**Repair** — When signatures coincide within a cell, retain the higher-ranked representative while preserving the unique-signature count. Add both insertion orders to the regression.

### D36 — Low · Twist applicability notes contradict recorded finite witnesses

**Location** — `tools/gate_harness/models.py`, `build_model_gallery`, `twist_RB.applicability_notes`.

The notes state that the twist violates **only** bounded single-anchor dispersion with `anchor_r_min <= 2`.

The executable gallery also records

\[
C_3/\binom{390}{2}=9513/75855>1/10.
\]

Consequently, a universal contract beginning at anchor 3 with threshold \(1/10\) is already refuted by this twist. The threshold exceeds the universal Turán floor, and `_resolve_conclusion_status` correctly consumes the finite witness.

The wording confuses the range of the **100% collapse certificate** with the full range of demonstrated dispersion violations.

**Repair** — Restrict the anchor-2 qualification to the complete-collapse certificate and describe other violations as threshold-dependent finite witnesses. Apply the same distinction to the companion power-of-three twist.

# 3. Nonblocking improvements

## Resolved prior improvements

| ID | Assessment |
|---|---|
| I2–I16, I18–I25 | The previously addressed implementation and documentation examples remain substantially corrected. |
| I26 | The large-header regression now requires worker-generated samples and a certified contraction rejection. |
| I27 | Input encoding precedes launch, and selector initialization is protected by process-group cleanup. |
| I28 | The weakening protocol now supplies a concrete `--script` invocation. |

## Retained prior improvements

**I1 — Comparative effectiveness study.** The deferred Scout S1 comparison remains appropriate. The supplied pilot favors random proposals on both unique eligible signatures and best odd-denominator slack. A later comparison should retain genuinely unseen scales, elapsed time, failures, inconclusive outcomes and human review effort.

**I17 — Separate sharp Thue–Morse control.** The existing deferral remains appropriate under the agreed 15-entry contract.

## New improvements

**I29 — Evaluate the target predicate once.** `models.py`, `evaluate_gate0_predicate`.

The target predicate is invoked once before the model loop and again inside it. A stateful or sampling predicate can consequently produce a `target_status` that disagrees with its own `evaluations` row. Reusing the first result would improve receipt consistency and avoid duplicate work at negligible cost.

**I30 — Extend strict integer validation to the shift-pattern oracle.** `oracles.py`, `check_shift_pattern_feasibility`.

The function still normalizes shifts and interval endpoints with `int(...)`. For example, a shift of `-0.5` becomes zero before the nonnegativity check. An interval `(0.5, 1)` becomes `(0, 1)`, changing the forbidden residue set.

These inputs violate the annotated integer interface. Rejecting them explicitly would bring the oracle into line with D31 and prevent accidental evaluation of a different finite problem. Current scope, low cost.

# 4. Open questions or missing evidence

## Resolved prior questions

- **Q2, Q4–Q11** — The previously supplied corrections and supporting evidence remain present. This includes the double pilot replay and reconciliation of all 18 finite-anchor witnesses.
- **Q12** — The implementation now includes all 14 archimedean gallery models under `root`, `mahler` and `multiradix`. The new vacuous-premise regression directly exercises the previously omitted integer-limit controls.

## Remaining prior questions

**Q1 — Independent checkout identity.** The host rejected my read-only checkout inspection with `code-mode host is disabled`. I did not retry through another interface. The branch, baseline, patch hash, byte count, guide revisions and protected-file exclusions remain caller-attested. The supervisor should retain confirmation against the final acceptance revision.

**Q3 — Live optional adapters.** Actual GP and Z3 compatibility remains unverified. The strict two-phase SMT mocks, false-`unsat` cross-check and GP minimality tests provide useful adapter evidence. The explicit qualification and existing deferral remain appropriate.

**New questions — None.**

# 5. Tooling investment summary and coverage

## Investment decisions

Expected benefits and costs remain qualitative. Comparative proof productivity has not been established.

| Priority | Multiplier | Decision | Evidence and tradeoff |
|---|---|---|---|
| 1 | **1 — Countermodel harness** | **Revise before adoption** | D34, D36, I29. High recurring screening value over manual countermodel analysis. Incorrect automatic refutations remain consequential. |
| 2 | **3 — Obstruction index** | **Adopt** | Compact historical retrieval offers credible savings over repeated document searches. Maintaining parallel projections creates continuing editorial costs. |
| 3 | **5A — Exact arithmetic** | **Retain core, qualify adapters** | D33 resolved, I27 implemented, I30, Q3. Reusable exact arithmetic and replayable inputs improve auditability over disposable calculations. |
| 4 | **4 — Operation-first retrieval** | **Pilot** | Q12 resolved. Low setup cost. Comparative benefit over an abstract prompt without index context remains unknown. |
| 5 | **6 — Lean weakening** | **Pilot after harness correction** | D34, I17, I28. Useful conditional-sufficiency screening with modest setup cost. |
| 6 | **2 — Evolutionary search** | **Defer routine adoption** | D10, D35, I1. Highest engineering burden. Simpler random proposals outperform the seeded walk on the supplied finite comparison. |

Multiplier 5B remains appropriately deferred.

**Highest-value immediate action** — Resolve D34 with the Carlitz-scoped default-target regression. It directly tests whether the harness distinguishes an invalid invocation from a mathematical counterexample.

## Mathematical obligation coverage

| Obligation | Static assessment |
|---|---|
| BBP and affine enclosures | Conservative rational remainder and negative-multiplier endpoint reversal are consistent. |
| Rational period integration | Even/odd decomposition, recurrence, logarithmic coefficient and sign convention are consistent. |
| Wronskians and Padé | Cleared-determinant qualification and normalized singular-system treatment are coherent. |
| Circular collision geometry | Inclusive comparison, Turán floor and supplied finite-anchor arithmetic are consistent. |
| Numerical eligibility | Three-valued contraction certification and adaptive preperiod scans retain their earlier corrections. |
| Operation-first retrieval | Binary-base qualifications and mandatory re-grounding are appropriate. Lexical filtering still depends on the documented semantic inspection. |
| Lean weakening | The protocol distinguishes conditional sufficiency, axiom hygiene and actual premise applicability. |
| All-scale nonvanishing, cancellation, convergence and dispersion | Explicitly retained as open obligations. |
| Universal hexadecimal visitation of π | Open. |

### Independent D29 reconstruction

The anchor recurrence gives \(N_r=25N_{r-1}+3\). Thus for \(r\ge2\),

\[
L_r=5N_{r-1},
\]

which is divisible by three.

The stated backward-difference bound decays across the window because

\[
16^{1/5}\sqrt{16/15}<2.
\]

The rational orbit has minimum distinct circular gap \(1/7>1/16\). Consequently, sufficiently late near-collisions occur exactly within the three equally populated residue classes of shifts. Their ratio is

\[
\frac{3\binom{L_r/3}{2}}{\binom{L_r}{2}}
=\frac{L_r-3}{3(L_r-1)}
\longrightarrow \frac13
\]

from below. The revised strict lower-limit comparison correctly refutes \(3/10\) under both quantifiers and avoids a false rejection at equality.

## Verification record and limitations

I read and applied all three supplied guides in full.

| Guide | Supplied SHA-256 prefix |
|---|---|
| `AGENTS.md` | `aa0b5e94a46b` |
| `docs/gemini-review.md` | `aa856abbedc3` |
| `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` | `01bfcae91c73` |

**Independent reviewer checks** included static inspection of the complete supplied patch, historical dispositions, mathematical reconstruction, scope and verdict precedence, serialization boundaries, archive selection, subprocess deadlines, regression coverage, clean-room projections, dependency changes and comparative pilot interpretation.

**Caller receipts** included successful locked synchronization, offline unit tests, documentation and obstruction validation, compact-output counts, anchor diagnostics and Git exclusion checks. I did not independently execute them.

The supplied diff contains no changes to protected Lean sources, pins, CI workflow or active sibling-worktree records. Live checkout inspection, independent unchanged-source inspection and external publication verification were unavailable.

I made no file edits or Git mutations, ran no builds or probes, contacted no network services, installed no packages and launched no agents.

**Acceptance disposition — blocked.** Five Pass 8 defects are resolved, D10 retains narrower outstanding paths, and three new defects are identified. D34 has the highest priority. The confirmed defects require disposition and substantive repairs require focused independent re-review before acceptance.
~~~~~

#### Caller Dispositions on Pass 9 Findings (`D10`, `D34–D36`, `I1`, `I17`, `I29`, `I30`, `Q1`, `Q3`)

- **D34 (High — Scope/target incompatibility precedence and independent Laurent-domain filtering under `carlitz` scope) — Implemented:** Updated `evaluate_gate0_predicate` (`tools/gate_harness/models.py`) so (1) `candidate_basis_scope == "carlitz"` filters non-target models strictly by `spec.math_domain == MATH_DOMAIN_POSITIVE_CHAR_LAURENT` and `spec.basis_scope == "carlitz"` independently of `target_spec.math_domain`, and (2) invalid target/conclusion scope verdicts (`INAPPLICABLE_TARGET_CONCLUSION`, `INCOMPATIBLE_CONCLUSION_BASIS_SCOPE`, `INCOMPATIBLE_TARGET_BASIS_SCOPE`) take precedence over counterexample refutation verdicts (`REJECTED_TARGET_COUNTEREXAMPLE`, `REJECTED_FRAME_COUNTERMODEL`). Added the exact default-target `christol_scope` regression requiring `INCOMPATIBLE_TARGET_BASIS_SCOPE` with `triggered_target_counterexamples == []` alongside the valid explicit `carlitz_fq_laurent` regression in `tests/test_gate_harness.py`.
- **D35 (Medium — Order-independent retention of higher-ranked representatives sharing a sampled rational signature in `MapElitesArchive.insert`) — Implemented:** Updated `MapElitesArchive.insert` (`tools/evo_search/loop.py`) so that when an incoming eligible evaluation shares a sampled rational signature with an existing cell occupant and strictly improves `lexicographic_key_within_bucket()` (such as primitive `(1, 3), (7, 22), (113, 355)` with `max_cleared_row_gcd = 1` vs. scaled `(2, 6), (14, 44), (226, 710)` with `max_cleared_row_gcd = 2`), the archive replaces the existing occupant and re-sorts the cell while keeping `unique_eligible_seen` unchanged. Added both insertion orders (`Scaled -> Primitive` and `Primitive -> Scaled`) to `test_archive_deduplicates_scalar_multiples` in `tests/test_evo_search.py`.
- **D10 (Low — Overflow-safe `net_odd_slack` division for huge scale spans and outer CLI `Gate 1` report sanitization) — Implemented:** Added `_safe_float_div_int` (`tools/evo_search/evaluator.py`, dividing via `float(Fraction(numerator) / denominator)` when `abs(denominator).bit_length() > 1020`) so `net_odd_slack` never raises `OverflowError` on `STATUS_ELIGIBLE` evaluations at huge scales such as `scales=(1, 1 << 15000)`, wrapped outer `Gate 1` return dicts in `tools/gate_harness/cli.py` (`run_probe`) with `sanitize_large_ints`, and used `parse_exact_int` in `format_markdown_receipt` and CLI `--scales`/`--seed`. Verified both the successful `scales=(1, 1 << 15000)` callable evaluation (`STATUS_ELIGIBLE`) and custom-script `run_probe(..., scales=(1 << 15000,))` JSON/Markdown rendering in `tests/test_evo_search.py` and `tests/test_gate_harness.py`.
- **D36 (Low — Clarified `twist_RB` and `twist_pow3` `applicability_notes` distinguishing 100% collapse certificates from `r = 3` finite witnesses) — Implemented:** Updated `applicability_notes` on `twist_RB` and `twist_pow3` (`tools/gate_harness/models.py`) to restrict the `anchor_r_min <= 2` qualification explicitly to their 100% single-anchor collapse certificates while noting their threshold-dependent finite witnesses at `r = 3` (`9513/75855` and `9361/75855`), verified at `anchor_r_min=3, max_near_collision_ratio=Fraction(1, 10)` in `tests/test_gate_harness.py`.
- **I29 (Single evaluation of `predicate(target_spec)` in `evaluate_gate0_predicate`) — Implemented:** Reused the initial `target_status` and `target_conclusion_status` inside the per-model loop when `model_id == target_model_id` (`tools/gate_harness/models.py`), verified by a call-counting predicate test (`call_counts["actual_pi_bbp"] == 1`) in `tests/test_gate_harness.py`.
- **I30 (Strict integer validation in `check_shift_pattern_feasibility` and public oracle integer parameters) — Implemented:** Added `_require_int` (`tools/gate_harness/oracles.py`, rejecting `bool` and `float` inputs with `ValueError`) across `check_shift_pattern_feasibility` (`modulus`, `base`, `shifts`, `forbidden_intervals_mod`, `max_python_domain`) as well as `multiplicative_order`, `continued_fraction_convergents`, `rational_period_integral_pi`, and `pade_rational_approximant`; verified negative regressions (`[-0.5]`, `[(0.5, 1)]`, `[True]`, etc.) in `tests/test_gate_harness.py`.
- **I1, I17, Q1, Q3 — Acknowledged & Preserved:** Retained the deferred Scout `(S1)` held-out comparison (`I1`), deferred separate $\tau_{\mathrm{TM}}$ 16th gallery control (`I17`), caller checkout attestation (`Q1`), and optional live `gp`/`z3` binary qualification (`Q3`).

---

### 4.10 Pass 10 — Recheck Review (`session id: 01a2b178-879a-7491-b2d6-556d02ea4add`)

- **Reviewer model & invocation:** Fresh, uninvolved `gpt-6.3-astra` via `codex exec -m gpt-6.3-astra --disable code_mode_host --web-search disabled --no-subagents --no-read-memories --ephemeral -s read-only` (`4m11s`, `231,070` tokens, exit `0`).
- **Reviewed scope & hashes:** 22 staged files against baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a` (`/tmp/pi-multipliers-phase12-review-pass10/diff.patch`, `782,949` bytes, SHA-256 `c8829e77a6c75b490972df6aafc58f658b6fc8f569e5b86d55f0c56571945023`; inline packet `/tmp/pi-multipliers-phase12-review-pass10/review_packet.md`, `845,623` bytes, SHA-256 `3f4725740e173b74e9eb6c3719fea5691cc75e083a85c775e37d2e52ba1668a0`).

#### Verbatim Pass 10 Reviewer Response

~~~~~text
## 1. Brief verdict

**Changes required before acceptance.**

The four specific Pass 9 counterexamples are addressed. The revised Carlitz filtering and verdict precedence, archive representative replacement, large-scale arithmetic, and finite-witness distinctions are supported by static inspection.

Three additional engineering defects remain. The most consequential is inconsistent validation of an invalid affine target, which can produce a mathematical rejection instead of an invalid-input outcome. The public subprocess wrapper also accepts deadline values that defeat its timeout guarantee.

The pilot provides useful finite-scale operational evidence. It establishes no mathematical progress on `V`, `Hπ`, M4, or `PiHexadecimalDisjunctivity`.

**Reviewed revision** — All 22 supplied staged-file diffs on `meta/process`, baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a`, supplied patch SHA-256 `c8829e77a6c75b490972df6aafc58f658b6fc8f569e5b86d55f0c56571945023`, 782,949 bytes. Checkout identity remains caller-attested.

## 2. Defects

All new findings concern the current implementation. Confidence in the identified control-flow behavior is high. Proposed repairs and regressions are untested.

### Resolved prior defects

| ID | Assessment |
|---|---|
| D1–D9, D11–D33 | The previously challenged examples retain their substantive corrections. |
| D10 | `_safe_float_div_int` avoids conversion of an oversized scale span to a float. Both outer Gate 1 report constructors now sanitize large integers. The two Pass 9 regressions exercise the affected paths. |
| D34 | Carlitz filtering now independently requires the Laurent domain and Carlitz basis. Incompatible target and conclusion verdicts precede counterexample verdicts. The default-target and explicit-target Christol regressions address the prior defect. |
| D35 | A strictly better representative sharing an existing sampled signature replaces that occupant without incrementing the unique-signature count. Both insertion orders are covered. D39 concerns a separate return-value defect. |
| D36 | The complete-collapse certificates are correctly distinguished from the threshold-dependent anchor-3 witnesses. Both recorded ratios exceed \(1/10\). A minor numerical wording correction remains under I31. |

### New defects

#### D37 — Medium · Invalid affine targets can receive mathematical rejection receipts

**Location** — `tools/evo_search/evaluator.py`, `evaluate_callable_candidate` and the worker inside `evaluate_script_candidate_isolated`, approximately lines 510–720 and 1330–1430. `tools/gate_harness/cli.py`, `run_probe`.

The isolated parent validates an explicitly supplied `target_r`, but the worker obtains an automatically selected multiplier from the script without equivalent validation.

Consider this trusted script.

```python
TARGET_R = 0

def gate1_pair(n):
    return (1, 3)
```

The direct runner reaches `certified_affine_pi_interval` and raises `ValueError` because the affine multiplier must be nonzero.

The isolated runner instead follows this path.

1. The parent receives `target_r=None` and transports `"auto"`.
2. The worker reads `TARGET_R = 0`.
3. `evaluate_callable_candidate` constructs the sampled approximants without validating the multiplier.
4. The duplicate-approximant branch returns `STATUS_GATE0_REJECTED` before reaching the affine enclosure.

An analogous discrepancy occurs for a script returning a zero \(A_n\). With distinct approximants, the invalid multiplier instead reaches the enclosure and raises an exception.

**Consequence** — The classification of an invalid mathematical input depends on the candidate’s observed pairs. Invalid target declarations can contaminate the mathematical rejection counts and undermine direct-versus-isolated parity.

**Repair** — Normalize and validate `target_r` and `target_s` at the beginning of `evaluate_callable_candidate`, before any candidate evaluation. Validate the effective script-derived multiplier in the worker as well, or rely on that shared validation to produce a structured execution error. Cover duplicate, zero-coefficient and distinct-pair cases with `TARGET_R=0`.

#### D38 — Medium · An explicit nonfinite deadline defeats the public subprocess timeout

**Location** — `tools/gate_harness/oracles.py`, `run_bounded_subprocess`, approximately lines 195–335.

The wrapper validates that `timeout_sec` is finite and positive, then unconditionally uses a supplied `deadline_monotonic` in place of the relative deadline.

For example, supplying a finite `timeout_sec=0.1` alongside `deadline_monotonic=float("inf")` makes every remaining-time calculation infinite. A child that remains alive with open pipes can continue through the selector loop indefinitely.

A `NaN` deadline similarly defeats the `remaining <= 0` comparisons.

The ordinary isolated evaluator supplies a finite deadline, so this does not invalidate the reported default pilot.

**Consequence** — The exported bounded subprocess interface does not consistently enforce its advertised timeout. This matters for reuse in future discovery tools.

**Repair** — Reject nonfinite absolute deadlines before launching a process. If the relative timeout is intended as an independent upper bound, use the earlier of the relative and absolute deadlines. Add controlled-clock regressions with mocked `Popen`, requiring invalid deadlines to prevent launch.

#### D39 — Low · Archive insertion can report retention of an evaluation that was discarded

**Location** — `tools/evo_search/loop.py`, `MapElitesArchive.insert`, approximately lines 220–255.

The final return condition compares candidate IDs.

```python
return any(ev.candidate_id == evaluation.candidate_id for ev in retained)
```

Candidate IDs are not required to be unique. In particular, callers can provide distinct candidate specifications under the same ID.

Consider a one-entry cell with two evaluations using the same ID, distinct `candidate_spec` dictionaries and the following pairs at scales `(1,2)` plus sentinel `4`.

| Evaluation | First pair | Second pair | Sentinel |
|---|---|---|---|
| Existing | `(1,3)` | `(7,22)` | `(113,355)` |
| Incoming | `(2,4)` | `(14,44)` | `(226,710)` |

Both satisfy finite contraction and have the same terminal diagnostics. The first approximants differ, so their sampled signatures differ. Both first-scale usable windows are empty, and the cleared-row GCD favors the existing evaluation.

The archive retains the existing evaluation. The return condition nevertheless finds its matching ID and returns `True` for the discarded incoming evaluation.

**Consequence** — The function violates its documented “return True if retained” contract. The current search loop ignores this return value, limiting the immediate impact.

**Repair** — Check object identity in the retained list, or enforce unique candidate IDs across the archive. The identity check is the smaller change. Add the same-ID, different-signature regression above.

## 3. Nonblocking improvements

### Resolved prior improvements

- **I2–I16, I18–I28** retain their previously reviewed corrections.
- **I29** is implemented. The initial target statuses are reused in the per-model loop.
- **I30** is implemented for the requested shift-pattern parameters and the additional named arithmetic operations. Remaining consistency opportunities are identified under I32.

### Retained prior improvements

**I1 — Comparative effectiveness study.** Implementation report §2. Preserve the deferred Scout S1 comparison using genuinely unseen scales, elapsed time, failed and inconclusive evaluations, and human review effort. The existing matched-count pilot favors random proposals on both reported discriminators.

**I17 — Separate sharp Thue–Morse control.** `models.py`, `thue_morse_tau_prefix`. The existing deferral remains appropriate under the agreed 15-entry gallery contract.

### New improvements

**I31 — Correct the power-of-three scale approximation.** `models.py`, `twist_pow3.applicability_notes`.

The displayed approximation is slightly inaccurate.

\[
320\log_{16}(3)=80\log_2(3)\approx126.7970001.
\]

Use approximately `126.8` in place of `127.1`. The required inequality \(93<126.797\) remains valid, so the applicability result is unaffected.

**I32 — Finish integer-validation consistency.** `oracles.py`, `certified_pi_interval`, `certified_affine_pi_interval`, `dyadic_odd_split`; `models.py`, `evaluate_padic_shadow_profile`.

The new `_require_int` helper is useful. Several neighboring public interfaces still accept Boolean integers. For example, `dyadic_odd_split(True)` treats the denominator as 1, and `evaluate_padic_shadow_profile((True,))` accepts the anchor through Python’s equality between `True` and `1`.

Apply the same strict integer convention to these remaining public arithmetic parameters where practical. This is a small defensive improvement for callers constructing configurations programmatically.

**I33 — Make the standard Gate 1 workflow preserve its full receipts.** `docs/proof-workflow.md`, pre-Lean falsification checks, steps 1–2. `cli.py`, `format_markdown_receipt`.

The workflow requires complete canonical inputs, backend, exactness mode and output for cited oracle calculations. The default Markdown output is intentionally compact and omits much of this information.

Show `--output-json /tmp/pi-<slug>-gate1.json` in the standard Gate 1 invocation and distinguish the compact display from the retained evidence. The existing JSON implementation already provides the necessary fields for the standard probes.

## 4. Open questions or missing evidence

### Resolved prior questions

- **Q2, Q4–Q12** — The previously supplied corrections and supporting evidence remain present, including the exact pilot double replay, 15-entry gallery contract, construction-specific attribution, 18 finite-anchor reconciliation checks and representation-free real screening.

### Remaining prior questions

**Q1 — Independent checkout identity.** The execution host rejected my read-only inspection request with `code-mode host is disabled`. I did not retry through another interface. The supplied inline patch and caller attestation establish the available review scope. Confirmation of the final staged hash, byte count, baseline, guide revisions and protected-file exclusions remains with the supervisor.

**Q3 — Live optional adapters.** Actual GP and Z3 compatibility remains unverified. The two-phase SMT mocks, false-`unsat` fallback and GP order-minimality checks provide useful evidence within the explicitly qualified adapter contract. Existing deferral remains appropriate.

**New questions — None.**

## 5. Tooling investment summary and coverage

### Investment decisions

Expected benefits and costs are qualitative. Comparative proof productivity remains unmeasured.

| Priority | Multiplier | Decision | Evidence and tradeoff |
|---|---|---|---|
| 1 | **1 — Countermodel harness** | **Retain for controlled use** | D34 and D36 are repaired. High recurring screening value compared with ad hoc analysis. I31–I33 improve operational accuracy and auditability. |
| 2 | **3 — Obstruction index** | **Adopt** | Compact historical retrieval offers credible savings over repeated prose searches. Maintaining parallel constant-blind projections creates ongoing editorial work. |
| 3 | **5A — Arithmetic oracles** | **Revise bounded wrapper, retain arithmetic core** | D38, I32, Q3. Exact reusable calculations offer substantial auditability benefits over disposable scripts. |
| 4 | **4 — Operation-first retrieval** | **Pilot** | Binary-base qualifications and re-grounding are appropriate. Comparative effectiveness against an abstract prompt without historical context remains unknown. |
| 5 | **6 — Lean weakening** | **Pilot** | The protocol distinguishes conditional sufficiency, axiom hygiene and actual premise applicability. Setup cost is modest. I17 remains deferred. |
| 6 | **2 — Evolutionary search** | **Correct evaluator and defer routine adoption** | D37, D39, I1. Highest engineering burden. The supplied finite-scale comparison favors simpler random proposals. |

Multiplier 5B remains appropriately deferred.

### Mathematical and engineering coverage

| Obligation | Static assessment |
|---|---|
| BBP and affine enclosures | The conservative remainder and negative-multiplier endpoint reversal are consistent. D37 concerns validation before enclosure. |
| Rational period integration | The even/odd decomposition, \(J_r\) recurrence, logarithmic coefficient and \(A\pi-B+C\log2\) sign convention are consistent. |
| Wronskians and Padé | The cleared determinant and singular consistent-system treatment are coherent. |
| Single-anchor geometry | The inclusive circular-distance comparison, Turán floor, partial-fraction heights, finite witnesses and quantifier distinctions are coherent. |
| `wall_F` asymptotic certificate | The rational three-cycle and late collision ratio \((L_r-3)/(3(L_r-1))\to1/3\) support strict rejection below \(1/3\). |
| Numerical search | Sampled eligibility, three-valued contraction, adaptive preperiod scans and archive ranking retain their intended distinctions, subject to D37 and D39. |
| Clean-room retrieval | The supplied curated projections and requested lexical fixtures appear consistent. Semantic inspection remains necessary. |
| All-scale nonvanishing, cancellation, convergence and dispersion | Explicitly retained as open obligations. |
| Universal hexadecimal visitation of π | Open. |

The reported pilot’s `16` versus `21` unique eligible sampled signatures and best odd-denominator slack of `0.471718` versus `1.93077` support the existing decision to defer routine MAP-Elites adoption. The sentinel participates in eligibility and cannot independently establish generalization.

### Verification record and limitations

I read and applied all three supplied guides in full.

| Guide | Supplied SHA-256 prefix |
|---|---|
| `AGENTS.md` | `aa0b5e94a46b` |
| `docs/gemini-review.md` | `aa856abbedc3` |
| `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` | `01bfcae91c73` |

**Independent reviewer checks** included static inspection of the supplied patch and historical dispositions, mathematical reconstruction, target and domain filtering, verdict precedence, large-scale serialization, archive insertion, subprocess control flow, curated projections, regression coverage, dependency changes and pilot interpretation.

**Caller receipts** included successful locked synchronization, offline tests, documentation and obstruction-index validation, compact-output counts, anchor diagnostics and Git exclusion checks. I did not independently execute those checks.

The supplied diff contains no modifications to the protected Lean sources, pins, CI workflow or active sibling-worktree records. Independent live checkout inspection, unchanged-source inspection, optional binary testing and external publication verification were unavailable.

I made no file edits or Git mutations, ran no builds or probes, contacted no network services, installed no packages and launched no agents.

**Acceptance disposition — blocked.** All four specific Pass 9 defects are addressed. Three new defects remain. D37 and D38 have the highest priority. The confirmed defects require disposition and focused independent re-review of substantive repairs before acceptance.
~~~~~

#### Caller Dispositions on Pass 10 Findings (`D37–D39`, `I1`, `I17`, `I31–I33`, `Q1`, `Q3`)

- **D37 (Medium — Upfront validation of `target_r != 0` and `target_s` before candidate evaluation across direct and isolated runners) — Implemented:** Added `_validate_affine_target` (`tools/gate_harness/oracles.py`) rejecting `bool`, nonfinite `float`, and `target_r == 0` with `ValueError`, and invoked it at the beginning of `evaluate_callable_candidate`, `evaluate_approximant_window`, `evaluate_approximant_family_gate1`, `cli.run_probe`, `evaluate_script_candidate_isolated`, and the isolated subprocess worker (`tools/evo_search/evaluator.py`) *before* calling `pair_fn` or checking `A_n == 0` / duplicate approximants. Verified across duplicate `(1, 3)`, zero-coefficient `(0, 1)`, and distinct `(n, 3n + 1)` scripts with `TARGET_R = 0` (`ValueError` in `run_probe`, `STATUS_EXECUTION_ERROR`—never `STATUS_GATE0_REJECTED`—in `evaluate_script_candidate_isolated`) in `tests/test_evo_search.py`.
- **D38 (Medium — Reject nonfinite/boolean `deadline_monotonic` before `Popen` and cap by `min(rel_deadline, deadline_monotonic)`) — Implemented:** Updated `run_bounded_subprocess` (`tools/gate_harness/oracles.py`) to reject `bool` and nonfinite (`inf`, `-inf`, `nan`) `timeout_sec` and `deadline_monotonic` with `ValueError` before `subprocess.Popen`, and to enforce `min(now + timeout_sec, float(deadline_monotonic))` when `deadline_monotonic` is set. Verified with mocked `Popen` regressions asserting `Popen` is never called for `inf`, `-inf`, `nan`, `True`, or expired `deadline_monotonic` in `tests/test_gate_harness.py`.
- **D39 (Low — Object-identity check `any(ev is evaluation for ev in retained)` in `MapElitesArchive.insert`) — Implemented:** Replaced candidate-ID comparison with `any(ev is evaluation for ev in retained)` in `MapElitesArchive.insert` (`tools/evo_search/loop.py`), verified by the same-ID, distinct-signature `top_k_per_cell=1` regression (`(1, 3), (7, 22), (113, 355)` vs. `(2, 4), (14, 44), (226, 710)`) in `tests/test_evo_search.py`.
- **I31 (Updated `320 * log_16(3) ~= 126.8` in `twist_pow3.applicability_notes`) — Implemented:** Updated `127.1` to `126.8` ($80 \log_2(3) \approx 126.797$) in `tools/gate_harness/models.py` and verified in `tests/test_gate_harness.py`.
- **I32 (Strict integer validation across remaining public arithmetic parameters) — Implemented:** Applied `_require_int` across `certified_pi_interval`, `certified_affine_pi_interval`, `dyadic_odd_split`, `padic_valuation`, `evaluate_padic_shadow_profile`, `evaluate_approximant_window`, `evaluate_approximant_family_gate1`, `dalzell_lucas_pair`, `rat_hex_near_collision_count`, `min_same_cell_collision_pairs`, and `min_circular_near_collision_pairs`; verified negative regressions (`True`, `False`, `1.5`) in `tests/test_gate_harness.py`.
- **I33 (Show `--output-json` in `docs/proof-workflow.md` Gate 1 workflow to retain complete `OracleReceipt` evidence) — Implemented:** Added `--output-json /tmp/pi-gate1-dispersion.json` to the `gate1-approximant-dispersion` example and documented the distinction between compact `--format markdown` summaries and full JSON `OracleReceipt` retention in `docs/proof-workflow.md`.
- **I1, I17, Q1, Q3 — Acknowledged & Preserved:** Retained the deferred Scout `(S1)` held-out comparison (`I1`), deferred separate $\tau_{\mathrm{TM}}$ 16th gallery control (`I17`), caller checkout attestation (`Q1`), and optional live `gp`/`z3` binary qualification (`Q3`).

---

### 4.11 Pass 11 — Recheck Review (`session id: 01a2b181-2544-7831-a02e-78f1fd79572f`)

- **Reviewer model & invocation:** Fresh, uninvolved `gpt-6.3-astra` via `codex exec -m gpt-6.3-astra --disable code_mode_host --web-search disabled --no-subagents --no-read-memories --ephemeral -s read-only` (`3m49s`, `241,913` tokens, exit `0`).
- **Reviewed scope & hashes:** 22 staged files against baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a` (`/tmp/pi-multipliers-phase12-review-pass11/diff.patch`, `811,203` bytes, SHA-256 `3709a676a1e25d991259a00a762d9a61f9bb42b66259bdfa2e3091951a156b2b`; inline packet `/tmp/pi-multipliers-phase12-review-pass11/review_packet.md`, `873,224` bytes, SHA-256 `9a5968fa3eccc92f14628da0c0b078242cc649a28bdfbbb17cfb23415c8db5c8`).

#### Verbatim Pass 11 Reviewer Response

~~~~~text
## 1. Brief verdict

**Changes required before acceptance.**

The three specific Pass 10 defects, D37–D39, are addressed. The corresponding improvements I31–I33 are also implemented.

Two additional engineering defects remain. The more consequential one is that the exported callable evaluator can still bypass its cooperative timeout through an explicit absolute deadline. A separate subprocess communication issue can misclassify valid candidate evaluations as infrastructure failures.

The patch establishes useful pre-Lean discovery infrastructure and finite-scale operational evidence. The supplied pilot supports continued deferral of routine evolutionary search. No mathematical progress on `V`, `Hπ`, M4, or `PiHexadecimalDisjunctivity` is established.

**Reviewed revision** — All 22 supplied staged-file diffs on `meta/process`, baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a`, supplied patch SHA-256 `3709a676a1e25d991259a00a762d9a61f9bb42b66259bdfa2e3091951a156b2b`, 811,203 bytes. Checkout identity remains caller-attested.

## 2. Defects

### Resolved prior defects

| ID | Assessment |
|---|---|
| D1–D36 | The previously challenged examples retain their substantive corrections. The new findings below concern additional execution paths. |
| **D37** | `_validate_affine_target` validates the effective multiplier and offset before pair evaluation and mathematical rejection. The isolated worker validates script-derived declarations. The duplicate, zero-coefficient and distinct-pair regressions cover the original counterexamples. |
| **D38** | `run_bounded_subprocess` rejects Boolean and nonfinite deadlines before `Popen`, rejects expired deadlines, and uses the earlier relative or absolute deadline. D40 concerns the separate callable evaluator. |
| **D39** | Both archive retention paths now use object identity. The same-ID, distinct-signature regression exercises the original discarded-candidate case. |

### New defects

Both findings concern the current implementation. Confidence in the identified control flow is high. The proposed repairs and additional regressions are untested.

#### D40 — Medium · The callable evaluator still permits an explicit deadline to defeat its timeout

**Location** — `tools/evo_search/evaluator.py`, `evaluate_callable_candidate`, approximately lines 550–620.

The exported evaluator validates `timeout_sec` but accepts `start_monotonic` and `deadline_monotonic` without equivalent validation.

It then selects its deadline using:

```python
deadline = deadline_monotonic if deadline_monotonic is not None else (t0 + timeout_sec)
```

Consequently, this supported invocation bypasses the cooperative timeout checks.

```python
evaluate_callable_candidate(
    "late_invalid",
    "custom",
    slow_zero_a,
    scales=(1, 2),
    timeout_sec=0.01,
    deadline_monotonic=float("inf"),
)
```

Here `slow_zero_a` can be the existing regression callable that sleeps for 0.06 seconds before returning `(0, 1)`.

Every `time.monotonic() >= deadline` comparison remains false. The result is `STATUS_GATE0_REJECTED`, despite exhaustion of the supplied finite timeout. A `NaN` deadline has the same comparison problem.

A later finite absolute deadline also supersedes the relative allowance.

The ordinary period evaluator supplies a consistent internally calculated deadline, and the isolated runner retains its separate parent deadline. This finding does not invalidate the recorded default pilot.

**Consequence** — The public callable API can still count an over-budget result as a mathematical rejection or eligible construction.

**Repair** — Validate supplied timing overrides and enforce the earlier of the finite relative and absolute deadlines. Alternatively, make the timing overrides private to the period-evaluation implementation. Add a controlled-clock regression covering a nonfinite deadline and a later finite deadline followed by an over-budget invalid pair.

#### D41 — Medium · Ordinary candidate output can corrupt the isolated evaluator’s result protocol

**Location** — `tools/evo_search/evaluator.py`, `evaluate_script_candidate_isolated`, worker construction and parent payload parsing, approximately lines 1320–1550.

The isolated worker executes the candidate with its normal stdout available and subsequently emits its JSON result using:

```python
print(json.dumps(ev.to_dict()))
```

The parent reconstructs the evaluation using:

```python
payload = json.loads(stdout_s.splitlines()[-1])
```

Consider a trusted candidate script containing a small progress indicator.

```python
def gate1_pair(n):
    print(".", end="")
    return (1, 3)
```

At scales `(1, 2)` and sentinel `4`, the callable evaluator detects duplicate approximants and produces a mathematical rejection with three sampled pairs.

The isolated worker instead emits a final line beginning with:

```text
...{"candidate_id": ...
```

The parent cannot deserialize that line and returns `STATUS_EXECUTION_ERROR`. The output is far below the configured streaming limit.

The current flood regression exercises excessive output. It does not exercise ordinary unterminated progress output.

**Consequence** — A valid receipt-producing candidate can lose its mathematical classification and replay evidence solely because it prints a progress indicator. This compromises the advertised isolated-runner parity and failure accounting.

**Repair** — Separate the worker’s result channel from ordinary candidate output. A small implementation could redirect ordinary Python candidate stdout to the bounded diagnostic stream during module loading and evaluation, reserving stdout for the result. A dedicated framed result channel would provide stronger separation.

Add a regression requiring the example above to return `STATUS_GATE0_REJECTED` with its three sampled pairs intact. Include an eligible candidate with the same progress indicator.

## 3. Nonblocking improvements

### Resolved prior improvements

| ID | Assessment |
|---|---|
| I2–I16, I18–I30 | The previously reviewed corrections remain substantially implemented. |
| **I31** | The corrected approximation agrees with \(320\log_{16}3=80\log_2 3\approx126.797\). The required inequality \(93<126.797\) holds. |
| **I32** | Strict integer validation is present across the named arithmetic, window, collision and anchor interfaces. The supplied negative fixtures cover the principal Boolean and fractional cases. |
| **I33** | The standard Gate 1 workflow now supplies `--output-json` and distinguishes compact Markdown from full retained oracle evidence. |

### Retained prior improvements

**I1 — Comparative effectiveness study.** Implementation report §2. The deferred Scout S1 study remains appropriate. Reserve genuinely unseen scales and compare distinct surviving signatures, elapsed time, infrastructure failures, numerical uncertainty and review effort against random sampling or enumeration.

**I17 — Separate sharp Thue–Morse control.** `tools/gate_harness/models.py`, `thue_morse_tau_prefix`. Retain the existing deferral under the agreed 15-entry gallery contract.

### New improvements

**I34 — Expose the finite predicate parameters in built-in Gate 0 receipts.**

**Location** — `tools/gate_harness/cli.py`, `_pred_top_octave`, `_pred_multishift_shift3_hits_interior`, `run_probe` and `format_markdown_receipt`.

The top-octave probe checks a 90% survival threshold at `n=78`. The multishift probe searches for a hit over `15 <= n <= 42`.

These finite choices are visible in the source but absent from the returned predicate description. The latter probe’s `PASS` can consequently be read without knowing that its premise was a bounded existential observation.

Include a small `predicate_params` object in the built-in receipts and display it in Markdown. This is a low-cost current-scope improvement to mathematical interpretability and replayability.

**I35 — Distinguish caller-asserted symbolic provenance from evaluator-produced provenance.**

**Location** — `tools/evo_search/evaluator.py`, `evaluate_callable_candidate`, `target_pinning_mode` and construction of `open_obligations`.

A caller can explicitly supply `target_pinning_mode="sampled_scales_symbolic_pi_integral"` without supplying an integral receipt. The evaluator then omits `unproved_analytic_identity_pinning_limit_to_target_theta`.

The built-in period evaluator supplies genuine integral evidence, and the isolated worker uses the conservative callable default. The concern applies to reuse of the exported callable interface.

Consider reserving the symbolic designation for the period evaluator or recording whether the designation was caller-asserted. This would make future archive consumers less dependent on undocumented calling conventions. Current scope, modest interface cost.

## 4. Open questions or missing evidence

### Resolved prior questions

**Q2, Q4–Q12** — The previously supplied corrections and supporting evidence remain present, including the exact pilot double replay, revised gallery count, construction-specific attribution, finite-anchor reconciliation and representation-free real screening.

### Remaining prior questions

**Q1 — Independent checkout identity.** The execution host rejected my read-only inspection request with `code-mode host is disabled`. I did not retry through another interface. The supplied inline patch and caller attestation establish the available review scope. Confirmation of the final staged hash, byte count, baseline, guide revisions and protected-file exclusions remains with the supervisor.

**Q3 — Live optional adapters.** Actual GP and Z3 compatibility remains independently unverified. The two-phase SMT mocks, false-`unsat` cross-check and GP order-minimality checks provide useful evidence within the explicitly qualified adapter contract. Existing deferral remains appropriate.

**New questions — None.**

## 5. Tooling investment summary and coverage

### Investment decisions

Expected effects on research effectiveness and cost remain qualitative. Comparative proof productivity has not been measured.

| Priority | Multiplier | Decision | Evidence and tradeoff |
|---|---|---|---|
| 1 | **1 — Countermodel harness** | **Retain for controlled use** | D37 resolved, I31–I33 implemented. High recurring screening value compared with ad hoc countermodel analysis. I34 improves interpretation of finite premises. |
| 2 | **3 — Obstruction index** | **Adopt** | Compact historical retrieval offers credible savings over repeated prose searches. Maintaining parallel projections carries recurring editorial cost. |
| 3 | **5A — Arithmetic oracles** | **Retain core, qualify adapters** | D38 resolved, Q3 deferred. Exact arithmetic and canonical receipts offer substantial auditability benefits over disposable calculations. |
| 4 | **4 — Operation-first retrieval** | **Pilot** | The binary-base qualifications and re-grounding procedure are appropriate. Comparative benefit over an abstract prompt without historical context remains unknown. |
| 5 | **6 — Lean weakening** | **Pilot** | Modest setup cost. The protocol distinguishes conditional sufficiency, axiom hygiene and actual premise applicability. I17 remains deferred. |
| 6 | **2 — Evolutionary search** | **Correct evaluator and defer routine adoption** | D39 resolved. D40–D41 affect evaluation accounting. I1 and I35 address comparative effectiveness and provenance. |

Multiplier 5B remains appropriately deferred.

### Mathematical and engineering coverage

| Obligation | Static assessment |
|---|---|
| BBP and affine enclosures | Conservative rational tail bound, integer-based precision scaling and negative-multiplier endpoint reversal are consistent. |
| Rational period integration | Even/odd decomposition, \(J_r\) recurrence, logarithmic coefficient and \(A\pi-B+C\log2\) sign convention are coherent. |
| Wronskians and Padé | Cleared-determinant divisibility and normalized consistent singular-system handling are coherent. |
| Single-anchor geometry | Inclusive circular distance, Turán floor \(1/15\), reduced partial-fraction heights, finite witnesses and quantifier distinctions are consistent. |
| `wall_F` asymptotic obstruction | The rational three-cycle yields late collision ratio \((L_r-3)/(3(L_r-1))\to1/3\) from below, supporting strict rejection below \(1/3\). |
| Numerical eligibility | Three-valued contraction, adaptive preperiod scans and archive representative selection preserve the intended mathematical distinctions, subject to D40–D41. |
| Clean-room retrieval | The supplied projections and requested lexical fixtures appear consistent. Semantic inspection remains necessary under the documented protocol. |
| All-scale nonvanishing, cancellation, convergence and dispersion | Explicitly retained as open obligations. |
| Universal hexadecimal visitation of π | Open. |

The supplied pilot favors random proposals on both principal reported discriminators.

| Finite-scale metric | MAP-Elites | Random proposals |
|---|---:|---:|
| Evaluations | 28 | 28 |
| Unique eligible sampled signatures | 16 | 21 |
| Occupied diversity cells | 3 | 3 |
| Best `Delta_odd` | 0.471718 | 1.93077 |

The sentinel participates in eligibility and cannot independently establish generalization. The existing I1 deferral is supported by these results.

### Verification record and limitations

I read and applied all three supplied guides in full.

| Guide | Supplied SHA-256 prefix |
|---|---|
| `AGENTS.md` | `aa0b5e94a46b` |
| `docs/gemini-review.md` | `aa856abbedc3` |
| `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` | `01bfcae91c73` |

**Independent reviewer checks** included static inspection of the supplied patch and historical dispositions, formula reconstruction, affine validation, subprocess and callable deadline control flow, worker communication, archive retention, lexical guards, regression coverage, dependency changes and pilot interpretation.

**Caller receipts** included successful locked synchronization, offline unit tests, documentation and obstruction-index validation, compact-output counts, anchor diagnostics and Git exclusion checks. I did not independently execute those checks.

The supplied patch contains no modifications to protected Lean sources, pins, CI workflow or active sibling-worktree records. Independent live checkout inspection, unchanged-source inspection, optional binary testing and external publication verification were unavailable.

I made no file edits or Git mutations, ran no builds or probes, contacted no network services, installed no packages and launched no agents.

**Acceptance disposition — blocked.** All three Pass 10 defects are addressed, and all three new Pass 10 improvements are implemented. Two new engineering defects remain. D40 has the higher priority because it can contaminate mathematical rejection counts. Both confirmed defects require disposition and focused independent re-review of substantive repairs before acceptance.
~~~~~

#### Caller Dispositions on Pass 11 Findings (`D40–D41`, `I1`, `I17`, `I34–I35`, `Q1`, `Q3`)

- **D40 (Medium — Validate `start_monotonic` and `deadline_monotonic` and enforce `min(entry_clock + timeout_sec, rel_deadline, deadline_monotonic)` in `evaluate_callable_candidate`) — Implemented:** Updated `evaluate_callable_candidate` (`tools/evo_search/evaluator.py`) to reject `bool` and nonfinite (`inf`, `-inf`, `nan`) `start_monotonic` and `deadline_monotonic` with `ValueError`, and to cap `deadline` by `min(entry_clock + float(timeout_sec), t0 + float(timeout_sec), float(deadline_monotonic))` so timing overrides can never extend the cooperative allowance past `timeout_sec`. Verified with nonfinite negative fixtures and a controlled-clock regression (`timeout_sec = 0.01`, `deadline_monotonic = 9999.0`, over-budget `(0, 1)` callable returning `STATUS_TIMEOUT`, never `STATUS_GATE0_REJECTED`) in `tests/test_evo_search.py`.
- **D41 (Medium — Dedicated non-inheritable result descriptor `res_fd` separating isolated worker JSON payload from candidate `stdout` / fd-1 writes) — Implemented:** Updated the isolated subprocess worker in `evaluate_script_candidate_isolated` (`tools/evo_search/evaluator.py`) to duplicate file descriptor `1` to a dedicated non-inheritable descriptor `res_fd` (`os.dup(1); os.set_inheritable(res_fd, False)`) and redirect OS file descriptor `1` and Python `sys.stdout` to `stderr` (`os.dup2(2, 1); sys.stdout = sys.stderr`) prior to module execution and evaluation, writing only the final serialized JSON result to `res_fd`. Candidate progress output (`print('.', end='')` and `os.write(1, b'#')`) remains bounded under `max_output_bytes` via `stderr` without corrupting the JSON result channel; verified on both rejected (`STATUS_GATE0_REJECTED`, 3 sampled pairs) and eligible (`STATUS_ELIGIBLE`, 3 sampled pairs) progress-printing scripts in `tests/test_evo_search.py`.
- **I34 (Expose finite `predicate_params` in built-in `Gate 0` receipts and Markdown summaries) — Implemented:** Added optional `predicate_params` to `evaluate_gate0_predicate` (`tools/gate_harness/models.py`) and `cli.py` (`gate0-top-octave-poles`, `gate0-diophantine-mu2`, `gate0-multishift-delta17`, and custom `PREDICATE_PARAMS`), rendered in `format_markdown_receipt` and verified in `tests/test_gate_harness.py`.
- **I35 (Require value-matched `rational_period_integral_pi` receipts across all evaluated scales for `sampled_scales_symbolic_pi_integral` provenance) — Implemented:** Added `_has_verified_symbolic_pi_integral_receipts` (`tools/evo_search/evaluator.py`) so `evaluate_callable_candidate` downgrades caller-asserted `target_pinning_mode="sampled_scales_symbolic_pi_integral"` without value-matched `period_integral_receipts` to `"caller_asserted_unverified_symbolic_claim"` and retains `"unproved_analytic_identity_pinning_limit_to_target_theta"` in `open_obligations`; verified in `tests/test_evo_search.py`.
- **I1, I17, Q1, Q3 — Acknowledged & Preserved:** Retained the deferred Scout `(S1)` held-out comparison (`I1`), deferred separate $\tau_{\mathrm{TM}}$ 16th gallery control (`I17`), caller checkout attestation (`Q1`), and optional live `gp`/`z3` binary qualification (`Q3`).

---

### 4.12 Pass 12 — Recheck Review (`session id: 01a2b18b-1074-7912-aa47-aa75f7e7c141`)

- **Reviewer model & invocation:** Fresh, uninvolved `gpt-6.3-astra` via `codex exec -m gpt-6.3-astra --disable code_mode_host --web-search disabled --no-subagents --no-read-memories --ephemeral -s read-only` (`3m8s`, `307,613` tokens, exit `0`).
- **Reviewed scope & hashes:** 22 staged files against baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a` (`/tmp/pi-multipliers-phase12-review-pass12/diff.patch`, `841,678` bytes, SHA-256 `99c4875cae8bb105b6d3cfb9197ccdbbc350146be70ec13b319695c1df3a4290`; inline packet `/tmp/pi-multipliers-phase12-review-pass12/review_packet.md`, `903,508` bytes, SHA-256 `00f133ac8036e4f46327d9470a8b9aec3ce3ba9928434c3dfa1a2372f9f17654`).

#### Verbatim Pass 12 Reviewer Response

~~~~~text
## 1. Brief verdict

**Changes required before acceptance.** The Pass 12 patch resolves the original D40 deadline-extension case and D41 output-channel collision. I34 is implemented. I35 improves symbolic provenance, but two related correctness gaps remain in the evaluator.

The most consequential uncertainty is whether an evaluation receipt accurately reports the evidence established within its stated budget. The two remaining defects affect that contract.

**Reviewed scope** — `meta/process`, supplied baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a`, 22 staged files, supplied patch SHA-256 `99c4875cae8bb105b6d3cfb9197ccdbbc350146be70ec13b319695c1df3a4290`, 841,678 bytes. Checkout identity remains caller-attested.

## 2. Defects

### Resolved

| ID | Assessment |
|---|---|
| D40 | The callable evaluator rejects nonfinite and Boolean timing arguments and caps the deadline using both relative bounds and the supplied absolute deadline. The controlled-clock regression exercises the original late-rejection failure. |
| D41 | The dedicated non-inheritable result descriptor separates JSON from ordinary Python output and direct fd-1 writes. Both rejected and eligible script regressions exercise the repaired behavior. |

### New

#### D42 — Medium · Symbolic receipt verification escapes the final deadline check

**Location** — `tools/evo_search/evaluator.py`, `evaluate_callable_candidate`, final Gate 1 processing and `_has_verified_symbolic_pi_integral_receipts`.

The evaluator computes elapsed time and performs its final timeout check before invoking the new symbolic-receipt verifier. That verifier traverses supplied records, parses exact rational values and compares them against sampled pairs.

After verification, the evaluator can return `STATUS_ELIGIBLE` using the earlier elapsed-time measurement without checking the clock again.

Consequently, cooperative evaluation can finish over budget while reporting eligibility and understating elapsed time. The relative timing baseline also begins after initial parameter normalization and evaluation-context preparation.

**Repair, current scope** — Establish the entry clock before setup and perform a final deadline check after symbolic verification, preserving completed evidence on timeout. Compute the successful elapsed time at that boundary.

**Smallest regression** — Use an otherwise eligible Dalzell candidate and a controlled clock that crosses the deadline during symbolic receipt verification. Require `STATUS_TIMEOUT` and retained sampled evidence.

High confidence in the control-flow finding. Proposed repair and regression are untested.

#### D43 — Medium · Early failures can retain unverified symbolic target-pinning credit

**Location** — `tools/evo_search/evaluator.py`, `evaluate_callable_candidate`, `_failed_evaluation` and `_has_verified_symbolic_pi_integral_receipts`.

The initial downgrade handles absent receipts. For a nonempty supplied receipt collection, full value matching occurs only near successful completion.

Consider a callable returning `(0, 1)` with the requested symbolic pinning mode and `period_integral_receipts=[{}]`. The zero-coefficient rejection occurs before full receipt verification. The failure path can retain the symbolic pinning designation despite having no matching integral receipt.

The rejection itself is appropriate. Its provenance is inaccurate, undermining the replayable rejection-record contract. The failure constructor also leaves the relevant analytic obligation absent.

**Repair, current scope** — Default externally requested symbolic credit to unverified. Promote it only after the applicable receipt checks have succeeded. Preserve the outstanding analytic obligation wherever the symbolic designation remains unverified.

**Smallest regression** — Cover zero-coefficient and duplicate-approximant early rejections with malformed, nonempty receipt collections. Check the serialized pinning mode and obligations alongside the rejection status.

High confidence in the finding. Proposed repair is untested.

## 3. Nonblocking improvements

### Resolved

- **I34** — The built-in predicate parameters are exposed and rendered, including the top-octave anchor and threshold and the finite multishift range.
- **I35, partially implemented** — Successful evaluations now check sampled receipt values, and missing evidence causes a downgrade. D43 identifies the remaining failure-path gap.

### New

**I36 — Distinguish receipt consistency from independent symbolic verification.**
`tools/evo_search/evaluator.py`, `_has_verified_symbolic_pi_integral_receipts`.

A supplied dictionary can contain matching operation, scale and result fields while its polynomial parameters are missing or inconsistent. Value matching establishes consistency with the reported result fields. It does not independently establish the integral identity.

Consider distinguishing internally generated symbolic receipts from externally supplied, value-matched records. Alternatively, replay the integral from bounded canonical inputs before granting independently verified status. The first option has lower recurring cost. Current-scope provenance improvement, untested.

**I37 — Qualify the telescoping collapse summary by anchor range.**
`tools/gate_harness/models.py`, `tele_star.summary`, and `docs/obstructions-index.json`, `OBS-BBP-C4-5ADIC-GRID-TELESCOPING`.

The executable profile correctly starts its eventual collapse certificate at \(r=2\), whereas the prose describes 100% collision collapse without that qualification.

At \(r=1\), the harness has \(N=3,\ k=1,\ L=2\), giving

\[
R^*_{3,1}=16^4+\frac{128}{12375}.
\]

The circular separation of its two shifts is \(128/825>1/16\), agreeing with the stored zero-collision witness. State the \(r\ge2\) qualification in both summaries to prevent overgeneralization. Low-cost documentation improvement.

**I38 — Apply single-line validation to the constant-blind projections.**
`tools/query_obstructions.py`, `validate_obstructions_index` and `format_compact_entries`.

The raw index receives single-line validation. The separately curated projection strings receive leakage checks without equivalent line validation. Embedded newlines in a future projection could therefore defeat the compact renderer's three-lines-per-entry accounting.

Apply the same string and line-separator checks to projected fields. The current 31-line projection remains consistent with the supplied evidence. Low-cost maintenance improvement.

## 4. Open questions or missing evidence

**Q1 — Checkout identity, caller-attested.** The read-only inspection host returned `code-mode host is disabled`. I did not retry through another interface. The supervisor's existing attestation remains the available evidence for baseline, staged hash, byte count, guide hashes and protected-file exclusions.

**Q3 — Live optional backends, deferred.** Actual GP and Z3 compatibility remains unverified. The mock-tested qualification is appropriate. Retain the existing reconsideration trigger when live binaries become available.

**New acceptance-blocking questions — None.** D42 and D43 are supported defects requiring disposition.

## 5. Tooling investment summary and coverage

### Mathematical and experimental obligations

| Obligation | Reviewed status | Downstream significance |
|---|---|---|
| Gallery implication falsification | Explicit premise, conclusion, domain and scope checks | Useful for retiring genuinely contradicted candidate implications |
| Single-anchor dispersion | Finite witnesses and quantified collapse profiles | The eventual and cofinal distinctions remain essential |
| Symbolic period integration | Sampled identities with explicit all-scale obligations | D43 limits the reliability of externally supplied provenance |
| Evolutionary search effectiveness | One matched-budget deterministic comparison | Insufficient evidence for routine adoption |
| Universal hexadecimal visitation | Open | No finite experiment discharges this obligation |

Static reconstruction supports the rational period-integral recurrence, odd-power logarithmic contribution, affine interval endpoint reversal, dyadic preperiod calculation and inclusive circular-distance comparison.

The `wall_F` three-cycle gives the stated eventual collision ratio \((L-3)/(3(L-1))\), approaching \(1/3\) from below. The generic-base sparse-periodic obstruction also survives the binary boundary, with maximum shift at most \(4/7<3/5\) for \(b\ge2,\ m\ge3\).

### Investment decisions

Expected benefits and maintenance costs are qualitative.

| Priority | Multiplier | Decision and evidence |
|---|---|---|
| 1 | 1 — Falsification harness | **Retain.** Reusable scope-sensitive screening offers substantial potential benefit over manual countermodel reconstruction. I34 implemented, I37 and deferred I17 remain relevant. |
| 2 | 3 — Obstruction index | **Retain.** Faster retrieval than repeated historical searches, with modest ongoing editorial costs. I37–I38. |
| 3 | 5A — Arithmetic oracles | **Retain the exact core and qualify optional adapters.** Reusable arithmetic and receipts improve reproducibility over disposable scripts. Q3 remains deferred. |
| 4 | 4 — Operation-first retrieval | **Pilot.** Low setup cost. Current projections and mandatory re-grounding support the intended separation. I38 addresses maintenance risk. |
| 5 | 6 — Lean weakening | **Pilot.** Explicit hypothesis comparison, downstream instantiation and immediate applicability screening provide useful safeguards over informal weakening. |
| 6 | 2 — Evolutionary search | **Revise and defer routine adoption.** D42–D43, I36 and deferred I1. Highest maintenance burden and weakest comparative evidence. |

The reported 28-evaluation comparison favors random proposals on both distinct eligible sampled signatures, **21 versus 16**, and best finite-scale odd-denominator slack, **1.93077 versus 0.471718**. Both populated three cells. The sentinel participates in selection, leaving I1's independent unseen-scale comparison outstanding.

Multiplier 5B remains appropriately marked **To be implemented later**.

### Verification record

I read and applied all three supplied guides in full.

| Guide | Supplied SHA-256 prefix |
|---|---|
| `AGENTS.md` | `aa0b5e94a46b` |
| `docs/gemini-review.md` | `aa856abbedc3` |
| `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` | `01bfcae91c73` |

**Independent reviewer coverage** included static inspection of the supplied patch, prior review dispositions, mathematical formulas, evaluator control flow, worker descriptor handling, receipt provenance, lexical guards, tests and workflow contracts.

**Caller-supplied evidence** included successful locked synchronization, offline unit tests, documentation validation covering 127 tracked Markdown files, 20 validated obstruction entries, 31-line compact output and Git whitespace and protected-file checks. I did not independently execute these checks.

No files were edited, Git state mutated, builds or probes executed, packages installed, network services contacted or agents launched.

The reviewed work establishes no mathematical progress on `V`, `Hπ`, M4 or `PiHexadecimalDisjunctivity`. The supplied scope preserves the protected Lean, dependency, CI and sibling-worktree records.

**Acceptance disposition — blocked pending D42 and D43, followed by focused independent re-review of the substantive repairs.**
~~~~~

#### Caller Dispositions on Pass 12 Findings (`D42–D43`, `I1`, `I17`, `I36–I38`, `Q1`, `Q3`)

- **D42 (Medium — Record call-entry clock before setup and perform final post-verification deadline check before granting `STATUS_ELIGIBLE`) — Implemented:** Updated `_evaluate_callable_candidate_impl` (`tools/evo_search/evaluator.py`) to record `entry_clock = time.monotonic()` at call entry prior to parameter normalization and evaluation-context construction, check `deadline_monotonic` across scale replays inside `_classify_symbolic_pi_integral_receipts`, and execute a final `final_now = time.monotonic()` check (`if final_now >= deadline:`) *after* symbolic receipt verification—returning `STATUS_TIMEOUT` with all completed `sampled_pairs`, `gate1_summary`, and `sentinel_contraction` preserved on timeout and computing `elapsed = final_now - t0` at that final boundary on `STATUS_ELIGIBLE`. Verified with a controlled-clock Dalzell regression crossing `deadline` specifically during symbolic receipt verification (`STATUS_TIMEOUT`, `elapsed_sec >= 1.24`, 3 `sampled_pairs`, `gate1_summary` retained) in `tests/test_evo_search.py`.
- **D43 (Medium — Default externally requested symbolic credit to unverified across all early failures and retain analytic target-pinning obligation on failure records) — Implemented:** Updated `_evaluate_callable_candidate_impl`, `_failed_evaluation` (`tools/evo_search/evaluator.py`), and `MapElitesArchive.insert` (`tools/evo_search/loop.py`) so any externally requested `target_pinning_mode == "sampled_scales_symbolic_pi_integral"` defaults immediately to `"caller_asserted_unverified_symbolic_claim"` across all early failure/rejection branches (even when `period_integral_receipts` is nonempty, e.g. `[{}]`), promotes only after end-to-end receipt verification succeeds within `deadline`, and populates `open_obligations` (including `"unproved_analytic_identity_pinning_limit_to_target_theta"` whenever `target_pinning_mode != "sampled_scales_symbolic_pi_integral"`) on both `CandidateEvaluation.to_dict()` and archive rejection/failure records. Verified on both zero-coefficient `(0, 1)` and duplicate-approximant `(1, 3)` early rejections with `period_integral_receipts=[{}]` in `tests/test_evo_search.py`.
- **I36 (Distinguish receipt value consistency from independent symbolic integral verification) — Implemented:** Separated internal verified `evaluate_period_candidate` provenance (`_internal_verified_symbolic_pinning=True`, zero extra replay cost during MAP-Elites search) from external `evaluate_callable_candidate` calls, where `_classify_symbolic_pi_integral_receipts` (`tools/evo_search/evaluator.py`) independently replays `rational_period_integral_pi` from bounded canonical `parameters["numerator_poly_coeffs"]` (`degree <= 512`) and `parameters["denom_power"]` (`<= MAX_DENOM_POWER`) before granting `"sampled_scales_symbolic_pi_integral"`, classifying value-matched-only dicts lacking replayable polynomial parameters as `"caller_supplied_value_matched_unreplayed"` (with `"unproved_analytic_identity_pinning_limit_to_target_theta"` retained); verified both cases in `tests/test_evo_search.py`.
- **I37 (Qualify `tele_star` 100% window collision summary by `r >= 2`) — Implemented:** Updated `tele_star.summary` and `tele_star.applicability_notes` (`tools/gate_harness/models.py`) and `OBS-BBP-C4-5ADIC-GRID-TELESCOPING.killed_by` (`docs/obstructions-index.json`) to state `for anchors r >= 2 (0/1 at r = 1)`, verified in `tests/test_gate_harness.py` and `tests/test_obstructions_index.py`.
- **I38 (Apply single-line non-empty string validation to `PI_BLIND_PROJECTIONS` and compact renderer, schema boundary clarified per `I39`) — Implemented:** Shared `_validate_raw_pi_blind_projection` (`tools/query_obstructions.py`) across `validate_obstructions_index` and `project_pi_blind_entry` to enforce the exact four-key raw projection schema (`mechanism`, `killed_by`, `missing_invariant`, `reopening_trigger`) and single-line non-empty `str` values, while `format_compact_entries` independently validates its seven rendered single-line fields (`id`, `basis`, `mechanism`, `killed_by`, `missing_invariant`, `reopening_trigger`, `source`). Verified across validation, projection, and direct compact-renderer negative regressions in `tests/test_obstructions_index.py`.
- **I1, I17, Q1, Q3 — Acknowledged & Preserved:** Retained the deferred Scout `(S1)` held-out comparison (`I1`), deferred separate $\tau_{\mathrm{TM}}$ 16th gallery control (`I17`), caller checkout attestation (`Q1`), and optional live `gp`/`z3` binary qualification (`Q3`).

---

### 4.13 Pass 13 — Recheck Review (`session id: 01a2b19c-4e76-73f0-ae0a-63a11925f520`)

- **Reviewer model & invocation:** Fresh, uninvolved `gpt-6.3-astra` via `codex exec -m gpt-6.3-astra --disable code_mode_host --web-search disabled --no-subagents --no-read-memories --ephemeral -s read-only` (`3m24s`, `316,447` tokens, exit `0`).
- **Reviewed scope & hashes:** 22 staged files against baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a` (`/tmp/pi-multipliers-phase12-review-pass13/diff.patch`, `878,078` bytes, SHA-256 `838aef1f4f61f63bd29b095245a7f43383a88de04fa3531b9fac3b6ea5d289dd`; inline packet `/tmp/pi-multipliers-phase12-review-pass13/review_packet.md`, `941,358` bytes, SHA-256 `686710c3fc174ae126888d4f4a07dd5f4d23dc27f3127297c8c24b4674f05a1d`).

#### Verbatim Pass 13 Reviewer Response

~~~~~text
## 1. Brief Verdict

**Acceptance remains blocked.** The revision resolves the main D42 timeout defect and the early-rejection cases of D43. However, a timeout during the final symbolic replay can still retain verified symbolic credit and suppress an outstanding analytical obligation. A separate elapsed-time accounting defect remains for future supplied start times.

I36 and I37 are resolved by static inspection. I38 resolves the multiline-rendering problem, with a minor discrepancy between the implemented validation boundaries and the reported disposition.

**Reviewed scope** — `meta/process`, supplied baseline and HEAD `62ba510d01fc399ee253ba83493daa510c4e8f2a`, 22 staged files, 878,078-byte patch identified by SHA-256 `838aef1f4f61f63bd29b095245a7f43383a88de04fa3531b9fac3b6ea5d289dd`. Independent checkout verification remains subject to Q1.

The tooling provides credible finite-scale research diagnostics. Its effectiveness at advancing the underlying mathematical problem remains unestablished.

## 2. Defects

### Resolved and remaining prior findings

| ID | Assessment |
|---|---|
| D1–D41 | Previously resolved. No regression identified in the inspected paths relevant to this recheck. |
| D42 | **Resolved for late eligibility.** The entry clock precedes normalization, and the final deadline check follows symbolic verification. Completed diagnostics survive the timeout. |
| D43 | **Partially resolved.** Early failure and rejection records correctly downgrade externally asserted claims. The final-replay timeout case below remains. |

### D43 — Medium · Final-replay timeout retains verified symbolic credit

**Location** — `tools/evo_search/evaluator.py`, `_classify_symbolic_pi_integral_receipts`, `_evaluate_callable_candidate_impl`, `_failed_evaluation` and `_open_obligations_for_pinning_mode`. `tools/evo_search/loop.py`, `MapElitesArchive.insert`. `tests/test_evo_search.py`, controlled-clock D42 regression.

The classifier checks the deadline before each symbolic replay. Following the last successful replay, it returns `sampled_scales_symbolic_pi_integral` without another clock check.

The caller assigns that result to `target_pinning_mode` before reading `final_now`. If the last replay crosses the deadline, the subsequent timeout branch passes the promoted mode into `_failed_evaluation`.

The failure record consequently omits:

```text
unproved_analytic_identity_pinning_limit_to_target_theta
```

The archive preserves that incorrect classification in its infrastructure-failure records.

**Deterministic counterexample by control-flow inspection**

Use the existing eligible external Dalzell fixture with scales `(1, 2)` and sentinel `4`. Advance the controlled clock beyond the deadline only after the third successful symbolic replay.

The existing regression advances the clock during the first replay. That permits the following iteration's pre-replay deadline check to catch expiration. The third replay has no following iteration.

| Recorded field | Current final-replay outcome | Required outcome |
|---|---|---|
| Status | `STATUS_TIMEOUT` | `STATUS_TIMEOUT` |
| Symbolic pinning | Verified sampled-scale mode | Conservative unverified mode |
| Analytical identity obligation | Missing | Retained |
| Completed diagnostics | Preserved | Preserved |

This does not admit a late elite. It does violate the explicit contract governing analytical credit on unsuccessful evaluations.

**Repair — current task, untested.** Keep the classifier result tentative until the final deadline check succeeds. On timeout, retain the conservative external mode while preserving all completed diagnostic evidence.

Extend the controlled-clock regression to expire exclusively during the final replay. Check both the serialized evaluation and the archived infrastructure-failure record, alongside an in-budget successful replay.

**Confidence** — High in the finding. High in the proposed control-flow correction.

### D44 — Low · A future start time produces negative elapsed receipts

**Location** — `tools/evo_search/evaluator.py`, `_evaluate_callable_candidate_impl`, initialization of `entry_clock`, `t0`, `deadline` and final elapsed calculation.

The implementation accepts a finite `start_monotonic` later than the entry clock. The entry-relative deadline correctly prevents this argument from extending the evaluation allowance. Elapsed time nevertheless uses the supplied future start.

For example, consider an otherwise eligible evaluation with these controlled clock values.

| Parameter | Value |
|---|---:|
| Entry clock | 100.00 |
| Supplied start | 200.00 |
| Timeout allowance | 1.00 |
| Effective deadline | 101.00 |
| Final clock | 100.25 |
| Reported elapsed | −99.75 |

This produces an impossible timing receipt and can distort subsequent resource comparisons. It does not extend the actual deadline.

**Repair — current task, untested.** Reject a supplied start later than the entry clock, or explicitly normalize it to the entry clock. Preserve earlier start times used to include period construction and integration.

Add a controlled-clock regression covering the future-start case alongside the existing earlier-start accounting checks.

**Confidence** — High in the finding. High in either proposed correction, subject to the chosen public API contract.

## 3. Nonblocking improvements

### Prior improvements

| ID | Assessment |
|---|---|
| I36 | **Resolved.** External symbolic credit requires independent integral replay from bounded polynomial and denominator parameters. Value-only matches retain their analytical obligation. Internal period provenance remains separate. |
| I37 | **Resolved.** Both gallery documentation fields and the obstruction entry distinguish the first anchor from the eventual collapse certificate. |
| I38 | **Resolved for the reported rendering failure.** Projected multiline, blank and incompatible field values are rejected. See I39 for the narrower schema-validation distinction. |
| I1 | Retain the deferred unseen-scale effectiveness comparison before routine search adoption. |
| I17 | Retain the deferred separate `tau_TM` gallery extension. |
| I2–I16, I18–I35 | No new regression identified in the relevant previously resolved paths. |

### I39 — Clarify where exact projection keys are enforced

**Location** — `tools/query_obstructions.py`, `validate_obstructions_index`, `project_pi_blind_entry` and `format_compact_entries`. Implementation report §4.12, I38 disposition.

The validator enforces the exact four-key raw projection schema. The projection function constructs a new dictionary containing selected fields, and the compact renderer checks its seven rendered fields for type, emptiness and line separators.

Consequently, an extra raw projection key is rejected during validation but silently discarded during ordinary projection and rendering. The report describes exact-key enforcement more broadly than the implementation provides.

**Suggested change — current documentation, low cost.** Clarify this distinction in the disposition. Alternatively, share a projection-schema validator between validation and projection if direct rendering must independently reject additional raw keys.

The supplied projections remain clean. This discrepancy does not itself create a rendered leakage path.

### I40 — Strengthen the regression distinguishing replay from parameter presence

**Location** — `tests/test_evo_search.py`, I36 external symbolic receipt tests.

The valid and parameter-stripped cases exercise both endpoints of the new classifier. A value-matched receipt carrying an incorrect, well-formed polynomial would more directly exercise the independent recomputation requirement.

**Suggested check — current or later test maintenance, untested.** Change one numerator coefficient in a replayable receipt while retaining its original result fields. Require the external evaluation to withhold verified symbolic credit and retain the analytical identity obligation.

For denominator power one, increasing the constant coefficient by one changes the integral by exactly \(\pi/4\), giving a particularly simple discriminating fixture.

## 4. Open questions or missing evidence

**New acceptance-blocking questions — None.** The remaining acceptance blockers are supported defects D43 and D44.

| ID | Status and smallest investigation |
|---|---|
| Q1 | **Caller-attested checkout identity.** My read-only inspection request returned `code-mode host is disabled`. I used the supplied inline review material and did not retry through another interface. The supervisor retains responsibility for confirming the final staged hash, baseline, guide revisions and protected-file exclusions. |
| Q3 | **Deferred live optional-backend compatibility.** Actual GP and Z3 execution remains unverified by the supplied mock evidence. Retain the existing qualification until representative live comparisons are available. |
| Q2, Q4–Q12 | Previously resolved. No newly identified evidence gap requires reopening them for this focused review. |

## 5. Tooling investment summary and coverage

### Investment decisions

Expected benefits and recurring costs remain qualitative.

| Priority | Multiplier | Decision | Assessment |
|---|---|---|---|
| 1 | 3 — Obstruction index | Retain | Useful recurring retrieval advantage over manual historical searches. Maintaining two editorial projections carries a modest continuing cost. I39 concerns documentation precision. |
| 2 | 1 — Falsification harness | Retain | Reusable, conclusion-specific countermodels offer credible screening value over ad hoc examples. Mathematical metadata remains the important trust boundary. I37 is corrected. |
| 3 | 5A — Arithmetic oracles | Retain core, qualify adapters | Exact reusable arithmetic and replayable receipts justify the Python dependency cost. Live adapter qualification remains under Q3. |
| 4 | 4 — Operation-first retrieval | Pilot | Low-cost workflow intervention. Its advantage over a short abstract prompt without historical index material remains unmeasured. |
| 5 | 6 — Lean weakening | Pilot | Explicit downstream application and countermodel screening improve the discipline of informal hypothesis weakening. Research effectiveness remains unmeasured. |
| 6 | 2 — Evolutionary search | Revise, defer routine adoption | D43–D44 require correction. The supplied matched-budget random comparator remains competitive at substantially lower conceptual complexity. Retain I1. |

Multiplier 5B remains appropriately deferred.

### Mathematical and engineering coverage

**Multiplier 1.** I checked the distinction between existential and periodic Cantor models, the four-valued predicate composition, target-relative domain handling, conclusion applicability and finite versus asymptotic anchor certificates.

For I37, the first telescoping anchor has \(N=3\), \(k=1\), \(L=2\). Its accelerated shadow has fractional part

\[
\frac{128}{15\cdot25\cdot33}.
\]

The circular separation of the two sampled points is \(128/825>1/16\), confirming the stated first-anchor ratio \(0/1\). The revised eventual qualification is consistent with the telescoping remainder bound and later stored witnesses.

**Multipliers 3 and 4.** The shared BBP guard, separate constant-blind guard, camelCase handling, raw-field checks before JSON escaping and final serialization checks address the identified lexical leakage paths. Ten projected entries yield \(1+3(10)=31\) compact lines. Semantic review remains necessary. The binary-base qualifications and mandatory re-grounding steps appropriately limit the operation-first template.

**Multiplier 5A.** The rational BBP remainder bound, affine interval endpoint reversal, dyadic preperiod, determinant clearing and period-integral decomposition are consistent by inspection. In particular,

\[
J_1=\frac{\pi}{4},\qquad
J_{r+1}=\frac{2r-1}{2r}J_r+\frac{1}{2r\,2^r}
\]

matches the implemented recurrence. The odd-power substitution supplies the expected logarithmic coefficient. Large rational hexadecimal serialization addresses the default decimal-conversion limit.

The subprocess implementation provides bounded streaming capture and process-group cleanup. In-process arithmetic remains cooperatively timed, including potentially expensive SymPy operations. The distinction matters when interpreting resource guarantees.

**Multiplier 2.** The reported 28-evaluation pilot supports finite-scale operational reproducibility. Random proposals returned 21 distinct eligible sampled signatures against 16 for the evolutionary search, with best reported `Delta_odd` of `1.93077` against `0.471718`. The sentinel participates in eligibility and therefore cannot supply independent unseen-scale evidence for I1.

**Multiplier 6.** The disposable scratch protocol distinguishes the original and weakened hypotheses, requires downstream instantiation, and pairs weakening with immediate Cantor screening. Its treatment of `#print axioms` as an axiom-hygiene check is appropriate.

### Remaining mathematical obligations

| Obligation | Status |
|---|---|
| Sampled integral identities and finite window diagnostics | Computational evidence within the recorded scales |
| Eventual nonvanishing and logarithmic cancellation | Open |
| Convergence to the intended target | Open |
| Asymptotic window slack and dispersion | Open |
| Universal hexadecimal visitation and the π conjecture | Open |

The reviewed work establishes no mathematical progress on `V`, `Hπ`, M4 or `PiHexadecimalDisjunctivity`. The supplied scope preserves the protected Lean sources, pins, CI workflow and active sibling-worktree records.

### Verification record

All three supplied guides were read and applied in full.

| Guide | Supplied SHA-256 prefix |
|---|---|
| `AGENTS.md` | `aa0b5e94a46b` |
| `docs/gemini-review.md` | `aa856abbedc3` |
| `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` | `01bfcae91c73` |

**Independent reviewer checks** comprised static inspection of the supplied revision, control-flow reconstruction, mathematical formula and boundary-case analysis, regression coverage assessment, and comparison with simpler alternatives.

**Caller receipts** cover locked synchronization, passing offline tests, documentation validation of 127 Markdown files, 20 validated obstruction entries, 31-line compact output, whitespace checks and protected-file exclusions. I did not independently execute those checks.

No files were edited, Git state mutated, builds or probes run, packages installed, network services contacted or other agents launched.

**Final disposition — acceptance blocked pending correction and focused re-review of D43 and D44.** The remaining review can be narrowly confined to conservative timeout provenance, elapsed-time accounting and their serialized regression evidence.
~~~~~

#### Caller Dispositions on Pass 13 Findings (`D43`, `D44`, `I1`, `I17`, `I39–I40`, `Q1`, `Q3`)

- **D43 (Medium — Keep symbolic receipt classification tentative until after the final post-verification deadline check succeeds) — Implemented:** Updated `_evaluate_callable_candidate_impl` and `_classify_symbolic_pi_integral_receipts` (`tools/evo_search/evaluator.py`) so `_classify_symbolic_pi_integral_receipts` checks `deadline_monotonic` both before and after each scale's polynomial integral replay and `_evaluate_callable_candidate_impl` holds `tentative_pinning_mode` separate from `target_pinning_mode` until `final_now < deadline` is confirmed—passing the unpromoted conservative `target_pinning_mode` (`"caller_asserted_unverified_symbolic_claim"`) into `_failed_evaluation` whenever `final_now >= deadline` (including expiration exclusively during the final symbolic replay). Updated the controlled-clock Dalzell timeout regression in `tests/test_evo_search.py` to expire exclusively on the third (final) replay (`replay_calls["n"] == 3`) and verified conservative provenance and `"unproved_analytic_identity_pinning_limit_to_target_theta"` retention on both `ev.to_dict()` and `MapElitesArchive.infrastructure_failure_records[0]`.
- **D44 (Low — Reject future `start_monotonic > entry_clock` and clamp elapsed times non-negatively) — Implemented:** Updated `_evaluate_callable_candidate_impl` and `_failed_evaluation` (`tools/evo_search/evaluator.py`) to reject any supplied `float(start_monotonic) > float(entry_clock)` with `ValueError` while preserving earlier start times (`start_monotonic <= entry_clock`) from `evaluate_period_candidate` and clamping `elapsed_sec >= 0.0`. Verified with controlled-clock regressions covering future `start_monotonic = 200.0 > 100.0` (`ValueError`), in-budget earlier `start_monotonic = 100.0 <= 100.30` (`STATUS_ELIGIBLE`, `elapsed_sec >= 0.30`), and expired earlier `start_monotonic = 100.0` under `timeout_sec = 0.25` (`STATUS_TIMEOUT`, `elapsed_sec == 0.30`) in `tests/test_evo_search.py`.
- **I39 (Share raw projection-schema validator across `validate_obstructions_index` and `project_pi_blind_entry` and align §4.12 `I38` disposition) — Implemented:** Extracted `_validate_raw_pi_blind_projection` (`tools/query_obstructions.py`) enforcing the exact four-key raw projection schema (`mechanism`, `killed_by`, `missing_invariant`, `reopening_trigger`) and single-line non-empty strings across both `validate_obstructions_index` and `project_pi_blind_entry` (so `filter_entries(..., pi_blind=True)` also rejects unexpected raw projection keys), while `format_compact_entries` independently validates its seven rendered single-line fields; clarified §4.12 `I38` above and verified with an extra-key regression in `tests/test_obstructions_index.py`.
- **I40 (Value-matched receipt carrying an incorrect well-formed polynomial regression) — Implemented:** Added `ev_tampered_poly` (`tests/test_evo_search.py`) perturbing `numerator_poly_coeffs[0]` by `+1` (changing the denominator-power-1 integral by `+pi/4`) while keeping value-matched `result` fields intact, confirming `evaluation_status == STATUS_ELIGIBLE`, `fitness.target_pinning_mode == "caller_supplied_value_matched_unreplayed"`, and retention of `"unproved_analytic_identity_pinning_limit_to_target_theta"` in `open_obligations`.
- **I1, I17, Q1, Q3 — Acknowledged & Preserved:** Retained the deferred Scout `(S1)` held-out comparison (`I1`), deferred separate $\tau_{\mathrm{TM}}$ 16th gallery control (`I17`), caller checkout attestation (`Q1`), and optional live `gp`/`z3` binary qualification (`Q3`).

---

### 4.14 Pass 14 — Final Acceptance Recheck (`session id: 01a2b1a5-26fb-7163-8af1-03c1b713b762`)

- **Reviewer model & invocation:** Fresh, uninvolved `gpt-6.3-astra` via `codex exec -m gpt-6.3-astra --disable code_mode_host --web-search disabled --no-subagents --no-read-memories --ephemeral -s read-only` (`2m21s`, `323,962` tokens, exit `0`).
- **Reviewed scope & hashes:** 22 staged files against baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a` (`/tmp/pi-multipliers-phase12-review-pass14/diff.patch`, `905,271` bytes, SHA-256 `f6c25082ea7ccf8bfac01d95605985b859076202a88857693bc54c3a17705016`; inline packet `/tmp/pi-multipliers-phase12-review-pass14/review_packet.md`, `968,303` bytes, SHA-256 `32d8fb1365f15b910056346aefe84c1ea37efe4c985901fa58ac80ee51344c03`).

#### Verbatim Pass 14 Reviewer Response

~~~~~text
## 1. Brief verdict

**Acceptance is unblocked for the reviewed tooling and workflow scope.**

Both remaining defects, **D43 and D44**, are resolved. Both requested improvements, **I39 and I40**, are implemented with meaningful regression coverage. I found no new acceptance-blocking defect or question.

The principal remaining uncertainty is whether evolutionary search improves research effectiveness over simpler sampling. The recorded pilot supports keeping that decision deferred.

| Review scope | Revision |
|---|---|
| Branch | `meta/process` |
| Supplied baseline and HEAD | `62ba510d01fc399ee253ba83493daa510c4e8f2a` |
| Staged scope | 22 files, 905,271 bytes |
| Supplied diff SHA-256 | `f6c25082ea7ccf8bfac01d95605985b859076202a88857693bc54c3a17705016` |
| Review | Pass 14, focused independent recheck |

The revision establishes pre-Lean research tooling. It establishes no mathematical progress on `V`, `Hπ`, M4, or `PiHexadecimalDisjunctivity`.

## 2. Defects

**Remaining defects — None.**

**New defects — None.**

### D43 — Resolved · Timeout provenance

**Location** — `tools/evo_search/evaluator.py`, `_classify_symbolic_pi_integral_receipts`, `_evaluate_callable_candidate_impl`, `_failed_evaluation`; `tools/evo_search/loop.py`, `MapElitesArchive.insert`; `tests/test_evo_search.py`.

The correction addresses both relevant expiration boundaries.

- The classifier checks the deadline before and after each polynomial integral replay, including the final replay.
- The evaluator keeps the classifier's result tentative until the final deadline comparison succeeds. Expiration at equality also follows the timeout path.

The controlled-clock regression expires exclusively during the third replay and verifies that all three replays occurred. It checks the resulting timeout provenance and retained analytic obligation in both the evaluation dictionary and the archive's infrastructure-failure record.

The conservative mode remains `caller_asserted_unverified_symbolic_claim`, and `unproved_analytic_identity_pinning_limit_to_target_theta` remains outstanding.

This closes the previously identified false promotion path. The separate internal period-evaluation path retains its independently computed sampled evidence appropriately.

**Confidence — High by static inspection.**

### D44 — Resolved · Elapsed-time accounting

**Location** — `tools/evo_search/evaluator.py`, `_evaluate_callable_candidate_impl`, `_failed_evaluation`, `evaluate_period_candidate`; `tests/test_evo_search.py`.

The future-start rejection addresses the underlying timing inconsistency. Earlier starts remain valid and contribute to the same evaluation allowance. Both successful and failed evaluation receipts enforce nonnegative elapsed time.

The controlled-clock tests distinguish the three consequential cases.

| Start | Entry clock | Allowance | Expected behavior |
|---:|---:|---:|---|
| 200.00 | 100.00 | — | `ValueError` |
| 100.00 | 100.30 | 1.00 | Eligible, elapsed at least 0.30 seconds |
| 100.00 | 100.30 | 0.25 | Timeout, elapsed approximately 0.30 seconds |

The earlier-start behavior preserves combined expansion, integration and evaluation timing for built-in period candidates.

**Confidence — High by static inspection.**

The prior D1–D42 dispositions remain undisturbed by the focused changes.

## 3. Nonblocking improvements

**New improvements — None.**

### I39 — Resolved · Projection schema consistency

**Location** — `tools/query_obstructions.py`, `_validate_raw_pi_blind_projection`, `validate_obstructions_index`, `project_pi_blind_entry`, `format_compact_entries`; `tests/test_obstructions_index.py`; implementation report §§4.12–4.13.

The shared validator requires the exact four raw projection keys and rejects missing keys, additional keys, blank values, incompatible types and line separators.

Both index validation and the direct `filter_entries(..., pi_blind=True)` path consume that validator. Compact rendering independently validates its seven rendered fields.

The extra-key regression exercises the previously inconsistent entry points. The revised documentation accurately distinguishes the raw projection schema from the rendered schema.

### I40 — Resolved · Value-matched tampered polynomial

**Location** — `tests/test_evo_search.py`, `ev_tampered_poly`; `tools/evo_search/evaluator.py`, symbolic receipt classifier.

The regression is mathematically discriminating. Adding one to the constant numerator coefficient with denominator power one changes the integral by

\[
\int_0^1 \frac{1}{1+x^2}\,dx=\frac{\pi}{4}.
\]

Consequently, the original result fields cannot describe the modified polynomial even though they still match the supplied approximant pair.

The test correctly preserves finite eligibility while requiring `caller_supplied_value_matched_unreplayed` and retaining the analytic identity obligation. It distinguishes successful numerical screening from independently replayed symbolic evidence.

### Previously deferred improvements

| ID | Disposition |
|---|---|
| **I1** | Retain the deferred Scout S1 comparison against random sampling or enumeration on genuinely unseen scales, including elapsed time, failures and review effort, before routine evolutionary-search adoption. |
| **I17** | Retain the deferred separate `tau_TM` gallery entry for a later extension requiring its sharper threshold. The current 15-entry contract is coherent. |

Neither deferred improvement blocks this revision.

## 4. Open questions or missing evidence

**New questions — None.**

**Acceptance-blocking questions — None.**

### Q1 — Existing checkout-verification limitation

The execution host returned `code-mode host is disabled` for independent read-only Git inspection. I therefore rely on the supplied revision, staged-diff identity, guide hashes and protected-file exclusions.

The supervisor's existing final checkout confirmation remains the appropriate evidence for matching the reviewed packet to the publication candidate.

### Q3 — Existing optional-backend limitation

Live GP and Z3 compatibility remains unverified. The implementation and documentation appropriately qualify these adapters as mock-tested, with exact Python/SymPy fallback.

The deferred comparison against actual binaries remains appropriate when they are available. This does not block acceptance of the qualified implementation.

## 5. Tooling investment summary and coverage

### Investment decisions

| Priority | Multiplier | Decision | Assessment |
|---|---|---|---|
| 1 | **3 — Obstruction index** | Adopt | Useful recurring retrieval capability over manual historical searching. Maintaining two curated projections carries an editorial cost. |
| 2 | **1 — Falsification harness** | Adopt for screening | Reusable countermodels and explicit conclusion contracts improve consistency over ad hoc checks. Mathematical applicability still requires human judgment. |
| 3 | **5A — Arithmetic oracles** | Adopt core, qualify adapters | Exact reusable receipts justify the Python dependency cost. Optional backends retain Q3. |
| 4 | **4 — Operation-first retrieval** | Pilot | Low setup cost. Comparative benefit over an abstract prompt alone remains unmeasured. |
| 5 | **6 — Hypothesis weakening** | Pilot | Low setup cost and a credible way to expose unnecessary premises. Explicit downstream instantiation remains essential. |
| 6 | **2 — Evolutionary search** | Accept implementation, defer routine adoption | Highest maintenance cost and weakest comparative evidence. I1 governs adoption. |

Multiplier 5B remains appropriately deferred.

The reported 28-evaluation comparison favors random proposals on both distinct eligible sampled signatures, **21 versus 16**, and best finite-scale \(\Delta_{\mathrm{odd}}\), **1.93077 versus 0.471718**. Both approaches populated three diversity cells. The selection sentinel cannot serve as an independent effectiveness evaluation.

### Mathematical and engineering coverage

I cross-checked the following boundaries in addition to the four focused repairs.

| Area | Assessment |
|---|---|
| Gallery and dispersion | The existential Cantor model remains separate from the rational fixture. Domain separation, four-valued premises, finite-anchor quantifiers and the inclusive circular-distance asymptotic floor \(1/15\) are consistent with the stated screening contract. |
| Obstruction retrieval | Shared frame guards, unescaped-field checks and final serialized-output checks support the two distinct retrieval modes. Lexical screening leaves semantic review necessary. |
| Generic-base retrieval | The binary-base qualification avoids relying on an uncountable single-digit omission construction at \(b=2\). The two-step re-grounding requirement preserves target-specific scrutiny. |
| Exact oracles | The even-power integral recurrence, odd-power logarithmic contribution, affine interval endpoint ordering, dyadic preperiod calculation and reversible large-rational serialization are coherent. |
| Resource accounting | Streaming output caps, process-group cleanup and isolated parent-side deadline accounting address the identified subprocess risks. In-process evaluation remains cooperative, and operating-system resource limits remain platform-dependent. |
| Evolutionary evidence | Sampled identities, numerical eligibility, symbolic provenance and mathematical rejection retain distinct meanings. All-scale nonvanishing, logarithmic cancellation, convergence and dispersion remain open where required. |
| Lean weakening | Explicit comparison of hypotheses, downstream instantiation and immediate Cantor screening address the principal vacuity risks. Axiom inspection alone cannot establish mathematical sufficiency. |

### Verification record

I read and applied all three supplied guides in full.

| Guide | Supplied SHA-256 prefix |
|---|---|
| `AGENTS.md` | `aa0b5e94a46b` |
| `docs/gemini-review.md` | `aa856abbedc3` |
| `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` | `01bfcae91c73` |

**Independent reviewer checks** comprised static inspection of the supplied revision, control-flow tracing, deadline-boundary analysis, receipt and archive propagation, mathematical reconstruction of the tampering regression, projection-schema review and comparison with simpler research workflows.

**Caller receipts** comprised successful locked synchronization, offline unit tests, documentation validation covering 127 Markdown files, 20-entry obstruction validation, compact-output checks, Git whitespace checks and protected-file exclusions. I did not independently execute those checks.

No files were edited, Git state mutated, builds or probes executed, packages installed, network services contacted or other agents launched.

**Final disposition — Acceptance unblocked.** Pass 14 confirms two corrected defects and two implemented improvements, with no remaining confirmed defects or acceptance-blocking questions. The previously documented deferrals and verification limitations remain in force.
~~~~~

#### Final Acceptance Disposition Summary (`D1–D44`, `I1–I40`, `Q1–Q12`)

- **Defects (`D1–D44`):** All 44 defects (`D1`–`D44`) resolved and confirmed by independent read-only review (`Remaining defects — None.`, `New defects — None.`).
- **Nonblocking improvements (`I1–I40`):** `I2`–`I16` and `I18`–`I40` implemented and confirmed resolved (`New improvements — None.`); `I1` (Scout `(S1)` held-out unseen-scale effectiveness comparison against random sampling/enumeration before routine Multiplier 2 adoption) and `I17` (separate $\tau_{\mathrm{TM}}$ 16th gallery control when a sharper $(1/17, 1/16)$ threshold is needed) explicitly deferred.
- **Questions & verification boundaries (`Q1–Q12`):** `Q2` and `Q4`–`Q12` resolved (`New questions — None.`, `Acceptance-blocking questions — None.`); `Q1` satisfied by supervisor checkout attestation matching the 22 task-owned staged files against baseline `62ba510d01fc399ee253ba83493daa510c4e8f2a` with zero diff on protected Lean/CI/sibling-worktree paths; `Q3` retained as an explicit qualification on optional mock-tested `gp`/`z3` adapters until live binaries are installed.
- **Acceptance verdict:** **Acceptance unblocked** for committing and pushing the 22 reviewed task-owned files on `meta/process` (`origin/meta/process`) without opening a PR or merging into `m4/bbp-5adic`.
