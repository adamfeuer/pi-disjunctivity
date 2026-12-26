# M4 Research Cycles 7–14 Negative-Knowledge Obstruction Index Backfill and Review

- **Date:** 2026-12-26 UTC
- **Branch / baseline:** `m4/bbp-5adic` at merge commit `16578fc6760aea2ddae7377b1bc44ecad4e24efd` (immediately after merging PR #4 `0f7969a` from `main`)
- **Review status:** Acceptance unblocked in Pass 3 (Fresh read-only ChatGPT Astra (`codex exec -m gpt-6.3-astra --disable code_mode_host --web-search disabled --no-subagents --no-read-memories --ephemeral -s read-only`), `session id: 01a2b42d-2111-75f1-8f94-cb7dae64f627`, `46s`, `75,746` tokens, `0` tool calls, exit `0` — **Accept the supplied backfill (0 remaining defects, 0 blocking questions)**).
- **Mathematical claim scope:** Infrastructure negative-knowledge index backfill only (`0` Lean files modified). Universal visitation `V`, `H(Real.pi)`, cofinal supercritical BBP exceedance, M4, and `PiHexadecimalDisjunctivity` all remain open.

---

## 1. Backfill Summary and Offline Validation Receipts

Following the merge of Phase 1 & Phase 2 research multipliers (`PR #4`, commit `0f7969a` on `main`) into `m4/bbp-5adic` (`16578fc`), six concise single-line obstruction entries (`4` `bbp` + `2` non-BBP across `pade` and `mahler`, bringing [`obstructions-index.json`](../obstructions-index.json) from `20` to `26` validated entries and `12` non-BBP entries) were backfilled ahead of M4 Research Cycle 15 (scheduled Strategy Review & Level `2.5` Basis-Point Audit):

1. `OBS-BBP-C7-DECIMATION-AND-GROWING-TWIST` (`bbp`, Research Cycle 7 — [`m4-two-order-height-rigidity.md`](../m4-two-order-height-rigidity.md#3-linear-precision-growing-height-twist-obstruction-and-archimedean-pochhammer-step-0-sign-separation))
2. `OBS-BBP-C8-CROSS-ANCHOR-BLOCK-STEERING` (`bbp`, Research Cycle 8 — [`m4-cross-anchor-obstruction.md`](../m4-cross-anchor-obstruction.md#32-recursive-disjoint-block-steering-and-kernel-checked-properties-of-globalcrossanchorcoeff))
3. `OBS-PADE-S1-COMMON-WINDOW-AND-SINGLE-RETURN` (`pade`, Research Cycles 9–14 — [`m4-non-bbp-candidate-bases.md`](../m4-non-bbp-candidate-bases.md#102-2-scout-20-gate-1--gate-2-s1-d-guaranteed-exponent-range-0--sigma--sigma_-controlled-2-adic-subsequence-finite-sigma_n--18-samples-and-dyadic-window-prescribed-divisor-gate-2-obstruction)) + constant-blind projection in [`query_obstructions.py`](../../tools/query_obstructions.py)
4. `OBS-MAHLER-S3-TM-SUBSHIFT-AND-EXCESS-OFFSETS` (`mahler`, Research Cycles 11 & 14 — [`m4-non-bbp-candidate-bases.md`](../m4-non-bbp-candidate-bases.md#72-gate-1-finite-prefix-verification-stammering--diophantine-screen-and-parking-decision)) + constant-blind projection in [`query_obstructions.py`](../../tools/query_obstructions.py)
5. `OBS-BBP-C12-C13-Z13-STEERING-AND-UNBOUNDED-HAUSDORFF` (`bbp`, Research Cycles 12–13 — [`m4-non-bbp-candidate-bases.md`](../m4-non-bbp-candidate-bases.md#91-core-80-gate-0gate-1-all-order-hausdorff-denominator-degree-dichotomy-and-coordinate-i-linear-elimination-scale-barriers-at-z--1--16))
6. `OBS-BBP-C14-ANSATZ-FREE-HERMITE-PADE-INTERPOLATION` (`bbp`, Research Cycle 14 — [`m4-non-bbp-candidate-bases.md`](../m4-non-bbp-candidate-bases.md#101-core-80-gate-0gate-2-8-channel-bbp-pure-pi-subspace-canonical-hermite-pade-finite-evaluations-vs-unrestricted-8-channel-interpolation-and-quasipolynomial-carry-complexity-bound))

**Offline validation commands executed:**
- `uv run --locked --offline python -m unittest discover -s tests -v` (`63` deterministic offline unit tests, exit `0`)
- `uv run --locked --offline python tools/query_obstructions.py --validate` (`Obstructions index OK: 26 validated entries`, exit `0`)
- `uv run --locked --offline python tools/query_obstructions.py --exclude-basis bbp` (`37 < 40` lines, `12/26` entries rendered with `0` omitted entries and `0` BBP leaks)
- `uv run --locked --offline python tools/query_obstructions.py --pi-blind` (`37 < 40` lines, `12/26` entries rendered with `0` omitted entries and `0` constant/frame leaks)
- `uv run --locked --offline python tools/check_docs.py` (`Documentation OK: 135 tracked Markdown files`, exit `0`)
- `git diff --check` and `git diff --cached --check` (exit `0`)

---

## 2. Supervisor `ai-usage` Ledger (`account: afdb1338-33ae-4d64-b876-e4d7ed91ce1a`, `plan: prolite`, `reset_at: 2027-01-02T04:13:57.000000Z`)

- **Pre-Pass-1 checkpoint (`2026-12-26T20:46:39.098258Z`):** `remaining_percent = 91` (`used_percent = 9`), `credit_balance = 31793.4978140000` (`stale: false`)
- **Post-Pass-1 checkpoint (`2026-12-26T20:49:25.906875Z`):** `remaining_percent = 90` (`used_percent = 10`, `1%` weekly allowance used, `0` paid credit spend), `credit_balance = 31793.4978140000` (`stale: false`)
- **Pre-Pass-2 checkpoint (`2026-12-26T20:59:28.409026Z`):** `remaining_percent = 90` (`used_percent = 10`), `credit_balance = 31793.4978140000` (`stale: false`)
- **Post-Pass-2 checkpoint (`2026-12-26T21:02:02.257239Z`):** `remaining_percent = 90` (`used_percent = 10`, `0%` integer change, `0` paid credit spend), `credit_balance = 31793.4978140000` (`stale: false`)
- **Pre-Pass-3 checkpoint (`2026-12-26T21:05:57.173889Z`):** `remaining_percent = 90` (`used_percent = 10`), `credit_balance = 31793.4978140000` (`stale: false`)
- **Post-Pass-3 checkpoint (`2026-12-26T21:07:48.335081Z`):** `remaining_percent = 90` (`used_percent = 10`, `0%` integer change on Pass 3; `1%` total weekly allowance used across Passes 1–3 from `91%` to `90%`; `0` paid credit spend), `credit_balance = 31793.4978140000` (`stale: false`)

---

## 3. Independent Acceptance Review — Pass 1

- **Reviewer:** Fresh read-only ChatGPT Astra (`codex exec -m gpt-6.3-astra --disable code_mode_host --web-search disabled --no-subagents --no-read-memories --ephemeral -s read-only`), `session id: 01a2b41b-ee81-7b10-9088-55ef28be6cba`, `1m15s`, `38,215` tokens, `0` tool calls, exit `0`.
- **Adversarial guides supplied inline in full:**
  - `AGENTS.md` (SHA-256 `bb7ff24fcff83d0b1a7fa4237a2909fef904376da5c74cb1112a53313fc8df0b`)
  - `docs/gemini-review.md` (SHA-256 `aa856abbedc38d74427347cc2a78702632ddb287e3bd7a725c8b7919b4894b22`)
  - `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` (SHA-256 `01bfcae91c73174f7a6b7c88aac7df8174e4283db5b7d8ae580fcd6963b7c251`)
  - `docs/code-reviews/lean-adversarial-review-prompt.md` (SHA-256 `5e1ed89a9548069129a6ca36272679c7f608b255767dc656e92363937c89e289`)
- **Pass 1 scoped diff (`diff.patch`):** `14242` bytes, SHA-256 `bf12382e804836c7d8a1f5f0b787050904a306d2e112bc58d7ddebe71f6a0e11`
- **Pass 1 inline review packet (`review_packet.md`):** `115236` bytes, SHA-256 `9954e0024b916f073ffb9d007bb37adc6342f768b2bc1897796667fe94891cb9`

### Verbatim Pass 1 reviewer response

````text
## 1. Brief Verdict

**Changes requested before acceptance.** The six entries capture the main obstruction families, but several statements lose material hypotheses or extend results beyond the supplied evidence. The constant-blind projections require particular attention because anonymization introduces stronger mathematical claims.

The patch makes no Lean changes and establishes no new progress on `V`, `Hpi`, M4, or `PiHexadecimalDisjunctivity`.

## 2. Defects

**D1 — Major. Cross-anchor rigidity omits essential agreement hypotheses.**
`docs/obstructions-index.json:198–199`, `OBS-BBP-C8-CROSS-ANCHOR-BLOCK-STEERING`.

The `killed_by` field says literal anchor pinning or fixed-degree step-0 agreement reconstructs the actual BBP shadow and coefficients. The owner result requires distinct additional hypotheses.

- Literal anchor pinning requires Pochhammer step agreement through `k_r - 1`.
- Fixed-degree rational-function rigidity requires **cofinal** step-0 agreement and a nonvanishing denominator.

Pinning `X_0` alone leaves subsequent steps unconstrained. Agreement at finitely many indices also permits distinct rational functions.

**Repair:** State both implications with their respective hypotheses, preserving the distinction between reconstruction of the shadow and reconstruction of the coefficient function. Current scope, high confidence.

**D2 — Major. The blind Padé projection generalizes finite evidence and implies an unsupported exponent limitation.**
`tools/query_obstructions.py:165–166`, `OBS-PADE-S1-COMMON-WINDOW-AND-SINGLE-RETURN`.

The projection asserts the quantitative convergent behavior for `b >= 4` and says contour cancellation “limits the unconditional reduced exponent” to `0 < sigma < sigma_star`.

The supplied evidence establishes particular finite observations at the tested radix and a **guaranteed sufficient exponent range** for a particular contour family. It leaves additional asymptotic gcd gain open. Neither the universal radix extension nor an upper limitation on attainable exponents follows.

**Repair:** Describe the convergent behavior as finite observations in the tested radix. State that the tested contour family guarantees the indicated exponent range, with improvement through additional cancellation unresolved. Preserve constant blindness through generic names and explicit scope qualifiers. Current scope, high confidence.

**D3 — Major. The blind Mahler projection extends the result to an unsupported family of radices.**
`tools/query_obstructions.py:171–174`, `OBS-MAHLER-S3-TM-SUBSHIFT-AND-EXCESS-OFFSETS`.

The mechanism introduces all `b = 2^k`, `k >= 2`. The subsequent fields present the critical-avoidance families, irrationality-exponent bounds and carry-complexity ceiling in that setting. The owner summary establishes the relevant numerical and carry results in the hexadecimal setting.

Changing the radix changes the valuation map, critical threshold and carry equations. The supplied results do not establish this entire generalized contract.

**Repair:** Use “the tested fixed radix” throughout the projection, retaining the established numerical inequalities and their conditional status. An independently justified general-radix theorem would also resolve this issue, but exceeds this backfill's scope. High confidence.

**D4 — Moderate. The prescribed-divisor counterexample loses its quantified domain.**
`docs/obstructions-index.json:207–208` and `tools/query_obstructions.py:165–166`.

Both versions retain `M <= c_kappa T^(1-kappa)` and `[T, 2T]` but omit `0 < kappa < 1` and `T >= 2^17`. The owner theorem explicitly requires these restrictions. The projection also generalizes the construction to restricted-digit Cantor sets without specifying the tested construction.

**Repair:** Restore both ranges in the obstruction statement and identify the blind example as a particular restricted-digit Cantor construction. Retain oddness, coprimality and the prescribed-divisor condition. Current scope, high confidence.

**D5 — Moderate. The two-order uniqueness threshold is presented as necessary.**
`docs/obstructions-index.json:191`, `OBS-BBP-C7-DECIMATION-AND-GROWING-TWIST`.

“Only under `2H < 5^(s-1)`” asserts necessity. The owner provides a sufficient bounded-height uniqueness theorem under the specified two-measurement congruences and a sharpness example at particular parameters. These do not establish necessity for every parameter choice.

**Repair:** Say that matching both normalized measurements modulo `5^s` for the bounded-height, 5-integral pair forces equality **when** `2H < 5^(s-1)`. Current scope, high confidence.

## 3. Nonblocking improvements

**I1 — Preserve the exact recurrent-complexity decision criteria.**
`docs/obstructions-index.json:218–220` and `tools/query_obstructions.py:173–174`.

The linear ceiling and the quasipolynomial scale are represented correctly in outline. Explicitly distinguish the single-length witness `∃ N ≥ 1, p_rec(N) > 4·2^⌈log₂ N⌉` from the asymptotic witness `limsup log p_rec(N)/(log₂ N)² > log 3`. This would prevent readers from treating a finite observed excess as evidence of the asymptotic condition. Current scope, low cost.

**I2 — Make the denominator-growth quantity explicit.**
`docs/obstructions-index.json:225`, `OBS-BBP-C12-C13-Z13-STEERING-AND-UNBOUNDED-HAUSDORFF`.

The abbreviated `liminf s^(-1) log den >= 2` leaves the denominator's argument ambiguous alongside polynomial coefficient denominators. Specify `den(17 S_s^(M_3) + M_3(s+1))`. This avoids an apparent conflict between polynomial and exponential growth. Current scope, low cost.

**I3 — Add focused semantic regression coverage for blind projections.**
`tools/query_obstructions.py:164–175`.

A small fixture checking preservation of finite-evidence qualifiers, exponent direction and quantified ranges would complement leakage and line-count checks. A useful negative case would reject a projection that turns “guaranteed for” into “limited to.” This is a possible later tooling improvement, untested, with modest maintenance cost.

## 4. Open questions or missing evidence

**Q1 — Does the Cycle 7 growing twist satisfy the stated absolute-value bound?**
`docs/obstructions-index.json:190`.

The supplied owner summary names a theorem establishing exclusion from `(1/4, 3/4)`. The entry asserts the stronger real-valued inequality `|16^i R_{N_r,k_r}| < 1/4`. Interval exclusion alone does not imply that bound.

The smallest resolution is the exact supporting inequality from the owner document or Lean declaration, including the shadow definition and quantifiers. Otherwise use the documented interval-exclusion statement. This affects acceptance of that entry.

**Q2 — Can the additional numerical and algebraic refinements be traced to their owner statements?**
`docs/obstructions-index.json:208,217,226,235`.

The supplied table does not independently establish every added refinement, particularly the Cycle 9 convergent statistics, the exact multiplicity parametrization of `u_*(m)`, the explicit diagonal Padé exponential lower bound, and the interpolation degree and normalization.

These statements may be supported by the linked owner documents. The smallest check is to supply the corresponding source excerpts. This affects acceptance of those precise refinements.

**Q3 — Complete clean-room output verification remains unavailable.**
`tools/query_obstructions.py`, projection and rendering paths.

The two added projection bodies contain no literal `pi`, `π`, BBP identifier or BBP-specific coefficient formula. The unusually specific `7.11` cutoff nevertheless preserves a recognizable numerical association with the original target. Whether that constitutes leakage depends on the existing constant-blind contract.

The smallest check is to inspect the actual 37-line outputs for both modes, including identifiers, source fields, fallback behavior and truncation markers, against that contract. Line counts alone cannot establish semantic isolation.

## 5. Coverage & limitations

I read and applied all four supplied guides in full.

| Guide | Supplied SHA-256 prefix |
|---|---|
| `AGENTS.md` | `bb7ff24fcff8` |
| `docs/gemini-review.md` | `aa856abbedc3` |
| Strategy and tooling review | `01bfcae91c73` |
| Adversarial Lean proof review | `5e1ed89a9548` |

**Independent inspection:** I reviewed all six added entries and both projections in the supplied patch `bf12382e8048`, against the supplied owner table for baseline `16578fc6760a`.

The patch contains the intended four BBP and two non-BBP additions. The Cycle 8 step range, Cycle 13 unrestricted versus polynomial-denominator distinction, Cycle 14 finite exponent samples, separate `μ ≤ 6` and `μ ≤ 5` families, and the central period-preserving interpolation obstruction agree with the supplied evidence at the summary level, subject to the findings above.

**Caller receipts:** The 62 passing tests, documentation validation, 26-entry validation, both 37-line outputs and whitespace checks are caller-reported evidence. I did not execute them.

**Limitation:** The read-only shell host was disabled. I could not independently verify the checkout, hashes, linked owner documents or complete rendering implementation. No files were changed, Git mutations performed, builds or probes run, network services contacted, or agents launched.

**Acceptance remains blocked by D1–D5 and the unresolved evidence questions affecting the stated contract.**
````

### Caller dispositions for Pass 1 (`D1`–`D5`, `I1`–`I3`, `Q1`–`Q3`)

- **`D1` (Major — Resolved in `docs/obstructions-index.json` & `tests/test_obstructions_index.py`):** Restored the exact agreement hypotheses on both Outcome `(c)` reconstructions in `OBS-BBP-C8-CROSS-ANCHOR-BLOCK-STEERING`: literal anchor-prefix pinning `X_0 = S_{N_r}^(A)` *with `0 <= k < k_r` Pochhammer step agreement* reconstructs `X_{k_r} = R_{N_r, k_r}^(A)`, while fixed-degree `P(m)/Q(m) in Q(m)` (`Q(m) != 0` for all `m in N`) *with cofinal `N >= 1` step-0 agreement* reconstructs `P(m)/Q(m) = A(m)` (`ratFunc_eq_bbpCoeffRat_of_cofinal_step_zero`).
- **`D2` (Major — Resolved in `docs/obstructions-index.json`, `tools/query_obstructions.py`, & `tests/test_obstructions_index.py`):** Scoped the avoiding 2-automatic convergent ratios `L_k / log_{b_0}(q_{k,odd}) > 1.95` occupying `O(1)` cells in `PI_BLIND_PROJECTIONS["OBS-PADE-S1-COMMON-WINDOW-AND-SINGLE-RETURN"]` strictly as *observed finite witnesses in the tested fixed radix `b_0`* (removing `for b >= 4`), and replaced `"limits the unconditional reduced exponent"` with `"while the tested contour family guarantees the positive reduced exponent range 0 < sigma < sigma_star (with additional asymptotic odd-gcd gain delta_n open and finite samples satisfying sigma_n < 1/8)"`.
- **`D3` (Major — Resolved in `tools/query_obstructions.py` & `tests/test_obstructions_index.py`):** Replaced `base-b (b = 2^k, k >= 2)` with `the tested fixed power-of-two radix b_0` / `the tested fixed radix b_0` throughout `PI_BLIND_PROJECTIONS["OBS-MAHLER-S3-TM-SUBSHIFT-AND-EXCESS-OFFSETS"]`, and replaced the target-specific `7.11` bound with `known finite irrationality-exponent upper bounds mu(theta) <= mu_0 (mu_0 >= 6)` (`<= 6 <= mu_0` on `Omega_TM` and `<= 5 <= mu_0` on `u_*(m)`).
- **`D4` (Moderate — Resolved across Pass 1 & Pass 2 `D8` in `docs/obstructions-index.json`, `tools/query_obstructions.py`, & `tests/test_obstructions_index.py`):** Restored the quantified domain `0 < kappa < 1, T >= 2^17` in both `OBS-PADE-S1-COMMON-WINDOW-AND-SINGLE-RETURN` and its constant-blind projection, identified the blind witness as `a single-digit-flip construction in the tested two-digit squared-radix Cantor set`, retained oddness and coprimality, and explicitly included the prescribed depth formula in both the blind projection (`k = ceil((1 + kappa) log_{b_0^2}(Q))`, Pass 1) and the ordinary entry (`k = ceil((1 + kappa) log_256(Q))`, completed in Pass 2 `D8`).
- **`D5` (Moderate — Resolved in `docs/obstructions-index.json` & `tests/test_obstructions_index.py`):** Replaced `"only under 2H < 5^(s-1)"` in `OBS-BBP-C7-DECIMATION-AND-GROWING-TWIST.missing_invariant` with `"for height-H 5-integral pairs matching both normalized measurements mod 5^s when 2H < 5^(s-1), sharp at r in {2, 3}, s = 3, H = 13 via (1, -12/13)"` (and `"without a height bound such as 2H < 5^(s-1)"` in `mechanism`), stating sufficiency plus the sharpness witness rather than universal necessity.
- **`I1` (Improvement — Resolved in `docs/obstructions-index.json`, `tools/query_obstructions.py`, & `tests/test_obstructions_index.py`):** Explicitly distinguished the single-length witness `exists N >= 1, p_rec(N) > 4 * 2^(ceil(log_2 N))` (`< 8N`, refuting actual critical avoidance) from the asymptotic divergence `limsup_{N -> infinity} log p_rec(N) / (log_2 N)^2 > log 3` (refuting the unrestricted 16-digit / base-`b_0` carry system).
- **`I2` (Improvement — Resolved in `docs/obstructions-index.json` & `tests/test_obstructions_index.py`):** Made the mixed-prefix denominator argument explicit as `liminf s^(-1) log den(17 S_s^(M_3) + M_3(s+1)) >= 2` alongside `v_p(den)_M = v_p(den)_A` on coefficients, prefixes, and `17 S_s + M(s+1)` (`p != 3`).
- **`I3` (Improvement — Resolved in `tests/test_obstructions_index.py`):** Added `test_m4_cycles_7_14_backfill_contracts_and_pi_blind_semantics` asserting the quantified ranges (`0 < kappa < 1, T >= 2^17`), sufficiency wording (`when 2H < 5^(s-1)`), finite-witness & fixed-radix qualifiers, guaranteed-exponent direction (`guarantees ...` and never `limits the unconditional reduced exponent`), distinct recurrent-complexity criteria, and 37-line truncation-free rendering for both `--exclude-basis bbp` and `--pi-blind`.
- **`Q1`–`Q3` (Evidence supplied — Verified resolved in Pass 2):** Supplied the kernel-checked `growingTwist_accelShadow_window_lt_quarter` theorem signature (`Q1`), verbatim checkout excerpts from `docs/m4-non-bbp-candidate-bases.md` (`Q2`), and complete 37-line verbatim outputs of both `--exclude-basis bbp` and `--pi-blind` with `7.11` replaced by generic `mu_0 >= 6` (`Q3`).

### Verbatim checkout excerpts and full 37-line clean-room outputs (`Q1`–`Q3` & `D7`)

1. **`Q1` — Kernel-checked Cycle 7 growing-height twist inequality (`PiDisjunctivity/BBP/TwoOrderHeightRigidity.lean`, lines 2603–2614):**
````text
/-- **Archimedean window collapse of the linear-precision growing-height twist:**
for every `r ≥ 2` and every window step `0 ≤ i < L_r`, the half-order accelerated shadow of
`4 C + 3^(-4 * 5^(2r - 1)) * (A - 4 C)` satisfies `|16^i * R_tw| < 1 / 4`. -/
theorem growingTwist_accelShadow_window_lt_quarter (r i : ℕ) (hr : 2 ≤ r)
    (hi : i < ((5 ^ (2 * r) - 1) / 8) / 5) :
    let N := (5 ^ (2 * r) - 1) / 8
    let k := N / 2
    let B := 4 * 5 ^ (2 * r - 1)
    let R_tw : ℚ :=
      nullBBPAccelShadowRat N k +
        (1 / (3 : ℚ) ^ B) * (bbpAccelShadowRat N k - nullBBPAccelShadowRat N k)
    |(16 : ℝ) ^ i * (R_tw : ℝ)| < 1 / 4 := by
````

2. **`Q2(i)` — Cycle 9 `IMP-2` convergent statistics (`docs/m4-non-bbp-candidate-bases.md` §5.2 item 2, lines 529–536):**
````text
2. **Insufficiency of $W_n \neq 0$ and $16^{L_n(\eta)} > q_{n,\mathrm{odd}}$ (`IMP-2` survival):**
   Within $J_n(\eta)$, each rational phase $16^t (p_n / q_n)$ lies within $\eta$ of $16^t \theta$
   (so cell membership transfers whenever $16^t \theta$ sits at least $\eta$ inside a cell, while boundary-adjacent
   phases can straddle an adjacent cell, as seen in `IMP-2` at $k = 74$ occupying $5$ vs. $4$ cells).
   Crucially, `IMP-2` ($k = 75, 76$) proves that unimodular consecutive determinants ($W_k = \pm 1$),
   zero $2$-adic preperiod ($a_k = 0$), $\mathrm{ord}_{q_{k,\mathrm{odd}}}(16) > 50{,}000$, and
   observed ratios $L_k(\eta) / \log_{16} q_{k,\mathrm{odd}} \in (1.9525, 1.9545)$ ($\approx 1.953$ and $1.954$)
   exceeding all sampled `(S1-A)`–`(S1-D)` rows still permit $4/256$-cell collapse and avoidance of $(1/16, 15/16)$.
````

3. **`Q2(ii)` — Cycle 11 run-bounded unbounded-excess family `u_*(m)` and `mu(H(u_*(m))) <= 5 < 7.10321` (`docs/m4-non-bbp-candidate-bases.md` §7.2, lines 1355–1355):**
````text
   - **Self-contained uniform upper bound $\mu(H(u)) \le 5$ across a $2^{\aleph_0}$ run-bounded regime-*(iii)* subfamily (`I9`):** Restrict the §7.1(3) run-bounded continuum family to $m_0 = 1$, $m_2 = 3$, and $m_i \in \{2, 3\}$ independently for all $i \ge 1, i \neq 2$ ($2^{\aleph_0}$ distinct words, all avoiding `000` and `111` and all in regime *(iii)*). For every $k \ge 3$ ($L := 2^k$), $r := S_k^{\min}(u_*(m)) = \sum_{i=0}^{k-1} m_i 2^i$ satisfies $2L + 1 = 1 + 2\cdot 2 + 3\cdot 4 + \sum_{i=3}^{k-1} 2\cdot 2^i \le r \le 1 + \sum_{i=1}^{k-1} 3\cdot 2^i = 3L - 5 < 3L$. Given any reduced $p/q \in \mathbb{Q}$ with $q > 2^{30}$ (so $4q > 16^8 = b^{2\cdot 2^2}$), choose the least power of two $L = 2^k$ ($k \ge 3$) with $b^{2L} \ge 4q$, so $b^L < 4q \le b^{2L}$. Let $U := \prod_{i=0}^{k-1} B_i^{m_i}$ ($\lvert U\rvert = r$), $E := B_k = \mu^k(0)$ ($\lvert E\rvert = L$), and $y := H(U E^\infty) = \frac{U_{\mathrm{hex}}(b^L - 1) + A_{\mathrm{hex}}}{b^r(b^L - 1)}$. Because $m_k \in \{2, 3\}$ and $B_{k+1} = B_k\overline{B_k}$ starts with $E$, $u_*(m)$ begins with $U E E E$ (at least three copies of $E$), giving $\lvert H(u_*(m)) - y\rvert \le b^{-(r + 3L)}$. Since $b = 16$ is even ($b^L - 1 \equiv 1 \pmod 2$ and $15 d \equiv d \pmod 2$) and $k \ge 3$ ($m_{k-1} \ge 2$), $U$ ends in $B_{k-1}$ whereas $E = B_{k-1}\overline{B_{k-1}}$ ends in $\overline{B_{k-1}}$, whose last bits are opposite; hence $U_{\mathrm{hex}}(b^L - 1) + A_{\mathrm{hex}} \equiv U_{\mathrm{hex}} + A_{\mathrm{hex}} \equiv 1 \pmod 2$ is **odd** and coprime to $b^r = 2^{4r}$. Reduction therefore preserves the full factor $b^r$ in $Q := \mathrm{den}(y)$, giving $4q \le b^{2L} < b^{2L+1} \le b^r \le Q \le b^r(b^L - 1) < b^{r+L}$, which excludes rational coincidence ($p/q \neq y$) and yields $q Q < \frac{b^{2L}}{4} b^{r+L} = \frac{1}{4} b^{r+3L}$ ($b^{-(r+3L)} < \frac{1}{4 q Q} < \frac{1}{2 q Q}$). By rational separation (using $r + L < 4L$), $\lvert H(u_*(m)) - p/q\rvert \ge \frac{1}{q Q} - b^{-(r+3L)} > \frac{1}{2 q Q} > \frac{1}{2 q b^{4L}} > \frac{1}{2 q(4q)^4} = \frac{1}{512} q^{-5}$, proving **$\mu(H(u_*(m))) \le 5 < 7.10321$** across the entire $2^{\aleph_0}$ subfamily. Removing the countable $2$-automatic, algebraic, and $\mathcal{M}_2$ sets yields **$2^{\aleph_0}$ non-$2$-automatic, non-$2$-Mahler ($\notin \mathcal{M}_2$) transcendental critical avoiders satisfying $\mu(x) \le 6 < 7.10321$ inside $\Omega_{\mathrm{TM}}$ AND $\mu(x) \le 5 < 7.10321$ in run-bounded regime *(iii)***, retiring the joint `non-2-automatic ∧ non-2-Mahler ∧ μ(x) < 7.10321` exclusion in both regimes!
````

4. **`D7` — Cycle 12 supercritical mixed-prefix norm avoidance of `[15/256, 1/16]` and `[271/4096, 1/2]` (`docs/m4-non-bbp-candidate-bases.md` §8.2 item 2, lines 1412–1414):**
````text
     with **strict positive lower margin above $1/16$** equal to $17(1 - 16\tau') - 1/16 = 256(271/4096 - 17\tau'/16) > 0$ (and upper gap margin $15/256 - (17\tau' - 1) = 16(271/4096 - 17\tau'/16) > 0$). Thus for all $s \ge M_0$, $\lVert 17 \cdot 16^s x\rVert_{\mathbb{R}/\mathbb{Z}}$ stays uniformly at distance at least
     $$\eta_0(\tau') := \min\!\left(\frac{15}{256} - (17\tau' - 1),\; 17(1 - 16\tau') - \frac{1}{16},\; \frac{271}{4096} - \frac{17\tau'}{16}\right) = \frac{271}{4096} - \frac{17\tau'}{16} > 0$$
     from $[15/256, 1/16] \cup [271/4096, 1/2]$ (at $\tau' = \tau_{\mathrm{TM}}$, $\eta_0(\tau_{\mathrm{TM}}) > 5.56 \times 10^{-8}$ via `thueMorseHexConst_decimal_enclosure`). Because the positive scaled tail $0 < 16^s X^*(K, w) - S_s^{(M^*)} = \sum_{j = 1}^{\infty} M^*(K, w, s + j)\,16^{-j} = O_K(s^{-2}) \to 0$ (`dipoleForcing_bbp_asymptotic`), $D_s^{(M^*)} := \mathrm{ratCircleNorm}(17 S_s^{(M^*)} + M^*(s + 1))$ **avoids both $[15/256, 1/16]$ and $[271/4096, 1/2]$ for all sufficiently large $s$**.
````

5. **`Q2(iii)` — Cycle 13 diagonal `[m-1/m]` Padé exponential lower bound (`docs/m4-non-bbp-candidate-bases.md` §9.1 item 3, lines 2157–2158):**
````text
     2. *Self-contained trigonometric Parseval remainder lower bound:* Because $t \mapsto \frac{P_m(16) - P_m(t)}{16 - t}$ has degree $m - 1$, orthogonality of $P_m$ gives $16^m\bigl(Q_m(1/16)\pi - R_m(1/16)\bigr) = \frac{1}{P_m(16)}\int_0^1 \frac{P_m(t)^2}{1 - t/16} W_A(t)\,dt$. All $m$ roots of $P_m$ lie in $(0, 1)$, so $0 < P_m(16) < 16^m$. On $(0, 1)$, $W_A(t) \ge \frac{1}{64} t^{-7/8}(1 - t) > \frac{1}{64} t^{1/2}(1 - t)^{3/2}$; substituting $t = \sin^2\theta$ ($\theta \in (0, \pi / 2)$, $t^{1/2}(1 - t)^{3/2}\,dt = \frac{1}{2}\sin^2(2\theta)\cos^2\theta\,d\theta$) expands $f(\theta) := \sin(2\theta)\cos\theta\,P_m(\sin^2\theta) = (-1)^m 2^{-(2m+1)}\sin((2m + 3)\theta) + \sum_{r=0}^m c_r \sin((2r + 1)\theta)$. Since $\{\sin((2r + 1)\theta)\}_{r \ge 0}$ are pairwise orthogonal on $[0, \pi / 2]$ with $\int_0^{\pi/2} \sin^2((2r + 1)\theta)\,d\theta = \frac{\pi}{4}$, dropping $0 \le r \le m$ gives $\int_0^1 t^{1/2}(1 - t)^{3/2} P_m(t)^2\,dt = \frac{1}{2}\int_0^{\pi/2} f(\theta)^2\,d\theta \ge \frac{\pi}{32 \cdot 16^m}$, whence $\int_0^1 \frac{P_m(t)^2}{1 - t/16} W_A(t)\,dt > \frac{\pi}{2048 \cdot 16^m} > \frac{1}{1024 \cdot 16^m}$ and
        $$H_m 16^m \bigl\lvert Q_m(1/16)\pi - R_m(1/16) \bigr\rvert > \frac{H_m}{1024 \cdot 256^m} \ge \exp\bigl((6 - \log 256 + o(1)) m\bigr) \to \infty \qquad (6 - \log 256 \approx 0.45482 > 0).$$
````

6. **`Q2(iv)` — Cycle 14 8-channel Type I period-preserving Cauchy interpolation & prescribed-divisor dyadic-window single-digit-flip domain (`docs/m4-non-bbp-candidate-bases.md` §10.1 lines 3338–3344 and §10.2 lines 3388–3392):**
````text
   - *Unrestricted 8-channel period-preserving Type I interpolation theorem refuting a universal post-evaluation reduced-denominator barrier (Astra `01a2b2d7` §1.2, audited on paper & verified at $m = 1, 2$ in `cycle14_probe_v5.py` Part A1):*
     Let $E(x) := \frac{1 - x^8/16}{x^2 - 2x + 2} = \frac{1}{16}(4 - x^4)(x^2 + 2x + 2) \in \mathbb{Q}[x]$ ($\deg E = 6$, $\int_0^1 \frac{E(x)}{1 - x^8/16}\,dx = \frac{\pi}{4}$). For any $P(x) = \sum_{j=0}^{8m + 7} p_j x^j \in \mathbb{Q}[x]$ ($m \ge 1$), setting $\mathcal{L}_P(z) := \int_0^1 \frac{P(x)}{1 - z x^8}\,dx = \sum_{k \ge 0} z^k \int_0^1 x^{8k} P(x)\,dx$ and $Q_r(z) := \sum_{i=0}^m p_{8i + r - 1} z^{m - i}$ ($1 \le r \le 8$, $\deg Q_r \le m$) yields the exact 8-channel Type I identity
     $$z^m \mathcal{L}_P(z) = \sum_{r = 1}^8 Q_r(z)\Phi_r(z) - R(z), \qquad R(z) := \sum_{r = 1}^8 \sum_{i = 1}^m p_{8i + r - 1} z^{m - i} \sum_{h = 0}^{i - 1} \frac{z^h}{8h + r} \in \mathbb{Q}[z] \quad (\deg R \le m - 1).$$
     For **every** $m \ge 1$ and **every** $(a, b) \in \mathbb{Q}^2$, substitute the period-preserving ansatz $P(x) := a E(x) + (1 - x^8/16) T(x)$ with $T(x) = \sum_{i=0}^{8m - 1} t_i x^i \in \mathbb{Q}[x]_{\le 8m - 1}$ ($\deg P \le 8m + 7$):
     1. At $z = 1/16$, $(1 - x^8/16)$ cancels identically on $T(x)$, so $\mathcal{L}_P(1/16) = a\frac{\pi}{4} + \int_0^1 T(x)\,dx$ **automatically annihilates all $6$ non-$\pi$ periods**.
     2. Writing $I_k(T) := \int_0^1 x^{8k} T(x)\,dx$, the $8m$ linear conditions $\int_0^1 T(x)\,dx = b$ and $\int_0^1 x^{8k} P(x)\,dx = 0$ ($0 \le k \le 8m - 2$) are equivalent via $I_k(T) - \frac{1}{16} I_{k+1}(T) = -a\int_0^1 x^{8k} E(x)\,dx$ to the $(8m) \times (8m)$ Cauchy moment system $\sum_{i=0}^{8m - 1} \frac{t_i}{8k + i + 1} = s_k$ ($0 \le k \le 8m - 1$) with $s_0 := b$ and $s_{k+1} := 16(s_k + a\int_0^1 x^{8k} E(x)\,dx)$. Since $x_k = 8k$ are pairwise distinct, $y_i = i + 1$ are pairwise distinct, and $x_k + y_i \ge 1 > 0$, Cauchy's determinant $\det\bigl(\frac{1}{x_k + y_i}\bigr) = \frac{\prod_{k < k'}(x_{k'} - x_k)\prod_{i < i'}(y_{i'} - y_i)}{\prod_{k, i}(x_k + y_i)} \neq 0$ guarantees a **unique** solution $T \in \mathbb{Q}[x]_{\le 8m - 1}$.
     3. Then $\mathcal{L}_P(z) = O(z^{8m - 1})$ gives $\sum_{r=1}^8 Q_r(z)\Phi_r(z) - R(z) = O(z^{9m - 1})$, while at $z = 1/16$ one has $\sum_{r=1}^8 Q_r(1/16)\Phi_r(1/16) = \frac{a}{16^m}\cdot \frac{\pi}{4}$ and $R(1/16) = -\frac{b}{16^m}$. Taking $(a, b) = (q, -u)$ for any rational approximation $u / q$ to $\pi / 4$ embeds $4u / q$ into arbitrarily high Hermite–Padé vanishing order $9m - 1$ with exact post-evaluation reduced recovery (`cycle14_probe_v5.py` verifies $(q, u) = (452, 355)$ recovering $355 / 113$ with `0` leakage across all $6$ non-$\pi$ periods at $m = 1, 2$). Thus **no universal post-evaluation reduced-denominator barrier based solely on multi-channel Type I vanishing order and non-$\pi$ period cancellation exists without restricting the polynomial/ansatz class**.
---
   - *Dyadic-window single-digit-flip counterexample defeating prescribed-divisor-only `Gate 2` criteria (Astra `01a2b2d7` §4.2, verified across $\kappa \in \{1/5, 3/20, 1/8\}$ in `cycle14_probe_v5.py`; `D8`):* Fix any $0 < \kappa < 1$ and set $c_\kappa := \frac{1}{17 \cdot 19 \cdot 65536 \cdot 2^\kappa} > 0$. For any $T \ge 2^{17}$ and **any** odd prescribed divisor $M \le c_\kappa T^{1 - \kappa}$ (occupying up to $\asymp T^{7/8}$ at $\kappa = 1/8$), choose $h \ge 1$ minimally so $b := 256^h \ge 256(2T)^\kappa$ ($b < 256^2(2T)^\kappa$) and flip the $h$-th base-$256$ digit of $1/17 \in C_{256}$ from `15` to `240`:
     $$x_h := \frac{1}{17} + \frac{225}{256^h} = \frac{b + 3825}{17 b} \in C_{256}, \qquad a := b + 3825 \equiv 1 \pmod{17}.$$
     Setting $H := \mathrm{lcm}(M, 17)$ and $m := H / 17$ (both odd), $a m$ is odd, so $a m l \equiv 1 \pmod b$ defines a unique odd residue class $l_0 \bmod b$, and $\frac{T}{H} \ge 19 b$ guarantees at least $18$ consecutive representatives $l \in [\lceil T / H \rceil, \lfloor 2T / H \rfloor]$; when $17 \nmid m$, $a m l \equiv m l \pmod{17}$ runs through all $17$ residues across any $17$ consecutive steps, allowing selection of $l$ with $a m l \not\equiv 1 \pmod{17}$. Then $q := m l$, $Q := 17 q = H l \in [T, 2T]$ (odd, $M \mid Q$, with window-bounded cofactor $\tilde{L} = Q / M \in [T / M, 2T / M]$, where $\tilde{L} \ge c_\kappa^{-1} T^\kappa$, `D8`), and $P := \frac{a q - 1}{b} \in \mathbb{Z}$ satisfy $a q - b P = 1$ ($\gcd(P, q) = 1$) and $17 \nmid P$, hence $\gcd(P, Q) = 1$ and $\lvert Q x_h - P\rvert = 1 / b \ll T^{-\kappa}$. At depth $k := \lceil (1 + \kappa)\log_{256} Q \rceil > h$, $256^k < 256 Q^{1 + \kappa} \le Q b$, so the length-$k$ prefix $W = \frac{256^k - 1}{17} + 225 \cdot 256^{k - h} \in \{15, 240\}_{256}^k$ of $x_h = (W + 1/17)/256^k$ satisfies
     $$\lvert Q W - 256^k P\rvert \le \frac{256^k}{b} + \frac{Q}{17} < \frac{18}{17} Q < 2 Q,$$
     defeating primitive depth-$k$ carry exclusion (`cycle14_probe_v5.py` certifies explicit `97`-bit odd witnesses $Q \in [2^{96}, 2^{97}]$ divisible by $M = \mathrm{odd}(\mathrm{lcm}(1, \dots, 19)) = 14,549,535$ across $\kappa \in \{1/5, 3/20, 1/8\}$). Consequently (`D8`), even for higher-$\sigma$ Hata/Salikhov/Zeilberger–Zudilin period integrals (where an infinite sequence $Q_n \to \infty$ can lie inside §8.3(3)'s zero-density $o(T)$ Farey exceptional set), **arguments knowing only a prescribed odd divisor $M_n \mid Q_n$ ($M_n \le c_\kappa T_n^{1 - \kappa}$) and dyadic size $Q_n \in [T_n, 2 T_n]$ cannot close `Gate 2`**: additional sequence-specific information about the reduced denominators $Q_n$ is required (with modular control of the actual reduced cofactor $L_n' = Q_n / M_n$ retained as a concrete candidate mechanism).
````

7. **`Q3(a)` — Complete 37-line verbatim output of `tools/query_obstructions.py --exclude-basis bbp` (updated post-Pass-2):**
````text
# Obstruction Index (12/26 matched; mode: clean-room (incumbent radix-series frame excluded))
- [OBS-ROOT-CANTOR-DIOPHANTINE] (root) Contradict base-16 word avoidance solely from irrationality exponent mu(theta) = 2 or Mahler S-number bounds w_d(theta) = d.
  Killed by: [Target Counterexample] Full-measure Cantor points xi in 3 + K_w satisfy mu(xi) = 2 and w_d(xi) = d for all d >= 1 while omitting hex words (Kleinbock-Lindenstrauss-Weiss 2004; Weiss 2001). | Missing: A pi-defining period or functional identity coupled directly to base-16 fractional shifts and violated on 3 + K_w.
  Reopen if: Combine Diophantine or subspace estimates with an explicit pi-specific algebraic or analytic relation absent on 3 + K_w. [docs/m4-non-shadow-obstructions.md#21-full-measure-optimal-diophantine-and-transcendence-properties-inside-k_w-subset-x_w (M4-P1 Cycle 3)]
- [OBS-ROOT-CANTOR-EXPECTED-COUNT] (root) Exclude pi from missing-digit Cantor neighborhoods by Lebesgue expected-count proximity of rational approximations p_n / q_n -> pi with |pi - p_n / q_n| = q_n^(-tau_n).
  Killed by: [Structural Barrier] Zeilberger-Zudilin (2020) enforces limsup tau_n <= mu(pi) <= 7.103206 < 7.11 << tau_crit = log(16)/log(16/15) ~= 42.96, leaving eventually >= q_n^0.83465 expected rationals near 3 + X_w for large q_n (>= q_n^0.8344 under 7.11). | Missing: Deterministic arithmetic phase repulsion of the specific numerator p_n mod q_n rather than measure-averaged rational counting.
  Reopen if: Demonstrate structured non-generic numerator placement of a specific pi approximant family away from missing-digit residue cylinders. [docs/m4-non-shadow-obstructions.md#62-expected-count-rational-approximation-cantor-proximity-no-go-theorem-for-pi (M4-P1 Cycle 4)]
- [OBS-ROOT-NONLINEAR-SQUARE-NORMALITY] (root) Deduce base-16 disjunctivity of theta from base-16 (or all-base) normality of theta^2 or C^2 nonlinear pushforwards f(theta) with f'' != 0.
  Killed by: [Target Counterexample] Polynomial Fourier decay of f_* mu_w implies mu_w-a.e. xi in 3 + K_w has xi^2 normal in every integer base including base 16 while xi omits hex words (Mosquera-Shmerkin 2018; Baker-Banaji 2025). | Missing: Pointwise pullback rigidity linking f(pi) back to linear base-16 shifts of pi itself.
  Reopen if: None via smooth nonlinear pushforward normality alone; requires direct linear base-16 orbit control. [docs/m4-non-shadow-obstructions.md#32-base-independence-and-nonlinear-image-normality-barriers (M4-P1 Cycle 3)]
- [OBS-ROOT-BLACKBOX-CONJECTURES] (root) Derive base-16 disjunctivity of pi as a direct black-box corollary of Schanuel, Grothendieck/Andre Period Conjectures, Vojta, effective abc, or ERH/GRH.
  Killed by: [Missing Transfer / Audit Barrier] Audited black-box outputs of those global conjectures share their transcendence and field-independence properties with full-measure xi in 3 + K_w and supply no transfer bridge to archimedean base-16 digits. | Missing: An explicit intermediate equation translating global period or L-function hypotheses into modulo-1 base-16 shift constraints on pi.
  Reopen if: Produce a concrete transfer reduction where base-16 digit avoidance of pi forces an overdetermined algebraic or period dependency. [docs/m4-2026-playbook-audit.md#consolidated-fracture-table (2026 Playbook Audit)]
- [OBS-ROOT-SPARSE-PERIODIC-ORDER] (root) Infer base-16 interval coverage on a shift window solely from large multiplicative order ord_{q_{n,odd}}(16) of reduced approximant denominators.
  Killed by: [Target Counterexample] Sparse periodic block rationals 3 + 1/(16^m - 1) have ord_{16^m - 1}(16) = m growing unboundedly while base-16 shifts visit only m points and miss central intervals. | Missing: Quantitative cell occupancy or circular near-collision bounds across the certified post-preperiod shift window J_n(eta).
  Reopen if: Pair multiplicative-order lower bounds with direct window collision or Fourier discrepancy control on J_n(eta). [[clean-room-redacted-doc] (Scout S1 Spec)]
- [OBS-ROOT-SPARSE-ZERO-COLLISION-STRENGTH] (root) Treat universal-exponent near-linear all-pairs window near-collision bounds (for all eps > 0, <= L_r^(1+eps)) as necessary for base-16 normality or late open-interval visitation.
  Killed by: [Structural Barrier] Overwriting d_r = floor(L_r^(3/4)) leading hex digits with zeros at sparse zero-density anchors (sum_{s <= r} d_s / N_r -> 0) on a base-16 normal number preserves normality while forcing >= binom(max(0, d_r - ceil(log_16(H_r)) + 1), 2) = Omega(L_r^(3/2)) window near-collisions when log_16(H_r) = o(L_r^(3/4)), violating <= L_r^(1+eps) for all 0 < eps < 1/2. | Missing: Fixed-hole low-frequency Fourier witness or exceptional-direction avoidance targeting a fixed open interval I = (a, b) rather than all-pairs near-linear collision entropy.
  Reopen if: Use near-linear collision bounds strictly as a sufficient condition, or work directly with fixed-interval exceptional sets. [docs/m4-exceptional-direction-lifts.md#11-strength-mismatch-of-global-near-collision-bounds (Research Cycle 6)]
- [OBS-MULTIRADIX-MARGINAL-CROSSBASE] (multiradix) Exclude hex-word avoidance using marginal normality of pi in odd/non-power-of-2 bases (3, 5, 10) or Shmerkin-Wu dimension bounds dim_H(A) + dim_H(B) - 1 alone.
  Killed by: [Target Counterexample] Host (1995) and Hochman-Shmerkin (2015) prove mu_w-a.e. xi in 3 + K_w is normal in all non-2^k bases (dim_H(F_p(xi)) = 1), and dim_H(K_{16,F}) = log_16(15) > 0.9767 leaves Shmerkin-Wu's upper bound dim_H(K_{16,F}) + dim_H(B) - 1 > 0 whenever dim_H(B) > 1 - log_16(15) ~= 0.02328 (while even a zero dimension bound would not imply emptiness). | Missing: Direct x p-invariance induced on the circle hexadecimal accumulation set Omega_16(pi) subset R/Z (controlling integer carries and coprime denominator cofactors).
  Reopen if: Specify a coupled (2, p) identity for pi that maps accumulation points z in Omega_16(pi) to p*z in R/Z across carries. [docs/m4-non-shadow-obstructions.md#31-quantitative-furstenbergshmerkinwu-gap (M4-P1 Cycle 3)]
- [OBS-PADE-WRONSKIAN-PROJECTIVE-COLLAPSE] (pade) Assume nonvanishing consecutive Wronskians W_n = A_n B_{n+1} - A_{n+1} B_n != 0 automatically yield gcd(A_n, B_n) = 1 or modulo-1 orbit dispersion.
  Killed by: [Frame Countermodel] Coprime sequence (A_n, B_n) = (n, 3n + 1) has W_n = -1 != 0 yet B_n / A_n = 3 + 1/n -> 3 collapses modulo 1, while scaled pair (2n, 6n + 2) has W_n = -4 != 0 with gcd(A_n, B_n) = 2 dividing |W_n|. | Missing: Controlled gcd(A_n, B_n) cancellation together with positive asymptotic post-preperiod window slack Delta > 0 and cell dispersion on J_n(eta).
  Reopen if: Verify reduced denominator growth q_{n,odd} and direct window collision counts on J_n(eta) for tunable multi-weight period integrals. [[clean-room-redacted-doc] (Scout S1 Spec)]
- [OBS-MAHLER-THUE-MORSE-AUTOMATIC] (mahler) Separate pi from 2-automatic (16-automatic) numbers or push cofinal (delta, 1 - delta) visits to delta = 1/16 using only transcendence and irrationality exponent mu <= 7.103206 < 7.11.
  Killed by: [Target Counterexample] 2-automatic xi_TM(2, 3) in 3 + [2/15, 1/5] is transcendental with optimal mu = 2 using only hex digits {2, 3}, while companion tau_TM in (16/257, 271/4352) subset (1/17, 1/16) keeps all base-16 shifts within tau_TM < 1/16 of Z. | Missing: Value-level functional or differential-Mahler rigidity separating e^(i*pi) + 1 = 0 from finite-rank sigma_16-Mahler digit series (distinct from general 2-Mahler class M_2).
  Reopen if: Construct an auxiliary differential-Mahler functional with positive asymptotic slack that vanishes on 2-automatic series but not on pi. [docs/m4-non-shadow-obstructions.md#21-full-measure-optimal-diophantine-and-transcendence-properties-inside-k_w-subset-x_w (M4-P1 Cycle 3 & Research Cycle 3)]
- [OBS-CARLITZ-FF-CARRYFREE-SEAL] (carlitz) Force superlinear subword complexity p(k)/k -> infinity or infinitely many 11s in carry-free F_q((T^(-1))) period analogues from transcendence, mu <= 3, and non-squareness alone.
  Killed by: [Cross-Domain Analogue] Odd-q parity degeneracy forces a_{2k+1} = 0, and at q = 2 explicit transcendental non-square F_2((T^(-1))) series omit 11 forever: beta = T^(-1) + alpha^2 achieves bounded CF deg a_k <= 2 (mu = 2), while the binary Tribonacci projection (0 -> 01, 1 -> 02, 2 -> 0 mapped via 2 -> 0) has mu ~= 2.217 < 3 and exact subword complexity p(k) = 2k - 1 for k >= 2 (p(1) = 2). | Missing: Higher-degree symmetric-power or Frobenius-difference constraints sensitive to consecutive nonzero Laurent digits beyond degree-1 Wade bounds.
  Reopen if: Use carry-free F_2((T^(-1))) models strictly as negative controls and mechanism sandboxes rather than direct real-number refutations. [docs/m4-line2-toy-a2-carlitz.md#executive-summary (Wave-2 Line 2)]
- [OBS-PADE-S1-COMMON-WINDOW-AND-SINGLE-RETURN] (pade) Force interval dispersion across multi-weight linear combinations on a common certified error window J_n(eta), solve two-denominator single-return relations 16^t - p = h q_n + k q_{n+1} (p in {3, 5}) with |h||e_n| + |k||e_{n+1}| -> 0 on tested simplified Hata (S1-D) Q(i) contour integrals, or exclude primitive restricted-digit C_256 carries in dyadic windows [T, 2T] (0 < kappa < 1, T >= 2^17) from prescribed odd divisors M | Q (M <= c_kappa T^(1-kappa)) alone.
  Killed by: [Target Counterexample / Gate 1-2 Barrier] Triangle inequality traps any two eta-certified approximants within 2*eta across a common shift window while avoiding Thue-Morse convergents achieve W_k = +-1, a_k = 0, and observed L_k / log_16(q_{k,odd}) > 1.95 on 4/256 cells (k = 75, 76); tested (S1-D) denominators satisfy 5 | gcd(q_n, q_{n+1}) for 2 <= n <= 23 (0/1480 solvable for p in {3, 5}) while (S1-D) unconditionally guarantees only 0 < sigma < sigma_star ~= 0.068047 (extra asymptotic odd-gcd gain delta_n open; finite sigma_n < 1/8 at n in {50, 64, 65}); and for 0 < kappa < 1, T >= 2^17, single-digit flips x_h = 1/17 + 225/256^h in C_256 give odd multiples Q = M * L_tilde in [T, 2T] (M <= c_kappa T^(1-kappa)) with coprime P achieving |Q W - 256^k P| < (18/17) Q < 2 Q at depth k = ceil((1 + kappa) log_256(Q)). | Missing: Sequence-specific reduced-denominator structure beyond prescribed odd divisors establishing both |e_n| << Q_n^(-sigma) (sigma > kappa) and primitive depth-k carry exclusion along the same Q_n -> infinity subsequence.
  Reopen if: Construct an explicit higher-sigma period-integral family for pi/4 with sequence-specific cofactor control proving |e_n| << Q_n^(-sigma) and primitive carry exclusion on one shared Q_n -> infinity subsequence. [[clean-room-redacted-doc] (Research Cycles 9-14)]
- [OBS-MAHLER-S3-TM-SUBSHIFT-AND-EXCESS-OFFSETS] (mahler) Exclude critical or supercritical central-interval avoidance on pi via standalone or joint non-2-automaticity, non-2-Mahler membership, prefix-square stammering, mu(pi) < 7.10321, and either subshift desubstitution alignment S_k^min < 2^k or unbounded single-word excess sup_k (S_k^min - 2^k) = infinity.
  Killed by: [Target Counterexample] Both the minimal Thue-Morse subshift Omega_TM (S_k^min < 2^k, uniform mu(H(u)) <= 6 < 7.10321) and the run-bounded unbounded-excess family u_*(m) = prod_{k>=0} (mu^k(0))^(m_k) (m_0 = 1, m_2 = 3, m_i in {2, 3} for i >= 1, i != 2, sup_k (S_k^min - 2^k) = infinity, uniform mu(H(u_*(m))) <= 5 < 7.10321) contain 2^(aleph_0) non-2-automatic, non-2-Mahler transcendental critical avoiders. | Missing: A pi-specific recurrent-word complexity lower bound: either a single-length witness exists N >= 1, p_rec(N; pi) > 4 * 2^(ceil(log_2 N)) (< 8N, refuting actual critical avoidance) or the asymptotic divergence limsup_{N -> infinity} log p_rec(N; pi) / (log_2 N)^2 > log 3 (refuting the unrestricted 16-digit carry system).
  Reopen if: Prove either exists N >= 1, p_rec(N; pi) > 4 * 2^(ceil(log_2 N)) against actual critical avoidance or limsup_{N -> infinity} log p_rec(N; pi) / (log_2 N)^2 > log 3 against the unrestricted 16-digit carry system. [[clean-room-redacted-doc] (Research Cycles 11 & 14)]
````

8. **`Q3(b)` — Complete 37-line verbatim output of `tools/query_obstructions.py --pi-blind` (updated post-Pass-2):**
````text
# Obstruction Index (12/26 matched; mode: constant-blind operation-first)
- [OBS-ROOT-CANTOR-DIOPHANTINE] (root) Contradict base-b (b = 2^k) word avoidance of theta solely from optimal irrationality exponent mu(theta) = 2 or Mahler S-number bounds w_d(theta) = d.
  Killed by: [Target Counterexample] Full-measure points xi in self-similar missing-word Cantor sets K_w subset [0, 1] omitting sufficiently long base-b digit blocks satisfy mu(xi) = 2 and w_d(xi) = d for all d >= 1 while omitting base-b words (Kleinbock-Lindenstrauss-Weiss 2004; Weiss 2001). | Missing: A defining functional or period equation on theta coupled directly to base-b fractional shifts and violated across K_w.
  Reopen if: Couple Diophantine or subspace estimates with a specific functional relation on theta absent on generic Cantor points. [[constant-blind-redacted-source]]
- [OBS-ROOT-CANTOR-EXPECTED-COUNT] (root) Exclude theta from missing-word Cantor neighborhoods by Lebesgue expected-count proximity of rational approximations p_n / q_n -> theta with |theta - p_n / q_n| = q_n^(-tau_n) below the critical Hausdorff threshold 1 / (1 - dim_H(K_w)).
  Killed by: [Structural Barrier] When limsup tau_n << 1 / (1 - dim_H(K_w)), measure-averaged rational counting leaves q_n^(1 - tau_n(1 - dim_H(K_w))) >> 1 expected rationals near the missing-word subshift. | Missing: Deterministic arithmetic phase repulsion of the specific numerator p_n mod q_n away from missing-word cylinders.
  Reopen if: Prove non-generic numerator residue placement for the specific approximant family rather than measure-averaged counting. [[constant-blind-redacted-source]]
- [OBS-ROOT-NONLINEAR-SQUARE-NORMALITY] (root) Deduce base-b (b = 2^k) orbit density of theta from all-base normality of theta^2 or C^2 nonlinear pushforwards f(theta) with f'' != 0.
  Killed by: [Target Counterexample] Polynomial Fourier decay of f_* mu_w implies full-measure Cantor points xi in K_w have xi^2 normal in every integer base including base b while xi omits base-b words (Mosquera-Shmerkin 2018; Baker-Banaji 2025). | Missing: Pointwise pullback rigidity linking f(theta) back to linear base-b shifts of theta itself.
  Reopen if: None via smooth nonlinear pushforward normality alone; requires direct linear base-b orbit control. [[constant-blind-redacted-source]]
- [OBS-ROOT-BLACKBOX-CONJECTURES] (root) Derive base-b (b = 2^k) orbit density of theta as a black-box corollary of global transcendence, algebraic-independence, or L-function conjectures without a shift-coupling bridge.
  Killed by: [Missing Transfer / Audit Barrier] Uncountably many full-measure Cantor points xi in K_w lie outside the algebraic closure of any fixed countable subfield while avoiding base-b words. | Missing: An explicit intermediate equation translating global algebraic-independence hypotheses into archimedean modulo-1 base-b shift constraints.
  Reopen if: Construct an overdetermined algebraic or analytic system triggered specifically by base-b digit avoidance of theta. [[constant-blind-redacted-source]]
- [OBS-ROOT-SPARSE-PERIODIC-ORDER] (root) Infer base-b (b = 2^k) interval coverage on an approximant shift window solely from unbounded multiplicative order ord_{q_{n,odd}}(b) of reduced denominators.
  Killed by: [Target Counterexample] Sparse periodic block rationals 1 / (b^m - 1) have ord_{b^m - 1}(b) = m -> infinity while base-b shifts visit only m points and omit fixed open intervals (such as (3/5, 1) for all b >= 2 and m >= 3). | Missing: Quantitative cell occupancy or circular near-collision bounds across the certified post-preperiod shift window J_n(eta).
  Reopen if: Combine multiplicative-order lower bounds with direct window collision or Fourier discrepancy estimates on J_n(eta). [[constant-blind-redacted-source]]
- [OBS-ROOT-SPARSE-ZERO-COLLISION-STRENGTH] (root) Treat universal-exponent near-linear all-pairs window near-collision bounds (for all eps > 0, <= L_r^(1+eps)) as necessary for base-b normality or late open-interval visitation.
  Killed by: [Structural Barrier] Overwriting d_r = floor(L_r^(3/4)) leading base-b digits with zeros at sparse zero-density anchors (sum_{s <= r} d_s / N_r -> 0) on a base-b normal number preserves normality while forcing >= binom(max(0, d_r - ceil(log_b(H_r)) + 1), 2) = Omega(L_r^(3/2)) window near-collisions when log_b(H_r) = o(L_r^(3/4)), refuting <= L_r^(1+eps) for all 0 < eps < 1/2. | Missing: Fixed-hole low-frequency Fourier witness or exceptional-direction avoidance targeting a fixed open interval I = (u, v) rather than all-pairs collision entropy.
  Reopen if: Use near-linear collision bounds strictly as a sufficient condition, or bound fixed-interval exceptional sets directly. [[constant-blind-redacted-source]]
- [OBS-MULTIRADIX-MARGINAL-CROSSBASE] (multiradix) Exclude base-b (b = 2^k) word avoidance using marginal normality of theta in multiplicatively independent bases p or Shmerkin-Wu dimension bounds dim_H(A) + dim_H(B) - 1 alone.
  Killed by: [Target Counterexample] Host (1995) and Hochman-Shmerkin (2015) prove full-measure Cantor points xi in K_w are normal in every base p multiplicatively independent of 2 (dim_H(F_p(xi)) = 1), and Shmerkin-Wu's upper bound dim_H(K_w) + dim_H(B) - 1 is strictly positive whenever dim_H(B) > 1 - dim_H(K_w) (while even a zero dimension bound does not imply emptiness). | Missing: Direct (x p)-invariance induced on the circle base-b accumulation set Omega_b(theta) subset R/Z across integer carries and denominator cofactors.
  Reopen if: Establish a coupled (b, p) functional relation mapping accumulation points z in Omega_b(theta) to p*z in R/Z. [[constant-blind-redacted-source]]
- [OBS-PADE-WRONSKIAN-PROJECTIVE-COLLAPSE] (pade) Assume nonvanishing consecutive determinants W_n = A_n B_{n+1} - A_{n+1} B_n != 0 of linear forms A_n theta - B_n automatically yield gcd(A_n, B_n) = 1 or modulo-1 orbit dispersion.
  Killed by: [Frame Countermodel] Coprime sequence (A_n, B_n) = (n, c*n + 1) has W_n = -1 != 0 yet B_n / A_n -> c collapses modulo 1, while scaled pair (2n, 2c*n + 2) has W_n = -4 != 0 with gcd(A_n, B_n) = 2 dividing |W_n|. | Missing: Controlled gcd(A_n, B_n) cancellation paired with positive asymptotic post-preperiod window slack Delta > 0 and cell dispersion on J_n(eta).
  Reopen if: Measure reduced odd-denominator growth q_{n,odd} and direct window collision statistics on tunable multi-weight linear forms. [[constant-blind-redacted-source]]
- [OBS-MAHLER-THUE-MORSE-AUTOMATIC] (mahler) Separate theta from 2-automatic numbers or force interior digit diversity using only transcendence and optimal irrationality exponent mu(theta) = 2.
  Killed by: [Target Counterexample] Explicit 2-automatic Thue-Morse series achieve transcendence and optimal irrationality exponent mu = 2 with linear subword complexity p_b(m) = O(m) (and for b >= 4 using only two base-b digits) while omitting fixed open intervals. | Missing: Value-level differential-Mahler or functional rigidity incompatible with finite-rank Mahler digit equations (distinct from the larger general Mahler-value class).
  Reopen if: Construct an auxiliary differential-Mahler functional with positive asymptotic slack that vanishes on 2-automatic series but not on theta. [[constant-blind-redacted-source]]
- [OBS-CARLITZ-FF-CARRYFREE-SEAL] (carlitz) Force superlinear subword complexity p(m)/m -> infinity in carry-free F_q((T^(-1))) Laurent series from transcendence, bounded irrationality exponent mu <= 3, and non-squareness alone.
  Killed by: [Cross-Domain Analogue] Odd-q parity degeneracy forces vanishing odd-index digits, and at q = 2 explicit transcendental non-square F_2((T^(-1))) series omit 11 forever: beta = T^(-1) + alpha^2 achieves bounded CF deg a_k <= 2 (mu = 2), while the binary Tribonacci coding (0 -> 01, 1 -> 02, 2 -> 0 with 2 mapped to 0) has mu ~= 2.217 < 3 and exact subword complexity p(m) = 2m - 1 for m >= 2 (p(1) = 2). | Missing: Higher-degree symmetric-power or Frobenius-difference constraints sensitive to consecutive nonzero digits beyond degree-1 multiplier bounds.
  Reopen if: Use carry-free function-field series strictly as negative-control sandboxes rather than direct archimedean refutations. [[constant-blind-redacted-source]]
- [OBS-PADE-S1-COMMON-WINDOW-AND-SINGLE-RETURN] (pade) Force interval dispersion in the tested fixed power-of-two radix b_0 across multi-weight linear combinations on a common certified error window J_n(eta), solve two-denominator single-return relations b_0^t - p = h q_n + k q_{n+1} for the tested coprime multipliers p in {3, 5} with |h||e_n| + |k||e_{n+1}| -> 0 on the tested contour-integral family, or exclude primitive carries for the tested two-digit squared-radix Cantor set in dyadic windows [T, 2T] (0 < kappa < 1, T >= 2^17) from prescribed odd divisors M | Q (M <= c_kappa T^(1-kappa)) alone.
  Killed by: [Target Counterexample / Gate 1-2 Barrier] Triangle inequality traps any two eta-certified approximants within 2*eta across a common shift window while avoiding 2-automatic convergents provide observed finite witnesses with W_k = +-1, zero 2-adic preperiod, and L_k / log_{b_0}(q_{k,odd}) > 1.95 occupying O(1) cells in the tested fixed radix b_0; a common prime divisor r | gcd(q_n, q_{n+1}) (r = 5 with b_0 == 1 mod 5 and p != 1 mod 5 for the tested multipliers p in {3, 5}) on tested finite windows blocks b_0^t - p solvability while the tested contour family guarantees the positive reduced exponent range 0 < sigma < sigma_star (with additional asymptotic odd-gcd gain delta_n open and finite samples satisfying sigma_n < 1/8); and for 0 < kappa < 1, T >= 2^17, a single-digit-flip construction in the tested two-digit squared-radix Cantor set yields odd multiples Q = M * L_tilde in [T, 2T] for any odd M <= c_kappa T^(1-kappa) with coprime P satisfying |Q W - (b_0^2)^k P| < 2 Q at squared-radix depth k = ceil((1 + kappa) log_{b_0^2}(Q)). | Missing: Sequence-specific reduced-denominator structure beyond prescribed odd divisors establishing both |e_n| << Q_n^(-sigma) (sigma > kappa) and primitive squared-radix depth-k carry exclusion along the same Q_n -> infinity subsequence.
  Reopen if: Construct an explicit higher-sigma period-integral family for theta with sequence-specific cofactor control proving |e_n| << Q_n^(-sigma) and primitive carry exclusion on one shared Q_n -> infinity subsequence. [[constant-blind-redacted-source]]
- [OBS-MAHLER-S3-TM-SUBSHIFT-AND-EXCESS-OFFSETS] (mahler) Exclude critical or supercritical central-interval avoidance in the tested fixed power-of-two radix b_0 on theta via standalone or joint non-2-automaticity, non-2-Mahler membership, prefix-square stammering, known finite irrationality-exponent upper bounds mu(theta) <= mu_0 (mu_0 >= 6), and either subshift desubstitution alignment S_m^min < 2^m or unbounded single-word excess sup_m (S_m^min - 2^m) = infinity.
  Killed by: [Target Counterexample] In the tested fixed radix b_0, both the minimal Thue-Morse subshift Omega_TM (S_m^min < 2^m, uniform irrationality exponent <= 6 <= mu_0) and the run-bounded unbounded-excess family u_*(m) = prod_{j>=0} (mu^j(0))^(m_j) (m_0 = 1, m_2 = 3, m_i in {2, 3} for i >= 1, i != 2, sup_m (S_m^min - 2^m) = infinity, uniform irrationality exponent <= 5 <= mu_0) contain 2^(aleph_0) non-2-automatic, non-2-Mahler transcendental critical avoiders. | Missing: A theta-specific recurrent-word complexity lower bound in the tested fixed radix b_0: either a single-length witness exists N >= 1, p_rec(N; theta) > 4 * 2^(ceil(log_2 N)) (< 8N, refuting actual critical avoidance) or the asymptotic divergence limsup_{N -> infinity} log p_rec(N; theta) / (log_2 N)^2 > log 3 (refuting the unrestricted base-b_0 carry system).
  Reopen if: Prove in the tested fixed radix b_0 either exists N >= 1, p_rec(N; theta) > 4 * 2^(ceil(log_2 N)) against actual critical avoidance or limsup_{N -> infinity} log p_rec(N; theta) / (log_2 N)^2 > log 3 against the unrestricted base-b_0 carry system. [[constant-blind-redacted-source]]
````


---

## 4. Independent Acceptance Review — Pass 2 (Focused Recheck)

- **Reviewer:** Fresh read-only ChatGPT Astra (`codex exec -m gpt-6.3-astra --disable code_mode_host --web-search disabled --no-subagents --no-read-memories --ephemeral -s read-only`), `session id: 01a2b427-f9a8-7123-8a4e-ed4af781c585`, `57s`, `72,663` tokens, `0` tool calls, exit `0`.
- **Pass 2 scoped diff (`diff.patch`):** `79275` bytes, SHA-256 `5fc7f09bd0baabe6a66d7e1f3de1dd99a763f0bd29878945f321ee96482b6368`
- **Pass 2 inline review packet (`review_packet.md`):** `222668` bytes, SHA-256 `59fbdd485c7561cba17532feaef8b27be24fe62a1d61a953ae1b83b51da08df6`

### Verbatim Pass 2 reviewer response

````text
## 1. Brief verdict

**Changes requested before acceptance.** The Pass 1 repairs substantially improve mathematical fidelity. However, two additional mathematical discrepancies remain, and the ordinary Padé entry still omits the prescribed carry depth.

The backfill establishes no new mathematical progress on `V`, `Hpi`, M4, or `PiHexadecimalDisjunctivity`.

## 2. Defects

### D6 — Major. The blind Padé projection generalizes the modular obstruction beyond the tested multipliers.

**Location:** `tools/query_obstructions.py:165–166`.

The projection replaces `p in {3, 5}` with `p coprime to b_0` while retaining the assertion that persistent common prime factors block solvability.

The obstruction requires an incompatible residue. At the tested radix, \(16^t\equiv1\pmod5\), so the common factor 5 obstructs both tested multipliers. But \(p=11\) is coprime to 16 and satisfies \(16^t-11\equiv0\pmod5\). The same common factor supplies no obstruction in that case.

**Repair:** Restrict the projection to the tested coprime multipliers and explicitly retain their incompatible residues modulo a common prime divisor. Add a regression assertion preserving that restriction.

Current scope. High confidence in the finding and proposed textual repair. Untested.

### D7 — Major. The Cycle 12–13 entry conflates the mixed-prefix norm with the central-interval threshold.

**Location:** `docs/obstructions-index.json:225–226`, `OBS-BBP-C12-C13-Z13-STEERING-AND-UNBOUNDED-HAUSDORFF`.

The mechanism describes pushing \(D_s=\operatorname{ratCircleNorm}(17S_s+M(s+1))\) past \(\tau_{\rm TM}\). The owner’s sufficient conditions instead require the specified parity or gap/upper-wall criteria.

This distinction matters even for critical avoiders. The Thue–Morse word contains `0011` recurrently. At such positions its hexadecimal `{0,F}` valuation \(y\) satisfies

\[
\frac{255}{65536}\le y<\frac1{256},
\qquad
\tau_{\rm TM}<\frac{4335}{65536}\le\|17y\|<\frac{17}{256}.
\]

Thus critical avoidance is compatible with recurrent exceedance of \(\tau_{\rm TM}\) by the multiplied circle norm. For decaying coefficients, the mixed-prefix expression approximates the corresponding multiplied shift with vanishing error.

Consequently, the existence of the stated critical-avoiding series does not refute the mechanism as currently phrased.

**Repair:** Describe the attempted conclusion as establishing the owner’s cofinal supercritical visitation criteria through the mixed-prefix norms. Retain the two-parity threshold `15/256`, or the parity-free gap `[15/256, 1/16]` and upper wall `271/4096`.

Current scope. High confidence in the discrepancy. Proposed wording untested.

### D8 — Moderate. The ordinary Padé entry leaves the carry depth unspecified.

**Location:** `docs/obstructions-index.json:208`, with the corresponding Pass 1 D4 disposition in the new review report.

The blind projection specifies

\[
k=\left\lceil(1+\kappa)\log_{256}Q\right\rceil
\]

in its anonymized radix notation. The ordinary entry uses `256^k` and `depth-k` without defining `k`. The report describes this condition as retained.

The counterexample concerns a prescribed depth depending on \(Q\) and \(\kappa\). An unrestricted or unspecified depth changes the obstruction’s meaning.

**Repair:** Add the displayed depth to the ordinary `killed_by` field and assert both depth formulas in the regression test.

Current scope. High confidence. Untested.

## 3. Nonblocking improvements

**I4 — Strengthen the rendering regression against substitution of entries.**
`tests/test_obstructions_index.py:525–535`.

The new test checks 37 lines and absence of the truncation message. An incorrect selection containing twelve different entries could satisfy both checks. Compare the rendered identifier set with the expected non-BBP identifier set in both modes. This would provide inexpensive coverage of selection correctness alongside the existing leakage checks. Untested.

**I5 — Clarify the interpolation normalization.**
`docs/obstructions-index.json:235`.

The interpolation statement correctly gives \(\mathcal L_P(1/16)=a\pi/4+b\). Specify that choosing \((a,b)=(q,-u)\) embeds an approximation \(u/q\) to \(\pi/4\), recovering \(4u/q\) for \(\pi\) after reduction. This removes ambiguity about which convergent is recovered. Low-cost documentation improvement, untested.

## 4. Open questions or missing evidence

**None remaining from Pass 1.**

The supplied theorem signature resolves Q1. The additional owner excerpts resolve Q2 at the level of the indexed refinements. Both complete renderings and the removal of the identifying irrationality cutoff resolve Q3 for the supplied outputs.

Independent checkout and execution verification remain unavailable, as recorded below.

## 5. Coverage & limitations

### Pass 1 disposition recheck

| Items | Assessment |
|---|---|
| D1 | Resolved. Both reconstruction implications retain their agreement hypotheses. |
| D2 | Resolved for the finite convergent observations and guaranteed exponent direction. D6 is a separate multiplier issue. |
| D3 | Resolved. Fixed-radix scope and generic exponent bounds retained. |
| D4 | Quantified ranges and construction restored. Ordinary carry-depth omission remains under D8. |
| D5 | Resolved. Sufficiency and the particular sharpness witness are distinguished. |
| I1–I3 | Implemented. The two complexity criteria, mixed-prefix denominator argument and focused regression coverage are present. |
| Q1–Q3 | Supplied evidence resolves the original questions. |

I inspected all six added entries, both projections, the regression test, README addition and review report in the supplied five-file patch `5fc7f09bd0ba`, against baseline `16578fc6760a`.

The remaining substantive checks support the Cycle 7 growing-twist inequality, Cycle 8 coherent relaxation range, separate finite and asymptotic Padé evidence, distinct Mahler exponent bounds, unrestricted versus polynomial-denominator Hausdorff distinction, diagonal error divergence, and eight-channel interpolation construction.

Both supplied compact outputs contain twelve entries in 37 lines without truncation. I found no explicit BBP identifier or coefficient-formula leakage in the clean-room output, and no explicit target constant, identifying `7.11` cutoff, or unredacted source path in the blind output.

**Guides read and applied in full**

| Guide | Supplied SHA-256 prefix |
|---|---|
| `AGENTS.md` | `bb7ff24fcff8` |
| `docs/gemini-review.md` | `aa856abbedc3` |
| Strategy and tooling review | `01bfcae91c73` |
| Adversarial Lean proof review | `5e1ed89a9548` |

**Caller receipts:** 63 passing offline tests, documentation validation, 26 validated entries, both compact renderings and successful whitespace checks.

**Independent verification limits:** The read-only shell host was disabled. I could inspect the complete supplied material and reason through its mathematical claims, but could not independently establish checkout identity, recompute hashes, or inspect additional surrounding implementation. I ran no builds or probes, changed no files, performed no Git mutations, contacted no network services and launched no agents.

**Acceptance remains blocked by D6–D8.**
````

### Caller dispositions for Pass 2 (`D6`–`D8`, `I4`–`I5`)

- **`D6` (Major — Resolved in `tools/query_obstructions.py` & `tests/test_obstructions_index.py`):** Restricted `PI_BLIND_PROJECTIONS["OBS-PADE-S1-COMMON-WINDOW-AND-SINGLE-RETURN"]` from generic `(p coprime to b_0)` to `the tested coprime multipliers p in {3, 5}` and explicitly retained their incompatible residues modulo the common prime divisor (`r = 5 with b_0 == 1 mod 5 and p != 1 mod 5 for the tested multipliers p in {3, 5}`), with regression assertions in `tests/test_obstructions_index.py`.
- **`D7` (Major — Resolved in `docs/obstructions-index.json` & `tests/test_obstructions_index.py`):** Replaced `"Push supercritical depth-one circle norms D_s = ratCircleNorm(17 S_s + M(s+1)) past tau_TM"` in `OBS-BBP-C12-C13-Z13-STEERING-AND-UNBOUNDED-HAUSDORFF` with the exact supercritical visitation criteria on `D_s = ratCircleNorm(17 S_s + M(s+1))` (`two-parity D_s >= 15/256, or parity-free gap [15/256, 1/16] / upper wall D_s >= 271/4096`, noting in `killed_by` that `M_3` and `M_CM` lock `D_s >= 15/256` to one parity while avoiding `[15/256, 1/16] U [271/4096, 1/2]`), with regression assertions in `tests/test_obstructions_index.py`.
- **`D8` (Moderate — Resolved in `docs/obstructions-index.json` & `tests/test_obstructions_index.py`):** Added `at depth k = ceil((1 + kappa) log_256(Q))` directly to `OBS-PADE-S1-COMMON-WINDOW-AND-SINGLE-RETURN.killed_by` in `docs/obstructions-index.json` (matching `at squared-radix depth k = ceil((1 + kappa) log_{b_0^2}(Q))` in `PI_BLIND_PROJECTIONS`), and asserted both depth formulas in `tests/test_obstructions_index.py`.
- **`I4` (Improvement — Resolved in `tests/test_obstructions_index.py`):** Extracted the rendered `[OBS-...]` identifier sequence in both `--exclude-basis bbp` and `--pi-blind` compact outputs and asserted exact list equality against all `12` non-BBP identifiers in `docs/obstructions-index.json`.
- **`I5` (Improvement — Resolved in `docs/obstructions-index.json` & `tests/test_obstructions_index.py`):** Clarified the period-preserving interpolation normalization in `OBS-BBP-C14-ANSATZ-FREE-HERMITE-PADE-INTERPOLATION.killed_by` as `L_P(1/16) = a*(pi/4) + b (so (a, b) = (q, -u) embeds any rational approximation u/q to pi/4 and recovers 4u/q for pi in reduced form)`.

---

## 5. Independent Acceptance Review — Pass 3 (Focused Recheck)

- **Reviewer metadata:** Fresh read-only ChatGPT Astra (`codex exec -m gpt-6.3-astra --disable code_mode_host --web-search disabled --no-subagents --no-read-memories --ephemeral -s read-only`), `session id: 01a2b42d-2111-75f1-8f94-cb7dae64f627`, `46s`, `75,746` tokens, `0` tool calls, exit `0` — **Accept the supplied backfill (0 remaining defects, 0 blocking questions)**
- **Scoped diff (`diff.patch`):** `92377` bytes, SHA-256 `060f210c5a3fbd5f2b3629d95a5d2aa518250c765bb7182c644dc4d162dac275`
- **Inline review packet (`review_packet.md`):** `233966` bytes, SHA-256 `1b17473390506a1746ff8ab0115100e7a4268ee2998d15f8f5e7c9bd4f8aa60f`

### Verbatim Pass 3 reviewer response

````text
## 1. Brief verdict

**Accept the supplied backfill.** Pass 2 defects D6–D8 are resolved, and improvements I4–I5 are implemented. The earlier repairs remain intact. I found no remaining acceptance-blocking mathematical or tooling defects.

The patch records existing obstructions. `V`, `Hpi`, cofinal supercritical BBP exceedance, M4, and `PiHexadecimalDisjunctivity` remain open.

## 2. Defects

**None remaining.**

| Prior item | Pass 3 assessment |
|---|---|
| D1–D5 | Resolved. The corrected agreement hypotheses, bounded-height sufficiency, fixed-radix scope, finite evidence and prescribed-divisor restrictions remain present. |
| D6 | Resolved. The blind projection restricts the multipliers to `{3, 5}` and retains the incompatible residues modulo 5. |
| D7 | Resolved. The mixed-prefix criterion distinguishes two-parity exceedance from parity-free gap and upper-wall visitation. |
| D8 | Resolved. Both representations specify the prescribed carry depth, with corresponding regression assertions. |

For D6, \(b_0\equiv1\pmod5\) implies \(b_0^t-p\equiv1-p\not\equiv0\pmod5\) for both tested multipliers. The previous counterexample \(p=11\) falls outside the corrected scope.

For D7, the corrected mechanism requires cofinal visitation under the appropriate parity or interval conditions. The supplied positive-margin argument supports eventual mixed-prefix avoidance, and the decaying tails permit transfer of the multiplied-orbit obstruction.

For D8, substituting \(b_0=16\) makes the ordinary and blind depth formulas identical.

## 3. Nonblocking improvements

**I6 — Make eventuality explicit in the countermodel description.**

`docs/obstructions-index.json:226`, `OBS-BBP-C12-C13-Z13-STEERING-AND-UNBOUNDED-HAUSDORFF`.

The mechanism correctly specifies cofinal criteria. Its `killed_by` parenthesis describes parity locking and interval avoidance without explicitly saying “for all sufficiently large \(s\).” The supplied §8.2 argument establishes eventual avoidance.

Adding that qualifier would prevent an isolated reading of the field as an all-index assertion. The current cofinal context supports the intended interpretation, so this is nonblocking. Current scope, low cost, high confidence. Proposed wording untested.

**Earlier improvements I1–I5 are implemented.** In particular, the ordered identifier-list comparison addresses substitution and omission risks, and the interpolation normalization correctly recovers \(4u/q\) from the chosen approximation to \(\pi/4\).

## 4. Open questions or missing evidence

**None remaining that undermine acceptance of the supplied patch.**

Q1–Q3 remain resolved by the supplied theorem signature, owner excerpts and complete compact renderings.

Independent checkout and execution verification were unavailable, as detailed below.

## 5. Coverage & limitations

### Mathematical coverage

| Entry | Independent assessment |
|---|---|
| Cycle 7 decimation and growing twist | The absolute-value inequality matches the supplied Lean signature. The height condition is sufficient, with the particular sharpness witness distinguished. |
| Cycle 8 cross-anchor steering | The coherent relaxation retains \(0\le k<N_r-2L_r\). Both reconstruction arguments retain their additional agreement hypotheses. |
| Padé, Cycles 9–14 | Finite convergent observations, tested modular obstruction, guaranteed exponent range, open additional gcd gain, prescribed-divisor domain and shared-subsequence requirement are preserved. |
| Mahler, Cycles 11 and 14 | The two families retain their respective \(\mu\le6\) and \(\mu\le5\) bounds. The single-length recurrent-complexity witness is distinguished from the asymptotic carry-system criterion. |
| Cycles 12–13 Hausdorff obstruction | The unrestricted countermodel and polynomial-denominator rigidity regimes remain distinct. The diagonal exponential lower bound agrees with the supplied derivation. |
| Cycle 14 interpolation | The \(8m\)-condition Cauchy system supports the stated degree and vanishing order. The normalization and reduced recovery are correct. |

### Tooling and isolation

I inspected both supplied compact outputs. Each contains the same twelve non-BBP identifiers in order, occupying 37 lines without a truncation marker.

- **`--exclude-basis bbp`** — No explicit incumbent BBP identifier or coefficient formula appears.
- **`--pi-blind`** — No explicit target constant, identifying irrationality cutoff, hexadecimal radix declaration, or unredacted source path appears. The two new projections retain their tested-radix restrictions.
- **Regression coverage** — The added assertions address the corrected hypotheses, depth formulas, multiplier restriction, interpolation normalization and rendered identifier sequence.

Retaining the existing index and projection architecture is justified for this backfill. The change supplies relevant negative knowledge ahead of Cycle 15 without adding another research tool or dependency.

### Guides read and applied in full

| Guide | Supplied SHA-256 prefix |
|---|---|
| `AGENTS.md` | `bb7ff24fcff8` |
| `docs/gemini-review.md` | `aa856abbedc3` |
| `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` | `01bfcae91c73` |
| `docs/code-reviews/lean-adversarial-review-prompt.md` | `5e1ed89a9548` |

**Independent inspection** covered the complete supplied five-file patch `060f210c5a3f` against stated baseline `16578fc6760a`, the owner summaries and excerpts, prior dispositions, both renderings, regression test and review documentation.

**Caller receipts** comprise 63 passing offline tests, validation of 135 tracked Markdown files and 26 index entries, both compact outputs, and successful whitespace checks.

**Verification limits** — The read-only shell host was disabled. I could not independently establish checkout identity, recompute hashes or inspect additional surrounding implementation. I ran no builds or probes, changed no files, performed no Git mutations, contacted no network services and launched no agents.

**Final disposition:** Eight prior defects resolved, five prior improvements implemented, three prior evidence questions resolved, one new nonblocking clarification, and no remaining acceptance-blocking findings.
````

### Caller disposition for Pass 3 (`I6`)

- **`I6` (Nonblocking clarification — Deferred without post-acceptance edits to `docs/obstructions-index.json`):** `OBS-BBP-C12-C13-Z13-STEERING-AND-UNBOUNDED-HAUSDORFF.mechanism` explicitly frames the target properties as *cofinal* supercritical visitation criteria (`Establish cofinal supercritical visitation criteria on mixed-prefix norms D_s`), so the parenthetical in `killed_by` (`locking D_s >= 15/256 to one parity and avoiding [15/256, 1/16] U [271/4096, 1/2]`) negates cofinal exceedance (holding for all sufficiently large `s`, as quoted in §3 item 4 above). Kept `docs/obstructions-index.json`, `tools/query_obstructions.py`, `tests/test_obstructions_index.py`, and `docs/codex-reports/README.md` byte-identical to the accepted Pass 3 diff (`060f210c5a3f`), noting `I6` for optional wording polish when `docs/obstructions-index.json` is next updated after Cycle 15.
