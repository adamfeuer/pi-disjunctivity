# Proof plan for hexadecimal disjunctivity of pi

**Planning baseline:** 2026-11-24, commit
`56ca22e1a9776ee7a5d7b4e36103f932d3b45646` on `feature/attempt-01`.

This is the mathematical roadmap and the owner of exact milestone contracts.
The [blueprint](proof-blueprint.md) indexes checked declarations, dependencies,
and unproved hypotheses; dated validation and publication evidence live in the
[research log](research-log.md) and linked handoffs. Follow the
[workflow](proof-workflow.md) for execution and the [meta-plan](meta-proof-plan.md#operating-summary)
for how evidence should change this plan and the proving process. Start with
[current M4 priorities](#current-m4-priorities) before following dated entries.

Next session: <!-- current-prompt --> [Current prompt: M4 with Carbon and Astra](session-prompts.md#current-prompt-m4-with-carbon-and-astra)
defines the full Step 5 research and acceptance scope, authorized when invoked.
Saving it starts no research. B1–B3 and the [tooling milestone](b2-improvements-handoff.md)
are complete; [the B3 handoff](b3-handoff.md) records acceptance/publication.
The [M4 handoff](m4-handoff.md) records the initial attempt's evidence and follow-up continuation.
Universal visitation remains open, and B4/P3 retain their hypotheses.

The goal is to prove `PiDisjunctivity.PiHexadecimalDisjunctivity`: every finite
hexadecimal word occurs contiguously after the radix point of `Real.pi`,
including words with leading zeros. The repository has completed the
formulation and equivalence proofs. The remaining task is a research problem:
we do not currently have a complete mathematical proof to translate into Lean.

The proposed route is to use the Bailey–Borwein–Plouffe (BBP) series to study
pi's hexadecimal orbit, prove that this particular orbit visits every interval,
and apply the existing equivalence. BBP gives useful arithmetic structure; it
does not by itself establish the required visits. Step 5 below is the unresolved
mathematical step. The other steps prepare, connect, or check that argument.

This document plans the proof attempt requested for this branch. The scope
restrictions in the older formulation documents describe the previous phase;
the formulation review is already complete. The original planning change added
no Lean proofs or assumptions; later bounded milestones add the checked
reductions, conditional general lemmas, and unconditional BBP identity below.

## Overview: mathematical status and formalization work

Steps 1–4 involve established mathematics and formalization work. Step 5
requires discovering a mathematical argument. Established mathematics can
still take substantial work to implement and check in Lean.

| Step | Mathematical status | Status in this repository |
| --- | --- | --- |
| **1. Verified foundation** | Solved. | Already proved and checked in Lean, including the digit–interval and orbit equivalences. |
| **2. Isolate interval hitting** | An elementary consequence of the existing equivalences that expresses exactly what remains to prove. | Completed by the bounded pilot in `OrbitCriteria.lean`: a general equivalence and a conditional π reduction, both audited. |
| **3. Prove the BBP identity** | A classical, established theorem with published proofs. | Complete: `hasSum_bbpCoeff` proves the full `HasSum ... Real.pi` identity, using the checked term integral, pointwise series/domination, interchange, rational algebra, derivative, and FTC evaluation. Independent local proofs preserve the external-code attribution boundary. |
| **4. Connect BBP to the orbit** | The identities, tail estimates, and conditional transfer argument have standard proof methods. This plan supplies the mathematical outline. | B4, the general conditional transfer, is checked. B2 split, recurrence/range, and exact orbit identity are checked. B3 coefficient/tail bounds and decay are checked; B3 acceptance evidence is in its handoff. The conditional transfer still requires late visits. |
| **5. Prove universal visitation** | Open mathematical research; no complete proof method is supplied. | The decisive missing argument about this particular recurrence. |

The qualification for Step 4 is that it proves an implication:

```text
IF the BBP recurrence visits every interval arbitrarily late,
THEN pi's actual orbit visits every interval.
```

The shrinking error lets us transfer visits. It does not produce those visits;
producing them is Step 5.

```text
1       Completed and checked.
2       Completed and checked; the π hitting hypothesis is still open.
3       Completed and checked: the full BBP HasSum identity.
4       General transfer, B2 orbit bridge and B3 tail control checked; visitation is still required.
5       Open mathematical research; no complete proof method supplied.
```

Steps 2–4 have sound mathematical routes, but their Lean implementations are
not necessarily quick. Completing them supplies useful, verified infrastructure
without necessarily bringing us closer to the discovery needed for Step 5.
Steps 6–7 then assemble and audit the result once that missing argument exists.

## Viewpoint

In proving, try to keep the proof as simple as possible, proving no unneeded lemmas or theorems. When finishing a step or milestone, commit code and documentation, then go through the proof and verify that each piece is needed for the proof. Remove unnecessary pieces that don't matter to the proof's line of reasoning. Commit the results.

Make sure each functional block of Lean code is thoroughly tested. Use Lean and mathematical best practices to do that.

<a id="changed-file-reviews-with-gemini-carbon"></a>

### Independent changed-file reviews

At each milestone, review the complete task-owned diff before its initial
commit under the [review procedure](gemini-review.md), including exact scope,
read-only inspection, evidence capture and bounded recovery. For M4 use the
[independent Astra reviewer](gemini-review.md#current-user-directed-reviewer-replacement).
Carbon supervises M4. Historical Carbon reviewer instructions remain dormant. Include
relevant surrounding code and documentation; for documentation-only milestones,
review changed arguments, plans, and source assessments without inventing proof work.
Supply the [required adversarial background](gemini-review.md#select-the-adversarial-review-background)
for the milestone's subject. Retain separate defects, improvement suggestions,
and open questions with the procedure's per-item dispositions.

Request intermediate reviews when useful, especially after a substantial proof
block, a theorem-contract/dependency change, or before building on an uncertain
argument. Preserve the Viewpoint post-commit necessity review above. Obtain a
focused independent follow-up for substantive fixes or simplifications before
committing them. Evaluate findings independently, record fixes or reasons for
declining them, and rerun affected checks. No empty follow-up commit is required.
Record evidence and limitations in the research log or a linked report.

## 1. Start from the verified formulation

**Status: implemented.** Preserve the definitions and reuse these results:

| Existing result | What it supplies |
| --- | --- |
| `blockValue_eq_sum`, `blockValue_lt`, `exists_blockValue_eq`, `blockValue_injective` | Length-`k` words correspond exactly to integers `0 <= m < 16^k`, with length and leading zeros retained. |
| `floor_pow_eq_digits`, `truncation_error`, `hasSum_baseDigit` | The defined digits reconstruct the intended nonnegative real expansion. |
| `baseDigit_fract_pow`, `block_iff_mem_interval` | A word at position `n` is equivalent to a visit of `fract(16^n*x)` to its hexadecimal interval. |
| `isDisjunctive_iff_orbitClosure` | For `x >= 0`, every word occurs if and only if the orbit closure in the real line is `[0,1]`. |
| `piHexadecimalDisjunctivity_iff_orbitClosure` | The preceding equivalence specialized to pi. |
| `isDisjunctive_occurs_ge` | Once disjunctivity is proved, every word occurs arbitrarily late. |

The last result assumes disjunctivity; it cannot supply the missing pi proof.
The checked `243F` example confirms the initial digits, but proves no assertion
about arbitrary words.

The implementation is in [the Lean modules](../PiDisjunctivity.lean), with
full theorem-type and guarded axiom audits in [Test.lean](../Test.lean), the
executable inventory for the foundations and subsequent BBP results. The
[formulation review](formulation-review.md) and [follow-up](review-follow-up.md)
record the completed mathematical review. Arbitrary-base generalization and a
normal-number API are not prerequisites for this attempt.

**Deliverable:** retain this foundation and its checks throughout the proof work.

## 2. Isolate exactly what must be proved about pi

**Status: implemented and audited by the bounded pilot.**
[`OrbitCriteria.lean`](../PiDisjunctivity/OrbitCriteria.lean) exports
`isDisjunctive_iff_hitsHexadecimalIntervals` for every nonnegative real and
`piHexadecimalDisjunctivity_of_hitsHexadecimalIntervals` for π. The latter
requires the full interval-hitting assertion below as an explicit hypothesis.
No new proposition definition or unconditional π claim was added.

Write `t_n = fract(16^n*pi)`. For a word of length `k` and integer value `m`,
its interval is

```text
I(k,m) = [m / 16^k, (m+1) / 16^k).
```

It is enough to prove the following statement, with no distribution assumption:

```text
For every k >= 0 and every integer 0 <= m < 16^k,
there exists n >= 0 such that t_n belongs to I(k,m).
```

This is the exact missing assertion in interval language. Naming it or proving
its equivalence to the conjecture does not resolve the research problem.
Alternatively, prove that the orbit visits every nonempty open interval inside
`[0,1]`; the existing closure argument then applies. Density here is relative
to `[0,1]`, not density in the entire real line.

Use interval interiors when transferring approximate values to actual visits.
They provide an error margin and avoid ambiguity at cell boundaries. The empty
word (`k = 0`) is immediate. No limiting frequencies or bound on the first
occurrence is required.

**Deliverable:** a short, proved reduction from an explicit interval-hitting
hypothesis to the existing conjecture, keeping that hypothesis visible until
it has an independent proof.

## 3. Establish the BBP identity in the permitted Lean stack

**Status: implemented and audited, 2026-11-25.** `hasSum_bbpCoeff` proves the
unconditional BBP identity in `BBP/Series.lean`, exported through the root and
guarded in `Test.lean`. The specification below records the route now completed;
see [the handoff](b1-handoff.md) for validation, review, and local commit status.
No disjunctivity or visitation claim follows from this analytic identity alone.

Define the rational coefficient

```text
A(j) = 4/(8j+1) - 2/(8j+4) - 1/(8j+5) - 1/(8j+6).
```

Prove convergence and the identity

```text
pi = sum over j >= 0 of A(j) / 16^j.
```

Use a `HasSum` theorem so convergence is part of the statement. A classical
proof integrates a geometric series and evaluates the resulting rational
integral. Formalization must justify exchanging the sum and integral, verify
the denominator conditions, and identify the value with Mathlib's `Real.pi`.
See the [original BBP paper, Theorem 1](https://www.davidhbailey.com/dhbpapers/digits.pdf).

The [B1 source and proof review](b1-source-proof-review.md) inspects the original
paper and existing BBP proof development identified by
the [repository's later literature review](codex-reports/2026-11-24-lean-literature-review.md#certified-hexadecimal-digits-of-pi-metasecdevmath-proofs).
Both reviews distinguish source inspection from external rebuilds and axiom
audits, which were not performed. The BBP assessment verifies the coefficients,
analytic conditions, and pinned-library signatures. Use the scaled kernel on
`[0,1]`, retain the `HasSum` produced by dominated convergence, and write the
local proof independently. Do not import, vendor, or translate the external
Apache-2.0 code under the current attribution policy. The report records the
license distinction and the exact remaining local proof obligations.

**Deliverable:** a checked BBP series theorem using the existing version pins.
This is substantial, established mathematics to formalize, not a proof of
disjunctivity.

## 4. Connect BBP arithmetic to the actual hexadecimal orbit

Split the scaled series into a finite sum and its remainder:

```text
S_n = sum over 0 <= j <= n of 16^(n-j) * A(j)
R_n = sum over r >= 1 of A(n+r) / 16^r

16^n*pi = S_n + R_n.
```

The finite sums admit a simple recurrence. Define

```text
y_0     = 0
y_(n+1) = fract(16*y_n + A(n)).
```

Prove by induction that `y_(n+1) = fract(S_n)`, hence
`t_n = fract(y_(n+1) + R_n)`. This indexing matters: `y_(n+1)` approximates
the orbit at position `n`.

Next prove an explicit bound on `R_n` tending to zero. For example, triangle
inequalities and a geometric sum give the following candidate bound to
formalize:

```text
|A(j)| <= 8/(8j+1)
|R_n|  <= 8 / (15*(8n+9))  -->  0.
```

For computation, each finite-sum fraction can replace `16^(n-j)` by its
remainder modulo the relevant denominator `8j+d`, for `d = 1,4,5,6`, without
changing the final fractional part. This is the modular reduction used in
[Bailey's BBP algorithm exposition, Section 3](https://www.davidhbailey.com/dhbpapers/bbp-alg.pdf).
Prove the identity for the combined signed sum; the four components cannot be
treated as independent random quantities.

Finally prove a transfer lemma: if `y_(n+1)` visits every interior interval
arbitrarily late and `R_n` tends to zero, then `t_n` visits every such interval.
For a target `(a,b)`, choose a smaller interval inside it and take `n` large
enough that the tail is smaller than the margin. Then the perturbed value
remains inside `(a,b)`, with no wrap across 0 or 1.

Do not infer `|fract(u)-fract(v)| <= |u-v|`: that is false across an integer.
The margin argument suffices here; circle-valued distances are an alternative
if the later proof benefits from them.

**Deliverable:** checked series splitting, recurrence, tail bounds, and a
conditional transfer theorem. These expose the remaining arithmetic question
without assuming its answer.

<a id="next-bounded-task-conditional-interior-margin-transfer"></a>

### Completed bounded task: conditional interior-margin transfer

**Status: checked and audited, 2026-11-25.** B4 and P3 in
[the blueprint](proof-blueprint.md#remaining-bbp-route) are implemented as
`hitsOpenIntervals_fract_add_of_tendsto_zero` and
`hitsHexadecimalIntervals_of_hitsOpenIntervals` in `OrbitCriteria.lean`,
exported through the existing root import. The specification below is retained
for review; its earlier next-task anchor preserves the session-prompt link.

For general sequences `u r : ℕ → ℝ`, assume:

1. `Filter.Tendsto r Filter.atTop (nhds 0)`.
2. For every `a b : ℝ` with `0 ≤ a < b ≤ 1` and every `N : ℕ`, there exists
   `n ≥ N` with `u n ∈ Set.Ioo a b`.

No global range assumption on `u` is needed: the selected late visit supplies
the bounds used in the proof. The later BBP instance `u n = y_(n+1)` does lie
in `[0,1)`, but that fact is not a premise of this general transfer.

Prove that for every `a b : ℝ` with `0 ≤ a < b ≤ 1`, there exists `n : ℕ`
such that

```text
Int.fract (u n + r n) ∈ Set.Ioo a b.
```

Choose a smaller interval strictly inside `(a,b)`, use convergence to bound
`|r n|` by its margin for all sufficiently large `n`, and then use a late
visit to that smaller interval. The perturbed value lies in `(a,b) ⊆ (0,1)`,
so taking its fractional part does not change it. Check targets with `a = 0`
or `b = 1`, either sign of `r n`, and all convergence/visitation quantifiers.

Complete the task with the independent elementary conversion P3. For a sequence
`t : ℕ → ℝ`, assume

```text
∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ n : ℕ, t n ∈ Set.Ioo a b.
```

Prove

```text
∀ k m : ℕ, m < 16 ^ k → ∃ n : ℕ,
  t n ∈ Set.Ico ((m : ℝ) / (16 : ℝ) ^ k) (((m : ℝ) + 1) / (16 : ℝ) ^ k).
```

Apply open-interval visitation to the cell's interior, including `k = 0`.
This supplies the shape of the premise used by the existing Step 2 criterion;
applying it to π still requires the later orbit identity and independent
visitation proof. Keep the single-visit conclusion and these two modular lemmas;
late-output strengthening and an additional composition theorem are deferred
until needed.

**Endpoint met:** both general lemmas are in `OrbitCriteria.lean`, with complete
exported-type checks and guarded axiom audits in `Test.lean`. `lake build`,
`lake env lean Test.lean`, and `git diff --check` passed. The two observed axiom
lists are exactly `propext`, `Classical.choice`, and `Quot.sound`. The universal
proofs cover both endpoint targets, errors of either sign, and zero/first/last
cells; no extra helper theorem or example was needed. The late-visitation
hypothesis remains unproved for the particular BBP recurrence. This milestone
stops before BBP definitions, series, recurrences, tails, and Step 5.

<a id="next-bounded-task-b1-source-and-proof-review"></a>

### B1 source and proof review record

The authorized documentation-only assessment is in
[the B1 review](b1-source-proof-review.md): original paper and external revision,
license/attribution decision, a complete classical argument, pinned-Mathlib API
premises, and a minimal implementation slice. Its final section records the
required Gemini Carbon High review and limitations. No BBP declaration or code
adaptation was added, and no external build or axiom audit is claimed.
At that source-review baseline B1 remained **known / unformalized**. See the
[research log](research-log.md) for validation and the final handoff record.

<a id="next-bounded-task-b1a-coefficient-and-one-term-integral"></a>

### Completed bounded task: B1a coefficient and one-term integral

**Checked and audited, 2026-11-25.** The separately authorized
[B1a slice](b1-source-proof-review.md#smallest-implementation-slice-proposed-for-authorization)
adds only `bbpCoeff : ℕ → ℝ` and the unconditional `integral_bbpTerm (j : ℕ)`
in [Series.lean](../PiDisjunctivity/BBP/Series.lean), exported through the root.
The theorem identifies the integral of
`(x^8/16)^j * (4 - 2*x^3 - x^4 - x^5)` on `[0,1]` with
`bbpCoeff j / (16 : ℝ)^j` for every natural `j`, including zero.

The independent proof expands four monomials, supplies their interval
integrability by continuity, applies integral linearity and `integral_pow`,
and normalizes natural casts and real algebra. No public helper, separate
summand definition, coefficient bound, or convergence premise was added.
The coefficient body is exposed for root-import checks. `Test.lean` preserves
all nineteen earlier audits and guards the new theorem's actual axiom list:
`propext`, `Classical.choice`, `Quot.sound`. It checks the coefficient expression
and `bbpCoeff 0 = 47/15` as well as the exact universal theorem type.

`lake build`, `lake env lean Test.lean`, and `git diff --check` pass. Review and
commit/necessity evidence are recorded in [the B1a handoff](b1a-handoff.md) and
[research log](research-log.md). At the B1a endpoint, B1 as a whole was still
**known / unformalized**: no infinite interchange, integral evaluation, or π
series theorem had been proved. This milestone stops before those tasks and B2/B3/V.

<a id="next-bounded-task-b1b-pointwise-series-and-domination"></a>

### Completed bounded task: B1b pointwise series and domination

**Checked and audited, 2026-11-25.** On `x ∈ Set.Icc (0 : ℝ) 1`, write
`q(x) = x^8/16`, `P(x) = 4 - 2*x^3 - x^4 - x^5`, and
`K(x) = P(x)/(1-q(x))` as mathematical abbreviations. The independent proofs in
[Series.lean](../PiDisjunctivity/BBP/Series.lean) establish exactly:

```text
hasSum_bbpTerm: ∀ x ∈ Set.Icc (0 : ℝ) 1,
  HasSum (fun j : ℕ => q(x)^j * P(x)) (K(x))
norm_bbpTerm_le: ∀ j : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
  ‖q(x)^j * P(x)‖ ≤ 8*(1/16)^j
```

The proofs bound `0 ≤ q(x) ≤ 1/16`, explicitly obtain `0 < 1-q(x)`,
apply Mathlib's geometric `HasSum` and multiplication, and combine power
monotonicity with the polynomial absolute bound. All helper facts are local;
no new definitions or public helper API are introduced. The existing root
import exports both results. `Test.lean` preserves all twenty earlier audits
and adds the complete types, actual guarded axiom lists, both endpoints,
and `j = 0`. Validation and review evidence are in [the handoff](b1b-handoff.md).
This milestone stops before interchange and integral evaluation.

<a id="next-bounded-task-b1c-sumintegral-interchange"></a>

### Completed bounded task: B1c sum/integral interchange

**Checked and audited, 2026-11-25.** `hasSum_bbpCoeff_integral` proves exactly

```text
HasSum (fun j : ℕ => bbpCoeff j / (16 : ℝ)^j)
  (∫ x in (0 : ℝ)..1, (4 - 2*x^3 - x^4 - x^5) / (1 - x^8/16))
```

B1a and B1b supply the term integral, pointwise series, and domination. The
proof uses pinned Mathlib's `intervalIntegral.hasSum_integral_of_dominated_convergence`:
polynomial continuity supplies strong measurability for volume restricted to
`Set.uIoc 0 1`; the explicit inclusion in `Set.Icc 0 1` supplies the bounds and
pointwise sums. The geometric majorant `8*(1/16)^j` is summable, and its sum is
constant in `x`, hence interval integrable. All five premises are discharged
locally, then `integral_bbpTerm` rewrites the summands while retaining `HasSum`.
No extra analytic hypotheses or public helper API are introduced. The root
import and complete type/axiom audit cover the new declaration. See the
[handoff](b1c-handoff.md) for validation, required review, and commit status.

At the B1c endpoint the integral was unevaluated, and no antiderivative/FTC,
full B1, B2/B3, or V work had been begun. The direct `HasSum` route and B1-before-B3 order remain appropriate.

<a id="next-bounded-task-b1d-rational-kernel-decomposition"></a>

### Completed bounded task: B1d and full B1 completion

**Checked and audited, 2026-11-25.** After B1c, the user authorized completing
B1 in one combined cycle. `bbpKernel_eq_partialFractions` establishes T4 from
[the assessed argument](b1-source-proof-review.md#3-evaluate-the-rational-integral):
for `x ∈ Set.Icc (0 : ℝ) 1`,

```text
(4 - 2*x^3 - x^4 - x^5)/(1-x^8/16)
  = (-4*x)/(2-x^2) - 4*(x-2)/(x^2-2*x+2).
```

Denominator conditions are discharged locally from `x^2 ≤ 1`, `x^8 ≤ 1`,
and `(x-1)^2 ≥ 0`. `hasDerivAt_bbpPrimitive` proves, on the entire closed interval,
that `2*log(2-x^2) - 2*log(x^2-2*x+2) + 4*arctan(x-1)` has derivative equal
to the original kernel. Positive log arguments supply the chain-rule premises.
The kernel is continuous on `[0,1]`, hence interval integrable. FTC and exact
log/arctangent endpoint values give `integral_bbpKernel`, the unconditional
integral equality with `Real.pi`. `hasSum_bbpCoeff` rewrites the existing B1c
bridge with that equality, completing B1 and M2 without changing B1c.

All four results have complete root-import type/axiom guards; the prior 23
checks and boundary regressions remain intact. No primitive/kernel definition,
unused factorization lemma, general analytic API, or new import was introduced.
See [the handoff](b1-handoff.md) for the validation and required review evidence.
At that B1 endpoint, B2/B3, V, Hπ, T, and π disjunctivity remained open;
B4/P3 kept every hypothesis.

<a id="next-bounded-task-b2a-finite-prefix-and-tail-split"></a>

<a id="next-bounded-task-b2-complete-orbit-bridge"></a>

### B2 complete orbit bridge

**Complete, checked, reviewed, committed, and pushed, 2026-11-25.**
The user invoked the
[complete B2 prompt](session-prompts.md#current-prompt-b2-complete-orbit-bridge),
superseding its pre-merge branch instructions: PR #5 is verified merged, and
`feature/attempt-07-b2-orbit` starts from updated `main` at `c3b3bd1`.
Existing branches and unrelated work are preserved. This execution sequence
was recorded before implementation. All steps below form one authorized milestone, ending before
B3 or visitation work; push completed commits regularly and open no PR.

1. **B2a: finite-prefix/tail split.** Use the full B1 `HasSum` to establish,
   for every `n : ℕ`, the convergent scaled tail identity below and identify
   the tail `R_n` with its convergent sum, giving `16^n*pi = S_n + R_n`.
2. **Recurrence and range.** Define `y_0 = 0`,
   `y_(n+1) = fract(16*y_n + A(n))`; prove `0 ≤ y_n < 1` and
   `y_(n+1) = fract(S_n)` using the finite-sum recurrence.
3. **Exact orbit bridge.** Prove
   `fract((16 : ℝ)^n * Real.pi) = fract(y_(n+1) + R_n)` unconditionally.
4. **Acceptance and finalization.** Probe definitions/equations and full theorem
   interfaces through the root before dependent layers; preserve prior audits,
   add actual axiom guards and theorem-instantiating boundary checks. Validate
   Lean, offline process/docs checks, preservation, and staged scope. Obtain
   Carbon High review at useful internal checkpoints and of the complete owned
   milestone diff before its commit. Commit and push reviewed work, inspect
   proof necessity after committing, and record a durable B2 handoff. Review
   and validate substantive follow-up fixes; do not make an empty commit.

The B2a contract is unchanged:

```text
HasSum (fun r : ℕ => bbpCoeff (n+r+1) / (16 : ℝ)^(r+1))
  ((16 : ℝ)^n * Real.pi -
    ∑ j ∈ Finset.range (n+1), (16 : ℝ)^(n-j) * bbpCoeff j)
```

Check the inclusive prefix `0..n`, tail starting at `n+1`, natural-exponent
subtraction only under `j ≤ n`, and `n = 0`. Keep convergence in the result;
no tail estimate or visitation hypothesis is a premise. Check the recurrence
initialization, the coefficient `A(n+1)` in `S_(n+1) = 16*S_n + A(n+1)`,
and the orbit/recurrence index offset. Export/audit, validate, review, commit,
perform the necessity review, and hand off all of B2 together. Stop before
B3 tail bounds/decay, optional modular computation support, or V. B2 alone
does not complete M3/Step 4. Use a focused `BBP/Orbit.lean` module with exposed
`bbpPartialSum`, `bbpTail`, and independently recursive `bbpRecurrence`.
Retain both the exact B2a `HasSum` and a `HasSum` identifying the defined tail;
the total `tsum` definition alone is not convergence evidence. Keep finite-sum
helpers local unless a proof or audit consumer requires them. Multiplication
by integer 16 preserves fractional parts modulo integers; do not use linearity
or a global Lipschitz assertion for `Int.fract`.

**Checked endpoint:** [Orbit.lean](../PiDisjunctivity/BBP/Orbit.lean) exports
`hasSum_bbpTail_sub`, `hasSum_bbpTail`,
`pow_mul_pi_eq_bbpPartialSum_add_bbpTail`, `bbpRecurrence_mem_Ico`,
`bbpRecurrence_succ_eq_fract_bbpPartialSum`, and
`fract_pow_mul_pi_eq_bbpRecurrence_add_bbpTail`. Private prefix zero/successor
lemmas support recurrence induction. The integer witness
`-16 * ⌊bbpPartialSum n⌋` explicitly justifies the fractional-part step.
Root equations, full types, actual axiom guards, and zero/first-index checks
are in `Test.lean`. The [handoff](b2-handoff.md) records validation and acceptance;
[review evidence](agy-reports/b2-review.md) includes the reviewed/pushed B2a
checkpoint and the completed full-milestone review. Post-commit necessity
inspection found no justified substantive simplification; final receipt details
are in the handoff. B2 does not discharge B3 or V.

<a id="next-bounded-task-b3-tail-control"></a>

### B3 tail control

**Complete, checked, reviewed, committed, pushed and inspected for necessity, 2026-11-25.** Starting from `ae4a0e3` on
`feature/attempt-08-b3`, preserve unrelated Obsidian, notes and papers.
The invoked B3 prompt authorized this sequence, recorded before implementation:

1. Verify the coefficient estimate using positive denominators and the triangle
   inequality; probe its full root-import interface before tail composition.
2. Reuse `hasSum_bbpTail`, bound each term by the coefficient bound at `n+1`
   times `16^(-(r+1))`, and evaluate the summable geometric majorant as `1/15`.
   Check this substantial estimate block at an intermediate Carbon review.
3. Prove decay by squeezing with the explicit bound; probe the B4 input with
   its arbitrarily-late-visitation premise retained. Extend exact type, actual
   axiom, and theorem-instantiating zero/first-index audits.
4. Complete kernel, offline process/docs, preservation and staged checks; review
   the entire owned diff with Carbon High, resolve findings, write the handoff
   and retrospective, commit, inspect proof necessity, and push/verify the branch.

Acceptance requires all three unconditional results below, no new trust or
analytic premises, and the complete review/validation/publication evidence.
The coefficient denominators are positive for all natural indices; replacing
all four by `8*j+1` gives numerator `4+2+1+1=8`. For the tail,
`n+r+1 ≥ n+1` and `∑ r≥0, 16^(-(r+1)) = 1/15`, giving the stated constant.
The pre-implementation same-session criticism found no missing mathematical
premise. Lean subsequently checked denominator order, casts, summability and
the limit; the criticism was not independent certification.

The checked Step 4 bounds and decay are
`|bbpCoeff j| ≤ 8/(8*(j : ℝ)+1)` and
`|bbpTail n| ≤ 8/(15*(8*(n : ℝ)+9))`, and
`Filter.Tendsto bbpTail Filter.atTop (nhds 0)`. The root-exported
`abs_bbpCoeff_le`, `abs_bbpTail_le`, and `tendsto_bbpTail` in
[Tail.lean](../PiDisjunctivity/BBP/Tail.lean) have no analytic or visitation
hypothesis. Local geometric `HasSum` and norm comparison reuse B2 convergence;
a reciprocal bound and squeeze prove decay. `Test.lean` guards complete types,
actual axioms, zero/first indices and a B4 interface audit at recurrence index
`n+1` with its late-visit premise explicit. The [handoff](b3-handoff.md) and
[review report](agy-reports/b3-review.md) own acceptance evidence. Stop before
modular computation, visitation research or final conjecture assembly.

## 5. Prove the missing universal visitation theorem

**M4 remains open.** See the exact contract below and the
[research log](research-log.md) for subsequent investigations. The
[argument assessment](m4-visitation-obstruction.md) records exact
countermodels and source/recovery gaps. The
[handoff](m4-handoff.md) owns validation and review evidence.

**Root-versus-frame contract clarity (no artificial BBP lock-in):** The
formulation ([Conjectures.lean](../PiDisjunctivity/Conjectures.lean)) and root
interval reductions ([OrbitEquivalence.lean](../PiDisjunctivity/OrbitEquivalence.lean),
[OrbitCriteria.lean](../PiDisjunctivity/OrbitCriteria.lean),
[AffineOrbit.lean](../PiDisjunctivity/AffineOrbit.lean)) are independent of BBP.
For the BBP-frame track, M4 targets universal late open-interval visitation `V`
of `bbpRecurrence (n + 1)`. Because `B2–B4` establish an exact bidirectional
bridge between `V` and arbitrarily late open-interval visits of
`Int.fract ((16 : ℝ) ^ n * Real.pi)` (and `AffineOrbit.lean` extends this
equivalence to `(r : ℝ) * Real.pi + (s : ℝ)` for any fixed `r s : ℚ` with
`r ≠ 0`, chosen outside the interval and threshold quantifiers), **an
unconditional proof starting from a non-BBP representation of `π` that proves
arbitrarily late open-interval visits of `Int.fract ((16 : ℝ) ^ n * Real.pi)`
(or of `(r : ℝ) * Real.pi + (s : ℝ)` for fixed `r s : ℚ`, `r ≠ 0`, thereby
discharging `V` and `H(Real.pi)`) is fully in scope for M4**, while keeping
final `PiHexadecimalDisjunctivity` root assembly/export separate in M5.
Follow the [basis-point audit, `K = 2` Core + Scout portfolio, `Gate 0`–`Gate 3` cost funnel, and symmetric route-stopping rules](meta-proof-plan.md#basis-point-audits-and-bounded-multi-basis-exploration)
so neither BBP nor any alternative basis receives sunk-cost immunity.

### Current M4 priorities

Gemini Carbon owns the route decision. At a missing connection, use the
[assignment protocol](proof-workflow.md#carbon-and-astra-assignments) when
another perspective could change the test. For the initialized comparison,
Carbon can derive what the actual prefix supplies while Astra works backward
from the permitted-shift hit and margin to a sufficient condition. Compare
the two statements at the same anchor and scale. Test their proposed join on
the avoiding comparison before investing in amplification. Reverse roles on
a later question where useful. A surviving candidate still needs proof and
a fresh [independent review](#independent-changed-file-reviews).

Use the [operating summary](meta-proof-plan.md#operating-summary) and the invoked
session's starting question. For the [current prompt](proof-attempt-session-prompt.md),
the first comparison concerns placement of the initialized prefix at permitted
shifts. Revisit these priorities at [strategy review](meta-proof-plan.md#strategy-review).
Earlier dated sequences and proposed next tests below describe their own snapshots.

| Route | Available evidence and missing step | Decision and trigger |
| --- | --- | --- |
| Sharp universal irrational central-interval threshold $\delta < \tau_{\mathrm{TM}}$, minimal subshift $\Omega_{\mathrm{TM}}$, one-sided thresholds & supercritical `271 / 4352` depth-one BBP criteria (**Core `Rung 2` benchmark + depth-one supercritical gateway — Cycles 10–11 kernel-checked in `ThueMorseThreshold.lean` & `ThueMorseSubshift.lean`; Cycle 12 `M_3` $\mathbb{Z}[1/3]$ valuation-preserving obstruction; Cycle 13 $M_{\mathrm{CM}}$ shifted-Jacobi vs. moving-prime polynomial-denominator Hausdorff dichotomy & `[m-1/m]` Padé scale barrier; Cycle 14 8-channel period-preserving interpolation vs. canonical Type II finite evaluations & unconditional quasipolynomial carry-complexity bound; explicitly distinct from `V`**) | **[MultiShiftNonCollapse.lean](../PiDisjunctivity/BBP/MultiShiftNonCollapse.lean), [ThueMorseThreshold.lean](../PiDisjunctivity/BBP/ThueMorseThreshold.lean) & [ThueMorseSubshift.lean](../PiDisjunctivity/BBP/ThueMorseSubshift.lean) ([m4-thuemorse-threshold.md](m4-thuemorse-threshold.md), [m4-thuemorse-subshift.md](m4-thuemorse-subshift.md), [m4-non-bbp-candidate-bases.md §§8.2, 9.1 & 10.1](m4-non-bbp-candidate-bases.md#10-research-cycle-14-8-channel-hermite-pade-interpolation-quasipolynomial-carry-complexity-bound-s1-d-rigorous-exponent-and-dyadic-window-gate-2-obstruction-2026-12-26-utc)):** Cycle 10 kernel-checks (`1,785` LOC, `4` `@[expose]` defs + `17` public theorems, `0` `WeylDifferencing` or `Stoneham` imports) that **every** irrational $\beta \notin \mathbb{Q}$ visits `Ioo δ (1 - δ)` cofinally under $\operatorname{fract}(16^n \beta)$ for **all $\delta < \tau_{\mathrm{TM}} = 15 \sum_{j \ge 0} t_j 16^{-(j+1)} \approx 0.0622701682$** (`irrational_cofinal_fract_mem_Ioo_thueMorse`, $1/17 < 255/4096 < 16/257 < \tau_{\mathrm{TM}} < 271/4352 < 1/16$, $6227016815 / 10^{11} < \tau_{\mathrm{TM}} < 6227016825 / 10^{11}$; Allouche–Cosnard 1983 & Komornik–Loreti 1998), transferring unconditionally to `Real.pi`, `bbpRecurrence (n + 1)`, and every $M_u \neq 0$ `bbpMultiShiftPrefix`, sharp at $\tau_{\mathrm{TM}} \notin \mathbb{Q}$, plus $(\operatorname{Irrational}(x) \land A(x)) \implies \forall k \ge 1,\; \exists S_k,\; \forall j,\; \lVert(16^\ell + 1) 16^{S_k + j 2^k} x\rVert_{\mathbb{R}/\mathbb{Z}} \le 16^{-\ell}$ ($\ell = 2^{k-1}$) and its BBP contrapositive (`cycle10_probe_v4.py`, `eb4587b8...`). **Cycle 11** (`ThueMorseSubshift.lean`, `2,657` LOC, `3` `@[expose]` defs + `18` public theorems, `0` `WeylDifferencing` or `Stoneham` imports) kernel-checks: (1) $\Omega_{\mathrm{TM}}$ shift/complement closure, injective irrational valuation `tmHexVal`, and critical avoidance across all $w \in \Omega_{\mathrm{TM}}$; (2) under $\operatorname{Irrational}(x) \land A(x)$, aligned `{0, F}` opposite-half pair alternation, run length $\le 2$ (eliminating irrational boundary orbits spending $\ge 3$ consecutive late steps on one side $(0, \tau_{\mathrm{TM}}]$ or $[1 - \tau_{\mathrm{TM}}, 1)$, whereas the fractional orbit of `PiDisjunctivity.dipoleLimit K b` visits $[1/5, 4/15] \subset (\tau_{\mathrm{TM}}, 1 - \tau_{\mathrm{TM}})$ at every index $n$ via `dipoleLimit_fract_mem_Icc`), exact $L / L$ occupancy, and **necessary** $\Omega_{\mathrm{TM}}$ $\omega$-limit consequences (eventual $< 1/16$ factor membership in `thueMorseBit`—yielding linear recurrent word complexity $p_{\mathrm{rec}}(N; x) < 8N$ via two consecutive $\mu^k$-tiles, `I4`—and cofinal clustering at every `tmHexVal w` for $w \in \Omega_{\mathrm{TM}}$; converse false via $\prod_{k \ge 1} \mu^k(0111)$), vs. `lacunaryHexZeroFConst` avoiding `Ioo (1/16) (15/16)` while visiting `Ioo τ_TM (1 - τ_TM)` cofinally; (3) sharp one-sided asymmetric visits to `Ioo a (1 - τ_TM)` ($a < \tau_{\mathrm{TM}}$, transferring unconditionally to `bbpRecurrence (n + 1)` via $0 \le R_n$) and `Ioo τ_TM b` ($b > 1 - \tau_{\mathrm{TM}}$); and (4) the **supercritical `271 / 4352` depth-one circle-norm dichotomy and parity lock** (`I6`: for every irrational $x$ and every $\tau' < 271/4352 = H(011(01)^\infty)$, eventual avoidance of `Ioo τ' (1 - τ')` excludes $\lVert 17 \cdot 16^s x\rVert_{\mathbb{R}/\mathbb{Z}}$ from $[15/256, 1/16] \cup [271/4096, 1/2]$ for all sufficiently late $s$ via public theorem `irrational_avoid_supercritical_seventeen_norm_dichotomy`, and locks all late $\ge 15/256$ doublet-band hits to a single parity via private lemma `irrational_avoid_supercritical_locked_parity`)—so either zero-$\varepsilon$ exceedance `D_s = ratCircleNorm(17*S_s^(A) + A(s + 1)) ≥ 15/256` cofinally in each parity (`bbp_supercritical_mem_Ioo_of_two_parity_ge_15_div_256`) or **parity-free** cofinal hits of $D_s$ in `[15/256, 1/16]` or `≥ 271/4096` (`bbp_supercritical_mem_Ioo_of_parity_free_gap_or_upper_wall`) pushes **both** `Real.pi` and `bbpRecurrence (n + 1)` across **every** $\delta < 271/4352$ (`cycle11_probe_v2.py`, `4bb552c0...`, certifies `222/247` finite upper-wall hits on $13 \le s \le 259$, leaving cofinality $\forall N_0, \exists s \ge N_0$ open). **Cycle 12 Level `2.5` Audit** (`cycle12_audit_probe_v3.py`, SHA-256 `0d8e5d3d...`, [§8.2](m4-non-bbp-candidate-bases.md#82-coordinate-i--ii-15--cancellingdipole-replica-astras-z13-prime-valuation-preserving-smooth-bbp-perturbation-m_3-and-all-order-hausdorff-collapse)) shows $\operatorname{Odd}(\operatorname{den}(A(n)))$ for all $n \ge 0$, exhibits both the $K = 1$ `15 × CancellingDipole` replica and Astra `01a2b213`'s smooth $\mathbb{Z}[1/3]$ perturbation $M_3$ matching $M_3(0) = 47/15$, finite-$K$ monotonicity, odd polynomial denominators, and exact $v_p(\operatorname{den})_{M_3} = v_p(\operatorname{den})_A$ for all $p \neq 3$ ($\liminf s^{-1}\log\operatorname{den}(17 S_s^{(M_3)} + M_3(s+1)) \ge 2$), and proves finite-prime-support polynomial perturbations $M(n) - A(n) \in \mathbb{Z}[S^{-1}]$ ($\operatorname{den} \le C'(n+1)^D$, $D \in \mathbb{N}$) collapse under all-order complete monotonicity with $\lim_{n \to \infty} M(n) = 0$ to $M(n) = A(n)$ for all $n \ge 1$. **Cycle 13 Core** (paper theorems + finite checks in `cycle13_probe_v5.py`, SHA-256 `3afcac6a...`, [§9.1](m4-non-bbp-candidate-bases.md#91-core-80-gate-0gate-1-all-order-hausdorff-denominator-degree-dichotomy-and-coordinate-i-linear-elimination-scale-barriers-at-z--1--16), `0` new Lean declarations) resolves the denominator-degree dichotomy and linear-elimination barriers: (1) in the *unrestricted (no polynomial denominator bound) regime* (`Q2`), $M_{\mathrm{CM}}(n)$ achieves all-order strict Hausdorff complete monotonicity, $M_{\mathrm{CM}}(0) = 47/15$, $15/(64 n^2) + O(n^{-3})$ decay, strictly odd denominators, and irrational critical-avoiding sum $X = (\lfloor 16^8 \pi \rfloor + \tau_{\mathrm{TM}})/16^8 \notin \mathbb{Q}$; (2) *with* **polynomially bounded denominators $\operatorname{den}(M(n)) \le C(n+1)^D$** (no finite-prime-support assumption), Astra `01a2b272`'s paper theorem proves **every** rational signed Hausdorff moment sequence agrees for all $n \ge 1$ with a single $U(n)/V(n) \in \mathbb{Q}(n)$ ($\deg V \le D$); and (3) on $A(n) \in \mathbb{Q}(n)$ at $z = 1/16$, the scaled errors of both backward-difference shadows ($Q_{N, \lfloor N/2 \rfloor}\lvert 16^N \pi - R_{N, \lfloor N/2 \rfloor}^{(A)}\rvert \to \infty$) and diagonal `[m - 1 / m]` Padé forms ($H_m 16^m \lvert Q_m(1/16)\pi - R_m(1/16)\rvert \to \infty$, `D11`) diverge exponentially. **Cycle 14 Core** (paper theorems + finite checks in `cycle14_probe_v5.py`, SHA-256 `bacb9895...`, [§10.1](m4-non-bbp-candidate-bases.md#101-core-80-gate-0gate-2-8-channel-bbp-pure-pi-subspace-canonical-hermite-pade-finite-evaluations-vs-unrestricted-8-channel-interpolation-and-quasipolynomial-carry-complexity-bound), `0` new Lean declarations) establishes: (1) over the $7$ radix-$16$ periods of $(16 - x^8)^{-1}$, the $6$ non-$\pi$ rows have exact $\mathbb{Q}$-rank `6`, leaving a formal 2D pure-$\pi$ subspace modulo $16 - x^8$ spanned by $K_A(x)$ and $K_B(x)$ ($2 K_A + 2 K_B = \frac{16 - x^8}{x^2 - 2x + 2}$); while finite evaluations of canonical off-diagonal `[L / m]` Padé (`9/9`), 2-channel Type I on $(F_A, F_B)$ (`m = 1..6`), and closed-form 4-channel Type II Simultaneous Padé $Q_d(z)$ (`d = 1..7`, paper $\log H_{4d} = O(d)$ via $H_{4d} \mid D_d / \operatorname{odd}(d!)^4 < 2^{29 d}$ `D4`, self-contained polynomial Descartes interior root bound $(15/16)^{4d} < Q_d(1/16) < 1$ via $t = x^8$ on $\operatorname{span}\{t^{h + r/8 - 1} : 0 \le h < d, r \in \{1,4,5,6\}\}$ `D3`/`I8`, `38` verified eligible `(d, p)` degree–prime pairs covering `18` distinct primes through $d = 7$ `D14`/`D19`) all yield growing finite reduced forms $\lvert Q_{\mathrm{red}}\pi - P_{\mathrm{red}}\rvert > 1$ (`D11`), Astra `01a2b2d7` §1.2's period-preserving ansatz $P(x) = a E(x) + (1 - x^8/16) T(x)$ embeds **any** rational approximation $u/q$ to $\pi/4$ into order-$9m - 1$ 8-channel Type I relations with exact post-evaluation reduced recovery (`2/2` checks on $355/113$), refuting any universal ansatz-free post-evaluation multi-channel Padé barrier; and (2) for rational $X \in \mathbb{Q}$, the all-$k$ carry system $\mathcal{K}(X)$ holds **iff $X \in \mathbb{Z}[1/2]$** (whereas rational eventual critical avoiders are eventually periodic `{0, F}` expansions whose **periodic tail**—after any finite initial prefix, including dyadic $X \in \mathbb{Z}[1/2]$—is a cyclic shift of $\mu^s(0)^\infty$, `D15`, self-contained periodic equivalence `I1`/`Q1`, `510` period-`1..8` templates checked `D10`; $M_{\mathrm{dyad}}$ with exact Hausdorff measure $\frac{187}{153}\delta_0 + \frac{1}{64}t^{-7/8}(1-t)(16-t)\,dt$ `D2` sums to $3 \in \mathbb{Z}$ without $M(0) = 47/15$, while $2$-adic continuity on $1 + 2^j \to 1$ gives $X_R \in \mathbb{Z}_{(2)}$ unconditionally and, **together with $0 < M(n) \le M(0) = 47/15$** `D5`, excludes **all** odd-denominator rational telescoping series $M(n) = F(n) - F(n+1)/16$), and for **every** irrational $X \notin \mathbb{Q}$ satisfying the 16-digit carry system $\mathcal{K}(X)$ (with **no** `{0, F}` digit restriction or compatibility assumption across $(S_k)_{k \ge 1}$), subblock 3-residue carry propagation (`144` $\tau_{\mathrm{TM}}$ checks + `2,304` exhaustive $\ell = 2$ checks across $U + V \in \{0, 254, 255, 256, 510\}$ `I2`/`D13`) and dyadic-shell decomposition ($c_0 + \sum_{k=1}^m d_k \le 2m + 1$ with $c_0 \in \{0, 1\}$, `1,098` phase-vector checks `D9`/`I7`) prove **$p_{\mathrm{rec}}(2^K; X) \le 2^K \cdot 16^{K + 1} \cdot 3^{K(K + 1)}$** ($p_{\mathrm{rec}}(N; X) \le \exp((\log 3 + o(1))(\log_2 N)^2)$), so recurrent growth exceeding this proved quasipolynomial bound ($\limsup_{N \to \infty} \frac{\log p_{\mathrm{rec}}(N; \pi)}{(\log_2 N)^2} > \log 3$, `I5`) refutes $\mathcal{K}(\pi)$ directly. | **Cycle 14 Core decision — advance to scheduled Cycle 15 Strategy Review & Level `2.5` Basis-Point Audit (`0` unscreened Lean spend; `R_same = 2` preserved on BBP direct-`V` phase selection):** retire unrestricted ansatz-free multi-channel Type I post-evaluation barrier claims and odd-denominator rational telescoping carry candidates satisfying $0 < M(n) \le M(0) = 47/15$ (`D5`); at the **Cycle 15 Strategy Review & third five-coordinate Level `2.5` Basis-Point Audit** (refreshing the Plain-English Frame Card and writing `docs/retrospectives/retrospective-2026-12-26-m4-cycle15.md`), reconcile the already available linear $p_{\mathrm{rec}}(N; \pi) \le 4 \cdot 2^{\lceil\log_2 N\rceil} < 8N$ recurrent-complexity bound under actual critical avoidance (`irrational_critical_avoidance_omega_limit_tmSubshift`, `I4`—distinguishing the single-length recurrent-factor criterion $\exists N \ge 1,\; p_{\mathrm{rec}}(N; \pi) > 4 \cdot 2^{\lceil\log_2 N\rceil}$ from the stronger asymptotic superlinear criterion, `I14`) with the broader 16-digit $\mathcal{K}(X)$ quasipolynomial bound, noting that finite prefixes cannot certify recurrence (`Q3`, `I14`), and require an explicit $\pi$-specific recurrent-complexity lower-bound mechanism before investing in Lean encoder formalization. |
| Fixed-hole $O_I(1)$ Fourier exceptional lists & projective $5$-adic arithmetic lifts (**BBP Priority 1 — Cycle 6 conditional consumer retained; further local-invariant relaxations frozen at `R_same = 2` after Cycle 9 Basis-Point Audit**) | **[ExceptionalDirectionLift.lean](../PiDisjunctivity/BBP/ExceptionalDirectionLift.lean) ([m4-exceptional-direction-lifts.md](m4-exceptional-direction-lifts.md)):** kernel-checks (with zero `WeylDifferencing` modules in its `14`-module transitive project closure) modulo-`5^(2r)` character orthogonality `∑_(c < 5^(2r)) norm(A_h(c))^2 ≤ 5^(2r)/L + 5*gcd(abs(h), 5^(2r-1))` (`r, L ≥ 1`, `h ≠ 0`, `∀ Y : ℝ`), fixed-hole Fejér bound `card(E_r(a, b)) ≤ 4*(m - 1)^2*(5^(2r)/L + 5*(m - 1))` (`m > 2/(b - a)^2`) and explicit `(r, Y)`-uniform constant `4*(m - 1)^2*(43 + 5*(m - 1))` (`r ≥ 2`, `L_r = ((5^(2r) - 1)/8)/5`), denominator-cutoff `5`-integrality `¬ 5 ∣ den(5^(2r)*T_r)` (`S_(N_r) - T_r = -2/(8*N_r + 4) - 1/(8*N_r + 5) - 1/(8*N_r + 6)`, giving paper valuation `v_5(S_(N_r) - T_r) = -1` for all `r ≥ 1` via `8*N_r + 6 = 5*(5^(2r-1) + 1)`), projective step divisibility `5^(2r + 1) ∣ num(5^(2(r+1))*T_(r+1) - 5^(2r)*T_r)`, compatible primary direction tower `bbpPrimaryDir (r + 1) % 5^(2r) = bbpPrimaryDir r` (`a_0 = 0, a_1 = 9`, `a_r % 5 = 4` for `r ≥ 1`, `¬ 5 ∣ den(T_r - a_r/5^(2r))` for all `r`), conditional `V` sufficiency `bbpRecurrence_hitsOpenIntervals_late_of_cofinal_nonExceptional` (under the stated cofinal non-membership hypothesis; translation `Y'_r = R_(N_r, k_r) - d_r/5^(2r)` shows list bounds + compatibility alone cannot exclude eventual membership), and `ℚ` Pochhammer closed form `bbpAccelShadowRat_succ_sub_eq_pochhammer`. Exact checker `checker_v3.py` confirms `v_5(S_(N_r) - T_r) = -1` at `r = 1, 2, 3`, numerical BBP directions `a_1..a_4 = [9, 409, 14159, 342284]`, and at `r = 3` (`q_3 = 15625, L_3 = 390`) `0 / 15625` exceptions for `A` across `(1/4, 1/2)`, `(3/4, 7/8)`, and all `16` raw and margin-shrunk hex intervals, whereas on **tested avoided intervals** (`4 C` and `A_*` on `(1/4, 1/2)` & `(3/4, 7/8)`; `F` on `(3/4, 7/8)`, while `F` visits `(1/4, 1/2)` with `E_3 = {4120} ∌ 10370`) the controls retain `O(1)` lists containing `a_3` and projecting mod `625` onto `{a_2}`. | Retain `bbpRecurrence_hitsOpenIntervals_late_of_cofinal_nonExceptional` as the active BBP conditional consumer, but **freeze further BBP local-invariant / projected-shadow formalization at `R_same = 2`** after Cycle 8's global block-steering obstruction and Cycle 9's Basis-Point Audit (a third unchanged phase-selection attempt without a new quantitative fixed-degree $A(m) \in \mathbb{Q}(m)$ numerator/Archimedean phase mechanism triggers `R_same = 3` demotion). Keep narrow `J_s` searches and `1/5^k` grid-size amplification ([AcceleratedFiveAdicShadow.lean](../PiDisjunctivity/BBP/AcceleratedFiveAdicShadow.lean)) suspended. |
| Joint `25`-decimation & logarithmic prime-ideal support (**Priority 2 — piloted & suspended in Cycle 7**) | **[TwoOrderHeightRigidity.lean](../PiDisjunctivity/BBP/TwoOrderHeightRigidity.lean) ([m4-two-order-height-rigidity.md](m4-two-order-height-rigidity.md) §1):** kernel-checks (with zero `WeylDifferencing` modules in its `15`-module transitive project closure) the two-kernel real-calculus split `∫_0^y 16*nullBBPKernel z dz = 4*log((2 - y^2)/(y^2 - 2*y + 2))` (`integral_sixteen_mul_nullBBPKernel_Icc`, vanishing at `y = 1`) and `∫_0^y K_A(z) dz = (1/2)*∫_0^y 16*nullBBPKernel z dz + 4*arctan(y/(2 - y))` (`integral_bbpKernel_eq_half_nullBBPKernel_add_arctan`), exact anchor composition `N_r = 5^(2s)*N_(r-s) + N_s` (`bbpAnchor5_comp`), and actual-BBP (`A`) finite-cutoff upper bounds `abs(T_(r,s) - (16^(N_r)/5^(2s))*∫_0^(16^(-N_s)) K_A) ≤ (8/5^(2r))*16^(-3*N_s)` (`abs_bbpDecimatedCutoff_sub_integral_le`, exponential in `N_s` and super-exponential in `s`) and `abs((T_r - T_(r,s)) - (16^(N_r)*π - (16^(N_r)/5^(2s))*∫_0^(16^(-N_s)) K_A)) ≤ (68/15)/5^(2r) + (8/5^(2r))*16^(-3*N_s)` (`abs_bbpComplementaryCutoff_sub_pi_sub_integral_le`) for all `1 ≤ s ≤ r` (with paper lower bound `2.79/5^(2r) < E_comp(r,s) < 4.54/5^(2r)` from `-(S_(N_r) - T_r) ≥ 4/(5^(2r) + 5)`; `checker_v5.py` verifies `W_2 = W_3 = W_5 = W_6 = 0` in `ℚ(i, √2)`, `< 10^(-60)` `s = 1` brackets on both `A` and `4 C`, and two-endpoint tightness ratios in `(1/20, 1/3)` across `1 ≤ s ≤ r ≤ 3`). On paper, recombining inherited + complementary cancels the logarithmic null direction identically back to `π` while retaining a `Θ(5^(-2r))` complementary boundary shift that scales as `16^(L_r)/5^(2r) → ∞` across `L_r`, and `R~_B = 4 C + 3^(-B)*(A - 4 C)` retains `W_1 - W_7 = -32*3^(-B)*i ≠ 0` (also a `(101, i - 10)`-unit) and the same period span while missing `(1/4, 1/2)` at `r = 3, B = 200000`. | **Suspended in Cycle 7 per investment gate:** suspend the 5-model logarithmic valuation matrix and transcendence Lean formalization (an informal Matveev linear-form feasibility comparison on `n ≥ 3` logarithms in `ℚ(i)` at height `≍ 16^(N_r)` also falls short of window scale `L_r`, independently of the proved cancellation and `Θ(5^(-2r))` boundary grounds). Reopen only upon an independent estimate on the complementary real phase or its correlation with the inherited term. |
| Height-sensitive local-invariant countermodels, two-order `5`-adic rigidity, cross-anchor block-steering obstruction & backup collision bridge (**Priority 3 — Cycle 7 two-order rigidity & Cycle 8 Outcomes `(b)`/`(c)` kernel-checked, kernel-checked & independently reviewed; suspended under investment gate**) | **[TwoOrderHeightRigidity.lean](../PiDisjunctivity/BBP/TwoOrderHeightRigidity.lean) ([m4-two-order-height-rigidity.md](m4-two-order-height-rigidity.md) §§2–3) & [CrossAnchorObstruction.lean](../PiDisjunctivity/BBP/CrossAnchorObstruction.lean) ([m4-cross-anchor-obstruction.md](m4-cross-anchor-obstruction.md)):** Cycle 7 kernel-checks two-order `(34, 35)*5^(2r - 4)` window bounds (`bbpTwoOrder_window_bounds`), exact `(4 C, A - 4 C)` determinant valuation `v_5(Δ_r) = 1` (`not_five_dvd_twoOrderDet_div_five`), conditional bounded-height uniqueness `u = 1 ∧ w = 1` under `2*H < 5^(s - 1)` for `5`-integral `(u, w)` matching actual BBP on both normalized order-`(k_-, k_+)` measurements mod `5^s` (`twoOrder_eq_bbp_of_height_lt`, sharp at `(1, -12/13)` for `s = 3, H = 13`), all-order `mod 5^(2r + 1)` growing-height twist collapse on `4 C + 3^(-4*5^(2r - 1))*(A - 4 C)` (`growingTwist_shadowMeas_congruence`, `growingTwist_window_not_mem_Ioo_quarter_threeQuarters`), and `N ≥ 1` step-`0` sign separation (`nullBBPAccelShadowRat_step_zero_neg`), alongside paper/checker `I1` (`abs(X_k - J) < 5/3^(3*N_r)`) and single-anchor difference-preserving translation `X_k = R_(N_r, k)^(A) + 5*t_r/U_(N_r)` (`abs(X_(k_r) - J_r) ≤ 1/(2*U_(N_r))`, `I5`/`D12`). **Cycle 8** closes the initial-prefix + cross-anchor shift-coupling test (`I8`) with zero `WeylDifferencing` modules in its `16`-module transitive project closure: **(Outcome `(c)`)** literal anchor-prefix pinning `X_0 = S_(N_r)^(A)` with Pochhammer step agreement through `k_r - 1` telescopes immediately to `X_(k_r) = R_(N_r, k_r)^(A)`; Pascal's identity gives `R_S(N + 1, k) - 16*R_S(N, k) = 15*(R_S(N + 1, k + 1) - R_S(N + 1, k))` for all `S, N, k` (`seqAccelShadowRat_succ_sub_sixteen_mul`); agreeing on all `N` steps `0 ≤ k < N` is `↔` `S_n - S_n^(A) = 16^n*(S_0 - S_0^(A))` for `n ≤ N` (`seqAccelShadowRat_steps_eq_iff_hom_shift`), so global initial pinning `S_0 = 47/15` + all `N` steps forces `S_n = S_n^(A)` (`seqPrefix_eq_bbp_of_all_steps_and_init`); and for fixed-degree `P(m)/Q(m)` (`Q(m) ≠ 0`) even cofinal step-`0` agreement forces `P(m)/Q(m) = A(m)` (`ratFunc_eq_bbpCoeffRat_of_cofinal_step_zero`)—all collapsing back to actual BBP without bounding `dist(16^i * R_(N_r, k_r)^(A), ℤ)`; **(Outcome `(b)` on the coherent single-series relaxation `S'_0 = S_0^(A) = 47/15`, `S'_(n+1) = 16*S'_n + M(n + 1)`, `X_0 = S'_(N_r)` with `S'_(N_r) - S_(N_r)^(A) ≥ 5*16^(N_r - L_r) > 0`)** `no5(den(R_(N, k)^(A))) ∣ 3^k * U_N` (`bbpAccelShadowRat_oddCofactor_dvd_commonLcm`), `B_L = lcm_(L ≤ m ≤ 2*L) no5(8m + 5) ∣ U_N` (`2*L ≤ N`, `bbpBlockFiveFiveLcm_dvd_commonLcm`), and a PNT-free partial-fraction argument proves `16^L < 2*B_L` (`∀ L`) and `max(145, 8*L)*16^L < B_L` (`∀ L ≥ 15`, `bbpBlockFiveFiveLcm_gt_window_scale`), enabling **one single global computable positive rational series** `globalCrossAnchorCoeff` (with convergent sum `globalCrossAnchorReal`, `hasSum_globalCrossAnchorCoeff`) satisfying `M(0) = A(0) = 47/15`, `0 < M(m) < 14`, `N ≥ 1` step-`0` positivity, and `M(L_r) ≥ A(L_r) + 5` (`∀ r ≥ 2`), exact BBP Pochhammer steps across `0 ≤ k < N_r - 2*L_r` (`globalCrossAnchor_pochhammer_steps_eq`, covering every `2*k ≤ N_r + 1` admissible for the shadow estimate), all-order `mod 5^(2r + 1)` measurement-difference congruences + identical `bbpPrimaryDir r` (`globalCrossAnchor_shadowMeas_congruence_and_primaryDir`), exact `5^(2r + k)*D'` denominator with `D' ∣ 3^k * U_(N_r)` (`globalCrossAnchor_den_decomposition5`), Fourier coherence `norm(A_h - 1) ≤ 7*abs(h)/(4350*L_r)` (`globalCrossAnchor_windowExpSum_sub_one_le`), and simultaneous `(1/16, 15/16)` avoidance across `0 ≤ i < L_r` at **every** `r ≥ 2` for both `R'_(N_r, k_r)` (`ratHexNearCollisionCount = L_r*(L_r - 1)/2`, `bbpPrimaryDir r` exceptional for `(1/4, 3/4)`, `globalCrossAnchor_shadow_window_avoidance_and_collisions`) and `globalCrossAnchorReal` (`globalCrossAnchorReal_window_not_mem_Ioo`; verified jointly across `r = 2, 3` with exact `Nat.xgcdAux` correspondence in `/tmp/pi-m4-cycle8-crossanchor-20261226/checker_v3.py`). [CollisionVisitationBridge.lean](../PiDisjunctivity/BBP/CollisionVisitationBridge.lean) (`bbpRecurrence_hitsOpenIntervals_late_of_subquadratic_collisions`) retains the cofinal near-linear collision hypothesis (`∀ ε > 0, ∀ r_0, ∃ r ≥ r_0, E_r ≤ L_r^(1 + ε)`) as backup. | **Suspended in Cycle 8 per investment gate (`R_same = 2` relative to Cycle 6):** the coherent single-series `0 ≤ k < N_r - 2*L_r` Pochhammer + `5`-adic + `3^k * U_(N_r)` relaxation admits a single global multi-anchor avoiding rational series (`Outcome (b)`), while literal `X_0 = S_(N_r)^(A)` pinning, all-order step retention, or fixed-degree `ℚ(m)` collapses tautologically to `R_(N_r, k_r)^(A)` / `A(m)` without bounding `dist(16^i * R_(N_r, k_r)^(A), ℤ)` (`Outcome (c)`). Reopen Priority 3 only upon a quantitative numerator/Archimedean phase mechanism exploiting global fixed-degree `A(m) ∈ ℚ(m)` across `L_r` in the presence of `log U_(N_r) = 6*N_r + o(N_r)` and `D_(N_r, k_r)^(A) ∣ 3^(k_r) * U_(N_r)`; suspension confirmed at the **Cycle 9 Strategy Review & Level 2.5 Basis-Point Audit** ([retrospective](retrospectives/retrospective-2026-12-26-m4-cycle9.md), independently accepted across 4 `gpt-6.3-astra` passes). |
| Orthogonal non-BBP basis scouts (**`K = 2` `#2` Scout slot — ~20% protected allocation retained through Cycle 15; standalone `(S1)`, two-denominator `(S2) + (S1-D)`, and tested `(S3)` exclusions parked at `Gate 1`; Cycle 13 terminating $d_{C_{256}}(Q)$ solver & Cycle 14 `(S1-D)` guaranteed $0 < \sigma < \sigma_* \approx 0.068047$ / finite $\sigma_n < 1/8$ samples + dyadic-window prescribed-divisor obstruction show `Gate 2` needs sequence-specific denominator information beyond prescribed odd divisors**) | Root formulation ([Conjectures.lean](../PiDisjunctivity/Conjectures.lean), [OrbitCriteria.lean](../PiDisjunctivity/OrbitCriteria.lean), [AffineOrbit.lean](../PiDisjunctivity/AffineOrbit.lean)) is BBP-agnostic. **Cycle 9 `(S1)` `Gate 0`–`Gate 1` probe** (`s1_gate1_probe_v5.py`, SHA-256 `8e873207...`, [§5](m4-non-bbp-candidate-bases.md#5-research-cycle-9-level-25-basis-point-audit-executed-s1-gate-1-probe-and-narrowed-s2--s3-queue-2026-12-26-utc)) parked standalone `(S1)` dispersion before `Gate 2`. **Cycle 10 `(S2) + (S1-D)` `Gate 1` single-return probe** (`cycle10_probe_v4.py`, SHA-256 `eb4587b8...`, [§6](m4-non-bbp-candidate-bases.md#6-research-cycle-10-s2--s1-d-single-return-gate-1-refutation-and-cycle-11-s3-subshift-scout-queue-2026-12-26-utc)) parked two-denominator `(S2) + (S1-D)` on `0 / 1,480` modular `gcd` solvability ($p \in \{3, 5\}$, $1 \le n \le 23$). **Cycle 11 `(S3)` `Gate 0`–`Gate 1` subshift-closure & minimal-offset $S_k^{\min}$ screen** ([§7](m4-non-bbp-candidate-bases.md#7-research-cycle-11-s3-thuemorse-subshift-closure-canonical-minimal-offset-decomposition-and-gate-1-parking-2026-12-26-utc), `cycle11_probe_v2.py`, SHA-256 `4bb552c0...`) proved $2^{\aleph_0}$ non-$2$-automatic, non-$\mathcal{M}_2$ transcendental critical avoiders exist both in $\Omega_{\mathrm{TM}}$ ($S_k^{\min} < 2^k$, $\mu(H(u)) \le 6 < 7.10321$, `I6`) and in run-bounded regime *(iii)* ($\sup_k (S_k^{\min} - 2^k) = \infty$, avoiding `000`/`111`, $\mu(H(u_*(m))) \le 5 < 7.10321$, `I9`), parking tested standalone and joint `(S3)` exclusions at `Gate 1`. **Cycle 12 Level `2.5` Audit** (`cycle12_audit_probe_v3.py`, SHA-256 `0d8e5d3d...`, [§8.1 & §8.3](m4-non-bbp-candidate-bases.md#8-research-cycle-12-level-25-basis-point-audit-denominator-preserving-bbp-steering-obstructions-and-c_256-restricted-digit-scout-contract-2026-12-26-utc)) determined $u(\ker_{\mathbb{Z}}(q)) = (G / g)\mathbb{Z}$ and $L_e(c) \ge \lVert M \theta\rVert_{\mathbb{R}/\mathbb{Z}}$ for every $q \cdot c = M$ on `(S2) + (S1)` and proved on paper that eventual avoidance of `Ioo τ' (1 - τ')` ($\tau' < 271/4352$) forces $d_{C_{256}}(Q_n) \le \max(4 \cdot 16^{M_1}, 128)\,\lvert e_n\rvert$ on $C_{256}$ ($\dim_H = 1/8$, Farey exceptional-denominator count $O(T^{(9 - 7\sigma)/8}) = o(T)$ for $1/7 < \sigma \le 1$). **Cycle 13 `#2` Scout** (paper proofs + finite checks in `cycle13_probe_v5.py` Part B, SHA-256 `3afcac6a...`, [§9.2](m4-non-bbp-candidate-bases.md#92-2-scout-20-gate-0gate-1-terminating-exact-d_c_256q-solver-empirical-separation-smoothness-obstruction-and-adversarial-lcm-cofactors)) built and validated `solve_d_c256(Q)` (`501 / 501` brute-force agreement on odd $1 \le Q \le 1001$, `151 / 151` independent depth-`3` hull oracle agreement on odd $1 \le Q \le 301$, unique zeros `{17, 257}`, Fermat zero `65537`), observing finite lower-ratio separation on `CF (π/4)` (`87` bits) and `(S1-D)` (`21` bits at row `12`, `19` bits at row `14`) against $\max(2^{4 M_1 + 2}, 128)$ ceilings across all 5 avoiding controls, while proving fixed-$S$-smooth exact-zero finiteness (leaving power-law fixed-$S$-smooth lower bounds $\gg_S Q^{-\kappa}$ open) and the unrestricted-cofactor `lcm` construction $Q = H_m L$. **Cycle 14 `#2` Scout** (paper proofs + finite checks in `cycle14_probe_v5.py` Part B, SHA-256 `bacb9895...`, [§10.2](m4-non-bbp-candidate-bases.md#102-2-scout-20-gate-1--gate-2-s1-d-guaranteed-exponent-range-0--sigma--sigma_-controlled-2-adic-subsequence-finite-sigma_n--18-samples-and-dyadic-window-prescribed-divisor-gate-2-obstruction), `0` new Lean declarations) proves: (1) for `(S1-D)` ($f(x) = (x - 1)(x^2 - 2x + 2)$ on $[1, 1 + i]$), saddle growth $a = \lim n^{-1}\log\lvert A_n\rvert = \log\frac{r^2(r^2+1)^2}{(r-1)^3} \approx 4.55634$ ($3r^3 - 6r^2 - r - 2 = 0$), Vieta critical-value product $-\frac{512}{729}$ + 2-segment contour concavity & acute-angle corner-saddle expansion ($0 \to w \to i$, $D = \frac{\sqrt{\pi}}{(1+w)\lambda} \neq 0$, $\mathbb{F}_7$-irreducibility Galois $\beta \notin \mathbb{R}$, $b = \frac{1}{2}(a + \log\frac{729}{512}) \approx 2.45485$, `D6`/`D12`), unconditional $2$-integrality $\operatorname{Odd}(\operatorname{den}(B_n))$ (`65/65` checked), and forced $2^{\lfloor n/2 \rfloor}\Omega_n \mid \gcd(\lvert L_n A_n\rvert, \lvert L_n B_n\rvert)$ ($\omega = 2\log 2 - \frac{3}{2}\log 3 + \frac{\pi}{2\sqrt{3}} \approx 0.64528$, `297` Frobenius prime-gap checks, $c = 3 - \omega - \frac{1}{2}\log 2 \approx 2.00815$) yield **unconditionally for all $n$** that $Q_n^{\sigma}\lvert e_n\rvert \to 0$ for all $0 < \sigma < \sigma_* := \frac{b - c}{a + c} \approx 0.068047$ (`D1`, e.g. $\sigma = 1/15$); combining $v_2(q_n) = O(\log n)$ on **both** members of $\{2^j, 2^j + 1\}$ (`7` controlled $v_2(A_n)$ checks + `6` reduced-denominator $v_2(q_n)$ checks on `16, 17, 32, 33, 64, 65`, `I10`) with consecutive-pair corner-saddle selection of at least one favorable member $n_j \in \{2^j, 2^j + 1\}$ proves exponential odd-denominator growth $Q_{n_j} \ge \exp((\frac{b - c}{2} + o(1)) n_j) \to \infty$ and reduces $\sigma_{n_j}$ to extra odd-gcd gain $\delta_{n_j}$ (`D7`), while pure-integer checks invalidate extrapolating Cycle 13's $n \le 14$ finite exponent above $1/7$ or $1/8$ (`D11`: $\sigma_n > 1/7$ at $n \in \{10, 14, 20\}$ + transient bump at $n = 32$, vs. $\sigma_n < 1/7$ at $n \in \{25, 30, 33, 50, 64, 65\}$ and $\sigma_n < 1/8$ at $n \in \{50, 64, 65\}$, keeping asymptotic $\delta_n = o(1)$ and permanent $\sigma_n < 1/8$ open on paper, `Q2`); and (2) `exact_min_prim_carry(Q, k)` (`28/28` independent primitive-scan checks + independently scanned $Q = 1001, k = 4$ exact minimum `447406503` & capped `"ENCLOSED"` test `I3`/`I9`, `13/14` `(S1-D)` rows `1..14` with unique failing row `[(2, 1815, 2, 368)]` `D10`) paired with Astra `01a2b2d7` §4.2's single-digit flip $x_h = \frac{1}{17} + \frac{225}{256^h} \in C_{256}$ proves that for **every** $0 < \kappa < 1$, $T \ge 2^{17}$, and odd prescribed divisor $M \le c_\kappa T^{1 - \kappa}$ (`97`-bit witnesses verified for $M = \operatorname{odd}(\operatorname{lcm}(1..19)) = 14,549,535$ across $\kappa \in \{1/5, 3/20, 1/8\}$), an odd multiple $Q = M \tilde{L} \in [T, 2T]$ and coprime $P$ achieve $\lvert Q W - 256^k P\rvert < \frac{18}{17} Q < 2 Q$, refuting divisor-only `Gate 2` carry bounds in $[T, 2T]$ (`D8`). | **Cycle 14 Scout decision — advance to scheduled Cycle 15 Strategy Review & Level `2.5` Basis-Point Audit (`0` Scout Lean spend):** retire divisor-only `Gate 2` carry-exclusion criteria knowing only $M_n \mid Q_n$ ($M_n \le c_\kappa T_n^{1 - \kappa}$) and $Q_n \in [T_n, 2 T_n]$ (`D8`) as well as extrapolations of `(S1-D)`'s $n \le 14$ finite exponent above $1/7$ (`D11`, retaining asymptotic $\delta_n = o(1)$ on $\{2^j, 2^j + 1\}$ as open `Q2`); evaluate at the **Cycle 15 Strategy Review & Level `2.5` Basis-Point Audit** whether any explicit higher-$\sigma$ period-integral family supplies sequence-specific reduced-denominator/cofactor structure capable of establishing **on the same $Q_n \to \infty$ subsequence** both $\lvert e_n\rvert \ll Q_n^{-\sigma}$ ($\sigma > \kappa$) and primitive depth-$k$ carry exclusion (`I6`), or whether the `~20%` `#2` Scout slot should pivot to an orthogonal basis coordinate. |
| Forcing alone | [An altered real seed avoids an interval](../PiDisjunctivity/BBP/AlteredSeedCountermodel.lean). | Retire the all-seeds claim. Test a new mechanism only with a relevant distinguishing hypothesis. |
| Rational entry | [Late visits from a fixed rational entry](../PiDisjunctivity/BBP/RationalEntry.lean) are equivalent to V. | Keep the interface. Invest further when a proposed construction gives independent information about such an entry. |
| Stoneham and simplified BBP models | [Standalone normality results](m4-toys-a1-b1-b2.md) hit the [double-squeeze wall](m4-line1-two-tier-t-wall.md); [OneSidedBBPDisjunctivity.lean](../PiDisjunctivity/OneSidedBBPDisjunctivity.lean) removes **both** `WeylDifferencing` and `IsNormalInBase` on positive irrational `dipole17BBPConst` and [diagnoses](m4-one-sided-disjunctivity.md#3-explicit-transfer-test-realpi-vs-gate-1-4-cn-and-gate-2-fn) `0` joint `(hcell, hblock)` witnesses in `1 ≤ t < 240` at `N = 36` alongside analytic `4 C` / `F` anti-phase-locking. | Keep two-sided `Stoneham/` normality extensions frozen on the π track, keep generic Baker/Ridout exponent tweaks suspended, and keep unguided joint `(hcell, hblock)` searches and forcing-blind `B_{N,t} mod 1` bounds suspended. |

A toy result, a numerical distinction or an equivalent condition leaves V open.
Use [path finding](meta-proof-plan.md#5-finding-a-path-through-intermediate-objects)
to investigate a missing step or join partial routes within the authorized scope.

<a id="m4-research-sequence--2026-11-26"></a>

### Initial M4 research sequence — 2026-11-26 snapshot

The current prompt was invoked at `b7c3bca` on
`feature/attempt-09-b4`; the initial attempt used `feature/m4-universal-visitation`.
The exact acceptance contract is

```text
∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
  ∀ N : ℕ, ∃ n ≥ N, bbpRecurrence (n + 1) ∈ Set.Ioo a b
```

Keep the fixed initialization, every real interval (including endpoints 0 and
1), every natural threshold, and the recurrence/orbit offset. The initial
attempt selected the following finite sequence. Its numerical quotas describe
that attempt, not the continuing authorization or the acceptance contract:

1. **Source and dichotomy audit:** at most two primary source assessments and
   two targeted discovery passes. Extract the precise weak-dichotomy premise,
   its indexing, and the first missing implication for the actual BBP forcing.
   Success means an applicable unconditional mechanism, or a documented gap;
   a conditional theorem does not discharge V.
2. **Permanent-avoidance test:** at most three explicit candidate implications
   using expansion, coefficient structure, or rational approximation. Challenge
   each with an exact nondense model or a quantified estimate. Search the pinned
   library before proposing new supporting theory. Retain only candidates that
   identify genuinely new BBP-specific input.
3. **Bounded recovery:** if the central gap persists, test at most two materially
   different representations/connections (symbolic avoidance, arithmetic, or
   TRIZ separation of scales), with a falsifiable claim and evidence sought.
   Continue only when a result identifies a justified new test; do not silently
   extend the bounds or substitute peripheral formalization for the missing step.
4. **Criticism and acceptance:** submit the strongest candidate/obstruction and
   intended interfaces to Carbon with both guides. Formalize a surviving argument
   only with all premises justified; export and audit unconditional V, instantiate
   boundaries and the B2/B3/B4 consumer, and complete all mandated checks/reviews.
   If bounded recovery leaves no justified next step, record M4 incomplete with
   exact remaining obligations, reviewed evidence, retrospective and handoff.

The invoked scope includes local commits and post-commit necessity inspection;
it excludes M5 export/assembly, push, PR, dependency/tool/permission changes,
and unrelated files. The initial attempt treated a reviewed obstruction as a
stopping outcome, not acceptance of M4. The persistence correction below
supersedes that stopping decision. The existing B4 interface audit still assumes V.

**Cycle outcome:** the source audit, three avoidance candidates and two recovery
candidates reached the same missing BBP-specific implication. Positive rational
forcing with the BBP leading asymptotic can avoid intervals; generic irrationality,
complexity and approximation arguments do not repair the gap. Modular residue
coverage remains a reformulation without a new estimate. These tested generic
routes were suspended; no justified new estimate emerged within this cycle.
The source finite-limit argument and its translation are not new exported Lean
theorems.

### M4 continuation after the persistence correction — 2026-11-26

The user reaffirmed sustained M4 research and requested durable instructions
against premature stopping. Follow the
[persistence protocol](meta-proof-plan.md#persistence-and-stopping-conditions)
and current prompt. The initial quotas are exhausted experiments, not an
exhausted milestone. Keep their valid negative results and generate materially
different questions within the same exact V contract. Discovering a BBP-specific
estimate is authorized work; it need not be available before continuing.

Before each new cycle, record in the research log its question, unused structure
or unresolved bridge, evidence sought and finite reassessment point; revise this
plan when the route or contract changes. Test candidates against
the recorded countermodels; criticize the central argument before downstream
formalization. If none survives, change the discovery question and continue.
Only the exact unconditional theorem, root export, guarded audits, B2/B3/B4
integration and mandated checks/reviews accept M4. An obstruction review or
partial-result commit is an internal checkpoint. Actual interruptions preserve
the next inquiry and leave V/M4 incomplete; M5 remains outside this scope.

The later [positive-transform assessment](m4-catalan-transforms.md) proves
usable exact enclosures but bounds their common-prefix window uniformly even
when cancellation order grows. Further acceleration alone is suspended as a
way to transfer a complete rational-period occurrence guarantee. The
[rational-forcing assessment](m4-rational-forcing.md) also separates every
finite tail jet from visitation and retains the loss of irrationality in
those models. None of these diagnostics discharges the fixed V contract.
The [Pade residual](m4-pade-residues.md) and
[signed-evaluation assessment](m4-signed-evaluation.md) provide an actual modular
gain, exact signed formula and primitive denominator/height tradeoff, but no
compatible selection theorem or visit. The same residue prescription cannot
be repaired solely by retaining the sign and interval hull of its tail.
The [backward 2-adic interpolation](m4-two-adic-reflection.md) proves a zero
reflected anchor and exact residue permutations for the actual prefixes.
An [analytic avoiding model](m4-two-adic-models.md) retains these, irrationality,
exponential prefix heights and even all algebraic BBP tail terms, but provably
has no eventual rational forcing representation or polynomial coefficient height.
The exact local/global character comparison identifies an uncontrolled joint
odd/dyadic weight. The actual negative branch retains the rational forcing and
fresh primes while real characters concentrate, so a transfer must use forward
evolution essentially. The [joint forward test](m4-forward-polynomials.md)
retains historical denominator primes in nonlinear expressions, but the natural
finite carry equations eliminate the initial state exactly; the floor-selection
inequalities remain essential. The [prime-compression argument](m4-prime-compression.md)
uses the actual four poles to prove log den(S_n)=6n+o(n), including evaluated
cancellation. Its primitive Pade corollary excludes interval-plus-modulus
certificates in the stated degree and height range, even after gcd reduction.
The [shared-tail calculation](m4-shared-residuals.md) retains that dependence:
two primitive residuals have a large common factor, while three conditioned
actual vectors of height exp(2L+o(L)) can have primitive gcd one. This removes
the false lattice points introduced by a pair relaxation, but supplies no
uniform separation from the actual nonconvex tail set. A negative-branch
extension distinguishes the forward exponent 6 from the backward exponent
29/5 through an exact cancellation strip. These extensions and the preceding
forward results have completed independent review. Full Fourier cancellation
would prove more than V and is not assumed necessary. The research log owns
each finite bound, outcome and changed source of ideas. The bridge to positive
real visits remains unproved. The
[analytic sampling test](m4-generating-functions.md#analytic-sampling-finite-differences-and-the-complementary-phase)
identifies the exact growth bound lost by floor interpolation and the expanding
recurrence still obeyed by a removed-prime complement. Its extension and the
[entry construction](m4-generating-functions.md#finite-entry-data-still-allow-a-different-avoiding-block)
have completed independent review. The entry construction
preserves the actual initial floor and denominator, a complete prime component
and increasing dyadic precision through a finite avoiding block, while changing
global initialization. These data do not select the actual complementary phase.
Further estimates must use additional initialized-prefix dependence. The
[conjugate-state identity](m4-prime-compression.md#the-alternate-state-is-a-reflected-real-phase)
proves that the other compressed state has constant -pi and real phase -S_n
plus a positive vanishing null correction, so it supplies no independent phase.
The [Mellin/Poisson assessment](m4-transform-phases.md) gives an explicit
sufficient finite-frequency estimate, still unproved; reflection returns the
original floor threshold and Gaussian inversion retains sparse extraction.
These new paper extensions passed independent review after domain corrections.
The [variable rational correction](m4-null-gauges.md) can program finite blocks
while preserving pi and zero initialization, but uniform shadowing forces the
original phase approximation. Consecutive-state root counting strengthens its
combined denominator-content/seed cost to exponent 6 for sublinear degree.
The [Gauss completion extension](m4-transform-phases.md#absolute-gauss-completion-cannot-help-at-odd-squarefree-moduli)
rules out an absolute-norm gain for odd squarefree effective moduli, retaining
prime-power and adaptive-start exceptions. The
[antisymmetric-state test](m4-prime-compression.md#the-antisymmetric-sign-does-not-determine-the-real-crt-phase)
retains the exact initialized CRT product and shows why the prime eigen-sign
does not select its additive numerator phase. These extensions passed
independent review with no D/I/Q items.
The [prime-square lift](m4-prime-square-lift.md) now proves exact complete-block
closure modulo p^2: regular finite-log sums collapse to a Fermat quotient and
cancel the pole correction. General endpoints retain an incomplete prefix;
the precision cannot be upgraded unchanged to p^3. This new paper result
passed independent review and supplies no real visitation bound. Its new
[two-anchor extension](m4-prime-square-lift.md#two-anchor-reconstruction-from-many-prime-endpoints)
uses many endpoints to reconstruct the actual prefix from two rational anchors,
explicit forcing, a denominator cap and a natural height bound. It removes
the free-entry ambiguity, while the analogous null state shows that uniqueness
still needs an A-specific visitation estimate. This extension passed review.

The [language-auxiliary assessment](m4-language-auxiliaries.md) separates
path-independent cancellation from membership detection: sine products retain
their height costs, signed differences cancel without using avoidance, and
the positive resolvent detects membership but retains all its poles. The
source hypotheses and moving-argument costs are explicit; this assessment
passed review. The [exact CRT consumer](m4-crt-phase.md) now retains the forcing,
canonical carry and residual denominator. It gives a sufficient finite Fourier
estimate, but height selection already forces a large nonzero-frequency
correlation. Both separate and combined absolute completion lose necessary
selection information; the latter has an explicit short-window limitation.
Neither random residues nor uniqueness supplies the missing signed estimate.

The [unrestricted difference extension](m4-prime-square-lift.md#unrestricted-differences-and-multiplicative-indices)
removes the complete-block square restriction by cancelling pole differences
before reduction. It gives twisted p-adic towers and mixed-prime four-corner
relations with their full middle terms. Both new assessments passed independent
review with no D/I/Q items. The null state satisfies these relations too.
The [boundary comparison](m4-prime-defect-boundary.md) now proves the stronger
k-dependent precision at paper level, using a canonical analytic inverse,
Coleman continuation and an exact dilogarithm reflection identity. Its central
argument passed independent review; changed-file integration is a separate gate.
The [mixed-consumer test](m4-crt-phase.md#full-mixed-differences-retain-the-largest-denominator)
shows that adjacent period cancellation retains a large actual dyadic
denominator and loses initial-branch information. Its tested scalar lattice
and word-box relaxations do not force a contradiction.

The [positive-certificate investigation](m4-positive-certificates.md) supplies
finite determinant and circle-product visit certificates. Actual denominator
costs survive on square-root windows. Ordinary consecutive determinants have
an equilibrium mismatch; the circle product fixes that but adds an
anti-clustering demand not implied even by weak equidistribution and a scalar
height cap. No actual A numerator lower bound has been proved. Production
integration of those assessments passed independent review with no D/I/Q items.

The subsequent [precision consumers](m4-prime-defect-boundary.md#precision-consumers-retain-the-canonical-carry)
place the tested prime in actual canonical-gap denominators. Shared multipliers
escape a single-prime coefficient cost, but an explicit infinite initialized
subsequence defeats the proposed cross-prime divisibility transfer. Extra odd
congruences alone leave the dyadic carry image unchanged. Further such stencils
are suspended pending a new real consumer. The
[Bernoulli energy](m4-positive-certificates.md#a-bounded-energy-removes-the-close-pair-instability)
has a sharp finite avoidance gap and removes the close-pair instability.
Its sorted numerator still requires an actual lower bound; transfer and
complete-seed identities retain or average away the relevant carries.
The [short-sum source tests](m4-transform-phases.md#short-sum-source-tests-retain-their-size-and-phase-hypotheses)
identify exact nonconcentration, length, generator and forcing hypotheses
missing in the attempted applications. The
[isolated polygon branch](m4-language-auxiliaries.md#an-isolated-algebraic-approximation-still-has-a-height-cost)
has good real conditioning, but bare integral polynomial evaluation is still
too weak after the degree and digit amplification costs. Galois averaging
does not select that branch. These are paper assessments, not Lean results.

The [positive-filter test](m4-rational-forcing.md#positive-filters-and-uniformly-close-eight-pole-models)
now proves a sharp coefficient-norm limit for the stated integer-locking
argument. Nearby rational-period models preserve the whole positive moment
hierarchy but lose A's forward denominator rate. The
[null-state rate](m4-prime-compression.md#the-actual-null-state-has-denominator-exponent-eight)
is 8, compared with A's 6. A
[fixed-pole classification](m4-logarithmic-constraints.md#rational-periods-in-every-fixed-finite-eighth-grid-pole-family)
then proves that rational periods in every fixed finite simple negative
eighth-grid pole family have rate 0 or 8. This distinguishes rational periods
but does not exclude proper infinite orbit closures. Further such classification
is suspended without an actual-phase consequence. The
[height consumer](m4-positive-certificates.md#height-retains-a-local-selection-weight)
also retains a necessary local field weight; its exact elliptic Bernoulli
connection does not provide the missing numerator estimate.

The [full forced operator](m4-crt-phase.md#exact-hole-propagation-is-not-a-quantum-fourier-operator)
remains a partial permutation, even after transition phases are attached.
Its commuting entry projections do not meet a quantum Fourier uncertainty
hypothesis. A classical two-coordinate Cantor lift supplies no wavefunction
with both required supports. The direct correspondence is suspended.
The [word-carry polynomial test](m4-language-auxiliaries.md#uniform-carry-polynomials-retain-an-entire-avoiding-cantor-set)
retains actual forcing but admits a translated Cantor set in every relaxed
real entry domain, even with a fixed past-language state. A uniform logarithmic
integral rules out the proposed rational-lattice smallness for every degree
and window. Restricting to the actual denominator grid is outside that result
and still needs numerator selection at controlled cost.

The [rational-entry bridge](m4-generating-functions.md#rational-entries-preserve-universal-late-visitation)
identifies a valid broader consumer: full late visitation from any one fixed
rational entry under the exact future forcing, or from one fixed finite family,
is equivalent to V. Growing-grid averaging fails even when each target's seed
is fixed before its time threshold; the family itself cannot depend on the
target. The [entry-precision test](m4-prime-defect-boundary.md#rational-entries-change-raw-precision-but-may-preserve-every-orbit-value)
distinguishes raw initialization from the canonical orbit: finite precision
can be repaired by integer/dyadic gauges, but its height and matching threshold
must be retained together. The unknown threshold carries remain. The
[quantitative hole test](m4-generating-functions.md#quantitative-hole-transport-and-varying-entry-times)
improves the rational-offset count to ord_(q_N)(16), yet supplies neither a
common hole address nor a valid fixed-entry consumer from variable-N sampling.
Those scalar refinements are suspended without a new actual-phase estimate.

The [Gaussian moment calculation](m4-rational-forcing.md#gaussian-moment-models-match-an-exact-bbp-prefix)
gives rational-period models matching A through index 2m-1 and a controlled
longer comparison window. A hit inside the exact prefix would transfer to V,
but no independent early-window estimate was found; fixed models have finite
omega sets. The [analytic moment countertest](m4-rational-forcing.md#analytic-moment-perturbations-can-have-an-irrational-nondense-period)
preserves rational moments, any prescribed finite prefix, positive comparisons
and the leading tail constants while admitting an irrational nondense period.
It loses finite rational-function forcing and denominator control. Generic
positivity or quadrature refinements without a retained arithmetic distinction
are suspended.

The [height refinements](m4-rational-forcing.md#controlling-the-denominator-of-the-moment-models)
first give an upper exponent below 6+eta and then, using direct moment grids,
give exact eventual natural denominators L_A,n and exponent 6. A separate
[pointwise congruence construction](m4-prime-defect-boundary.md#moment-models-can-retain-the-pointwise-prime-defect-laws)
retains the displayed 2+v_p(k) laws for A/H/R, unchanged D, and rate 6 for both
companions, while admitting an irrational nondense period. It changes the
rational-function forcing and does not retain the normalized divided-difference
or full analytic families. These retained scalar and pointwise conditions
are insufficient generic substitutes for the actual visitation argument.

The [analytic-family cost test](m4-prime-defect-boundary.md#full-analytic-constraints-exceed-the-uniform-moment-grid-budget)
derives necessary Newton congruences of precision about k. Their simultaneous
modulus at primorial endpoints grows faster than the uniform moment-grid
budget. This defeats that counting guarantee, not all possible correlated
constructions, and supplies no real visit by itself.

The [one-prime classification](m4-logarithmic-constraints.md#one-p-adic-continuous-defect-selects-the-normalized-eight-pole-forcing)
shows that continuous initialized p=17 defect plus the BBP asymptotic
normalization selects A within the fixed unshifted eight-pole family. It
does not reconstruct a competing finite-pole vector from word avoidance;
that consumer remains missing. More same-family classification and Brumer
formalization are suspended without an actual real-position consequence.

The [rationality-criterion test](m4-generating-functions.md#a-rationality-criterion-needs-the-same-canonical-carry-series)
identifies the actual integer carry series as a possible contradiction target,
but the required avoidance-dependent p-adic continuation is missing. The
prime-dependent interpolants do not supply it; their exact generating-function
identity retains the fractional-state series. Generic missing-word series can
also fail that continuation hypothesis.

The [fixed-prime refinement](m4-prime-defect-boundary.md#fixed-prime-analytic-classes-still-admit-nondense-moment-models)
retains Taylor valuation classes for selected finite prime sets satisfying an
explicit cost bound, including {17} and {13,17}, while still admitting a
nondense irrational period. Exact coefficients and finite rational forcing
are not retained. The [global lattice test](m4-prime-defect-boundary.md#the-global-analytic-lattice-has-volume-but-no-proved-period-covering)
finds favorable averaged volume for all stronger Newton constraints, but a
triangular toy disproves the general inference to prescribed period covering
or a nonzero infinite model. Neither result supplies actual visits.

The [actual-dual test](m4-prime-defect-boundary.md#two-actual-lattice-duals-fail-even-after-period-alignment)
rules out the first Newton row and one adjacent-prefix stencil under the full
coefficient-box norm, even after optimizing their period multiplier. It does
not settle general combinations or the feasible subset. These two certificates
are suspended. The [canonical-borrow calculation](m4-generating-functions.md#canonical-borrow-transitions-are-sparse-but-whole-corrections-need-not-be)
gives sparse carry-16 transitions and an exact word transfer, but whole borrow
corrections need not be sparse. Its Hadamard word indicator has no proved
closure under the forcing's ordinary differential equation. No formalization
of these diagnostics is proposed without a visitation consumer.

The [growing-order test](m4-prime-defect-boundary.md#growing-binomial-stencils-cannot-overcome-the-clearing-cost)
now rules out every positive-order binomial stencil under the same box
certificate, after division by its actual integer content and optimization
of the period multiplier. A [separate content bound](m4-prime-defect-boundary.md#single-prefix-content-remains-subexponential-on-the-full-finite-lattice)
settles the primitive zero-order prefix certificate. These results leave
arbitrary Newton-row combinations and feasible-subset estimates open; they
do not establish or refute full-family moment models.

The [two-series calculation](m4-approximation-interfaces.md#two-arctangent-series-retain-an-integer-carry-obstruction)
derives initialized arctangent recurrences with scales 4 and 9, but conversion
to the common base depends on native integer carries. Marginal density or
omega sets omit that ordered information; even dense rationally independent
marginals can have a nondense sum. The actual coefficient formulas could
still matter, but no new invariant action or visit follows from this split.

The fresh-context pass found no positive consumer: finite-state moments repeat
the language/path gap, and a logarithm lift lacks coherence across canonical
floors. A targeted source test found that the inspected logarithmic determinant
requires exceptional rational approximations not supplied by word avoidance;
its preprint's headline claim is not adopted. The
[borrow calculation](m4-generating-functions.md#canonical-borrow-transitions-are-sparse-but-whole-corrections-need-not-be)
now tests even a badly approximable comparison phase: the same forcing with
changed initialization can have density-one corrections. Better irrationality
bounds alone do not repair this carry argument.

The rational-prefix inquiry supplied no new carry restriction. A sparse-block
source comparison identified a controlled integer-residue mechanism, but its
fixed-lattice coefficient identity cannot hold for A; no actual-value substitute
was obtained. The log records that failed bridge. A separate
[finite bounded covering certificate](m4-prime-defect-boundary.md#a-finite-bounded-covering-certificate)
now succeeds for the perturbation lattice at K=31,N=50,B=1/4096. A
[single rational functional](m4-prime-defect-boundary.md#a-single-rational-functional-suffices-for-future-covering-certificates)
gives a sufficient general consumer with a fixed positive target radius.
Neither supplies bases at arbitrarily large cutoffs or retains the exact A.

The [uniform-dual test](m4-prime-defect-boundary.md#exceptional-blocks-and-polynomial-witness-degree)
supplies exponential witness-height control and an obstruction to sublinear
polynomial degree. An [adaptive-window calculation](m4-prime-defect-boundary.md#logarithmic-windows-contain-good-stages-but-cannot-repair-a-frozen-history)
proves that even sublinear frozen-history windows cannot have small full bases
at primorial endpoints, despite large volume surplus. Global fixed-K and
period-line covering are still open. Larger local basis searches are suspended.

The [continuous-sampling test](m4-generating-functions.md#continuous-cancellation-does-not-control-integer-sampling)
and its [Poisson follow-up](m4-generating-functions.md#poisson-sampling-retains-the-unknown-phases)
retain exact A but produce no initialization-sensitive cross-scale estimate.
An [arcsine prefix](m4-transforms-and-periods.md#arcsine-prefixes-retain-an-odd-division-carry)
approximates the actual orbit with vanishing error and exposes the odd-division
carry; its binomial valuation data do not control the coupled real phase.
All these universal arguments are paper mathematics, not new Lean exports.

The [global-support inquiry](m4-prime-defect-boundary.md#global-support-vanishing-and-exceptional-combinations)
proves ordinary-coordinate zeros near the support horizon. Primitive
exceptional-supported duals can still have superexponential top denominators;
an exposed earlier coefficient excludes the constructed family from shortness.
The [sharp conductor follow-up](m4-prime-defect-boundary.md#sharp-local-conductors-exclude-globally-sparse-duals)
retains free roots and ancestor coordinates and excludes arbitrary duals with
a-support size o(j/log^2 j), including exceptional endpoints. Larger supports
and their complete-norm cancellations remain uncontrolled. These comparison
lattice results do not give global covering or actual visitation.

The completed fresh-context pass gives a
[discrete-grid obstruction](m4-language-auxiliaries.md#the-actual-denominator-grid-still-admits-many-avoiding-entries)
to uniform polynomial certificates, even with actual denominator and finite
seed precision. Its necessary odd-carry target remains unproved; replacement
entries are not the actual initialized sequence. The completed
[actual-history inquiry](m4-two-adic-reflection.md#9-the-full-negative-carry-history-cancels-at-the-zero-anchor)
determines the negative canonical carries and proves that their full 2-adic
contribution cancels, returning only the original initialization. Even-carry
decompositions retain the actual raw graph and its entire negative history
when the positive canonical cell is relaxed. They exclude a boundedness-only
consumer, not actual C_odd or V. Direct reflected-carry continuation is suspended.

The [descendant follow-up](m4-prime-defect-boundary.md#descendant-witnesses-require-nonzero-defects-to-stay-bounded)
constructs global witnesses at earlier roots, but proves an exponential norm
cost for any completion retaining two specified exact zero defects. Even one
prime's identically zero defect class has no nonzero infinite bounded vector.
Nonzero admissible defects remain essential and uncontrolled; the full
strong-Newton lattice is not shown to collapse.

The [relative-field test](m4-language-auxiliaries.md#relative-forcing-fields-and-canonical-parity)
preserves exact finite future forcing phases and primitive orders under
cyclotomic conjugacy, yet admits both canonical parity branches. Fixing enough
future phases instead makes the orbit a singleton within 8N+5 steps. The
actual rational prefixes are fixed by the automorphisms; their chosen analytic
exponential phases are the missing selection data. This is a precise failed
averaging consumer, not an infinite countermodel or visitation estimate.

The [completed finite-grid test](m4-language-auxiliaries.md#finite-canonical-escape-is-an-actual-threshold-covering-question)
gives exact escape times for three complete grids and an explicit intersection
of permuted integer half-intervals. Small fixtures reject C<5 for a bound
C(N+1) uniform in every N; C=5 and every universal escape estimate remain
unproved. State injectivity persists after forcing-field collapse, and the
generic component-count error cannot certify escape. The targeted source
screen supplies neither an outside-Cantor premise nor a full-period transfer.
The [rational-gauge follow-up](m4-language-auxiliaries.md#rational-gauges-and-endpoint-conditioned-parity)
does give an exact terminal-state correlation after any prescribed parity word,
and quantifies model-label errors even on surviving seeds. Its component-count
lower bound is strictly negative at every permutation-resonant lag, so it cannot
reach that intended regime. Actual-seed selection and long-horizon arithmetic
control remain open; the result does not transport a whole model carry word.
A recovered meta-plan pass rejected raw homogenization as an archive match
and a quadratic numerator norm as an invariant of the actual forcing.
The [progression-support inquiry](m4-prime-defect-boundary.md#progression-support-gives-a-rescaled-conductor)
now lowers the comparison dual's top conductor to a rescaled arithmetic
quantity, including the original free roots. It excludes further dense
support families but retains an unbounded primorial barrier. A uniform
top-denominator repair is false for explicit global rows; unresolved dense
cancellation requires control of the complete real norm. Independent paper
review passed. The [complete-norm polynomial test](m4-prime-defect-boundary.md#a-quadratic-test-retains-the-complete-dual-error)
now gives a rational quadratic lower bound using all coefficients and the
entire tail. It still needs a coupled arithmetic estimate; leading-only
capacity control cannot improve the existing exponential scale. A separating
certificate requires dist(theta*delta,Z)>E_N(w,theta). Absence of such a
certificate supplies neither covering sufficiency nor actual-seed selection.
The [logarithmic source screen](m4-language-auxiliaries.md#logarithmic-values-do-not-yet-supply-pointwise-exclusion)
found complexity and whole-set embedding results, neither a pointwise
exclusion theorem for the required transformed pi values. The completed
[ordered-reciprocity test](m4-language-auxiliaries.md#ordered-reciprocity-retains-an-unestimated-carry-correlation)
derives an exact affine update with a weighted carry correlation. Synthetic
collisions rule out closure on the specified old/scaled sums and finite raw
precision, even with denominator reduction supplied. The actual initialized
correlation remains uncontrolled; richer reciprocity methods are not excluded.
The [finite-profile inquiry](m4-language-auxiliaries.md#finite-algebraic-profiles-do-not-follow-from-a-restricted-language)
excludes finite algebraic state covers, and an eventual-nonvanishing theorem
extends that obstruction to algebraic functions plus constant combinations
of the four BBP tails. Fixed branches, constant coefficients and finite
families remain essential to the stated result. Word avoidance supplies
no such family; further profile classification is suspended without that
consumer. The [direct-consumer screen](m4-language-auxiliaries.md#polynomial-telescopes-and-exact-integer-path-cuts)
rules out a uniform scalar polynomial telescope for carry parity; linear
weights return the known period. An exact integer-cell formulation retains
the actual numerator. A single primitive box projection of coefficient mass
at least 3 cannot separate; modularly resonant pairs remain an exception,
with explicit open forcing-residue windows. No actual separating sign was
obtained. The [coupled-cycle test](m4-language-auxiliaries.md#coupled-resonant-cycles-retain-the-actual-lattice-placement)
explains one known finite escape using inconsistent rounded pairs. It
retains the actual common lattice translation when cycles are consistent.
Its simplest order-scaled extension fails at the next actual anchor; other
cycles remain untested. No late incompatibility or lattice exclusion follows.
The [inverse-sum screen](m4-transform-phases.md#modular-inverses-retain-the-complete-initialized-prefix)
repairs denominator clearing with auxiliary moduli but retains the entire
weighted prefix; individual inverse-phase cancellation is the wrong statistic
and fails in this construction. The
[finite-field conjugacy](m4-transform-phases.md#finite-field-conjugacy-and-the-split-prime-constant)
has linearly many poles and a canonical total representative of degree p-3.
A separately reviewed finite-logarithm proof makes its initial finite part
C(0) vanish for every split prime p>5, removing that initialized factor.
The inspected completion bound remains vacuous. The
[restricted-prefix test](m4-transform-phases.md#restricted-prefix-interpolation-and-modular-taylor-error)
also requires exact representation degree to grow with prefix length and
excludes sufficiently accurate fixed-degree polynomial approximation at a
fixed start. An actual pole defeats termwise Taylor smallness after modular
reduction, leaving collective cancellation open. Suspend these tested
consumers without a new estimate. The
[quadratic-period test](m4-shared-residuals.md#quadratic-periods-and-equal-cutoff-enclosures)
supplies a separate pi-squared series and two-sided scalar enclosure. At
equal cutoff it improves only the leading error constant; its mixed period
cancels one inverse-power term but retains denominator and branch costs.
The accompanying avoiding model explicitly loses irrationality and the exact
BBP formulas. The varying-coefficient extension retains an odd divisor of
exponent 6m in the displayed primitive quadratic. Its normalized error still
depends on the actual tails and derivative. Every rational point inside the
original enclosure can also be selected as a rational positive root, so
factorization cannot be dismissed; this parametrization gives no height or
placement bound. Suspend these simplifications without a coupled consumer.
The [qualitative density consumer](m4-prime-compression.md#a-qualitative-density-consumer-retains-the-real-matching-premise)
proves R7 implies V at paper level, where R7 is the unproved inclusion
7K subset K union (-K) for the actual orbit's omega-limit set. It handles
rational-only limit sets explicitly. The exact prime-7 extraction retains
the intervening block and amplified alternate tail; a proved limsup bound
rejects the naive same-index match. The follow-up excludes uniform matching
through every fixed finite lag set and through the prescribed index k-1,
even with adaptive signs. Return-conditioned joint-limit fiber coverage
would still suffice, but remains unproved; the fixed-prime analytic model
shows that valuation classes alone cannot supply it. Exact real placement
and initialization remain essential. The
[exact coefficient recurrence](m4-rational-forcing.md#exact-coefficient-recurrence-retains-integer-rounding-cost)
annihilates the homogeneous mode but leaves an integer rounding defect with
primitive coefficients of order n^6. Actual irrationality forces degree-six
spikes, so primitive normalization supplies no small residual. Exact-forcing
comparison trajectories lose the fractional zero seed and rational raw
samples; they reject weaker avoidance inferences only. Suspend the local
small-residual consumer without a new initialization-sensitive estimate.
The [recurrence source check](m4-rational-forcing.md#a-recurrence-source-gives-no-new-placement-estimate)
found only an abstract-level prime-support conclusion, weaker than the
retained denominator consequences and without numerator placement. No full
source theorem application is claimed. The
[automaton telescope test](m4-language-auxiliaries.md#rational-automaton-telescopes-lose-the-initialized-boundary)
extends the scalar obstruction to uniform rational open-cell edge identities.
The stated discounted enlargement recovers only state endpoints and the known
period. This rejects those equality classes, not actual-point identities or
inequalities. The [zero-entry inequality test](m4-language-auxiliaries.md#a-zero-entry-quadratic-sign-fails-on-low-even-carries)
retains a strictly negative actual boundary, but its fixed quadratic tilt
increases on low even branches. An exact-forcing comparison refutes the
proposed monotonicity, and the late boundary retains an uncontrolled finite
past. Near-zero irrational changed seeds share the boundary sign and have
even tails, without preserving rational initialization. Suspend this tilt;
neither C_odd nor V has been proved. A fresh bounded test now compares
growing multitime determinant costs against a forbidden-set capacity gain.
The [phase Hankel test](m4-positive-certificates.md#phase-hankel-determinants-reduce-old-prime-cost-but-lose-generic-capacity-decay)
reduces old-state denominator multiplicity with carries fixed, but its generic
quadratic-decay claim fails even for exact-A rational-entry finite blocks.
The actual-history numerator and global denominator estimates remain open.
The follow-up retains linear horizons and exactly the actual denominator,
but changes its coprime numerator; it still refutes the generic finite-block
quadratic-decay estimate. It does not refute an actual-history estimate or
prove a small full determinant denominator. The next fresh-context inquiry
must use the actual canonical numerator fixed by the zero history, beyond
denominator and valuation data. No unfinished estimate is adopted.
The [rational-reset test](m4-rational-forcing.md#rational-resets-require-exceptional-fine-returns-to-transfer)
gives a controlled tail drift for separately reset paths. Its transfer to the
actual path requires exceptional N^(-2) rational returns with quantified scale
coverage; generic visitation does not imply those returns. Moving-center
rounding only recovers the original phase. A source check also excludes a
direct linear-phase holonomic density argument. These tests supply no
surviving unconditional visitation mechanism; discovery continues.
The log owns bounds and outcomes.
V and all Lean contracts are unchanged; neither conditional wrapping nor more
classification supplies visitation.

For the recurrence defined in Step 4, seek a proof of

```text
For every 0 <= a < b <= 1 and every threshold N,
there exists n >= N with a < y_(n+1) < b.
```

Investigate two concrete approaches, starting with the weaker property needed
for disjunctivity:

1. **Exclude permanent avoidance of an interval.** Assume a fixed interval
   is missed by every sufficiently late iterate. Use the explicit rational
   coefficients, or their modular-sum representation, to derive a
   contradiction. The argument must handle an arbitrary interval, however
   small. A promising intermediate result would be a proved restriction on
   what a permanently avoiding orbit can look like; the contradiction must
   then use the particular BBP coefficients.
2. **Prove a density dichotomy for this particular recurrence.** Show that
   its limit set is either finite or fills the unit interval, and prove that
   the finite case would force pi to be rational. Mathlib's pi irrationality
   could then exclude that case. Lagarias distinguishes such a weak
   dichotomy from the stronger equidistribution hypothesis, and gives
   conditional consequences in Theorem 4.1. The dichotomy itself remains a
   proof obligation, including the precise initialization and indexing.
   See [Lagarias, Sections 3–4](https://arxiv.org/pdf/math/0101055).

Bailey–Crandall's Hypothesis A is another conditional route, aimed at the
stronger conclusion of normality. Their result does not discharge that
hypothesis. A proof assuming it would be a conditional milestone; completing
this project requires proving enough of its pi-specific content or finding
another argument. See [Bailey–Crandall](https://www.davidhbailey.com/dhbpapers/baicran.pdf).

For each candidate, write the mathematical argument and identify its genuinely
new estimate or structural lemma before committing to a large formalization.
Small certified experiments can challenge proposed bounds or suggest lemmas.
Finitely many successful word searches, or an algorithm that keeps searching
without a termination proof, cannot establish the universal claim.

Irrationality, transcendence, and almost-everywhere density alone do not select
pi as a dense-orbit point. In particular, excluding finite limit sets does not
exclude infinite proper limit sets without an additional theorem. The decay
`A(n) -> 0` alone also supplies no density conclusion.

**Deliverable:** an unconditional proof of the visitation statement through the
M4 acceptance checks. At an actual interruption under the persistence protocol,
retain an incomplete checkpoint with the remaining unproved obligation and
next inquiry; that record does not complete M4 or authorize stopping early.
No completion date or guaranteed method follows from the plan.

### Elementary actual-denominator grid formalization — 2026-11-27

The user requested that the sound intermediate finding enter Lean verification.
The [reviewed elementary grid theorem](m4-prime-compression.md#explicit-actual-denominators-with-fine-complete-period-grids)
is now being formalized before returning to the unresolved early-visit transfer.
The [precise formalization boundary](m4-prime-compression.md#lean-formalization-of-the-elementary-grid-theorem)
retains the actual inclusive prefix, natural anchor arithmetic, every unit
numerator, complete-period counts and fixed-word quantifier order.

Proceed through reviewed internal layers: rational/real prefix identity and
odd bounded-prime denominator; exact selected 17-valuation and Euler covering;
Carmichael/principal-unit/CRT grid; complete-period coset counting and arbitrarily
large anchors. These layers now compose into kernel-checked declarations in
[DenominatorGrid.lean](../PiDisjunctivity/BBP/DenominatorGrid.lean), with root
exports, [exact audits](../Test.lean) and completed independent integration review.
The actual-denominator and actual-prefix discrepancy bounds are strict, count
every exponent in one positive complete period, and assume only the explicit
d,r covering conditions (plus numerator coprimality for the arbitrary-numerator
version). For every fixed word length, infinitely many actual prefixes contain
all words of that length. Finite translation invariance and double counting
supply the complete-period statement; no grid-subset substitution is used.
The separate PNT-dependent timing comparison is outside this elementary proof.

These are supporting results within M4. Even the completed frozen-period theorem
would still leave actual early selection and the exact unconditional V statement
open. Continue the original milestone after this internal formalization checkpoint;
do not mark V/M4 complete or begin M5.

Post-formalization mechanism tests sharpen the next decision. The
[squarefree-support lemma](m4-prime-compression.md#every-exact-additive-grid-retains-a-slow-return)
extends the late-traversal obstruction to every exact complete additive grid,
including natural corrections of arbitrary finite order. The
[short finite-log conversion](m4-prime-square-lift.md#short-finite-logarithms-do-not-become-a-fixed-set-of-full-values)
does not retain a fixed argument set at the stated error-controlled exponential
scale, and the
[exact solenoid conjugacy](m4-two-adic-reflection.md#the-exact-solenoid-conjugacy-retains-the-original-real-phase)
retains the original pi phase as its selected fiber. These are paper
discriminators with stated source dependencies, not new visitation declarations.
Further work must obtain information about the actual early segment or change
the transfer mechanism. The [finite occupancy test](m4-fourier-windows.md#a-small-grid-occupancy-proof-does-not-transfer-to-the-growing-columns)
is a valid word-location implication, but its literal full-grid counting bound
requires exponentially many samples for the growing columns. It does not bound
actual first-hit times. A replacement needs information about the selected
unscaled subset; no such estimate is assumed. The [exact functional-structure test](m4-fourier-windows.md#exact-rescaling-equations-require-growing-polynomial-degree)
retains scalar order at most5 for finite columns but proves that relation degree
must grow at least linearly with the cutoff. The elementary base17 obstruction
uses the actual rational coefficient's poles. It does not locate a word or
exclude estimates with growing-complexity constants. The
[accumulated-prefix test](m4-transform-phases.md#accumulated-prefix-estimates-retain-a-frequency-mismatch)
also distinguishes the fixed-frequency consumer from unequal-frequency
correlations: the latter can cancel even for a nondense rational comparison.
The inspected clock extensions do not supply the missing estimate. Continue
discovery using the exact initialized four-pole structure; generic absence of
a rational coboundary is already insufficient in the archived comparison family.
The [prime-dilation test](m4-two-adic-reflection.md#prime-time-dilation-does-not-supply-a-second-scalar-action)
likewise leaves the actual phase in the centered identity. Its time-dilation
map does not provide the scalar17 closure inclusion required by the separate
circle-semigroup route. Continue discovery rather than formalize this failed
source transfer; no visitation premise has been discharged.

### Rational-affine visitation formalization — 2026-11-28

The [reviewed paper bridge](m4-generating-functions.md#rational-entries-preserve-universal-late-visitation)
has a concrete Lean consumer independent of the unresolved early-hit estimate.
For every x in R and r,s in Q with r nonzero, universal arbitrarily late
open-interval visitation by fract(16^n*(r*x+s)) is equivalent to the identical
contract for x. Every interval inside [0,1], every natural threshold, negative
r and arbitrary real lifts are retained. This is visitation invariance, not
normality preservation or an assertion that either orbit visits.

[AffineOrbit.lean](../PiDisjunctivity/AffineOrbit.lean) implements this contract
using proper nowhere-dense orbit closures, finite torsion translations and
finite-kernel integer multipliers. The library-root BBP audit specializes it
at r=16^N and s=e-bbpPartialSumRat N, preserving the existing inclusive prefix.
The [formalization record](m4-generating-functions.md#lean-formalization-of-rational-affine-late-visitation)
owns its checks and limits. Kernel checks and independent review are complete.
This support layer leaves V/M4
open and calls for continued research on the actual early orbit.

### Forced-entry visitation transfer — 2026-11-28

This checked formal component completes the same reviewed paper bridge:
for each fixed anchor N and rational raw entry e, let t_0=e and
t_(j+1)=16*t_j+A(N+j+1). Universal late open-interval visitation by
fract(t_j) is equivalent to V. The exact identity
t_j=16^j*(e+bbpTail N)-bbpTail(N+j), vanishing signed-error transfer in
both directions, and the accepted rational-affine theorem supply the proof.
At e=S_N the fractional states must be bbpRecurrence(N+j+1).

All interval bounds and thresholds remain explicit. Root-interface probes,
the exact recurrence/anchor identities and endpoint consumers passed;
kernel checks and independent review are complete. This component asserts
no visitation premise, normality or early-hit estimate.
The research log owns its bounds and outcomes. V/M4 remains open.

### Modular comparison at dyadic anchors — 2026-11-28

The [dyadic shadow argument](m4-fourier-windows.md#dyadic-anchors-give-later-modular-shadow-blocks)
supplies a reviewed paper estimate for the actual tail. For N=2^s, selected
shifts j=h(s+3)+v remove an integral asymptotic truncation and leave a signed
error below2^(-s/4). The separated blocks reach order s^2/log(s); they are
not a continuous window. The exact consumer requires a frozen-prefix hit
in(a+e_s,b) at one of those shifts, with e_s tending to zero. Such hits for
all targets and arbitrarily large anchors are still missing. No V premise
has been proved. A separately reviewed
[compatible-anchor extension](m4-fourier-windows.md#compatible-fine-grids-at-nearby-dyadic-anchors)
preserves the unique high17 pole after the terminal index and uses the existing
cover at depth d+1. It supplies arbitrarily large actual dyadic anchors with
depth-d complete grids and the same shadow blocks. The remaining question is
target placement within those blocks, retaining the full initialized prefix
and N+j+1 recurrence offset. The
[new denominator/grid component](m4-fourier-windows.md#lean-formalization-of-the-nearby-dyadic-grid)
is kernel checked through the root export and exact audits; independent code
review is complete. Its arbitrary-dyadic-exponent and fixed-word consequences
retain complete-period scope. The [actual tail expansion](m4-fourier-windows.md#lean-formalization-of-the-actual-tail-expansion)
now has a checked Lean component for all-order coefficient integrality,
strict factorial moments and the signed finite remainder at every N>0 and K.
Production audits and independent review passed. The [full comparison](m4-fourier-windows.md#lean-formalization-of-the-full-comparison)
now implements integer clearing, every original shadow bound, nonvacuity for
s>=128, the single common-anchor theorem and exact conditional finite transfer.
Its root/build/audit checks pass; separate production review is complete.
The actual frozen-prefix hit remains an explicit unproved premise. The existing
[comparison model](m4-fourier-windows.md#both-resources-alone-do-not-supply-selected-target-hits)
retains both resources with a rational constant and misses all selected times
in a fixed target. Additional actual-BBP input is therefore necessary.
The log owns the formalization cycle and independent research.

### Quarter-anchor comparison classifier — 2026-11-29

A new [paper investigation](m4-crt-phase.md#signed-quarter-anchor-prediction-on-the-actual-old-numerator-lattice)
retains the actual zero-initialized quarter-prefix S_m at M=4m. A signed
pure-dyadic filter predicts each later common-output prefix below the spacing
1/den(S_m), with the full dyadic numerator cost retained. Exact short-gap BBP
arithmetic bounds ambiguous columns by Q/8, uniformly over the original h
shifts; this is not a count of signs or visits. Independent review found no defects;
no new Lean implementation or V conclusion is claimed from this investigation.
The ACTUAL p_j plus the high dyadic carry still needs cofinal placement in
every interior target band. A subsequent [ordinary-kick and cofinal-pole test](m4-crt-phase.md#ordinary-physical-kicks-and-four-actual-dyadic-anchor-pole-lifts)
determines the coarse forcing integer, but every candidate endpoint integer
passes the guarded missing-word test at the same actual starting state.
Four raw pole lifts have a signed vanishing sum on a cofinal subsequence;
the remaining initialized head is retained. Its first nonbinary pole gives
an explicit centered modular-power test. Independent review found no defects
in this paper test; neither target placement nor even that single-pole
collapse is proved. Do not replace the open placement with more relative
brackets or a full-period argument.

### Independent period heads and the actual numerator — 2026-11-29

The [three-head paper screen](m4-crt-phase.md#independent-pschill-head-and-the-unselected-common-phase)
checks a genuinely distinct Pschill/Euler representation after the simpler
alternating Euler formula collapses to(A-Ahat)/2. Its exact reduced-
denominator exponent is8/3 per aligned physical index, and its common gcd
with A/Ahat has the same exponent at u,v=m+o(m). This
improves denominator information but leaves finite phase sets that meet
every fixed open arc asymptotically for an interface relaxing initialized
numerators.
Those alternatives do not obey all original zero-entry identities for pi.
Aligned m=15L is not a dyadic anchor; any comparison there uses the full
exact signed tail rather than a new small-error dyadic consumer. Independent
review found no defects; the distinct identity and compression are paper results.

A possible changed question is a quantitative nonlinear pi-squared lattice
constraint; uniqueness under exact rational translations is insufficient.
Its precision, conductor and actual missing-word exclusion would need to be
tested against the [earlier scalar pi-squared screen](m4-shared-residuals.md#quadratic-periods-and-equal-cutoff-enclosures),
without retaining an unknown W as though it were an available numeric bound.
The old quadratic sign-to-zero enclosure fails Q_2 ε<1/2 asymptotically.
A subsequent [Apéry precision bank](m4-shared-residuals.md#an-apéry-precision-test-for-rational-edits-of-the-initialized-orbit)
charges the full reduced conductor and actual initialized evaluation error,
and does cross that gate at paper level. A finite bank rejects nonzero
rational edits with an absolute unspecified index constant; the zero edit
still passes independently of word avoidance. No word-conditioned exclusion
of that actual entry, new Lean theorem or V claim is supplied.

The same investigation's actual mixed square cancels old double poles and
strictly reduces the full conductor upper exponent from32n to88n/3, while
its real remainder grows as16^n*pi/(16n). Its remaining-simple-pole density
estimate gives no pointwise guarantee at dyadic anchors. Exact incomplete
endpoint cofactor/canonical readout correlation is still missing. Independent
review of these paper arguments is complete; do not infer a small circular
remainder, target placement or V from the denominator saving.

### Actual quadratic word-scale comparison — 2026-11-29

The [quadratic cofactor calculation](m4-shared-residuals.md#actual-quadratic-cofactor-and-the-word-scale-collision-test)
gives an independently reviewed paper conditional discriminator. Let
P_n=floor(16^nπ), Z_n=floor(sqrt(T_(2n))), and H=floor(log_16 p).
Z_n−P_n is 0 or 1 eventually; this correction is retained. On the common
old-band interval I, the initialized cofactor jump V_p and rational source
sum G_p satisfy V_p(n)−G_p(n)=−4(Z_(n+H)−16^H Z_n) modulo p.
For an eventually omitted word w of length h, put
s=log(16^h−1)/(h log16)<1. Let N_p count ordered pairs in I with
V_p(n)−V_p(m)=G_p(n)−G_p(m)≠0. Omission forces N_p≫_w p^(2−s)
for every sufficiently large prime. Proving N_p=o_w(p^(2−s)) on a cofinal
prime sequence for each candidate word would settle the conditional test.
This UPPER BOUND IS UNPROVED. The shorter-shift version has threshold
p^(1+(1−s)/2) and shifts below p^((1+s)/2); it is the next question.
A uniform p^(1+o(1)) total bound is stronger than needed and imposes local
complexity beyond visitation. Windows here are broad physical prime windows,
not a proved dyadic-index specialization. Source-only bounds control discarded
source-equal pairs or different Fourier sums, not N_p. Absolute CRT products
retain the square-root word phase after cancellation, so conductor precision
alone cannot prove escape. No additional Lean declaration, analytic input
formalization, actual pair upper estimate, or V/M4 acceptance is claimed.

For this comparison the total joint count differs by O(p log p) from the
root-block collision energy, which is within a factor four of true π
length-H block collision energy. No arithmetic saving has been obtained
by this change of presentation. Cofinal primes 2·16^H<p<4·16^H remove wrap.

### Initialized quadratic reflection and square gaps — 2026-11-29

The [square-gap investigation](m4-shared-residuals.md#the-initialized-near-shift-square-gaps)
is independently reviewed paper mathematics. Two-radical elimination
retains a denominator exp(64n+o(n)); its nonzero spacing is far below the
word scale and gives no repetition-count saving. The actual squared row has
zero reflected 2-adic sum and T_(2n)/8 is an exact analytic isometry of n.
For a repeated literal root block, actual Q_i=T_(2i)−Z_i² labels satisfy
v₂(Q_(n+H)−Q_(m+H))=3+v₂(n−m) in the no-wrap windows. This supplies an upper
bound only after imposing a gap-label congruence. Total matching pairs may
instead have separated labels; no supply of the tagged subset is established.
The canonical Q mod256 sequence is nonperiodic, so assuming a continuous
fixed-byte function of the index is now refuted. Its recurring word complexity
has the same exponential rate as ordinary π digits; proving full rate would
settle V but is an equivalent distribution question. No implication from the raw T congruence on
a prescribed word-guard progression to the canonical root suffix has been
established; the additional high-gap-divisibility condition remains unproved.
The finite n=25 counterexample concerns only an unqualified mod256 rule,
not that progression or an eventual claim.
The common-index raw analytic graph has no fixed algebraic relation, without
any use of π irrationality in that graph argument. Neither this structural
fact nor the marginal isometry determines the Archimedean root branch.
Gap-byte nonperiodicity already implies recurring complexity A(r)≥r+1;
a superlinear lower bound would be new but would not prove V.
Next test must obtain actual joint gap-label information, retaining real
nearest-square selection, or identify a different selection mechanism.
No new kernel declaration, full pair upper bound or V/M4 acceptance.

### Finite-precision gap comparison — 2026-11-29

The [gap-byte comparison and tag-cost screen](m4-shared-residuals.md#canonical-gap-bytes-exact-adjacent-obstruction-and-finite-precision-comparison)
are independently reviewed paper arguments. The initial parity-state alphabet bounds
were retracted; whether actual A(r)−r is unbounded remains OPEN.
A corrected finite graph is an unaccepted candidate screen, not a proved bound.
The exact surviving restriction excludes identical consecutive even gap
residues modulo16. The raw clock is T2n≡8+184n+16n² modulo256.
A quasi-Sturmian altered rational model has gap complexity≤r+63 and exact
actual denominators, all leading raw quadratic odd-prime digits and growing
dyadic agreement. Its modulus128 gap stream has period16; its bytes are
aperiodic. Exact initialized forcing and same-π coupling are lost, so this
is a comparison limitation rather than a counterexample to V.
Current dyadic gap tags reduce exactly to index congruences on collisions;
the missing-word lower pays the same tag cost. Source-only estimates and
these nested tags therefore still give no total collision upper.
Next quantitative question: can actual second-prime-digit constraints with
logarithmic prime weight exceeding(16−8log2)n be used by a guarded real
consumer? That threshold only defeats this particular steering mesh;
additional constraints alone are neither a hit nor a complexity bound.
The actual r+1 baseline, full collision bound and V/M4 status are unchanged.
The finite alphabet certificate is deferred: revisit only if this finite
classification becomes necessary support for an actual escape lemma, rather
than building new formal tooling for a constant-only complexity improvement.

### Second-prime-digit coherence and rational locking — 2026-11-29

The [higher local digit calculation](m4-shared-residuals.md#second-pole-digits-guarded-positive-square-roots-and-window-coherence)
gives the exact p² normalized pole sum, including the Fermat quotient and
rational carry. No distribution of Fermat quotients is assumed. Two pole
bands have log mass32n/3; five have40n/3. With full small-prime saturation,
remaining denominators have adjacent LCM exponent16/(L+1). Two poles lock
a common-period comparison with uniformly O(1) squared error on a fixed-gap
progression; five lock coarse positive roots
with bounded carries. Coprime endcaps on a chain ending at O(n²) force the
shift to zero. This reconstructs actual heads, but the zero class remains
compatible with hypothetical avoidance. The actual application is paper-only,
with independent review complete. Changed incoming seeds preserve selected local
digits, forcing within a window and the exact signed tail relative to their
chosen period, while realizing arbitrary prescribed root blocks for relative
length eta< (8/3)/log16−1/2. Periods may change between windows; these are not
fixed-entry counterexamples to V or rational-entry transfers for linear π.

The generic finite arithmetic core is kernel checked in
[RationalLock.lean](../PiDisjunctivity/RationalLock.lean), with independent review complete.
Its public statements retain positive allowed denominators, rational-denominator
divisibility and the strict adjacent spacing bounds; zero reconstruction also
requires coprime endpoint grids and magnitude below1. Root exports, full-type
and boundary checks, and three standard-axiom guards are inTest.lean.
No BBP pole, PNT, root-floor or actual visitation estimate is formalized by
this support. Next investigation must constrain the literal initialized zero
class across guarded windows, rather than infer a hit from reconstruction.
V/M4 and the full actual collision/complexity estimates remain open.

The [two-edge regular-gap screen](m4-shared-residuals.md#two-initialized-quadratic-edges-and-regular-gap-digits)
passed independent paper review and focused recheck. Exact forcing gives regular-digit
motion across two linear windows and a≤56h bound per fixed residue carry
pair and fixed rescaled increment pair (Q_i,Q_(i+h)) on logarithmic windows.
Fixed unscaled label differences give moving Q targets; the zero pair is
unaffected by this distinction. Both apply even to artificial bounded-carry paths avoiding a chosen
word. Under omission, a fixed pair of regular increments has only
O_w(p^s log p) matches; no source lower supplying enough matches is proved.
The all-zero pair is already sparse on average without omission. Next test:
compute moving comparison increments from an independent real enclosure,
then charge their dependence on the same physical index before attempting
a nonidentity count. Split out same-carry comparisons and the zero-carry
Q_i=D_i identity before seeking a match lower on the remaining cases. Substituting the unknown true floor or leaving arbitrary
labels gives no new constraint. Principal pole digits cancel; the surveyed
base-averaged Fermat-quotient theorems provide no missing transfer.

The [moving linear prediction](m4-shared-residuals.md#moving-linear-head-predictions-and-sparse-regular-matches)
passed independent paper review and focused recheck. A new sparse rational-target count
O(p^(2/3)+sqrt(pD)) reuses the existing finite-field pole classification.
At h=floor(log_16(p)/6), word omission with exponent s<1 bounds FULL raw
linear/quadratic-gap matches by O_w(p^((2+s)/3)); the zero-carry scalar
identity is removed by testing the pair. No matching lower is proved for
the initialized seed. A changed tiny linear seed suppresses matches on any
finite collection of windows while retaining all actual quadratic roots and
finite real enclosures; it loses initialization or an equivalent global
same-π tail constraint. At shorter lengths the full-pair count is already
sublinear without omission. This is no ordinary word-count upper or V.
Next test: a direct signed square annulus with terminal residue and interior
margin. The annulus and periodized root test differ by O_W(16^(−i)),
with exponentially small summed error on physical windows. Derive exact
Fourier coefficients or completion costs and identify an independently
estimable initialized-source term; reject the route if it merely reproduces
the old lacunary root moments.

The [exact annulus/completion screen](m4-shared-residuals.md#exact-signed-annulus-completion-cost-and-primitive-shadows)
passed independent paper review and focused rechecks. An alias-free dyadic expansion of the
original signed kernel has Ω_(B,W)(sqrt(16^i)) absolute cost after its inner
quadratic cancellation; a signed joint estimate remains missing. The full
odd complementary character has period Q_i. All-h replacement of the small
quadratic tail costs O(f_i), so neither extra precision nor termwise bounds
produce a word. Suspend bare Poisson and this triangle-inequality consumer.
Next exact arithmetic test: q=3^r→∞, L=q/3, i≥q, S_(i+L)=N/D reduced;
can qN modulo3·16^L D lie within strictD/4 of16^L D or2·16^L D cofinally?
This primitive-shadow predicate would give a full permitted mesh3/q and
arbitrarily late interior visits, but its actual placement is unproved.
The scale O(16^(−L)/q) alone does not give the strict predicate. The explicit
unrestricted converse uses an orbit interval of radius16^(−L)/(8q) and tail
q t_(i+L)<1/8; it supplies no prime-window anchors. Absent extra physical
restrictions the predicate is qualitatively equivalent to V.
Charge the complete moving denominator and complement; reductions to only
3 or16^L and generic rational-spacing bounds do not supply the condition.

The [primitive-source screen](m4-shared-residuals.md#primitive-bbp-towers-signed-reservoirs-and-predecessor-complexity)
passed independent paper review and focused rechecks. Actual3-adic tower/dilation identities
and recoding costs do not place the full numerator. A conductor of the
required leading size can be paid by late actual primes, but its signed
share exceeds the primitive tolerance and is canceled by actual companion
rows. A separate explicit suffix is dense modulo3 at fixed margins; its
old prefix at the same s remains unknown. A targeted logarithm bound only
gives a necessary lower on rational-proxy denominators on successful towers.
No fixed-target constant may be applied to the moving full-height prefix.
Next weaker test: for fixed κ>0, do cofinally many actual predecessor phases
escape all L^(−κ) neighborhoods of rationals with1≤v≤exp(sqrt(s))? This
is necessary for the matched shadow route, not sufficient. The direct
baseline is ||vW_s||>vL_s^(−κ) for every integer v in the cap, with nearest-
integer norm. Two failed endpoints may have different denominators, so a
pair certificate must rule out the near-return inequality up to their
PRODUCT cap exp(sqrt(s)+sqrt(t)); both pair indices must grow. Retain full
complementary factors and the old-prime identity modulo3. Thin tower
anchors are not supplied even by normality, and a pure-prime mean, local
unit or complete period cannot replace actual numerator placement.

## 6. Assemble the proof of the original conjecture

Once Step 5 succeeds, use Step 4 to obtain visits of the actual pi orbit.
Then use Step 2 and `block_iff_mem_interval` to recover every finite word, or
establish `PiHexadecimalOrbitClosure` and apply
`piHexadecimalDisjunctivity_iff_orbitClosure` in the reverse direction.

The final exported theorem must have conclusion
`PiDisjunctivity.PiHexadecimalDisjunctivity` with no unproved distribution
hypothesis. Preserve the original digit convention, all word lengths, and
leading zeros. The existing `isDisjunctive_occurs_ge` then supplies arbitrarily
late occurrences as a corollary.

**Deliverable:** an unconditional theorem about the existing `Real.pi`
proposition, rather than a theorem about a newly constructed constant.

## 7. Check the full proof and record exactly what was established

Extend [Test.lean](../Test.lean) with exported-type and guarded axiom checks
for each reviewed milestone and the final theorem. Inspect hypotheses as well
as axiom lists: a theorem can pass a standard-axiom audit while still assuming
the desired density as an argument.

Keep Mathlib as the only direct external library, preserve the Lean/Mathlib
`v4.37.0-rc1` pins, and allow only `propext`, `Classical.choice`, and `Quot.sound`.
Use no `sorry`, `admit`, project-specific axiom, `native_decide` bypass, or unsafe
shortcut. Follow [AGENTS.md](../AGENTS.md) and the
[trust policy](dependencies-and-trust.md).

For each Lean milestone, run from the repository root:

```sh
lake build
lake env lean Test.lean
git diff --check
```

Review the mathematical meaning and imports separately, then update the status
documentation. Mark the conjecture proved only when the final unconditional
statement and its complete dependency chain pass these checks.

**Deliverable:** a reproducible, audited proof with a clear distinction between
proved supporting results and any remaining conjectural input.

## Suggested implementation order

`OrbitCriteria.lean`, `BBP/Series.lean`, `BBP/Orbit.lean`, and `BBP/Tail.lean` now exist for
M1/M2 and B2/B3. Future module names are organizational suggestions.

| Milestone   | Order                        | Work                                                                            | Suggested location                                                 |
| ----------- | ---------------------------- | ------------------------------------------------------------------------------- | ------------------------------------------------------------------ |
| M1          | First small milestone        | Complete: interval-hitting reduction, general transfer B4, and cell conversion P3 | `PiDisjunctivity/OrbitCriteria.lean`                          |
| M2          | Completed supporting theorem | Complete: BBP convergence and equality with `Real.pi`                                     | `PiDisjunctivity/BBP/Series.lean`                                  |
| M3          | Arithmetic bridge checked    | B2 orbit identity and B3 tail control checked; transfer remains conditional on V; modular reduction optional | `PiDisjunctivity/BBP/Orbit.lean`, `PiDisjunctivity/BBP/Tail.lean` |
| M4          | Research milestone           | Develop and prove Step 5's missing visitation argument                          | Mathematical notes first; a Lean module once the argument is sound |
| M5          | Final assembly               | The unconditional pi theorem and its audit                                      | `PiDisjunctivity/PiProof.lean` and `Test.lean`                     |

The mathematical dependency chain is:

```text
BBP identity -> recurrence and vanishing tail --+
                                              |
NEW: universal visitation of that recurrence --+-> pi orbit visits all cells
                                                   |
existing word/interval and orbit equivalences ------+-> pi disjunctivity
```

The pilot makes the exact missing interval-hitting hypothesis explicit. B4's
conditional transfer and P3's cell conversion complete M1. The full checked
B1 identity completes M2. B2 supplies the exact orbit bridge and B3 supplies
vanishing error, completing the required M3 arithmetic infrastructure. The B4
transfer still needs V. B3 acceptance is recorded in its handoff. Step 5 research
was authorized by the invoked M4 prompt; its bounded outcome is incomplete.
Completing more infrastructure is not evidence that the open visitation problem
is solved. Use the M4 handoff before proposing a new research cycle.


The [consecutive-anchor and terminal-quotient screen](m4-shared-residuals.md#consecutive-anchor-escape-and-the-initialized-terminal-quotient)
passed independent paper review and focused rechecks. Broad coarse escape holds at all but
Oκ(L/log L) linear-window anchors for every real seed; the actual suffix
cancels its forcing. The primitive linear-window requirement fails for almost
every period. Enlarged windows H=L²16^L are metrically calibrated, but give
no actual π estimate. A sufficient aligned-word test on floor(L S_(2H))
retains its exact Euclidean remainder; size/gcd/very narrow real bounds still
leave every low-digit class available without the initialized numerator
congruence. Next test is joint control of that remainder and the dyadic suffix.
The isolated matched-anchor escape remains open, and the earlier Bugeaud
necessity is not transferred to the enlarged scale. No new Lean declaration,
actual primitive supply or V/M4 acceptance.


The [short-period shadow consumer](m4-shared-residuals.md#short-period-uncertainty-in-an-initialized-primitive-shadow)
passed independent paper review and focused recheck. A primitive q=3L shadow tolerates any
unknown r-periodic additive phase when r=o(L), uniformly over the permitted
L shifts, even if r does not divide L. The initialized source admits literal
17-primary elisions, with every other prime component and future kick retained.
A growing full incoming17 factor can also be removed, but later higher poles
remain. The discarded modulus has logE=o(L); no leading conductor reduction
or actual complementary hit follows. PeriodL can fail. The remaining premise
is cofinal signed primitive smallness for the exact complement, with strict
error, all permitted shifts and recurrence indexn+1. V/M4 remain incomplete;
no new Lean theorem or actual π word occurrence.


The [polynomial prime-power phase extension](m4-shared-residuals.md#polynomial-17-primary-uncertainty-in-an-initialized-primitive-shadow)
passed independent paper review and focused recheck. Repeated finite differencing tolerates
any17-primary phase of conductor≤L^C for fixedC, and the same for conductors
supported on a fixed finite set of odd primes excluding3. Full actual17 parts
at polynomial anchors qualify, including source clocks with phase period≥4L.
This strengthens the conditional shadow consumer beyondperiodoL, but supplies
no signed primitive placement of its initialized complement and exact kicks.
Adaptive polynomial17 elision still fails generically for each fixed sequence
of deterministic subexponential-size anchor sets, independent of the changed
period. Exponential17 phases can spoil covering, so no extension to full
primary factors at H=L²16^L follows. V/M4 remain incomplete; no Lean change.


The [mixed-modulus interval extension](m4-shared-residuals.md#a-uniform-mixed-modulus-interval-estimate-and-the-exact-17-part-of-the-initialized-denominator)
passed independent paper/source review. A fixed two-difference bridge applies
Kerr–Mérai–Shparlinski Cor2.12 to reduced17 conductors with
logE≤(logL)^(3/2−ε). All source parameters and unit/interval hypotheses remain.
The actual full17 denominator is exactly the greatest17-power≤8i+6 at EVERY
anchor. This covers explicit superpolynomial source clocks but not exponential
H=L²16^L clocks. A model matching the actual first-pole unit can still avoid
the target at exponential conductor. Actual signed placement of the retained
complement, other primes and all forward kicks remains open. V/M4 remain
incomplete; no source proof audit, Lean port or actual π-word occurrence.


The [coherent initialized17 residues](m4-shared-residuals.md#coherent-initialized-17-primary-residues-and-separation-of-small-primitive-numerators)
passed independent paper review and focused rechecks. Exact17-dilation gives sharp difference
K_(ν+1)−K_ν≡−2·17^ν mod17^(ν+1) and the second unit208mod289. Canonical
numerators are coherent across all pole scales. At exponential word scales,
primitive balanced lifts obeyB_(n+h)+3^hB_n≥E_n, excluding subexponential
small numerators on a density-one set and giving a limsup lower bound of1/3,
optimal under coherence alone.
Changed coherent units show sparse cofinal-small scales can still occur,
even matching any fixed actual jet and the sharp normalized difference law.
No omission-to-small-numerator implication or actual complementary hit is
proved. V/M4 remain incomplete; no Lean change or new source identification.


The [anchor-height calibration](m4-shared-residuals.md#the-required-shadow-precision-excludes-sublinear-anchors)
passed independent paper/source review and focused recheck. A relaxed actual primitive-shadow
hit with logE=o(L) requires liminf i/L≥1/(μ−1) under the stated rational
approximation lower bound; the assessed μ=8 choice gives1/7. The normalized
terminal complement retains odd denominator with liminf logd/L≥48/7 using
the existing actual denominator rate. This excludes small-head shortcuts at
o(L) successful anchors, not arbitrary early visits or V. It does not constrain
an auxiliary incoming prefix cutoff separately from its later anchor. No
actual hit, covering gain or V/M4 acceptance follows.

---

## 2026-12-24 Run Update — Learnings, Kernel-Checked Frontier, and Sharp Obstruction Map

Subsequent bounded research cycles (Cycles 3–9, Wave-2 Priority 3, and the
2026-12-23/24 Wave-3/Wave-4 sprints) left **Step 5 (`V`) and
`PiHexadecimalDisjunctivity` open**, while substantially advancing both our kernel-checked positive theory
(now **57 Lean 4 modules, 29,458 LOC, 295 guarded `#print axioms` checks**, zero
`sorry`, zero custom axioms) and our exact understanding of why $\pi$ and $\log 2$
resist every currently tested mechanism.

### 1. New Mathematical Results Established

1. **Sharp Stoneham Dichotomy (kernel-checked in `WeightedStonehamDichotomy.lean`, 2,382 LOC; [m4-sprint-stoneham-ff-mahler.md](m4-sprint-stoneham-ff-mahler.md)):**
   Open Benchmark #1 (arbitrary positive weighted dependent composite-$g$ Stoneham
   sums) is **false**: an explicit 4-term positive integer combination at
   $b = 2, g = 247 = 13 \cdot 19$ suffers simultaneous $(2, 3)$-Teichmüller
   resonance, collapsing every 6-term BBP block to an exact integer ($\ge 99.60\%$
   zero bits, `not_isNormalInBase_counterexample247`). Conversely, positive
   weighted sums with `PairwiseMultIndep` or dependent **prime-power** bases
   $c_r = p_r^{a_r}$ (uniform for odd $p$ and $p = 2$) are unconditionally normal
   and disjunctive—proving `PairwiseMultIndep` is a real structural boundary
   between single-prime and multi-prime denominators.
2. **Three-Step Push Across the Smooth-to-Squarefree BBP Frontier:**
   - **Infinite-prime growing-$S(N)$ smooth BBP (kernel-checked in `GrowingSmoothBBPNormal.lean`, 1,356 LOC, and `ExplicitGrowingSmoothBBP.lean`, 1,517 LOC):**
     Unconditional base-$b$ normality and disjunctivity for an infinite-prime BBP
     series with the **100% computable** threshold
     $y(m) = \max(\mathrm{minFac}(b+1), \lfloor \log_2\log_2\log_2 m \rfloor)$,
     with every coprime prime dividing infinitely many active terms.
   - **Crossing the $e_p = 1$ squarefree-prime cliff (Toy A1 — kernel-checked in `TwoTierSquarefreeBBPNormal.lean`, 1,541 LOC + 733 LOC additive in `SimultaneousLTE` / `MultiPrimeExpSum`; [m4-toys-a1-b1-b2.md](m4-toys-a1-b1-b2.md)):**
     Unconditional base-$b$ normality and disjunctivity when adding infinitely
     many **squarefree ($e_p = 1$) rough primes** (even all consecutive primes)
     onto $\theta_{\mathrm{smooth}}$ or $\theta_{\mathrm{grow}}$ whenever
     $n_j \ge Q_j^{3+\varepsilon}$ (universal $s$-independent exponent via
     AP-splitting mod $T_j = \operatorname{ord}_{Q_j}(b)$ + adaptive Weyl degree
     $d$; sub-polynomial $Q_j^{o(1)}$ for consecutive primes via Carmichael's
     $\lambda(Q_j)$, turning small $\lambda(Q_j)$ from a Korobov/BGK fatal
     obstruction into an asset).
   - **Crossing *both* $T \asymp L$ and $M_{\mathrm{sm}} \gg L$ elementarily (paper-proved, [m4-line1-two-tier-t-wall.md](m4-line1-two-tier-t-wall.md)):**
     LTE-Polynomialization + Weyl Degree-Reduction + Twisted Korobov (Theorem 1.6)
     gives a 100% elementary power saving for all $L \ge M_{\mathrm{sm}}^\delta$
     and squarefree primes $p \le L^{2-2\varepsilon}$ with $\operatorname{ord}_p(b) \ge L$
     (allowing primes $p_j > n_j$ at entry), and $w$-averaged Weyl tightens Toy
     A1's universal exponent to **$5/2 + \varepsilon$** ($2 + \varepsilon$ for $s = 1$).
3. **Self-Contained Transcendence of Carlitz $\theta_{\mathrm{deg},\mathbb{F}_q}$ (paper-proved, [m4-line2-toy-a2-carlitz.md](m4-line2-toy-a2-carlitz.md)):**
   Complete transcendence proof over $\mathbb{F}_q(T)$ for all prime powers $q$
   (zero ABP black boxes, ~450–550 LOC Lean-ready $\implies$ non-$q$-automaticity
   via Christol's Theorem), exact $\mu(\theta_{\mathrm{deg},\mathbb{F}_q}) = q$
   ($q \ge 3$) and $2 \le \mu \le 3$ ($q = 2$), unconditional exclusion of all
   eventually characteristic Sturmian words, and odd-$q$ parity degeneracy
   ($\theta_{\mathrm{deg},\mathbb{F}_q} \in \mathbb{F}_q[[T^{-2}]]$).
4. **Top-Octave Gauss-Sum Murmuration (empirical + analytic, [m4-cross-field-discovery-results.md](m4-cross-field-discovery-results.md)):**
   Genuine $+16\sigma$–$20\sigma$ quadratic/quartic Gauss-sum phase bias in
   top-octave BBP Sylow orbits, confirmed out-of-sample on $\log 2$'s
   $p \equiv 7 \bmod 8$ $\sin$-bias ($+9.7\sigma$) and $F(n)$'s
   $\left(\frac{30}{p}\right)$-twisted bias ($+10.6\sigma$).

### 2. Sharpened Obstruction Map for `V`, $\log 2$, and Non-Automaticity

- **2026 headline theorems as black-box axioms fail universally ([m4-2026-playbook-audit.md](m4-2026-playbook-audit.md), [m4-cross-field-discovery-results.md](m4-cross-field-discovery-results.md)):**
  Schanuel ($\mathbb{C}, \mathbb{C}_2$), Grothendieck/André Period Conjectures,
  effective $abc$ (automatically vacuous via unconditional near-squarefreeness
  $\log\operatorname{rad}(v_{n+1}) / \log v_{n+1} = 1 - O(n^{-1/2}) \to 1$),
  Vojta's Conjecture, ERH/GRH, CS/MPS rank, Mellin poles, Bourgain sum-product,
  and Berkovich/solenoid dynamics yield zero conditional bridges to $\pi$,
  $\log 2$, or non-automaticity.
- **Carries are not the root obstruction ([m4-sprint-stoneham-ff-mahler.md](m4-sprint-stoneham-ff-mahler.md)):**
  Carry-free $\mathbb{F}_2((T^{-1}))$ Countermodel **2E** reproduces exact
  $\rho_{\mathrm{BBP}} = 1$ avoidance (4097/4097 zeros) while beating
  $\theta_{\log,\mathbb{F}_2}$'s denominator degree.
- **"All-or-Nothing" Sylow Cliff & Double-Squeeze Wall ([m4-cross-field-discovery-results.md](m4-cross-field-discovery-results.md), [m4-line1-two-tier-t-wall.md](m4-line1-two-tier-t-wall.md)):**
  Omitting just **3–6 wrapping top-octave primes** erases $100\%$ of $4C(n)$ and
  $F(n)$ avoidance coherence, so no truncated Sylow argument can separate $\pi$
  from $4C(n)$. Moving from $O(1)$ large primes to $\log 2$ hits a simultaneous
  double squeeze $L \le N \ll T_N = \operatorname{ord}_{Q_N}(2) \le \lambda(Q_N) = Q_N^{o(1)} \ll Q_N^\varepsilon$
  (too short for AP-splitting and too small an order for Korobov/BGK at once).
- **Sharpest 1-parameter non-automaticity wall ([m4-toys-a1-b1-b2.md](m4-toys-a1-b1-b2.md), [m4-line3-kempner-wall.md](m4-line3-kempner-wall.md)):**
  The hybrid $\exp$–Mahler Kempner problem collapses to **$\kappa - \log 2 \notin \mathbb{Z}[1/2]$**,
  where all Padé/Rukhadze/Marcovecchio integral linear forms are universally
  sealed against $\kappa$'s $\mu = 2$ (whereas $\kappa - e \notin \mathbb{Q}$ is
  a 1-line theorem from Shallit vs. Hurwitz).

### 3. Strategic & Process Direction Going Forward

- **Separate Track P (Paper/Standalone Lean) from Track $\pi$ (Breakthrough Discovery):**
  Freeze incremental two-sided normality extensions on the `Stoneham/` hill
  unless a theorem breaks a qualitatively new barrier (such as **one-sided
  disjunctivity strictly past normality** via Beurling–Selberg minorants).
- The [current meta-plan](meta-proof-plan.md#operating-summary) governs
  discovery and repair. The [briefs from this period](meta/README.md) are archival.
